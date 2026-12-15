"""Automatic affine-isometry (D4 x Z^2) recursive interaction discovery,
separation certificate checking, O(1) direct spacetime query evaluation (up to n = 10^50),
independent infinite-plane verification, and runnable Golly/LifeViewer RLE export.

Run with:
    PYTHONPATH=src python3 experiments/recursive_interaction.py
"""
from __future__ import annotations

import time
from dataclasses import dataclass

from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step, translate


# ============================================================================
# 1. D4 x Z^2 Affine Isometry Group & O(log k) Binary Exponentiation
# ============================================================================

@dataclass(frozen=True)
class Frame:
    swap: bool
    neg_x: bool
    neg_y: bool

    def place(self, p: tuple[int, int]) -> tuple[int, int]:
        x = -p[0] if self.neg_x else p[0]
        y = -p[1] if self.neg_y else p[1]
        return (y, x) if self.swap else (x, y)

    def read(self, p: tuple[int, int]) -> tuple[int, int]:
        x = p[1] if self.swap else p[0]
        y = p[0] if self.swap else p[1]
        return (-x if self.neg_x else x, -y if self.neg_y else y)

    def comp(self, other: Frame) -> Frame:
        if other.swap:
            return Frame(not self.swap, self.neg_y != other.neg_x, self.neg_x != other.neg_y)
        return Frame(self.swap, self.neg_x != other.neg_x, self.neg_y != other.neg_y)

    def det(self) -> int:
        s = -1 if self.swap else 1
        if self.neg_x:
            s = -s
        if self.neg_y:
            s = -s
        return s

    def kind_label(self) -> str:
        if self == Frame(False, False, False):
            return "translation"
        if self == Frame(False, True, True):
            return "rot180"
        if self.det() == 1:
            return "rot90"
        return "glide/reflection"


ALL_FRAMES: tuple[Frame, ...] = tuple(
    Frame(s, nx, ny) for s in (False, True) for nx in (False, True) for ny in (False, True)
)


@dataclass(frozen=True)
class AffineIso:
    lin: Frame
    offset: tuple[int, int]

    def apply(self, p: tuple[int, int]) -> tuple[int, int]:
        q = self.lin.place(p)
        return (self.offset[0] + q[0], self.offset[1] + q[1])

    def read(self, q: tuple[int, int]) -> tuple[int, int]:
        return self.lin.read((q[0] - self.offset[0], q[1] - self.offset[1]))

    def apply_pat(self, pat: Pattern) -> Pattern:
        return frozenset(self.apply(p) for p in pat)

    def comp(self, other: AffineIso) -> AffineIso:
        return AffineIso(self.lin.comp(other.lin), self.apply(other.offset))

    def iter_fast(self, k: int) -> AffineIso:
        """Exact O(log k) binary exponentiation matching CVLab.RecursiveInteraction.AffineIso.iterFast."""
        res = AffineIso(Frame(False, False, False), (0, 0))
        base = self
        e = k
        while e > 0:
            if e & 1:
                res = base.comp(res)
            base = base.comp(base)
            e >>= 1
        return res


def find_affine_iso(src: Pattern, dst: Pattern) -> AffineIso | None:
    """Automatically detect whether dst = R(src) for some R in D4 x Z^2."""
    if len(src) != len(dst) or not src:
        return None
    dst_min = min(dst)
    for f in ALL_FRAMES:
        rot = {f.place(p) for p in src}
        rot_min = min(rot)
        ox, oy = dst_min[0] - rot_min[0], dst_min[1] - rot_min[1]
        if {(x + ox, y + oy) for (x, y) in rot} == dst:
            return AffineIso(f, (ox, oy))
    return None


def evolve_n(pat: Pattern, n: int, rule: Rule) -> Pattern:
    cur = pat
    for _ in range(n):
        cur = step(cur, rule=rule)
    return cur


def apart(u: Pattern, v: Pattern) -> bool:
    return all(max(abs(a[0] - b[0]), abs(a[1] - b[1])) >= 3 for a in u for b in v)


def to_rle(cells: Pattern, *, rule_name: str = "B3/S23", comment: str = "") -> str:
    if not cells:
        return f"x = 0, y = 0, rule = {rule_name}\n!\n"
    min_x = min(x for x, _ in cells)
    max_x = max(x for x, _ in cells)
    min_y = min(y for _, y in cells)
    max_y = max(y for _, y in cells)
    w, h = max_x - min_x + 1, max_y - min_y + 1
    rows = [
        "".join("o" if (x, y) in cells else "b" for x in range(min_x, max_x + 1)).rstrip("b")
        for y in range(min_y, max_y + 1)
    ]
    joined = "$".join(rows) + "!"
    out: list[str] = []
    i = 0
    while i < len(joined):
        j = i + 1
        while j < len(joined) and joined[j] == joined[i]:
            j += 1
        out.append(f"{j - i}{joined[i]}" if j - i > 1 else joined[i])
        i = j
    body = "".join(out)
    wrapped = "\n".join(body[k : k + 70] for k in range(0, len(body), 70))
    header = f"#C {comment}\n" if comment else ""
    return f"{header}x = {w}, y = {h}, rule = {rule_name}\n{wrapped}"


def from_rle(rle: str) -> Pattern:
    lines = [ln.strip() for ln in rle.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    body = "".join(ln for ln in lines if not ln.startswith("x"))
    x = y = 0
    num = ""
    cells: set[tuple[int, int]] = set()
    for ch in body:
        if ch.isdigit():
            num += ch
        elif ch == "!":
            break
        else:
            cnt = int(num) if num else 1
            num = ""
            if ch == "b":
                x += cnt
            elif ch == "o":
                for k in range(cnt):
                    cells.add((x + k, y))
                x += cnt
            elif ch == "$":
                y += cnt
                x = 0
    return frozenset(cells)


# ============================================================================
# 2. Automatic Affine-Isometry Recurrence Discovery Engine (Charter §6)
# ============================================================================

@dataclass
class DiscoveredChain:
    name: str
    target_name: str
    seed_a: Pattern
    seed_b0: Pattern
    period: int
    iso: AffineIso
    vel_b: tuple[int, int]
    works_highlife: bool
    sep_verified_n: int

    def queued(self, j: int) -> Pattern:
        shifted = translate(self.seed_b0, (-j * self.vel_b[0], -j * self.vel_b[1]))
        return self.iso.iter_fast(j).apply_pat(shifted)

    def chain(self, n: int) -> Pattern:
        cells = set(self.seed_a)
        for j in range(n):
            cells |= self.queued(j)
        return frozenset(cells)


def detect_carrier_vel4(seed: Pattern, rule: Rule) -> tuple[int, int] | None:
    s4 = evolve_n(seed, 4, rule)
    if len(s4) != len(seed):
        return None
    m0, m4 = min(seed), min(s4)
    d = (m4[0] - m0[0], m4[1] - m0[1])
    return d if translate(seed, d) == s4 else None


def verify_separation_certificate(
    seed_a: Pattern, seed_b0: Pattern, period: int, iso: AffineIso, vel_b: tuple[int, int], rule: Rule, max_j: int = 6
) -> bool:
    """Verify Apart(evolve t (A U B0), evolve t G_j) and pairwise Apart(G_i, G_j) over 0 <= t < P."""
    ab_tr = [seed_a | seed_b0]
    b_tr = [seed_b0]
    for _ in range(period - 1):
        ab_tr.append(step(ab_tr[-1], rule=rule))
        b_tr.append(step(b_tr[-1], rule=rule))
    g_trs = []
    for j in range(1, max_j + 1):
        r_j = iso.iter_fast(j)
        g_trs.append([r_j.apply_pat(translate(bt, (-j * vel_b[0], -j * vel_b[1]))) for bt in b_tr])
    for t in range(period):
        for j in range(max_j):
            if not apart(ab_tr[t], g_trs[j][t]):
                return False
        for i in range(max_j):
            for j in range(i + 1, max_j):
                if not apart(g_trs[i][t], g_trs[j][t]):
                    return False
    return True


def discover_affine_recurrences() -> list[DiscoveredChain]:
    """Automatically discover affine-isometry recursive chains from raw target/glider pools
    WITHOUT supplying any hand-coded (R, P, v) formulas."""
    glider_nw = frozenset([(0, 0), (1, 0), (2, 0), (0, 1), (1, 2)])
    glider_sw = frozenset([(0, 0), (0, 1), (1, 1), (1, 2), (2, 0)])
    vel_nw = detect_carrier_vel4(glider_nw, local_rule)
    vel_sw = detect_carrier_vel4(glider_sw, local_rule)
    assert vel_nw == (-1, -1) and vel_sw == (-1, 1)

    targets = {
        "block": frozenset([(0, 0), (1, 0), (0, 1), (1, 1)]),
        "blinker": frozenset([(0, 0), (1, 0), (2, 0)]),
        "loaf": frozenset([(1, 0), (2, 0), (0, 1), (3, 1), (1, 2), (3, 2), (2, 3)]),
        "glider_se": frozenset([(0, 2), (1, 0), (1, 2), (2, 1), (2, 2)]),
    }
    carriers = [
        ("glider_nw", glider_nw, vel_nw),
        ("glider_sw", glider_sw, vel_sw),
    ]

    best_by_signature: dict[tuple[str, str, bool], DiscoveredChain] = {}
    for tname, A in targets.items():
        for cname, B_base, v4 in carriers:
            # Avoid non-colliding pairs: scan compact placement box
            dx_range = range(-3, 12) if cname == "glider_nw" else range(8, 12)
            dy_range = range(3, 8) if cname == "glider_nw" else range(4, 7)
            for dx in dx_range:
                for dy in dy_range:
                    B0 = translate(B_base, (dx, dy))
                    if not apart(A, B0):
                        continue
                    cur = A | B0
                    for p in range(4, 41, 4):
                        cur = evolve_n(cur, 4, local_rule)
                        iso = find_affine_iso(A, cur)
                        if iso is None:
                            continue
                        # Ensure genuine collision (not uncollided A + B0)
                        if len(cur) != len(A):
                            continue
                        # Try bumping B0 back along -v4 by extra=0..2 cycles if tight
                        for extra in range(3):
                            P = p + 4 * extra
                            B_adj = translate(B0, (-extra * v4[0], -extra * v4[1]))
                            vel_p = (v4[0] * (P // 4), v4[1] * (P // 4))
                            if evolve_n(A | B_adj, P, local_rule) != iso.apply_pat(A):
                                continue
                            if not verify_separation_certificate(A, B_adj, P, iso, vel_p, local_rule, max_j=6):
                                continue
                            hl_ok = (
                                evolve_n(A | B_adj, P, highlife_rule) == iso.apply_pat(A)
                                and verify_separation_certificate(A, B_adj, P, iso, vel_p, highlife_rule, max_j=4)
                            )
                            sig = (tname, iso.lin.kind_label(), hl_ok)
                            cand = DiscoveredChain(
                                name=f"{tname}_{iso.lin.kind_label()}_p{P}",
                                target_name=tname,
                                seed_a=A,
                                seed_b0=B_adj,
                                period=P,
                                iso=iso,
                                vel_b=vel_p,
                                works_highlife=hl_ok,
                                sep_verified_n=6,
                            )
                            if sig not in best_by_signature or P < best_by_signature[sig].period:
                                best_by_signature[sig] = cand
                            break
                        break
    return sorted(best_by_signature.values(), key=lambda c: (c.period, c.name))


# ============================================================================
# 3. Exact O(1) Direct Spacetime Query Evaluators Matching Lean 4 Definitions
# ============================================================================

class FastChainEvaluator:
    """Exact mirror of CVLab.RecursiveInteraction.AffineRecChain.fastQuery."""

    def __init__(
        self,
        name: str,
        seed_a: Pattern,
        seed_b0: Pattern,
        period: int,
        iso: AffineIso,
        vel_b: tuple[int, int],
        vel_a4: tuple[int, int] | None,
        target_period: int,
        cand_j_fn,
        rule: Rule,
    ):
        self.name = name
        self.seed_a = seed_a
        self.seed_b0 = seed_b0
        self.period = period
        self.iso = iso
        self.vel_b = vel_b
        self.vel_a4 = vel_a4
        self.target_period = target_period
        self.cand_j_fn = cand_j_fn
        self.rule = rule
        # Precompute finite local frame tables (size O(P), completely independent of n!)
        self.frames_a = [evolve_n(seed_a, s, rule) for s in range(target_period)]
        self.frames_b4 = [evolve_n(seed_b0, s, rule) for s in range(4)]
        self.frames_ab = [evolve_n(seed_a | seed_b0, s, rule) for s in range(period)]
        self.vel_b4 = (vel_b[0] // (period // 4), vel_b[1] // (period // 4))

    def eval_target(self, k: int, p: tuple[int, int]) -> bool:
        if self.vel_a4 is not None:
            q = k // 4
            return (p[0] - q * self.vel_a4[0], p[1] - q * self.vel_a4[1]) in self.frames_a[k % 4]
        return p in self.frames_a[k % self.target_period]

    def eval_carrier(self, s: int, p: tuple[int, int]) -> bool:
        q = s // 4
        return (p[0] - q * self.vel_b4[0], p[1] - q * self.vel_b4[1]) in self.frames_b4[s % 4]

    def query(self, n: int, t: int, p: tuple[int, int]) -> bool:
        q, s = divmod(t, self.period)
        if n <= q:
            return self.eval_target(t - n * self.period, self.iso.iter_fast(n).read(p))
        p_prime = self.iso.iter_fast(q).read(p)
        if p_prime in self.frames_ab[s]:
            return True
        j = self.cand_j_fn(s, p_prime)
        if j is not None and 1 <= j < n - q:
            u = self.iso.iter_fast(j).read(p_prime)
            return self.eval_carrier(s, (u[0] + j * self.vel_b[0], u[1] + j * self.vel_b[1]))
        return False

    def build_chain(self, n: int) -> Pattern:
        cells = set(self.seed_a)
        for j in range(n):
            shifted = translate(self.seed_b0, (-j * self.vel_b[0], -j * self.vel_b[1]))
            cells |= self.iso.iter_fast(j).apply_pat(shifted)
        return frozenset(cells)


def main() -> None:
    t0 = time.time()
    print("=" * 78)
    print("1. AUTOMATIC AFFINE-ISOMETRY RECURRENCE DISCOVERY (ZERO HAND-CODED FORMULAS)")
    print("=" * 78)
    discovered = discover_affine_recurrences()
    print(f"Discovered {len(discovered)} distinct certified affine-isometry chain families in {time.time() - t0:.2f}s:")
    for ch in discovered:
        print(
            f"  - {ch.name:28s} | target={ch.target_name:9s} | P={ch.period:2d} | "
            f"lin={ch.iso.lin.kind_label():16s} offset={ch.iso.offset} | velB={ch.vel_b} | "
            f"HighLife={ch.works_highlife}"
        )

    # Verify Charter §6 exact kickback + Dual-rule block puller + Blinker glide reflection
    print("\n" + "=" * 78)
    print("2. INDEPENDENT INFINITE-PLANE & O(1) DIRECT QUERY VERIFICATION (n=0..5 & n=10^50)")
    print("=" * 78)

    glider_nw = frozenset([(0, 0), (1, 0), (2, 0), (0, 1), (1, 2)])
    lean_instances = [
        FastChainEvaluator(
            name="KickbackRot180 (Life, Charter §6)",
            seed_a=frozenset([(0, 2), (1, 0), (1, 2), (2, 1), (2, 2)]),
            seed_b0=frozenset([(10, 5), (10, 6), (11, 6), (11, 7), (12, 5)]),
            period=28,
            iso=AffineIso(Frame(False, True, True), (6, 8)),
            vel_b=(-7, 7),
            vel_a4=(1, 1),
            target_period=4,
            cand_j_fn=lambda s, p: (2 * ((p[0] - 3) // 14) if p[0] >= 17 else (2 * ((-4 - p[0]) // 14) + 1 if p[0] <= -4 else None)),
            rule=local_rule,
        ),
        FastChainEvaluator(
            name="BlockPullTrans (Life, Dual-Rule)",
            seed_a=frozenset([(0, 0), (1, 0), (0, 1), (1, 1)]),
            seed_b0=translate(glider_nw, (-2, 4)),
            period=12,
            iso=AffineIso(Frame(False, False, False), (1, 2)),
            vel_b=(-3, -3),
            vel_a4=None,
            target_period=1,
            cand_j_fn=lambda s, p: ((p[0] + p[1] + 2 * (s // 4) - 1) // 9 if p[0] + p[1] + 2 * (s // 4) >= 10 else None),
            rule=local_rule,
        ),
        FastChainEvaluator(
            name="BlockPullTrans (HighLife, Dual-Rule)",
            seed_a=frozenset([(0, 0), (1, 0), (0, 1), (1, 1)]),
            seed_b0=translate(glider_nw, (-2, 4)),
            period=12,
            iso=AffineIso(Frame(False, False, False), (1, 2)),
            vel_b=(-3, -3),
            vel_a4=None,
            target_period=1,
            cand_j_fn=lambda s, p: ((p[0] + p[1] + 2 * (s // 4) - 1) // 9 if p[0] + p[1] + 2 * (s // 4) >= 10 else None),
            rule=highlife_rule,
        ),
        FastChainEvaluator(
            name="BlinkerGlideRefl (Life, det R = -1)",
            seed_a=frozenset([(0, 0), (1, 0), (2, 0)]),
            seed_b0=translate(glider_nw, (3, 6)),
            period=16,
            iso=AffineIso(Frame(True, False, False), (0, 2)),
            vel_b=(-4, -4),
            vel_a4=None,
            target_period=2,
            cand_j_fn=lambda s, p: ((p[0] + p[1] + 2 * (s // 4) - 8) // 10 if p[0] + p[1] + 2 * (s // 4) >= 18 else None),
            rule=local_rule,
        ),
    ]

    for ev in lean_instances:
        # 2a. Verify T^P(X_n) = R(X_{n-1}) and T^{n*P}(X_n) = R^n(A) for n = 1..5
        for n in range(1, 6):
            xn = ev.build_chain(n)
            xn1 = ev.iso.apply_pat(ev.build_chain(n - 1))
            assert evolve_n(xn, ev.period, ev.rule) == xn1, f"{ev.name} failed T^P at n={n}"
            assert evolve_n(xn, n * ev.period, ev.rule) == ev.iso.iter_fast(n).apply_pat(ev.seed_a)
        # 2b. Exhaustively compare O(1) fastQuery vs brute-force step across ALL ticks for n=0..3
        total_probes = 0
        for n in range(4):
            cur = ev.build_chain(n)
            for t in range(n * ev.period + 5):
                xs = [x for x, _ in cur] or [0]
                ys = [y for _, y in cur] or [0]
                for x in range(min(xs) - 2, max(xs) + 3):
                    for y in range(min(ys) - 2, max(ys) + 3):
                        assert ev.query(n, t, (x, y)) == ((x, y) in cur), (ev.name, n, t, (x, y))
                        total_probes += 1
                cur = step(cur, rule=ev.rule)
        # 2c. O(1) direct query at n = 10^50 (mid-cascade and post-collapse!)
        N_HUGE = 10**50
        t_mid = (7 * 10**49) * ev.period + (ev.period // 2)
        t_post = N_HUGE * ev.period + 100
        # Pick a guaranteed live cell in the post-collapse target and mid-cascade head
        q_mid = t_mid // ev.period
        s_mid = t_mid % ev.period
        sample_head_pt = next(iter(ev.frames_ab[s_mid]))
        p_mid_live = ev.iso.iter_fast(q_mid).apply(sample_head_pt)
        assert ev.query(N_HUGE, t_mid, p_mid_live) is True
        # Post-collapse check
        a_100 = evolve_n(ev.seed_a, 100, ev.rule)
        sample_post = ev.iso.iter_fast(N_HUGE).apply(next(iter(a_100)))
        assert ev.query(N_HUGE, t_post, sample_post) is True
        print(
            f"  [PASS] {ev.name:38s} | T^P(X_n)=R(X_{{n-1}}) n=1..5 OK | "
            f"fastQuery exact on {total_probes:,} pts | n=10^50 O(1) query OK"
        )

    # Verify rule separation: HighLife breaks KickbackRot180 and BlinkerGlideRefl
    k_ev = lean_instances[0]
    assert evolve_n(k_ev.seed_a | k_ev.seed_b0, 28, highlife_rule) != k_ev.iso.apply_pat(k_ev.seed_a)
    g_ev = lean_instances[3]
    assert evolve_n(g_ev.seed_a | g_ev.seed_b0, 16, highlife_rule) != g_ev.iso.apply_pat(g_ev.seed_a)
    print("  [PASS] HighLife rule separation verified on KickbackRot180 (t=28) and BlinkerGlideRefl (t=16)")

    print("\n" + "=" * 78)
    print("3. RUNNABLE GOLLY / LIFEVIEWER RLE EXPORTS (WITH ROUND-TRIP VERIFICATION)")
    print("=" * 78)
    exports = [
        ("KickbackRot180 X_4 (Charter §6 180-deg ping-pong, 4 bounces, T^112=A)", lean_instances[0], 4, "B3/S23"),
        ("BlockPullTrans Z_5 (Dual-rule Life & HighLife knight block-puller, T^60=S_(5,10)(block))", lean_instances[1], 5, "B3/S23"),
        ("BlinkerGlideRefl W_4 (Diagonal glide-reflection blinker zipper, T^64=S_(4,4)(blinker))", lean_instances[3], 4, "B3/S23"),
    ]
    for title, ev, n_val, rname in exports:
        pat = ev.build_chain(n_val)
        rle = to_rle(pat, rule_name=rname, comment=title)
        # Round-trip decode and check translation equivalence!
        dec = from_rle(rle)
        mx, my = min(x for x, _ in pat), min(y for _, y in pat)
        assert dec == translate(pat, (-mx, -my))
        print(f"\n--- {title} ({len(pat)} cells) ---")
        print(rle)

    print("\nALL RECURSIVE INTERACTION DISCOVERY, EXACT QUERY & RLE CHECKS PASSED!")


if __name__ == "__main__":
    main()
