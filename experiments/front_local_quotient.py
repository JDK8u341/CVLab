"""Generate local-history certificates. Lean independently checks all candidates."""

from collections import Counter
from pathlib import Path

from cvlab.life import highlife_rule, local_rule, step


def neighbors(word: int) -> tuple[int, int, int]:
    return word << 1, word, word >> 1


def update(center: int, inputs: tuple[int, ...], high: bool) -> int:
    low = middle = upper = 0
    for word in inputs:
        carry = word & low
        low ^= word
        upper ^= carry & middle
        middle ^= carry
    ordinary = (center | low) & middle & ~upper
    return ordinary | (~center & ~low & middle & upper) if high else ordinary


def cone(word: int, age: int, high: bool) -> int:
    front, second, third, fourth, fifth = word << age, 0, 0, 0, 0
    for _ in range(age):
        front, second, third, fourth, fifth = (
            front & (front << 1) & (front >> 1),
            update(front, (front << 1, front >> 1, *neighbors(second)), False),
            update(second, (*neighbors(front), second << 1, second >> 1, *neighbors(third)), high),
            update(third, (*neighbors(second), third << 1, third >> 1, *neighbors(fourth)), high),
            update(fourth, (*neighbors(third), fourth << 1, fourth >> 1, *neighbors(fifth)), high),
        )
    return sum(((band >> (2 * age)) & 1) << i for i, band in enumerate((front, second, third, fourth, fifth)))


def planar(word: int, age: int, high: bool) -> int:
    cells = frozenset((i, 0) for i in range(2 * age + 1) if word >> i & 1)
    for _ in range(age):
        cells = step(cells, rule=highlife_rule if high else local_rule)
    return sum(1 << i for i in range(5) if (age, i - age) in cells)


def refine(outputs, histories, five):
    mask = 31 if five else 15
    classes = [0] * histories
    while True:
        names = {}
        updated = []
        for history in range(histories):
            words = (history, history + histories)
            signature = tuple((outputs[word] & mask, classes[word // 2]) for word in words)
            updated.append(names.setdefault(signature, len(names)))
        if classes == updated:
            return classes, list(names)
        classes = updated


def response(table, state, word, offset):
    for k in range(offset):
        state = table[state][word >> k & 1][1]
    return table[state][word >> offset & 1][0]


def separating_tests(table, bound):
    pairs = set((a, b) for a in range(len(table)) for b in range(a))
    tests = []
    candidates = []
    unseen = pairs.copy()
    for offset in range(bound):
        for word in range(1 << (offset + 1)):
            answers = [response(table, state, word, offset) for state in range(len(table))]
            separated = frozenset((a, b) for a, b in pairs if answers[a] != answers[b])
            if separated:
                candidates.append((word, offset, separated))
                unseen.difference_update(separated)
        if not unseen:
            break
    if unseen:
        raise ValueError("The bounded test family leaves indistinguishable states")
    while pairs:
        word, offset, separates = max(candidates, key=lambda candidate: len(candidate[2] & pairs))
        assert separates & pairs
        pairs -= separates
        tests.append((word, offset))
    return tests


def tree(classes, depth):
    if all(code == classes[0] for code in classes):
        return classes[0]
    half = len(classes) // 2
    left, right = tree(classes[:half], depth - 1), tree(classes[half:], depth - 1)
    return left if left == right else (depth - 1, left, right)


def render(node, indent, names):
    if isinstance(node, int):
        return f".leaf {node}"
    if node in names:
        return names[node]
    slot, left, right = node
    if all(isinstance(child, int) or child in names for child in (left, right)):
        return f".branch {slot} ({render(left, indent, names)}) ({render(right, indent, names)})"
    pad = " " * (indent + 2)
    return (
        f".branch {slot}\n{pad}({render(left, indent + 2, names)})"
        f"\n{pad}({render(right, indent + 2, names)})"
    )


def render_shared(classifier, slots, states):
    counts = Counter()

    def visit(node):
        if not isinstance(node, int):
            visit(node[1])
            visit(node[2])
            counts[node] += 1

    visit(classifier)
    names = {}
    bindings = []
    for node, count in counts.items():
        if count > 1:
            name = f"node{len(names)}"
            bindings.append(f"    let {name} : Tree {slots} {states} := {render(node, 4, names)}")
            names[node] = name
    return "\n" + "\n".join([*bindings, "    " + render(classifier, 4, names)])


def vector(values, per_line):
    if not values:
        return "#v[]"
    lines = [", ".join(values[i : i + per_line]) for i in range(0, len(values), per_line)]
    return "#v[" + ",\n      ".join(lines) + "]"


def generate(age, output_dir):
    histories = 1 << (2 * age)
    outputs = [[cone(word, age, bool(high)) for word in range(2 * histories)] for high in range(2)]
    samples = list(range(min(64, 2 * histories))) + [
        (i * 7219 + age) % (2 * histories) for i in range(128)
    ]
    for high, words in enumerate(outputs):
        assert all(words[word] == planar(word, age, bool(high)) for word in samples)

    heading = f"""-- Generated by experiments/front_local_quotient.py.
import CVLab.FrontLocalQuotient

namespace CVLab.FrontLocalQuotient.Age{age}

set_option maxRecDepth 24000
set_option maxHeartbeats 0

"""
    parts = [heading]
    classifiers = {}
    candidates = {}
    for name, high, five in [("four", 0, 0), ("lifeFive", 0, 1), ("highFive", 1, 1)]:
        classes, table = refine(outputs[high], histories, five)
        total = len(table)
        reps = [classes.index(i) for i in range(total)]
        classifier = tree(classes, 2 * age)
        tests = separating_tests(table, 2 * age + 1)
        payload = classifier, tuple(table), tuple(reps), tuple(tests)
        if payload in candidates:
            parts.append(f"def {name} : Candidate {age} {total} := {candidates[payload]}\n\n")
        else:
            key = total, classifier
            if key in classifiers:
                tree_code = f" {classifiers[key]}.classifier"
            else:
                tree_code = render_shared(classifier, 2 * age, total)
                classifiers[key] = name
            entries = [f"⟨⟨{out0}, {next0}⟩, ⟨{out1}, {next1}⟩⟩" for (out0, next0), (out1, next1) in table]
            test_list = ", ".join(f"⟨{word}, {offset}⟩" for word, offset in tests)
            parts.append(f"""def {name} : Candidate {age} {total} where
  classifier :={tree_code}
  table := {vector(entries, 3)}
  representatives := {vector(list(map(str, reps)), 12)}
  tests := [{test_list}]

""")
            candidates[payload] = name
        print(f"Age {age} {name}: {total} states, {len(tests)} separating tests")
        modes = [("FourLife", "false", "false"), ("FourHighLife", "true", "false")] if not five else [
            ("LifeFive" if high == 0 else "HighLifeFive", "true" if high else "false", "true")
        ]
        for mode, rule, depth in modes:
            parts.append(f"""theorem verified{mode} : Verified {name} {rule} {depth} where
  room := by decide
  dark := by decide +kernel
  live := by decide +kernel
  realized := by decide +kernel
  separates := by decide +kernel

""")
    parts.append(f"end CVLab.FrontLocalQuotient.Age{age}\n")
    (output_dir / f"FrontLocal{age}.lean").write_text("".join(parts))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("age", type=int, nargs="*", choices=range(4, 8))
    parser.add_argument("--output", type=Path, default=Path("CVLab/Certificates"))
    options = parser.parse_args()
    for age in options.age or range(4, 8):
        generate(age, options.output)
