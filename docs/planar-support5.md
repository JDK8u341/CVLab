# 多步方向支撑精确界（$t = 3, 4, 5$）与 Life/HighLife 首次 `B6` 传播分离

[有限方向支持门](planar-support.md)证明了一步与两步半平面势界 `budget p q t` 在 Life（`B3/S23`）和 HighLife（`B36/S23`）中均达到精确，但显式留下一项核心开放问题：**在浅角 $2p \le q$ 与对角 $p = q$ 之外，迭代两步界在多步（$t \ge 3$）是否仍是精确最优，以及 `B6` 规则究竟在第几代、在哪个方向锥内首次拉开两条规则的方向传播能力？**

[`CVLab/PlanarSupport5.lean`](../CVLab/PlanarSupport5.lean) 在整个八分区 $0 \le p \le q$ 内对 $t = 3, 4, 5$ 给出完备的内核精确答案，并将结果转化为 Conway 生命游戏严格更紧的渐近方向速度极限。

## 1. 主定理与全八分区精确公式

在八分区 $0 \le p \le q$（势函数 $px + qy$）中，`Works r p q t b` 表示任意初态在势 $\ge b$ 的半平面内无法于第 $t$ 代点亮原点 $(0,0)$。

1. **$t = 3$ 精确界（[`exact_three`](../CVLab/PlanarSupport5.lean#L364)）**：对所有 $0 \le p \le q$ 及两条规则 $r \in \{\text{life}, \text{highLife}\}$：
   $$\mathrm{Works}\,r\,p\,q\,3\,b \iff \mathrm{budget}\,p\,q\,3 \le b.$$
   下界由两份全局通用见证达到：7 格横条 [`w3Low`](../CVLab/PlanarSupport5.lean#L330)（覆盖 $2p \le q$）与 8 格陡角见证 [`w3Steep`](../CVLab/PlanarSupport5.lean#L333)（覆盖 $q < 2p$）。
2. **$t = 4$ 精确界（[`exact_four`](../CVLab/PlanarSupport5.lean#L413)）**：对所有 $0 \le p \le q$ 及两条规则 $r \in \{\text{life}, \text{highLife}\}$：
   $$\mathrm{Works}\,r\,p\,q\,4\,b \iff \mathrm{budget}\,p\,q\,4 \le b.$$
   下界由 9 格横条 [`w4Low`](../CVLab/PlanarSupport5.lean#L379) 与 11 格陡角见证 [`w4Steep`](../CVLab/PlanarSupport5.lean#L382) 达到。
3. **HighLife 在 $t = 5$ 仍紧贴迭代界（[`exact_five_highLife`](../CVLab/PlanarSupport5.lean#L461)）**：对所有 $0 \le p \le q$：
   $$\mathrm{Works}\,\text{highLife}\,p\,q\,5\,b \iff \mathrm{budget}\,p\,q\,5 \le b.$$
   除 11 格横条 [`w5Low`](../CVLab/PlanarSupport5.lean#L428) 外，陡角由 15 格 **`B6` 驱动**的通用见证 [`w5HighSteep`](../CVLab/PlanarSupport5.lean#L433) 达到（在 HighLife 中经 5 次 6 邻居出生点亮原点，在 Life 中熄灭失败）。
4. **Life 在 $t = 5$ 的严格收缩与精确闭式（[`lifeFive`](../CVLab/PlanarSupport5.lean#L1042)、[`exact_five_life`](../CVLab/PlanarSupport5.lean#L1203)）**：定义分段精确势界
   $$\mathrm{lifeFive}(p, q) := \begin{cases} 5(q - p), & 2p \le q, \\ \min(5p,\, 3q), & 2p > q. \end{cases}$$
   则对全部 $0 \le p \le q$ 成立 $\mathrm{Works}\,\text{life}\,p\,q\,5\,b \iff \mathrm{lifeFive}(p, q) \le b$！
   * **上界证明（零外部求解器信任）**：对整段 $3q < 5p < 5q$ 拆分为两片有限初始支撑子集——28 格的 `S_mid`（覆盖 $3q < 5p$ 且 $3p < 2q$）与 30 格的 `S_steep`（覆盖 $2q \le 3p$ 且 $p < q$）——分别由两份内置的局部模板直链反驳证书（[`unsat_S_mid`](../CVLab/PlanarSupport5.lean#L1013)：3 次分支 / 168 步；[`unsat_S_steep`](../CVLab/PlanarSupport5.lean#L1022)：10 次分支 / 235 步）在 Lean 4 内核经纯 GMP 整数算术 `decide +kernel` 穷尽排除全部 $2^{28}$ 与 $2^{30}$ 个初态子集，进而由 [`life_five`](../CVLab/PlanarSupport5.lean#L1047) 覆盖整个八分区。
   * **下界取等**：由 11 格 [`w5Low`](../CVLab/PlanarSupport5.lean#L428) 与 14 格 Life 专用陡角见证 [`w5LifeSteep`](../CVLab/PlanarSupport5.lean#L1179)（`life = 1`、`highLife = 0`）统一达到。
5. **精确首次规则分离锥（[`five_rule_separation_iff`](../CVLab/PlanarSupport5.lean#L1219)、[`five_separation_2_3`](../CVLab/PlanarSupport5.lean#L1254)）**：
   $$(\exists b,\; \mathrm{Works}\,\text{life}\,p\,q\,5\,b \land \neg\,\mathrm{Works}\,\text{highLife}\,p\,q\,5\,b) \iff 3q < 5p \land p < q.$$
   由于 $t \in \{1, 2, 3, 4\}$ 上两条规则的支撑界完全一致，**$t = 5$ 是 `B6` 首次分离方向传播支撑的精确最早时刻**，精确分离锥为开锥 $\frac{3}{5} < \frac{p}{q} < 1$（具体如法向 $(2, 3)$ 上 Life 精确为 $9$，HighLife 精确为 $10$）。
6. **Life 更紧渐近速度极限与全奇数代严格收紧（[`lifeBudget5`](../CVLab/PlanarSupport5.lean#L1262)、[`life_bound_five`](../CVLab/PlanarSupport5.lean#L1265)、[`lifeBudget5_strict_gain`](../CVLab/PlanarSupport5.lean#L1287)、[`life_odd_strict_gain`](../CVLab/PlanarSupport5.lean#L1331)）**：
   将 5 步精确界迭代组合为 $\mathrm{lifeBudget5}(p,q,t) := \lfloor t/5 \rfloor \cdot \mathrm{lifeFive}(p,q) + \mathrm{budget}(p,q, t \bmod 5)$：
   * 在整个开锥 $\frac{3}{5} < \frac{p}{q} < \frac{4}{5}$ 内，对一切 $k \ge 1$ 严格优于经典迭代两步界：$\mathrm{lifeBudget5}(p,q,5k) < \mathrm{budget}(p,q,5k)$（例如沿 $(2,3)$ 将每代极限势增速从 $2.0$ 严格压降至 $9/5 = 1.8$，**渐近提升 10%**）；
   * 在整个分离锥 $\frac{3}{5} < \frac{p}{q} < 1$ 内，对一切奇数代 $t = 2j + 5$ 均获得严格优于经典两步界的收缩（$\mathrm{budget}(p,q,2j) + \mathrm{lifeFive}(p,q) < \mathrm{budget}(p,q,2j+5)$，严格差至少 $q - p > 0$）。

## 2. 复现与实测核验

```sh
lake build CVLab.PlanarSupport5
set -o pipefail
lake env lean --run experiments/planar_support5.lean | PYTHONPATH=src python3 experiments/planar_support5.py
```

* 公理审计核验 `CVLab.PlanarSupport` 命名空间全部 **601** 条定理（零 `sorry`、零 `admit` 策略，仅依赖 `propext`、`Quot.sound`、`Classical.choice`）。
* [Lean 导出脚本](../experiments/planar_support5.lean)与[独立 Python 校验器](../experiments/planar_support5.py)基于 `cvlab.life.step` 核验全部 7 份全局通用见证及全部 135 个非零八分区法向 $0 \le p \le q \le 15$（其中 39 个满足 $t=5$ 严格 `B6` 分离，21 个满足渐近速度界严格收紧）：

| 见证 | 时刻 $t$ | 初始格数 | Life 点亮 $(0,0)$ | HighLife 点亮 $(0,0)$ | 覆盖区间与备注 |
|---|---:|---:|:---:|:---:|---|
| `w3Low` | 3 | 7 | 是 | 是 | $2p \le q$（双规则精确取等） |
| `w3Steep` | 3 | 8 | 是 | 是 | $q < 2p$（双规则精确取等） |
| `w4Low` | 4 | 9 | 是 | 是 | $2p \le q$（双规则精确取等） |
| `w4Steep` | 4 | 11 | 是 | 是 | $q < 2p$（双规则精确取等） |
| `w5Low` | 5 | 11 | 是 | 是 | $2p \le q$（双规则精确取等） |
| `w5LifeSteep` | 5 | 14 | 是 | 否 | $q < 2p$（Life 精确取等，HighLife 中被 `B6` 扰乱） |
| `w5HighSteep` | 5 | 15 | 否 | 是 | $q < 2p$（HighLife 精确取等；5 次 `B6` 出生：`(1,2,4),(2,2,3),(3,-1,4),(4,4,2),(4,0,4)`） |

代表性法向对比（$t=5$ 精确界与 $t=10$ 渐近界）：

| 法向 $(p,q)$ | `budget(3)` | `budget(4)` | `lifeFive(5)` | `budget(5)`（HighLife） | `lifeBudget5(10)`（Life） | `budget(10)` | 分离/收紧状态 |
|---|---:|---:|---:|---:|---:|---:|---|
| $(1, 2)$ | 3 | 4 | 5 | 5 | 10 | 10 | 边界 $p/q = 1/2$（两规则相同） |
| $(3, 5)$ | 9 | 12 | 15 | 15 | 30 | 30 | 分离锥下界 $p/q = 3/5$ |
| $(2, 3)$ | 6 | 8 | **9** | 10 | **18** | 20 | 严格 `B6` 分离 + 10% 渐近收紧 |
| $(3, 4)$ | 9 | 10 | **12** | 13 | **24** | 25 | 严格 `B6` 分离 + 渐近收紧 |
| $(4, 5)$ | 10 | 12 | **15** | 16 | 30 | 30 | 严格 `B6` 分离 + 全奇数代收紧 |
| $(1, 1)$ | 2 | 2 | 3 | 3 | 5 | 5 | 对角线 $p = q$（两规则相同） |
