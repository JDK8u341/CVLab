# 闭合交互组合代数 `C = A ⋈ B` 与分段时空包络 `TimeCone`

前七轮（[`PlanarDAG`](planar-dag.md)、[`PlanarSynth`](planar-synth.md)）的 `par` 组合要求两子表达式在全时间永久隔离（`disjointForever`），因此无法由两个子结构在组合时产生各自单独不具备的新动力学行为。本轮 [`CVLab/PlanarTimeCone.lean`](../CVLab/PlanarTimeCone.lean) 与 [`CVLab/PlanarInteract.lean`](../CVLab/PlanarInteract.lean) 建立了**闭合的交互组合运算**
\[
C = A \bowtie B \quad (\texttt{bowtie cfg A B}),
\]
允许任意两个已认证二维表达式 $A, B$ 发生真实的局部元胞自动机交互，自动涌现出子结构单独不具备的速度、灰烬、湮灭、逻辑开关或次生反馈，并返回**同一类型 `ValidIExpr high`** 的新表达式 $C$——可直接继续参与二级/多级级联 $(A \bowtie B) \bowtie E$、平移、$D_4$ 对称、跳时、`par`、`cond` 与 $10^{15}\times 10^{15}=10^{30}$ 指数阵列组合，同时自动避免重新展开全部子结构与重新演化全部历史。

成本模型声明：下文严格区分四类代价——**结构规模**（`nodeCount`）、**组合期交互账本**（`BowtieStats`：`unexpandedBgNodes`、`skippedTicks`、`simulatedTicks`、`simulatedCells`、`localRuleProbes`、`condBranches`、`arraySplits`、`secondaryFeedbacks`）、**查询访问数**（`nodeVisits`），以及**另计开销**（叶子相位帧缓存 `buildPhaseFrames`、局部碰撞前稳态帧缓存 `buildPreSweep`、`Std.TreeSet` 稀疏位图查表与 $10^{50}$ 级大整数运算；不并入 `nodeVisits`）。需要 $2^d$ 级共享二进制倍增时，通过 `ValidIExpr.ofDAG` 复用 `Spec.binaryDouble` 的真 $O(d)$ 共享 `AdmittedDAG`（单 `ConeBox`）；$10^{15}$/$10^{30}$ 级晶格则直接由 `ValidIExpr.array1D?` 原生表达。

## 1. 分段时空包络 `TimeCone` 与精确符号安全视野（`PlanarTimeCone.lean`）

1. **四轴精确有限安全视野（[`ConeBox.safeHorizon`](../CVLab/PlanarTimeCone.lean#L488)、[`ConeBox.safeHorizon_apart`](../CVLab/PlanarTimeCone.lean#L569)）**：
   * 在四条八边形法向轴 `axX`、`axY`、`axDiagP`、`axDiagM` 上求解闭式整数不等式，输出 `none`（永久隔离）或 `some H`（在全部 $0 \le t < H$ 严格满足 `Apart` 即切比雪夫距 $> 2$），从而在 $O(1)$ 内直接跳过 $10^{50}$ 级碰撞前空飞历史。
2. **分段时空包络（[`TimeCone`](../CVLab/PlanarTimeCone.lean#L604)）**：
   * 将交互表达式的因果包络表示为有限阶段列表 `stages : List (Nat × List ConeBox)` 与无限尾段 `tail : List ConeBox`（而非压成单个粗包络），完整支持平移、$D_4$ 变换（含精确逆群元 `frameInv`）、时间推进、`union` 与阶段拼接 `spliceAt`。
   * [`TimeCone.safeHorizon`](../CVLab/PlanarTimeCone.lean#L1087) / [`TimeCone.safeAtLeast_sound`](../CVLab/PlanarTimeCone.lean#L1267) / [`TimeCone.disjointForever_sound`](../CVLab/PlanarTimeCone.lean#L1279) 在多阶段上逐段校验，使二级级联 $(A\bowtie B)\bowtie E$ 可直接穿过第一阶段稳态尾段算出 $t_{\text{enter},2}\sim 10^{50}$。
   * **保速度压扁（[`ConeBox.encloseBefore`](../CVLab/PlanarTimeCone.lean#L312) / [`TimeCone.globalCone`](../CVLab/PlanarTimeCone.lean#L1319) / [`TimeCone.inTimeCone_globalCone`](../CVLab/PlanarTimeCone.lean#L1347)）**：回溯尾段并包裹有限碰撞窗口时**不展宽速度区间 `[vLo, vHi]`**，因此已收束的交互结果 $A\bowtie B$（如静止蜂巢环或单一反冲滑翔机）可直接进入 `array1D` 构成 $10^{30}$ 晶格。
   * **无裁剪精确窗（[`TimeCone.windowAt`](../CVLab/PlanarTimeCone.lean#L1356) / [`TimeCone.windowAt_covers`](../CVLab/PlanarTimeCone.lean#L1390)）**与**精确阵列三分裂引理（[`arrayConfig_split`](../CVLab/PlanarTimeCone.lean#L1459)）**：支撑碰撞核精确提取与 $O(\log n)$ 阵列外科手术切分。

## 2. 闭合交互组合代数与 `A ⋈ B` 引擎（`PlanarInteract.lean`）

[`IExpr`](../CVLab/PlanarInteract.lean#L41) 与带擦除内核有效证明的认证包装 [`ValidIExpr`](../CVLab/PlanarInteract.lean#L567) 包含 `empty`、`dag`（零开销嵌入任意第 6/7 轮 `AdmittedDAG`）、`carrier`、`trans`、`sym`、`advance`、`par`、`array1D`、`cond`，以及两个专用于交互闭合的阶段节点：`localEvent`（带紧八边形包络与 $O(1)$ 前稳态帧缓存的局部沉降事件）和 `splitAt`（在精确安全时刻 $t_{\text{split}}$ 之前无损跳过合并历史的符号切分点）。内核已证明全时间包络不变式 [`IExpr.valid_inTimeCone`](../CVLab/PlanarInteract.lean#L200)、全平面逐点精确查询 [`IExpr.query_exact`](../CVLab/PlanarInteract.lean#L257)、整平面无裁剪窗口精确性 [`IExpr.queryWindow_full_exact`](../CVLab/PlanarInteract.lean#L497) 及向第 2 轮 `PlanarResidual.CertifiedTile` 的通用零缺陷桥接 [`ValidIExpr.toCertifiedTile`](../CVLab/PlanarInteract.lean#L599)。

[`bowtie`](../CVLab/PlanarInteract.lean#L1802)（默认配置中缀记号 [`⋈`](../CVLab/PlanarInteract.lean#L1856)）按五阶段管线执行：

1. **零代价快路径**：空操作数或 `disjointForever = true` 时直接返回 `par A B`（0 展开、0 演化）。
2. **自动背景因子分解与 $O(\log n)$ `array1D` 外科手术切分（[`extractNonInteracting`](../CVLab/PlanarInteract.lean#L984)）**：递归剥离一切与对侧永不相交的 `AdmittedDAG`（如 $2^{256}$ `compileIndexBank 16 16`、$2^{40}$ 共享脉冲星总线）、`par` 兄弟子树，并对 `array1D` 用二分查找在 $O(\log n)$ 次 `ConeBox` 判定内将 $10^{15}$ 元阵列切成「未展开前缀 `[0, lo)` + 极小碰撞切片 `[lo, hi)` + 未展开后缀 `[hi, n)`」，不展开余下 $10^{15}-1$ 份拷贝。
3. **仅针对活跃碰撞变量的局部条件剥离（[`peelCond`](../CVLab/PlanarInteract.lean#L1309)）**：已被步骤 2 剥离的 $2^{256}$ 存储体变量完全不触碰；仅对真正参与碰撞的局部条件位分支，并经 `substVar` 同步代入对侧以消除不可达交叉分支。
4. **$O(1)$ 符号跳时与历史剥离（`TimeCone.safeHorizon` + [`ValidIExpr.advanceNorm`](../CVLab/PlanarInteract.lean#L728) + `splitAt`）**：跳至精确首次接近时刻 $H$；`advanceNorm` 在 $O(1)$ 内直接剥除第一阶段已收束的 `splitAt`/`localEvent` 前缀，暴露第一阶段涌现的 `par` 载体树，**零重演第一阶段与碰撞前历史**。
5. **有限核心局部沉降与次生反馈自闭环（[`settleCore`](../CVLab/PlanarInteract.lean#L1550)）**：仅在局部紧窗口内调用第 5 轮 `DynWorld.runMemoTicks` 分块演化至所有新载体两两 `disjointForever`；合并回背景 `bg` 时若发现涌现载体反向撞入原背景（`par? bg core = none`），自动触发 `bowtie bg core` 闭环处理并计入 `secondaryFeedbacks`。

核心可靠性定理 [`bowtie_sound`](../CVLab/PlanarInteract.lean#L1811)（及零缺陷瓦片桥接 [`bowtie_toCertifiedTile`](../CVLab/PlanarInteract.lean#L1828)）证明：只要 `bowtie cfg A B = .ok (C, st)`，则对**全部**外部环境 `env`、**全部**时刻 $t\in\mathbb{N}$ 与**全部**平面格点 $p\in\mathbb{Z}^2$，精确成立
\[
D(C) = D(A)\cup D(B), \qquad Q(C, \mathrm{env}, t, p) = T^t(D(A)\cup D(B))(p).
\]

## 3. 复现与 9 场景独立无限平面核验

```sh
lake build CVLab.PlanarTimeCone CVLab.PlanarInteract
set -o pipefail
lake env lean --run experiments/planar_interact.lean | PYTHONPATH=src python3 experiments/planar_interact.py
lake env lean experiments/planar_audit.lean
```

* 公理审计通过 `CVLab.PlanarCompose` 全部 **1,912** 条定理、`CVLab.PlanarSchedule` 全部 **1,393** 条定理，以及全 8 轮二维主线传递闭包 [`planar_audit.lean`](../experiments/planar_audit.lean) 共 **6,070** 条 `CVLab` 定理（零 `sorry`、零 `admit` 策略、零意外公理，仅依赖 `propext`、`Quot.sound`、`Classical.choice`）。
* [Lean 验证驱动](../experiments/planar_interact.lean)与[独立无限平面 Python 校对器](../experiments/planar_interact.py)逐格核验全部 **49 项检查**（9 次 `bowtie` 运算、20 项全平面有限校验、23 项局部/$10^{30}$/$10^{15}$/门电路窗口、5 项 $10^{50}$/$10^{51}$ 深未来载体校验、1 项预算不足结构化报错）：

| # | 场景 | 涌现与非展开 / 跳史机制 | `nodeCount` | `bgUnexp` | `skippedTicks` | `simT` | `probes` | `cBr` / `aSpl` / `fb` | 核验窗口与均摊 `nodeVisits` |
|---:|---|---|---:|---:|---:|---:|---:|---|---|
| 1 | `kickback_nw`（Life） | $\text{SE}\bowtie\text{SW}\to\text{NW}$ 涌现新速度方向 | 8 | 0 | 8 | 32 | 1,482 | 0 / 0 / 0 | 全平面 $t=0,13,26,83$ + $10^{50}+17$（1.45–3.00/格） |
| 2 | `honeyfarm_life` vs `annihilate_highlife` | 同初态 Life 24 格静止蜂巢环 vs HighLife 0 格全湮灭 | 5 / 5 | 0 / 0 | 34 / 34 | 48 / 32 | 4,938 / 2,250 | 0 / 0 / 0 | 全平面 $t=0,35,120$ + $10^{50}+17$（1.00–3.00/格） |
| 3 | `delayed_1e50_kickback` | 初距 $10^{50}$ 延迟碰撞，不重演碰撞前历史 | 10 | 0 | **$4\times 10^{50}+8$** | **32** | 1,482 | 0 / 0 / 0 | $t=0,10^{50},4\cdot 10^{50}+13/83,10^{51}+17$（1.32–3.00/格） |
| 4a | `cascade_stage2_eater` | 二级级联 $(A\bowtie B)\bowtie E$，零重演第一阶段 | 12 | 0 | 157 | **16** | 1,052 | 0 / 0 / 0 | 全平面 $t=0,13,60,161\text{ (14格)},220$ + $10^{50}+17$ |
| 4b | `cascade_stage2_1e50` | $10^{50}$ 远距二级级联，跳过 $4\times 10^{50}+157$ 代 | 13 | 0 | **$4\times 10^{50}+157$** | **16** | 1,052 | 0 / 0 / 0 | $4\cdot 10^{50}+161$（14 格吸收瞬态）+ $10^{51}+17$（2.00–3.00/格） |
| 5 | `secondary_feedback_eater` | `(par E A) ⋈ B` 涌现 NW 滑翔机反向撞入自身背景 `E` | 11 | 1 | 165 | 48 | 2,534 | 0 / 0 / **1** | 全平面 $t=0,13,60,161,220$ + $10^{50}+17$（1.03–3.00/格） |
| 6 | `lat1e30_hf`（再组合入指数晶格） | 将已收束 `A ⋈ B` 蜂巢环平铺为 $10^{15}\times 10^{15}=10^{30}$ 晶格 | **7** | — | — | — | — | — | 拷贝 `(314159265358, 271828182845)` 于 $t=0,35,10^{50}+17$（3.02–5.00/格） |
| 7 | `surgical_1e15_array` | 滑翔机击中 $10^{15}$ 元 `array1D` 中第 `#500,000,000,000` 份拷贝 | **14** | 6 | 128 | **16** | 1,436 | 0 / **1** / 0 | 拷贝 `#0`、`#5\times 10^{11}`（$t=0,135,10^{50}+17$）、`#10^{15}-1`（1.03–1.44/格） |
| 8 | `bank2p256_2p40_and_gate` | 未展开 $2^{256}$ 存储体 + $2^{40}$ 脉冲星总线 + 2 位物理 `AND` 门 | 865 | **852** | 34 | 48 | 4,938 | **3** / 0 / 0 | 全部 4 组赋值 $t=120$ + $10^{50}+17$ 门/库包/脉冲星（1.12–68.87/格） |
| 9 | `s9_tight_settle_budget` | 预算 `maxSettleTicks=5` 不足时干净返回诊断错误 | — | — | — | — | — | — | `bowtie: local collision did not settle within 5 ticks (maxSettleTicks=5)` |
