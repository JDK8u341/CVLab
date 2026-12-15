# 有类型组合综合编译器与 `PlanarIndex` 存储体单叶精确编译

第 1 轮（[`PlanarIndexLower`](planar-index.md)）证明了任意 $H\times K$ 打包左半平面族 `PlanarIndex.grid high H K bits` 在上下文无关静态摘要下至少需要 $2^{HK}$ 个状态；第 6 轮（[`PlanarDAG`](planar-dag.md)）建立了带四轴速度锥与外部变量选路的共享结构图引擎。本轮 [`CVLab/PlanarSynth.lean`](../CVLab/PlanarSynth.lean) 将整条二维研究主线收束为统一的**有类型组合综合编译器**，同时把全部 $2^{HK}$ 个状态编译进单个 1 叶共享 `AdmittedDAG`，并允许任意活跃探测碰撞与多级工厂电路在同一因果图中自由复合。

成本模型声明：下文将**结构表示成本**（`DagCost`：`nodeCount`、`varCount`、`maxDenominator`、`paramBits`）与**查询读出成本**（`nodeVisits`）分开报告；叶子相位帧缓存（`buildPhaseFrames`）、前稳态碰撞帧缓存（`readerReaction` 的 `buildPreFrames`）、`Std.TreeSet` 查找及 $10^{50}$ 级大整数运算均另计，不并入 `nodeVisits`。

## 1. 认证 `PlanarIndex` 基元与全维度 $H\times K$ 单叶存储体编译

1. **直接提升的内核认证基元**：
   * [`dataCarrier`](../CVLab/PlanarSynth.lean#L273)（[`eval_dataCarrier`](../CVLab/PlanarSynth.lean#L276)）与 [`settledCarrier`](../CVLab/PlanarSynth.lean#L304)（[`eval_settledCarrier`](../CVLab/PlanarSynth.lean#L307)）无需重新运行在线周期发现，直接将第 1 轮内核证书提升为可复用的 `DynPlaced` 载体（周期 4 东行数据包、周期 1 稳态读出静物）。
   * [`readerReaction`](../CVLab/PlanarSynth.lean#L359)（[`eval_readerReaction`](../CVLab/PlanarSynth.lean#L415)、[`readerReaction_readout`](../CVLab/PlanarSynth.lean#L421)）将任意槽位 `k` 的探测碰撞封装为一等公民 `Reaction`，自带已证明的 $O(1)$ 前稳态帧缓存 `buildPreFrames`，在全部未来时刻保持在 $y\in[0,12]$ 内，并于第 $48k+26$ 代精确收束到 `settledCarrier high on`（`(0, 10) = on`）。
2. **全维度保证准入的 $H\times K$ 存储体编译器（[`indexBankDag`](../CVLab/PlanarSynth.lean#L474)、[`compileIndexBank`](../CVLab/PlanarSynth.lean#L1153)）**：
   * 通过平衡二叉树共享构造，将整个 $2^{HK}$-态 `PlanarIndex.grid high H K` 族编译为**仅含 1 个共享 `dataCarrier` 叶子**、$O(HK)$ 个节点、$HK$ 个显式外部变量（[`packEnv`](../CVLab/PlanarSynth.lean#L430)）与 $O(\log H + \log K)$ 查询深度的 `AdmittedDAG`（全定义计算函数，对任意 $H, K \in \mathbb{N}$ **无需动态回退、永不失败**）。
   * [`compileIndexBank_eval`](../CVLab/PlanarSynth.lean#L1189) 与 [`compileIndexBank_query`](../CVLab/PlanarSynth.lean#L1197) 证明：对全部 $H, K$、全部 $2^{HK}$ 组比特矩阵 `bits`、任意时刻 $t \in \mathbb{N}$ 及任意坐标 $p \in \mathbb{Z}^2$，该单叶 DAG 的查询结果与 `PlanarIndex.grid high H K bits` 的无限平面演化逐格恒等。

## 2. 高层有类型组合综合语言与可靠编译器（`Spec`）

[`Spec`](../CVLab/PlanarSynth.lean#L1208) 提供面向二维元胞自动机电路与大规模阵列的高层组合原语：`empty`、`carrier`、`reaction`、`place`、`orient`（$D_4$ 群）、`advance`、`bus`、`grid2D`、`gated`、`choose`、`par` / [`compose`](../CVLab/PlanarSynth.lean#L1228)、`binaryDouble`、`indexBank` 与 `probedLane`：

* **结构化诊断编译（[`Spec.compile`](../CVLab/PlanarSynth.lean#L1473)）**：经 [`Spec.toDAG`](../CVLab/PlanarSynth.lean#L1298) 降为共享 `PlanarDAG` 并执行线性时间四轴符号因果准入；成功时返回内核认证的 `AdmittedDAG`，失败时返回定位到具体失败节点编号与算子类型的诊断错误（`Causal admission failed at node i (op)`）。
* **端到端编译可靠性（[`Spec.compile_sound`](../CVLab/PlanarSynth.lean#L1483)）**：一旦 `s.compile = .ok A`，则对**任意**外部环境 `env : Nat → Bool`、任意时刻 $t\in\mathbb{N}$ 与任意坐标 $p\in\mathbb{Z}^2$，`A.eval env = s.eval env` 且 `(A.queryPoint env t p).1 = evolve (rasterRule high) t (s.eval env) p`。

## 3. 复现与实测结果

```sh
lake build CVLab.PlanarSynth
set -o pipefail
lake env lean --run experiments/planar_synth.lean | PYTHONPATH=src python3 experiments/planar_synth.py
```

* 公理审计核验 `CVLab.PlanarCompose` 全部 **1,292** 条定理与 `CVLab.PlanarSchedule` 全部 **1,393** 条定理（零 `sorry`、零 `admit` 策略，仅依赖 `propext`、`Quot.sound`、`Classical.choice`）。
* [Lean 基准](../experiments/planar_synth.lean)与[独立无限平面 Python 校验器](../experiments/planar_synth.py)逐格核对全部 **25 项校验**（12 项有限整平面 + 6 项 $10^{50}$ 指数/深未来窗口 + 4 项 $10^{50}$ 远期探测读出 + 3 项结构化诊断拒收）：

| 场景 | 类别 | 规则 | 目标代 $T$ | 窗口活格 | `nodeCount` | `varCount` | `maxDen` | `paramBits` | `nodeVisits`（均值） |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `bank_life_3x4_{empty,full,checker,diag}` | 有限整平面（4 赋值） | Life | $53$ | 0 / 144 / 72 / 48 | 38 | 12 | 4 | 177 | 21,264–21,684（6.41–6.54） |
| `bank_life_3x4_exp_1e50` | 深未来包查询 | Life | $10^{50}+17$ | 12 | 38 | 12 | 4 | 338 | 1,079（7.49） |
| `bank_high_2x5_{alt,full}` | 有限整平面（2 赋值） | HighLife | $77$ | 60 / 120 | 32 | 10 | 4 | 143 | 14,709–14,888（5.87–5.94） |
| `bank_high_2x5_exp_1e50` | 深未来包查询 | HighLife | $10^{50}+23$ | 12 | 32 | 10 | 4 | 303 | 968（6.72） |
| `bank_life_16x16_2p256_1e50`（$2^{256}$ 态单叶存储体） | 指数状态空间 | Life | $10^{50}+17$ | 12 | **770** | **256** | 4 | 6,129 | 2,028（**14.08**） |
| `mixed_probed_bank_{mid,set}_life`（2 活跃探测道 + $2\times 3$ 存储体） | 有限碰撞中 / 收束后 | Life | $60$ / $130$ | 55 / 22 | 26 | 6 | 4 | 148 / 150 | 48,689 / 59,012（5.76 / 5.67） |
| `mixed_life_lane{0,1}_1e50` + `bank_pkt_1e50` | 远期读出 + 移动包 | Life | $10^{50}+17$ | `(0,10)=1,(0,26)=0` / 12 | 26 | 6 | 4 | 309 | **3 / 7**（点）；1,429（9.92） |
| `mixed_probed_bank_{mid,set}_high`（同上，HighLife） | 有限碰撞中 / 收束后 | HighLife | $60$ / $130$ | 62 / 30 | 26 | 6 | 4 | 158 / 160 | 48,682 / 59,004（5.76 / 5.66） |
| `mixed_high_lane{0,1}_1e50` + `bank_pkt_1e50` | 远期读出 + 移动包 | HighLife | $10^{50}+17$ | `(0,10)=1,(0,26)=0` / 12 | 26 | 6 | 4 | 319 | **3 / 7**（点）；1,429（9.92） |
| `spec_circuit_env{10,01}_life`（多级 `grid2D+bus+choose+gated`） | 有限整平面双分支 | Life | $123$ | 292 / 324 | 19 | 2 | 15 | 153 | 75,402 / 75,230（6.02 / 6.01） |
| `spec_factory_2p30_1e50`（$2^{30}$ 倍增 + $8\times 8$ 库 + $10^{24}$ 晶格） | 单次综合指数工厂 | Life | $10^{50}+19$ | 72 | **262** | **64** | 60 | 2,202 | 14,614（**50.57**） |
| `err_{overlap_probed,tight_bus,headon_carriers}` | 诊断拒收（3 项） | Life | — | — | — | — | — | — | 精确报节点 `2 (par)` / `1 (array1D)` / `5 (par)` |
