# 二维结构表达式代数、共享因果 DAG 与 $O(\text{depth})$ 窗口解码

前五轮工作建立了无限二维平面的面积下界（`PlanarIndex`）、稀疏残差修补（`PlanarResidual`）、全方向安全跳时与自适应调度（`PlanarScheduler`、`PlanarCluster`）以及零模板自学习异步分治引擎（`PlanarDynamic`、`PlanarAsync`、`PlanarMemo`）。上述引擎已能在单次运行中收束混合周期动物园、多源混沌与原始 5 格 R-五联骨牌，但尚未提供可复用的**一等公民递归组合代数**与**显式共享表达式图（DAG）**：即同时支持平移、$D_4$ 对称、时间推进、并行叠加、$10^{15}$ 级一维/二维相移阵列、外部布尔变量选路、受认证的有限碰撞/长寿种反应基元，以及在不展开指数规模结构的前提下完成线性时间因果准入、$O(1)$ 符号跳时和停机有限窗口精确解码。

本轮工作在 [`CVLab/PlanarExpr.lean`](../CVLab/PlanarExpr.lean) 与 [`CVLab/PlanarDAG.lean`](../CVLab/PlanarDAG.lean) 中直接实现 [DESC.md](../DESC.md) 的计算表达式扩展要求：全定义确定性解码、停机有限窗口查询、显式共享保真、外部输入变量身份保持、代数改写可靠性、可干净失败的符号因果准入，以及严格分离的结构与查询成本度量。

成本模型声明：下文将**结构表示成本**（[`DagCost`](../CVLab/PlanarDAG.lean#L1027)：`nodeCount`、`edgeCount`、`varCount`、`paramBits`、`maxDenominator`）与**查询读出成本**（`queryPoint`/`queryWindow` 返回的显式 `nodeVisits`）分开报告；叶子节点的预处理相位帧缓存（`buildPhaseFrames`、`Reaction.preFrames`）、`Std.TreeSet` 查表与 $10^{50}$ 级大整数算术均另计，不并入 `nodeVisits`。

## 1. 四轴八边形速度锥与一等公民反应基元（`PlanarExpr`）

[`PlanarExpr.lean`](../CVLab/PlanarExpr.lean) 建立在四个核心构造之上：

1. **四轴线性速度锥（[`ConeAxis`](../CVLab/PlanarExpr.lean#L36)、[`ConeBox`](../CVLab/PlanarExpr.lean#L131)）**：
   * 沿四条轴 `axX = (1,0)`、`axY = (0,1)`、`axDiagP = (1,1)`、`axDiagM = (1,-1)` 以公共分母 `denom > 0` 记录线性包络 `[loOf ax + t * vLoOf ax, hiOf ax + t * vHiOf ax]`，支持最小公倍数合取 `union`、平移 `translate`、精确 $D_4$ 群作用 `transform`、时间前推 `advance` 与回溯 `rewind`。
   * [`disjointForever`](../CVLab/PlanarExpr.lean#L447)（[`disjointForever_sound`](../CVLab/PlanarExpr.lean#L505)）：检验两锥在某轴的初始间隔与相对速度非负（在 `axX`/`axY` 留 3 格、在对角轴留 5 格净空，保证 Chebyshev 距离 $> 2$），从而证明两构型在全部未来时刻 $t\in\mathbb{N}$ 永不交互且精确按位合并。
   * [`arrayAdmit`](../CVLab/PlanarExpr.lean#L561)（[`arrayAdmit_sound`](../CVLab/PlanarExpr.lean#L638)）与 [`arrayInvertIndex`](../CVLab/PlanarExpr.lean#L814)（[`arrayInvertIndex_exact`](../CVLab/PlanarExpr.lean#L848)）：对速度沿主轴一致（`vLo = vHi`）且步距严格大于净空带宽的任意长度 $n$（含 $n = 10^{15}$）相移阵列，一次性完成 $O(1)$ 全时间隔离认证，并在查询任意时空点 $(t,p)$ 时通过单次欧几里得整除精确反演唯一可能命中的副本下标 `k : Option Nat`。
2. **一等公民稳定反应基元（[`Reaction`](../CVLab/PlanarExpr.lean#L1237)）**：
   * 将第 5 轮 `DynWorld.runMemoMask` 在线认证并收束的任意有限碰撞或长寿种（如双滑翔机蜂巢环、反冲碰撞、HighLife Herschel）封装为可组合基元：含前稳态紧八边形扫描包络 `[preLo, preHi]`、$O(1)$ 前稳态帧缓存 `preFrames` 与稳态后永久解耦载体列表 `outputs`。
   * [`Reaction.ofMemoSettled`](../CVLab/PlanarExpr.lean#L1601) 与 [`Reaction.ofMemoSettledTight`](../CVLab/PlanarExpr.lean#L1703) 直接把第 5 轮零模板收束证书接入表达代数，其 `Reaction.coneBox` 精确保持稳态输出渐近速度锥（如静止灰烬反应 `vLo = vHi = 0`，从而允许直接铺成 $10^{15}\times 10^{15}=10^{30}$ 反应晶格！）。
3. **递归结构表达式与 16 条代数改写定理（[`PlanarExpr`](../CVLab/PlanarExpr.lean#L1732)）**：
   * 语法涵盖 `empty`、`carrier`、`reaction`、`trans`、`sym`、`advance`、`par`、`array1D`、`cond`（外部布尔变量 `v : Nat` 选路），具有全定义解码 [`eval`](../CVLab/PlanarExpr.lean#L1747)、变量集 [`vars`](../CVLab/PlanarExpr.lean#L1759) 与外部输入身份保持定理 [`eval_congr_vars`](../CVLab/PlanarExpr.lean#L1767)。
   * [`admit`](../CVLab/PlanarExpr.lean#L1802)（[`admit_inCone`](../CVLab/PlanarExpr.lean#L1823)）对所有 $2^{|\mathrm{vars}|}$ 外部环境同时作一次性符号因果准入，冲突时干净返回 `none`。
   * 全部 16 条内核改写可靠性定理：[`rewrite_par_comm`](../CVLab/PlanarExpr.lean#L1896)、[`rewrite_par_assoc`](../CVLab/PlanarExpr.lean#L1900)、[`rewrite_par_empty_left`](../CVLab/PlanarExpr.lean#L1904)、[`rewrite_par_empty_right`](../CVLab/PlanarExpr.lean#L1908)、[`rewrite_trans_zero`](../CVLab/PlanarExpr.lean#L1912)、[`rewrite_trans_add`](../CVLab/PlanarExpr.lean#L1916)、[`rewrite_sym_trans`](../CVLab/PlanarExpr.lean#L1920)、[`rewrite_sym_par`](../CVLab/PlanarExpr.lean#L1925)、[`rewrite_cond_same`](../CVLab/PlanarExpr.lean#L1929)、[`rewrite_advance_zero`](../CVLab/PlanarExpr.lean#L1933)、[`rewrite_advance_add`](../CVLab/PlanarExpr.lean#L1937)、[`rewrite_advance_trans`](../CVLab/PlanarExpr.lean#L1941)、[`rewrite_advance_sym`](../CVLab/PlanarExpr.lean#L1945)、[`rewrite_advance_cond`](../CVLab/PlanarExpr.lean#L1949)、[`rewrite_advance_carrier`](../CVLab/PlanarExpr.lean#L1953)、[`rewrite_advance_par`](../CVLab/PlanarExpr.lean#L1958) 与 [`rewrite_advance_array1D`](../CVLab/PlanarExpr.lean#L1974)。

## 2. 显式共享拓扑 DAG、$O(1)$ 符号跳时与 $O(\text{depth})$ 窗口解码（`PlanarDAG`）

[`PlanarDAG.lean`](../CVLab/PlanarDAG.lean) 将递归表达式提升为显式共享的拓扑数组图 [`PlanarDAG`](../CVLab/PlanarDAG.lean#L50)（每个节点只引用严格更早下标 `< i`，通过 [`DagBuilder`](../CVLab/PlanarDAG.lean#L1058) 与 [`PlanarDAG.ofExpr`](../CVLab/PlanarDAG.lean#L1138) 构造，包含二进制倍增 `addBinaryDouble`）：

* **共享保真与外部身份保持**：[`eval_eq_unroll`](../CVLab/PlanarDAG.lean#L155) 证明不展开的共享求值与完全展开为 `PlanarExpr` 树外延一致；[`eval_congr_vars`](../CVLab/PlanarDAG.lean#L256) 证明共享求值仅依赖线性遍历得到的 [`vars`](../CVLab/PlanarDAG.lean#L161)。
* **线性时间符号因果准入与 $O(1)$ 相位缓存**：[`PlanarDAG.admit`](../CVLab/PlanarDAG.lean#L422) 以 $O(|\text{nodes}|)$ 单遍扫描同时认证无环性与全节点四轴因果隔离，并为每个 `.carrier` 叶子一次性预计算全部 $P$ 个相位掩码（[`buildPhaseFrames`](../CVLab/PlanarExpr.lean#L1181) / [`queryWithFrames_exact`](../CVLab/PlanarExpr.lean#L1195)），产出 [`AdmittedDAG`](../CVLab/PlanarDAG.lean#L349)；隔离失败时返回 `none`。
* **$O(1)$ 符号时间推进**：[`AdmittedDAG.stepSymbolic`](../CVLab/PlanarDAG.lean#L656) 以新增 1 个节点、0 次规则探针将任意已准入 DAG 推进任意 `dt : Nat`（含 $10^{50}$），由 [`eval_stepSymbolic`](../CVLab/PlanarDAG.lean#L698) 证明精确。
* **停机 $O(\text{depth})$ 单点与有限窗口解码**：[`queryPoint`](../CVLab/PlanarDAG.lean#L871)（[`queryPoint_exact`](../CVLab/PlanarDAG.lean#L875)）与 [`queryWindow`](../CVLab/PlanarDAG.lean#L974)（[`queryWindow_exact`](../CVLab/PlanarDAG.lean#L978)）结合逐节点 `ConeBox.containsAt` 剪枝、`par` 短路、`cond` 选路、`arrayInvertIndex` 唯一反演与叶子 $O(1)$ 查帧，在不展开共享结构的前提下精确回答任意时空窗口查询并返回显式 `nodeVisits`。
* **通用零缺陷瓦片桥接**：[`AdmittedDAG.toCertifiedTile`](../CVLab/PlanarDAG.lean#L992) 将任意已准入 DAG 对任意外部环境 `env` 与任意自适应步长网格 `stepDur` 直接桥接为零缺陷 `PlanarResidual.CertifiedTile`。

## 3. 复现与实测结果

```sh
lake build CVLab.PlanarDAG
set -o pipefail
lake env lean --run experiments/planar_dag.lean | PYTHONPATH=src python3 experiments/planar_dag.py
```

Lean 依赖顺序：`PlanarMemo` → `PlanarExpr` → `PlanarDAG`。验证结果：

* 公理审计核验 `CVLab.PlanarCompose` 全部 **614** 条定理与 `CVLab.PlanarSchedule` 全部 **1,393** 条定理，零 `sorry`、零 `admit` 策略，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* [Lean 基准](../experiments/planar_dag.lean)与[独立无限平面 Python 校验器](../experiments/planar_dag.py)逐格核对全部 **23 组有限整平面验证**、**4 组因果准入负例拒绝**与 **4 组 $10^{30}$/$2^{40}@10^{50}$ 指数规模基准**（总耗时 ~55 秒）：

| 场景 | 类别 | 规则 | 目标代 $T$ | 窗口活格 | `nodeCount` | `varCount` | `maxDen` | `paramBits` | 总 `nodeVisits`（每格均值） |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `expr_mixed_lattice_life`（$3\times 4$ 混合周期晶格 $P\in\{2,3,15\}$） | 有限整平面 | Life | $53$ | 1,012 | 11 | 0 | 30 | 77 | 82,407（6.03） |
| `expr_rx_grid_mid_life`（$2\times 3$ 蜂巢反应 + $D_4$ 副本，碰撞中） | 有限整平面 | Life | $17$ | 70 | 7 | 0 | 1 | 58 | 37,215（4.77） |
| `expr_rx_grid_settled_life`（同上，收束后） | 有限整平面 | Life | $123$ | 168 | 7 | 0 | 1 | 60 | 37,131（4.75） |
| `expr_kick_bus_mid_life`（$1\times 3$ 对角反冲总线，碰撞中） | 有限整平面 | Life | $19$ | 30 | 3 | 0 | 4 | 40 | 25,656（2.16） |
| `expr_kick_bus_settled_life`（同上，发射滑翔机后） | 有限整平面 | Life | $123$ | 15 | 3 | 0 | 4 | 42 | 25,656（2.16） |
| `expr_herschel_mid_high` / `settled_high`（$2\times 2$ Herschel 晶格） | 有限整平面 | HighLife | $23$ / $163$ | 28 / 28 | 4 | 0 | 1 | 42 / 45 | 4,578（3.09） |
| `expr_param_env0..15_life`（4 变量共享 DAG，单次准入、全 16 赋值） | 参数化 16 赋值 | Life | $123$ | 0–121 | 19 | 4 | 60 | 101 | 48,065–48,646（4.27–4.32） |
| `reject_{overlap,headon,tight_stride,velocity_spread}`（4 组冲突） | 因果拒绝 | Life | — | — | — | — | — | — | 全部返回 `admit = none` |
| `exp_lattice_1e30_life`（$10^{15}\times 10^{15}=10^{30}$ 相移五联震荡子） | 指数规模 | Life | $10^{50}+17$ | 20 | **4** | 0 | 15 | 295 | 1,368（**3.56**） |
| `exp_reaction_1e30_life`（$10^{15}\times 10^{15}=10^{30}$ 蜂巢反应晶格） | 指数规模 | Life | $10^{50}+17$ | 24 | **4** | 0 | 1 | 304 | 1,540（**3.85**） |
| `exp_kickback_1e15_life`（$10^{15}$ 对角反冲滑翔机总线） | 指数规模 | Life | $10^{50}+17$ | 5 | **3** | 0 | 4 | 250 | 300（**3.00**） |
| `exp_binary_double_2p40_life`（深度 40 二进制倍增共享 DAG，$2^{40}$ 副本） | 指数共享 | Life | $10^{50}+2$ | 48 | **82** | 0 | 3 | 1,278 | 25,039（**86.64**） |
