# 零模板在线周期载体发现与递归异步分治调度

[多簇自适应调度器](planar-cluster.md)此前依赖预编译的固定周期-4 形状目录（`SymKind` / `ShapeTable`），存在三项结构性限制：（1）遇到目录外构型（如脉冲星 pulsar、十五周期振荡子 pentadecathlon、MWSS/HWSS、Life Pi-七联骨牌末态的 6 格半红绿灯、以及轴对齐包围盒间距恰为 2 的 24 格蜂巢环 honeyfarm）便无法提取与收束；（2）宏观跳时与永久稳定定理受限于 4 代整数倍；（3）多个远端活跃源即使早已互不耦合，仍绑定在同一全局时钟上同步推进，快收束源无法提前按局部时钟完成跳时。

本轮工作彻底移除了固定形状模板目录与模 4 步长限制，建立**零模板在线载体认证器**与**递归异步分治调度器**，在 Life 与 HighLife 上对任意混合周期（$P=1,2,3,4,15$）、复合紧密灰烬以及多源异步混沌演化给出端到端内核正确性与全时间任意步长永久稳定证书。

成本模型声明：下文将单步规则探针显式拆分为活跃簇演化探针 `evolveProbes` 与在线周期探测探针 `detectProbes`（均精确统计每次 `stepSparse` 在 `(expand 1 m).size` 光晕上执行的单步规则求值次数）；`Std.TreeSet` 集合操作、Chebyshev-2 连通分量拆分、16 法向超平面划分、$O(|C|^2)$ 两两安全视野检查及 $10^{50}$ 级大整数算术均另计，不主张常数位操作。

## 1. 零模板在线动态载体认证与任意周期交叉相乘运动学

[在线动态载体与任意周期运动学](../CVLab/PlanarDynamic.lean)以通用稀疏掩码载体取代固定目录：

1. **任意正周期动态载体与零模板在线认证**：
   * [`DynCarrier`](../CVLab/PlanarDynamic.lean#L120) 直接记录有限稀疏掩码 `seed : Mask`、任意正周期 `period ≥ 1`、位移 `vel : Point`、精确周期方程 `evolve r period (maskConfig seed) = shift vel (maskConfig seed)` 与紧凑扫描包围盒 `[boxMin, boxMax]`；[`DynPlaced`](../CVLab/PlanarDynamic.lean#L225) 以 `(carrier, origin, phase)` 表示任意相位实例，并通过 `DynPlaced.jumpTicks (dt : Nat)` 以 $O(1)$ 整数除法与取模完成**任意单代步长 `dt`** 跳时（完全消除模 4 限制）。
   * [`detectCarrier`](../CVLab/PlanarDynamic.lean#L346) 与 [`detectPlaced`](../CVLab/PlanarDynamic.lean#L378) 在运行时将任意候选连通分量平移归一至局部原点（避免在 $10^{50}$ 大坐标上做探针演算），用 `stepSparse` 演化至多 `maxP` 代，检查尺寸过滤与精确平移相等 `maskEq next (maskShift vel seed)`，并在内核中直接构造认证完备的 `DynCarrier`/`DynPlaced`（[`detectCarrier_seed`](../CVLab/PlanarDynamic.lean#L359)、[`detectPlaced_eval`](../CVLab/PlanarDynamic.lean#L387)），同时如实累计探测耗费的规则探针数。
2. **任意混合周期的精确交叉相乘单代安全视野**：
   * **两两载体安全视野（[`dynPairSafeTicks`](../CVLab/PlanarDynamic.lean#L528)、[`dynPairSafeTicks_sound`](../CVLab/PlanarDynamic.lean#L545)）**：对任意周期 $P_A,P_B\ge 1$ 与相位 $p_A,p_B$，利用精确整数松弛项 `divMulLo`/`divMulHi` 两侧同乘 $L = P_A P_B > 0$，将相对位移与离散取整误差消为纯整数线性界；当 $v_A = v_B = 0$（任意混合周期的静物/振荡子对，如 $P=1,2,3,15$ 混排）时松弛项恒为零，间隙判据精确到单格（$>2$）。由此得到混合周期载体的任意步长跳时定理 [`dynAllPairs_jump_exact`](../CVLab/PlanarDynamic.lean#L615)。
   * **16 法向定向单代视野（[`dynEnvDirTicks`](../CVLab/PlanarDynamic.lean#L658)、[`dynEnvSafeTicks_sound`](../CVLab/PlanarDynamic.lean#L742)）**：结合通用界 $2\cdot\mathrm{dirBudget}(u,v,t)\le t\cdot\mathrm{two} + (2\cdot\mathrm{one}-\mathrm{two})$ 并同乘 $2P>0$，把 16 法向 `PlanarSupport` 方向支持门推广至任意奇/偶周期载体；对所有达到或超过方向速度极限的飞船（如滑翔机、LWSS、MWSS、HWSS）返回 `none`（永久逃逸）。

## 2. 复合反弹回退与递归异步分治调度器

[递归异步分治调度器](../CVLab/PlanarAsync.lean)在 `DynWorld high := { carriers : List (DynPlaced (rasterRule high)), clusters : List Mask }` 上建立三项核心机制：

1. **复合紧密灰烬反弹回退（[`DynWorld.discoverCarriers`](../CVLab/PlanarAsync.lean#L672)、[`discoverCarriers_eval`](../CVLab/PlanarAsync.lean#L700)）**：
   * 对每个活跃簇先做 Chebyshev-2 连通分量拆分并用 `detectPlaced` 批量认证；若若干已识别分量因轴对齐包围盒间距 $\le 2$（如 24 格蜂巢环 honeyfarm 中四只对角蜂巢虽细胞间距 $\ge 3$ 但包围盒间距仅 2）而被两两安全检查弹回，则将这些弹回分量合并为单簇并直接调用 `detectWholeClusters` 整簇认证为单个复合 `DynPlaced`，彻底消除“拆分—弹回—合并”的死循环。
2. **16 法向世界级 `PlanarSupport` 超平面划分与递归异步本地时钟**：
   * 与仅检查两两载体间距不同，[`worldDirHorizon`](../CVLab/PlanarAsync.lean#L1020) 与 [`worldDirHorizon_sound`](../CVLab/PlanarAsync.lean#L1025) 直接在两个子宇宙 `w₁, w₂` 之间应用 `directional_safe_horizon`（载体势界由 $O(1)$ 包围盒角点 `dynPlacedMinPot`/`dynPlacedMaxPot` 给出，无需物化掩码）。因此即使 `w₁` 与 `w₂` **内部各自发生剧烈混沌、碰撞或载体提取**，在认证视野 $H$ 内两者之间仍保持严格解耦。
   * [`trySplitNormal`](../CVLab/PlanarAsync.lean#L1081) 与 [`splitSubUniverse`](../CVLab/PlanarAsync.lean#L1186) 扫描全部 16 个规范法向与簇边界切点，以左右簇群中点划分载体归属，并由 [`splitSubUniverse_valid`](../CVLab/PlanarAsync.lean#L1194) 证明严格减少簇数与精确解耦。
   * [`DynWorld.runTicks`](../CVLab/PlanarAsync.lean#L1266) 采用字典序停机测度 `(rem, w.clusters.length)`：在多簇且解耦视野 $\mathrm{dt}\ge 8$ 时**先分裂后探测**（避免跨子宇宙重复深度扫描），分别在独立本地时钟上递归演化 `w₁` 与 `w₂`（快收束分支立即独立跳时，无需等待慢分支），随后经 `DynWorld.union` 合并并继续余下 `rem - dt` 代；活跃单簇按偶周期快速扫描（$\le 14$ 格、`min maxP 4`）与每 64 代深度扫描（$\le 56$ 格、`maxP`）推进。
3. **端到端任意步长精确性与全网格永久稳定桥接**：
   * [`DynWorld.runTicks_exact`](../CVLab/PlanarAsync.lean#L1382)（与原始掩码入口 [`DynWorld.runMask_exact`](../CVLab/PlanarAsync.lean#L1618)）证明对**任意目标代 $T\in\mathbb{N}$**（无需模 4）的整平面逐格精确性；[`DynWorld.runTicks_quiet_zero_probes`](../CVLab/PlanarAsync.lean#L1508) 保证静默态同时满足 `evolveProbes = 0` 与 `detectProbes = 0`。
   * **[`DynWorld.settled_forever`](../CVLab/PlanarAsync.lean#L1541)** 证明一旦 `runTicks high maxP N 0 w` 收束至 `clusters = []` 且 `dynAllPairsSafeTicks = none`，对**全部**未来单代偏移 $\mathrm{dt}\in\mathbb{N}$ 均有闭式整平面演化律
     $$
     \mathrm{evolve}(r,\ N+\mathrm{dt},\ w.\mathrm{eval}) = \mathrm{layer}\big(\mathrm{carriers}.\mathrm{map}(\cdot.\mathrm{jumpTicks}\ \mathrm{dt})\big).
     $$
   * **[`DynWorld.settledCertifiedTile`](../CVLab/PlanarAsync.lean#L1564)** 直接构造 `PlanarResidual.CertifiedTile ⟨rasterRule high, stepDur⟩`，支持**任意单代自适应步长函数** `stepDur : Nat → Nat`（完全解除第 3 轮的 $4\times\mathrm{cycleStep}$ 限制）。

## 3. 复现与实测结果

```sh
lake build CVLab.PlanarAsync
set -o pipefail
lake env lean --run experiments/planar_async.lean | PYTHONPATH=src python3 experiments/planar_async.py
```

Lean 依赖顺序：`PlanarCluster` → `PlanarDynamic` → `PlanarAsync`。验证结果：

* 公理审计核验 `CVLab.PlanarSchedule` 命名空间下全部 **1,259** 条定理（涵盖第 2、3、4 轮全部 7 个模块），零 `sorry`、零 `admit`，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* [Lean 零模板基准](../experiments/planar_async.lean)与[独立无限平面回放](../experiments/planar_async.py)（基于 `cvlab.life.step`）全部从原始 `Mask` 零模板启动，逐格核对全部 10 组非模 4 有限视野运行与 10 组 $10^{50}$ 级超大视野永久稳定运行：

### 3.1 零模板非模 4 有限视野整平面逐格校验（含朴素 `expand 1` 探针对比）

| 场景 | 规则 | 目标代 $T$ | `evolveProbes` | `detectProbes` | 合计（朴素对比） | 异步分裂 / 跳时 | 末态载体与在线发现周期 | 永久稳定 |
|---|---|---:|---:|---:|---:|---:|---|---:|
| `mixed_zoo_life`（6 种混合周期） | Life | $97$ | **0** | 2,156 | **2,156**（朴素 39,784，**省 94.6%**） | 5 / 9 | 6 个：`[2,2,3,4,4,15]`（Pulsar/Pentadecathlon/Toad/Beacon/MWSS/HWSS） | 是 |
| `mixed_zoo_high`（4 种混合周期） | HighLife | $97$ | **0** | 482 | **482**（朴素 14,312，**省 96.6%**） | 3 / 7 | 4 个：`[2,2,4,4]`（Toad/Beacon/MWSS/HWSS） | 是 |
| `pi_life`（原始 7 格 Pi-七联骨牌） | Life | $203$ | **63,112** | 21,540 | 84,652（朴素 69,883） | 0 / 1 | **11 个**：`[1×8, 2×3]`（含第 3 轮无法收束的 2 组 6 格半红绿灯） | 是 |
| `pi_high`（原始 7 格 Pi-七联骨牌） | HighLife | $203$ | **11,840** | 3,572 | **15,412**（朴素 15,648） | 0 / 1 | 2 个：`[1,1]` | 是 |
| `honeyfarm_life`（双滑翔机→蜂巢环） | Life | $123$ | **2,303** | 498 | **2,801**（朴素 9,727，**省 71.2%**） | 1 / 4 | **1 个**复合 24 格载体：`[1]`（反弹回退认证整环） | 是 |
| `honeyfarm_high`（同初态湮灭） | HighLife | $123$ | **986** | 535 | **1,521**（朴素 2,482，**省 38.7%**） | 1 / 4 | 0 个（整平面 0 活格） | 是 |
| `herschel_life`（原始 7 格 Herschel） | Life | $163$ | **20,389** | 7,333 | **27,722**（朴素 27,778） | **2** / 2 | 5 个：`[1,1,1,4,4]`（中途自动异步分裂出逃逸子区） | 是 |
| `herschel_high`（原始 7 格 Herschel） | HighLife | $163$ | **500** | 642 | **1,142**（朴素 4,910，**省 76.7%**） | 0 / 1 | 1 个：`[1]` | 是 |
| `async_multi_life`（3 源异步分治） | Life | $213$ | **83,826** | 29,137 | 112,963（朴素 110,436） | **5** / 7 | **17 个**：`[1×11, 2×3, 4×3]`（Pi+Herschel+反冲独立收束跳时） | 是 |
| `async_multi_high`（3 源异步分治） | HighLife | $213$ | **12,665** | 4,478 | **17,143**（朴素 27,873，**省 38.5%**） | **3** / 6 | **4 个**：`[1,1,1,4]` | 是 |

### 3.2 $10^{50}$ 级非模 4 超大视野永久稳定运行

全部 10 组场景在目标代 $T = 10^{50} + \{7, 123, 163, 203, 213\}$ 上均与上表有限视野运行的 `(evolveProbes, detectProbes)` **逐位完全相等**（稳定后跨越 $10^{50}$ 代耗费 **0 次新增演化探针与 0 次新增探测探针**），且全部返回 `clusters = []` 与 `foreverSafe = 1`：

* `huge_mixed_zoo_life` / `huge_mixed_zoo_high`（$T=10^{50}+7$）：`evolveProbes = 0`，`detectProbes = 2,156 / 482`，6 / 4 载体永久稳定；
* `huge_pi_life` / `huge_pi_high`（$T=10^{50}+203$）：`63,112 + 21,540` / `11,840 + 3,572`，11 / 2 载体永久稳定；
* `huge_honeyfarm_life` / `huge_honeyfarm_high`（$T=10^{50}+123$）：`2,303 + 498` / `986 + 535`，1 复合载体 / 0 活格永久稳定；
* `huge_herschel_life` / `huge_herschel_high`（$T=10^{50}+163$）：`20,389 + 7,333` / `500 + 642`，5 / 1 载体永久稳定；
* `huge_async_multi_life` / `huge_async_multi_high`（$T=10^{50}+213$）：`83,826 + 29,137` / `12,665 + 4,478`，异步分裂 5 / 3 次，跳时 8 / 7 次，17 / 4 载体永久稳定。

诚实权衡说明：在刚刚越过收束时刻的极短混沌视野上（如 Life Pi 在 $t=173$ 收束而目标仅 $T=203$、`async_multi_life` 目标仅 $T=213$），零模板在线探测支付的一次性 `detectProbes`（`21,540` / `29,137`）会使总探针短时略高于朴素稀疏演化；一旦目标代超过收束后约 50–90 代（乃至 $10^{50}$ 代），该一次性发现成本被永久零探针跳时完全摊销。若将已认证的 `DynCarrier` 缓存进运行时会话记忆表（避免对同形新灰烬重复试探）或将单步探测与 `stepSparseK` 前向轨迹复用，是进一步压低 `detectProbes` 的自然方向。
