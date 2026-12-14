# 对称群闭合载体库、多连通簇解耦与自然长寿构型的永久稳定证书

[自适应事件调度器](planar-scheduler.md)此前解决了“无手写时间表”的跳时调度问题，但仍存在两项结构性限制：（1）自动提取只覆盖 7 类固定朝向与固定相位的模板，无法识别一般自然碰撞产生的新方向滑翔机或常见静物/振荡子；（2）全部活跃残骸共享单一全局 `active` 掩码，因此无法用单条半平面把位于多个活跃源**凸包内部**的载体或灰烬剥离出来。

本轮工作从群作用与多簇空间分解两方面突破上述限制，并在无限二维平面上对 Life 与 HighLife 的典型长寿构型（含原始 5 格 Conway R-五联骨牌至 $T=4\times 10^{50}+1{,}120$ 代）给出端到端内核正确性与全时间永久稳定证书。

成本模型声明：下文 `unitProbes` 仅统计 `stepSparse` 在各活跃簇光晕 `(expand 1 m).size` 上执行单步规则求值的次数；`Std.TreeSet`/`Std.TreeMap` 集合与查找表操作、Chebyshev-2 连通分量拆分、16 法向簇包络计算、$O(|C|^2)$ 两两安全视野扫描及 $10^{50}$ 级大整数算术均另计，不主张常数位操作。

## 1. $D_4$ 对称群作用、相位提升与自然灰烬载体库

[对称与相位载体库](../CVLab/PlanarSymmetry.lean)对任意 Life/HighLife 载体 `Carrier r` 一次性证明了三类通用闭合算子，无需对旋转或相移副本重复运行 `decide +kernel`：

* **$D_4$ 平面二面体群作用（`Carrier.transform`）**：复用 `PlanarSupport.Frame`（全部 8 种轴交换与符号翻转），结合 `frameRead_add`、`frameRead_moore`、`frameBox_bound` 与 `evolve_reindex`，把任意 `Carrier r` 映射到 8 个朝向，自动给出新速度 `f.place C.vel` 与精确包围盒 `frameBoxMin`/`frameBoxMax`。
* **通用时间相位提升（`Carrier.shiftPhase`）**：通过稀疏演化 `evolveMask` / `evolveSeed` 与 `finitePattern_evolveSeed`，将任意 `Carrier r` 提升至任意相位 $s<P$，保持周期与速度不变并自动给出有效周期包围盒。
* **周期倍增（`Carrier.doublePeriod`）**：将周期-2 振荡子（如信号灯 `blinker`）自动并入统一周期-4 调度框架。

同一文件用内核位并行证书核验了自然灰烬基础库（`blinker`、`beehive`、`loaf`、`boat`、`tub`、`pond` 及 Life 专用 6 格 `ship`），并由内核直接刻画了一条细微规则差异：

> 6 格 `ship`（`[(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)]`）在 Life（`B3/S23`）中是静物，但其中心死格 `(1,1)` 恰有 **6** 个活邻居，在 HighLife（`B36/S23`）下第 1 代即触发 `B6` 出生，因而不是 HighLife 静物（`shipSeed` 对两条规则作显式区分）。

由此生成的统一目录 `SymKind` 暴露 $O(1)$ 纯整数投影 `SymKind.vel`/`boxMin`/`boxMax`（[`vel_eq`](../CVLab/PlanarSymmetry.lean#L360)、[`boxMin_eq`](../CVLab/PlanarSymmetry.lean#L411)、[`boxMax_eq`](../CVLab/PlanarSymmetry.lean#L415)，避免运行时重复求值 `evolveSeed`），并通过规范包围盒平移查找表 `ShapeTable`（Life 共 **49** 种、HighLife 共 **51** 种互异规范形状）配合精确集合核对 `maskEq` 实现 $O(\log |\mathrm{table}|)$ 零信任匹配（[`matchComponent_sound`](../CVLab/PlanarSymmetry.lean#L561)）。

## 2. 多连通簇空间解耦、批量提取与永久稳定定理

[多簇自适应调度器](../CVLab/PlanarCluster.lean)将平面状态推广为 `ClusterWorld := { carriers : List SymPlaced, clusters : List Mask }`：

1. **逐簇 16 法向包络与多簇解耦**：
   * 活跃簇之间两两使用 `maskSafeJump ≥ 4` 认证 1 周期解耦（`clustersPairSafe`、[`clusters_evolve_four`](../CVLab/PlanarCluster.lean#L428)），每个活跃簇独立演化且仅在间距低于安全阈时按需合并（`insertCluster`、`coalesceClusters`）。
   * 每个活跃簇预计算 16 法向势包络 `clusterEnvelope`（[`clusterEnvelope_sound`](../CVLab/PlanarCluster.lean#L127)），载体与活跃簇之间的安全性按**逐簇包络**独立检验（[`envCarrierSafeCycles_sound`](../CVLab/PlanarCluster.lean#L206)）。因此，即使载体严格位于多个远端混沌簇的**凸包内部**，仍可分别用相反法向认证 0 探针解耦。
2. **精确 Chebyshev-2 连通分量拆分与同时批量提取**：
   * [`splitComponents`](../CVLab/PlanarCluster.lean#L306) 以泛洪将每个活跃簇拆分为 Chebyshev-2 连通分量，并证明并集逐格恒等（[`splitComponents_eval`](../CVLab/PlanarCluster.lean#L309)）。
   * [`ClusterWorld.extractAll`](../CVLab/PlanarCluster.lean#L805) 一次性对全部分量查表识别，同时把相对剩余未识别簇与同伴安全的全部已知载体批量移入 `carriers`（[`extractAll_eval`](../CVLab/PlanarCluster.lean#L861)）。这同时解决了两类经典情形：（a）混沌爆发期间向外飞离的任意方向/相位滑翔机被实时剥离，后续不再耗费规则探针；（b）当整片灰烬全部稳定（哪怕多块静物互相包裹在凸包内部且仅相距 3 格）时，全部分量在单次扫描中同时迁入 `carriers` 并清空 `clusters`。
3. **端到端精确性与全时间永久稳定证书**：
   * [`ClusterWorld.runCycles_exact`](../CVLab/PlanarCluster.lean#L930) 与 [`ClusterWorld.run_exact`](../CVLab/PlanarCluster.lean#L1092) 证明对任意目标代 $T\in\mathbb{N}$ 的整平面逐格精确性；[`ClusterWorld.runCycles_quiet_zero_probes`](../CVLab/PlanarCluster.lean#L972) 保持静默零探针保证；[`World.toClusterWorld_eval`](../CVLab/PlanarCluster.lean#L1116) 完整兼容第 2 轮 `World` 与 `indexWorld`。
   * **[`ClusterWorld.settled_forever`](../CVLab/PlanarCluster.lean#L1001)**（无限时间渐近定理）：一旦 `runCycles high tbl N w` 到达 `clusters = []` 且 `symAllPairsSafeCycles carriers = none`，则对**全部**未来周期 $Q\in\mathbb{N}$ 直至无穷均有闭式整平面演化公式
     $$
     \mathrm{evolve}(r,\ 4(N+Q),\ w.\mathrm{eval}) = \mathrm{layer}\big(\mathrm{carriers}.\mathrm{map}(\cdot.\mathrm{jumpCycles}\ Q)\big).
     $$
   * **[`ClusterWorld.settledCertifiedTile`](../CVLab/PlanarCluster.lean#L1024)** 直接把任意已稳定的 `ClusterWorld` 桥接为 `PlanarResidual` 上任意 4 倍步长自适应网格 `Mesh` 的零缺陷 `CertifiedTile`。

## 3. 复现与实测结果

```sh
lake build CVLab.PlanarCluster
set -o pipefail
lake env lean --run experiments/planar_cluster.lean | PYTHONPATH=src python3 experiments/planar_cluster.py
```

Lean 依赖顺序：`PlanarScheduler` → `PlanarSymmetry` → `PlanarCluster`。验证结果：

* 公理审计核验 `CVLab.PlanarSchedule` 命名空间下全部 **931** 条定理（涵盖第 2、3 轮全部 5 个模块），零 `sorry`、零 `admit`，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* [Lean 基准](../experiments/planar_cluster.lean)与[独立无限平面回放](../experiments/planar_cluster.py)（基于 `cvlab.life.step`）逐格核对全部 8 组有限视野演化与 9 组 $10^{50}$ 超大视野永久稳定运行：

### 3.1 有限视野整平面逐格校验（含朴素稀疏 `expand 1` 探针对比）

| 场景 | 规则 | 目标代 $T$ | `unitProbes`（朴素对比） | 宏观跳时 / 跳过周期 | 自动提取数 | 峰值簇数 | 末态簇 / 载体数 | 永久稳定 | 说明 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `rpent_life`（原始 5 格 R-五联骨牌） | Life | $1{,}120$ | **441,932**（朴素 733,604，**省 39.8%**） | 1 / 4 | **199** | **6** | 0 / **25** | 是 | 零提示；实时剥离 6 艘各向逃逸滑翔机并在 $t=1{,}104$ 批量收束全部 19 块灰烬 |
| `redirect_glider`（长距双滑翔机反冲） | Life / HighLife | $120$ | **457** / **457** | **2 / 27** | 1 / 1 | 1 / 1 | 0 / 1 | 是 | 跳时入场 → 碰撞生成 `(-1,-1)` 滑翔机并自动提取 → 跳时离场 |
| `herschel`（原始 7 格 Herschel） | Life | $160$ | **20,229**（朴素 27,481，省 26.4%） | 1 / 8 | 12 | 2 | 0 / 5 | 是 | 自动剥离 2 艘滑翔机 + 2 块静物 + 1 艘 `ship` |
| `herschel`（原始 7 格 Herschel） | HighLife | $160$ | **380**（朴素 4,820，**省 92.1%**） | 1 / 37 | 1 | 1 | 0 / 1 | 是 | 第 3 周期即收束为 1 个 `loaf` 并跳过余下 37 周期 |
| `pi_highlife`（原始 7 格 Pi-七联骨牌） | HighLife | $200$ | **11,712** | 1 / 24 | 6 | 1 | 0 / 2 | 是 | 自动收束为 2 块 `block` 并跳时 |
| `nonconvex_hull`（非凸包多簇解耦） | Life | $40$ | 5,460 | 0 / 0 | 2 | **2** | 2 / **4** | — | 两侧 Herschel 保持 2 独立簇；凸包内 `block`+`blinker` 全程 0 探针且已剥离 2 艘滑翔机 |
| `nonconvex_hull`（非凸包多簇解耦） | HighLife | $40$ | **760**（恰为 $2\times 380$） | 1 / 7 | 2 | **2** | 0 / **4** | 是 | 两侧独立收束为 2 个 `loaf`，凸包内 2 个载体全程 0 探针 |

### 3.2 $10^{50}$ 级超大视野永久稳定运行

| 场景 | 规则 | 目标代 $T$ | `unitProbes` | 宏观跳时 | 跳过周期数 | 末态簇 / 载体 | 永久稳定 / 读出 |
|---|---|---:|---:|---:|---:|---:|---|
| `huge_rpent_life`（原始 5 格） | Life | $4\times 10^{50}+1{,}120$ | **441,932**（稳定后 0 新增探针） | 1 | $10^{50}+4$ | 0 / 25 | 永久稳定 |
| `huge_redirect_glider`（初距 $2\times 10^{50}$） | Life / HighLife | $8\times 10^{50}+40$ | **457** / **457** | **2** / **2** | $2\times 10^{50}+7$ | 0 / 1 | 永久稳定 |
| `huge_herschel`（原始 7 格） | Life / HighLife | $4\times 10^{50}+160$ | **20,229** / **380** | 1 / 1 | $10^{50}+8,\ 10^{50}+37$ | 0 / 5,\ 0 / 1 | 永久稳定 |
| `huge_index_off` ($3\times 4$) | Life / HighLife | $4\times 10^{50}+192$ | 1,313 / 1,406 | 2 / 2 | $10^{50}+43$ | 0 / 6,\ 0 / 7 | 永久稳定，读出 0 |
| `huge_index_on` ($3\times 4$) | Life / HighLife | $4\times 10^{50}+192$ | 1,915 / 1,937 | 2 / 2 | $10^{50}+41,\ 42$ | 0 / 6,\ 0 / 7 | 永久稳定，读出 1 |

注：当前 `splitComponents` 采用 Chebyshev-2 连通分量拆分，因此紧邻距离恰为 2 的复合构型（如蜂巢环 honeyfarm 或红绿灯 traffic light 的近邻振荡子对）会作为单个未拆分分量保留在 `clusters` 中精确演化；将其识别为单一周期载体或改用更细间距拆分并在碰撞安全检查后合并，是后续自然扩展方向。
