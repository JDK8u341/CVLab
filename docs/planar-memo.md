# 零模板自学习 $D_4 \times \text{相位}$ 轨道记忆化与跨子宇宙异步调度

第 4 轮 [零模板在线发现与异步分治调度](planar-async.md) 彻底去除了预编译形状目录，但在混沌演化期间会对同类新灰烬（如多只块、信号灯、各朝向滑翔机）及反复出现的非周期小火花重复运行 `detectPlaced`，导致短视野下的一次性 `detectProbes` 开销较高。

本轮工作在**保持零预置模板（初始会话状态 `MemoState.empty` 为全空）**的前提下，引入**自带证明的自学习 $D_4 \times \text{相位}$ 轨道记忆表**与**$D_4$ 闭合负缓存**，并将学习状态跨异步分治子宇宙串联传递。首次在**零预置模板**下实现原始 5 格 Conway R-五联骨牌（$T=1{,}123$ 及 $10^{50}+1{,}123$）全自动收束为 25 个永久解耦载体，且总探针（演化 + 探测）显著低于朴素稀疏演化。

成本模型声明：下文 `evolveProbes` 与 `detectProbes` 仍精确统计每次 `stepSparse` 在 `(expand 1 m).size` 光晕上执行的单步规则求值次数；`MemoTable.lookup` 与 `MemoTable.insertOrbit` 执行 0 次规则探针，`Std.TreeMap`/`Std.TreeSet` 查表与集合核对 `maskEq`、Chebyshev-2 拆分、16 法向划分及 $10^{50}$ 级大整数算术均另计。

## 1. 任意周期 $D_4$ 群闭合、轨迹复用与自带证明记忆表

[自学习记忆化异步引擎](../CVLab/PlanarMemo.lean)构建了四项零额外规则探针的代数闭合组件：

1. **任意周期 `DynCarrier` 的 $D_4$ 二面体群作用**：[`maskTransform`](../CVLab/PlanarMemo.lean#L37) / [`maskTransform_eval`](../CVLab/PlanarMemo.lean#L40) 与 [`DynCarrier.transform`](../CVLab/PlanarMemo.lean#L55) 将第 3 轮的 $D_4$ 对称群闭合推广至任意正周期 $P\ge 1$ 的稀疏掩码载体，耗时 0 规则探针。
2. **相位轨迹复用（[`detectCarrierTrace`](../CVLab/PlanarMemo.lean#L157)）**：在在线周期搜索过程中顺带记录已经求值完毕的相位快照列表 `List (PhaseSnap r seed C.period)`（含每相位的擦除证明 `exact : maskConfig mask = evolve r step (maskConfig seed)`），零额外 `stepSparse` 开销。
3. **自带证明的 $D_4 \times \text{相位}$ 轨道记忆表（[`MemoEntry`](../CVLab/PlanarMemo.lean#L177)、[`MemoTable.insertOrbit`](../CVLab/PlanarMemo.lean#L207)、[`MemoTable.lookup_sound`](../CVLab/PlanarMemo.lean#L257)）**：
   * 一旦 `detectCarrierTrace` 在线认证任意新载体（周期 $P$），`insertOrbit` 立刻沿全部 8 个 `Frame` 与 $P$ 个已算快照展开其整个 $D_4 \times \text{相位}$ 轨道（至多 $8P$ 种归一化形状），为每项写入在运行期被擦除的精确性证明 `MemoEntry.exact`，耗费 **0 次新增规则探针**。
   * 后续任意旋转、镜像或相移副本出现时，`MemoTable.lookup` 通过 $O(\log |\mathrm{tbl}|)$ 规范键查询与 `maskEq` 核对直接构造已认证的 `DynPlaced`，耗费 **0 次 `detectProbes`**。
4. **$D_4$ 闭合负缓存与跨子宇宙状态传递**：
   * [`NegSet.insertD4`](../CVLab/PlanarMemo.lean#L234) 对探测失败的非周期小火花同样作 8 个 $D_4$ 方向闭合缓存（分快速 `negFast` 与深度 `negDeep` 两级），避免反复试探同类混沌碎片，且跳过探测仅将分量留在 `clusters` 正常演化，不引入任何正确性风险。
   * [`DynWorld.discoverMemo`](../CVLab/PlanarMemo.lean#L614)（[`discoverMemo_eval`](../CVLab/PlanarMemo.lean#L647)）在每个 4 代步长均以 0 探针运行 `MemoTable.lookup`（实时剥离一切已学载体），仅在偶周期对未命中且不在负缓存中的未知形状运行在线学习，并对紧盒弹回分量执行记忆化复合回退。
   * [`DynWorld.runMemoTicks`](../CVLab/PlanarMemo.lean#L731) 在 16 法向世界级超平面异步分裂时，将左子宇宙学到的 `MemoState` 串联传入右子宇宙与合并后余段，使不同远端活跃源共享已学载体轨道；证明任意非模 4 目标代的整平面精确性（[`runMemoTicks_exact`](../CVLab/PlanarMemo.lean#L863)、[`runMemoMask_exact`](../CVLab/PlanarMemo.lean#L1033)）、静默双零探针（[`runMemoTicks_quiet_zero_probes`](../CVLab/PlanarMemo.lean#L1002)）、全时间永久稳定律（[`memo_settled_forever`](../CVLab/PlanarMemo.lean#L1040)）与任意步长自适应网格零缺陷桥接（[`memo_settledCertifiedTile`](../CVLab/PlanarMemo.lean#L1061)）。

## 2. 复现与实测对比（全部从 `MemoState.empty` 零模板启动）

```sh
lake build CVLab.PlanarMemo
set -o pipefail
lake env lean --run experiments/planar_memo.lean | PYTHONPATH=src python3 experiments/planar_memo.py
```

Lean 依赖顺序：`PlanarAsync` → `PlanarMemo`。验证结果：

* 公理审计核验 `CVLab.PlanarSchedule` 命名空间下全部 **1,368** 条定理，零 `sorry`、零 `admit`，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* [Lean 基准](../experiments/planar_memo.lean)与[独立无限平面回放](../experiments/planar_memo.py)逐格核对全部 11 组零模板有限视野运行与 8 组 $10^{50}$ 级超大视野运行：

| 场景 | 规则 | 目标代 $T$ | `evolveProbes` | `detectProbes`（对比第 4 轮） | 总探针 vs 朴素 `expand 1` | 命中 / 学得轨道 / 表项 | 异步分裂 / 末态载体 | 永久稳定 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `symmetry_swarm_life`（16 载体 $D_4\times\text{相位}$ 集群） | Life | $97$ | **0** | **712** | **712** vs 66,790（**省 98.9%**） | **12** / **4** / 23 | 15 / 16 | 是 |
| `mixed_zoo_life`（6 种混合周期） | Life | $97$ | **0** | 2,156（持平） | **2,156** vs 39,784（**省 94.6%**） | 0 / 6 / 77 | 5 / 6 | 是 |
| `pi_life`（原始 7 格 Pi-七联骨牌） | Life | $203$ | **62,052** | **11,484**（第 4 轮 21,540，**-46.7%**） | 73,536 vs 69,883（-5.2%） | **91** / 8 / 26 | 0 / 11 | 是 |
| `pi_high`（原始 7 格 Pi-七联骨牌） | HighLife | $203$ | **11,840** | **3,394**（第 4 轮 3,572） | **15,234** vs 15,648（**省 2.6%**） | 8 / 2 / 3 | 0 / 2 | 是 |
| `honeyfarm_life`（24 格蜂巢环） | Life | $123$ | **2,243** | **327**（第 4 轮 498，**-34.3%**） | **2,570** vs 9,727（**省 73.6%**） | 4 / 3 / 19 | 1 / 1 | 是 |
| `honeyfarm_high`（同初态湮灭） | HighLife | $123$ | **1,030** | **454**（第 4 轮 535） | **1,484** vs 2,482（**省 40.2%**） | 1 / 1 / 16 | 1 / 0 | 是 |
| `herschel_life`（原始 7 格 Herschel） | Life | $163$ | **20,277** | **6,914**（第 4 轮 7,333） | **27,191** vs 27,778（**省 2.1%**） | 24 / 4 / 21 | 2 / 5 | 是 |
| `herschel_high`（原始 7 格 Herschel） | HighLife | $163$ | **500** | 642 | **1,142** vs 4,910（**省 76.7%**） | 0 / 1 / 4 | 0 / 1 | 是 |
| `async_multi_life`（3 源跨子宇宙共享学习） | Life | $213$ | **82,764** | **18,452**（第 4 轮 29,137，**-36.7%**） | **101,216** vs 110,436（**省 8.3%**） | **124** / 10 / 44 | 5 / 17 | 是 |
| `async_multi_high`（3 源异步分治） | HighLife | $213$ | **12,775** | **4,224**（第 4 轮 4,478） | **16,999** vs 27,873（**省 39.0%**） | 10 / 4 / 23 | 3 / 4 | 是 |
| **`rpent_life`（原始 5 格 Conway R-五联骨牌，零模板！）** | Life | $1{,}123$ | **429,765** | 201,277 | **631,042** vs 735,101（**省 14.2%**） | **872** / **28** / 222 | **17** / **25** | **是** |

全部 8 组 $10^{50}$ 级超大视野运行（含 `huge_rpent_life` 至 $T=10^{50}+1{,}123$、`huge_symmetry_swarm_life`、`huge_mixed_zoo_life`、`huge_pi_life`、`huge_honeyfarm_life`、`huge_herschel_life`、`huge_async_multi_life`、`huge_async_multi_high`）在收束后跨越 $10^{50}$ 代均耗费 **0 次新增演化探针与 0 次新增探测探针**，且 `foreverSafe = 1`。特别地，原始 5 格 R-五联骨牌在零预置模板下，其纯演化探针 `429,765` 甚至低于第 3 轮手工构建 49 模板目录的 `441,932`（得益于在线学得临时灰烬与 17 次异步分治分裂）。
