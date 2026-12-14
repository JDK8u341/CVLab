# 二维组合演化：认证瓦片、稀疏接缝发现与自适应残差修补

[静态摘要下界](planar-index.md)表明，任意二维左半平面在不知右侧上下文时，静态摘要不能压缩到 $H\cdot K$ 比特以下。这里构建另一侧的**组合式上界**：不再丢弃瓦片内部，而是保留可查询的参考时空轨迹，并把真实演化表示为“参考轨迹 XOR 有限稀疏残差掩码”。当瓦片彼此远离或接缝无分歧时，可沿任意长检查点跳时且耗费 **0 次探针**；仅在真正产生分歧的有限局部光锥内执行稀疏修补。

成本模型声明：以下**探针（macro probe）**指在网格一步转移上对一个输出格求值一次；`Std.TreeSet` 操作、大整数坐标运算以及大步长宏观探针的内部代价均另计，不主张常数位操作。

## 1. 认证瓦片代数与多检查点精确修补

[基础残差微积分](../CVLab/PlanarResidual.lean)与[组合与探针守恒](../CVLab/PlanarResidualCompose.lean)建立了以下一般结构（不限于 Life/HighLife，适用于任意局部规则与任意检查点网格 `Mesh`）：

* **`CertifiedTile m`**：把任意参考时空轨迹 `trace : Trace` 与每个检查点的精确有限缺陷掩码 `defects : Nat → Mask` 绑定（`p ∈ defects n ↔ defect m trace n p = true`）。物理精确演化自动成为零缺陷瓦片（`CertifiedTile.exactEvolution`）。
* **`Atlas` 拼接封闭性（`CertifiedTile.stitch`、`CertifiedTile.stitchPair`）**：把一族 `CertifiedTile m` 按任意时空归属映射 `owner : SpacetimeSite → ι` 拼接后，只继承各子瓦片归属区内的缺陷，并在暴露的分歧端口集合 `ports` 上重算缺陷，结果仍是 `CertifiedTile m`，可递归嵌套拼接。
* **多检查点端到端精确性（`residual_exact`、`residual_exact_clean`）**：递推残差流 `residual` 在每个检查点只对上一步残差的 `expand (m.duration n)` 邻域求值，在任意检查点 $N$ 精确恢复物理时刻 `m.time N` 的整平面演化；将其合回参考轨迹即可得到零缺陷的愈合瓦片（`CertifiedTile.heal`）。
* **零探针跳时与重同步（`quiet_run_zero_probes`、`resync_tail_zero`）**：初值无残差且无缺陷的前缀无论 `duration` 多大，均耗费 0 次探针；一旦碰撞后残差在检查点 $K$ 清零且后续无新缺陷，所有后续检查点永久耗费 0 次探针。
* **缺陷—探针守恒下界（`defect_work_balance`、`resolved_step_probes_ge`）**：对任意 $N$ 步运行，总缺陷数满足 $\mathrm{totalDefects}(N)\le \mathrm{totalResidual}(N)+\mathrm{totalProbes}(N)$；未保留在残差里的缺陷必须被探针覆盖。

## 2. 自动稀疏接缝发现与无切口稀疏叠加

[稀疏瓦片与自动端口发现](../CVLab/PlanarResidualSparse.lean)为带有限活跃支撑 `active : Nat → Mask` 的瓦片 `SparseTile m` 解决了“自动定位初始接缝缺陷”问题：

1. **任意时空切口的自动端口发现（`boundaryPorts`、`SparseTile.stitch`）**：由 `mismatchMask` 自动筛选两瓦片真正不等的活跃格点，再过滤出跨越归属边界的输出格，证明对 `Atlas.Port` 完备（`boundaryPorts_complete`），规模至多 $(2d+1)^2\cdot|\mathrm{mismatch}|$。
2. **垂直半平面领圈过滤（`halfPlanePorts`、`SparseTile.stitchHalfPlane`）**：对固定切线 $x=\mathrm{cut}$，先将分歧集裁到宽度 $2d$ 的领圈 $[\mathrm{cut}-d,\mathrm{cut}+d)$。只要两半平面分歧点均不在领圈内，端口集自动为空（`halfPlanePorts_empty_of_clear`），零缺陷零探针。
3. **无切口稀疏叠加代数（`SparseTile.compose`）**：对任意静默规则（$r(\mathrm{false},0)=\mathrm{false}$，涵盖 Life 与 HighLife），两份 `SparseTile` 直接按位或叠加，只需在两膨胀足迹的交集 `overlap` 上重算缺陷，其余缺陷直接继承；当两份零缺陷瓦片的活跃集间距大于 $2d$ 时，叠加结果零缺陷（`compose_defect_free`）。

## 3. 同一 $H\times K$ 打包族上的精确分离

[桥接定理](../CVLab/PlanarIndexRepair.lean)把 `PlanarResidual` 直接应用到[静态下界](planar-index.md)的同一组 $H\times K$ 打包网格 + 稀疏右探针上，构造三阶段自适应网格 `indexMesh high k extra`：

* **阶段 1（$0\to 1$，步长 $48k$）**：所有组件在飞行期间两两 `Apart`，缺陷与残差均为空，**0 次探针**。
* **阶段 2（$1\to 27$，26 个单步）**：参考轨迹在目标通道切换到最终静物 `settled`，仅在 $1\to 2$ 产生一份有限初始缺陷；稀疏残差修补全程留在平移后的 $[-8,12]\times[16j,16j+12]$ 碰撞盒内，第 27 检查点自动清零重同步（`(res 27).size = 0`）。
* **阶段 3（$27\to 28$，步长 `extra`，可取任意大整数如 $10^{100}$）**：重同步后零缺陷跳时，**0 次探针**。

Lean 核验证明（`index_repair_exact`、`index_repair_probes_eq_local`、`index_repair_probes_le`）：对**任意** $H,K,j,k,\mathrm{extra}$ 及任意矩阵 `bits`，整平面演化精确无误，接缝读出恰为 `bits j k`，且总探针数恒等于仅依赖 `(high, bits j k)` 的常数 `collisionProbes`（内核证明上界 $\le 25\times 345 = 8{,}625$）。

## 4. 复现与实测结果

```sh
lake build CVLab.PlanarIndexRepair
lake env lean experiments/planar_residual.lean
set -o pipefail
lake env lean --run experiments/planar_residual.lean | PYTHONPATH=src python3 experiments/planar_residual.py
```

Lean 依赖顺序：`PlanarResidual` → `PlanarResidualCompose` → `PlanarResidualSparse` → `PlanarIndexRepair`。验证结果：

* 公理审计核验 `CVLab.PlanarIndex` 与 `CVLab.PlanarResidual` 下全部 472 条定理，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* [Lean 实验](../experiments/planar_residual.lean)与[独立无限平面回放](../experiments/planar_residual.py)逐格核对全部 12 组完整演化（并检验 $k=\mathrm{extra}=10^{100}$ 的自适应时钟算术）：

| 实验 | 规则 | 配置 / 步数 | 初始/总端口或交集 | 缺陷数 | 总探针数 | 末步残差 |
|---|---|---|---:|---:|---:|---:|
| 局部碰撞修补 | Life | `on = 0`，26 步 | — | 17 | **801** | 0（重同步） |
| 局部碰撞修补 | Life | `on = 1`，26 步 | — | 27 | **1,735** | 0（重同步） |
| 局部碰撞修补 | HighLife | `on = 0`，26 步 | — | 20 | **903** | 0（重同步） |
| 局部碰撞修补 | HighLife | `on = 1`，26 步 | — | 32 | **1,692** | 0（重同步） |
| 半平面领圈拼接 | Life / HighLife | `quiet_seam`，8 步 | 0 / 0 | 0 / 0 | **0 / 0** | 0 / 0 |
| 半平面领圈拼接 | Life / HighLife | `active_seam`，26 步 | 146 / 170 | 19 / 23 | 674 / 946 | 4 / 4 |
| 无切口稀疏叠加 | Life / HighLife | `quiet_superpose`，8 步 | 0 / 0 | 0 / 0 | **0 / 0** | 0 / 0 |
| 无切口稀疏叠加 | Life / HighLife | `active_superpose`，26 步 | 3 / 25 | 2 / 15 | 727 / 866 | 13 / 13 |
