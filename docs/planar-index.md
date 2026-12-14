# 二维平面接缝：上下文无关静态摘要的面积下界

这里证明的是**静态摘要下界**：对任意尺寸 $H\times K$，把 $H\cdot K$ 个独立比特打包到左半平面 $x<0$ 的有限矩形 $[-24K,-1]\times[0,16H)$ 内，规则是 Life 或 HighLife。在不知右半平面 $x\ge 0$ 内容的前提下，任何只看左半平面就必须确定统一时刻 $T=48K$ 接缝列 $x=0$ 读数的静态摘要，至少需要 $2^{HK}$ 个状态（即 $H\cdot K$ 比特，按接缝高度乘时间步的二维因果面积增长），即使右半平面上下文最多只有 19 个活格。

该下界只约束**不能在收到右侧上下文后重新读取左输入的静态摘要**；它**不是**交互式访问、稀疏查询或可跳时参考演化的下界。事实上，在同一族初态上，若右端先给出地址 $(j,k)$，左端只需回传 1 比特；配套的自适应稀疏残差修补也只需要与 $H,K,T$ 无关的常数次局部探针（见 [稀疏残差修补](planar-residual.md)）。

## 1. 物理读头与全尺寸 $H\times K$ 打包

[物理读头证书](../CVLab/PlanarIndexTile.lean)在无限二维平面上对 Life 与 HighLife 同时用内核位并行回放核验了三类局部构件：

* `data`：9 格向右 $c/2$ 飞船（每 4 代平移 $(+2,0)$），初态位于 $[-8,-1]\times[1,4]$，单周期轨迹留在 $[-8,1]\times[1,5]$。
* `latch`：静物门闩（Life 为 5 格，HighLife 为 7 格），固定在 $[0,3]\times[8,11]$。
* `clock`：向左 $c/2$ 飞船（Life 为 9 格，HighLife 为 12 格，每 4 代平移 $(-2,0)$），初态位于 $[8,12]\times[9,12]$，单周期轨迹留在 $[6,12]\times[8,12]$。

当可选的 `data` 飞船与 `latch ++ clock` 同步到达时，26 代内全部交互留在 $[-8,12]\times[0,12]$ 内，并在第 26 代永久稳定为静物 `settled`（`tile_settles`、`settled_fixed`），标记格 $(0,10)$ 恰等于该位布尔值 `on`（`marker`）。

[飞行与读头隔离](../CVLab/PlanarIndexFlight.lean)、[单道读取](../CVLab/PlanarIndexReader.lean)与[全尺寸网格](../CVLab/PlanarIndexGrid.lean)将单读头推广到任意 $H,K\in\mathbb{N}$：

* **同道槽位**：在 $[-24k, 0)$ 上以 24 列间距放置 $K$ 个可选 `packet`（`lane`）。任意两艘不同槽位的飞船横向间隙至少 15 格，在任意时刻两两 `Apart`，且非目标槽位与目标 `reader` 也在全部时刻保持 `Apart`（`reader_isolated`）。
* **多道并行**：沿纵轴以 16 行间距叠放 $H$ 条独立通道（`grid`），每条通道轨迹留在 $[16j,16j+12]$，相邻通道纵向间隙至少 4 格，在全部时刻两两 `Apart`。
* **稀疏右上下文**：`probe high j k` 仅由平移到第 $j$ 道的 `latch` 与位于 $+24k$ 列的 `clock` 组成，严格落在 $x\ge 0$ 且活格数恒至多 19（Life 14 格，HighLife 19 格，`probePoints_length`）。
* **统一时刻读出**（`grid_readout`、`grid_readout_uniform`）：由于 $48k+26\le 48K$ 对任意 $k<K$ 成立，取统一时刻 $T=48K$ 即可对全部地址 $(j,k)\in\mathrm{Fin}\,H\times\mathrm{Fin}\,K$ 同时得到

$$
\mathrm{evolve}(r,\ 48K,\ \mathrm{joinCols}\ 0\ (\mathrm{grid}\ M)\ (\mathrm{probe}\ j\ k))(0,\ 16j+10)=M(j,k).
$$

## 2. 上下文无关摘要下界与交互对比

[摘要下界](../CVLab/PlanarIndexLower.lean)在两种规则及任意 $H,K\in\mathbb{N}$ 上证明了四项下界与两项紧性/交互对照：

1. **有限状态数下界（`summary_states_lower`）**：任何在左支撑集 `SupportedLeft H K` 上定义、满足 `SeamSummary high H K N encode`（仅要求确定 $T=48K$ 时接缝列 $x=0$ 对最多 19 格右上下文的读数）的静态编码 `Config → Fin N`，必有 $2^{HK}\le N$。
2. **定长位宽下界（`summary_bits_lower`）**：若摘要输出为 `BitVec b`，必有 $HK\le b$。
3. **单格单时刻下界（`single_cell_states_lower`、`single_cell_bits_lower`）**：取 $H=1$，即使只要求在**单个固定格 $(0,10)$** 与**单个固定时刻 $T=48K$** 上准确预测，仍至少需要 $2^K$ 个状态（$K$ 比特）。
4. **特征维数下界（`feature_dimension_lower`）**：任何 $b$ 维布尔特征映射 `Config → (Fin b → Bool)`（涵盖 GF(2) 线性、仿射、多项式及任意非线性特征）只要能经由右侧上下文恢复接缝读数，必有 $HK\le b$。
5. **交互与紧性对照（`interactive_one_bit_reply`、`encodeMatrix_read`）**：在该 $H\times K$ 打包族本身上，$HK$ 比特恰好充要；但若允许右侧先发送地址 $(j,k)$，左端只需回传 1 比特即可得到同一精确读数。

## 3. 复现与独立核验

```sh
lake build CVLab.PlanarIndexLower
lake env lean experiments/planar_index.lean
set -o pipefail
lake env lean --run experiments/planar_index.lean | PYTHONPATH=src python3 experiments/planar_index.py
```

Lean 依赖顺序：`PlanarIndexTile` → `PlanarIndexFlight` → `PlanarIndexReader` → `PlanarIndexGrid` → `PlanarIndexLower`。验证结果：

* 公理审计核验了 `CVLab.PlanarIndex` 命名空间下 222 条定理，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* Lean 可执行脚本穷举核验了 $2\times 3$ 矩阵全部 64 组 `decodeMatrix`/`encodeMatrix` 往返编码，并向 Python 输出 140 组实机 `gridPoints` + `probePoints` 实例（含 Life 与 HighLife 的 $H=1,K=4$ 全穷举 128 组及 $H\in\{2,3,4\}$ 多道实例 12 组）。
* [独立平面模拟器](../experiments/planar_index.py)使用 `cvlab.life.step` 在无限平面上独立演化全部 140 组 Lean 导出实例及 40 组随机多道实例（共 180 组），全部通过左/右支撑检查与接缝标记读数比对。
