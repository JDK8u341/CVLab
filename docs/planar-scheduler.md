# 方向安全跳时、永久逃逸载体与自适应事件调度器

[静态摘要下界](planar-index.md)与[稀疏残差修补](planar-residual.md)此前已建立二维接缝组合的双侧刻画，但 `PlanarIndexRepair` 中的三阶段检查点网格 `indexMesh high k extra` 仍依赖外部手写碰撞时刻 $48k$ 与持续时长 $26$。本轮工作将[全方向半平面支持门](planar-support.md)直接接入组合演化，在无需任何手写时间表的前提下，完成从**任意方向安全跳时**、**无限视野永久逃逸解耦**到**端到端自适应事件调度器**的整平面形式化证明与可执行验证。

成本模型声明：下文 `unitProbes` 仅统计 `stepSparse` 在活跃集光晕 `(expand 1 s).size` 上执行单步规则求值的次数；`Std.TreeSet` 集合操作、$10^{50}$ 级大整数坐标/时钟运算、$O(|C|^2)$ 两两安全视野扫描以及在 `active` 上匹配 7 类载体模板的扫描代价均另计，不主张常数位操作。

## 1. 任意有符号法向的安全跳时与渐近 4 倍优势

[方向安全视野](../CVLab/PlanarSupportHorizon.lean)将 `PlanarSupport.bound` 从规范八分区 $0\le p\le q$ 通过显式对称坐标架 `dirFrame u v` 提升到全体有符号整数法向 $(u,v)\in\mathbb{Z}^2$（`signed_above_bound`、`signed_below_bound`），并对任意两份二维构型 $X,Y$（允许无限或混沌）建立：

* **方向解耦定理（`directional_apart`、`directional_safe_horizon`）**：若 $X$ 位于半平面 $ux+vy\le a$、$Y$ 位于 $ux+vy\ge b$，且对全部 $t<T$ 满足 $2\,\mathrm{dirBudget}(u,v,t)+2(|u|+|v|)<b-a$，则 $X$ 与 $Y$ 在 $0\le t<T$ 内全程 `Apart`，且第 $T$ 代演化严格分解为 $\mathrm{evolve}(r,T,X\cup Y)=\mathrm{evolve}(r,T,X)\cup\mathrm{evolve}(r,T,Y)$。
* **闭式最大安全视野（`dirSafeHorizon`、`dirSafeHorizon_spec`）**：以整数除法闭式精确刻画满足上述不等式的最大步长 $T$，无需逐步试探。
* **16 法向有限掩码扫描（`maskSafeJump`、`maskSafeJump_sound`）**：对两份有限掩码在轴向、对角与马步共 16 个规范法向 `canonicalNormals` 上取最大安全步长，直接认证合并演化可分解。
* **相对正交切比雪夫光锥的渐近 4 倍优势（`diagonal_beats_chebyshev`）**：对间距为 $(d,d)$（$d\ge 4$）的两组活格，正交切比雪夫上界仅认证 $\lfloor(d-1)/2\rfloor$ 步，而沿对角法向 $(1,1)$ 的 `dirSafeHorizon 1 1 (2d)` 精确认证 $2d-5$ 步（例如 $d=100$ 时为 $195$ 步对比 $49$ 步）。

## 2. 逃逸速度载体与无限视野永久解耦

[载体逃逸定理](../CVLab/PlanarEscape.lean)定义通用周期平移载体结构 `Carrier r`（记录种子、周期、位移速度、单周期包围盒与 `flight`/`box_bound`/`signed_above` 引理），并证明全时间解耦定理 `escape_forever`：

> 对 Life 或 HighLife 中的任意偶数周期载体 $C$ 与任意有符号法向 $(u,v)$，只要 $C$ 在一个周期内的方向位移不低于 `PlanarSupport` 的全平面速度上界，即 $(P/2)\cdot\mathrm{two}(\mathrm{dirP},\mathrm{dirQ})\le u\cdot v_x + v\cdot v_y$，且初始领先任意构型 $X$（落在 $ux+vy\le a$ 内，允许无限或混沌）超过常数安全裕量，则对**全部** $t\in\mathbb{N}$ 均有 $\mathrm{Apart}(X_t,C_t)$ 与 $\mathrm{evolve}(r,t,X\cup C)=\mathrm{evolve}(r,t,X)\cup\mathrm{evolve}(r,t,C)$。

同一文件用内核位并行证书核验了 Life 与 HighLife 共用的 6 类具体载体（`gliderSECarrier`、`dataCarrier`、`clockCarrier`、`blockCarrier`、`latchCarrier`、`settledCarrier`），并导出显式常数逃逸门槛：

| 载体 | 法向 $(u,v)$ | 周期位移 | 永久逃逸门槛（相对 $ux+vy\le a$ 的任意构型 $X$） | 定理 |
|---|---|---|---|---|
| SE 滑翔机 `gliderSE` | $(1,1)$ | $(1,1)$ | $a+6 < x+y$ | `gliderSE_escapes_forever` |
| 向右 $c/2$ 飞船 `data` | $(1,1)$ | $(2,0)$ | $a+13 < x+y$ | `data_escapes_diag_pos` |
| 向右 $c/2$ 飞船 `data` | $(1,-1)$ | $(2,0)$ | $a+19 < x-y$ | `data_escapes_diag_neg` |
| 向左 $c/2$ 飞船 `clock` | $(-1,1)$ | $(-2,0)$ | $a+10 < -x+y$ | `clock_escapes_diag_pos` |

通过 `escapedCertifiedTile`，任意满足上述条件的逃逸载体与混沌残留直接构成任意自适应网格 `Mesh` 上的零缺陷 `CertifiedTile`，无缝桥接[稀疏残差修补](planar-residual.md)。

## 3. 端到端自适应事件调度器

[自适应调度器](../CVLab/PlanarScheduler.lean)将平面状态表示为 `World := { carriers : List Placed, active : Mask }`：已识别的周期-4 载体存放在 `carriers` 中以 $O(1)$ 周期公式推进（0 次规则探针），局部碰撞与未分类混沌残骸留在稀疏掩码 `active` 中用 `stepSparse` 精确推进。

调度器核心由五个内核验证环节闭环组成：

1. **广义周期安全视野（`Option Nat`，`none` 表示永久安全）**：
   * `pairSafeCycles`（`pairSafeCycles_sound`）利用两载体包围盒与速度差闭式给出精确两两安全周期数；
   * `activeCarrierSafeCycles`（`activeCarrierSafeCycles_sound`）沿 16 个规范方向调用 `PlanarSupport` 势界计算任意稀疏活跃集 `active` 与载体间的安全周期数——当载体逃离 `active` 时自动返回 `none`；
   * `allPairsSafeCycles`（`allPairs_evolve`、`allPairs_jump_exact`）无需额外去重前提即可认证整组载体的联合跳时。
2. **局部碰撞自动隔离（`World.partitionSafe`、`World.partitionSafe_spec`）**：每当某载体相对 `active` 或同伴的安全视野归零，仅将涉事载体剥离进 `active`，其余安全载体仍保持 0 探针推进（`World.stepCycle_exact`）。
3. **零探针宏观跳时（`World.macroJump`、`World.macroJump_exact`）**：只要 `active` 为空且 `allPairsSafeCycles` 至少为 1 周期，立即一次性跳过全部安全周期（可直跳 $10^{50}$ 周期）。
4. **自动载体识别与逃逸剥离（`World.extractCarriers`、`World.extractCarriers_eval`）**：在 `active` 中自动匹配 7 类标准相位模板（`settledOn`、`settledOff`、`block`、`latch`、`gliderSE`、`data`、`clock`）；凡满足与剩余残骸至少 1 周期安全的模板立即回收到 `carriers`，且始终保持 `World.eval` 逐格恒等。当前仅识别这 7 类规范相位模板，其余残骸自动留在 `active` 中精确演化，不影响整平面正确性。
5. **整平面端到端正确性与零探针静默界**：
   * `World.runCycles_exact` 与 `World.run_exact` 证明对**任意**目标代 $T\in\mathbb{N}$（不必是 4 的倍数）与任意 `World`，输出掩码与无限二维平面上 Life / HighLife 的真实演化逐格相等；
   * `World.runCycles_quiet_zero_probes` 证明任意静默分离构型无论 $T$ 多大均至多 1 次宏观跳时、0 次单元探针；
   * `indexWorld` 与 `indexWorld_eval` 直接将任意 $H\times K$ 打包网格与右端探针送入调度器，全程**不传入任何碰撞时刻或持续时长参数**。

## 4. 复现与实测结果

```sh
lake build CVLab.PlanarScheduler
lake env lean experiments/planar_scheduler.lean
set -o pipefail
lake env lean --run experiments/planar_scheduler.lean | PYTHONPATH=src python3 experiments/planar_scheduler.py
```

Lean 依赖顺序：`PlanarSupportHorizon` → `PlanarEscape` → `PlanarScheduler`。验证结果：

* 公理审计核验 `CVLab.PlanarSchedule` 命名空间下全部 **372** 条定理，零 `sorry`、零 `admit`，仅依赖标准公理 `propext`、`Quot.sound`、`Classical.choice`。
* [Lean 基准](../experiments/planar_scheduler.lean)与[独立无限平面回放](../experiments/planar_scheduler.py)（基于 `cvlab.life.step`）核对全部 4 组方向安全视野、10 组有限视野整平面逐格演化与 6 组 $10^{50}$ 级超大视野调度运行：

### 4.1 方向安全跳时 vs 正交切比雪夫上界

| 实例 | 两掩码相对位置 | 16 法向 `maskSafeJump`（步） | 正交切比雪夫上界（步） | Python 逐代独立校验 |
|---|---|---:|---:|---|
| `diag_8` | $(0,0)$ vs $(8,8)$ | **11** | 3 | Life & HighLife 逐代通过 |
| `diag_20` | $(0,0)$ vs $(20,20)$ | **35** | 9 | 符合 $2d-5$ vs $\lfloor(d-1)/2\rfloor$ |
| `diag_100` | $(0,0)$ vs $(100,100)$ | **195** | 49 | 符合渐近 4 倍比 |
| `knight_8_16` | $(0,0)$ vs $(8,16)$ | **19** | 7 | Life & HighLife 逐代通过 |

### 4.2 自适应事件调度器实测（有限视野与 $10^{50}$ 超大视野）

| 场景 | 规则 | 目标代 $T$ | `unitProbes` | `macroJumps` | 跳过周期数 | 自动提取数 | 末态活跃格 / 载体数 | 说明 |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `quiet_ships` | Life / HighLife | $80$ | **0 / 0** | 1 / 1 | 20 / 20 | 0 / 0 | 0 / 3 | 3 艘分离飞船单次跳时 |
| `index_off` ($2\times 3$) | Life / HighLife | $156$ | 625 / 836 | 2 / 2 | 35 / 35 | 0 / 1 | 0 / 4, 0 / 5 | 零手写时刻；Life 湮灭清空，HighLife 提取静物块 |
| `index_on` ($2\times 3$) | Life / HighLife | $173$ | 1,963 / 1,819 | 2 / 2 | 37 / 38 | 2 / 2 | 0 / 4 | 含 $T\bmod 4=1$ 余步；自动重提静物与邻道飞船 |
| `staggered_two` | Life / HighLife | $220$ | 2,152 / 2,353 | **3 / 3** | 45 / 46 | 1 / 2 | 0 / 2, 0 / 3 | 两次错时碰撞（$t=48,144$）+ 旁观滑翔机，三段跳时 |
| `escape_rpent` | Life | $40$ | 3,311 | 0 | 0 | **2** | 33 / 2 | 初态全在 `active`；自动剥离 2 艘逃逸飞船，仅演化混沌 R-五联骨牌 |
| `escape_rpent` | HighLife | $40$ | **236** | **1** | 7 | **2** | 0 / 2 | 剥离 2 艘飞船后，R-五联骨牌在 HighLife 自行消亡并触发尾段宏观跳时 |
| `huge_quiet` | Life / HighLife | $4\times 10^{50}$ | **0 / 0** | 1 / 1 | $10^{50}$ | 0 / 0 | 0 / 3 | 零探针单次跳时 |
| `huge_index_off` ($3\times 4$) | Life / HighLife | $4\times 10^{50}+192$ | 925 / 986 | 2 / 2 | $10^{50}+44$ | 1 / 2 | 0 / 6, 0 / 7 | 零手写时刻；接缝读出 0 精确无误 |
| `huge_index_on` ($3\times 4$) | Life / HighLife | $4\times 10^{50}+192$ | 1,527 / 1,517 | 2 / 2 | $10^{50}+42,43$ | 1 / 1 | 0 / 6 | 零手写时刻；接缝读出 1 精确无误 |
