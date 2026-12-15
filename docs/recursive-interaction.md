# 仿射等距递归交互动力学与 Hickerson 物理接口 30 类不可压缩下界

本轮同步推进最高研究目标的**第二主线**（开放接口的精确物理必要性与不可压缩下界）与**第三主线**（章程 §6 的一般性仿射等距递归交互动力学、$O(1)$ 直接求值与自动递推发现）：

* [`CVLab/RecursiveInteraction.lean`](../CVLab/RecursiveInteraction.lean)：在 $D_4 \ltimes \mathbb{Z}^2$ 全仿射等距群上建立统一的递归交互动力学定理 `AffineRecChain`，给出 $O(\log k)$ 群快速幂 `AffineIso.iterFast` 与通用 $O(1)$ 直接时空单点求值器 `AffineRecChain.fastQuery`，并在**同一套定理**下一次性实例化三类横跨**飞船 / 静物 / 振荡子**目标与**$180^\circ$ 旋转 / 骑士斜移平移 / 反向滑移反射**等距的真实二维反应链（含章程 §6 精确反冲链 $T^{28}(X_n)=R(X_{n-1})$、Life/HighLife 双规则通用块拉移链与双规则分离定理）。
* [`experiments/recursive_interaction.py`](../experiments/recursive_interaction.py)：实现零手写公式的**自动仿射等距递推发现与分离证书校验器**（0.92 秒自动发现 5 族认证递推链），独立无限平面逐格核验全部 86,601 个时空查询点与 $n=10^{50}$ 级 $O(1)$ 直接求值，并导出可直接导入 Golly/LifeViewer 的 RLE。
* [`CVLab/InterfaceMinimality.lean`](../CVLab/InterfaceMinimality.lean)：将第 9 轮的 30 类二部团接口商上界推进为**无限 Conway Life 平面上的精确零松弛物理最小性定理**——内核证明 Bell 132 条边对物理 $T^3=S_{(-1,0)}$ 返回的**100% 物理必要性**（全部 2,784 条非边在接缝内区均物理失败），进而证明底接口与顶接口**任何**保持全局物理 $c/3$ 飞船合法性的编码至少需要 **30 类**（与第 9 轮 30 类上界严格吻合）。

---

## 1. 一般仿射等距递归交互定理与 $O(1)$ 直接求值（`RecursiveInteraction.lean`）

### 1.1 统一数学公式（$D_4 \ltimes \mathbb{Z}^2$）

复用 [`PlanarSupportGate.lean`](../CVLab/PlanarSupportGate.lean) 的二面体群 `Frame`、[`PlanarSymmetry.lean`](../CVLab/PlanarSymmetry.lean) 的 `evolve_reindex` 与 [`PlanarIndexFlight.lean`](../CVLab/PlanarIndexFlight.lean) 的 `layer_evolve`/`merge_evolve`/`Apart`，构造全仿射等距群 `AffineIso`（$p \mapsto \mathrm{offset} + f(p)$）并证明：

1. **各向同性演化交换律** [`AffineIso.applyCfg_evolve`](../CVLab/RecursiveInteraction.lean#L224)：对任意 $R \in D_4 \ltimes \mathbb{Z}^2$ 与任意各向同性规则 $r$，$T^t(R(X)) = R(T^t(X))$。
2. **$O(\log k)$ 精确群快速幂** [`AffineIso.iterFast_eq`](../CVLab/RecursiveInteraction.lean#L179)：二进制平方幂 `iterFast` 与 `iter` 逐项相等，可在 $\sim 170$ 次群乘内计算 $R^{10^{50}}$。
3. **统一排队载波公式**：设周期载波 $B_0$ 满足 $T^P(B_0) = S_{v_B}(B_0)$，单次基础碰撞满足 $T^P(A \cup B_0) = R(A)$。定义第 $j$ 枚排队载波：
   \[
   G_j := R^j\big(S_{-j\cdot v_B}(B_0)\big),\qquad
   X_n := A \cup \bigcup_{j=0}^{n-1} G_j.
   \]
   对**任意** $R \in D_4 \ltimes \mathbb{Z}^2$ 与**任意** $j \in \mathbb{N}$，恒有统一移位律 [`AffineRecChain.queued_step`](../CVLab/RecursiveInteraction.lean#L281)：
   \[
   T^P(G_{j+1}) = R(G_j).
   \]
   只要单周期内（$0 \le t < P$）活跃碰撞区 $A \cup B_0$ 与各排队载波 $G_j$ 两两满足 `Apart`，即可在**无需按等距类型分情况**的前提下一次推出：
   * **单周期递推律** [`AffineRecChain.chain_step_period`](../CVLab/RecursiveInteraction.lean#L359)：$\forall n \ge 1,\; T^P(X_n) = R(X_{n-1})$；
   * **任意 $k$ 步跳时律** [`AffineRecChain.chain_iter_period`](../CVLab/RecursiveInteraction.lean#L371)：$\forall k \le n,\; T^{kP}(X_n) = R^k(X_{n-k})$；
   * **全坍缩终态律** [`AffineRecChain.chain_complete`](../CVLab/RecursiveInteraction.lean#L391)：$\forall n,\; T^{nP}(X_n) = R^n(A)$；
   * **通用 $O(1)$ / $O(\log n)$ 直接单点求值定理** [`AffineRecChain.fastQuery_exact`](../CVLab/RecursiveInteraction.lean#L451)：配备周期局部帧表与 $O(1)$ 空间下标反演器 `candJ` 后，$\forall n, t, p,\; \mathrm{fastQuery}(n, t, p) = T^t(X_n)(p)$，可在不模拟 $n$ 次碰撞的情况下直接查询 $n=10^{50}$ 级递归链的任意时空坐标。

### 1.2 同一套定理下的三族真实二维反应实例化

| 实例化家族 | 目标类型 $A$ | 仿射等距 $R \in D_4 \ltimes \mathbb{Z}^2$ | 周期 $P$ 与队列步长 | 适用规则与分离 | 核心 Lean 定理 |
|---|---|---|---|---|---|
| **`KickbackRot180`**（章程 §6 精确原题） | SE 滑翔机（飞船） | **$180^\circ$ 旋转** $R(x,y)=(6-x,8-y)$（$R^2=\mathrm{id}$，无限乒乓） | $P=28$, $v=(7,-7)$ | Conway Life 成立；**HighLife 破坏**（`B6` 改变碰撞） | [`kickback_recurrence`](../CVLab/RecursiveInteraction.lean#L747)、[`kickback_complete`](../CVLab/RecursiveInteraction.lean#L753)、[`kickback_query_exact`](../CVLab/RecursiveInteraction.lean#L783)、[`kickback_highLife_breaks`](../CVLab/RecursiveInteraction.lean#L827) |
| **`BlockPullTrans`**（双规则通用） | $2\times 2$ 方块（静物） | **骑士斜移平移** $R(x,y)=(x+1,y+2)$ | $P=12$, $v=(3,3)$ | **Conway Life 与 HighLife 同时成立**（多态 `high : Bool`） | [`blockPull_recurrence`](../CVLab/RecursiveInteraction.lean#L969)、[`blockPull_complete`](../CVLab/RecursiveInteraction.lean#L976)、[`blockPull_query_exact`](../CVLab/RecursiveInteraction.lean#L1003) |
| **`BlinkerGlideRefl`**（定向反转振荡子） | 3 格 Blinker（周期-2 振荡子） | **对角滑移反射** $R(x,y)=(y,x+2)$（$\det R=-1$） | $P=16$, $v=(4,4)$ | Conway Life 成立；**HighLife 破坏** | [`blinkerGlide_recurrence`](../CVLab/RecursiveInteraction.lean#L1144)、[`blinkerGlide_complete`](../CVLab/RecursiveInteraction.lean#L1150)、[`blinkerGlide_query_exact`](../CVLab/RecursiveInteraction.lean#L1175)、[`blinkerGlide_highLife_breaks`](../CVLab/RecursiveInteraction.lean#L1207) |

### 1.3 自动仿射等距递推发现（`experiments/recursive_interaction.py`）

不输入任何手写 $(R, P, v)$ 公式，仅给定候选目标集（`block`/`blinker`/`loaf`/`glider_se`）与滑翔机载体，脚本自动在 $D_4 \ltimes \mathbb{Z}^2$ 中搜索 $T^P(A \cup B_0) = R(A)$、自动反推载波位移 $\Delta_P(B_0)$、自动按需要沿 $-v_4$ 退后载波间距并核验 `Apart` 分离证书，**0.92 秒**自动发现 **5 族**认证递推链：
1. `block_translation_p12`（Life & HighLife 双规则，骑士斜移 $(1,2)$）
2. `blinker_glide/reflection_p16`（Life，对角滑移反射 $(y, x+2)$）
3. `glider_se_rot180_p24`（Life，较章程 §6 的 $P=28$ 更紧凑的 $P=24$ $180^\circ$ 旋转乒乓链，$R(x,y)=(5-x,7-y)$，$v=(6,-6)$！）
4. `loaf_translation_p32`（Life，$(1,3)$ 斜率拉移面包静物）
5. `loaf_glide/reflection_p36`（Life，水平轴滑移反射 $(x-1,-y)$ 交替翻转面包）

---

## 2. Hickerson 接缝物理必要性与 30 类接口不可压缩下界（`InterfaceMinimality.lean`）

第 9 轮 [`HickersonAutoGrammar.lean`](../CVLab/HickersonAutoGrammar.lean) 证明了 54 个非终组件可无损压缩为 **30 个底接口类**、54 个非始组件可无损压缩为 **30 个顶接口类**（[`biclique_quotient_counts`](../CVLab/HickersonAutoGrammar.lean#L501)），且同类可跨像素替换而不破坏全局 $T^3=S_{(-1,0)}$（[`biclique_context_subst`](../CVLab/HickersonAutoGrammar.lean#L516)）。

本轮在 [`CVLab/InterfaceMinimality.lean`](../CVLab/InterfaceMinimality.lean) 中直接于**无限 Conway Life 平面**上证明了严格匹配的**零松弛物理下界**：

1. **Bell 132 条边的物理必要性 / 完备性**（[`hickerson_edge_physically_necessary`](../CVLab/InterfaceMinimality.lean#L825)）：
   * 对全部 $54\times 54 - 132 = 2{,}784$ 对非边 $(a, b)$（满足 $\neg\mathrm{finishes}(a)\land\neg\mathrm{starts}(b)$），复用 [`RowBits.lean`](../CVLab/RowBits.lean) 的位并行 `updateRowBits` 在 Lean 4 内核中以 32 位隔离通道 SIMD 并行推进 3 代（零查表见证），核验每一非边在严格落于接缝内区 $[-h(a)+3, h(b)-4]$ 的行 $y \in \{0, -1, 1, -2\}$ 上满足 $\mathrm{rowStep3}(a,b,y) \neq \mathrm{pairRow}(a,b,y) \ggg 1$。
   * 由此证明：无论前后文 `pre`、`suf` 与摆放原点 `origin` 如何选取，只要无限平面构型 `alphabet.render origin (pre ++ a :: b :: suf)` 满足物理返回方程 $T^3(X)=S_{(-1,0)}(X)$，则必有 `edge a b`！
2. **全组件双向可达性**（[`hickerson_all_accessible`](../CVLab/InterfaceMinimality.lean#L999)、[`hickerson_all_coaccessible`](../CVLab/InterfaceMinimality.lean#L1010)）：全部 63/63 个组件均位于至少一艘完整合法的 Hickerson $c/3$ 飞船上（无死节点或不可补全节点）。
3. **底接口与顶接口的精确 30 类物理不可压缩下界**（[`hickerson_bot_interface_min_30`](../CVLab/InterfaceMinimality.lean#L1103)、[`hickerson_top_interface_min_30`](../CVLab/InterfaceMinimality.lean#L1151)）：
   * **任意**编码函数 `code : Label → Fin k`，只要它在 54 个非终组件上保持完整拼接词在无限 Conway Life 平面上的物理 $T^3=S_{(-1,0)}$ 合法性，就**必然满足 $30 \le k$**。
   * 对偶地，54 个非始组件上的**任意**顶接口编码若保持物理 $T^3=S_{(-1,0)}$ 合法性，亦**必然满足 $30 \le k$**。
   * 结合第 9 轮 30 类上界，严格确立了 Hickerson $c/3$ 文法双侧接口容量的精确紧值 $\min = \max = 30$。

---

## 3. 成果七层原创性分类（对照章程 §7）与诚实边界

| 成果项 | 所属层次（章程 §7） | 与已有方法对照及诚实边界说明 |
|---|---|---|
| $D_4\ltimes\mathbb{Z}^2$ 通用仿射等距递归定理 `AffineRecChain` 与 $O(1)$ 直接求值器 | **第 4 层**（新的受限类定理）+ **第 2 层**（已知反应的形式化验证） | 单次碰撞本身（滑翔机反冲、`block` 拉移、`blinker` 翻转等）属于 Life 社区已知的经典 glider-synthesis / Herschel 文献常见反应，**不宣称为新发现物理反应**；增量贡献在于用一条与等距类型无关的通用定理统一旋转/平移/滑移反射三类递归链，并在内核证明 $O(1)$ / $O(\log n)$ 任意 $(n,t,p)$ 直接精确求值（含 $n=10^{50}$） |
| 自动仿射等距递推发现与分离证书生成器（`recursive_interaction.py`） | **第 5 层（原创性未确认）** | 常规脚本（如 `gencols`/`CatForce`）搜索单次碰撞；本脚本将碰撞搜索与 $D_4\ltimes\mathbb{Z}^2$ 等距识别、$G_j=R^j(S_{-j\Delta}B_0)$ 自动综合及周期分离证书校验串联，0.92 秒自动发现 5 族递推链（含比章程 §6 更紧的 $P=24$ 反冲链） |
| Bell 132 边物理必要性与 Hickerson 30 类物理不可压缩下界 | **第 4 层**（新的受限类定理：物理语义下的精确最小接口界） | 抽象图上的 Myhill-Nerode 极小化属第 1 层标准理论；本证明跨越了「抽象图非边 $\to$ 无限二维 Life 平面物理 $T^3\neq S_{(-1,0)}$」的鸿沟，证明任何保持真实物理飞船返回性的接口编码都无法低于 30 类 |

*原创性声明*：当前环境未进行完整文献检索，涉及第 5 层的自动仿射递推综合原型保留「原创性未确认」状态。

---

## 4. 复现命令、审计结果与示例 RLE

```sh
lake build CVLab.RecursiveInteraction CVLab.InterfaceMinimality
lake env lean experiments/round10_audit.lean
PYTHONPATH=src python3 experiments/recursive_interaction.py
PYTHONPATH=src pytest -q
```

> 审计核验结果（[`experiments/round10_audit.lean`](../experiments/round10_audit.lean)）：`Verified 23 headline theorems and audited 3405 transitive CVLab theorems (484 Round 10 namespace theorems, zero unexpected axioms).`（零 `sorry`、零 `admit`、零额外公理；独立 `pytest` 14/14 及 `recursive_interaction.py` 全部通过）。

* **Charter §6 精确 4 级 $180^\circ$ 反冲乒乓链 $X_4$（25 格，经 112 代后精确回归原 SE 滑翔机 $A$）**：

```rle
#C KickbackRot180 X_4 (Charter §6 180-deg ping-pong, 4 bounces, T^112=A)
x = 54, y = 34, rule = B3/S23
51bobo$51b2o$52bo7$28bo$29bo$27b3o3$37bobo$37b2o$38bo$15bo$15b2o$14bob
o12$bo$b2o$obo!
```

* **Life & HighLife 双规则通用 5 级骑士斜移方块拉移链 $Z_5$（29 格，经 60 代精确平移方块 $(5,10)$；把 `rule` 改为 `B36/S23` 仍 100% 相同）**：

```rle
#C BlockPullTrans Z_5 (Dual-rule Life & HighLife knight block-puller, T^60=S_(5,10)(block))
x = 19, y = 27, rule = B3/S23
2b2o$2b2o3$3o$o$bo3$4b3o$4bo$5bo3$8b3o$8bo$9bo3$12b3o$12bo$13bo3$16b3o
$16bo$17bo!
```

* **对角滑移反射 4 级 Blinker 振荡子拉链 $W_4$（23 格，$\det R = -1$，经 64 代精确平移 Blinker $(4,4)$）**：

```rle
#C BlinkerGlideRefl W_4 (Diagonal glide-reflection blinker zipper, T^64=S_(4,4)(blinker))
x = 23, y = 22, rule = B3/S23
3o6$3b3o$3bo$4bo$10b2o$10bobo$10bo5$13b3o$13bo$14bo$20b2o$20bobo$20bo!
```

---

## 5. 本轮研究报告（逐条回答章程 §10 全部 8 个问题）

1. **本轮究竟解决了原始研究目标中的哪个问题？**
   同时解决了章程 §6（递归交互动力学的一般性证明、直接求值、递归表示与自动发现）与章程 §8（在明确限制下证明开放接口的物理完备性、必要性与不可压缩性下界），把第 9 轮的「开放结构合成」与第 1–8 轮的「二维直接时空求值」真正汇合。
2. **解决之前做不到什么，现在可以做到什么？**
   * 此前章程 §6 的反冲链 $T^{28}(X_n)=R(X_{n-1})$ 仅有 Python 实验与初步手工推导，且未推广至其他反应；现在不仅在 Lean 4 内核完成一般 $D_4\ltimes\mathbb{Z}^2$ 递归定理与三类真实反应的完整形式化证明，还能对任意 $(n,t,p)$（含 $n=10^{50}$）在 $O(1)$ / $O(\log n)$ 内直接精确求值，并能在 0.92 秒内零公式自动发现 5 族认证递推链。
   * 此前第 9 轮的 30 类 Hickerson 二部团商仅证明了「30 类足够」且只在抽象转移图上计数；现在直接于无限 Conway Life 平面上证明了 Bell 132 条边的 100% 物理必要性，以及任何保持真实物理 $c/3$ 返回性的底/顶接口编码都不可能少于 30 类。
3. **得到了什么具体数学定理、生成器、算法、结构或反例？**
   * **通用定理**：`AffineIso.applyCfg_evolve`、`AffineIso.iterFast_eq`、`AffineRecChain.queued_step`、`chain_step_period`、`chain_iter_period`、`chain_complete`、`fastQuery_exact`。
   * **实例化与规则分离定理**：`KickbackRot180`（`kickback_recurrence`/`complete`/`query_exact`/`highLife_breaks`）、`BlockPullTrans`（双规则 `blockPull_recurrence`/`complete`/`query_exact`）、`BlinkerGlideRefl`（滑移反射 `blinkerGlide_recurrence`/`complete`/`query_exact`/`highLife_breaks`）。
   * **物理接口紧界定理**：`hickerson_edge_physically_necessary`、`hickerson_all_accessible`、`hickerson_all_coaccessible`、`hickerson_bot_interface_min_30`、`hickerson_top_interface_min_30`。
   * **自动发现算法与 RLE 生成器**：[`experiments/recursive_interaction.py`](../experiments/recursive_interaction.py)（零公式发现 5 族链，含更紧的 $P=24$ 反冲链与双规则方块拉移链）。
4. **哪些工作真正复用了 CVLab 此前的研究成果？**
   * `RecursiveInteraction.lean` 实质复用了 `PlanarSupportGate.lean`（`Frame` 群与 Moore 邻域保持）、`PlanarSymmetry.lean`（`evolve_reindex`、`frameRead_add`/`moore`）、`PlanarIndexFlight.lean`（`Apart`、`merge_evolve`、`layer_evolve`）、`PackedPlanarReplay.lean`（`PlanarRaster.checksEvolution_sound`、`checksContained_sound`、`checksPhaseContained_sound`）与 `PlanarResidualSparse.lean`（`stepSparse_exact`）。
   * `InterfaceMinimality.lean` 直接复用 `RowBits.lean`（`updateRowBits`、`readBits_update`、`readBits_shift`）、`HickersonAutoGrammar.lean`、`HickersonOpenGrammar.lean`（`Path.closed_return`）与 `PackedStack.lean`。
5. **与已有方法相比增加了什么能力？**
   * 相比 `gencols`/`CatForce` 等单步碰撞搜索工具或 Hashlife 模拟器，`AffineRecChain` 将局部单周期碰撞证书一次性提升为**任意级联深度 $n \in \mathbb{N}$ 的形式化数学定理与 $O(1)$ / $O(\log n)$ 精确随机访问求值器**，同时可统一处理平移、$180^\circ$ 旋转与 $\det=-1$ 滑移反射。
   * 相比抽象有限自动机极小化，`InterfaceMinimality` 将不可压缩下界锚定在**无限二维物理规则 $T^3 = S_{(-1,0)}$** 而非人工标注的转移表上。
6. **是否存在更简单的已有方法能够取得同样结果？**
   * 若仅需验证有限个 $n \le 5$ 的反冲碰撞或在 Golly 中演示单个拉移链，直接仿真器（Hashlife / `cvlab.life.step`）明显更简单；若仅需在给定邻接矩阵上计算二部团数 30，10 行 Python 集合去重即可做到。
   * 但直接仿真无法证明 $\forall n \in \mathbb{N}$ 的递归正确性、无法在常数步内查询 $n = 10^{50}$ 的任意单格状态，而集合去重也无法排除「非边组合仍可能物理满足 $T^3=S_{(-1,0)}$」的可能性——这些严格全局结论必须借助形式化归纳、空间分离不变量与物理光锥反驳见证。
7. **适用范围、失败条件、复杂度和未解决的问题是什么？**
   * **`AffineRecChain` 适用范围与失败条件**：适用于每次交互将活跃核 $A$ 严格经仿射等距 $R \in D_4\ltimes\mathbb{Z}^2$ 映射回自身且无残留灰烬（或残留灰烬自身脱离光锥）的周期载波队列；若单次碰撞遗留阻挡后续载波的静物灰烬，或产生多条相互耦合的分支信号（树状/图状反馈网络），则超出单链 `AffineRecChain` 模型，需引入带残差剥离的多分支递归交互图。
   * **接口最小性适用范围与未解决问题**：30 类下界针对 Hickerson 的 63 组件字母表与 `exit` 对齐约定；若允许在组件内部重新切分或改变对齐规则（如 L2 任意像素行切分或 L3 新文法），最小接口维度可能不同。未解决的后续高价值方向包括：① 多分支/带残差剥离的递归交互图（如滑翔机枪、繁殖器、通用电路级联）；② L2 原始点阵自动切分与泛化的 Lean 形式化证书；③ 检验 $W_{2\text{row}}=4$ 处 Conway Life $c/3$ 是否存在精确障碍界，以及扩展逆向合成至 $2c/5$、$c/4$ 对角等更高速飞船家族。
8. **下一轮为什么值得继续研究该方向？**
   至此第 9–10 轮已在第一、二、三主线全部形成经 Lean 4 内核认证的闭环突破（开放条带逆向合成 L1–L4 + 宽度 3 形式化障碍 + 物理接口 30 类零松弛上下界 + 通用 $D_4\ltimes\mathbb{Z}^2$ 递归交互与 $O(1)$ 求值）。后续若继续深挖，最自然的高价值跃迁是将 L3 零先验逆向合成扩展到新速度/新维度（如 $c/4$ 对角或双周期繁殖器），或将 `AffineRecChain` 推广到带稳定副产物剥离的递归枪/繁殖器生成理论。
