# 开放条带文法、半径 $P$ 领圈不可分性与四级逆向合成基准（L1–L4）

本轮根据重新对齐的最高研究目标（探索元胞自动机复杂涌现结构的递归生成、接口推导与逆向合成），对 CVLab 既有研究资产完成盘点，并围绕「开放结构 + 行为接口商 + 局部到全局因果不可分性」建立了统一理论与 Lean 4.19.0 形式化验证体系（[`CVLab/OpenSlabGrammar.lean`](../CVLab/OpenSlabGrammar.lean)、[`CVLab/HickersonAutoGrammar.lean`](../CVLab/HickersonAutoGrammar.lean)、[`CVLab/SynthLifeC3Grammar.lean`](../CVLab/SynthLifeC3Grammar.lean)、[`CVLab/SynthRuleSepP2.lean`](../CVLab/SynthRuleSepP2.lean)），配合端到端可执行综合器与独立无限平面核验脚本 [`experiments/open_grammar_synth.py`](../experiments/open_grammar_synth.py) 打通全部四级研究基准 **L1–L4**。

## 1. CVLab 既有研究资产盘点与依赖映射

| 既有资产 | 定位 | 在递归结构合成中的角色 |
|---|---|---|
| [`Life.lean`](../CVLab/Life.lean)、[`Locality.lean`](../CVLab/Locality.lean)、[`Periods.lean`](../CVLab/Periods.lean)、[`src/cvlab/life.py`](../src/cvlab/life.py) | 核心理论与独立参考演化器 | **直接复用**：有限/无限平面语义、`agreeWithin` 光锥局部性、最小周期与独立逐格核验基准 |
| [`Stack.lean`](../CVLab/Stack.lean)、[`PackedStack.lean`](../CVLab/PackedStack.lean) | 行堆叠字母表与位并行行演化器 | **直接复用与扩展**：`StackAlphabet.step_render` 与 `CountLanes`/`updateRowBits` 构成通用 `OpenPanel` 与领圈校验器基石 |
| [`Hickerson.lean`](../CVLab/Hickerson.lean)、[`HickersonOpenGrammar.lean`](../CVLab/HickersonOpenGrammar.lean)、[`HickersonFamilies.lean`](../CVLab/HickersonFamilies.lean) | 历史 $c/3$ 文法数据与有类型开放片段 | **独立评测基准 + 缺口补齐**：隐藏其转移表/对齐码检验 L1 自动恢复，并为其补齐「全接缝全局不可分性」定理 |
| [`PlanarTimeCone.lean`](../CVLab/PlanarTimeCone.lean)、[`PlanarInteract.lean`](../CVLab/PlanarInteract.lean) 等第 1–8 轮二维前向模块 | 第三主线（前向交互组合与跳时） | 保留为前向组合与快速求值设施；不作为逆向文法发现的前置依赖 |
| 有限棋盘 Koopman 提升与单行六线最小编码 | 第二主线复杂度基线 | 刻画自由演化接口容量与线性读出下界的理论参照 |

**盘点识别的四项核心缺口（本轮主攻）**：
1. 既有 `Hickerson.lean` 依赖手工转录的转移表、`starts`/`finishes`、`movesLeft` 与 `exitCode`，缺乏**从原始位图自动推导接口与文法**的算法与证明（L1）。
2. 缺乏从**原始完整构型点阵样本**自动发现切面、接口商与递归环的逆向分解流程（L2）。
3. 缺乏**零先验**从规则与动力学方程 $T^P(X)=S_d(X)$ 自动发现无限分支递归结构文法的合成器与形式化可靠性证明（L3）。
4. 既有 `HickersonFamilies` 与 `StripSearch` 未排除独立副本（浮游群/独立拼接）或空白填充，亟需**局部到全局的因果不可分性理论**及跨规则障碍/不可能性定理（L4）。

---

## 2. 统一开放条带文法与半径 $P$ 领圈不可分理论（`OpenSlabGrammar.lean`）

[`CVLab/OpenSlabGrammar.lean`](../CVLab/OpenSlabGrammar.lean) 将规则参数化位并行演化、任意水平偏移开放面板、开放框架嵌套与全局因果不可分性收束为同一套可复用核心理论：

1. **规则参数化位并行引擎（`BitRule`）**：扩展 `CountLanes` 支持 Conway Life（`B3/S23`）与 HighLife（`B36/S23`），内核证明逐位精确语义 [`BitRule.readBits_update`](../CVLab/OpenSlabGrammar.lean#L109) 与低位边界保持 [`BitRule.updateRowBits_margin`](../CVLab/OpenSlabGrammar.lean#L118)。
2. **通用开放面板、开放文法与嵌套开放框架**：
   * `OpenPanel` 允许任意有符号水平出口偏移 `exit : Int` 与可配置填充宽度 `pad : Nat`，直接桥接至 [`Stack.lean`](../CVLab/Stack.lean) 的 `StackAlphabet` 并证明窗口位并行校验器可靠性 [`OpenPanel.checkBand_sound`](../CVLab/OpenSlabGrammar.lean#L308)。
   * `OpenGrammar Label` 只需有限局部三连窗口可靠（`window_sound`）及相位偏移相容条件，即可推出**任意递归深度闭合词的全局周期返回定理** [`OpenGrammar.word_returns`](../CVLab/OpenSlabGrammar.lean#L499)。
   * **开放框架填开放框架**：`OpenFrame Slot a b` 定义带类型槽位的开放时空框架，证明嵌套替换求值保持 [`OpenFrame.eval_substitute`](../CVLab/OpenSlabGrammar.lean#L598)、替换结合律 [`OpenFrame.substitute_assoc`](../CVLab/OpenSlabGrammar.lean#L608) 以及闭合框架在任意合法终止子代入下的全局正确性 [`OpenFrame.closed_returns`](../CVLab/OpenSlabGrammar.lean#L619)。
   * **行为接口上下文可替换性（`InterfaceRefines`）**：[`OpenGrammar.context_subst_returns`](../CVLab/OpenSlabGrammar.lean#L633) 证明只需替换段保持左右行为接口相容，即可在不重新校验外部完整结构的前提下保证全局动力学正确。
3. **局部到全局的半径 $P$ 领圈不可分性理论**：
   * 定义水平切分 `cutUpper cut X`、`cutLower cut X` 与严格垂直不可分谓词 `VerticallyIndivisibleAt r P dx X cut`（即上下两半**不能同时**满足目标动力学 $T^P = S_{(dx,0)}$）。
   * 实验反例发现：**仅检查 1 步真空失配不足以排除 $P$ 步可分**（例如 HighLife `W=3` 某 4 行环切面在第 1 步产生的边缘火花会在第 2 步熄灭，从而两半依然各自满足 $T^2 = \mathrm{id}$）。
   * 精确的局部到全局充分判据是**$2P$ 行领圈失配**：借 [`Locality.lean`](../CVLab/Locality.lean) 的光锥局部性，证明切面以上 $2P$ 行领圈 `upperCollar P cut X`（或以下 $2P$ 行领圈 `lowerCollar P cut X`）在安全内区 $[{\rm cut}-P, {\rm cut}+P)$ 上违背 $T^P = S_{(dx,0)}$ 即足以反驳任意深度整图的 `cutUpper`/`cutLower` 返回（[`upper_collar_indivisible`](../CVLab/OpenSlabGrammar.lean#L667)、[`lower_collar_indivisible`](../CVLab/OpenSlabGrammar.lean#L695)）。
   * 构造可执行位并行多步领圈模拟器 `evolveBandBits` 并证明内核可靠性 [`evolveBandBits_sound`](../CVLab/OpenSlabGrammar.lean#L847)、[`checkUpperCollar_sound`](../CVLab/OpenSlabGrammar.lean#L927)、[`checkLowerCollar_sound`](../CVLab/OpenSlabGrammar.lean#L942)，使有限个局部领圈证书即可推出**无限结构族在任意深度、甚至每一行切面处的全局不可分性**。
   * 补充通用最小周期-2 判据 [`no_shorter_period_two`](../CVLab/OpenSlabGrammar.lean#L997)（与 [`Periods.lean`](../CVLab/Periods.lean) 的最小周期-3 判据互补）。

---

## 3. 四级基准 L1–L4 核心成果

### L1：从原始位图自动推导 Hickerson $c/3$ 文法、30 类最小二部团商与全接缝不可分性（`HickersonAutoGrammar.lean`）

仅向推导函数提供 63 个组件的原始 3 相位行位图 `rawRows` 与相位循环 `rawNext`（**完全隐藏** Bell/Hickerson 原有 132 条转移边、`starts`、`finishes`、`movesLeft` 与 `exitCode` 偏移标记），在 Lean 内核中全部精确恢复：

| 自动推导项 | 内核验证结果 | 核心定理 |
|---|---|---|
| 相位步移 `movesLeft` | 63/63 唯一确定且 100% 吻合 | [`derived_movesLeft_unique`](../CVLab/HickersonAutoGrammar.lean#L120)、[`derived_movesLeft_exact`](../CVLab/HickersonAutoGrammar.lean#L126) |
| 顶/底终止帽 `starts`/`finishes` | 9/9 顶帽、9/9 底帽 100% 吻合 | [`derived_starts_exact`](../CVLab/HickersonAutoGrammar.lean#L149)、[`derived_finishes_exact`](../CVLab/HickersonAutoGrammar.lean#L157) |
| 双向因果耦合接缝边 | 1,338 条原始 2 行相容接缝 $\xrightarrow{\neg\mathrm{fin}(a)\land\neg\mathrm{st}(b)}$ **精确 132/132 边**（0 漏、0 多） | [`derived_edges_exact`](../CVLab/HickersonAutoGrammar.lean#L458) |
| 接缝水平对齐偏移 `exit` | 全部 132 边在候选偏移 $[-6,6]$ 中均恰有**唯一解**且精确等于原 `exit` | [`derived_exit_exact`](../CVLab/HickersonAutoGrammar.lean#L466) |
| 最小行为接口商与上下文替换 | 54 个非终/非始组件自动压缩为精确 **30 个底接口类 / 30 个顶接口类**；同类可跨像素替换 | [`biclique_quotient_counts`](../CVLab/HickersonAutoGrammar.lean#L501)、[`biclique_context_subst`](../CVLab/HickersonAutoGrammar.lean#L516) |
| **全语言全接缝全局不可分** | 任意长度合法 Hickerson 词在**每一道组件接缝**均违背 $T^3=S_{(-1,0)}$，彻底排除独立副本拼接 | [`hickerson_every_seam_indivisible`](../CVLab/HickersonAutoGrammar.lean#L821) |

> 注：为避免内核对 $54\times 54\times 13=37{,}908$ 组候选偏移暴力归约，证明中引入了 100% 经内核检验的真空差分 Moore 接触跨度必要性过滤 `spanOk3`（将核验调用削减 20 倍至 1,914 次），**零削弱定理陈述**。

### L2：仅从 4 艘原始 $c/3$ 飞船点阵自动发现组件、行为商与未见新飞船（`open_grammar_synth.py`）

不提供任何 Hickerson 组件库、标签或切分提示，仅输入 4 艘完整 $c/3$ 飞船的原始 2D 活格点集：
* 自动提取 348 个活跃水平切面并计算局部行为等价商，归并为 **306 个行为接口类**（含 33 组跨位置/跨样本非平凡接口合并）。
* 自动发现 **6 条原始样本从未出现的新跨样本拼接边**与规模 249 的强连通递归环（最小环高 51）。
* 从该环自动合成未参与推导的定宽 9 不可分新飞船族（`9×64 → 9×115 → 9×166`），全部经独立 `cvlab.life.step` 与 RLE 往返核验，且 100% 通过领圈不可分检验。

### L3：零先验自动合成指数分支全行不可分 Conway Life $c/3$ 文法（`SynthLifeC3Grammar.lean`）

**零已知飞船、零已知组件**——仅给定规则 `B3/S23`、目标动力学 $T^3(X)=S_{(-1,0)}(X)$ 与局部双行规范窗口宽度 $W_{2\text{row}}=5$：
* 利用「逐行水平规范化（将每行平移对齐以消除宽漂移）」+「垂直反射对偶 `flip((p, c)) = (c, p)` 双向闭包」（搜索深度平方放大），18.5 秒遍历 `bfs=50,747`、活态 `live=190`、严格耦合活态 `coupled=184`，自动抽出 4 面板指数分支开放框架文法：
  \[
  \mathrm{Pre}\,(h=14,\,\Delta x=-2)\;\cdot\;\{\,L_0\,(h=6,\,\Delta x=+2),\; L_1\,(h=12,\,\Delta x=-2)\,\}^*\;\cdot\;\mathrm{Suf}\,(h=8,\,\Delta x=+3).
  \]
* Lean 4 内核完整证明五项真飞船与递归性质：
  1. **非空有限真 $c/3$ 飞船**：对任意二进制字 $w\in\{0,1\}^*$，[`synthC3_returns`](../CVLab/SynthLifeC3Grammar.lean#L192)、[`synthC3_spaceship`](../CVLab/SynthLifeC3Grammar.lean#L295)。
  2. **最小周期严格为 3**：[`synthC3_least_period`](../CVLab/SynthLifeC3Grammar.lean#L308)。
  3. **平移不变全局单射与指数增长**：[`synthC3_injective`](../CVLab/SynthLifeC3Grammar.lean#L547) 证明不同二进制字解码出的构型在任意二维平移下互不相同（特别地 $L_0\cdot L_1 \ne L_1\cdot L_0$ 非交换），高度为 $22 + 6|w|_0 + 12|w|_1$（[`synthC3_height`](../CVLab/SynthLifeC3Grammar.lean#L335)），故高度 $H$ 处存在指数多个本质不同的飞船。
  4. **零漂移定宽 8 无限子族**：交替字 `(L0·L1)^n` 净水平偏移恒为 0、高度为 $22+18n$（[`synthC3_alt_zero_drift`](../CVLab/SynthLifeC3Grammar.lean#L352)、[`synthC3_alt_height`](../CVLab/SynthLifeC3Grammar.lean#L357)）。
  5. **全行 100% 全局垂直不可分**：[`synthC3_all_rows_indivisible`](../CVLab/SynthLifeC3Grammar.lean#L810) 证明对任意 $w\in\{0,1\}^*$ 及**每一道**严格内部整数水平切面 $0 < \mathrm{cut} < H$（不止组件接缝，连面板内部每一行均包含在内！），切分必破坏 $T^3=S_{(-1,0)}$。
  6. **开放框架嵌套填开放框架**：[`synthC3_nested_frame`](../CVLab/SynthLifeC3Grammar.lean#L918) 给出具体可复用嵌套框架 `Pre·□·Suf` 填入 `L0·□·L1·L0` 的形式化证明。
* **严格超越 `hickerson_p3.json`**：穷举核验 `hickerson_p3.json` 至高度 36 的全部飞船，确认该合成族与 Hickerson 原文法完全不相交（Hickerson 最短环高 19，本合成环 $L_0$ 高仅 6）。

### L4：跨规则推广、双向规则分离与宽 3 形式化不可能性定理（`SynthRuleSepP2.lean`）

将同一 `OpenSlabGrammar` 与领圈不可分框架直接应用至周期-2 振荡子（$P=2, dx=0$）并横跨 Conway Life（`B3/S23`）与 HighLife（`B36/S23`）：

| 规则与几何约束 | 自动合成 / 障碍结果 | 核心 Lean 定理 |
|---|---|---|
| **HighLife `W=3, P=2`** | 零先验合成宽 3 无限全行不可分真 p2 族 `Pre(4)·Loop(5)^n·Suf(3)`（高 `6+5n`，两相位均严格留在 `0 ≤ x < 3`） | [`highLifeW3_returns`](../CVLab/SynthRuleSepP2.lean#L129)、[`highLifeW3_inWidth3`](../CVLab/SynthRuleSepP2.lean#L180)、[`highLifeW3_least_period`](../CVLab/SynthRuleSepP2.lean#L239)、[`highLifeW3_all_rows_indivisible`](../CVLab/SynthRuleSepP2.lean#L379) |
| **Conway Life `W=4, P=2`** | 零先验合成宽 4 指数分支全行不可分真 p2 族 `Pre(10)·{A(4),B(5)}^*·Suf(5)`（前缀自由单射） | [`lifeW4_returns`](../CVLab/SynthRuleSepP2.lean#L647)、[`lifeW4_least_period`](../CVLab/SynthRuleSepP2.lean#L727)、[`lifeW4_injective`](../CVLab/SynthRuleSepP2.lean#L769)、[`lifeW4_all_rows_indivisible`](../CVLab/SynthRuleSepP2.lean#L942) |
| **Conway Life `W=3, P=2`** | **形式化障碍/不可能性定理**：宽 3 条带内**任何**有限、垂直不可分、真周期-2 振荡子必满足 **$H \le 3$**（全部 236 可达态中仅有 6 条秩为 $\{0,1,2\}$ 的振荡三元组即 Blinker 两相位，与 28 边静物蛇环完全被可解耦切面隔离！） | [`life_width3_oscillator_height_bound`](../CVLab/SynthRuleSepP2.lean#L1546) |

连同 L3（`W_2row=5` $c/3$ 飞船中 Life 具有无限指数分支族，而 HighLife 在深度 $\le 16$ 处 `live=0`），建立了 Conway Life 与 HighLife 在同一开放条带框架下的**双向规则分离**。

---

## 4. 成果七层原创性分类（对照章程 §7）与已有方法诚实对照

| 成果项 | 所属层次（章程 §7） | 与已有方法对照及诚实边界说明 |
|---|---|---|
| L1 双向接缝推导、30 类二部团商与 Hickerson 全接缝不可分定理 | **第 2 层**（已知构造形式化验证）+ **第 4 层**（新受限类定理：局部 2 行 + 因果必要性刻画 Bell 132 边精确等价） | 相比手工转录的 Bell/Hickerson 表与常规有限自动机最小化（标准工具），首次给出「零转移表输入 $\to$ 132/132 精确恢复 + 任意长度全接缝不可分」的完整内核闭环 |
| L2 原始点阵自动切片与行为商跨拼接 | **第 1 层**（已知 Myhill-Nerode/行为商机制的原型实现） | 属于经典切面等价商在 2D 飞船样本上的工程原型；尚未做 Lean 形式化 |
| 半径 $P$ 领圈不可分理论（`OpenSlabGrammar`） | **第 4 层**（新的受限类定理）+ **第 5 层（未查新保留）** | 常见搜索器（`gfind`、`ikpx`/`ikpx2`、`LLS`）擅长找单个飞船或定长延伸，但通常只凭启发式/人工排除浮游群；领圈定理将「任意深度全局全行不可分性」归约为有限个局部 $2P$ 行位并行证书 |
| L3 零先验合成 `{L0, L1}^*` $c/3$ 分支文法 | **第 2 层**（形式化验证）+ **第 4 层**（受限类定理） | **重要诚实声明**：L3 合成的 `3×2`-块 $c/3$ 波动延伸飞船虽严格位于本仓库 `hickerson_p3.json` 之外，但类似基于 `3×2` 块与波动延伸的 $c/3$ 飞船在 Life 社区（Bell/Hickerson/Eppstein `gfind`/`ikpx`）已有先例，**不宣称为人类首次发现的新物理飞船**；增量贡献在于零先验自动导出带机器证明可靠、单射且全行不可分的无限分支开放框架文法 |
| L4 `HighLifeW3`、`LifeW4` 与 `LifeW3` 高度上界 $H\le 3$ | **第 4 层**（新的受限类定理与精确构造障碍定理） | `W=3` Life 无无限不可分 p2 振荡子（Blinker 唯一性）在人工分析中不难猜想，但通过 236 态双向可达 + 6 三元组严格偏序秩给出的**整平面不可分高度上界机器证明**清晰界定了宽度阈值（$W=3\to 4$）与规则差异（Life vs HighLife） |

*原创性声明*：当前沙盒环境未执行完整学术文献查新，涉及第 5 层的局部领圈不可分机制与滑动对偶合成器标记为「原创性未确认」。

---

## 5. 可直接运行的复现命令与示例 RLE

```sh
lake build CVLab.OpenSlabGrammar CVLab.HickersonAutoGrammar CVLab.SynthLifeC3Grammar CVLab.SynthRuleSepP2
lake env lean experiments/open_grammar_audit.lean
PYTHONPATH=src python3 experiments/open_grammar_synth.py
PYTHONPATH=src pytest -q
```

> 审计核验结果（[`experiments/open_grammar_audit.lean`](../experiments/open_grammar_audit.lean)）：通过全部 **36 条**核心定理与 **1,660 条**传递闭包 `CVLab` 定理（其中本轮新增命名空间定理 **976 条**），零 `sorry`/`admit`、零意外公理（仅依赖标准 `propext`/`Quot.sound`/`Classical.choice`）；`open_grammar_synth.py` 全部 L1–L4 校验与 RLE 往返核验通过，`pytest` 14/14 全部通过。

* **L3 零先验合成定宽 8 不可分 $c/3$ 飞船 `Pre·L0·L1·Suf`（`8×40`，71 活格，最小周期 3，全部 39 行切面 100% 不可分）**：

```rle
#C CVLab L3 Life c/3 word=01
x = 8, y = 40, rule = B3/S23
3bo$2bobo$2bobo$2bo$b2o$bobo2$3o$3o2$3b3o$3b3o2$2b2o$2b3o2$5b3o$5b3o2$
4b2o$4b3o$3bo$b2o$bobo2$3o$3o2$3b3o$3b3o2$2b2o$2b3o2$5b3o$5b3o2$4b2o$4
b2o$6bo!
```

* **L4 零先验合成 HighLife 宽 3 不可分周期-2 振荡子 `Pre·Loop^2·Suf`（`3×16`，23 活格，最小周期 2，全部 15 行切面 100% 不可分）**：

```rle
#C CVLab L4 HighLife W=3 p2 n=2
x = 3, y = 16, rule = B36/S23
3o2$3o$bo$3o3$3o$bo$3o3$3o$bo$bo$bo!
```

* **L4 零先验合成 Conway Life 宽 4 不可分周期-2 振荡子 `Pre·A·B·Suf`（`4×24`，40 活格，最小周期 2，全部 23 行切面 100% 不可分）**：

```rle
#C CVLab L4 Life W=4 p2 word=AB
x = 4, y = 24, rule = B3/S23
2o$2o2$4o$o2bo$2bo$o$b3o$o$2bo$o$b3o$o$2bo$2bo$o$b3o$o$2bo$o2bo$4o2$2b
2o$2b2o!
```

---

## 6. 本轮研究报告（逐条回答章程 §10 全部 8 个问题）

1. **本轮究竟解决了原始研究目标中的哪个问题？**
   直接切入第一主线（递归结构生成、接口推导与逆向合成）与第二主线（开放结构组合代数及可靠性/障碍定理）：在统一开放条带框架下，首次实现了**隐藏转移表自动推导文法（L1）、从原始样本自动发现组件与跨接新结构（L2）、零先验从 $T^P=S_d$ 自动合成指数分支递归文法（L3）以及跨规则推广与形式化障碍上界（L4）**，并同步解决了「排除独立副本/浮游群」的局部到全局因果不可分证明问题。
2. **解决之前做不到什么，现在可以做到什么？**
   * 此前 `Hickerson.lean` 必须手写全部 132 条边、偏移与起止帽，且 `HickersonFamilies` 仅证词互异与非空，**未能证明组件之间不可切分**；现在仅给原始位图即可自动无损恢复全部 132 边、唯一偏移、30 类最小二部团商，并证明**全语言每一道接缝严格不可分**。
   * 此前仓库完全没有从动力学条件 $T^P(X)=S_d(X)$ 自动发现无限分支递归结构文法的能力；现在零已知飞船即可在数秒至十余秒内自动合成带机器可靠性证明、平移单射且**全行 100% 不可分**的无限分支 $c/3$ 飞船文法与宽 3/宽 4 周期-2 振荡子文法。
   * 此前缺乏规则对比下的不可分高度障碍定理；现在内核直接证明 Conway Life 宽 3 条带内任何垂直不可分真 p2 振荡子必有 $H \le 3$。
3. **得到了什么具体数学定理、生成器、算法、结构或反例？**
   * **一般理论与定理**：`OpenGrammar.word_returns`、`OpenFrame.substitute_assoc`/`closed_returns`、`context_subst_returns`、`upper_collar_indivisible`/`lower_collar_indivisible`、`checkUpperCollar_sound`/`checkLowerCollar_sound`、`no_shorter_period_two`。
   * **反例**：1 步真空失配不足以保证 $P$ 步不可分的 HighLife `W=3` 4 行环反例（推动建立精确的 $2P$ 行领圈定理）。
   * **自动推导与障碍定理**：`derived_movesLeft_exact`、`derived_starts_exact`、`derived_finishes_exact`、`derived_edges_exact`、`derived_exit_exact`、`biclique_quotient_counts`、`biclique_context_subst`、`hickerson_every_seam_indivisible`；`synthC3_returns`/`least_period`/`injective`/`all_rows_indivisible`/`nested_frame`；`highLifeW3_*`、`lifeW4_*` 与形式化障碍定理 `life_width3_oscillator_height_bound`（$H \le 3$）。
   * **可执行生成器**：[`experiments/open_grammar_synth.py`](../experiments/open_grammar_synth.py)（直接输出 L1–L4 统计、逐格核验结果及可直接导入 Golly/LifeViewer 的 RLE）。
4. **哪些工作真正复用了 CVLab 此前的研究成果？**
   实质复用了 `Stack.lean`（`StackAlphabet` 行堆叠渲染与局部窗口提升）、`Locality.lean`（`evolve_local` / `agreeWithin` 导出领圈不可分定理）、`PackedStack.lean`（`CountLanes` / `readBits_update` 推广至 `BitRule`）、`Periods.lean`（`no_shorter_period` 证最小周期 3）、`Hickerson.lean` + `HickersonOpenGrammar.lean`（作为 L1 隐藏真值与 `Path` 替换框架基准），以及 `src/cvlab/life.py`（独立无限平面仿真核验）。未强行拉入无关的二维前向调度器依赖。
5. **与已有方法相比增加了什么能力？**
   标准搜索工具（`gfind`、`ikpx`/`ikpx2`、`LLS`）主要输出单个有限构型或人工拼接的定长部件；本框架把**自动发现的转移图直接提取为有类型开放框架文法**，在 Lean 4 内核中一次性对**无限多个**任意递归深度成员同时证明：全局 $T^P=S_d$ 正确性、最小周期、平移单射性、嵌套框架替换安全与**全行 100% 因果不可分性**，并在无解边界输出可核验的形式化不可能性定理。
6. **是否存在更简单的已有方法能够取得同样结果？**
   * 对于「找到一艘宽 8 $c/3$ 飞船或宽 3/4 p2 振荡子」本身，现有的 `gfind`/`ikpx` 或 SAT 编码（`LLS`）完全能以更成熟的方式搜索到单个实例或重复延伸片段。
   * 但仅靠普通 SAT/搜索无法自动给出**任意递归深度 $n\in\mathbb{N}$ 的形式化可靠性、单射性、全行不可分证明或全状态空间障碍上界 $H\le 3$**；这些必须结合有限转移自动机不变量、领圈局部性定理与交互式定理证明器。
7. **适用范围、失败条件、复杂度和未解决的问题是什么？**
   * **适用范围**：具有一维主延展轴（行或列）且局部双行/列有效跨度有界（当前实验 $W_{2\text{row}}\le 5$ 或条带定宽 $W\le 4$）、周期较小（$P\in\{2,3\}$）的飞船与振荡子文法。
   * **失败条件与复杂度**：滑动转移图状态数随 $2^{P\cdot W}$ 指数增长，直接枚举难以扩展到斜向高速飞船（如 $c/4$ 对角、骑士船）、大周期（$P\ge 5$）或真正二维双向发散的递归生长结构（如繁殖器、枪阵列）。
   * **未解决问题**：① L1 的 30 类接口是否达到**不可压缩下界**（是否能证明任何保持全部合法词的接口至少需 30 类）？② L2 原始样本提取如何纳入 Lean 形式化认证？③ 如何在 $W_{2\text{row}}=4$ 处检验是否也存在 $c/3$ 障碍定理？④ 如何将章程 §6 的反冲递推链 $T^{28}(X_n)=R(X_{n-1})$ 纳入一般化递归交互证书与自动递推发现？
8. **下一轮为什么值得继续研究该方向？**
   本轮已打通 L1–L4 的最小闭环，暴露出三项高价值且可证伪的紧迫问题：（a）证明开放接口商的**严格最小性/不可压缩下界**（如 L1 的 30 类下界与 L3 的局部宽度阈值 $W_{2\text{row}}=4$ 障碍），直接回应章程 §8「在明确限制下证明接口完备性、必要性或不可压缩性」；（b）形式化 L2 原始点阵逆向切分与未见泛化证书；（c）攻克章程 §6 的递归反冲链一般性证明 $T^{28}(X_n)=R(X_{n-1})$ 及其递归表达式直接求值与自动发现原型，形成「结构生成（第一主线）+ 接口最小性（第二主线）+ 递归交互动力学（第三主线）」三位一体的硬核突破。
