# 第七条前沿线：800 位表与一次区间定位

初态在无限平面上只有第 0 行可能为活。给定规则 Life 或 HighLife、时钟 $t$ 和任意整数 $x$，查询的是 **$(x,6-t)$ 单个格子**，不是第七行固定不动的截面，也不是任意二维初态的跳时算法。

## 先找活段，再查一位

当 $t\ge77$ 时，若初态第 $x$ 格为死，直接返回死。否则把包含 $x$ 的极大连续活段裁到 $[x-t,x+t]$，记裁后两端为

$$
A=x-t+u,\qquad B=x+t-v.
$$

若 $u>9$ 或 $v>9$，由[中央支持](seventh-guard.md)返回死。否则令 $p=(t-30)\bmod 4$。按规则与 $p$ 选择一个 100 位字，取从低位开始编号的第 $10u+v$ 位。两条规则、四个相位、一百对余量，合计 **800 位查表数据**，不含存储布局、输入和索引。这是充分表长，并非最小表长证明。

为什么时钟只剩四种？裁到光锥不改变答案，晚期隔离允许只保留这一段。令 $s=4\lfloor(t-30)/4\rfloor$，取 $s/4+3$ 个周期调用已证的宽段裁剪定理。因为 $u+v\le18$，有

$$
A+18+8(s/4+3)\le B.
$$

活段两端各向内移 $s$，同时回退 $s$ 代，保留 $u,v$，新时钟正是 $30+p$。[表证书](../CVLab/FrontSeventhTable.lean)把每个 100 位字的 100 个光锥并排放在 67 格宽的独立区间中，由 Lean 内核检查四个时钟、两种规则的全部中心位。查询时直接读常量，不再做这一步。对孤立活段本身，`Jump.interval` 从第 30 代就成立；推广至任意单行初态用的是 77 的充分界，不主张阈值最早。

## 两种输入，两个成本

* **任意单行，包括无限行。** [`Jump.withCore_exact`](../CVLab/FrontSeventhJump.lean) 接受一个有正确性保证的区间与：$[x-t+9,x+t-9]$ 是否全活。若是，只从中央向外每侧至多再看九个原始格子。若只能逐格访问原始行，取得该区间与本身可能需要线性时间。
* **有限、已索引的游程。** [`RLE.jump_exact`](../CVLab/FrontSeventhRLE.lean) 对任意 $t\ge0$ 成立。输入是相对整数原点的 $m$ 对非负闭区间端点，按序排列的相邻活段间必须至少隔一个死格。先用 `RLE.checked` 线性验证一次。晚期查询对 $x$ 做一次前驱搜索，若落在活段 $[a,b]$ 中，则 $u=\max(0,a-x+t)$、$v=\max(0,x+t-b)$。当 $m>0$ 时，`RLE.steps_le` 给出至多 $\lfloor\log_2 m\rfloor+1$ 次内部切点探测，另有常数次端点检查与至多一次查表；空表直接返回死。早于 77 的查询用至多 153 个种子位置构造有限光锥。探测次数不是位复杂度，时钟、坐标和区间端点仍需任意精度整数运算。

## 复现

在仓库根目录（Python 版本遵循项目要求）：

```sh
lake build CVLab.FrontSeventhRLE
lake env lean --run experiments/front_seventh_jump.lean
lake env lean --run experiments/front_seventh_jump.lean oracle | PYTHONPATH=src python experiments/front_seventh_jump.py
```

[Lean 实验](../experiments/front_seventh_jump.lean)在 100,001 段中定位第 $78+4\cdot10^{100}$ 代的一个亮点，实际探测 17 个内部切点，两条规则都亮。另用 57 个活段生成 11,541 个相邻查询位置，覆盖时钟 77–80 和 155–158。[独立 Python 对照](../experiments/front_seventh_jump.py)逐代算整个平面，不使用前沿裁剪、查表或活段隔离；位并行邻居计数另在小例上与 `cvlab.life.step` 逐代交叉检查。Life 和 HighLife 各比较 92,328 个晚期位置，分别有 4,611 和 8,016 个亮点，另各测 42 个早期位置，全部相等。两个年龄段各覆盖一次完整的 800 位表。
