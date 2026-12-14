# 八死格后缀的第七线精确容量

对总跨度 $L\ge9$、结尾固定为八个死格的单行输入，查询时给出任意相同左右环境。目标是恢复 Conway Life 或 HighLife 在第 77 代起、所有非负切口偏移的第七线物理读数。所需标签数**恰为** $N+2$，其中 $N=\lfloor\max(L-144,0)/8\rfloor$。这里跨度单独已知，不计入标签，结论不适用于任意后缀或任意二维初态。

[下界证明](../CVLab/FrontSeventhSamples.lean)构造同一左环境、空右环境下的 $N+1$ 个脉冲代表和一个全暗代表。在零偏移的年龄 $78+4i$（$0\le i\le N$），第 $i$ 个代表亮，其余代表都暗。两条规则使用相同的样本时刻。于是任意完整表示必须区分这 $N+2$ 个代表；[剖面等价定理](../CVLab/FrontSeventhSamples.lean)证明同一批固定读数也足以恢复正规标签。这里不主张它是允许任意位置、任意环境的最少自适应物理查询数。
### 上界：最后八格之前只存一个标签

设输入是任意游程串 `u` 后接一个长度为 8 的死块，合计 $L$ 格。允许零长块，也不要求相邻块异色。记 $w$ 为 `u` 的末尾连续活格数，$N=\lfloor\max(L-144,0)/8\rfloor$。[编码器](../CVLab/FrontSeventhTail.lean) 只需扫描一次游程串，保存下列 $N+2$ 个标签之一：

* **0，开放**：$w=L-8$。整段前缀为活，可能与左侧历史连成更长的活段。
* **$i+2$，封闭脉冲**：$w<L-8$ 且 $w=143+8i$，其中 $0\le i<N$。前面至少有一个死格。
* **1，封闭无脉冲**：其余情况。长度模 8 不对，或至多 135，在 $t\ge77$ 时已不可能点亮边缘。

切口取为 0，读出 $(s-t,6-t)$，$s\ge0$。若 $s>0$，则第 $-8$ 格的死格要么挡在读点左边（含读点），要么落入中央必活区间，所以读数与前缀无关。若 $s=0$ 且封闭，直接用脉冲公式；开放时可将前缀换成等宽的单个活块。这里左右环境均任意，但查询时仍可访问；不能把标签理解为不依赖环境就能恢复整行。`Tail.decode_save` 证明这些分支与物理读数一致。

[游程实验](../experiments/front_seventh_tail.lean) 检查 9 种跨度的开放、无脉冲标签和 80 次封闭读数，最大脉冲编号 $10^{100}$。大数测试只走封闭、零偏移的算术分支，不是把整张平面推进了这么多代。

```sh
lake build CVLab.FrontSeventhTail
lake env lean --run experiments/front_seventh_tail.lean
```

完整上下界与独立平面模拟：

```sh
lake build CVLab.FrontSeventhSamples
PYTHONPATH=src python experiments/front_seventh_fiber.py
```
