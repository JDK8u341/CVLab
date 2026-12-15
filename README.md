# CVLab

研究 Conway 生命游戏的精确代数表示，以及如何用局部接口组合可验证的时空结构。原始研究记录见 [DESC.md](DESC.md)，阶段目标、验收证据和开放问题见 [研究路线](docs/roadmap.md)。[参考文献](docs/bibliography.md)

当前研究集中在可嵌套的多槽时空文法，以及连续演化中二维接缝需要传递和保留多少信息。[多槽文法](docs/spacetime-frames.md) · [带反馈的接缝](docs/controlled-boundaries.md) · [多槽替换](docs/contextual-replacement.md) · [环境压缩与线性提升](docs/feedback-lifting.md) · [多槽交互阶数](docs/slot-interactions.md) · [一行模型](docs/row-lift.md) · [两行模型](docs/two-row-lift.md)

单行初态已有可拼接、共享和重复的六线表达式。可在求值后选择 Life 或 HighLife 和任意第 60 代起的时间，按端点直接读取连续窗口。已确定每个长度的最小编码。任意两份等长描述若不等价，可以直接给出一个区分它们的物理格子。[窗口求值](docs/computational-expressions.md#无时间上限的六线表达式) · [最小编号与区分见证](docs/computational-expressions.md#六线表达式的精确等价与最小编号)

跨度未知时，已分别证明只回答切口相对读数和还需恢复真实跨度的最小编码。给定两个可变输入的相对动作，能为任意有限组共享图的总宽请求构造同一对物理输入。保留至多三条原请求就能保持整个可行集，且三条上界可达到。[跨跨度编号](docs/computational-expressions.md#跨度未知时的两种最小编码) · [定位与截断](docs/computational-expressions.md#拼接后能否恢复真实位置) · [联合求解](docs/computational-expressions.md#共享输入的逆向放置)

任意 $n$ 个输入身份的总宽请求可缩减为至多 $n+1$ 条原请求，保留全部可行解。联合放置已能表达子集和与正变量三元恰一满足问题。归约和物理见证经过 Lean 验证，复杂度分类另引用文献。[多槽局部证书](docs/computational-expressions.md#任意多个输入身份的局部证书)

对于目标为 25 的三元共享请求，可以按身份分组建表，复用外露变量的求解结果，也可以先代入已有赋值。连续重叠三个输入的请求链只需一个三值相位就能表示全部合法跨度序列，已证明每条请求都不可删。[分隔求解与预算](docs/computational-expressions.md#三元共享请求的分隔求解) · [相位表示与容量下界](docs/computational-expressions.md#重叠三元链的精确相位表示)

三元链已有支持缺口和重复块的求解器。不另给长度时，端点可行性恰有 40 类，读出字典序最小见证的接缝跨度恰有 94 类，识别后者最少需要 15 个固定查询。重复块的单点读出只需在基本段的深度上多做两次选路，大整数运算另计。[缺口与共同见证](docs/computational-expressions.md#含缺口的三元链与共同见证) · [固定查询下界](docs/computational-expressions.md#十五个固定查询恰好足够) · [稀疏与重复读出](docs/computational-expressions.md#稀疏链与重复块的直接读出)

一般二维平面上，已形式化实心前沿次外线的相等邻对跳时、全方向半平面支持门及其 $t=3,4,5$ 全八分区精确界（证明 $t=5$ 为 `B6` 首次分离方向支撑的最早时刻、精确分离锥为 $3/5<p/q<1$，并在 $3/5<p/q<4/5$ 上将 Life 渐近方向速度极限严格收紧），以及二维接缝组合与多簇自适应事件调度的完整主线：任意 $H\times K$ 打包左半平面在不知至多 19 格右上下文时，静态摘要至少需要 $2^{HK}$ 个状态（$HK$ 比特 / 特征维数）；保留可查询参考轨迹并采用可嵌套的 `CertifiedTile`/`SparseTile` 稀疏残差修补后，同一族实例只需 0 探针长跳时加与 $H,K,T$ 无关的常数次局部碰撞探针；接入全方向安全跳时（对角分离较切比雪夫光锥具渐近 4 倍优势）、无限视野载体永久逃逸定理、$D_4\times\text{相位}$ 对称群闭合载体库与多连通簇空间解耦后，`ClusterWorld.run` 可在无手写时间表下打破单活跃区凸包障碍；进一步地，`PlanarDynamic`、`PlanarAsync` 与 `PlanarMemo` 移除固定形状模板与模 4 步长限制，结合零模板在线周期认证、自学习 $D_4\times\text{相位}$ 轨道记忆表、紧盒复合灰烬回退与 16 法向世界级超平面递归异步分治，从空记忆表出发即可全自动收束混合周期动物园（$P=1,2,3,4,15$）、Life Pi-七联骨牌、24 格蜂巢环、3 源异步混沌及原始 5 格 Conway R-五联骨牌（$T=10^{50}+1{,}123$，稳定后 0 新增探针）；在此之上，`PlanarExpr`、`PlanarDAG` 与 `PlanarSynth` 建立了带四轴速度锥、一等公民稳定反应基元、16 条代数改写律与外部变量选路的共享结构表达式 DAG 及有类型组合综合编译器，支持线性时间符号因果准入（失败给出精确节点诊断）、$O(1)$ 符号跳时与不展开的 $O(\text{depth})$ 窗口解码，并将全部 $2^{HK}$-态 `PlanarIndex` 存储体以全定义函数编译进单个 1 叶共享 DAG（实测 $16\times 16$ 即 $2^{256}$ 态仅 770 节点，并在 $T=10^{50}+\cdots$ 完成多道探测碰撞、存储体及 $2^{30}$/$10^{24}$ 复合工厂精确查询）；最新一轮 `PlanarTimeCone` 与 `PlanarInteract` 进一步突破永久隔离限制，以分段时空包络 `TimeCone` 与保速度压扁构造闭合交互组合运算 $C = A \bowtie B$（`bowtie`，内核证 $D(C)=D(A)\cup D(B)$ 且全时空查询精确），支持新速度/灰烬/湮灭涌现、$(A\bowtie B)\bowtie E$ 二级及 $10^{50}$ 级联（零重演第一阶段与碰撞前历史）、自身背景次生反馈自闭环、$A\bowtie B$ 再平铺为 7 节点 $10^{30}$ 晶格、$10^{15}$ 元 `array1D` 的 $O(\log n)$ 外科手术交互（14 节点），以及不展开 $2^{256}$ 存储体与 $2^{40}$ 总线的物理 `AND` 门（全二维主线统一公理审计 6,070 条定理）。[相等邻对时钟](docs/planar-dimer.md) · [有限方向支持门](docs/planar-support.md) · [多步方向支撑与 B6 首次分离](docs/planar-support5.md) · [静态摘要面积下界](docs/planar-index.md) · [稀疏残差修补](docs/planar-residual.md) · [自适应事件调度器](docs/planar-scheduler.md) · [对称群载体库与多簇调度](docs/planar-cluster.md) · [零模板在线发现与异步分治](docs/planar-async.md) · [自学习轨道记忆化调度](docs/planar-memo.md) · [二维结构表达式与共享 DAG](docs/planar-dag.md) · [有类型组合综合编译器](docs/planar-synth.md) · [闭合交互组合代数 `A ⋈ B`](docs/planar-interact.md)

在递归结构生成与逆向合成主线上，[`OpenSlabGrammar`](CVLab/OpenSlabGrammar.lean) 建立了规则参数化（Life / HighLife）开放条带文法、嵌套开放框架与半径 $P$ 领圈全局因果不可分理论，并打通四级基准 L1–L4：[`HickersonAutoGrammar`](CVLab/HickersonAutoGrammar.lean) 在隐藏转移表与对齐码后从原始 3 相位位图自动精确恢复全部 132 条边与唯一偏移、导出 30 类最小二部团接口商，并证明 Hickerson 全语言任意长度飞船在每道组件接缝均严格不可分；[`open_grammar_synth.py`](experiments/open_grammar_synth.py) 从 4 艘原始 $c/3$ 点阵自动发现 306 类行为切面与递归环，合成未见定宽 9 不可分新飞船；[`SynthLifeC3Grammar`](CVLab/SynthLifeC3Grammar.lean) 零已知飞船从 `B3/S23` 与 $T^3=S_{(-1,0)}$ 自动合成位于 `hickerson_p3.json` 之外的指数分支全行不可分 $c/3$ 文法；[`SynthRuleSepP2`](CVLab/SynthRuleSepP2.lean) 零先验合成 HighLife 宽 3 与 Life 宽 4 不可分周期-2 族，并内核证明 Life 宽 3 不可分周期-2 振荡子的严格高度上界 $H\le 3$（统一公理审计 1,660 条传递闭包定理 / 976 条本轮定理，零意外公理）；紧随其后，[`InterfaceMinimality`](CVLab/InterfaceMinimality.lean) 借 32 位并行通道 SIMD `updateRowBits` 核验全部 2,784 条 Hickerson 非边物理失配，在无限 Conway Life 平面上证明 Bell 132 条边的 100% 物理必要性与底/顶接口各 30 类的零松弛不可压缩下界，而 [`RecursiveInteraction`](CVLab/RecursiveInteraction.lean) 与 [`recursive_interaction.py`](experiments/recursive_interaction.py) 在 $D_4\ltimes\mathbb{Z}^2$ 全仿射等距群上建立统一递归交互定理 `AffineRecChain` 与 $O(1)$ / $O(\log n)$ 直接时空求值器（同一套定理实例化 $180^\circ$ 旋转反冲链、Life/HighLife 双规则骑士斜移方块拉移链与 $\det=-1$ 对角滑移反射 Blinker 链，并零公式 0.92 秒自动发现 5 族认证递推链；统一公理审计 3,405 条传递闭包定理 / 484 条本轮定理，零意外公理）。[开放条带文法与四级逆向合成 L1–L4](docs/open-slab-grammar.md) · [仿射等距递归交互动力学与 30 类物理接口下界](docs/recursive-interaction.md)

## 复现

在仓库根目录运行。当前云环境已经把项目装入 `/workspace/.cvlab-venv`，并在 `/workspace/scratch/lean-4.19.0-linux/bin` 解包了 Lean。新环境可用 Python 3.12 以上版本和 Elan，仓库中的 `lean-toolchain` 会选定 Lean 4.19.0。

```sh
python -m venv .venv
. .venv/bin/activate
python -m pip install -e '.[test]'
python -m pytest -q
python experiments/compare_local_encodings.py
python experiments/coordinate_lift.py
python experiments/check_hickerson.py
python experiments/compare_strip_search.py
python experiments/compare_seam_interfaces.py
python experiments/controlled_boundary.py
python experiments/nested_feedback.py
python experiments/controlled_lift.py
python experiments/corner_feedback.py
python experiments/reachable_corner.py
python experiments/wire_protocol.py
python experiments/forbidden_frontier.py
python experiments/four_slot_frontier.py
python experiments/tiled_four_slot.py
python experiments/four_slot_chain.py
python experiments/coupled_window_search.py
python experiments/pruned_window_frontier.py
python experiments/seam_past_rank.py
python experiments/spatial_endpoint_cube.py
python experiments/spatial_endpoint_automaton.py
python experiments/spatial_temporal_endpoint.py
python experiments/spatial_endpoint_duration.py
python experiments/two_step_port_erasure.py
python experiments/spatial_cut_conflicts.py
python experiments/spatial_port_growth.py 1 2 3 4
python experiments/spatial_port_growth.py 3 --conflicts
python experiments/star_branch_behavior.py
python experiments/free_row_orbits.py --trace-width 11
python experiments/free_row_orbits.py --rank-lean-output /tmp/FreeRowRank24.lean
python experiments/middle_row_birth.py --isolated --word 11001001 --feedback-copies 8 --rank-through 8
python experiments/middle_row_birth.py --verify-up-to 0 --future-width 10 --fifth-polynomial
python experiments/middle_row_birth.py --verify-up-to 0 --word 11001001 --diagonal-gaps 5 --joint-through 8
quiet_certificate_dir=$(mktemp -d)
python experiments/joint_quiet_certificate.py --lean-directory "$quiet_certificate_dir"
for generated in "$quiet_certificate_dir"/JointQuiet*.lean; do
    name=${generated##*/}
    case "$name" in
        JointQuietShortest.lean) diff "$generated" "CVLab/$name" ;;
        *) diff "$generated" "CVLab/Certificates/$name" ;;
    esac
done
python experiments/quiet_band_languages.py --shorter-five --width-four-lean "$quiet_certificate_dir/QuietWidthFour.lean" --width-five-lean "$quiet_certificate_dir/QuietWidthFive.lean" --width-five-profile-lean "$quiet_certificate_dir/QuietWidthFiveProfiles.lean"
diff "$quiet_certificate_dir/QuietWidthFour.lean" CVLab/Certificates/QuietWidthFour.lean
diff "$quiet_certificate_dir/QuietWidthFive.lean" CVLab/Certificates/QuietWidthFive.lean
diff "$quiet_certificate_dir/QuietWidthFiveProfiles.lean" CVLab/Certificates/QuietWidthFiveProfiles.lean
python experiments/quiet_future_rank.py --lean "$quiet_certificate_dir/QuietWidthFiveRank.lean"
diff "$quiet_certificate_dir/QuietWidthFiveRank.lean" CVLab/Certificates/QuietWidthFiveRank.lean
python experiments/quiet_shortest_height.py --lean "$quiet_certificate_dir/QuietWidthFiveShortest.lean"
diff "$quiet_certificate_dir/QuietWidthFiveShortest.lean" CVLab/Certificates/QuietWidthFiveShortest.lean
python experiments/quiet_pool_rank.py --lean "$quiet_certificate_dir/QuietWidthFivePoolRank.lean"
diff "$quiet_certificate_dir/QuietWidthFivePoolRank.lean" CVLab/Certificates/QuietWidthFivePoolRank.lean
python experiments/quiet_pool_supports.py --out "$quiet_certificate_dir/QuietWidthFiveSupports.lean" --checks-out "$quiet_certificate_dir/QuietWidthFiveSupportChecks.lean"
diff "$quiet_certificate_dir/QuietWidthFiveSupports.lean" CVLab/Certificates/QuietWidthFiveSupports.lean
diff "$quiet_certificate_dir/QuietWidthFiveSupportChecks.lean" CVLab/Certificates/QuietWidthFiveSupportChecks.lean
python experiments/quiet_pool_supports.py --width 6 --width 7
python experiments/slot_interactions.py
python experiments/row_lift.py
python experiments/two_row_lift.py
python experiments/two_row_low_degree.py
python experiments/two_row_cubic.py
python experiments/two_row_lift.py --lean | diff - CVLab/Certificates/TwoRowLift.lean
python experiments/controlled_lift.py --lean | diff - CVLab/Certificates/ControlledLift.lean
python experiments/corner_feedback.py --lean open | diff - CVLab/Certificates/CornerOpen.lean
python experiments/corner_feedback.py --lean closed | diff - CVLab/Certificates/CornerClosed.lean
python experiments/reachable_corner.py --lean | diff - CVLab/Certificates/CornerReachable.lean
python experiments/wire_protocol.py --lean recognizers | diff - CVLab/Certificates/WireRecognizers.lean
python experiments/wire_protocol.py --lean windows | diff - CVLab/Certificates/CornerWindows.lean
python experiments/forbidden_frontier.py --lean | diff - CVLab/Certificates/ForbiddenFrontier.lean
python experiments/four_slot_frontier.py --lean | diff - CVLab/Certificates/FourSlotFrontier.lean
python experiments/coupled_window_search.py --lean | diff - CVLab/HighLifeBackwardCertificate.lean
python experiments/seam_past_rank.py --lean | diff - CVLab/Certificates/AdjacentPastRankData.lean
python experiments/spatial_endpoint_automaton.py --lean | diff - CVLab/Certificates/SpatialEndpointTableData.lean
python experiments/spatial_endpoint_automaton.py --lean-recognizers | diff - CVLab/Certificates/SpatialRecognizersData.lean
python experiments/spatial_endpoint_two_step_certificate.py life | diff - CVLab/Certificates/TwoStepSpatialLife.lean
python experiments/spatial_endpoint_two_step_certificate.py highLife | diff - CVLab/Certificates/TwoStepSpatialHighLife.lean
python experiments/spatial_endpoint_two_step_certificate.py life --graph | diff - CVLab/Certificates/TwoStepSpatialLifeGraph.lean
python experiments/spatial_endpoint_two_step_certificate.py highLife --graph | diff - CVLab/Certificates/TwoStepSpatialHighLifeGraph.lean
python experiments/spatial_color_certificate.py life | diff - CVLab/Certificates/TwoStepColorsLife.lean
python experiments/spatial_color_certificate.py highLife | diff - CVLab/Certificates/TwoStepColorsHighLife.lean
python experiments/spatial_cut_rank_certificate.py life | diff - CVLab/Certificates/TwoStepCutRankLife.lean
python experiments/spatial_cut_rank_certificate.py highLife | diff - CVLab/Certificates/TwoStepCutRankHighLife.lean
python experiments/spatial_three_step_certificate.py scope | diff - CVLab/Certificates/ThreeStepScopeData.lean
python experiments/spatial_three_step_certificate.py life | diff - CVLab/Certificates/ThreeStepLife.lean
python experiments/spatial_three_step_certificate.py highLife | diff - CVLab/Certificates/ThreeStepHighLife.lean
three_step_colors=$(mktemp -d)
python experiments/spatial_three_color_certificate.py "$three_step_colors"
diff "$three_step_colors/ThreeStepColorData.lean" CVLab/Certificates/ThreeStepColorData.lean
diff "$three_step_colors/ThreeStepColorsLife.lean" CVLab/Certificates/ThreeStepColorsLife.lean
diff "$three_step_colors/ThreeStepColorsHighLife.lean" CVLab/Certificates/ThreeStepColorsHighLife.lean
python experiments/spatial_cut_clique_certificate.py life | diff - CVLab/Certificates/ThreeStepCutCliqueLife.lean
python experiments/spatial_cut_clique_certificate.py highLife | diff - CVLab/Certificates/ThreeStepCutCliqueHighLife.lean
python experiments/controlled_boundary.py --lean | diff - CVLab/Certificates/ControlledStripData.lean
python experiments/generate_lean_examples.py | diff - CVLab/Examples.lean
python experiments/generate_lean_rank.py dead | diff - CVLab/Certificates/DeadBoard.lean
python experiments/generate_lean_rank.py torus | diff - CVLab/Certificates/TorusBoard.lean
python experiments/generate_lean_strip.py | diff - CVLab/Certificates/StripResults.lean
python experiments/generate_lean_hickerson.py | diff - CVLab/Certificates/HickersonData.lean
lake build CVLab.Certificates.TwoStepSpatialHighLifeGraph
lake build CVLab.Certificates.TwoStepSpatialLifeGraph
lake build CVLab.Certificates.TwoStepColorsLife
lake build CVLab.Certificates.TwoStepColorsHighLife
lake build CVLab.Certificates.TwoStepCutRankLife
lake build CVLab.Certificates.TwoStepCutRankHighLife
lake build CVLab.Certificates.ThreeStepLife
lake build CVLab.Certificates.ThreeStepHighLife
lake build CVLab.Certificates.ThreeStepColorsLife
lake build CVLab.Certificates.ThreeStepColorsHighLife
lake build CVLab.Certificates.ThreeStepCutCliqueLife
lake build CVLab.Certificates.ThreeStepCutCliqueHighLife
lake build CVLab.QuietVerticalWidthFiveTable
lake build CVLab.QuietVerticalWidthFive
lake build CVLab.QuietVerticalShortest
lake build CVLab.QuietVerticalPoolRank
lake build CVLab.QuietVerticalPoolSupport CVLab.PlaneLinearObstruction CVLab.PolynomialCone CVLab.CausalSynthesis CVLab.PlanarFrontDegree CVLab.SparsePinnedCausal CVLab.SignedCausalExamples CVLab.SignedFragments CVLab.SignedSeamSolver CVLab.AffineCausalGate CVLab.BooleanCircuitSolver
lake env lean experiments/causal_mixed.lean
python experiments/guarded_swap.py
python experiments/temporal_swap.py
python experiments/diagonal_glider_grid.py
lake env lean experiments/diagonal_grid_certificate.lean
python experiments/diagonal_eater_grid.py
lake env lean experiments/diagonal_eater_certificate.lean
python experiments/planar_perturbation.py
lake env lean experiments/planar_perturbation_certificate.lean
python experiments/glider_routing.py
python experiments/guarded_glider_output.py
python experiments/delayed_glider_receiver.py
python experiments/unbounded_glider_chain.py
python experiments/stopped_relay_network.py
python experiments/five_input_retreat.py
python experiments/five_input_retreat.py --lean | diff - CVLab/Certificates/FiveInputRetreatData.lean
lake env lean experiments/guarded_glider_certificate.lean
python experiments/stencil_folded_strips.py
python experiments/stencil_recontact.py
python experiments/stencil_recontact.py --minimize
lake env lean experiments/causal_separator_width.lean
lake env lean experiments/causal_strip.lean
python experiments/causal_strip_frontier.py
python experiments/causal_tree_width.py
python experiments/contiguous_seam_codes.py
python experiments/column_seam_late.py --through 6
python experiments/column_seam_late.py --three-step-data
python experiments/seam_count_transfer.py
python experiments/seam_junctions.py
lake env lean experiments/seam_junctions.lean
python experiments/seam_periods.py
python experiments/column_front.py
python experiments/quiet_seam_probes.py
lake env lean experiments/quiet_seam_probes.lean
python experiments/quiet_seam_banks.py
lake env lean experiments/quiet_seam_banks.lean
python experiments/quiet_seam_transfers.py
lake env lean experiments/quiet_seam_transfers.lean
python experiments/quiet_seam_second.py
python experiments/quiet_seam_second.py --lean-data
lake env lean experiments/quiet_seam_second.lean
python experiments/quiet_seam_mixed.py
lake env lean experiments/quiet_seam_mixed.lean
python experiments/exterior_cut_phases.py
lake env lean experiments/exterior_cut_phases.lean
python experiments/column_profile_codes.py
lake env lean experiments/column_profile_codes.lean
python experiments/one_column_two_step.py
lake env lean experiments/one_column_two_step.lean
python experiments/one_column_two_step_rank.py | cmp - CVLab/Certificates/OneColumnTwoStepRankData.lean
lake env lean experiments/one_column_two_step_rank.lean
python experiments/shared_east_two_step.py
python experiments/one_column_run_frames.py
lake env lean experiments/one_column_run_frames.lean
python experiments/one_column_run_inverse.py
lake env lean experiments/one_column_run_inverse.lean
python experiments/one_column_time_schedule.py
lake env lean experiments/one_column_time_schedule.lean
python experiments/computational_expressions.py
python experiments/sparse_run_search.py
python experiments/moving_band_separators.py
python experiments/moving_band_seam_chain.py
python experiments/moving_band_seam_capacity.py
python experiments/moving_band_delayed_probe.py
python experiments/delayed_block_layouts.py
python experiments/delayed_block_grid.py
python experiments/delayed_block_dense.py
python experiments/delayed_block_named.py
python experiments/delayed_block_independent.py
python experiments/delayed_block_tree.py
python experiments/delayed_block_tree_observed.py
python experiments/delayed_block_ring.py
python experiments/delayed_block_book.py
python experiments/delayed_block_input_graph.py
python experiments/moving_band_spaced_seam.py
python experiments/moving_band_one_step_seam.py
python experiments/moving_band_one_step_capacity.py
python experiments/moving_band_one_step_capacity.py --lean | cmp - CVLab/Certificates/OneStepSeamDfa.lean
python experiments/moving_band_one_step_capacity.py --counts-lean | cmp - CVLab/Certificates/OneStepSeamCounts.lean
lake env lean --run experiments/moving_band_one_step_capacity.lean
lake env lean experiments/moving_band_compact_seam.lean
lake env lean --run experiments/moving_band_bit_seam.lean
python experiments/moving_band_seam_candidates.py
lake env lean experiments/moving_band_seam_quotient.lean
python experiments/moving_band_three_column_code.py
python experiments/column_seam_probes.py --through 6 --samples 5000
python experiments/column_seam_probes.py --three-step-data
python experiments/column_seam_lean.py 4 life | cmp - CVLab/Certificates/ColumnSeam4Life.lean
python experiments/column_seam_lean.py 4 highlife | cmp - CVLab/Certificates/ColumnSeam4HighLife.lean
python experiments/column_seam_probes.py --isolated-counts --through 5 --samples 5000
lake env lean experiments/rectangular_sweep_width.lean
python experiments/uniform_rows.py
lake env lean experiments/highlife_verified_coefficients.lean
g++ -O3 -std=c++20 -fopenmp experiments/highlife_row_coefficients.cpp -o /tmp/cvlab-highlife-row-coefficients
OMP_NUM_THREADS=3 /tmp/cvlab-highlife-row-coefficients 23
python experiments/periodic_columns.py
lake build CVLab.Certificates.SeventhNeighbors
lake build CVLab.Certificates.EighthLifeCenter
lake build CVLab.Certificates.EighthHighCenter
lake build CVLab.Certificates.EighthRunEdges
lake build CVLab.PeriodicFifthIndexed CVLab.PeriodicTrailProgram
lake env lean --run experiments/periodic_columns.lean
lake build CVLab.Certificates.NinthOuterLife
lake build CVLab.Certificates.NinthInnerLife
lake build CVLab.Certificates.NinthOuterHighLife
lake build CVLab.Certificates.NinthInnerHighLife
lake build CVLab.PeriodicNinthPiece CVLab.PeriodicNinthHighCut
lake build CVLab.PeriodicNinthIndexed
lake env lean --run experiments/periodic_ninth.lean
lake env lean --run experiments/uniform_macro.lean
lake env lean --run experiments/period_two_stripe.lean
lake env lean --run experiments/period_two_phase_seam.lean
lake env lean --run experiments/period_two_signal_overlap.lean
lake env lean --run experiments/period_two_receiver_preimage.lean
lake env lean --run experiments/period_two_projected_preimage.lean
lake env lean --run experiments/life_bands.lean
lake env lean --run experiments/life_band_index.lean
lake env lean --run experiments/life_band_shared_residues.lean
lake env lean --run experiments/life_band_edits.lean
python experiments/periodic_gap_cut.py
python experiments/periodic_ninth_kernel.py --directory /tmp/cvlab-highlife-ninth
python experiments/stencil_endpoint_certificates.py life | cmp - CVLab/Certificates/StencilEndsLife.lean
python experiments/stencil_endpoint_certificates.py highlife | cmp - CVLab/Certificates/StencilEndsHighLife.lean
python experiments/stencil_repeated_endpoint_certificates.py life | cmp - CVLab/Certificates/StencilRepeatedEndsLife.lean
python experiments/stencil_repeated_endpoint_certificates.py highlife | cmp - CVLab/Certificates/StencilRepeatedEndsHighLife.lean
lake build
lake env lean --run experiments/front_boundary_phase.lean
lake env lean --run experiments/front_sixth_action_codec.lean
lake env lean --run experiments/front_sixth_age_transfer.lean
lake env lean --run experiments/front_sixth_supplement.lean
lake env lean --run experiments/front_sixth_age_graph.lean
lake env lean --run experiments/front_sixth_one_step.lean
lake env lean --run experiments/front_sixth_horizon.lean
lake env lean --run experiments/front_sixth_horizon_graph.lean
lake env lean --run experiments/front_sixth_horizon_separation.lean
lake env lean --run experiments/front_sixth_all_ages.lean
lake env lean --run experiments/front_sixth_all_ages_bits.lean
lake env lean --run experiments/front_sixth_cut_window.lean
lake env lean --run experiments/front_sixth_all_ages_graph.lean
lake env lean --run experiments/front_sixth_all_ages_power.lean
lake env lean --run experiments/front_sixth_dense.lean
lake env lean --run experiments/front_sixth_dense_algebra.lean
lake env lean --run experiments/front_sixth_age_obstruction.lean
lake env lean --run experiments/front_sixth_three_phase_lower.lean
lake env lean --run experiments/front_sixth_separator.lean
lake env lean --run experiments/front_sixth_adaptive.lean
lake env lean --run experiments/front_sixth_span.lean
lake env lean --run experiments/front_sixth_relative_history.lean
lake env lean --run experiments/front_sixth_universal.lean
lake env lean --run experiments/front_sixth_placement.lean
lake env lean --run experiments/front_sixth_pair.lean
lake env lean --run experiments/front_sixth_joint.lean
lake env lean --run experiments/front_sixth_many.lean
lake env lean --run experiments/front_sixth_subset.lean
lake env lean --run experiments/front_sixth_exact_one.lean
lake env lean --run experiments/front_sixth_exact_tree.lean
lake env lean --run experiments/front_sixth_exact_cache.lean
lake env lean --run experiments/front_sixth_exact_patterns.lean
lake env lean --run experiments/front_sixth_exact_phase.lean
lake env lean --run experiments/front_sixth_exact_one_hole.lean
lake env lean --run experiments/front_sixth_mask_codes.lean
lake env lean --run experiments/front_sixth_mask_engine.lean
lake env lean --run experiments/front_sixth_mask_sparse.lean
lake env lean --run experiments/front_sixth_mask_direct.lean
lake env lean --run experiments/front_sixth_mask_observe.lean
lake build CVLab.PlanarIndexLower CVLab.PlanarIndexRepair CVLab.PlanarScheduler CVLab.PlanarCluster
lake env lean experiments/planar_index.lean
lake env lean experiments/planar_residual.lean
lake env lean experiments/planar_scheduler.lean
lake env lean --run experiments/planar_index.lean | PYTHONPATH=src python3 experiments/planar_index.py
lake env lean --run experiments/planar_residual.lean | PYTHONPATH=src python3 experiments/planar_residual.py
lake env lean --run experiments/planar_scheduler.lean | PYTHONPATH=src python3 experiments/planar_scheduler.py
lake env lean --run experiments/planar_cluster.lean | PYTHONPATH=src python3 experiments/planar_cluster.py
lake env lean --run experiments/planar_async.lean | PYTHONPATH=src python3 experiments/planar_async.py
lake env lean --run experiments/planar_memo.lean | PYTHONPATH=src python3 experiments/planar_memo.py
lake build CVLab.PlanarDAG
lake env lean --run experiments/planar_dag.lean | PYTHONPATH=src python3 experiments/planar_dag.py
lake build CVLab.PlanarSupport5 CVLab.PlanarSynth
lake env lean --run experiments/planar_support5.lean | PYTHONPATH=src python3 experiments/planar_support5.py
lake env lean --run experiments/planar_synth.lean | PYTHONPATH=src python3 experiments/planar_synth.py
lake build CVLab.PlanarTimeCone CVLab.PlanarInteract
lake env lean --run experiments/planar_interact.lean | PYTHONPATH=src python3 experiments/planar_interact.py
lake env lean experiments/planar_audit.lean
lake build CVLab.OpenSlabGrammar CVLab.HickersonAutoGrammar CVLab.SynthLifeC3Grammar CVLab.SynthRuleSepP2
lake env lean experiments/open_grammar_audit.lean
PYTHONPATH=src python3 experiments/open_grammar_synth.py
lake build CVLab.RecursiveInteraction CVLab.InterfaceMinimality
lake env lean experiments/round10_audit.lean
PYTHONPATH=src python3 experiments/recursive_interaction.py
lake env lean CVLab/Audit.lean
```

Python 的模拟和实验只依赖标准库，使用精确整数和位运算。采用随机抽样的实验在脚本内固定种子。边界、参数与结果见 [数学笔记](docs/foundations.md) 和 [历史文法](docs/hickerson.md)。

首次 Lean 构建的主要开销是重放有限证书。按上述独立构建目标依次核对二步、三步和宽五证书，可降低峰值内存。第八、九线的局部证书也可按上面的各目标依次核验。仓库中的生成数据由 Lean 内核重新核对，Python 生成器用于复现数据文件。

HighLife 第九线最后两项检查由上面的 `periodic_ninth_kernel.py` 重放。它分开保存 25 个 Lean 分块，并在同一目录组装 `HighLifeNinthExact.lean` 和公理审计。中断后用同一目录重跑，可复用已通过核验且依赖未变的分块。默认串行，可用 `--jobs 2` 运行两块。

HighLife 第 18 代精确次数的独立 Lean 重放首次约需 15 分钟。默认并行三个进程。可用 `--jobs 1` 缩小峰值内存，也可以用下面的命令保留生成的证明和编译结果。重跑会复用未改变的分段。

```sh
python experiments/highlife18_kernel.py --directory /tmp/cvlab-highlife18
```

最早到达接缝的五步锐界可以分别重放。每条规则首次约需 4 分钟。外侧试验和响应由 Python 生成，Lean 内核逐批检查局部回放、响应分区和锐界，并报告最终定理的公理依赖。

```sh
python experiments/column_seam_lean.py 5 life --split 8 --audit > /tmp/ColumnSeam5Life.lean
lake env lean /tmp/ColumnSeam5Life.lean
python experiments/column_seam_lean.py 5 highlife --split 8 --audit > /tmp/ColumnSeam5HighLife.lean
lake env lean /tmp/ColumnSeam5HighLife.lean
```

六步证书可用 `--minimize` 去掉冗余试验。分模块重放会在指定目录保留生成的源码和验证结果，默认每次核验一个模块。

```sh
python experiments/column_seam_lean.py 6 life --minimize --split 8 --audit > /tmp/ColumnSeam6Life.lean
lake env lean /tmp/ColumnSeam6Life.lean
python experiments/column_seam_lean.py 6 highlife --minimize --split 8 --audit --directory /tmp/cvlab-seam6-highlife
```
