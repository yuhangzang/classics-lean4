# 克鲁帕（1913）—德马聚尔（1988）桥梁逐条对照

[English](README.md) · **简体中文**

**底本与文献**　E. 克鲁帕《从两幅已知内参的透视图测定三维物体》（1913 年，[中译本](https://yuhangzang.github.io/zh/translations/kruppa-1913/)，[arXiv:1801.01454](https://arxiv.org/pdf/1801.01454)）；M. 德马聚尔《关于两个三维重建问题》（[INRIA RR-0882](https://inria.hal.science/inria-00075672)，1988 年）；O. 福热拉、S. 梅班克《由点匹配恢复运动：解的重数》（[INRIA RR-1157](https://inria.hal.science/inria-00075401)，1990 年）。完整推导、反例与范围说明见[网站形式化解读](https://yuhangzang.github.io/zh/blog/math/kruppa-demazure/)及前篇[代数新解](https://yuhangzang.github.io/zh/blog/math/kruppa-1913/)。

## 命题

| 原典或代数陈述 | 形式命题的意思 | 命题 / 证明 | 与原典的范围对照 |
|---|---|---|---|
| 克鲁帕（1913）式 (4)–(6b)：倒数换元 `x = Φ(u)` 与公因子约分 | 交叉相乘原式 (4)、(4a)、(4b) 在任意交换环上分解出坐标乘积因子；在任意整环上当各坐标均非零时与化简式 (6) 及 `A = B = 0` 充要等价。 | [`ReciprocalReductionEquiv`](Statements.lean#L244) / [`reciprocal_reduction_equiv`](Main.lean#L18) | 明文写出 `u₁u₂u₃ ≠ 0` 与 `u'₁u'₂u'₃ ≠ 0`；采用交叉相乘分子形式避免形式除零。 |
| 克鲁帕（1913）式 (7)：二次变换 `u' = Σ(u)` 与三个基点 `d̄, ē, p̄` | `Σ(u) = (X u) × (Y u)` 恒满足两条式 (6)，在 `Σ(u) ≠ 0` 时唯一确定 `u'` 的射影类，且在 `Φ(d)`、`Φ(e)` 与 `p̄` 处恒为零。 | [`QuadraticMapCharacterization`](Statements.lean#L261) / [`quadratic_map_characterization`](Main.lean#L23) | 用无除法 `Φ(d), Φ(e)` 及泛交换环铅笔恒等式 `det(s X + t Y) = s t (g s + h t)` 统一证明。 |
| 和式消元 `M + N − 2C = Q` 与 `A + B = Q C' − Q' C` | 借不含 `u₃` 的 `Q = M + N − 2C`，在任意交换环上无需展开六次式即将 `A + B` 改写为 `Q C' − Q' C`。 | [`CornerCSumIdentity`](Statements.lean#L276) / [`corner_c_sum_identity`](Main.lean#L31) | 对任意交换环无条件成立。 |
| 福热拉与梅班克（1990）第 5.6 节：顶点 `c = (0 : 0 : 1)` 处的梯度抵消 | 在 `c = (0 : 0 : 1)` 处，`Σ(c)` 落在 `c'` 方向上，两条六次式均为零，且沿任意射线 `(t vx, t vy, 1)` 和式 `A + B` 均含因子 `t²`。 | [`UniversalTangencyAtC`](Statements.lean#L284) / [`universal_tangency_at_c`](Main.lean#L35) | 无条件证出 `∇A(c) + ∇B(c) = 0`；曲线光滑所需 `∇A(c) ≠ 0` 拆入下一条见证命题。 |
| 顶点 `c = (0 : 0 : 1)` 处的二阶接触整数见证 | 在整系数双视图见证上，`Σ(c) = (0, 0, −3) ≠ 0`，`A, B` 具非零相反一次项 `∓9 x`，切线分支 `(0, t, 1)` 上 `B ≡ 0` 而 `A = −9 t² + 24 t³ − 16 t⁴`（归一后为 `−t²`）。 | [`SimpleTangencyWitnessAtC`](Statements.lean#L298) / [`simple_tangency_witness_at_c`](Main.lean#L39) | 同时给出原始 `Σ` 的二阶系数 `−9` 与归一 `u'₃ = 1` 后的 `−1`；未形式化局部环交数长度定义。 |
| `M, N, C` 与 `Q` 的无分母 `2 × 2` Gram 矩阵表示 | 定义伴随极线矩阵 `L̂ = adj(H)ᵀ diag(u) W`，对任意交换环及任意 `3 × 3` 矩阵 `H` 恒有 `L̂ᵀ L̂ = [[N, C], [C, M]]` 及 `‖p̂ − q̂‖² = Q`。 | [`AdjugateConicsGram`](Statements.lean#L317) / [`adjugate_conics_gram`](Main.lean#L42) | **更强：** 以伴随矩阵替代逆矩阵，彻底消去 `det H ≠ 0` 假设与因子 `Δ`。 |
| `Ê = L̂' J L̂ᵀ` 的五点极线匹配与右、左核方程 | `Ê` 无条件满足前三对基准视线匹配，将任意 `(H d, H' d')` 映为 `(det H)(det H') eq6(d, d', u, u')`，使 `H Φ(u), H' Φ(u')` 分别满足右、左核方程且 `det Ê = 0`。 | [`EpipolarMatchingBridge`](Statements.lean#L326) / [`epipolar_matching_bridge`](Main.lean#L46) | 对任意交换环无条件成立。 |
| 德马聚尔（1988）本质矩阵三次方程 `2 E Eᵀ E − tr(E Eᵀ) E = 0` | 任意交换环上恒有 `2 Ê Êᵀ Ê − tr(Ê Êᵀ) Ê = L̂' [[T, 2A], [2B, −T]] J L̂ᵀ`；在 `char K ≠ 2` 的域上且标架可逆、坐标非零时，三次式为零当且仅当 `A = B = T = 0`（若 `C ≠ 0 ∨ C' ≠ 0` 则当且仅当 `A = B = 0`）。 | [`DemazureCubicBridge`](Statements.lean#L338) / [`demazure_cubic_bridge`](Main.lean#L50) | **显式代数条件：** 逆向消去系数 `2` 要求域特征 `char K ≠ 2`。 |
| 坐标三角形边外本质矩阵的反向唯一重构 | 在 `char K ≠ 2` 的域上且两标架可逆时，任意满足五对匹配与德马聚尔三次方程、右左核向量落在三角形边外的非零矩阵必与 `Ê(u, u')` 成比例，且迫使式 (6) 与 `A = B = T = 0` 成立。 | [`EssentialMatrixConverse`](Statements.lean#L359) / [`essential_matrix_converse`](Main.lean#L55) | 明文限定核方向不落在坐标三角形三边上。 |
| 删去四条推导条件时的边界反例群 | 分别展示直接去掉 `uᵢ ≠ 0`、`Σ(u) ≠ 0`、`C ≠ 0 ∨ C' ≠ 0` 或 `char K ≠ 2`（在 `𝔽₂` 上）时一般蕴含失效的四组机器验证反例。 | [`BridgeCounterexamples`](Statements.lean#L380) / [`bridge_counterexamples`](Main.lean#L60) | 具名构造见 [`Examples.lean`](Examples.lean)，全部仅依赖标准公理通过审计。 |
| 福热拉与梅班克（1990）表 1 十次式的 10 个互异实根 | 该 80 位整系数十次式在 `-6` 至 `11` 的 11 个有理采样点处严格正负交替，由介值定理与次数上界给出恰有 10 个互异实根。 | [`FM1990TenRealRoots`](Statements.lean#L404) / [`fm1990_ten_real_roots`](Main.lean#L63) | 认证原报告印出的十次式实根个数；从表 1 五对像点消元导出该式的步骤见前篇脚本。 |
| 有理标定场景上至少 10 个复本质矩阵解（下界） | 在整视线标定场景 `witnessScene ℂ` 上，无重根十次整系数消元式的 10 个复根经 `Σ` 与 Gram 桥梁回代，构造出 10 对互不成比例的合法核点与满足 `tr(Ê Êᵀ) ≠ 0` 的本质矩阵。 | [`RationalSceneAtLeastTenSolutions`](Statements.lean#L410) / [`rational_scene_at_least_ten_solutions`](Main.lean#L66) | 在显式 `SO(3, ℤ)` 标定场景上完成端到端认证；向一般位置 Zariski 开集的维数外推见前篇。 |
| 德马聚尔（1988）定理 6.4 的具体场景上界：至多 10 个射影解 | 在同一 `witnessScene ℂ` 上，四维线性匹配零空间中的 `10 × 10` 纯三次可逆系数阵排除 `d = 0` 无穷远解，并将任意互不成比例解族的规模限制在 `≤ 10`。 | [`RationalSceneAtMostTenSolutions`](Statements.lean#L438) / [`rational_scene_at_most_ten_solutions`](Main.lean#L69) | 对所有合法解量化，不预先假定解来自 `Σ` 回代或落在 `d ≠ 0` 仿射片内。 |
| `witnessScene ℂ` 上十个代表解的存在唯一覆盖（`∃! i`） | 合并上下界定理，`witnessScene ℂ` 的任意合法复本质矩阵解都存在且唯一（`∃! i`）射影等价于克鲁帕六次式构造出的 10 个代表之一。 | [`RationalSceneExactTenSolutions`](Statements.lean#L448) / [`rational_scene_exact_ten_solutions`](Main.lean#L73) | 仅由第 12、13 条主定理导出，通过标准公理审计。 |
