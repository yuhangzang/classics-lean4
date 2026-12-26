# F001 · 肯普（1877）逐条对照

[English](README.md) · **简体中文**

Lean 能检查证明对不对，却不能检查形式命题是不是肯普的意思。这一页把两者并排列出，供人核对。

| 文件 | 内容 |
|---|---|
| [Statements.lean](Statements.lean) | 全部定义和命题，不含证明。审核时读这一个文件即可。 |
| [Main.lean](Main.lean) | 每条命题各有一个证明。较长的推导在 `Peaucellier.lean`、`Hart.lean` 和 `Trisector.lean`。 |
| [Examples.lean](Examples.lean) | 给出具体杆长、满足各项前提的连杆，以及去掉前提后的反例。 |

**底本**　A. B. 肯普《怎样画一条直线》（麦克米伦，1877 年），引文据[古腾堡计划的录文](https://www.gutenberg.org/ebooks/25155)。已对照[扫描页](https://www.gutenberg.org/files/25155/25155-page-images/)核对，页码为原书页码。中文见[译本](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/)。

## 命题

| | 肯普原文 | 形式命题的意思 | 命题 / 证明 | 与原书的差别 |
|---|---|---|---|---|
| K1 | “from the symmetry of the construction of the cell, O, C, P, all lie in the same straight line”（第 [14](https://www.gutenberg.org/files/25155/25155-page-images/p0014.png) 页，图七，[译文](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/peaucellier/)） | 波塞利耶单元里，O、C、P 三点共线。 | `PeaucellierCollinear` / `peaucellier_collinear` | 假定 A ≠ B、C ≠ P。肯普直接从图上看出。 |
| K2 | “OC·OP is always constant, however far or near C and P may be to O”（第 [15](https://www.gutenberg.org/files/25155/25155-page-images/p0015.png) 页） | OC·OP = \|OA² − AP²\|。带符号的式子在 O 位于 C、P 之间时为负。 | `PeaucellierProduct` / `peaucellier_product` | 也包括图九，那里长杆和短杆互换。 |
| K3 | “P will describe the straight line PM perpendicular to the line OQ”（第 [14](https://www.gutenberg.org/files/25155/25155-page-images/p0014.png) 页，图六、图七） | 若 QC = QO 且 C ≠ O，则 P 在一条垂直于 OQ 的固定直线上。 | `PeaucellierStraightLine` / `peaucellier_straight_line` | **较弱**：只证明 P 不离开直线，没有证明它能走过多长一段。 |
| K4 | “O C P O′ lie in the same straight line”（第 [19](https://www.gutenberg.org/files/25155/25155-page-images/p0019.png) 页，图十二，[译文](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/four-bars/)） | 按同一比例分割各杆的四点共线。 | `HartCollinear` / `hart_collinear` | 假定它不是普通平行四边形。比例可以任取，分点落在铰链以外也成立。 |
| K5 | “the product OC·OP is constant”“similarly it may be shown that O′P·O′C is constant, as also OC·CO′ and OP·PO′”（第 [19](https://www.gutenberg.org/files/25155/25155-page-images/p0019.png)–[20](https://www.gutenberg.org/files/25155/25155-page-images/p0020.png) 页） | 四个乘积都等于 \|t(1 − t)(b² − a²)\|。 | `HartProducts` / `hart_products` | **较强**：给出了常数，并证明四个乘积相等。 |
| K6 | “we get a five-link straight line motion”（第 [20](https://www.gutenberg.org/files/25155/25155-page-images/p0020.png) 页） | 若 QC = QO 且 C ≠ O，则 P 在一条垂直于 OQ 的固定直线上。 | `HartStraightLine` / `hart_straight_line` | 较弱之处同 K3。 |
| K7 | “The pointed links rotate with equal velocity in opposite directions”（第 [40](https://www.gutenberg.org/files/25155/25155-page-images/p0040.png) 页，图三十、三十一，[译文](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/trisection/)） | 外侧两杆分居中间杆的两边，与它的夹角相等。 | `ReversorEqualTurns` / `reversor_equal_turns` | 比较的是位置，不是速度。两个单元的大小只须相似，与肯普注 10 一致；但必须共用一根杆，小单元还要按图铰接在大单元的杆上。 |
| K8 | “four pointed links radiating from a centre at equal angles”（第 [41](https://www.gutenberg.org/files/25155/25155-page-images/p0041.png) 页，图三十二） | 相邻尖头杆的有向夹角相等。 | `TrisectorEqualTurns` / `trisector_equal_turns` | 三个单元的大小只须相似，连接方式同 K7。 |
| K9 | “if I open out the two extreme ones to any desired angle, you will see that the two intermediate ones will exactly trisect the angle”（第 [41](https://www.gutenberg.org/files/25155/25155-page-images/p0041.png)–[42](https://www.gutenberg.org/files/25155/25155-page-images/p0042.png) 页） | 若每步转角小于 60°，中间两杆三等分外侧两杆的夹角。 | `TrisectorTrisects` / `trisector_trisects` | **写明了条件**：每步转角 θ 满足 \|θ\| < 60°。肯普没有说明指的是杆的哪一种位置，而只看外侧两杆定不下来。这不是说肯普错了。 |

## 原书靠图说明的前提

| 前提 | 去掉以后 |
|---|---|
| 菱形没有压扁（C ≠ P） | 杆长取 17 和 10，OC·OP 可以是 81，而不是 189。 |
| 哈特单元是交叉的 | 杆长 3、4、3、4 也能围成矩形，这时乘积是 25/4，而不是 7/4。 |
| 小单元铰接在大单元的杆上 | 把小单元沿共用杆翻转，两个单元仍然相似，但两步转角方向相反，不再相等。 |
| 每步转角小于 60° | 杆长相同，外侧两杆同样相距 90°，中间两杆却至少有两种位置：每步转 −30° 时三等分这个角，每步转 +90° 时不三等分。每步转 −150° 也符合，但没有形式化。 |

四条都在 `Examples.lean` 里证明了。A ≠ B 排除的是菱形沿另一条对角线压扁，这里没有给反例。

## 没有形式化的内容

- 是否外侧两杆的任意夹角都能用小于 60° 的转角达到。
- 运动过程。每条命题只讲连杆的一个位置，没有证明各杆能从一个位置连续地动到另一个位置，也没有处理肯普注 12 说的死点。
- 图十的单元，以及画大半径圆的方法（第 [26](https://www.gutenberg.org/files/25155/25155-page-images/p0026.png)–[27](https://www.gutenberg.org/files/25155/25155-page-images/p0027.png) 页，图十七）。
- 西尔维斯特的斜缩放仪和四板机构（图十三至十六）。
- 双风筝和由它组成的连杆（图十八至二十七）。
- 西尔维斯特的等分角器（图三十三），以及把角分成三份以上。

## 原书的一处笔误

第 [15](https://www.gutenberg.org/files/25155/25155-page-images/p0015.png) 页说直线的距离取决于“OA² − OP²”，应为 OA² − AP²。同一页上方刚推出 OA² − AP² = OC·OP，K3 也得出同样的结果。OP 会随连杆移动而变，不能决定一条固定直线的距离。扫描页上印的就是 OP，所以这是原书的错误，不是录文抄错。
