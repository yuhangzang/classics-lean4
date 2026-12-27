# F001 · 肯普（1877）逐条对照

[English](README.md) · **简体中文**

**底本**　A. B. 肯普《怎样画一条直线》（麦克米伦，1877 年），引文据[古腾堡计划录文](https://www.gutenberg.org/ebooks/25155)并核对[扫描页](https://www.gutenberg.org/files/25155/25155-page-images/)（页码为原书页码）。中文见[译本](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/)，反例与完整解读见[网站解读](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/)。

## 命题

| 肯普原文 | 形式命题的意思 | 命题 / 证明 | 与原书的差别 |
|---|---|---|---|
| “from the symmetry of the construction of the cell, O, C, P, all lie in the same straight line”（第 [14](https://www.gutenberg.org/files/25155/25155-page-images/p0014.png) 页，图七，[译文](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/peaucellier/)） | 波塞利耶单元里，O、C、P 三点共线。 | [`PeaucellierCollinear`](Statements.lean#L41) / [`peaucellier_collinear`](Main.lean#L18) | 假定 A ≠ B、C ≠ P。肯普直接从图上看出。 |
| “OC·OP is always constant, however far or near C and P may be to O”（第 [15](https://www.gutenberg.org/files/25155/25155-page-images/p0015.png) 页） | OC·OP = \|OA² − AP²\|。带符号的式子在 O 位于 C、P 之间时为负。 | [`PeaucellierProduct`](Statements.lean#L46) / [`peaucellier_product`](Main.lean#L29) | 也包括图九，那里长杆和短杆互换。 |
| “P will describe the straight line PM perpendicular to the line OQ”（第 [14](https://www.gutenberg.org/files/25155/25155-page-images/p0014.png) 页，图六、图七） | 若 QC = QO 且 C ≠ O，则 P 在一条垂直于 OQ 的固定直线上。 | [`PeaucellierStraightLine`](Statements.lean#L53) / [`peaucellier_straight_line`](Main.lean#L35) | **较弱**：只证明 P 不离开直线，没有证明它能走过多长一段。 |
| “O C P O′ lie in the same straight line”（第 [19](https://www.gutenberg.org/files/25155/25155-page-images/p0019.png) 页，图十二，[译文](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/four-bars/)） | 按同一比例分割各杆的四点共线。 | [`HartCollinear`](Statements.lean#L91) / [`hart_collinear`](Main.lean#L39) | 假定它不是普通平行四边形。比例可以任取，分点落在铰链以外也成立。 |
| “the product OC·OP is constant”“similarly it may be shown that O′P·O′C is constant, as also OC·CO′ and OP·PO′”（第 [19](https://www.gutenberg.org/files/25155/25155-page-images/p0019.png)–[20](https://www.gutenberg.org/files/25155/25155-page-images/p0020.png) 页） | 四个乘积都等于 \|t(1 − t)(b² − a²)\|。 | [`HartProducts`](Statements.lean#L96) / [`hart_products`](Main.lean#L48) | **较强**：给出了常数，并证明四个乘积相等。 |
| “we get a five-link straight line motion”（第 [20](https://www.gutenberg.org/files/25155/25155-page-images/p0020.png) 页） | 若 QC = QO 且 C ≠ O，则 P 在一条垂直于 OQ 的固定直线上。 | [`HartStraightLine`](Statements.lean#L105) / [`hart_straight_line`](Main.lean#L77) | 较弱之处同波塞利耶直线定理。 |
| “The pointed links rotate with equal velocity in opposite directions”（第 [40](https://www.gutenberg.org/files/25155/25155-page-images/p0040.png) 页，图三十、三十一，[译文](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/trisection/)） | 外侧两杆分居中间杆的两边，与它的夹角相等。 | [`ReversorEqualTurns`](Statements.lean#L148) / [`reversor_equal_turns`](Main.lean#L99) | 比较的是位置，不是速度。两个单元须共用一根杆，小单元须铰接在大单元的杆上。 |
| “four pointed links radiating from a centre at equal angles”（第 [41](https://www.gutenberg.org/files/25155/25155-page-images/p0041.png) 页，图三十二） | 相邻尖头杆的有向夹角相等。 | [`TrisectorEqualTurns`](Statements.lean#L153) / [`trisector_equal_turns`](Main.lean#L103) | 三个单元大小只须相似，连接方式同反向机构。 |
| “if I open out the two extreme ones to any desired angle, you will see that the two intermediate ones will exactly trisect the angle”（第 [41](https://www.gutenberg.org/files/25155/25155-page-images/p0041.png)–[42](https://www.gutenberg.org/files/25155/25155-page-images/p0042.png) 页） | 若每步转角小于 60°，中间两杆三等分外侧两杆的夹角。 | [`TrisectorTrisects`](Statements.lean#L160) / [`trisector_trisects`](Main.lean#L108) | **写明了条件**：每步转角 θ 满足 \|θ\| < 60°。反例见 [`Examples.lean`](Examples.lean)。 |
