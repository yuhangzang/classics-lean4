# F001 · Kempe (1877), claim by claim

**English** · [简体中文](README.zh-CN.md)

Lean checks that each proof is correct. It cannot check that a formal statement says what Kempe meant, so this page puts the two side by side.

| File | Contents |
|---|---|
| [Statements.lean](Statements.lean) | Every definition and claim, with no proofs. To review the formalization, read this file. |
| [Main.lean](Main.lean) | One proof for each claim. The longer arguments are in `Peaucellier.lean`, `Hart.lean` and `Trisector.lean`. |
| [Examples.lean](Examples.lean) | Linkages with actual bar lengths that satisfy the hypotheses, and counterexamples for hypotheses that are dropped. |

**Source.** A. B. Kempe, *How to Draw a Straight Line* (Macmillan, 1877), quoted from the [Project Gutenberg transcription](https://www.gutenberg.org/ebooks/25155). The quotations were checked against the [page scans](https://www.gutenberg.org/files/25155/25155-page-images/), and page numbers are those of the book.

## Claims

| | Kempe's words | Formal claim, in plain words | Claim / proof | Difference from the book |
|---|---|---|---|---|
| K1 | "from the symmetry of the construction of the cell, O, C, P, all lie in the same straight line" (p. [14](https://www.gutenberg.org/files/25155/25155-page-images/p0014.png), fig. 7) | In a Peaucellier cell, O, C and P are collinear. | `PeaucellierCollinear` / `peaucellier_collinear` | Assumes A ≠ B and C ≠ P. Kempe takes this from the figure. |
| K2 | "OC·OP is always constant, however far or near C and P may be to O" (p. [15](https://www.gutenberg.org/files/25155/25155-page-images/p0015.png)) | OC·OP = \|OA² − AP²\|. The version with a sign is negative when O lies between C and P. | `PeaucellierProduct` / `peaucellier_product` | Also covers fig. 9, where the short and long bars change places. |
| K3 | "P will describe the straight line PM perpendicular to the line OQ" (p. [14](https://www.gutenberg.org/files/25155/25155-page-images/p0014.png), figs. 6–7) | If QC = QO and C ≠ O, then P lies on a fixed line perpendicular to OQ. | `PeaucellierStraightLine` / `peaucellier_straight_line` | **Weaker:** P stays on the line. How much of the line it covers is not proved. |
| K4 | "O C P O′ lie in the same straight line" (p. [19](https://www.gutenberg.org/files/25155/25155-page-images/p0019.png), fig. 12) | The four points that divide the bars in one ratio are collinear. | `HartCollinear` / `hart_collinear` | Assumes that the cell is not an ordinary parallelogram. Holds for any ratio, including points beyond the pivots. |
| K5 | "the product OC·OP is constant", "similarly it may be shown that O′P·O′C is constant, as also OC·CO′ and OP·PO′" (pp. [19](https://www.gutenberg.org/files/25155/25155-page-images/p0019.png)–[20](https://www.gutenberg.org/files/25155/25155-page-images/p0020.png)) | All four products equal \|t(1 − t)(b² − a²)\|. | `HartProducts` / `hart_products` | **Stronger:** gives the constant and shows that all four are equal. |
| K6 | "we get a five-link straight line motion" (p. [20](https://www.gutenberg.org/files/25155/25155-page-images/p0020.png)) | If QC = QO and C ≠ O, then P lies on a fixed line perpendicular to OQ. | `HartStraightLine` / `hart_straight_line` | Weaker in the same way as K3. |
| K7 | "The pointed links rotate with equal velocity in opposite directions" (p. [40](https://www.gutenberg.org/files/25155/25155-page-images/p0040.png), figs. 30–31) | The two outer bars make equal angles with the middle bar, on opposite sides. | `ReversorEqualTurns` / `reversor_equal_turns` | Compares positions, not velocities. The cells may have any similar sizes, as in Kempe's note 10. They must share a bar, and the smaller one must be pivoted to the larger one's bar as in the figure. |
| K8 | "four pointed links radiating from a centre at equal angles" (p. [41](https://www.gutenberg.org/files/25155/25155-page-images/p0041.png), fig. 32) | Adjacent pointed bars make equal signed angles. | `TrisectorEqualTurns` / `trisector_equal_turns` | The three cells may have any similar sizes, joined as in K7. |
| K9 | "if I open out the two extreme ones to any desired angle, you will see that the two intermediate ones will exactly trisect the angle" (pp. [41](https://www.gutenberg.org/files/25155/25155-page-images/p0041.png)–[42](https://www.gutenberg.org/files/25155/25155-page-images/p0042.png)) | If each turn is less than 60°, the inner bars trisect the angle between the outer ones. | `TrisectorTrisects` / `trisector_trisects` | **Condition made explicit:** \|θ\| < 60° for each turn θ. Kempe does not say which position of the bars he means, and the outer bars alone do not settle it. This does not refute him. |

## Hypotheses that the book leaves to the figures

| Hypothesis | What happens without it |
|---|---|
| The rhombus is not folded flat (C ≠ P) | With bars 17 and 10, OC·OP can be 81 instead of 189. |
| Hart's cell is crossed | The bars 3, 4, 3, 4 also form a rectangle, where the product is 25/4 instead of 7/4. |
| The smaller cell is pivoted to the larger one's bar | Reflect the smaller cell in the shared bar. The two are still similar, but the turns are opposite instead of equal. |
| Each turn is less than 60° | The same bars and the same outer bars, 90° apart, allow at least two positions. With turns of −30° the inner bars trisect that angle. With turns of +90° they do not. Turns of −150° also fit, but are not formalized. |

`Examples.lean` proves all four. It has no counterexample for A ≠ B, which excludes a rhombus folded along its other diagonal.

## Not formalized

- Whether every angle between the outer bars can be reached with turns below 60°.
- Motion. Each claim is about one position of the linkage. Nothing here proves that the bars can move continuously from one position to another, or what happens at the dead points in Kempe's note 12.
- The cell of fig. 10, and drawing circles of large radius (pp. [26](https://www.gutenberg.org/files/25155/25155-page-images/p0026.png)–[27](https://www.gutenberg.org/files/25155/25155-page-images/p0027.png), fig. 17).
- Sylvester's plagiograph and the Quadruplane (figs. 13–16).
- The double kite and the linkages built from it (figs. 18–27).
- Sylvester's isoklinostat (fig. 33) and division into more than three parts.

## A misprint in the book

Page [15](https://www.gutenberg.org/files/25155/25155-page-images/p0015.png) says that the distance of the line depends on "OA² − OP²". It should be OA² − AP². The same page has just derived OA² − AP² = OC·OP, and K3 gives the same quantity. OP changes as the linkage moves, so it cannot fix the distance of a line that stays still. The scan shows OP in print, so the error is in the book, not in the transcription.
