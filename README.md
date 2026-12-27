# A sharp seven-translate threshold for exceptional triples at conductor nine

**Yingtao Yang (杨颖涛)** · [@YYTbit](https://github.com/YYTbit)<br>
School of Computer Science and Engineering, Sun Yat-sen University · 中山大学计算机学院

[Read the 8-page note](paper/note.pdf) · [Theorem statements](Challenge.lean) · [Proof entry points](Solution.lean) · [Verification details](verification/README.md) · [中文简介](#中文简介)

In the cyclotomic ring $R=\mathbb Z[\zeta_9]$, call a list *exceptional* if its pairwise differences are units. A list of offsets passes a finite sieve if one translation of the entire list avoids all maximal ideals in that sieve. The translating element may depend on the sieve. Call the list *admissible* when this works for every finite sieve.

## How far does one residue field take us?

Write $\rho$ for the map to $\mathbb F_3$ sending $\zeta_9$ to one. The first test asks whether the offsets miss a residue under this map. Every other residue field has at least 19 elements. A list of at most 18 offsets therefore passes all finite sieves exactly when it passes that first test.

For seven copies of a triple there are 21 offsets. The shape now matters.

* **One triple works for seven.** Fix $A=(0,1,\zeta_9+\zeta_9^{-1})$ before choosing any slope $z$ and shifts $v_1,\ldots,v_7$. For the combined list of offsets $za+v_j$, the first test is necessary and sufficient.
* **Every triple can fail at eight.** Given any exceptional triple, there are eight shifts in $\ker\rho$ for which the first test passes and the combined list fails in a field of order 19. The common slope can always be 39. The shifts can depend on the triple.
* **Seven different slopes.** Given seven affine maps, one may choose the positions after seeing the maps. The maximum length of an admissible exceptional configuration then equals an explicit finite maximum computed in $\mathbb F_3$.

The proof of the lower bound uses a character with values in $\mathbb F_{457}$. If seven such translates covered all 19 residues, the two extra occurrences would contribute a zero sum of two elements of odd multiplicative order in odd characteristic. The upper bound uses explicit eight-shift covers.

The note also gives a criterion for arbitrary commutative rings, exact lengths for one dilation at any prime power conductor, and a short-list formula for multiple affine rows. It explains why the more familiar triple $(0,1,1+\zeta_9)$ already admits a counterexample at seven.

## Checking the results

Use the version in [lean-toolchain](lean-toolchain) and the committed Mathlib revision. With Lean and Lake installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake build Challenge
python3 verification/check_finite.py
```

The default build checks the proofs. The optional last command prints independent finite covering witnesses using only the Python standard library. The [Comparator input](comparator.json) names nine results.

[Challenge.lean](Challenge.lean) imports only Mathlib. Its nine deliberate proof placeholders give a compact specification for comparison. [Solution.lean](Solution.lean) defines the same public statements in a separate environment, proves each of them, and prints their dependencies. No proof imports Challenge. The only axioms reported for these results are `propext`, `Classical.choice` and `Quot.sound`.

| Question | Result in the note | Main Lean source |
| --- | --- | --- |
| Which maximal ideals obstruct one dilation? | Lemma 1 | [Simultaneous](Simultaneous.lean) |
| How long can the positions be? | Theorem 2 | [PrimePower](PrimePower.lean) |
| When does the one-place test suffice? | Lemma 3 and Theorem 4 | [ResidueGap](ResidueGap.lean), [AffineSieve](AffineSieve.lean) |
| When can prescribed lists first fail? | Theorem 5 | [SharpNine](SharpNine.lean) |
| Why is the threshold seven? | Theorem 6 and Lemma 7 | [SevenCover](SevenCover.lean), [NineCriterion](NineCriterion.lean), [EightCover](EightCover.lean), [SevenFinal](SevenFinal.lean) |
| What changes with different slopes? | Lemma 8 and Theorem 9 | [SevenLocal](SevenLocal.lean), [SevenFinal](SevenFinal.lean) |

## Scope and provenance

The motivating [Goldbach problem over this ring](https://www.goldbach.tech/?lang=en&lemma=L-goldbach-agf-highdeg-zzeta-nine-allspace-binary-conjecture#library) asks for prime elements. The conclusions here concern finite sieves only. They give no implication that prime elements exist at the specified positions. The geometric sequence of partial sums is classical, as in [Lenstra, Section 3, (3.1)](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1977b/art.pdf). The [article](paper/note.tex) includes further references.

Yingtao Yang set the research goal and requested public dissemination. OpenAI GPT-6 in Codex carried out substantial mathematical exploration, proof construction, coding, checking and drafting. The note is a research preprint. It makes no priority claim and has no implied peer review, institutional endorsement, registry approval or contest acceptance. See [formalization.yaml](formalization.yaml) and [NOTICE](NOTICE). Code and manuscript are distributed under [Apache-2.0](LICENSE).

## 中文简介

在九次单位根生成的整数环里，选三个点，要求任意两点之差都是单位。把这组三点按同一倍数缩放，再分别平移若干次。给定有限多个极大理想，能否再找一次整体平移，让全部点同时避开这些理想？

如果只检查把单位根送到 1 的模 3 映射，任意三点平移六次时，这个检查就够了。第七次开始，三点的选择会影响答案。论文给出一组固定的三点，保证七次仍然够用。到了八次，任何预先选好的三点都存在反例，模 3 检查通过，在某个模 19 的剩余域里却无法避开。第 7 页还讨论了七个缩放倍数各不相同时，如何根据给定的仿射变换选择点。

这是关于有限筛的局部结论。它没有证明哥德巴赫猜想，也没有证明每个目标都能分解为两个素元素之和。研究过程使用了 OpenAI GPT-6 和 Codex，详见第 8 页。
