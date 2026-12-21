# Large sumsets from small subsets

Lean 4 formalization of all the main results of Béla Bollobás, Imre Leader and Marius Tiba,
[*Large sumsets from small subsets*](https://arxiv.org/abs/2204.07559), Israel Journal of
Mathematics 268 (2025), 253–314: Theorems 1 to 9 and Corollaries 10 and 11 of Section 1.

The proofs follow the write-up [*Simplified proofs for Large sumsets from small
subsets*](simplified_proofs.tex), which explains where they differ from the paper.

## Results

**Theorem 1** (`LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd`, Theorem 8 of the
paper). Let $A$ and $B$ be finite nonempty subsets of an abelian group, $K \ge 1$ and
$0 < \varepsilon \le 1/2$. Then there are $A' \subseteq A$ and $B' \subseteq B$ with
$\left\lvert A'\right\rvert \ge (1 - \varepsilon)\left\lvert A\right\rvert$ and
$\left\lvert B'\right\rvert \ge (1 - \varepsilon)\left\lvert B\right\rvert$ such that

$$F_c(A, B) \ge \min\lbrace(1 - \varepsilon)\left\lvert A' + B'\right\rvert,
\ K\left\lvert A\right\rvert,\ K\left\lvert B\right\rvert\rbrace, \qquad
c = \mathcal{C}(K, \varepsilon, \varepsilon/4),$$

where $F_c(X, Y)$ is the expected size of $X + \lbrace b_1, \dots, b_c\rbrace$ for points
$b_1, \dots, b_c$ chosen independently and uniformly at random from $Y$,

$$\mathcal{C}(K, \varepsilon, \eta) = \left\lceil \frac{4K}{\Delta(2K, \eta)}
\log \frac{4}{\varepsilon} \right\rceil, \qquad
\Delta(L, \eta) = \min\left\lbrace\frac{\eta}{16},\ \frac{1}{4}\thinspace
R\left(16 (4L^3)^7, \frac{\eta}{8L^3}\right)\right\rbrace,$$

$R(K, \varepsilon) = \tau(\varepsilon / (36 (1 + K)^2)) / 2$, and $\tau$ is the bound
`SimpleGraph.triangleRemovalBound` of the triangle removal lemma in Mathlib. In Lean these are
`C`, `AlmostAllBSG.delta` and `AlmostAllBSG.ArithmeticRemoval.removalConst`; the last two come
from the AlmostAllBSG library.

**Theorem 2** (`LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd_subset`, Theorem 8'
of the paper). Under the hypotheses of Theorem 1, there are $A' \subseteq A$ and $B' \subseteq B$
with $\left\lvert A'\right\rvert \ge (1 - \varepsilon)\left\lvert A\right\rvert$ and
$\left\lvert B'\right\rvert \ge (1 - \varepsilon)\left\lvert B\right\rvert$ such that

$$F_c(A', B') \ge \min\lbrace(1 - \varepsilon)\left\lvert A' + B'\right\rvert,
\ K\left\lvert A'\right\rvert,\ K\left\lvert B'\right\rvert\rbrace, \qquad
c = \mathcal{C}\left(K, \varepsilon, \frac{\varepsilon^2}{100K}\right).$$

**Theorem 3** (`LargeSumsetsFromSmallSubsets.exists_forall_exists_subset_min_le_expectCardAdd`). Let
$K$ be real and $\varepsilon > 0$. Then there is $c$ such that for all finite nonempty subsets $A$
and $B$ of an abelian group there are $A' \subseteq A$ and $B' \subseteq B$ with
$\left\lvert A'\right\rvert \ge (1 - \varepsilon)\left\lvert A\right\rvert$ and
$\left\lvert B'\right\rvert \ge (1 - \varepsilon)\left\lvert B\right\rvert$ and

$$F_c(A, B) \ge \min\lbrace(1 - \varepsilon)\left\lvert A' + B'\right\rvert,
\ K\left\lvert A\right\rvert,\ K\left\lvert B\right\rvert\rbrace.$$

This is Theorem 8 as stated in the paper.

**Theorem 4**
(`LargeSumsetsFromSmallSubsets.exists_forall_exists_subset_min_le_expectCardAdd_subset`). Let $K$ be
real and $\varepsilon > 0$. Then there is $c$ such that for all finite nonempty subsets $A$ and $B$
of an abelian group there are $A' \subseteq A$ and $B' \subseteq B$ with
$\left\lvert A'\right\rvert \ge (1 - \varepsilon)\left\lvert A\right\rvert$ and
$\left\lvert B'\right\rvert \ge (1 - \varepsilon)\left\lvert B\right\rvert$ and

$$F_c(A', B') \ge \min\lbrace(1 - \varepsilon)\left\lvert A' + B'\right\rvert,
\ K\left\lvert A'\right\rvert,\ K\left\lvert B'\right\rvert\rbrace.$$

This is Theorem 8' as stated in the paper.

The almost-all Balog–Szemerédi–Gowers theorem behind Theorems 1 to 4, with the modulus
$\Delta(L, \eta)$, comes from the [AlmostAllBSG](https://github.com/gdahia/AlmostAllBSG) library
(`AlmostAllBSG.exists_subset_card_sdiff_le_card_add_le_of_card_le`), together with the arithmetic
removal lemma in a set of small doubling and the cleanup lemma it rests on. That library states and
certifies these results itself.

In the rest of this section, $p$ is a prime.

**Theorem 5** (`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add`, Theorem 4 of
the paper). Let $\alpha, \beta > 0$ and let $A, B \subseteq \mathbb{Z}\_p$ with
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$,
$\alpha \left\lvert A\right\rvert \le \left\lvert B\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$. Then there is
$D \subseteq B$ with $\left\lvert D\right\rvert \le c(\alpha, \beta)$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1,$$

where

$$c(\alpha, \beta) = \mathcal{C}\left(\frac{4}{\alpha}, \mu, \frac{\alpha \mu^2}{400}\right) +
\left\lceil \frac{64}{\alpha} \right\rceil^2 + 2 \left\lceil \frac{32}{\alpha\beta} \right\rceil +
11, \qquad \mu = \frac{\alpha\thinspace \varepsilon(\beta)}{100}, \qquad
\varepsilon(\beta) = \frac{\beta}{10^7}.$$

In Lean these are `FewTranslates.c` and `FewTranslates.epsilon`.

**Theorem 6** (`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_card_eq`,
Theorem 3 of the paper). Let $A, B \subseteq \mathbb{Z}\_p$ with
$\left\lvert A\right\rvert = \left\lvert B\right\rvert$ and $3\left\lvert B\right\rvert \le p$. Then
there is $D \subseteq B$ with $\left\lvert D\right\rvert \le c(1, 1/3)$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 7**
(`LargeSumsetsFromSmallSubsets.exists_subset_arithProg_of_forall_card_add_le_mul_card`, Theorem 7 of
the paper). Let $\alpha, \beta > 0$ and let $A, B \subseteq \mathbb{Z}\_p$ with
$\left\lvert A\right\rvert, \left\lvert B\right\rvert \ge 2$,
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$,
$\alpha \left\lvert A\right\rvert \le \left\lvert B\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$, and let $r$ be an integer
with $r \le \alpha\thinspace \varepsilon(\beta) \left\lvert B\right\rvert$. If every $D \subseteq B$
with $\left\lvert D\right\rvert \le c(\alpha, \beta)$ has

$$\left\lvert A + D\right\rvert \le \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1 + r,$$

then $B$ lies in an arithmetic progression of $\left\lvert B\right\rvert + r$ terms.

**Theorem 8**
(`LargeSumsetsFromSmallSubsets.two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset`, Theorem
9 of the paper). Let $\beta > 0$, let $d \ge 0$ be an integer and let $A \subseteq \mathbb{Z}\_p$
with $2\left\lvert A\right\rvert \le (1 - \beta) p$ and
$c(1, \beta)\thinspace d + 1 \le \varepsilon(\beta) \left\lvert A\right\rvert$. Suppose that for
each $a \in A$ a set $F(a)$ of at most $d$ elements is forbidden. Then

$$\left\lvert \lbrace a + b : a, b \in A,\ b \notin F(a)\rbrace\right\rvert \ge
2\left\lvert A\right\rvert - 1 - 2d.$$

**Theorem 9** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_mul_card_le`, Theorem 5 of
the paper). Let $\beta > 0$ and let $A, B \subseteq \mathbb{Z}\_p$ with $B$ nonempty,
$2 \cdot 10^7 \left\lvert B\right\rvert \le \beta \left\lvert A\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$. Then there are
$b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 10** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_eq_image_range`, Theorem 6
of the paper). Let $B = \lbrace x, x + 1, \dots, x + n - 1\rbrace \subseteq \mathbb{Z}\_p$ with
$n \ge 1$, and let $A \subseteq \mathbb{Z}\_p$ with
$\left\lvert B\right\rvert \le \left\lvert A\right\rvert$ and $72\left\lvert A\right\rvert \le p$.
Then there are $b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 11** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_card_le`, Theorem 1 of
the paper). Let $A$ and $B$ be finite subsets of $\mathbb{Z}$ with $B$ nonempty and
$\left\lvert B\right\rvert \le \left\lvert A\right\rvert$. Then there are $b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 12**
(`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_mul_card_le_int`, Theorem 2
of the paper). Let $\alpha > 0$ and let $A$ and $B$ be finite subsets of $\mathbb{Z}$ with $B$
nonempty and $\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$. Then there is
$D \subseteq B$ with $\left\lvert D\right\rvert \le c(\alpha, 1/2)$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 13** (`LargeSumsetsFromSmallSubsets.exists_le_volume_add_three_of_volume_le`, Corollary 10
of the paper). Let $A \subseteq \mathbb{R}$ be bounded and measurable and $B \subseteq \mathbb{R}$
compact and nonempty, with $\left\lvert B\right\rvert \le \left\lvert A\right\rvert$ for the
Lebesgue measure. Then there are $b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert.$$

**Theorem 14** (`LargeSumsetsFromSmallSubsets.exists_finset_le_volume_add`, Corollary 11 of the
paper). Let $\alpha, \beta > 0$ and let $A$ and $B$ be compact subsets of the circle
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with $B$ nonempty,
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le 1 - \beta$ for the Haar probability
measure. Then there is a finite $D \subseteq B$ with
$\left\lvert D\right\rvert \le c(\min(\alpha/2, \beta/(4 \cdot 10^7)), \beta/2)$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert.$$

[Solution.lean](LargeSumsetsFromSmallSubsetsPalomar/Solution.lean) proves the statements of
[Challenge.lean](LargeSumsetsFromSmallSubsetsPalomar/Challenge.lean), which use the library names
with a prime, by the library theorems.

## Files

| Files in `LargeSumsetsFromSmallSubsets/` | Contents |
| --- | --- |
| `Sampling.lean` | The expected size $F_c(X, Y)$ as a sum over $X + Y$ of the probability that a sum is seen, and the bounds on popular and unpopular sums |
| `PopularSums.lean` | $\mathcal{C}(K, \varepsilon, \eta)$ and the application of the almost-all Balog–Szemerédi–Gowers theorem to the popular sums |
| `Potential.lean` | The minimization of a capped sumset size with a deletion penalty, used for Theorem 2 |
| `AbelianGroup.lean` | Theorems 1, 2, 3 and 4 |
| `NearCauchyDavenport/Progression.lean` | Arithmetic progressions in a commutative ring and the run lemma in $\mathbb{Z}\_p$ |
| `NearCauchyDavenport/Atom.lean` | Atoms of a set in a finite abelian group |
| `NearCauchyDavenport/Vosper.lean` | Atoms in $\mathbb{Z}\_p$ and Vosper's theorem |
| `NearCauchyDavenport/Fourier.lean` | A large Fourier coefficient of a set with small doubling in $\mathbb{Z}\_p$ |
| `NearCauchyDavenport/Semicircle.lean` | The semicircle bound |
| `NearCauchyDavenport/IntegerInverse.lean` | Two weak inverse theorems for sumsets of integers |
| `NearCauchyDavenport/Lift.lean` | Lifting subsets of $\mathbb{Z}\_p$ to the integers |
| `NearCauchyDavenport/Rectification.lean` | Rectification of a sparse set with doubling close to two |
| `NearCauchyDavenport/Transfer.lean` | Transferring the direction of a progression |
| `NearCauchyDavenport.lean` | Near equality in the Cauchy–Davenport theorem |
| `FewTranslates/Approximation.lean` | Approximation of $A$ and $B$ by progressions from one application of Theorem 2 |
| `FewTranslates/ResidueClass.lean` | Sums of a set of integers with residue classes |
| `FewTranslates/ThreeBlocks.lean` | Sums of sets of integers close to intervals |
| `FewTranslates/Exterior.lean` | Sums falling outside the sum of two intervals |
| `FewTranslates/NearInterval.lean` | Sums with sets of residues close to progressions |
| `FewTranslates/RestrictedSum.lean` | The counting steps of Theorem 8 |
| `ThreeTranslates/Residues.lean` | Sums of a set of integers with three translates, counted by residue classes |
| `ThreeTranslates/Window.lean` | The sparse window lemma in the integers |
| `ThreeTranslates/Cutting.lean` | The sparse window lemma in $\mathbb{Z}\_p$ |
| `ThreeTranslates/DifferenceSet.lean` | Translates of a set and the difference set lemma |
| `ThreeTranslates/SparseInterval.lean` | The sparse interval lemma |
| `ThreeTranslates/Structure.lean` | The reduction of Theorem 9 to the sparse window lemma |
| `ZMod.lean` | $\varepsilon(\beta)$, $c(\alpha, \beta)$ and Theorems 5 to 10 |
| `Int.lean` | Theorems 11 and 12 |
| `Continuous/Periodization.lean` | The periodization of a set of reals |
| `Real.lean` | Theorem 13 |
| `Continuous/Discretization.lean` | Discretization of sets in the circle by arcs of length $1/p$ |
| `Continuous/Limit.lean` | Limits of thickened translates of compact sets |
| `AddCircle.lean` | Theorem 14 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. The library requires [AlmostAllBSG](https://github.com/gdahia/AlmostAllBSG)
as a git dependency, which `lake build` fetches.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

## Verification

`Challenge.lean` imports only the Mathlib modules
`Mathlib.Combinatorics.SimpleGraph.Triangle.Removal` and
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic`. It repeats the definitions
`AlmostAllBSG.ArithmeticRemoval.removalConst` and `AlmostAllBSG.delta` of the AlmostAllBSG library
and the library definitions of `C`, `FewTranslates.epsilon` and `FewTranslates.c`, writes $F_c$ as a
`Finset.expect`, the progression of Theorem 7 and the interval of Theorem 10 as images of a range,
and the restricted sumset of Theorem 8 as the image of a filtered product. It states Theorems 1 to
14 as `exists_subset_min_le_expectCardAdd'`, `exists_subset_min_le_expectCardAdd_subset'`,
`exists_forall_exists_subset_min_le_expectCardAdd'`,
`exists_forall_exists_subset_min_le_expectCardAdd_subset'`,
`exists_subset_card_le_add_le_card_add'`, `exists_subset_card_le_add_le_card_add_of_card_eq'`,
`exists_subset_arithProg_of_forall_card_add_le_mul_card'`,
`two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset'`,
`exists_le_card_add_three_of_mul_card_le'`, `exists_le_card_add_three_of_eq_image_range'`,
`exists_le_card_add_three_of_card_le'`, `exists_subset_card_le_add_le_card_add_of_mul_card_le_int'`,
`exists_le_volume_add_three_of_volume_le'` and `exists_finset_le_volume_add'` with `sorry`. The
measures of Theorems 13 and 14 are `MeasureTheory.volume` on `ℝ` and on `UnitAddCircle`.
`comparator.json` names these theorems, `LargeSumsetsFromSmallSubsetsPalomar.Challenge` and
`LargeSumsetsFromSmallSubsetsPalomar.Solution` as the modules to compare, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`LargeSumsetsFromSmallSubsetsPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
