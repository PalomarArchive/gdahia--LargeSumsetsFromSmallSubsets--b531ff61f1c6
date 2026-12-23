# Large sumsets from small subsets

Lean 4 formalization of all the main results of Béla Bollobás, Imre Leader and Marius Tiba,
[*Large sumsets from small subsets*](https://arxiv.org/abs/2204.07559), Israel Journal of
Mathematics 268 (2025), 253–314: Theorems 1 to 9 and Corollaries 10 and 11 of Section 1.

The proofs follow the write-up [*Simplified proofs for Large sumsets from small
subsets*](simplified_proofs.tex), which explains where they differ from the paper.

## Results

The theorems and corollaries are numbered as in the paper. Throughout, $p$ is a prime, and the $c$
and $\varepsilon$ that a theorem provides depend only on the parameters it names before them, not on
$p$ or on the sets. For a finite set $Y$,
$\mathbb{E}\left\lvert X + \lbrace b_1, \dots, b_c\rbrace\right\rvert$ denotes the expected size of
$X + \lbrace b_1, \dots, b_c\rbrace$ for points $b_1, \dots, b_c$ chosen independently and uniformly
at random from $Y$.

**Theorem 1** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_card_le`). Let $A$ and $B$
be finite subsets of $\mathbb{Z}$ with $B$ nonempty and
$\left\lvert B\right\rvert \le \left\lvert A\right\rvert$. Then there are $b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 2**
(`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_mul_card_le_int`). Let
$\alpha > 0$. Then there is $c$ such that for all finite subsets $A$ and $B$ of $\mathbb{Z}$ with $B$
nonempty and $\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$ there is
$D \subseteq B$ with $\left\lvert D\right\rvert \le c$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 3** (`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_card_eq`).
There is $c$ such that for all $A, B \subseteq \mathbb{Z}\_p$ with
$\left\lvert A\right\rvert = \left\lvert B\right\rvert$ and $3\left\lvert B\right\rvert \le p$ there
is $D \subseteq B$ with $\left\lvert D\right\rvert \le c$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 4** (`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add`). Let
$\alpha, \beta > 0$. Then there is $c$ such that for all $A, B \subseteq \mathbb{Z}\_p$ with
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$,
$\alpha \left\lvert A\right\rvert \le \left\lvert B\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$ there is $D \subseteq B$
with $\left\lvert D\right\rvert \le c$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 5** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_mul_card_le`). Let
$\beta > 0$. Then there is $\varepsilon > 0$ such that for all $A, B \subseteq \mathbb{Z}\_p$ with
$B$ nonempty, $\left\lvert B\right\rvert \le \varepsilon \left\lvert A\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$ there are
$b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 6** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_eq_image_range`). Let
$B = \lbrace x, x + 1, \dots, x + n - 1\rbrace \subseteq \mathbb{Z}\_p$ with $n \ge 1$, and let
$A \subseteq \mathbb{Z}\_p$ with $\left\lvert B\right\rvert \le \left\lvert A\right\rvert$ and
$72\left\lvert A\right\rvert \le p$. Then there are $b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 7**
(`LargeSumsetsFromSmallSubsets.exists_subset_arithProg_of_forall_card_add_le_mul_card`). Let
$\alpha, \beta > 0$. Then there are $c$ and $\varepsilon > 0$ such that the following holds. Let
$A, B \subseteq \mathbb{Z}\_p$ with
$\left\lvert A\right\rvert, \left\lvert B\right\rvert \ge 2$,
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$,
$\alpha \left\lvert A\right\rvert \le \left\lvert B\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$, and let $r$ be an integer
with $r \le \varepsilon \left\lvert B\right\rvert$. If every $D \subseteq B$ with
$\left\lvert D\right\rvert \le c$ has

$$\left\lvert A + D\right\rvert \le \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1 + r,$$

then $B$ lies in an arithmetic progression of $\left\lvert B\right\rvert + r$ terms.

**Theorem 8** (`LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd`). Let $K$ be real
and $\varepsilon > 0$. Then there is $c$ such that for all finite nonempty subsets $A$ and $B$ of an
abelian group there are $A' \subseteq A$ and $B' \subseteq B$ with
$\left\lvert A'\right\rvert \ge (1 - \varepsilon)\left\lvert A\right\rvert$ and
$\left\lvert B'\right\rvert \ge (1 - \varepsilon)\left\lvert B\right\rvert$ and

$$\mathbb{E}\left\lvert A + \lbrace b_1, \dots, b_c\rbrace\right\rvert \ge
\min\lbrace(1 - \varepsilon)\left\lvert A' + B'\right\rvert,
\ K\left\lvert A\right\rvert,\ K\left\lvert B\right\rvert\rbrace,$$

where $b_1, \dots, b_c$ are chosen from $B$.

**Theorem 9**
(`LargeSumsetsFromSmallSubsets.two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset`). Let
$\beta > 0$. Then there are $c$ and $\varepsilon > 0$ such that the following holds. Let $d \ge 0$ be
an integer and let $A \subseteq \mathbb{Z}\_p$ with
$2\left\lvert A\right\rvert \le (1 - \beta) p$ and
$c d + 1 \le \varepsilon \left\lvert A\right\rvert$. Suppose that for each $a \in A$ a set $F(a)$ of
at most $d$ elements is forbidden. Then

$$\left\lvert \lbrace a + b : a, b \in A,\ b \notin F(a)\rbrace\right\rvert \ge
2\left\lvert A\right\rvert - 1 - 2d.$$

**Corollary 10** (`LargeSumsetsFromSmallSubsets.exists_le_volume_add_three_of_volume_le`). Let
$A$ and $B$ be nonempty compact subsets of $\mathbb{R}$ with
$\left\lvert B\right\rvert \le \left\lvert A\right\rvert$ for the Lebesgue measure. Then there are
$b_1, b_2, b_3 \in B$ with

$$\left\lvert A + \lbrace b_1, b_2, b_3\rbrace\right\rvert \ge
\left\lvert A\right\rvert + \left\lvert B\right\rvert.$$

**Corollary 11** (`LargeSumsetsFromSmallSubsets.exists_finset_le_volume_add`). Let
$\alpha, \beta > 0$. Then there is $c$ such that for all compact subsets $A$ and $B$ of the circle
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with $B$ nonempty,
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert$ and
$\left\lvert A\right\rvert + \left\lvert B\right\rvert \le 1 - \beta$ for the Haar probability
measure there is a finite $D \subseteq B$ with $\left\lvert D\right\rvert \le c$ and

$$\left\lvert A + D\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert.$$

[Solution.lean](LargeSumsetsFromSmallSubsetsPalomar/Solution.lean) proves the statements of
[Challenge.lean](LargeSumsetsFromSmallSubsetsPalomar/Challenge.lean), which use the library names
with a prime, by the library theorems.

## Files

| Files in `LargeSumsetsFromSmallSubsets/` | Contents |
| --- | --- |
| `TriangleRemovalBound.lean` | Monotonicity and size of Mathlib's triangle removal bound |
| `Sampling.lean` | The expected size of $X + \lbrace b_1, \dots, b_c\rbrace$ as a sum over $X + Y$ of the probability that a sum is seen, and the bounds on popular and unpopular sums |
| `PopularSums.lean` | The number of translates and the application of the almost-all Balog–Szemerédi–Gowers theorem to the popular sums |
| `Potential.lean` | The minimization of a capped sumset size with a deletion penalty |
| `AbelianGroup.lean` | Theorem 8 and its variant with translates of the retained subsets |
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
| `FewTranslates/Approximation.lean` | Approximation of $A$ and $B$ by progressions from one application of the variant of Theorem 8 |
| `FewTranslates/ResidueClass.lean` | Sums of a set of integers with residue classes |
| `FewTranslates/ThreeBlocks.lean` | Sums of sets of integers close to intervals |
| `FewTranslates/Exterior.lean` | Sums falling outside the sum of two intervals |
| `FewTranslates/NearInterval.lean` | Sums with sets of residues close to progressions |
| `FewTranslates/RestrictedSum.lean` | The counting steps of Theorem 9 |
| `ThreeTranslates/Residues.lean` | Sums of a set of integers with three translates, counted by residue classes |
| `ThreeTranslates/Window.lean` | The sparse window lemma in the integers |
| `ThreeTranslates/Cutting.lean` | The sparse window lemma in $\mathbb{Z}\_p$ |
| `ThreeTranslates/DifferenceSet.lean` | Translates of a set and the difference set lemma |
| `ThreeTranslates/SparseInterval.lean` | The sparse interval lemma |
| `ThreeTranslates/Structure.lean` | The reduction of Theorem 5 to the sparse window lemma |
| `ZMod.lean` | Theorems 3 to 7 and 9 and the constants they provide |
| `Int.lean` | Theorems 1 and 2 |
| `Continuous/Periodization.lean` | The periodization of a set of reals |
| `Real.lean` | Corollary 10 |
| `Continuous/Discretization.lean` | Discretization of sets in the circle by arcs of length $1/p$ |
| `Continuous/Limit.lean` | Limits of thickened translates of compact sets |
| `AddCircle.lean` | Corollary 11 |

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
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic`. It repeats the library definitions of
`C`, `FewTranslates.ε₀` and `FewTranslates.c`, writes the expected size as a `Finset.expect`, the
progression of Theorem 7 and the interval of Theorem 6 as images of a range, and the restricted
sumset of Theorem 9 as the image of a filtered product. It
states Theorems 1 to 9 and Corollaries 10 and 11 as `exists_le_card_add_three_of_card_le'`,
`exists_subset_card_le_add_le_card_add_of_mul_card_le_int'`,
`exists_subset_card_le_add_le_card_add_of_card_eq'`, `exists_subset_card_le_add_le_card_add'`,
`exists_le_card_add_three_of_mul_card_le'`, `exists_le_card_add_three_of_eq_image_range'`,
`exists_subset_arithProg_of_forall_card_add_le_mul_card'`, `exists_subset_min_le_expectCardAdd'`,
`two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset'`,
`exists_le_volume_add_three_of_volume_le'` and `exists_finset_le_volume_add'`, all with `sorry`;
the constants are explicit there. The measures of Corollaries 10 and 11 are
`MeasureTheory.volume` on `ℝ` and on `UnitAddCircle`.
`comparator.json` names these theorems, `LargeSumsetsFromSmallSubsetsPalomar.Challenge` and
`LargeSumsetsFromSmallSubsetsPalomar.Solution` as the modules to compare, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`LargeSumsetsFromSmallSubsetsPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
