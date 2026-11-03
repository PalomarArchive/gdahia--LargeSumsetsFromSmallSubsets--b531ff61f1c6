# Large sumsets from small subsets

Lean 4 formalization of Theorems 8 and 8' of Béla Bollobás, Imre Leader and Marius Tiba,
[*Large sumsets from small subsets*](https://arxiv.org/abs/2204.07559), Israel Journal of
Mathematics 268 (2025), 253–314, in finite abelian groups and with an explicit number of
translates. Both theorems say that a few random translates of $B$ already enlarge $A$ about as much
as the whole of $B$ does, after discarding a small proportion of $A$ and $B$.

The proofs follow the write-up [*Simplified proofs for Large sumsets from small
subsets*](simplified_proofs.tex), which explains where they differ from the paper. Each of
Theorems 8 and 8' uses one application of an almost-all Balog–Szemerédi–Gowers theorem, the
unequal-size form of a theorem of Xuancheng Shao that the paper records as Theorem 12. The
formalization proves this theorem with an explicit modulus from the triangle removal lemma of
Mathlib, through an arithmetic removal lemma in a set of small doubling proved with the tripartite
graph of Král, Serra and Vena.

The project also proves the other results of Section 1 of the paper, with explicit constants:
Theorems 1 and 2 on few translates in $\mathbb{Z}$, Theorems 3 to 7 on few translates in
$\mathbb{Z}_p$, Theorem 9 on restricted sums, and Corollaries 10 and 11 on compact sets in
$\mathbb{R}$ and in the circle. The write-up replaces Section 6 of the paper by a shorter proof of
its Theorem 27, proves the stability result for the Cauchy–Davenport theorem used there,
Corollary 24 of the paper, and gives shorter proofs of the three-translates theorems, Theorems 1,
5 and 6, through a lemma on residue classes in $\mathbb{Z}$ and a sparse window lemma that
reduces sums in $\mathbb{Z}_p$ to sums in $\mathbb{Z}$ (the cutting lemma of the Lean files).

For finite sets $A$ and $B$ in an abelian group, $B$ nonempty, and $c \ge 1$, let

$$F_c(A, B) = \mathbb{E}\, |A + \{b_1, \dots, b_c\}|,$$

where $b_1, \dots, b_c$ are chosen independently and uniformly at random from $B$. In Lean this is
the average over the functions $f : \mathrm{Fin}\ c \to B$ of the size of $A$ plus the image of
$f$.

## Results

**Theorem 1** (`LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd`, Theorem 8 of the
paper). Let $A$ and $B$ be finite nonempty subsets of an abelian group, $K \ge 1$ and
$0 < \varepsilon \le 1/2$. Then there are $A' \subseteq A$ and $B' \subseteq B$ with
$|A'| \ge (1 - \varepsilon)|A|$ and $|B'| \ge (1 - \varepsilon)|B|$ such that

$$F_c(A, B) \ge \min\{(1 - \varepsilon)|A' + B'|,\ K|A|,\ K|B|\}, \qquad
c = \mathcal{C}(K, \varepsilon, \varepsilon/4),$$

where

$$\mathcal{C}(K, \varepsilon, \eta) = \left\lceil \frac{4K}{\Delta(2K, \eta)} \log \frac{4}{\varepsilon}
\right\rceil, \qquad \Delta(L, \eta) = \min\left\{\frac{\eta}{16},\ \frac{1}{4}\,
R\left(16 (4L^3)^7, \frac{\eta}{8L^3}\right)\right\},$$

$R(K, \varepsilon) = \tau(\varepsilon / (36 (1 + K)^2)) / 2$, and $\tau$ is the bound
`SimpleGraph.triangleRemovalBound` of the triangle removal lemma in Mathlib. In Lean these are
`C`, `delta` and `ArithmeticRemoval.removalConst`.

**Theorem 2** (`LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd_subset`, Theorem 8'
of the paper). Under the hypotheses of Theorem 1, there are $A' \subseteq A$ and $B' \subseteq B$
with $|A'| \ge (1 - \varepsilon)|A|$ and $|B'| \ge (1 - \varepsilon)|B|$ such that

$$F_c(A', B') \ge \min\{(1 - \varepsilon)|A' + B'|,\ K|A'|,\ K|B'|\}, \qquad
c = \mathcal{C}\left(K, \varepsilon, \frac{\varepsilon^2}{100K}\right).$$

**Theorem 3** (`LargeSumsetsFromSmallSubsets.exists_forall_exists_subset_min_le_expectCardAdd`).
Let $K$ be real and $\varepsilon > 0$. Then there is $c$ such that for all finite nonempty subsets
$A$ and $B$ of an abelian group there are $A' \subseteq A$ and $B' \subseteq B$ with
$|A'| \ge (1 - \varepsilon)|A|$ and $|B'| \ge (1 - \varepsilon)|B|$ and

$$F_c(A, B) \ge \min\{(1 - \varepsilon)|A' + B'|,\ K|A|,\ K|B|\}.$$

This is Theorem 8 as stated in the paper.

**Theorem 4**
(`LargeSumsetsFromSmallSubsets.exists_forall_exists_subset_min_le_expectCardAdd_subset`). Let $K$ be
real and $\varepsilon > 0$. Then there is $c$ such that for all finite nonempty subsets $A$ and $B$
of an abelian group there are $A' \subseteq A$ and $B' \subseteq B$ with
$|A'| \ge (1 - \varepsilon)|A|$ and $|B'| \ge (1 - \varepsilon)|B|$ and

$$F_c(A', B') \ge \min\{(1 - \varepsilon)|A' + B'|,\ K|A'|,\ K|B'|\}.$$

This is Theorem 8' as stated in the paper.

**Theorem 5** (`LargeSumsetsFromSmallSubsets.exists_subset_card_sdiff_le_card_add_le_of_card_le`,
the almost-all Balog–Szemerédi–Gowers theorem). Let $X$ and $Y$ be finite nonempty subsets of an
abelian group, $L \ge 1$, $0 < \eta \le 1$, and let $P$ be a finite set with
$|P| \le L \min(|X|, |Y|)$. If

$$|\{(x, y) \in X \times Y : x + y \notin P\}| \le \Delta(L, \eta) |X| |Y|,$$

then there are $X' \subseteq X$ and $Y' \subseteq Y$ with $|X \setminus X'| \le \eta |X|$,
$|Y \setminus Y'| \le \eta |Y|$ and

$$|X' + Y'| \le |P| + \eta \min(|X|, |Y|).$$

**Theorem 6** (`LargeSumsetsFromSmallSubsets.delta_pos`). If $L \ge 1$ and $\eta > 0$, then
$\Delta(L, \eta) > 0$.

**Theorem 7**
(`LargeSumsetsFromSmallSubsets.ArithmeticRemoval.exists_subset_card_sdiff_le_forall_add_ne`, the
arithmetic removal lemma in a set of small doubling). Let $X$ be a finite subset of an abelian group
with $|X + X| \le K|X|$, where $K \ge 0$, let $A, B, C \subseteq X$, $\varepsilon > 0$ and
$0 \le \delta \le R(K, \varepsilon)$. If

$$|\{(a, b, c) \in A \times B \times C : a + b = c\}| \le \delta |X|^2,$$

then there are $A' \subseteq A$, $B' \subseteq B$ and $C' \subseteq C$, each missing at most
$\varepsilon |X|$ elements, such that $a + b \ne c$ for all $a \in A'$, $b \in B'$ and
$c \in C'$.

**Theorem 8** (`LargeSumsetsFromSmallSubsets.ArithmeticRemoval.removalConst_pos`). If $K \ge 0$ and
$\varepsilon > 0$, then $R(K, \varepsilon) > 0$.

**Theorem 9** (`LargeSumsetsFromSmallSubsets.Cleanup.exists_subset_card_sdiff_le_card_add_le`, the
cleanup lemma). Let $X$ and $Y$ be finite nonempty subsets of an abelian group with
$|X + Y| \le D \min(|X|, |Y|)$, where $D \ge 1$, let $P$ be a finite set, $\rho > 0$ and
$0 \le \delta \le R(16 D^7, \rho / D)$. If

$$|\{(x, y) \in X \times Y : x + y \notin P\}| \le \delta |X| |Y|,$$

then there are $X_0 \subseteq X$ and $Y_0 \subseteq Y$, each missing at most
$\rho \min(|X|, |Y|)$ elements, with

$$|X_0 + Y_0| \le |P| + \rho \min(|X|, |Y|).$$

In the rest of this section, $p$ is a prime.

**Theorem 10** (`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add`, Theorem 4 of
the paper). Let $\alpha, \beta > 0$ and let $A, B \subseteq \mathbb{Z}_p$ with
$\alpha |B| \le |A|$, $\alpha |A| \le |B|$ and $|A| + |B| \le (1 - \beta) p$. Then there is
$D \subseteq B$ with $|D| \le c(\alpha, \beta)$ and

$$|A + D| \ge |A| + |B| - 1,$$

where

$$c(\alpha, \beta) = \mathcal{C}\left(\frac{4}{\alpha}, \mu, \frac{\alpha \mu^2}{400}\right) +
\left\lceil \frac{64}{\alpha} \right\rceil^2 + 2 \left\lceil \frac{32}{\alpha\beta} \right\rceil +
11, \qquad \mu = \frac{\alpha\, \varepsilon(\beta)}{100}, \qquad
\varepsilon(\beta) = \frac{\beta}{10^7}.$$

In Lean these are `FewTranslates.c` and `FewTranslates.epsilon`.

**Theorem 11** (`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_card_eq`,
Theorem 3 of the paper). Let $A, B \subseteq \mathbb{Z}_p$ with $|A| = |B|$ and $3|B| \le p$. Then
there is $D \subseteq B$ with $|D| \le c(1, 1/3)$ and

$$|A + D| \ge |A| + |B| - 1.$$

**Theorem 12**
(`LargeSumsetsFromSmallSubsets.exists_subset_arithProg_of_forall_card_add_le_mul_card`, Theorem 7
of the paper). Let $\alpha, \beta > 0$ and let $A, B \subseteq \mathbb{Z}_p$ with $|A|, |B| \ge 2$,
$\alpha |B| \le |A|$, $\alpha |A| \le |B|$ and $|A| + |B| \le (1 - \beta) p$, and let $r$ be an
integer with $r \le \alpha\, \varepsilon(\beta) |B|$. If every $D \subseteq B$ with
$|D| \le c(\alpha, \beta)$ has

$$|A + D| \le |A| + |B| - 1 + r,$$

then $B$ lies in an arithmetic progression of $|B| + r$ terms.

**Theorem 13**
(`LargeSumsetsFromSmallSubsets.two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset`,
Theorem 9 of the paper). Let $\beta > 0$, let $d \ge 0$ be an integer and let
$A \subseteq \mathbb{Z}_p$ with $2|A| \le (1 - \beta) p$ and
$c(1, \beta)\, d + 1 \le \varepsilon(\beta) |A|$. Suppose that for each $a \in A$ a set $F(a)$ of
at most $d$ elements is forbidden. Then

$$|\{a + b : a, b \in A,\ b \notin F(a)\}| \ge 2|A| - 1 - 2d.$$

**Theorem 14** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_mul_card_le`, Theorem 5
of the paper). Let $\beta > 0$ and let $A, B \subseteq \mathbb{Z}_p$ with $B$ nonempty,
$2 \cdot 10^7 |B| \le \beta |A|$ and $|A| + |B| \le (1 - \beta) p$. Then there are
$b_1, b_2, b_3 \in B$ with

$$|A + \{b_1, b_2, b_3\}| \ge |A| + |B| - 1.$$

**Theorem 15** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_eq_image_range`,
Theorem 6 of the paper). Let $B = \{x, x + 1, \dots, x + n - 1\} \subseteq \mathbb{Z}_p$ with
$n \ge 1$, and let $A \subseteq \mathbb{Z}_p$ with $|B| \le |A|$ and $72|A| \le p$. Then there are
$b_1, b_2, b_3 \in B$ with

$$|A + \{b_1, b_2, b_3\}| \ge |A| + |B| - 1.$$

**Theorem 16** (`LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_card_le`, Theorem 1 of
the paper). Let $A$ and $B$ be finite subsets of $\mathbb{Z}$ with $B$ nonempty and
$|B| \le |A|$. Then there are $b_1, b_2, b_3 \in B$ with

$$|A + \{b_1, b_2, b_3\}| \ge |A| + |B| - 1.$$

**Theorem 17**
(`LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_mul_card_le_int`,
Theorem 2 of the paper). Let $\alpha > 0$ and let $A$ and $B$ be finite subsets of $\mathbb{Z}$
with $B$ nonempty and $\alpha |B| \le |A|$. Then there is $D \subseteq B$ with
$|D| \le c(\alpha, 1/2)$ and

$$|A + D| \ge |A| + |B| - 1.$$

**Theorem 18** (`LargeSumsetsFromSmallSubsets.exists_le_volume_add_three_of_volume_le`,
Corollary 10 of the paper). Let $A \subseteq \mathbb{R}$ be bounded and measurable and
$B \subseteq \mathbb{R}$ compact and nonempty, with $|B| \le |A|$ for the Lebesgue measure. Then
there are $b_1, b_2, b_3 \in B$ with

$$|A + \{b_1, b_2, b_3\}| \ge |A| + |B|.$$

**Theorem 19** (`LargeSumsetsFromSmallSubsets.exists_finset_le_volume_add`, Corollary 11 of the
paper). Let $\alpha, \beta > 0$ and let $A$ and $B$ be compact subsets of the circle
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with $B$ nonempty, $\alpha |B| \le |A|$ and
$|A| + |B| \le 1 - \beta$ for the Haar probability measure. Then there is a finite
$D \subseteq B$ with $|D| \le c(\min(\alpha/2, \beta/(4 \cdot 10^7)), \beta/2)$ and

$$|A + D| \ge |A| + |B|.$$

[Solution.lean](LargeSumsetsFromSmallSubsetsPalomar/Solution.lean) proves the statements of
[Challenge.lean](LargeSumsetsFromSmallSubsetsPalomar/Challenge.lean), which use the library names
with a prime, by the library theorems.

## Files

| Files in `LargeSumsetsFromSmallSubsets/` | Contents |
| --- | --- |
| `Sampling.lean` | The expected size $F_c(X, Y)$ as a sum over $X + Y$ of the probability that a sum is seen, and the bounds on popular and unpopular sums |
| `ArithmeticRemoval/TripartiteGraph.lean` | The tripartite graph of Král, Serra and Vena attached to $a + b = c$ |
| `ArithmeticRemoval.lean` | $R(K, \varepsilon)$ and Theorems 7 and 8 |
| `Cleanup.lean` | Theorem 9 and an elementary covering bound |
| `AlmostAllBSG.lean` | $\Delta(L, \eta)$ and Theorems 5 and 6 |
| `PopularSums.lean` | $\mathcal{C}(K, \varepsilon, \eta)$ and the application of Theorem 5 to the popular sums |
| `Potential.lean` | The minimization of a capped sumset size with a deletion penalty, used for Theorem 2 |
| `AbelianGroup.lean` | Theorems 1, 2, 3 and 4 |
| `NearCauchyDavenport/Progression.lean` | Arithmetic progressions in a commutative ring and the run lemma in $\mathbb{Z}_p$ |
| `NearCauchyDavenport/Atom.lean` | Atoms of a set in a finite abelian group |
| `NearCauchyDavenport/Vosper.lean` | Atoms in $\mathbb{Z}_p$ and Vosper's theorem |
| `NearCauchyDavenport/Fourier.lean` | A large Fourier coefficient of a set with small doubling in $\mathbb{Z}_p$ |
| `NearCauchyDavenport/Semicircle.lean` | The semicircle bound |
| `NearCauchyDavenport/IntegerInverse.lean` | Two weak inverse theorems for sumsets of integers |
| `NearCauchyDavenport/Lift.lean` | Lifting subsets of $\mathbb{Z}_p$ to the integers |
| `NearCauchyDavenport/Rectification.lean` | Rectification of a sparse set with doubling close to two |
| `NearCauchyDavenport/Transfer.lean` | Transferring the direction of a progression |
| `NearCauchyDavenport.lean` | Near equality in the Cauchy–Davenport theorem |
| `FewTranslates/Approximation.lean` | Approximation of $A$ and $B$ by progressions from one application of Theorem 2 |
| `FewTranslates/ResidueClass.lean` | Sums of a set of integers with residue classes |
| `FewTranslates/ThreeBlocks.lean` | Sums of sets of integers close to intervals |
| `FewTranslates/Exterior.lean` | Sums falling outside the sum of two intervals |
| `FewTranslates/NearInterval.lean` | Sums with sets of residues close to progressions |
| `FewTranslates/RestrictedSum.lean` | The counting steps of Theorem 13 |
| `ThreeTranslates/Residues.lean` | Sums of a set of integers with three translates, counted by residue classes |
| `ThreeTranslates/Window.lean` | The sparse window lemma in the integers |
| `ThreeTranslates/Cutting.lean` | The sparse window lemma in $\mathbb{Z}_p$ |
| `ThreeTranslates/DifferenceSet.lean` | Translates of a set and the difference set lemma |
| `ThreeTranslates/SparseInterval.lean` | The sparse interval lemma |
| `ThreeTranslates/Structure.lean` | The reduction of Theorem 14 to the sparse window lemma |
| `ZMod.lean` | $\varepsilon(\beta)$, $c(\alpha, \beta)$ and Theorems 10 to 15 |
| `Int.lean` | Theorems 16 and 17 |
| `Continuous/Periodization.lean` | The periodization of a set of reals |
| `Real.lean` | Theorem 18 |
| `Continuous/Discretization.lean` | Discretization of sets in the circle by arcs of length $1/p$ |
| `Continuous/Limit.lean` | Limits of thickened translates of compact sets |
| `AddCircle.lean` | Theorem 19 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules
`Mathlib.Combinatorics.SimpleGraph.Triangle.Removal` and
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic`. It repeats the library definitions of
`ArithmeticRemoval.removalConst`, `delta`, `C`, `FewTranslates.epsilon` and `FewTranslates.c`,
writes $F_c$ as a `Finset.expect`, the progression of Theorem 12 and the interval of Theorem 15 as
images of a range, and the restricted sumset of Theorem 13 as the image of a filtered product. It
states Theorems 1 to 19 as `exists_subset_min_le_expectCardAdd'`,
`exists_subset_min_le_expectCardAdd_subset'`, `exists_forall_exists_subset_min_le_expectCardAdd'`,
`exists_forall_exists_subset_min_le_expectCardAdd_subset'`,
`exists_subset_card_sdiff_le_card_add_le_of_card_le'`, `delta_pos'`,
`ArithmeticRemoval.exists_subset_card_sdiff_le_forall_add_ne'`,
`ArithmeticRemoval.removalConst_pos'`, `Cleanup.exists_subset_card_sdiff_le_card_add_le'`,
`exists_subset_card_le_add_le_card_add'`, `exists_subset_card_le_add_le_card_add_of_card_eq'`,
`exists_subset_arithProg_of_forall_card_add_le_mul_card'`,
`two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset'`,
`exists_le_card_add_three_of_mul_card_le'`, `exists_le_card_add_three_of_eq_image_range'`,
`exists_le_card_add_three_of_card_le'`,
`exists_subset_card_le_add_le_card_add_of_mul_card_le_int'`,
`exists_le_volume_add_three_of_volume_le'` and `exists_finset_le_volume_add'` with `sorry`.
The measures of Theorems 18 and 19 are `MeasureTheory.volume` on `ℝ` and on `UnitAddCircle`. `comparator.json` names these theorems,
`LargeSumsetsFromSmallSubsetsPalomar.Challenge` and `LargeSumsetsFromSmallSubsetsPalomar.Solution`
as the modules to compare, and `propext`, `Classical.choice` and `Quot.sound` as the permitted
axioms. The two modules sit in `LargeSumsetsFromSmallSubsetsPalomar/` rather than at the root, so
that they do not clash with the `Challenge` and `Solution` modules of other Palomar submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
