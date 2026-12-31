# anisotropic-local-laws-lean

**Documentation: [chenle02.github.io/anisotropic-local-laws-lean](https://chenle02.github.io/anisotropic-local-laws-lean/)**, with every numbered statement of the paper beside its Lean counterpart.

A Lean 4 proof, on top of Mathlib, of local laws and eigenvalue rigidity for the random matrix

```math
H = Z^{\mathsf T} A Z + B ,
```

where $`Z`$ is an $`n\times p`$ random matrix with independent, identically distributed, centred
real entries of variance $`1/n`$, and $`A`$, $`B`$ are deterministic real symmetric matrices. Both may be
indefinite. They need not be diagonal and, when $`p=n`$, they need not commute. The library is the companion of the paper
*Anisotropic Local Laws for Additively Deformed Quadratic Random Matrices* by Haoran Li and Le Chen.

## What is proved

For fixed $`\varepsilon,D>0`$, the probability bounds give failure probability at most $`n^{-D}`$
for all $`n\ge n_0`$. The size threshold is common to models sharing the numerical parameters,
the stated regularity bounds and the entry-tail threshold function $`r`$. The exceptional event may
depend on the deterministic vectors, weight or spectral point. The almost sure result concerns
one sequence of input matrices on a common probability space.

| Result | Regularity needed | Lean theorem | Module |
| --- | --- | --- | --- |
| Anisotropic and averaged local laws on the full spectral domain | all edges and bulk components | `full_spectrum_uniform` | [`LocalLaw/UniformFullSpectrum`](AnisotropicLocalLaws/LocalLaw/UniformFullSpectrum.lean) |
| Both laws on the common domain for $`\lvert E-e\rvert\le\tau'`$ with $`0<\tau'\le\mathrm{edgeTau}(\tau_0,\tau)`$ | that edge | `edge_uniform`, `edge_uniform_exists` | [`LocalLaw/UniformEdge`](AnisotropicLocalLaws/LocalLaw/UniformEdge.lean) |
| Both laws on the common domain inside a regular bulk interval, trimmed by fixed $`0<\tau'<1`$ at both ends | that interval | `bulk_uniform` | [`LocalLaw/UniformBulk`](AnisotropicLocalLaws/LocalLaw/UniformBulk.lean) |
| Both laws on the common domain with $`\operatorname{dist}(E,\operatorname{supp} F)\ge\tau'`$ for fixed $`0<\tau'<1`$ | none | `exterior_uniform` | [`LocalLaw/UniformExterior`](AnisotropicLocalLaws/LocalLaw/UniformExterior.lean) |
| Anisotropic law without $`(n\eta)^{-1}`$ for $`\lvert E\rvert\le\tau^{-1}`$, $`0<\eta\le\tau^{-1}`$, and $`E`$ at distance at least $`n^{-2/3+\tau}`$ from the support and $`\tau_A`$ from the atoms | all edges | `outside_spectrum_uniform` | [`LocalLaw/UniformOutsideSpectrum`](AnisotropicLocalLaws/LocalLaw/UniformOutsideSpectrum.lean) |
| Every eigenvalue lies within $`n^{-2/3+\varepsilon}`$ of the support | all edges | `eigenvalues_near_support_uniform` | [`Eigenvalues/UniformNoEigenvalues`](AnisotropicLocalLaws/Eigenvalues/UniformNoEigenvalues.lean) |
| Rigidity at the extreme edges | the extreme edge | `rigidity_right_uniform`, `rigidity_left_uniform` | [`Eigenvalues/UniformRigidity`](AnisotropicLocalLaws/Eigenvalues/UniformRigidity.lean) |
| Isolated atoms and their multiplicities | all edges | `atom_isolation_uniform` | [`Eigenvalues/UniformAtoms`](AnisotropicLocalLaws/Eigenvalues/UniformAtoms.lean) |
| The extreme eigenvalues almost surely approach the extreme edges, and converge if the edges converge | the extreme edge, for all large $`n`$ | `as_extreme_right`, `as_extreme_left` | [`Eigenvalues/OneSidedAlmostSure`](AnisotropicLocalLaws/Eigenvalues/OneSidedAlmostSure.lean) |
| Error bounds for linear spectral statistics | all edges and bulk components | `lss_rate_uniform`, `lss_rate_sdom_uniform` | [`LinearStatistics/UniformRate`](AnisotropicLocalLaws/LinearStatistics/UniformRate.lean) |
| Regularized inverses for positive definite $`\Sigma,V`$ and $`B=\Sigma^{-1/2}V\Sigma^{-1/2}`$ | no edge or bulk regularity | `ridge_regularized_uniform`, `ridge_support`, `ridge_regularized_of_model` | [Uniform](AnisotropicLocalLaws/Ridge/Uniform.lean), [Support](AnisotropicLocalLaws/Ridge/Support.lean), [Theorem](AnisotropicLocalLaws/Ridge/Theorem.lean) |

The [uniform ridge theorem](AnisotropicLocalLaws/Ridge/Uniform.lean#L49-L57) assumes
$`0<\tau<1`$, $`\|\Sigma\|,\|\Sigma^{-1}\|\le\tau_0^{-1}`$ and
$`\lambda_{\min}(V)/\|\Sigma\|-\|A_-\|(1+\sqrt{p/n})^2\ge2\tau`$.
The sequence theorem requires only the inverse covariance bound of the two and allows any $`\tau>0`$.

All names are in the namespace `AnisotropicLocalLaws`. The local law on the full domain reads

```lean
theorem full_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA) {ε D : ℝ}
    (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, BothLaws M ε D z
```

| Name | Meaning |
| --- | --- |
| `RowModel n` | a probability space with $`p`$, $`A`$, $`B`$, the random matrix $`Z`$ and a parameter $`\chi`$ |
| `ModelAt` | the model conditions below; the ranges of $`c_\chi`$ and $`\tau_0`$ are separate hypotheses of the theorem |
| `IsRegularEdge` | regularity of an edge $`e=x(h_e)`$: the interval of radius $`\tau`$ around $`h_e`$ is admissible, $`x'(h_e)=0`$ and $`\lvert x''(h_e)\rvert\ge\tau`$ |
| `RegBulk` | length at least $`\tau`$ and, for each $`t>0`$, existence of boundary values with $`\operatorname{Im} h(E+i0)\ge c(t)>0`$ at distance at least $`t`$ inside both ends. `full_spectrum_uniform` fixes one function $`c`$ for all components and models. `bulk_uniform` fixes only a common lower bound $`c(\tau'/2)\ge c_0>0`$ across regular intervals. |
| `ThetaAllM` | the points $`z=E+i\eta`$ with $`n^{-1+\tau}\le\eta\le\tau^{-1}`$, $`\lvert E\rvert\le\tau^{-1}`$ and $`E`$ at distance at least $`\tau_A`$ from the atoms |
| `BothLaws` | for each pair of real vectors $`u,v`$, the anisotropic error is at most $`n^{\varepsilon}(\chi+\Psi(z))\lVert u\rVert\lVert v\rVert`$ with $`\Psi(z)=\sqrt{\operatorname{Im}m(z)/(n\eta)}+(n\eta)^{-1}`$, and the averaged error at most $`n^{\varepsilon}(n\eta)^{-1}`$, each with probability at least $`1-n^{-D}`$ |

**Assumptions of `full_spectrum_uniform`** (`ModelAt`, in [`LocalLaw/Assumptions`](AnisotropicLocalLaws/LocalLaw/Assumptions.lean), with the parameter ranges stated in the theorem):

- the entries of $`Z`$ are independent and identically distributed, with mean $`0`$, variance $`1/n`$
  and fourth moment at most $`C_4/n^2`$;
- for $`c_\chi>0`$ and $`n^{-1/2}\le\chi\le n^{-c_\chi}`$, the maximum absolute entry $`\max_{i,j}|Z_{ij}|`$ is stochastically dominated by $`\chi`$.
  For each $`\varepsilon,D>0`$ it exceeds $`n^{\varepsilon}\chi`$ with probability at most $`n^{-D}`$ once $`n\ge r(\varepsilon,D)`$, for a function $`r`$
  fixed in advance;
- $`0<\tau_0<1`$, and at positive sizes $`\tau_0\le\|A\|\le\tau_0^{-1}`$, $`\|B\|\le\tau_0^{-1}`$ and $`\tau_0\le p/n\le\tau_0^{-1}`$.

The limiting spectral law `detLaw` is defined by a choice, with a default value when no such law
exists. The theorem `detLaw_spec` shows that it exists for all symmetric $`A`$ and $`B`$ of positive size.

[What is proved](docs/what-is-proved.md) shows the main theorems beside the statements of the paper, and
[Notation](docs/notation.md) collects the definitions.
[`coverage.yaml`](coverage.yaml) indexes all 74 numbered statements. Its notes describe differences
in scope.
[`claims.yaml`](claims.yaml) lists the cited declarations and supporting results.

> [!IMPORTANT]
> **Limits of the claim.**
> - The paper is not posted yet. The table compares with an unposted version of it.
> - Lean checks the proofs. Whether a Lean statement says the same as the paper's statement was
>   judged by AI-assisted review, not by an independent human referee.
> - Lean proves the statements, not the text of the paper. Some Lean proofs take another route.
> - The matrices are real. Complex and quaternion entries are not treated.

## Layout

| Folder | Content |
| --- | --- |
| `LinearAlgebra`, `Probability`, `Stieltjes` | general tools |
| `Resolvent` | the linearization, its inverse and derivatives |
| `Dyson`, `Component`, `CovarianceEdge`, `Edge` | the deterministic law: support, density, edges, atoms |
| `Stability` | stability of the scalar equations |
| `SampleNorm`, `Truncation` | bounds on the norm of $`Z`$; bounded entries |
| `Fluctuation`, `BoundedSupport`, `Comparison` | moment estimates and the comparison argument |
| `LocalLaw`, `Eigenvalues`, `LinearStatistics`, `Ridge` | the main theorems |
| `Examples` | examples that satisfy the assumptions, and counterexamples |

## Build and verify

The toolchain is Lean `v4.35.0` with Mathlib `v4.35.0`, the only direct dependency. You need Git and
[elan](https://github.com/leanprover/elan). `verify.sh` also needs Bash, awk, grep, sed and the GNU core utilities, as on Linux.

```sh
lake exe cache get      # download compiled Mathlib
lake build
lake build AxiomCheck   # prints the axioms of every declaration in claims.yaml
```

From a Git checkout, prepare dependencies with `lake exe cache get`, then run
`bash verify.sh ../verify.log`. The script removes the package's `.lake/build`, builds
`AnisotropicLocalLaws` and `AxiomCheck`, and logs the probes and the four
[controls](lean-pkg-controls.yaml). Check that `ctl-done` reports 4 run, 4 passed and 0 failed.
A zero exit status alone does not establish that the controls passed.

Two controls test rejection of specific applications, one omitting regular edges and one setting
$`\varepsilon=0`$. Their diagnostic checks use substrings. These tests do not establish that the
stronger propositions are false. The other controls exclude $`A=0`$ when $`n\ge1`$ and
$`\tau_0>0`$, and exhibit `ModelAt` at every size for $`p=n`$, $`A=I`$, $`B=0`$ and independent
normalized fair signs. `ModelAt` does not include edge or bulk regularity.

### Reading the statements without the library

[`Challenge.lean`](Challenge.lean) states every theorem listed in `claims.yaml`, without its proof. The definitions
that these statements use are copied into [`ChallengeDefs/`](ChallengeDefs), which does not import the library.
Both keep the library's names, so [`Solution.lean`](Solution.lean) is just the library. Lean's comparator checks
that the library proves exactly these statements, from the three standard axioms and with the same definitions.

[`CompareStatements.lean`](CompareStatements.lean) is a quicker check of the statements and definitions alone. It
reads the compiled files, so build first. Neither check compares anything with the paper, and `verify.sh` runs
neither.

```sh
lake build AnisotropicLocalLaws Challenge Solution
lake env lean --run CompareStatements.lean
```

The Challenge files are generated from the library; [`generate.py`](scripts/comparator/generate.py) says how.

## Trust and axioms

The library contains no `sorry` and declares no axiom. (`Challenge.lean`, which is not part of the
library, uses `sorry` in place of each proof.) The declarations in `claims.yaml` depend only
on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## References

Works named in the comments of the Lean files or in the statements:

- Z. D. Bai and J. W. Silverstein, *Exact separation of eigenvalues of large dimensional sample covariance matrices*, Ann. Probab. 27 (1999), 1536–1555.
- X. Ding and F. Yang, *A necessary and sufficient condition for edge universality at the largest singular values of covariance matrices*, Ann. Appl. Probab. 28 (2018), 1679–1738.
- L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *Spectral statistics of Erdős–Rényi graphs I: Local semicircle law*, Ann. Probab. 41 (2013), 2279–2375.
- A. Knowles and J. Yin, *Anisotropic local laws for random matrices*, Probab. Theory Related Fields 169 (2017), 257–352.
- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173.
- H. Li, *Analysis of the limiting spectral distribution of large random matrices of the Marčenko–Pastur type*, Random Matrices Theory Appl. 14 (2025), 2550007.
- N. S. Pillai and J. Yin, *Universality of covariance matrices*, Ann. Appl. Probab. 24 (2014), 935–1001.
- J. W. Silverstein and Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large-dimensional random matrices*, J. Multivariate Anal. 54 (1995), 175–192.
- Z. Wang and B. Qin, *Local laws and outlier eigenvalues for spiked separable covariance matrices*, arXiv:2608.29872 (2026).
- F. Yang, *Edge universality of separable covariance matrices*, Electron. J. Probab. 24 (2019), no. 123.

## Built with lean-pkg

Developed and verified with [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([doi:10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098)).

## Authors and AI disclosure

The authors of this package are Le Chen and Haoran Li. The mathematics is from their paper named above. Large language models, chiefly
Anthropic's Claude and OpenAI's GPT models, wrote essentially all of the Lean code and its
documentation under Le Chen's direction. Lean's kernel checked the proofs.

Licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); see [`NOTICE.md`](NOTICE.md).

<!-- lean-pkg:page:begin -->
<!-- Generated by `lean-pkg page anisotropic-local-laws-lean` from coverage.yaml, claims.yaml, the claims ledger and the receipts committed under .lean-receipts/. Do not edit between the markers: change the data and run `lean-pkg page anisotropic-local-laws-lean --write`. -->

## Verification at a glance

**How to read this page.** Lean has checked every step of the proofs listed here. It cannot check that a Lean statement says what the paper says: that comparison is yours. For each result below, read the paper's statement beside the Lean statement, and check that the hypotheses match.

> **Manuscript not yet posted.** The paper numbers below refer to an unposted draft; a reader cannot check them until a version is posted.

Every numbered statement of the paper has a Lean counterpart below. The notes record differences in scope and constants. In Lemma 3.28(iii) the expansion order depends on D, d and cχ, as in the paper.

- Paper: *Anisotropic Local Laws for Additively Deformed Quadratic Random Matrices*, an unposted draft.
- Results listed: 74. In Lean with the paper's own hypotheses: 74; in Lean with extra hypotheses, named below: 0; not formalized: 0.
- Verified: 74 of the 74 result(s) in Lean.

## The paper's results in Lean

### Definition 1.1: Stochastic domination

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
(i) Let
\[\xi=\left(\xi^{(n)}(u): n \in \mathbb{N}, u \in U^{(n)}\right), \quad \zeta=\left(\zeta^{(n)}(u): n \in \mathbb{N}, u \in U^{(n)}\right)\]
be two families of nonnegative random variables indexed by a possibly $n$-dependent parameter set $U^{(n)}$. We say that $\xi$ is stochastically dominated by $\zeta$, uniformly in $u$, if for every $\varepsilon>0$ and $D>0$,
\[\sup _{u \in U^{(n)}} \mathbb{P}\left[\xi^{(n)}(u)>n^{\varepsilon} \zeta^{(n)}(u)\right] \leq n^{-D}\]
for all $n \geq n_0(\varepsilon, D)$. Throughout the paper, stochastic domination is uniform in all parameters that are not explicitly fixed, including matrix indices, deterministic vectors, and spectral parameters $z$. The threshold $n_0(\varepsilon, D)$ may depend on fixed constants, such as $\tau$ in Definition 1.9.
(ii) We write $\xi \prec \zeta$ if $\xi$ is stochastically dominated by $\zeta$ uniformly in $u$. For a family $\xi$ of complex random variables, we write $\xi=O_{\prec}(\zeta)$ if $|\xi| \prec \zeta$. For complex $\xi$, we also write $\xi\prec\zeta$ if $|\xi|\prec\zeta$.
(iii) For matrices, we interpret $O_{\prec}(\cdot)$ in the weak operator sense. Let $K$ be a family of complex square random matrices and $\zeta$ a family of nonnegative random variables. We write $K=O_{\prec}(\zeta)$ if $|\langle\mathbf{v}, K \mathbf{w}\rangle| \prec \zeta\|\mathbf{v}\|\|\mathbf{w}\|$ uniformly in deterministic real vectors $\mathbf{v}$ and $\mathbf{w}$, where $\langle\mathbf v,\mathbf w\rangle:=\mathbf v^{\mathsf T}\mathbf w$.
```

**In Lean.** `AnisotropicLocalLaws.SDom_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SDom_def (ξ ζ : ∀ n, U n → Ω n → ℝ) :
    SDom μ ξ ζ ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ u : U n,
      (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.ODom_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ODom_def (ξ : ∀ n, U n → Ω n → ℂ) (ζ : ∀ n, U n → Ω n → ℝ) :
    ODom μ ξ ζ ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ u : U n,
      (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ‖ξ n u ω‖} ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.ODomMat_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ODomMat_def {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ) (ζ : ∀ n, U n → Ω n → ℝ) :
    ODomMat μ K ζ ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop,
      ∀ u : U n × (I n → ℝ) × (I n → ℝ),
        (μ n).real {ω | (n : ℝ) ^ ε * (ζ n u.1 ω * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2))) <
          ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (K n u.1 ω).mulVec (fun a => (u.2.2 a : ℂ))‖} ≤
            (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.DDom_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem DDom_def (a b : ∀ n, U n → ℝ) :
    DDom a b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : U n, a n u ≤ (n : ℝ) ^ ε * b n u
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 1.2: High probability

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
An $n$-dependent event $\Xi=\Xi_n$ holds with high probability if, for every $D>0$, $\mathbb P(\Xi^c)\leq n^{-D}$ for all sufficiently large $n$. Equivalently, $1-\mathbf 1_{\Xi}\prec0$.
```

**In Lean.** `AnisotropicLocalLaws.WHP_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem WHP_def (Ξ : ∀ n, Set (Ω n)) :
    WHP μ Ξ ↔ ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, (μ n).real (Ξ n)ᶜ ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.whp_iff` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem whp_iff (Ξ : ∀ n, Set (Ω n)) :
    WHP μ Ξ ↔ SDom μ (U := fun _ => Unit)
      (fun n _ ω => 1 - (Ξ n).indicator (fun _ => (1 : ℝ)) ω) (fun _ _ _ => 0)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 1.3: Bounded support condition

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Fix a constant $c_\chi\in (0,1/2]$, and let $\chi=\chi_n$ be deterministic with $n^{-1/2}\leq\chi\leq n^{-c_\chi}$. We say that $\mathbf Z$ has support $\chi$ if
\[\max_{i,j}|\mathbf z_{ij}|\prec\chi. \tag{1.1}\]
```

**In Lean.** `AnisotropicLocalLaws.EntryTailControl_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem EntryTailControl_def (p : ℕ → ℕ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (cχ : ℝ) :
    EntryTailControl μ p Z χ cχ ↔ 0 < cχ ∧ (∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n) ∧
      (∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)) ∧
      SDom μ (U := fun _ => Unit) (fun n _ ω => ⨆ q : Fin n × Fin (p n), |Z n ω q.1 q.2|)
        (fun n _ _ => χ n)
```

**In Lean.** `AnisotropicLocalLaws.EntryTailControl.of_moments` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem EntryTailControl.of_moments {K : ℝ} (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n) (C : ℕ → ℝ)
    (hi : ∀ (k n : ℕ) a b, Integrable (fun ω => |√n * Z n ω a b| ^ k) (μ n))
    (h : ∀ (k n : ℕ) a b, ∫ ω, |√n * Z n ω a b| ^ k ∂(μ n) ≤ C k) :
    EntryTailControl μ p Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** The Lean record asks only that the exponent c\_chi is positive.

### Example 1.4: Truncated heavy tails

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\nu>4$, and let $\mathbf y$ be symmetric with $\mathbb E\mathbf y^2=1$ and $cs^{-\nu}\leq\mathbb P(|\mathbf y|>s)\leq Cs^{-\nu}$ for $s\geq1$, for instance a rescaled Student $t$-distribution with $\nu$ degrees of freedom. Fix $\delta\in(0,1/2-2/\nu)$, let $K:= n^{2/\nu+\delta}$, let $\mathbf y_{ij}$ be independent copies of $\mathbf y$, and set
\[\sqrt n\,\mathbf z_{ij}:= s_n^{-1}\mathbf y_{ij}\mathbf 1(|\mathbf y_{ij}|\leq K), \qquad s_n^2:=\mathbb E\bigl[\mathbf y^2\mathbf 1(|\mathbf y|\leq K)\bigr].\]
Then, for large $n$, $\mathbf Z$ satisfies (C1) and has support $\chi=n^{-1/2}K=n^{-1/2+2/\nu+\delta}$, while $\mathbb E|\sqrt n\,\mathbf z_{ij}|^k\to\infty$ for $k\geq\nu$.
```

**In Lean.** `AnisotropicLocalLaws.ex_c1` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ex_c1 (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hY : ∀ n, IidArray (μ n) (Y n) ρ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → IidEntries (μ n) n (p n) (exZ ρ ν δ Y n) (exC4 ρ)
```

**In Lean.** `AnisotropicLocalLaws.ex_c4` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ex_c4 (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hδ' : δ < 1 / 2 - 2 / ν)
    (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) :
    EntryTailControl μ p (exZ ρ ν δ Y) (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ))
      (1 / 2 - 2 / ν - δ)
```

**In Lean.** `AnisotropicLocalLaws.ex_moments` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ex_moments (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hY : ∀ n, IidArray (μ n) (Y n) ρ)
    {k : ℝ} (hk : ν ≤ k) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b,
      B ≤ ∫ ω, |√(n : ℝ) * exZ ρ ν δ Y n ω a b| ^ k ∂(μ n)
```

**In Lean.** `AnisotropicLocalLaws.ex_no_truncation` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ex_no_truncation [∀ n, IsProbabilityMeasure (μ n)] (H : HeavyLaw ρ ν c C) (hδ : 0 < δ)
    {K₀ : ℝ} (hp : ∀ n : ℕ, (p n : ℝ) ≤ K₀ * n) (hY : ∀ n, IidArray (μ n) (Y n) ρ) {n : ℕ}
    (hn : 1 ≤ n) :
    (μ n).real {ω | ∃ a b, exK ν δ n < |Y n ω a b|} ≤ K₀ * C * (n : ℝ) ^ (-(ν * δ))
```

**In Lean.** `AnisotropicLocalLaws.exZ_of_not_truncated` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exZ_of_not_truncated (ρ : Measure ℝ) (ν δ : ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) {n : ℕ} {ω : Ω n}
    (h : ¬ ∃ a b, exK ν δ n < |Y n ω a b|) (a : Fin n) (b : Fin (p n)) :
    exZ ρ ν δ Y n ω a b = (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * Y n ω a b)
```

**In Lean.** `AnisotropicLocalLaws.exK_eq` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exK_eq (ν δ : ℝ) (n : ℕ) : exK ν δ n = (n : ℝ) ^ (1 / 2 - (1 / 2 - 2 / ν - δ))
```

**In Lean.** `AnisotropicLocalLaws.fixed_law_support` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem fixed_law_support {K : ℝ} (S : EntryTailControl μ p Z χ cχ) (hp0 : ∀ᶠ n in atTop, 0 < p n)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n))
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) :
    (∀ D : ℝ, 0 < D → ∀ᶠ t : ℝ in atTop, ρ.real {x | t < |x|} ≤ t ^ (-D)) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ρ) ∧
      EntryTailControl μ p Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2)
```

**In Lean.** `AnisotropicLocalLaws.ModelSeq.fixed_law` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelSeq.fixed_law {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) :
    ModelSeq μ p B A Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) τ₀ C4 (1 / 2)
```

**In Lean.** `AnisotropicLocalLaws.student_modelSeq` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem student_modelSeq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {ν δ τ₀ : ℝ} (hν : 4 < ν) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2 - 2 / ν)
    (hY : ∀ n, IidArray (μ n) (Y n) (studentLaw ν))
    (h0 : 0 < τ₀) (h1 : τ₀ < 1)
    (hlow : ∀ n : ℕ, τ₀ * n ≤ p n)
    (hup : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n) :
    ∃ n₀ : ℕ,
      (∀ n, n₀ ≤ n → exZm (studentLaw ν) ν δ n₀ Y n =
        exZ (studentLaw ν) ν δ Y n) ∧
      ModelSeq μ p (fun _ => 0) (fun _ => 1)
        (exZm (studentLaw ν) ν δ n₀ Y)
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ))
        τ₀ (exC4 (studentLaw ν)) (1 / 2 - 2 / ν - δ)
```

**In Lean.** `AnisotropicLocalLaws.student_nonvacuous` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem student_nonvacuous :
    ∃ n₀ : ℕ,
      ModelSeq (arrMu (studentLaw 5) (fun n => n)) (fun n => n)
        (fun _ => 0) (fun _ => 1)
        (exZm (studentLaw 5) 5 (1 / 20) n₀ (arrY (fun n => n)))
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / 5 + 1 / 20))
        (1 / 2) (exC4 (studentLaw 5)) (1 / 2 - 2 / 5 - 1 / 20) ∧
      (∀ n, n₀ ≤ n →
        exZm (studentLaw 5) 5 (1 / 20) n₀ (arrY (fun n => n)) n =
          exZ (studentLaw 5) 5 (1 / 20) (arrY (fun n => n)) n) ∧
      0 < (studentLaw 5).real {x | 1 < |x|} ∧
      ∀ k : ℝ, 5 ≤ k → ∀ B : ℝ, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ a b,
        B ≤ ∫ ω, |√(n : ℝ) *
          exZ (studentLaw 5) 5 (1 / 20) (arrY (fun n => n)) n ω a b| ^ k
            ∂(arrMu (studentLaw 5) (fun n => n) n)
```

**In Lean.** `AnisotropicLocalLaws.HeavyLaw_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem HeavyLaw_def (ρ : Measure ℝ) (ν c C : ℝ) :
    HeavyLaw ρ ν c C ↔ IsProbabilityMeasure ρ ∧ ρ.map (fun x => -x) = ρ ∧ ∫ x, x ^ 2 ∂ρ = 1 ∧
      4 < ν ∧ 0 < c ∧ (∀ s : ℝ, 1 ≤ s → c * s ^ (-ν) ≤ ρ.real {x | s < |x|}) ∧
      ∀ s : ℝ, 1 ≤ s → ρ.real {x | s < |x|} ≤ C * s ^ (-ν)
```

**In Lean.** `AnisotropicLocalLaws.exK_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exK_def (ν δ : ℝ) (n : ℕ) : exK ν δ n = (n : ℝ) ^ (2 / ν + δ)
```

**In Lean.** `AnisotropicLocalLaws.exS2_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exS2_def (ρ : Measure ℝ) (K : ℝ) :
    exS2 ρ K = ∫ x, (if |x| ≤ K then x else 0) ^ 2 ∂ρ
```

**In Lean.** `AnisotropicLocalLaws.exG_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exG_def (ρ : Measure ℝ) (ν δ : ℝ) (n : ℕ) (x : ℝ) :
    exG ρ ν δ n x = (√(n : ℝ))⁻¹ *
      ((√(exS2 ρ (exK ν δ n)))⁻¹ * if |x| ≤ exK ν δ n then x else 0)
```

**In Lean.** `AnisotropicLocalLaws.exZ_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exZ_def (ρ : Measure ℝ) (ν δ : ℝ) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (n : ℕ) (ω : Ω n) (a : Fin n) (b : Fin (p n)) :
    exZ ρ ν δ Y n ω a b = exG ρ ν δ n (Y n ω a b)
```

**In Lean.** `AnisotropicLocalLaws.student_heavy` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem student_heavy {ν : ℝ} (hν : 4 < ν) :
    ∃ c C : ℝ, HeavyLaw (studentLaw ν) ν c C
```

**In Lean.** `AnisotropicLocalLaws.studentBase_density` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem studentBase_density (ν : ℝ) :
    studentBase ν =
      ((2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (studentMass ν))⁻¹) •
        volume.withDensity (fun x => ENNReal.ofReal (studentKernel ν x))
```

**In Lean.** `AnisotropicLocalLaws.student_c1_c4` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem student_c1_c4 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {ν δ : ℝ} (hν : 4 < ν) (hδ : 0 < δ) (hδ' : δ < 1 / 2 - 2 / ν)
    (hY : ∀ n, IidArray (μ n) (Y n) (studentLaw ν)) :
    (∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      IidEntries (μ n) n (p n) (exZ (studentLaw ν) ν δ Y n) (exC4 (studentLaw ν))) ∧
    EntryTailControl μ p (exZ (studentLaw ν) ν δ Y)
      (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ)) (1 / 2 - 2 / ν - δ)
```

**In Lean.** `AnisotropicLocalLaws.abs_exG_le` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem abs_exG_le {ρ : Measure ℝ} {ν δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs : 1 / 2 ≤ exS2 ρ (exK ν δ n)) (x : ℝ) :
    |exG ρ ν δ n x| ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 1.5: Linearization and linearized resolvent

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For $z\in\mathbb{C}^+$, define the $(p+2n)\times(p+2n)$ linearization matrix
\[\mathbf{L}(z):= L_0(z)+\mathbf{X}, \qquad L_0(z):= \begin{pmatrix} B-zI_p & 0 & 0\\ 0 & 0 & I_n\\ 0 & I_n & A \end{pmatrix}, \qquad \mathbf{X}:= \begin{pmatrix} 0 & \mathbf{Z}^{\mathsf T} & 0\\ \mathbf{Z} & 0 & 0\\ 0 & 0 & 0 \end{pmatrix}. \tag{1.2}\]
$\mathbf{L}(z)$ is invertible, and its inverse, called the linearized resolvent, is such that
\[\mathbf J(z):= \mathbf{L}(z)^{-1} =D_0 +\mathbf W\mathbf G(z)\mathbf W^{\mathsf T}, \quad D_0:=\begin{pmatrix}0&0&0\\0&-A&I_n\\0&I_n&0\end{pmatrix}, \quad \mathbf W:=\begin{pmatrix}I_p\\A\mathbf Z\\-\mathbf Z\end{pmatrix}. \tag{1.3}\]
In particular, the upper-left $p\times p$ block of $\mathbf{J}(z)$ is $\big(\mathbf{Z}^{\mathsf T}A\mathbf{Z}+B-zI_p\big)^{-1} =\mathbf{G}(z)$.
```

**In Lean.** `AnisotropicLocalLaws.originalPencil_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem originalPencil_def (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ) :
    originalPencil B A X z = Matrix.fromBlocks (B - z • 1)
      (Matrix.of fun i => Sum.elim (Xᵀ i) (0 : n → ℂ))
      (Matrix.of (Sum.elim X (0 : n → p → ℂ)))
      (Matrix.fromBlocks 0 1 1 A)
```

**In Lean.** `AnisotropicLocalLaws.pencil_split` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem pencil_split (Z : Matrix n p ℝ) :
    originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z =
      L0 B A z + Xmat Z
```

**In Lean.** `AnisotropicLocalLaws.pencil_isUnit` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem pencil_isUnit (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    IsUnit (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal)
      z)
```

**In Lean.** `AnisotropicLocalLaws.J_block` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem J_block (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Jmat B A z Z = D0 A + Wmat A Z * Gres B A z Z * (Wmat A Z)ᵀ
```

**In Lean.** `AnisotropicLocalLaws.blk11_J` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem blk11_J (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk11 (Jmat B A z Z) = Gres B A z Z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 1.6: (no printed title) Atoms and density of the limiting spectral law

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C2) and (C3) hold.
(R1) (Theorem 3.2 of H. Li (2025)) For $E\in\mathbb{R}$, let $k_B(E):=\dim\ker(B-EI_p)$. Then
\[F(\{E\}) =\frac{1}{p}\max\bigl\{ k_B(E)-\operatorname{rank}(A),\,0 \bigr\}.\]
Thus, the atoms of $F$ are precisely the eigenvalues of $B$ whose multiplicities exceed $\operatorname{rank}(A)$. The distribution function of $F$ is continuous at every other point.
(R2) (Theorem 3.1 of H. Li (2025) and Lemma B.2) Define the exceptional set by
\[\mathcal{X}_n := \{E\in\operatorname{spec}(B):k_B(E)\geq\operatorname{rank}(A)\}.\]
By (R1), this set contains all atoms of $F$. Each eigenvalue for which $k_B(E)=\operatorname{rank}(A)$ has zero mass under $F$ and may lie on the boundary of its support. For every $E\in\mathbb{R}\setminus\mathcal{X}_n$, the boundary values
\[m(E+\mathrm{i}0):= \lim_{\eta\downarrow0}m(E+\mathrm{i}\eta), \qquad h(E+\mathrm{i}0):= \lim_{\eta\downarrow0}h(E+\mathrm{i}\eta)\]
exist and are finite. Both are continuous functions of $E$ on $\mathbb{R}\setminus\mathcal{X}_n$. The restriction of $F$ to this set is absolutely continuous with continuous density
\[\rho(E)=\frac{n}{\pi p}\Im m(E+\mathrm{i}0).\]
Moreover, $\rho$ is real analytic on $\{E\in\mathbb{R}\setminus\mathcal{X}_n:\rho(E)>0\}$.
```

**In Lean.** `AnisotropicLocalLaws.detLaw_atoms_and_density` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem detLaw_atoms_and_density (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ((∀ E : ℝ, (detLaw B A).real {E} =
          (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0) ∧
        ∀ E : ℝ, 0 < (detLaw B A).real {E} ↔ A.rank < kerDim B E) ∧
      (∀ E : ℝ, 0 < (detLaw B A).real {E} → E ∈ excSet B A) ∧
      (∀ E ∈ spectrum ℝ B, kerDim B E = A.rank → (detLaw B A).real {E} = 0) ∧
      (∀ E ∈ (excSet B A)ᶜ,
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) (excSet B A)ᶜ ∧ ContinuousOn (hBdry B A) (excSet B A)ᶜ ∧
      (detLaw B A).restrict (excSet B A)ᶜ =
        (volume.restrict (excSet B A)ᶜ).withDensity
          (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) (excSet B A)ᶜ ∧
      ∀ E ∈ (excSet B A)ᶜ, 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E
```

**In Lean.** `AnisotropicLocalLaws.detLaw_cdf_continuous` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem detLaw_cdf_continuous (hB : Bᵀ = B) (hA : Aᵀ = A)
    {E : ℝ} (hE : kerDim B E ≤ A.rank) :
    ContinuousAt (fun t : ℝ => (detLaw B A).real (Iic t)) E
```

**In Lean.** `AnisotropicLocalLaws.detLaw_atom_mass` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem detLaw_atom_mass (hB : Bᵀ = B) (hA : Aᵀ = A) (E : ℝ) :
    (detLaw B A).real {E} =
      (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0
```

**In Lean.** `AnisotropicLocalLaws.atom_pos_iff` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem atom_pos_iff (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ} :
    0 < (detLaw B A).real {γ} ↔ A.rank < kerDim B γ
```

**In Lean.** `AnisotropicLocalLaws.density_regular` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem density_regular (hB : Bᵀ = B) (hA : Aᵀ = A) :
    (∀ E : ℝ, 0 < (detLaw B A).real {E} → E ∈ excSet B A) ∧
      (∀ E ∈ spectrum ℝ B, kerDim B E = A.rank → (detLaw B A).real {E} = 0) ∧
      (∀ E ∈ (excSet B A)ᶜ,
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) (excSet B A)ᶜ ∧ ContinuousOn (hBdry B A) (excSet B A)ᶜ ∧
      (detLaw B A).restrict (excSet B A)ᶜ =
        (volume.restrict (excSet B A)ᶜ).withDensity
          (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) (excSet B A)ᶜ ∧
      ∀ E ∈ (excSet B A)ᶜ, 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 1.7: Theorem 4.1 and Proposition 4.4 of H. Li (2025)

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the conditions of Lemma 1.6.
(R3) Let
\[\mathcal{D}_+ := \{h\in\mathcal{D}:x'(h)>0\}.\]
The restriction of $x$ to $\mathcal{D}_+$ is a bijection onto $\mathbb{R}\setminus\operatorname{supp}(F)$. For each atom $\omega$ of $F$, there exists an open interval $\mathcal{N}_\omega$ containing $\omega$ such that
\[\mathcal{N}_\omega\setminus\{\omega\}\subseteq\mathcal{D}_+, \qquad \lim_{h\to \omega-}x(h) =\lim_{h\to \omega+}x(h)=\omega.\]
Consequently, $\omega$ is an isolated point of $\operatorname{supp}(F)$. More precisely, there exists $\delta_\omega>0$ such that
\[(\omega-\delta_\omega,\omega+\delta_\omega)\cap\operatorname{supp}(F)=\{\omega\}.\]
```

**In Lean.** `AnisotropicLocalLaws.gap_image_bijOn` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem gap_image_bijOn (hB : Bᵀ = B) (hA : Aᵀ = A) :
    BijOn (xReal B A) (DomPlus B A) (detLaw B A).supportᶜ
```

**In Lean.** `AnisotropicLocalLaws.mem_domPlus_near_atom` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem mem_domPlus_near_atom (hB : Bᵀ = B) (hA : Aᵀ = A) (h : A.rank < kerDim B γ) :
    ∃ ε > 0, Ioo (γ - ε) (γ + ε) \ {γ} ⊆ DomPlus B A
```

**In Lean.** `AnisotropicLocalLaws.tendsto_xReal_atom` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem tendsto_xReal_atom (hB : Bᵀ = B) (hA : Aᵀ = A) (h : 0 < kerDim B γ) :
    Tendsto (xReal B A) (𝓝[≠] γ) (𝓝 γ)
```

**In Lean.** `AnisotropicLocalLaws.atom_isolated` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem atom_isolated [Nonempty p] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (h : 0 < (detLaw B A).real {γ}) :
    ∃ δ > 0, Ioo (γ - δ) (γ + δ) ∩ (detLaw B A).support = {γ}
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Corollary 1.8: Decomposition of the support

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
There exist nonnegative integers $N_A,N_I$ and finite sets
\[\begin{aligned} \mathcal{A}=\mathcal{A}_n &:= \{\omega_k:1\leq k\leq N_A\},\\ \mathcal{E}=\mathcal{E}_n &:= \{l_k,u_k:1\leq k\leq N_I\}, \end{aligned} \tag{1.7}\]
of atoms and interval endpoints, respectively, such that
\[\operatorname{supp}(F) = \left(\bigcup_{k=1}^{N_A}\{\omega_k\}\right) \cup \left(\bigcup_{k=1}^{N_I}[l_k,u_k]\right).\]
All components are pairwise disjoint. The interval components are nondegenerate and indexed from left to right, so that
\[l_k<u_k \quad (1\leq k\leq N_I), \qquad u_k<l_{k+1} \quad (1\leq k<N_I).\]
Each $\omega_k$ is an isolated atom of $F$ and an eigenvalue of $B$. The restriction of $F$ to each interval $[l_k,u_k]$ is absolutely continuous with density $\rho$. If $N_A=0$, then $\mathcal{A}=\varnothing$ and $\operatorname{supp}(F)$ consists entirely of interval components. The number of components is finite, since each atom is an eigenvalue of $B$ and each interval endpoint is either an eigenvalue of $B$ or the image under $x$ of a zero of $x'$, which is a nonzero rational function.
```

**In Lean.** `AnisotropicLocalLaws.decomposition_support_endpoints` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem decomposition_support_endpoints (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (N : ℕ) (l u : Fin N → ℝ), IsSuppDecomp B A l u ∧
      (∀ k, ∀ g ∈ detAtoms B A, g < l k ∨ u k < g) ∧
      (∀ g ∈ detAtoms B A, g ∈ spectrum ℝ B ∧
        ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ (detLaw B A).support = {g}) ∧
      (∀ k, (detLaw B A).restrict (Icc (l k) (u k)) =
        (volume.restrict (Icc (l k) (u k))).withDensity
          fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ∀ k,
        (l k ∈ spectrum ℝ B ∨
          ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = l k) ∧
        (u k ∈ spectrum ℝ B ∨
          ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = u k)
```

**In Lean.** `AnisotropicLocalLaws.decomposition_support_density` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem decomposition_support_density (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (N : ℕ) (l u : Fin N → ℝ), IsSuppDecomp B A l u ∧
      (∀ k, ∀ g ∈ detAtoms B A, g < l k ∨ u k < g) ∧
      (∀ g ∈ detAtoms B A, g ∈ spectrum ℝ B ∧
        ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ (detLaw B A).support = {g}) ∧
      ∀ k, (detLaw B A).restrict (Icc (l k) (u k)) =
        (volume.restrict (Icc (l k) (u k))).withDensity
          fun E => ENNReal.ofReal (rhoDet B A E)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 1.9: Regularity

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Fix $\tau>0$ independent of $n$, and write $\mathcal{N}(h,\tau):=(h-\tau,h+\tau)$.
(i) An edge $e\in\mathcal{E}$ with associated parameter $h_e$ is regular with parameter $\tau$ if
\[\mathcal{N}(h_e,\tau)\subset\mathcal{D}, \qquad x(h_e)=e, \qquad x'(h_e)=0, \qquad |x''(h_e)|\geq\tau.\]
(ii) A bulk component $(l_k,u_k)$ is regular with parameter $\tau$ if $u_k-l_k\geq\tau$ and, for every fixed $\tau'>0$, there exists a constant $c_{\tau,\tau'}>0$, independent of $n$, such that $h(E+ \mathrm{i}0)$ exists and $\Im h(E+\mathrm{i}0) \geq c_{\tau, \tau'}$ for all $E\in [l_k + \tau', u_k -\tau']$ (if nonempty).
```

**In Lean.** `AnisotropicLocalLaws.IsRegularEdge_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem IsRegularEdge_def (τ e he : ℝ) :
    IsRegularEdge B A τ e he ↔ Set.Ioo (he - τ) (he + τ) ⊆ admD B A ∧ xtilde B A he = e ∧
      deriv (xtilde B A) he = 0 ∧ τ ≤ |deriv (deriv (xtilde B A)) he|
```

**In Lean.** `AnisotropicLocalLaws.RegBulk_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem RegBulk_def (l u τ : ℝ) (c : ℝ → ℝ) :
    RegBulk B A l u τ c ↔ τ ≤ u - l ∧ (∀ τ', 0 < τ' → 0 < c τ') ∧
      ∀ τ', 0 < τ' → ∀ E ∈ Icc (l + τ') (u - τ'), ∃ h₀ : ℂ,
        Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ) - phi A (mdet B A ⟨E, η⟩)) (𝓝[>] 0) (𝓝 h₀) ∧
          c τ' ≤ h₀.im
```

**In Lean.** `AnisotropicLocalLaws.Ibulk_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Ibulk_def (l u τ' : ℝ) : Ibulk l u τ' = Icc (l + τ') (u - τ')
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 1.10: Deterministic equivalent

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For $z\in\mathbb{C}^+$, define
\[\Pi(z) =\begin{bmatrix} M(z) & 0 & 0\\ 0 & - A R(z) & R(z)\\ 0 & R(z) & m(z) R(z) \end{bmatrix},\]
where $M(z)$ solves (1.4), $m(z)$ is its normalized trace as defined in (1.5), and
\[R(z)= (I_n + m(z) A)^{-1}.\]
```

**In Lean.** `AnisotropicLocalLaws.PiOf_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem PiOf_def (z m q : ℂ) :
    PiOf B A z m q = Matrix.fromBlocks ((cx B + (q - z) • 1)⁻¹) 0 0
      (Matrix.fromBlocks (-(cx A * (1 + m • cx A)⁻¹)) ((1 + m • cx A)⁻¹)
        ((1 + m • cx A)⁻¹) (m • (1 + m • cx A)⁻¹))
```

**In Lean.** `AnisotropicLocalLaws.Pimat_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Pimat_def (z m : ℂ) :
    Pimat B A z m = PiOf B A z m (ninv n * Matrix.trace (cx A * (1 + m • cx A)⁻¹))
```

**In Lean.** `AnisotropicLocalLaws.mdet_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem mdet_def (z : ℂ) :
    ((∃ m, SolvesDyson B A z m) → SolvesDyson B A z (mdet B A z)) ∧
      ((¬∃ m, SolvesDyson B A z m) → mdet B A z = 0)
```

**In Lean.** `AnisotropicLocalLaws.mdet_spec` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem mdet_spec (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    SolvesDyson B A z (mdet B A z)
```

**In Lean.** `AnisotropicLocalLaws.existsUnique_solvesDyson` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem existsUnique_solvesDyson [Nonempty p] [Nonempty n] {B : Matrix p p ℝ}
    {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) {z : ℂ} (hz : 0 < z.im) :
    ∃! m, SolvesDyson B A z m
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** The deterministic equivalent is Pimat evaluated at mdet, the solution of the scalar Dyson system with positive imaginary part. The scalar mdet equals the normalized trace of the matrix solution M(z).

### Theorem 1.11: Anisotropic and averaged local laws on the common domain

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold. Assume that all edges $e\in\mathcal{E}$ and all bulk components $(l_k,u_k)$ are regular with parameter $\tau$ in the sense of Definition 1.9. Then the estimates
\begin{align}\mathbf{J}(z)-\Pi(z) &=O_{\prec}\bigl(\chi+\Psi(z)\bigr), \tag{1.13}\\ m_n(z)-m(z) &=O_{\prec}\Bigl(\frac{1}{n\eta}\Bigr), \tag{1.14}\end{align}
hold uniformly for $z\in\Theta^{\mathrm{all}}(\tau,n)$, where $m_n(z):= n^{-1}\operatorname{Tr}\mathbf{G}(z)$.
```

**In Lean.** `AnisotropicLocalLaws.full_spectrum_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem full_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA) {ε D : ℝ}
    (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, BothLaws M ε D z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** One positive lower-bound function c is fixed for all components of all models in the uniform estimate.

### Theorem 1.12: Local laws near a regular edge

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold. Let $e\in\mathcal{E}$ be regular with parameter $\tau$ in the sense of Definition 1.9(i). Then, there exists a constant $\tau'_0>0$, depending only on $\tau$ and $\tau_0$, such that, for every fixed $\tau'\in(0,\tau'_0]$, the estimates (1.13) and (1.14) hold uniformly for $z\in\Theta^{\mathrm{edge}}_e(\tau,\tau',n)$.
```

**In Lean.** `AnisotropicLocalLaws.edge_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.edge_uniform_exists` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem edge_uniform_exists {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ {C4 cχ τA : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ULaws.{u} (fun _ M => ModelAt M τ₀ C4 cχ r)
        (fun _ M (w : ℝ × Set ℝ) => ∃ he, IsRegularEdge M.B M.A τ w.1 he)
        (fun n _ w => ThetaEdgeM n τ τA τ' w.2 w.1)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** edge\_uniform allows every τ′ ≤ edgeTau τ₀ τ, the constant of Lemma 2.3 (τ\_edge in the paper). The paper takes τ′ ≤ τ′\_0 = τ\_edge/2. The proof of edge\_uniform\_exists takes τ′ = edgeTau τ₀ τ, which is positive and depends only on τ₀ and τ.

### Theorem 1.13: Local laws in a regular bulk component

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold and let $(l_k,u_k)$ be a bulk component that is regular with parameter $\tau$ in the sense of Definition 1.9(ii). Then the estimates (1.13) and (1.14) hold uniformly for $z\in\Theta^{\mathrm{bulk}}_k(\tau,\tau',n)$ for every fixed $\tau' \in (0, \tau_{\mathcal{A}}]$.
```

**In Lean.** `AnisotropicLocalLaws.bulk_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
        ∀ z ∈ ThetaBulkM n τ τA τ' At l u, BothLaws M ε D z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** The function c may vary with the model and interval. A common c₀ &gt; 0 with c₀ ≤ c(τ′/2) is fixed before the size threshold.

### Theorem 1.14: Local laws outside the spectrum

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold. Then, for every fixed $\tau' \in (0, \tau_{\mathcal{A}}]$, the estimates (1.13) and (1.14) hold uniformly for $z \in\Theta^{\mathrm{out}}(\tau,\tau',n)$.
```

**In Lean.** `AnisotropicLocalLaws.exterior_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BothLaws M ε D z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Remark 1.15: Entrywise law

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Under the assumptions of Theorems 1.11–1.14, the anisotropic law (1.13) implies
\[\max_{1\leq a,b\leq p+2n}\bigl|\mathbf J_{ab}(z)-\Pi_{ab}(z)\bigr|\prec\chi +\Psi(z)\]
uniformly in $z$ in the corresponding domain. Here $K_{ab}$ means the $(a,b)$-entry of a matrix $K$. The same holds for the entries in any deterministic orthonormal basis.
```

**In Lean.** `AnisotropicLocalLaws.entrywise_full_spectrum_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem entrywise_full_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, EntrywiseBound M ε D z (M.χ + PsiM M z)
```

**In Lean.** `AnisotropicLocalLaws.entrywise_edge_uniform_exists` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem entrywise_edge_uniform_exists {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ {C4 cχ τA : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ᶠ n : ℕ in atTop,
        ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
          (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
            ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
              EntrywiseBound M ε D z (M.χ + PsiM M z)
```

**In Lean.** `AnisotropicLocalLaws.entrywise_bulk_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem entrywise_bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      ∀ (l u : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l u,
          EntrywiseBound M ε D z (M.χ + PsiM M z)
```

**In Lean.** `AnisotropicLocalLaws.entrywise_exterior_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem entrywise_exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, EntrywiseBound M ε D z (M.χ + PsiM M z)
```

**In Lean.** `AnisotropicLocalLaws.entrywise_outside_spectrum_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem entrywise_outside_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (hc : 0 < cχ) (hτ : 0 < τ) (hτA : 0 < τA)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      ∀ z ∈ ThetaRigM M τ τA,
        EntrywiseBound M ε D z (M.χ + √((mdet M.B M.A z).im / (n * z.im)))
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** The edge case is stated for one positive window radius that depends only on tau\_0 and tau.

### Theorem 1.16: Eigenvalues near the atoms and outside the support

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold, and that all edges $e\in\mathcal E$ are regular with parameter $\tau$ in the sense of Definition 1.9(i).
(i) (Eigenvalues near the atoms.) There exists a constant $c_{\mathcal A}>0$, depending only on $\tau_0$ and $\tau$, such that, with high probability, simultaneously for all atoms $\omega\in\mathcal A$,
\[\begin{gathered} \operatorname{spec}(\mathbf H)\cap(\omega-c_{\mathcal A},\omega+c_{\mathcal A}) =\{\omega\},\\ \dim\ker(\mathbf H-\omega I_p)=k_B(\omega)-\operatorname{rank}(A) =pF(\{\omega\}). \end{gathered}\]
(ii) (No eigenvalues away from the support.) For every fixed $\varepsilon>0$, with high probability,
\[\operatorname{spec}(\mathbf H)\cap\bigl\{E\in\mathbb R: \operatorname{dist}(E,\operatorname{supp}(F))\geq n^{-2/3+\varepsilon}\bigr\} =\varnothing.\]
```

**In Lean.** `AnisotropicLocalLaws.atom_isolation_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem atom_isolation_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      M.μ.real {ω | ∀ γ ∈ detAtoms M.B M.A,
        spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) ∩
          Ioo (γ - rigCA τ₀ τ) (γ + rigCA τ₀ τ) = {γ} ∧
        (kerDim ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) γ : ℝ) = kerDim M.B γ - M.A.rank ∧
        (kerDim ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) γ : ℝ) =
          M.p * (detLaw M.B M.A).real {γ}}ᶜ ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.eigenvalues_near_support_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem eigenvalues_near_support_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (hc : 0 < cχ)
    (hτ : 0 < τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      M.μ.real {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
        Metric.infDist x (detLaw M.B M.A).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)}ᶜ ≤
          (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Theorem 1.17: Rigidity at the extreme edges

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold. Let $e_+:=\sup\operatorname{supp}(F)$ and $e_-:=\inf\operatorname{supp}(F)$.
(i) If $e_+ $ is a regular edge with parameter $\tau$ in the sense of Definition 1.9(i), then there exists a constant $c_*>0$, depending only on $\tau_0$ and $\tau$, such that
\[|\lambda_j-\gamma_j|\prec j^{-1/3}n^{-2/3}\]
uniformly in $j$ with $e_+-c_*\leq\gamma_j\leq e_+$.
(ii) If $e_- $ is a regular edge with parameter $\tau$ in the sense of Definition 1.9(i), then there exists a constant $c_*>0$, depending only on $\tau_0$ and $\tau$, such that
\[|\lambda_j-\gamma_j|\prec (p+1-j)^{-1/3}n^{-2/3}\]
uniformly in $j$ with $e_-\leq\gamma_j\leq e_-+c_*$.
```

**In Lean.** `AnisotropicLocalLaws.rigidity_right_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem rigidity_right_uniform {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (_hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ∀ {ε D : ℝ}, 0 < ε → 0 < D →
      ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (H : ModelAt M τ₀ C4 cχ r),
        ∀ e : ℝ, IsGreatest (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        ∀ j : ℕ, 1 ≤ j → j ≤ M.p →
          e - c ≤ classLoc (detLaw M.B M.A) M.p j →
          classLoc (detLaw M.B M.A) M.p j ≤ e →
          M.μ.real {ω | (n : ℝ) ^ ε * ((j : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) <
            |ordEig (physH_hermitian H.symm_B H.symm_A (M.Z ω)) j -
              classLoc (detLaw M.B M.A) M.p j|} ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.rigidity_left_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem rigidity_left_uniform {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (_hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ∀ {ε D : ℝ}, 0 < ε → 0 < D →
      ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (H : ModelAt M τ₀ C4 cχ r),
        ∀ e : ℝ, IsLeast (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        ∀ j : ℕ, 1 ≤ j → j ≤ M.p →
          e ≤ classLoc (detLaw M.B M.A) M.p j →
          classLoc (detLaw M.B M.A) M.p j ≤ e + c →
          M.μ.real {ω | (n : ℝ) ^ ε * (((M.p : ℝ) + 1 - (j : ℝ)) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) <
            |ordEig (physH_hermitian H.symm_B H.symm_A (M.Z ω)) j -
              classLoc (detLaw M.B M.A) M.p j|} ≤ (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Corollary 1.18: Almost sure convergence of the extreme eigenvalues

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that the matrices $\mathbf H=\mathbf H_n$, $n\in\mathbb N$, are defined on a common probability space, with arbitrary dependence across $n$. Under the assumption of Theorem 1.17(i), for every fixed $\varepsilon>0$,
\[\lim_{n\to\infty}n^{2/3-\varepsilon}\,|\lambda_1-e_+|=0, \quad \text{almost surely}.\]
If, in addition, $e_+\to e_+^{\infty}$, as $n\to\infty$, then $\lambda_1\to e_+^{\infty}$, almost surely. Under the assumption of Theorem 1.17(ii), the same statements hold with $\lambda_p$ and $e_-$ in place of $\lambda_1$ and $e_+$.
```

**In Lean.** `AnisotropicLocalLaws.as_extreme_right` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem as_extreme_right {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq (fun _ => P) p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hN : 1 ≤ N)
    (hE : ∀ n, N ≤ n → IsGreatest (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) *
        |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1 - e n|) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1 - e n) atTop (𝓝 0)) ∧
    ∀ a : ℝ, Tendsto e atTop (𝓝 a) → ∀ᵐ ω ∂P,
      Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1) atTop (𝓝 a)
```

**In Lean.** `AnisotropicLocalLaws.as_extreme_left` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem as_extreme_left {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq (fun _ => P) p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hN : 1 ≤ N)
    (hE : ∀ n, N ≤ n → IsLeast (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) *
        |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n) - e n|) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n) - e n) atTop (𝓝 0)) ∧
    ∀ a : ℝ, Tendsto e atTop (𝓝 a) → ∀ᵐ ω ∂P,
      Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n)) atTop (𝓝 a)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** Lean asks for the assumptions on the model at every size, and places the inputs Z\_n on one probability space, while the paper places H\_n on one. Neither asks for independence across sizes. Edge regularity is needed only for large n. Finitely many initial sizes do not affect the conclusion.

### Remark 1.19: Internal edges

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Theorem 1.17 concerns the two extreme edges. It is also of interest to investigate rigidity at a regular internal edge, say $e_{\mathrm{in}}$, which may be a left or a right edge of a component of $\operatorname{supp}(F)$. In either case, $e_{\mathrm{in}}$ is adjacent to exactly one gap of the support. At $e_{\mathrm{in}}$, the local laws in Theorem 1.12 still hold. If all other edges are also regular, Theorem 1.16 shows that, with high probability, the gap adjacent to $e_{\mathrm{in}}$ contains no eigenvalues up to distance $n^{-2/3+\varepsilon}$ from its endpoints. What is missing is the exact number of eigenvalues above the gap, which determines the indices of the eigenvalues near $e_{\mathrm{in}}$. To compare $\lambda_j$ with $\gamma_j$ there, this number must be exactly $pF((E,\infty))$ for $E$ in the gap. The averaged law determines this number only up to an error $O_{\prec}(1)$, and an error of one already moves an eigenvalue to the other side of the gap, at a distance of order one. For sample covariance matrices, such exact counts have been established and are known as exact separation Bai and Silverstein (1999). The property is used in Knowles and Yin (2017) to show rigidity at internal edges. To the best of our knowledge, analogous results for $\mathbf{H}$ are unknown. We do not pursue this question here. For separable covariance matrices, Yang (2019) and Wang and Qin (2026) likewise do not treat rigidity at internal edges.
```

**In Lean.** `AnisotropicLocalLaws.le_eigCount_iff` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem le_eigCount_iff (hH : H.IsHermitian) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card ι)
    (E : ℝ) : j ≤ eigCount hH E ↔ E ≤ ordEig hH j
```

**In Lean.** `AnisotropicLocalLaws.gap_count_uniform_without_regularity` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem gap_count_uniform_without_regularity {τ₀ C4 cχ δ : ℝ}
    {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (hc : 0 < cχ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      M.μ.real {ω | ∀ E : ℝ,
        δ ≤ Metric.infDist E (detLaw M.B M.A).support →
        |((Finset.univ.filter fun j => E < lssEig
            (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j).card : ℝ) -
          M.p * (detLaw M.B M.A).real (Set.Ioi E)| ≤ (n : ℝ) ^ ε}ᶜ ≤
        (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.edge_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.eigenvalues_near_support_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem eigenvalues_near_support_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (hc : 0 < cχ)
    (hτ : 0 < τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      M.μ.real {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
        Metric.infDist x (detLaw M.B M.A).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)}ᶜ ≤
          (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** For fixed δ &gt; 0, with high probability the count error is at most n^ε simultaneously for all cuts at distance at least δ from the support, without regularity. The regular-edge law applies at an internal edge. Confinement in the adjacent gap uses regularity of all edges. Exact separation is not claimed.

### Theorem 1.20: Anisotropic local law outside the support for small eta

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold and all edges $e\in\mathcal{E}$ are regular with parameter $\tau$ in the sense of Definition 1.9(i). Then
\[\mathbf{J}(z)-\Pi(z) =O_{\prec}\!\left(\chi+\sqrt{\frac{\Im m(z)}{n\eta}}\right) \tag{1.15}\]
uniformly in $z=E+\mathrm{i}\eta$ with
\[|E|\leq\tau^{-1}, \quad 0<\eta\leq\tau^{-1}, \quad \operatorname{dist}(E,\operatorname{supp}(F))\geq n^{-2/3+\tau}, \quad \operatorname{dist}(E,\mathcal A)\geq\tau_{\mathcal A}.\]
```

**In Lean.** `AnisotropicLocalLaws.outside_spectrum_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem outside_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      ∀ z ∈ ThetaRigM M τ τA, ∀ x y : Idx (Fin M.p) (Fin n) → ℝ,
        M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + √((mdet M.B M.A z).im / (n * z.im))) *
            (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
          ‖(fun a => (x a : ℂ)) ⬝ᵥ
            (Jmat M.B M.A z (M.Z ω) - Pimat M.B M.A z (mdet M.B M.A z)).mulVec
              (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Remark 1.21: Comparison with Theorem 1.14

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For $E \in [-\tau^{-1},\tau^{-1}]$ away from $\operatorname{supp}(F)$, Theorem 1.14 gives both the anisotropic law and the averaged law for $n^{-1+\tau} \leq \eta \leq \tau^{-1}$ without edge or bulk regularity. When all edges are regular, Theorem 1.20 gives the anisotropic law for $0 < \eta \leq \tau^{-1}$ and allows the distance to $\operatorname{supp}(F)$ to decrease to $n^{-2/3+\tau}$ away from the atoms. The term $1/(n\eta)$ in (1.12) drops out of the error bound in (1.15).
```

**In Lean.** `AnisotropicLocalLaws.exterior_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.outside_spectrum_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem outside_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      ∀ z ∈ ThetaRigM M τ τA, ∀ x y : Idx (Fin M.p) (Fin n) → ℝ,
        M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + √((mdet M.B M.A z).im / (n * z.im))) *
            (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
          ‖(fun a => (x a : ℂ)) ⬝ᵥ
            (Jmat M.B M.A z (M.Z ω) - Pimat M.B M.A z (mdet M.B M.A z)).mulVec
              (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Theorem 1.22: Rate for linear spectral statistics

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that the assumptions of Theorem 1.11 hold, and fix $K>0$ and $\delta\in(0,1]$. Let
\[\mathcal N_\delta:=\{x \in\mathbb R:\operatorname{dist}(x,\operatorname{supp}(F))<\delta\}\]
be the $\delta$-neighborhood of $\operatorname{supp}(F)$, and let $f\in C^2(\mathcal N_\delta)$ satisfy
\[\max_{0\leq k\leq2}\sup_{x\in\mathcal N_\delta}|f^{(k)}(x)|\leq K.\]
We extend $f$ by zero outside $\mathcal N_\delta$. Then $\operatorname{spec}(\mathbf H)\subset\mathcal N_\delta$ with high probability, and
\[\sum_{j=1}^p f(\lambda_j)-p\int f\,\mathrm dF=O_\prec(1), \quad\text{equivalently,}\quad \int f\,\mathrm d(\mu_{\mathbf H}-F)=O_\prec\Bigl(\frac1n\Bigr),\]
uniformly in such $f$.
```

**In Lean.** `AnisotropicLocalLaws.lss_rate_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem lss_rate_uniform {τ₀ C4 cχ τ δ K : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      M.μ.real {ω |
        (∀ j, lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j ∈
          Metric.thickening δ (detLaw M.B M.A).support) ∧
        ∀ f : ℝ → ℝ, LssClass (detLaw M.B M.A).support δ K f →
          |∑ j, f (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j) -
            M.p * ∫ x, f x ∂(detLaw M.B M.A)| ≤ (n : ℝ) ^ ε ∧
          |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
              (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω))) -
            ∫ x, f x ∂(detLaw M.B M.A)| ≤ (n : ℝ) ^ ε / n}ᶜ ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.lss_rate_sdom_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem lss_rate_sdom_uniform {τ₀ C4 cχ τ δ K : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ f : ℝ → ℝ, LssClass (detLaw M.B M.A).support δ K f →
        M.μ.real {ω | (n : ℝ) ^ ε * 1 <
          |∑ j, f (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j) -
            M.p * ∫ x, f x ∂(detLaw M.B M.A)|} ≤ (n : ℝ) ^ (-D) ∧
        M.μ.real {ω | (n : ℝ) ^ ε * (n : ℝ)⁻¹ <
          |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
              (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω))) -
            ∫ x, f x ∂(detLaw M.B M.A)|} ≤ (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Theorem 1.23: Regularized weighted sample covariance

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Fix a deterministic symmetric positive definite $V\in\mathbb R^{p\times p}$. Suppose that (C1)–(C4) hold with $B=B_V$, $\tau_0 \leq \lambda_{\min}(\Sigma)\leq \|\Sigma\| \leq \tau_0^{-1}$, and that (1.16) holds with $\tau>0$. Then $m_0:= m_V(0)$ and $q_0:= q_V(0)$, the values at $z=0$ of the analytic continuations of $m_V$ and $q_V$, are real and satisfy
\[m_0=\frac1n\operatorname{Tr}\bigl[\Sigma(V+q_0\Sigma)^{-1}\bigr], \qquad q_0=\frac1n\operatorname{Tr}\bigl[A(I_n+m_0A)^{-1}\bigr],\]
and $\overline{Q}_V:=(V+q_0\Sigma)^{-1} =\Sigma^{-1/2}M_V(0)\Sigma^{-1/2}$ satisfies $\|\overline Q_V\|\leq C$, for a constant $C>0$ depending only on $\tau_0$ and $\tau$. Moreover,
\begin{align}\mathbf Q_V-\overline Q_V &=O_\prec\bigl(\chi+n^{-1/2}\bigr), \tag{1.17}\\ \frac1p\operatorname{Tr}\bigl[\bigl(\mathbf Q_V-\overline Q_V\bigr)W\bigr] &=O_\prec\bigl(\chi+n^{-1/2}\bigr), \tag{1.18}\\ \frac1p\operatorname{Tr}\bigl[ \bigl(\mathbf Q_V-\overline Q_V\bigr)\Sigma\bigr] &=O_\prec\Bigl(\frac1n\Bigr), \tag{1.19}\end{align}
uniformly in deterministic $W\in\mathbb R^{p\times p}$ with $\|W\|\leq1$.
```

**In Lean.** `AnisotropicLocalLaws.ridge_regularized_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridge_regularized_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : RowModel.{u} n,
      ModelAt M τ₀ C4 cχ r → ∀ Sg V : Matrix (Fin M.p) (Fin M.p) ℝ,
      M.B = ridgeB (CFC.sqrt Sg) V → Sg.PosDef → V.PosDef →
      ‖cx Sg‖ ≤ τ₀⁻¹ → ‖cx Sg⁻¹‖ ≤ τ₀⁻¹ →
      2 * τ ≤ lamMin V * ‖cx Sg‖⁻¹ - ‖cx M.A⁻‖ * (1 + √((M.p : ℝ) / n)) ^ 2 →
      RidgeUniformBounds (RidgeRow.mk (n := n) M.Ω M.μ M.p Sg V M.A M.Z M.χ) τ₀ τ ε D
```

**In Lean.** `AnisotropicLocalLaws.ridge_regularized_of_model` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridge_regularized_of_model [∀ n, IsProbabilityMeasure (μ n)]
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ)
    (hSi : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹)
    (hpos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2) :
    (∀ n : ℕ, 1 ≤ n →
      let Bv := ridgeB (CFC.sqrt (Sg n)) (V n)
      let m₀ := ridgeM0 Bv (A n)
      let q₀ := ridgeQ0 Bv (A n)
      (∀ z : ℂ, 0 < z.im → mExt Bv (A n) z = mdet Bv (A n) z ∧
        qExt Bv (A n) z = phi (A n) (mdet Bv (A n) z)) ∧
      (∀ z : ℂ, ‖z‖ < τ → DifferentiableAt ℂ (mExt Bv (A n)) z) ∧
      (∀ z : ℂ, ‖z‖ < min τ 1 / 2 → DifferentiableAt ℂ (qExt Bv (A n)) z) ∧
      mExt Bv (A n) 0 = (m₀ : ℂ) ∧ qExt Bv (A n) 0 = (q₀ : ℂ) ∧
      IsUnit (1 + m₀ • A n) ∧ IsUnit (V n + q₀ • Sg n) ∧
      m₀ = (n : ℝ)⁻¹ * Matrix.trace (Sg n * (V n + q₀ • Sg n)⁻¹) ∧
      q₀ = (n : ℝ)⁻¹ * Matrix.trace (A n * (1 + m₀ • A n)⁻¹) ∧
      cx (ridgeQbar (Sg n) (V n) q₀) =
        cx (CFC.sqrt (Sg n))⁻¹ * MExt Bv (A n) 0 * cx (CFC.sqrt (Sg n))⁻¹ ∧
      ‖cx (ridgeQbar (Sg n) (V n) q₀)‖ ≤
        τ₀⁻¹ * Kext (min τ (1 / 2)) τ₀ (min τ (1 / 2) / 2)) ∧
    (WHP μ fun n => {ω | IsUnit (CFC.sqrt (Sg n) * (Z n ω)ᵀ * A n * Z n ω * CFC.sqrt (Sg n) + V n) ∧
      ‖cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω))‖ ≤ (τ₀ * τ)⁻¹}) ∧
    ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω =>
      cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))))
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    SDom μ (U := fun n => {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1})
      (fun n W ω => |(p n : ℝ)⁻¹ * Matrix.trace ((ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))) * W.1)|)
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    SDom μ (U := fun _ => Unit) (fun n _ ω => |(p n : ℝ)⁻¹ * Matrix.trace
      ((ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))) * Sg n)|)
      (fun n _ _ => (n : ℝ)⁻¹)
```

**In Lean.** `AnisotropicLocalLaws.ridge_support` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridge_support {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] [Nonempty p] [Nonempty n]
    {Sg V : Matrix p p ℝ} {A : Matrix n n ℝ} {τ : ℝ}
    (hS : Sg.PosDef) (hV : V.PosDef) (hA : Aᵀ = A)
    (hpos : 2 * τ ≤ lamMin V * ‖cx Sg‖⁻¹ -
      ‖cx A⁻‖ * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2) :
    (∀ x ∈ (detLaw (ridgeB (CFC.sqrt Sg) V) A).support, 2 * τ ≤ x) ∧
      2 * τ ≤ Metric.infDist 0 (detLaw (ridgeB (CFC.sqrt Sg) V) A).support
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** ridge\_regularized\_of\_model assumes the model, positive definite Σ and V and the bound on the inverse of Σ at every size, and ridge positivity at every positive size. It needs no upper bound on the norm of Σ. ridge\_regularized\_uniform treats one size at a time and assumes both covariance bounds and 0 &lt; τ &lt; 1.

### Remark 1.24: Ridge regularization and separable covariance matrices

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
If $V = \varsigma I_p$ with $\varsigma > 0$ and $A$ is positive semidefinite, then $\mathbf Q_{\varsigma I_p}$ is the resolvent at $z=-\varsigma$ of the separable covariance matrix $\Sigma^{1/2}\mathbf Z^{\mathsf T}A\mathbf Z\Sigma^{1/2}$ of the form studied in Yang (2019) and Wang and Qin (2026). For a nonscalar $V$, $\mathbf Q_V$ is not a resolvent of that matrix. We use the additive shift $B_V$ in Theorem 1.23 and evaluate the resolvent of $\mathbf H_V$ at zero.
```

**In Lean.** `AnisotropicLocalLaws.ridge_resolvent` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridge_resolvent {S : Matrix p p ℝ} {A : Matrix n n ℝ} {v : ℝ}
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hv : 0 < v) (Z : Matrix n p ℝ) :
    IsUnit (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) ∧
      ridgeQ S (v • (1 : Matrix p p ℝ)) A Z =
        (S * Zᵀ * A * Z * S - (-v) • (1 : Matrix p p ℝ))⁻¹ ∧
      (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) *
        ridgeQ S (v • (1 : Matrix p p ℝ)) A Z = 1 ∧
      ridgeQ S (v • (1 : Matrix p p ℝ)) A Z *
        (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) = 1
```

**In Lean.** `AnisotropicLocalLaws.ridgeQ_not_resolvent` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridgeQ_not_resolvent {Sh V : Matrix p p ℝ} {A : Matrix n n ℝ} {Z : Matrix n p ℝ}
    (hV : ∀ c : ℝ, V ≠ c • (1 : Matrix p p ℝ)) (hU : IsUnit (Sh * Zᵀ * A * Z * Sh + V)) (z : ℂ) :
    cx (ridgeQ Sh V A Z) ≠ (cx (Sh * Zᵀ * A * Z * Sh) - z • (1 : Matrix p p ℂ))⁻¹
```

**In Lean.** `AnisotropicLocalLaws.ridge_identity` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridge_identity (h : IsRoot Sg Sh) (Z : Matrix n p ℝ) :
    Sh * (ridgeB Sh V + Zᵀ * A * Z) * Sh = Sh * Zᵀ * A * Z * Sh + V
```

**In Lean.** `AnisotropicLocalLaws.ridgeQ_eq` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ridgeQ_eq (h : IsRoot Sg Sh) (Z : Matrix n p ℝ) :
    ridgeQ Sh V A Z = Sh⁻¹ * (ridgeB Sh V + Zᵀ * A * Z)⁻¹ * Sh⁻¹
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 2.1: Global bounds

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For every $z\in\mathbb{C}^+$,
\[\Im h(z)\geq\eta, \qquad |m(z)|\leq\frac{y}{\Im h(z)}\leq\frac{1}{\tau_0\eta}, \qquad |h(z)|\leq C(1+|z|).\]
Moreover, if $\|M(z)\|+\|R(z)\|\leq\vartheta^{-1}$ for some $\vartheta\in(0,1]$, then $\|\Pi(z)\|\leq C\vartheta^{-2}$.
```

**In Lean.** `AnisotropicLocalLaws.global_bounds` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem global_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    z.im ≤ (z - phi A (mdet B A z)).im ∧
      ‖mdet B A z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im ∧
      (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im ≤ 1 / (τ₀ * z.im) ∧
      ‖z - phi A (mdet B A z)‖ ≤ 4 * τ₀⁻¹ ^ 2 * (1 + ‖z‖) ∧
      ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
        ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ ϑ⁻¹ →
        ‖Pimat B A z (mdet B A z)‖ ≤ 4 * τ₀⁻¹ ^ 2 * ϑ⁻¹ ^ 2
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 2.2: Perturbation bounds

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\vartheta\in(0,1]$, and let $z\in\mathbb{C}^+$ satisfy $\|M(z)\|+\|R(z)\|\leq\vartheta^{-1}$. For every $u\in\mathbb{C}$ with $|u-m(z)|\leq\tau_0^2\vartheta^3/4$, we have
\[\|(I_n+uA)^{-1}\|+\bigl\|\bigl(B+(\varphi(u)-z)I_p\bigr)^{-1}\bigr\| \leq\frac{4}{\vartheta}, \qquad |\varphi(u)-\varphi(m(z))|\leq\frac{2}{\tau_0^2\vartheta^2}\,|u-m(z)|.\]
```

**In Lean.** `AnisotropicLocalLaws.perturbation_bounds` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbation_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ : 0 < τ₀)
    (hτ1 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hMR : ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ ϑ⁻¹) {u : ℂ}
    (hu : ‖u - mdet B A z‖ ≤ τ₀ ^ 2 * ϑ ^ 3 / 4) :
    IsUnit (1 + u • cx A) ∧ IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
      ‖Rof A u‖ + ‖Mof B z (phi A u)‖ ≤ 4 / ϑ ∧
      ‖phi A u - phi A (mdet B A z)‖ ≤ 2 / (τ₀ ^ 2 * ϑ ^ 2) * ‖u - mdet B A z‖
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 2.3: Bounds near a regular edge

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $e\in\mathcal{E}$ be regular with parameter $\tau$ in the sense of Definition 1.9(i), and let $h_e$ be its associated parameter. There exists $\tau_{\mathrm{edge}}\in(0,\tau]$, depending only on $\tau$ and $\tau_0$, such that for every $\tau'\in(0,\tau_{\mathrm{edge}}]$ and every $z=E+\mathrm{i}\eta\in\widetilde\Theta^{\mathrm{edge}}_e(\tau,\tau')$,
\[\|M(z)\|+\|R(z)\|\leq C, \qquad |h(z)-h_e|\asymp\sqrt{\kappa+\eta},\]
\[\Im m(z)\asymp\Im h(z)\asymp \begin{cases} \sqrt{\kappa+\eta}, & E\in\operatorname{supp}(F),\\[2pt] \dfrac{\eta}{\sqrt{\kappa+\eta}}, & E\notin\operatorname{supp}(F). \end{cases}\]
Moreover, a real $E$ with $|E-e|\leq\tau_{\mathrm{edge}}$ lies in $\operatorname{supp}(F)$ if and only if it lies on the support side of $e$.
```

**In Lean.** `AnisotropicLocalLaws.regular_edge_bounds` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem regular_edge_bounds (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) :
    (0 < edgeTau τ₀ τ ∧ edgeTau τ₀ τ ≤ τ) ∧
    (∀ τ' : ℝ, 0 < τ' → τ' ≤ edgeTau τ₀ τ → ∀ z ∈ ThetaEdge τ τ' e,
      ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ edgeCM τ₀ τ ∧
      (edgeClo τ₀ τ * √(|z.re - e| + z.im) ≤ ‖z - phi A (mdet B A z) - he‖ ∧
        ‖z - phi A (mdet B A z) - he‖ ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im)) ∧
      (z.re ∈ F.support →
        (edgeClo τ₀ τ * √(|z.re - e| + z.im) ≤ (mdet B A z).im ∧
          (mdet B A z).im ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im)) ∧
        edgeClo τ₀ τ * √(|z.re - e| + z.im) ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im)) ∧
      (z.re ∉ F.support →
        (edgeClo τ₀ τ * (z.im / √(|z.re - e| + z.im)) ≤ (mdet B A z).im ∧
          (mdet B A z).im ≤ edgeCup τ₀ τ * (z.im / √(|z.re - e| + z.im))) ∧
        edgeClo τ₀ τ * (z.im / √(|z.re - e| + z.im)) ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeCup τ₀ τ * (z.im / √(|z.re - e| + z.im)))) ∧
    ∀ E : ℝ, |E - e| ≤ edgeTau τ₀ τ →
      (E ∈ F.support ↔ deriv (deriv (xtilde B A)) he * (E - e) ≤ 0)
```

**In Lean.** `AnisotropicLocalLaws.regular_edge_side` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem regular_edge_side (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) {δ : ℝ}
    (hδ : 0 < δ) {E : ℝ} (hE : |E - e| ≤ edgeTau τ₀ τ) :
    ((∀ t ∈ Ioo e (e + δ), t ∉ F.support) → (E ∈ F.support ↔ E ≤ e)) ∧
      ((∀ t ∈ Ioo (e - δ) e, t ∉ F.support) → (E ∈ F.support ↔ e ≤ E))
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 2.4: Bounds in a regular bulk component and away from the support

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
(i) Let $(l_k,u_k)$ be a bulk component that is regular with parameter $\tau$ in the sense of Definition 1.9(ii). Let $\tau'\in(0,1)$ be sufficiently small so that $\widetilde{\Theta}_k^{\mathrm{bulk}}(\tau, \tau')$ is nonempty. Then, for every $z\in\widetilde\Theta^{\mathrm{bulk}}_k(\tau,\tau')$,
\[\|M(z)\|+\|R(z)\|\leq C, \qquad \Im m(z)\asymp\Im h(z)\asymp1.\]
Here $C$ and the constants implicit in $\asymp$ depend only on $\tau$, $\tau_0$, $\tau'$, and the constant $c_{\tau,\tau'/2}$ of Definition 1.9(ii), that is, $c_{\tau,\tau'}$ with $\tau'/2$ in place of $\tau'$.
(ii) For every $z=E+\mathrm{i}\eta\in\widetilde\Theta^{\mathrm{out}}(\tau,\tau')$ with $\tau'\in(0,1)$,
\[\|M(z)\|+\|R(z)\|\leq C, \qquad \Im m(z)\asymp\Im h(z)\asymp\eta.\]
```

**In Lean.** `AnisotropicLocalLaws.bulk_ext_bounds_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem bulk_ext_bounds_i {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {l u τ τ' τ₀ : ℝ} {c : ℝ → ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ' : 0 < τ') (hτ'1 : τ' < 1)
    (hτ₀ : 0 < τ₀) (hτ₀1 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hreg : RegBulk B A l u τ c) {z : ℂ} (hz : z ∈ ThetaBulk l u τ τ') :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp (omegaB c τ') τ τ₀ ∧
      (omegaB c τ' ≤ (z - phi A (mdet B A z)).im ∧
        (z - phi A (mdet B A z)).im ≤ 4 * (τ₀ ^ 2)⁻¹ * (1 + 2 * τ⁻¹)) ∧
      (imhLow (omegaB c τ') τ τ₀ ≤ (mdet B A z).im ∧
        (mdet B A z).im ≤ 1 / (τ₀ * omegaB c τ'))
```

**In Lean.** `AnisotropicLocalLaws.bulk_ext_bounds_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem bulk_ext_bounds_ii (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {τ τ₀ τ' : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    ∀ z ∈ ThetaOut F τ τ',
      ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ Kext τ τ₀ τ' ∧
      (z.im ≤ (z - phi A (mdet B A z)).im ∧
        (z - phi A (mdet B A z)).im ≤ (τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2 * z.im) ∧
      (τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im ≤ (mdet B A z).im ∧
        (mdet B A z).im ≤ τ₀⁻¹ / τ' ^ 2 * z.im)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 2.5: g-stability

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For each $n$, let $I=I_n\subset\mathbb{R}$, and let
\[\mathcal{S}=\mathcal{S}_n:= \{z=E+\mathrm{i}\eta\in\Theta^{\mathrm{all}}(\tau,n):E\in I\}.\]
For $z=E+\mathrm{i}\eta\in\mathcal{S}$, define the discrete vertical segment above $z$ by
\[\mathcal{L}(z):=\{z\}\cup \bigl\{w\in\mathcal{S}:\Re w=E,\ \Im w\in[\eta,\tau^{-1}] \cap n^{-5}\mathbb{N}\bigr\}.\]
Let $g=g_n:\mathcal{S}\to(0,\infty)$. We say that the scalar system (1.5) is $g$-stable on $\mathcal{S}$ if there exist constants $C_0\geq1$ and $n_0\in\mathbb{N}$, independent of $n$, such that the following holds for every $n\geq n_0$. Let $\mu$ be a probability measure on $\mathbb{R}$, let $u(z) = y\int (x-z)^{-1}\mu(dx)$ be the scaled Stieltjes transform of $\mu$, and let $\delta:\mathcal{S}\to\mathbb{R}$ satisfy
(i) (Boundedness) $\delta(z)\in[n^{-2},(\log n)^{-1}]$ for all $z\in\mathcal{S}$;
(ii) (Monotonicity) $\eta\mapsto\delta(E+\mathrm{i}\eta)$ is nonincreasing for each $E\in I$. If $z\in\mathcal{S}$ satisfies $|\Delta(u(w),w)|\leq\delta(w)$ for all $w\in\mathcal{L}(z)$, then
\[|u(z)-m(z)|\leq\frac{C_0\,\delta(z)}{g(z)+\sqrt{\delta(z)}}. \tag{2.2}\]
```

**In Lean.** `AnisotropicLocalLaws.ResidLe_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ResidLe_def (u z : ℂ) (δ : ℝ) :
    ResidLe B A u z δ ↔ IsUnit (1 + u • cx A) ∧
      IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
      ‖u - ninv n * Matrix.trace ((cx B + (phi A u - z) • 1)⁻¹)‖ ≤ δ
```

**In Lean.** `AnisotropicLocalLaws.GStableAt_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem GStableAt_def (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) (g : ℂ → ℝ) (C0 : ℝ) :
    GStableAt B A τ S N g C0 ↔
      ∀ u : ℂ → ℂ, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u →
        ∀ δ : ℂ → ℝ, ((∀ z ∈ S N, (N : ℝ) ^ (-2 : ℝ) ≤ δ z ∧ δ z ≤ (Real.log N)⁻¹) ∧
            ∀ z ∈ S N, ∀ w ∈ S N, z.re = w.re → z.im ≤ w.im → δ w ≤ δ z) →
          ∀ z ∈ S N, (∀ w ∈ segSet τ S N z, ResidLe B A (u w) w (δ w)) →
            ‖u z - mdet B A z‖ ≤ C0 * δ z / (g z + √(δ z))
```

**In Lean.** `AnisotropicLocalLaws.segSet_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem segSet_def (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) (z : ℂ) :
    segSet τ S N z = {z} ∪ {w | w ∈ S N ∧ w.re = z.re ∧ (z.im ≤ w.im ∧ w.im ≤ τ⁻¹) ∧
      ∃ m : ℕ, w.im = m * (N : ℝ) ^ (-5 : ℝ)}
```

**In Lean.** `AnisotropicLocalLaws.GStable_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem GStable_def (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) (g : ℕ → ℂ → ℝ) :
    GStable p B A τ τA Atoms I g ↔ (∀ n, ∀ z ∈ ThetaStrip τ τA Atoms I n, 0 < g n z) ∧
      ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        GStableAt (B n) (A n) τ (ThetaStrip τ τA Atoms I) n (g n) C0
```

**In Lean.** `AnisotropicLocalLaws.IsStieltjesOf_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem IsStieltjesOf_def (y : ℝ) (u : ℂ → ℂ) :
    IsStieltjesOf y u ↔ ∃ F : Measure ℝ, IsProbabilityMeasure F ∧
      ∀ w : ℂ, 0 < w.im → u w = (y : ℂ) * StieltjesTransform.stieltjes F w
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Proposition 2.6: Stability on the subdomains

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
The following hold, where the constants $C_0$ and $n_0$ in Definition 2.5 depend only on $\tau$ and $\tau_0$, and also on $\tau'$ in (ii) and (iii). In (ii) they depend in addition on the constant $c_{\tau,\tau'/2}$ of Definition 1.9(ii).
(i) (Near a regular edge) Let $e\in\mathcal{E}$ be regular with parameter $\tau$ in the sense of Definition 1.9(i), and let $\tau_{\mathrm{edge}}$ be as in Lemma 2.3. For every $\tau'\in(0,\tau_{\mathrm{edge}}/2]$, the scalar system (1.5) is $g$-stable on $\Theta^{\mathrm{edge}}_e(\tau,\tau',n)$ with $g(z)=\sqrt{\kappa+\eta}$, where $\kappa=|E-e|$.
(ii) (Inside a regular bulk component). Let $(l_k,u_k)$ be a bulk component that is regular with parameter $\tau$ in the sense of Definition 1.9(ii), and let $\tau'\in(0,1)$ be sufficiently small so that $\widetilde{\Theta}_k^{\mathrm{bulk}}(\tau, \tau')$ is nonempty. Then the scalar system is $g$-stable on $\Theta^{\mathrm{bulk}}_k(\tau,\tau',n)$ with $g\equiv1$.
(iii) (Away from the support). For every $\tau'\in(0,1)$, the scalar system is $g$-stable on $\Theta^{\mathrm{out}}(\tau,\tau',n)$ with $g\equiv1$.
```

**In Lean.** `AnisotropicLocalLaws.stability_edge` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem stability_edge {τ τ₀ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ → τ₀ * n ≤ p → (p : ℝ) ≤ τ₀⁻¹ * n →
        ∀ e he τ' : ℝ, IsRegularEdge B A τ e he → 0 < τ' → τ' ≤ edgeTau τ₀ τ →
        ∀ S : ℕ → Set ℂ, SegDomAt τ S n → (∀ w ∈ S n, |w.re - e| ≤ τ') →
          GStableAt B A τ S n (fun z => √(|z.re - e| + z.im)) C0
```

**In Lean.** `AnisotropicLocalLaws.stability_bulk` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem stability_bulk {τ τ₀ τ' c₂ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₂ : 0 < c₂) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ → τ₀ * n ≤ p → (p : ℝ) ≤ τ₀⁻¹ * n →
        ∀ (l r : ℝ) (c : ℝ → ℝ), RegBulk B A l r τ c → c (τ' / 2) = c₂ →
        ∀ S : ℕ → Set ℂ, SegDomAt τ S n → (∀ w ∈ S n, l + τ' ≤ w.re ∧ w.re ≤ r - τ') →
          GStableAt B A τ S n (fun _ => 1) C0
```

**In Lean.** `AnisotropicLocalLaws.stability_out` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem stability_out {τ τ₀ τ' : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ → τ₀ * n ≤ p → (p : ℝ) ≤ τ₀⁻¹ * n →
        ∀ S : ℕ → Set ℂ, SegDomAt τ S n →
          (∀ w ∈ S n, ∀ x ∈ (detLaw B A).support, τ' ≤ |w.re - x|) →
          GStableAt B A τ S n (fun _ => 1) C0
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.1: Truncated matrix

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
(i) For all sufficiently large $n$, $\widetilde{\mathbf Z}$ satisfies (C1), with $\mathcal{K}_4$ replaced by $16\mathcal{K}_4$, and $\max_{i,j}|\widetilde{\mathbf z}_{ij}|\leq3\chi_\varepsilon$ almost surely.
(ii) For any $D_1,D_2>0$, $\mathbb P\bigl(\|\mathbf Z-\widetilde{\mathbf Z}\|>n^{-D_1}\bigr)\leq n^{-D_2}$ for $n\geq n_0$, where $n_0$ is a constant depending only on $\varepsilon,D_1,D_2,\tau_0,\mathcal{K}_4$, and the threshold implicit in (1.1).
```

**In Lean.** `AnisotropicLocalLaws.as_support_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem as_support_i (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) : ∀ᶠ n : ℕ in atTop,
      IidEntries (μ n) n (p n) (truncZ μ Z χ ε n) (16 * C4) ∧
        (∀ ω a b, |truncZ μ Z χ ε n ω a b| ≤ 3 * ((n : ℝ) ^ ε * χ n)) ∧
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * ((n : ℝ) ^ ε * χ n) ∧
        3 * ((n : ℝ) ^ ε * χ n) ≤ (n : ℝ) ^ (-(cχ / 2))
```

**In Lean.** `AnisotropicLocalLaws.as_support_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem as_support_ii (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {K : ℝ} (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n) {D₁ D₂ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) : ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | (n : ℝ) ^ (-D₁) < ‖(Z n ω - truncZ μ Z χ ε n ω).map Complex.ofReal‖} ≤
        (n : ℝ) ^ (-D₂)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Definition 3.2: Truncation assumption

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For an $n\times p$ matrix $\mathbf{Z}$ with i.i.d. entries $\mathbf{z}_{ij}$, we say that it satisfies the truncation assumption with parameters $(\mathcal{K}, \varpi, c_\varpi)$ if $\mathbb E\mathbf z_{ij}=0$, $\mathbb E\mathbf z_{ij}^2=n^{-1}$, $\mathbb E\mathbf z_{ij}^4\leq \mathcal{K} n^{-2}$, and
\[\max_{i,j}|\mathbf z_{ij}|\leq\varpi\quad\text{almost surely}, \qquad n^{-1/2}\leq\varpi\leq n^{-c_\varpi}, \tag{3.2}\]
where $\mathcal{K}>0$ and $c_\varpi>0$ are constants independent of $n$, $\varpi>0$ is deterministic but may depend on $n$.
```

**In Lean.** `AnisotropicLocalLaws.IidAS_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem IidAS_def (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (χ C4 : ℝ) :
    IidAS P n p Z χ C4 ↔ IidEntries P n p Z C4 ∧ ∀ᵐ ω ∂P, ∀ a b, |Z ω a b| ≤ χ
```

**In Lean.** `AnisotropicLocalLaws.IidEntries_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem IidEntries_def (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (C4 : ℝ) :
    IidEntries P n p Z C4 ↔ (∀ a b, Measurable (fun ω => Z ω a b) ∧
        Integrable (fun ω => Z ω a b ^ 4) P ∧ ∫ ω, Z ω a b ∂P = 0 ∧
        ∫ ω, Z ω a b ^ 2 ∂P = (n : ℝ)⁻¹ ∧ ∫ ω, Z ω a b ^ 4 ∂P ≤ C4 / (n : ℝ) ^ 2) ∧
      iIndepFun (fun (q : Fin n × Fin p) ω => Z ω q.1 q.2) P ∧
      ∀ q q' : Fin n × Fin p, IdentDistrib (fun ω => Z ω q.1 q.2) (fun ω => Z ω q'.1 q'.2) P P
```

**In Lean.** `AnisotropicLocalLaws.TruncAt_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem TruncAt_def {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) :
    TruncAt M τ₀ C4 cχ ↔ (M.Bᵀ = M.B ∧ M.Aᵀ = M.A) ∧
      ((1 ≤ n → τ₀ ≤ ‖cx M.A‖) ∧ ‖cx M.A‖ ≤ τ₀⁻¹ ∧ ‖cx M.B‖ ≤ τ₀⁻¹) ∧
      (τ₀ * n ≤ M.p ∧ (M.p : ℝ) ≤ τ₀⁻¹ * n) ∧ 0 ≤ C4 ∧
      (∀ a b, NormalizedEntry M.μ (fun ω => M.Z ω a b) n C4) ∧
      iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ ∧
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) ∧
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ ∧ M.χ ≤ (n : ℝ) ^ (-cχ)) ∧
      ((∀ q q' : Fin n × Fin M.p,
          IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ) ∨
        ∃ (Z₁ Z₂ : M.Ω → Matrix (Fin n) (Fin M.p) ℝ) (i₀ : Fin n) (j₀ : Fin M.p),
          IidAS M.μ n M.p Z₁ M.χ C4 ∧ IidAS M.μ n M.p Z₂ M.χ C4 ∧
            ∀ ω, M.Z ω = interpM (Z₁ ω) (Z₂ ω) i₀ j₀)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** Lean writes C4, χ, cχ for the paper's 𝒦, ϖ, c\_ϖ. IidAS has the i.i.d. entries, their moments and the almost sure bound. TruncAt adds n^(−1/2) ≤ χ ≤ n^(−cχ) and the conditions on A, B and p/n, and also allows the interpolated matrices used to prove Lemma 3.31. Theorems assume cχ &gt; 0 separately.

### Lemma 3.3: Properties of stochastic domination

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\xi$ and $\zeta$ be families of nonnegative random variables.
(i) If $\xi(u,v)\prec\zeta(u,v)$ uniformly in $u\in U$ and $v\in V$, and $|V|\leq n^C$ for a constant $C$, then $\sum_{v\in V}\xi(u,v)\prec\sum_{v\in V}\zeta(u,v)$ uniformly in $u$.
(ii) If $\xi_1(u)\prec\zeta_1(u)$ and $\xi_2(u)\prec\zeta_2(u)$ uniformly in $u$, then $\xi_1(u)\xi_2(u)\prec\zeta_1(u)\zeta_2(u)$ uniformly in $u$.
(iii) If $\psi(u)\geq n^{-C}$ is deterministic, $\mathbb E[\xi(u)^2]\leq n^C$ for all $u$, and $\xi(u)\prec\psi(u)$ uniformly in $u$, then $\mathbb E\xi(u)\prec\psi(u)$ uniformly in $u$.
```

**In Lean.** `AnisotropicLocalLaws.SDom.sum` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SDom.sum {V : ℕ → Type*} [∀ n, Fintype (V n)] {ξ ζ : ∀ n, U n → V n → Ω n → ℝ} (C : ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, (Fintype.card (V n) : ℝ) ≤ (n : ℝ) ^ C)
    (h : SDom μ (U := fun n => U n × V n) (fun n u => ξ n u.1 u.2) (fun n u => ζ n u.1 u.2)) :
    SDom μ (fun n u ω => ∑ v, ξ n u v ω) (fun n u ω => ∑ v, ζ n u v ω)
```

**In Lean.** `AnisotropicLocalLaws.SDom.mul` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SDom.mul (hξ' : ∀ n u ω, 0 ≤ ξ' n u ω) (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (h₁ : SDom μ ξ ζ) (h₂ : SDom μ ξ' ζ') :
    SDom μ (fun n u ω => ξ n u ω * ξ' n u ω) (fun n u ω => ζ n u ω * ζ' n u ω)
```

**In Lean.** `AnisotropicLocalLaws.SDom.expectation` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SDom.expectation {ψ : ∀ n, U n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hξ : ∀ n u ω, 0 ≤ ξ n u ω) (hL2 : ∀ n u, MemLp (ξ n u) 2 (μ n))
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hmom : ∀ᶠ n : ℕ in atTop, ∀ u, ∫ ω, ξ n u ω ^ 2 ∂(μ n) ≤ (n : ℝ) ^ C)
    (h : SDom μ ξ (fun n u _ => ψ n u)) :
    DDom (fun n u => ∫ ω, ξ n u ω ∂(μ n)) ψ
```

**In Lean.** `AnisotropicLocalLaws.DDom_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem DDom_def (a b : ∀ n, U n → ℝ) :
    DDom a b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : U n, a n u ≤ (n : ℝ) ^ ε * b n u
```

**In Lean.** `AnisotropicLocalLaws.sDom_const_iff` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem sDom_const_iff {a b : ∀ n, U n → ℝ} :
    SDom μ (fun n u _ => a n u) (fun n u _ => b n u) ↔ DDom a b
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.4: Moment criterion

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\{\xi(u):u\in U\}$ be random variables with $|U|\leq n^C$ for a constant $C$, and let $\psi\geq0$ be deterministic. If $\mathbb E|\xi(u)|^{2k}\prec\psi^{2k}$ uniformly in $u$ for every $k\in\mathbb N$, then $\max_{u\in U}|\xi(u)|\prec\psi$.
```

**In Lean.** `AnisotropicLocalLaws.moment_criterion_max_eventual` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem moment_criterion_max_eventual {W : ℕ → Type*} [∀ n, Finite (W n)]
    {Y : ∀ n, W n → Ω n → ℂ} {ψ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n) (C : ℝ)
    (hW : ∀ᶠ n : ℕ in atTop, (Nat.card (W n) : ℝ) ≤ (n : ℝ) ^ C)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ u,
      Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (hmom : ∀ k : ℕ, 1 ≤ k →
      DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n)) (fun n _ => ψ n ^ (2 * k))) :
    SDom μ (U := fun _ => Unit) (fun n _ ω => ⨆ u, ‖Y n u ω‖) (fun n _ _ => ψ n)
```

**In Lean.** `AnisotropicLocalLaws.moment_max_empty` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem moment_max_empty {W : Type*} [IsEmpty W] (Y : W → ℂ) :
    (⨆ u, ‖Y u‖) = 0
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.5: Cumulant bounds

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Under the truncation assumption (Definition 3.2), for each fixed $k\geq3$ there is $C_k$, depending only on $k$ and $\mathcal{K}$, such that
\[|\kappa_3(\mathbf{z}_{\mu i})|\leq C_3n^{-3/2}, \qquad |\kappa_k(\mathbf{z}_{\mu i})|\leq C_kn^{-2}\varpi^{\,k-4}\quad(k\geq4).\]
```

**In Lean.** `AnisotropicLocalLaws.EntriesAS.kappa_bound_three` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem EntriesAS.kappa_bound_three (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) :
    ‖kappa 3 (fun ω => Z n ω a b) (μ n)‖ ≤ Ccum C4 3 * (n : ℝ) ^ (-(3 / 2 : ℝ))
```

**In Lean.** `AnisotropicLocalLaws.EntriesAS.kappa_bound_four` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem EntriesAS.kappa_bound_four (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) (k : ℕ) (hk : 4 ≤ k) :
    ‖kappa k (fun ω => Z n ω a b) (μ n)‖ ≤
      Ccum C4 k * ((n : ℝ) ^ (-(2 : ℝ)) * χ n ^ (k - 4))
```

**In Lean.** `AnisotropicLocalLaws.EntriesAS.kappa_eq_cumulant` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem EntriesAS.kappa_eq_cumulant (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) (k : ℕ) :
    kappa k (fun ω => Z n ω a b) (μ n) =
      ((CumulantRecursion.cumulant k (fun ω => Z n ω a b) (μ n) : ℝ) : ℂ)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.6: Norm bound

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Under the truncation assumption (Definition 3.2), the following holds.
(i) For every fixed $\varepsilon>0$, $\|\mathbf Z\|^2\leq(1+\sqrt y)^2+\varepsilon$ with high probability.
(ii) In particular, $\|\mathbf Z\|\leq C:=2+\tau_0^{-1/2}$ with high probability.
```

**In Lean.** `AnisotropicLocalLaws.ModelSeq.norm_Z_general_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelSeq.norm_Z_general_i (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {Ω₁ : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω₁ n)] {μ₁ : ∀ n, Measure (Ω₁ n)} [∀ n, IsProbabilityMeasure (μ₁ n)]
    {Z₁ : ∀ n, Ω₁ n → Matrix (Fin n) (Fin (p n)) ℝ} {χ₁ : ℕ → ℝ} {C₁ c₁ : ℝ}
    (H₁ : ∀ᶠ n : ℕ in atTop,
      IidEntries (μ₁ n) n (p n) (Z₁ n) C₁ ∧ ∀ a b, ∀ᵐ ω ∂(μ₁ n), |Z₁ n ω a b| ≤ χ₁ n)
    (hc : 0 < c₁) (hχ : ∀ᶠ n : ℕ in atTop, χ₁ n ≤ (n : ℝ) ^ (-c₁)) {ε : ℝ} (hε : 0 < ε) :
    (WHP μ₁ fun n => {ω | ‖cx (Z₁ n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + ε}) ∧
      WHP μ₁ fun n => {ω | ‖cx (Z₁ n ω)‖ ≤ 2 + √τ₀⁻¹}
```

**In Lean.** `AnisotropicLocalLaws.ModelSeq.norm_Z_general` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelSeq.norm_Z_general (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {δ : ℝ} (hδ : 0 < δ) :
    (WHP μ fun n => {ω | ‖cx (Z n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + δ}) ∧
      (WHP μ fun n => {ω | ‖cx (Z n ω)‖ ≤ 2 + √τ₀⁻¹}) ∧
      (WHP μ fun n => {ω | ‖cx (truncZ μ Z χ ε n ω)‖ ^ 2 ≤
        (1 + √((p n : ℝ) / n)) ^ 2 + δ}) ∧
      WHP μ fun n => {ω | ‖cx (truncZ μ Z χ ε n ω)‖ ≤ 2 + √τ₀⁻¹}
```

**In Lean.** `AnisotropicLocalLaws.norm_Z_general_sharp` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem norm_Z_general_sharp (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹)
    (H : ∀ᶠ n : ℕ in atTop, IidEntries (μ n) n (p n) (Z n) C4 ∧ ∀ a b, ∀ᵐ ω ∂(μ n), |Z n ω a b| ≤ χ n)
    (hc : 0 < cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ)) {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n =>
      {ω | ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + ε}
```

**In Lean.** `AnisotropicLocalLaws.norm_Z_general_const` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem norm_Z_general_const (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹)
    (H : ∀ᶠ n : ℕ in atTop, IidEntries (μ n) n (p n) (Z n) C4 ∧ ∀ a b, ∀ᵐ ω ∂(μ n), |Z n ω a b| ≤ χ n)
    (hc : 0 < cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ)) :
    WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ 2 + √τ₀⁻¹}
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.7: Cumulant expansion

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\ell\in\mathbb N$ be fixed, let $f\in C^{\ell+1}(\mathbb R)$, and let $\xi$ be a real random variable with $\mathbb{E}\xi=0$ and finite moments up to order $\ell+2$. Then
\[\mathbb{E}[\xi f(\xi)] =\sum_{k=1}^{\ell}\frac{\kappa_{k+1}(\xi)}{k!}\, \mathbb{E}\bigl[f^{(k)}(\xi)\bigr] +\mathcal R_{\ell+1},\]
where, for any $s>0$,
\[|\mathcal R_{\ell+1}|\leq C_\ell\,\mathbb{E}|\xi|^{\ell+2} \sup_{|t|\leq s}|f^{(\ell+1)}(t)| +C_\ell\,\mathbb{E}\bigl[|\xi|^{\ell+2}\mathbf 1(|\xi|>s)\bigr] \sup_{t\in\mathbb R}|f^{(\ell+1)}(t)|,\]
and $C_\ell>0$ is a constant depending only on $\ell$. The expansion holds whenever this bound is finite for some $s>0$, where the second term is understood as zero if $|\xi|\leq s$ almost surely.
```

**In Lean.** `AnisotropicLocalLaws.cumulant_expansion_of_finite` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem cumulant_expansion_of_finite {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s : ℝ} (hs : 0 < s)
    (hfin :
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ ≠ ⊤) :
    Integrable (fun ω => (ξ ω : ℂ) * f (ξ ω)) μ ∧
    (∀ k, k ≤ l → Integrable (fun ω => iteratedDeriv k f (ξ ω)) μ) ∧
    ∃ R : ℂ, (∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) = (∑ k ∈ Finset.Icc 1 l,
        kappa (k + 1) ξ μ / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ) + R ∧
      ENNReal.ofReal ‖R‖ ≤
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ
```

**In Lean.** `AnisotropicLocalLaws.cumulant_expansion_of_finite_real` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem cumulant_expansion_of_finite_real {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) g) {s : ℝ} (hs : 0 < s)
    (hfin :
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) g t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) g t‖ₑ ≠ ⊤) :
    Integrable (fun ω => ξ ω * g (ξ ω)) μ ∧
    (∀ k, k ≤ l → Integrable (fun ω => iteratedDeriv k g (ξ ω)) μ) ∧
    ∃ R : ℝ, (∫ ω, ξ ω * g (ξ ω) ∂μ) = (∑ k ∈ Finset.Icc 1 l,
        (kappa (k + 1) ξ μ).re / (k.factorial : ℝ) * ∫ ω, iteratedDeriv k g (ξ ω) ∂μ) + R ∧
      ENNReal.ofReal |R| ≤
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) g t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) g t‖ₑ
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.8: Ward bounds

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $z\in\mathbb C^+$ and $\mathbf u\in\mathbb R^{\mathcal I}$. Then $\Im\mathbf{J}=\eta\,\mathbf{J}P_1\mathbf{J}^* =\eta\,\mathbf{J}^*P_1\mathbf{J}$ is positive semidefinite, and
\[\sum_{a\in\mathcal I_1}|\mathbf{J}_{\mathbf{u}a}|^2 =\sum_{a\in\mathcal I_1}|\mathbf{J}_{a\mathbf{u}}|^2 =\frac{\Im\mathbf{J}_{\mathbf{u}\mathbf{u}}}{\eta}, \qquad \sum_{a\in\mathcal I}\bigl(|\mathbf{J}_{\mathbf{u}a}|^2 +|\mathbf{J}_{a\mathbf{u}}|^2\bigr) \leq4\|D_0\|^2\|\mathbf u\|^2 +4\|\mathbf W\|^2\frac{\Im\mathbf{J}_{\mathbf{u}\mathbf{u}}}{\eta}.\]
Moreover, $\partial_z\mathbf{J}=\mathbf{J}P_1\mathbf{J}$ and $\|\mathbf{J}\|\leq\|D_0\|+\|\mathbf W\|^2\eta^{-1}$.
```

**In Lean.** `AnisotropicLocalLaws.ward_identity` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ward_identity (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    matrixImaginaryPart (Jmat B A z Z) =
        (z.im : ℂ) • (Jmat B A z Z * P1 * (Jmat B A z Z)ᴴ) ∧
      matrixImaginaryPart (Jmat B A z Z) =
        (z.im : ℂ) • ((Jmat B A z Z)ᴴ * P1 * Jmat B A z Z)
```

**In Lean.** `AnisotropicLocalLaws.imJ_posSemidef` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem imJ_posSemidef (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    (matrixImaginaryPart (Jmat B A z Z)).PosSemidef
```

**In Lean.** `AnisotropicLocalLaws.ward_general` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ward_general (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (u : Idx p n → ℝ) :
    (∑ a : p, ‖(rv u ᵥ* Jmat B A z Z) (lab1 a)‖ ^ 2 =
        (rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im) ∧
      (∑ a : p, ‖(Jmat B A z Z *ᵥ rv u) (lab1 a)‖ ^ 2 =
        (rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im) ∧
      ∑ a : Idx p n, (‖(rv u ᵥ* Jmat B A z Z) a‖ ^ 2 + ‖(Jmat B A z Z *ᵥ rv u) a‖ ^ 2) ≤
        4 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ ^ 2 * vectorEnergy (rv u) +
          4 * ‖Wmat A Z‖ ^ 2 * ((rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im)
```

**In Lean.** `AnisotropicLocalLaws.J_hasDerivAt_z` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem J_hasDerivAt_z (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    HasDerivAt (fun w => Jmat B A w Z) (Jmat B A z Z * P1 * Jmat B A z Z) z
```

**In Lean.** `AnisotropicLocalLaws.norm_J_le` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem norm_J_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ‖Jmat B A z Z‖ ≤ ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ + ‖Wmat A Z‖ ^ 2 / z.im
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.9: Imaginary part of Pi

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
On $\mathcal S$, $\|\Im\Pi\|\leq C\Im m$.
```

**In Lean.** `AnisotropicLocalLaws.DetBounds.im_Pi` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem DetBounds.im_Pi [Nonempty n] (H : DetBounds B A z m K) :
    ‖matrixImaginaryPart (Pimat B A z m)‖ ≤ 40 * K ^ 11 * m.im
```

**In Lean.** `AnisotropicLocalLaws.im_Pi_eq` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem im_Pi_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (h : SolvesDyson B A z m) :
    matrixImaginaryPart (Pimat B A z m) =
      Pimat B A z m * diag3 ((z - phi A m).im : ℂ) (m.im : ℂ) * (Pimat B A z m)ᴴ
```

**In Lean.** `AnisotropicLocalLaws.ModelDet.detBounds` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelDet.detBounds (H : ModelDet p B A z K) (n : ℕ) (u : U n) :
    DetBounds (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)) K
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.10: Monotonicity in eta

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $z=E+\mathrm i\eta\in\mathbb C^+$, $L\geq1$, and $z'=E+\mathrm i\eta/L$. For all $\mathbf u,\mathbf v\in\mathbb R^{\mathcal I}$,
\[|\mathbf J_{\mathbf u\mathbf v}(z')| \leq2\|D_0\|\|\mathbf u\|\|\mathbf v\|+|\mathbf J_{\mathbf u\mathbf v}(z)| +L\sqrt{\Im\mathbf J_{\mathbf u\mathbf u}(z) \,\Im\mathbf J_{\mathbf v\mathbf v}(z)}.\]
```

**In Lean.** `AnisotropicLocalLaws.monotone_eta_explicit` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem monotone_eta_explicit (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {E η L : ℝ}
    (hη : 0 < η) (hL : 1 ≤ L) (u v : Idx p n → ℝ) :
    ‖rv u ⬝ᵥ (Jmat B A ((E : ℂ) + ((η / L : ℝ) : ℂ) * Complex.I) Z *ᵥ rv v)‖ ≤
      2 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ * √(∑ a, u a ^ 2) * √(∑ a, v a ^ 2) +
        ‖rv u ⬝ᵥ (Jmat B A ((E : ℂ) + (η : ℂ) * Complex.I) Z *ᵥ rv v)‖ +
        L * √((rv u ⬝ᵥ (Jmat B A ((E : ℂ) + (η : ℂ) * Complex.I) Z *ᵥ rv u)).im *
          (rv v ⬝ᵥ (Jmat B A ((E : ℂ) + (η : ℂ) * Complex.I) Z *ᵥ rv v)).im)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.11: Ward-type bound

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2), let $z\in\mathcal S$, and suppose that $\mathbf J-\Pi=O_\prec(\phi)$ at $z$ for a deterministic $\phi\geq0$. Then, at $z$,
\[\sum_{a\in\mathcal I}\Bigl(\bigl|(F_1\mathbf JF_2)_{\mathbf ua}\bigr|^2 +\bigl|(F_1\mathbf JF_2)_{a\mathbf u}\bigr|^2\Bigr)\prec n\varrho_\phi^2,\]
uniformly in deterministic $F_1,F_2\in\mathbb C^{\mathcal I\times\mathcal I}$ with $\|F_1\|,\|F_2\|\leq1$ and deterministic unit vectors $\mathbf u\in\mathbb R^{\mathcal I}$.
```

**In Lean.** `AnisotropicLocalLaws.Standing.ward_type` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.ward_type (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × (MBall p n × MBall p n) × Ball p n)
      (fun n u ω => ∑ a : Ix p n,
        (‖(u.2.2.1 ᵥ* (u.2.1.1.1 * Jmat (B n) (A n) (z n u.1) (Z n ω) * u.2.1.2.1)) a‖ ^ 2 +
          ‖((u.2.1.1.1 * Jmat (B n) (A n) (z n u.1) (Z n ω) * u.2.1.2.1) *ᵥ u.2.2.1) a‖ ^ 2))
      (fun n u _ => nrho z im_m φ n u.1)
```

**In Lean.** `AnisotropicLocalLaws.Model.standing` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.standing [∀ n, IsProbabilityMeasure (μ n)] (H : Model μ p B A Z z φ K) :
    Standing μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * K ^ 11)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.12: Product bounds

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Under the assumptions of Lemma 3.11, at $z$,
\[|(F_1\mathbf J_1F_2)_{\mathbf x\mathbf y}|\prec1+\phi, \quad |(F_1\mathbf J_1F_2\mathbf J_2F_3)_{\mathbf x\mathbf y}| \prec n\varrho_\phi^2, \quad |(F_1\mathbf J_1F_2\mathbf J_2F_3\mathbf J_3F_4)_{\mathbf x\mathbf y}| \prec(1+\phi)\,n^2\varrho_\phi^2,\]
uniformly in $\mathbf J_1,\mathbf J_2,\mathbf J_3\in\{\mathbf J,\overline{\mathbf J}\}$, deterministic $F_1,\dots,F_4\in\mathbb C^{\mathcal I\times\mathcal I}$ with $\|F_k\|\leq1$, and deterministic unit vectors $\mathbf x,\mathbf y\in\mathbb R^{\mathcal I}$. Here $\overline{\mathbf J}$ is the entrywise complex conjugate of $\mathbf J$; since $\mathbf J$ is symmetric, $\overline{\mathbf J}=\mathbf J^*$.
```

**In Lean.** `AnisotropicLocalLaws.Standing.product_one_F` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.product_one_F (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := PBOne U p)
      (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 * Jc v.c (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₂.1) *ᵥ
        v.y.1)‖)
      (fun n v _ => 1 + φ n v.u)
```

**In Lean.** `AnisotropicLocalLaws.Model.standing` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.standing [∀ n, IsProbabilityMeasure (μ n)] (H : Model μ p B A Z z φ K) :
    Standing μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * K ^ 11)
```

**In Lean.** `AnisotropicLocalLaws.Standing.product_two_F` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.product_two_F (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := PBTwo U p)
      (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 * Jc v.c₁ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₂.1 *
        Jc v.c₂ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₃.1) *ᵥ v.y.1)‖)
      (fun n v _ => nrho z im_m φ n v.u)
```

**In Lean.** `AnisotropicLocalLaws.Standing.product_three_F` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.product_three_F (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := PBThree U p)
      (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 * Jc v.c₁ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₂.1 *
        Jc v.c₂ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₃.1 *
        Jc v.c₃ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₄.1) *ᵥ v.y.1)‖)
      (fun n v _ => (1 + φ n v.u) * ((n : ℝ) * nrho z im_m φ n v.u))
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.13: Derivative bound

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Under the assumptions of Lemma 3.12, for each fixed $r\in\mathbb N\cup\{0\}$,
\[\text{(i)}\quad\bigl|\partial_{\mu i}^{\,r} (F_1\mathbf JF_2)_{\mathbf x\mathbf y}\bigr|\prec(1+\phi)^{r+1}, \qquad \text{(ii)}\quad\bigl|\partial_{\mu i}^{\,r} (F_1\mathbf JF_2\mathbf JF_3)_{\mathbf x\mathbf y}\bigr| \prec(1+\phi)^{r}\,n\varrho_\phi^2,\]
uniformly in $F_1,F_2,F_3,\mathbf x,\mathbf y$ as in Lemma 3.12, and in $\mu\in\mathcal I_2$ and $i\in\mathcal I_1$.
```

**In Lean.** `AnisotropicLocalLaws.Standing.derivative_bound_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.derivative_bound_i (H : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := fun n => Dx U p n × (MBall p n × MBall p n)) (fun n u ω =>
      ‖iteratedDeriv r (fun t => u.1.2.1.1.1 ⬝ᵥ ((u.2.1.1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.2.1) *ᵥ u.1.2.1.2.1))
        (Z n ω u.1.2.2.1 u.1.2.2.2)‖) (fun n u _ => (1 + φ n u.1.1) ^ (r + 1))
```

**In Lean.** `AnisotropicLocalLaws.Standing.derivative_bound_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.derivative_bound_ii (H : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := fun n => Dx U p n × (MBall p n × MBall p n × MBall p n)) (fun n u ω =>
      ‖iteratedDeriv r (fun t => u.1.2.1.1.1 ⬝ᵥ ((u.2.1.1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.2.1.1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.2.2.1) *ᵥ u.1.2.1.2.1))
        (Z n ω u.1.2.2.1 u.1.2.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1) ^ r * nrho z im_m φ n u.1.1)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.14: Dyson equation for Pi

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For every $z\in\mathbb C^+$, $\Gamma_{\mathrm{o}}[\Pi]=0$, $\Gamma[\Pi]=\Gamma_{\mathrm{d}}[\Pi]=\operatorname{diag}(-q\,I_p,\,m\,I_n,\,0)$, and
\[\Pi=\bigl(L_0-\Gamma[\Pi]\bigr)^{-1}.\]
```

**In Lean.** `AnisotropicLocalLaws.Pi_MDE_all` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Pi_MDE_all (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    let Pz := Pimat B A z (mdet B A z)
    Gamo Pz = 0 ∧ Gam Pz = Gamd Pz ∧ Gam Pz = diag3 (-phi A (mdet B A z)) (mdet B A z) ∧
      IsUnit (L0 B A z - Gam Pz) ∧ Pz = (L0 B A z - Gam Pz)⁻¹
```

**In Lean.** `AnisotropicLocalLaws.Pi_MDE` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Pi_MDE (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {m : ℂ} (h : SolvesDyson B A z m) :
    Gamo (Pimat B A z m) = 0 ∧ Gam (Pimat B A z m) = Gamd (Pimat B A z m) ∧
      Gam (Pimat B A z m) = diag3 (-phi A m) m ∧
      IsUnit (L0 B A z - Gam (Pimat B A z m)) ∧
      Pimat B A z m = (L0 B A z - Gam (Pimat B A z m))⁻¹
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.15: Perturbed Dyson equation

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For every $z\in\mathbb C^+$, the following identities hold.
(i) $\mathbf{J}=\widetilde\Pi-\widetilde\Pi\boldsymbol{\Upsilon}$. In particular,
\[\mathbf{G}=\widetilde M-\widetilde M\boldsymbol{\Upsilon}_{[11]}, \qquad \mathbf{J}_{[22]}=-A\widetilde R +A\widetilde R\boldsymbol{\Upsilon}_{[22]}.\]
(ii) With $\Delta$ the residual (2.1),
\[\begin{aligned} \Delta(m_n,z)&=\frac1n\operatorname{Tr} \bigl(A\widetilde R\boldsymbol{\Upsilon}_{[22]}\bigr) \frac1n\operatorname{Tr}\bigl(\widetilde M\widehat M\bigr) -\frac1n\operatorname{Tr}\bigl(\widetilde M \boldsymbol{\Upsilon}_{[11]}\bigr),\\ \varphi(m_n)-q_n&=\frac1n\operatorname{Tr} \bigl(A\widetilde R\boldsymbol{\Upsilon}_{[22]}\bigr). \end{aligned} \tag{3.10}\]
(iii) $\mathbf{J}-\Pi=-\Pi\boldsymbol{\Upsilon} +(q-q_n)\,\Pi P_1\mathbf{J}+(m_n-m)\,\Pi P_2\mathbf{J}$.
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_i (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Jmat B A z Z = Pitilde B A z Z - Pitilde B A z Z * Ups B A z Z
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_i_11` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_i_11 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk11 (Jmat B A z Z) =
      Mof B z (qn B A z Z) - Mof B z (qn B A z Z) * blk11 (Ups B A z Z)
```

**In Lean.** `AnisotropicLocalLaws.blk11_J_eq_G` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem blk11_J_eq_G (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk11 (Jmat B A z Z) = (cx B + (cx Z)ᵀ * cx A * cx Z - z • 1)⁻¹
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_i_22` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_i_22 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk22 (Jmat B A z Z) =
      -(cx A * Rof A (mn B A z Z)) + cx A * Rof A (mn B A z Z) * blk22 (Ups B A z Z)
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_all` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_all (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    let m := mdet B A z
    let Pz := Pimat B A z m
    let J := Jmat B A z Z
    let Υ := Ups B A z Z
    let mₙ := mn B A z Z
    let qₙ := qn B A z Z
    J = Pitilde B A z Z - Pitilde B A z Z * Υ ∧
      Resid B A mₙ z =
        ninv n * Matrix.trace (cx A * Rof A mₙ * blk22 Υ) *
            (ninv n * Matrix.trace (Mof B z qₙ * Mof B z (phi A mₙ))) -
          ninv n * Matrix.trace (Mof B z qₙ * blk11 Υ) ∧
      phi A mₙ - qₙ = ninv n * Matrix.trace (cx A * Rof A mₙ * blk22 Υ) ∧
      J - Pz = -(Pz * Υ) + (phi A m - qₙ) • (Pz * P1 * J) + (mₙ - m) • (Pz * P2 * J)
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_ii (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Resid B A (mn B A z Z) z =
      ninv n * Matrix.trace (cx A * Rof A (mn B A z Z) * blk22 (Ups B A z Z)) *
          (ninv n * Matrix.trace (Mof B z (qn B A z Z) * Mof B z (phi A (mn B A z Z)))) -
        ninv n * Matrix.trace (Mof B z (qn B A z Z) * blk11 (Ups B A z Z))
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_ii_q` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_ii_q (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    phi A (mn B A z Z) - qn B A z Z =
      ninv n * Matrix.trace (cx A * Rof A (mn B A z Z) * blk22 (Ups B A z Z))
```

**In Lean.** `AnisotropicLocalLaws.perturbed_dyson_iii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem perturbed_dyson_iii (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    {m : ℂ} (h : SolvesDyson B A z m) :
    Jmat B A z Z - Pimat B A z m = -(Pimat B A z m * Ups B A z Z) +
      (phi A m - qn B A z Z) • (Pimat B A z m * P1 * Jmat B A z Z) +
      (mn B A z Z - m) • (Pimat B A z m * P2 * Jmat B A z Z)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Proposition 3.16: Stochastic estimate

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2), and fix $\delta_0\in(0,\min\{\tau,c_\varpi\}/10)$. Let $z\in\mathcal S$, and suppose that $\mathbf J-\Pi=O_\prec(\phi)$ at $z$ for a deterministic $\phi\in[n^{-1},n^{\delta_0}]$. Then, at $z$,
\[\boldsymbol{\Upsilon}=O_\prec(\Phi_\phi), \qquad \Bigl|\frac1n\operatorname{Tr}\bigl(F\boldsymbol{\Upsilon}\bigr)\Bigr| \prec\Phi_\phi^2,\]
uniformly in deterministic $F$ with $\|F\|\leq1$.
```

**In Lean.** `AnisotropicLocalLaws.Model.stochastic_estimate_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.stochastic_estimate_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    ODomMat μ (fun n u ω => Ups (B n) (A n) (z n u) (Z n ω))
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u) ∧
      SDom μ (fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖)
        (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n w.1 ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.stochastic_estimate` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem stochastic_estimate (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ ct / 10)
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    ODomMat μ' (fun n u ω => Ups (B n) (A n) (z n u) (Zt n ω))
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n u) ∧
      SDom μ' (fun n (w : Wx U p n) ω =>
          ‖ninv (Fin n) * Matrix.trace (w.2.1 * Ups (B n) (A n) (z n w.1) (Zt n ω))‖)
        (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n w.1 ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.TruncAS.version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem TruncAS.version (T : TruncAS μ p Z χ C4 cχ) :
    (∀ n, clipZ χ Z n =ᵐ[μ n] Z n) ∧ Entries μ p (clipZ χ Z) χ C4 cχ ∧
      ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
```

**In Lean.** `AnisotropicLocalLaws.Model.averaged_Ups_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.averaged_Ups_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖)
      (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n w.1 ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.gamma_o_bound_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem gamma_o_bound_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : EntriesAS μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    SDom μ' (U := fun n => U n × (Fin n × Ix p n))
      (fun n v ω => ‖(Gamo (Jmat (B n) (A n) (z n v.1) (Zt n ω)) *
        Jmat (B n) (A n) (z n v.1) (Zt n ω)) (lab2 v.2.1) v.2.2‖)
      (fun n v _ => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1)
```

**In Lean.** `AnisotropicLocalLaws.gamma_o_bound` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem gamma_o_bound (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    SDom μ' (U := fun n => U n × (Fin n × Ix p n))
      (fun n v ω => ‖(Gamo (Jmat (B n) (A n) (z n v.1) (Zt n ω)) *
        Jmat (B n) (A n) (z n v.1) (Zt n ω)) (lab2 v.2.1) v.2.2‖)
      (fun n v _ => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1)
```

**In Lean.** `AnisotropicLocalLaws.Gamo_entry_eq` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Gamo_entry_eq (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (ω : Ω n) :
    v.2.1.1 ⬝ᵥ ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
      v.2.2.1) = ninv (Fin n) *
        (v.2.1.1 ⬝ᵥ ((P1 * Jmat (B n) (A n) (z n v.1) (Z n ω) * P2 *
          Jmat (B n) (A n) (z n v.1) (Z n ω) * 1) *ᵥ v.2.2.1) +
        v.2.1.1 ⬝ᵥ ((P2 * Jmat (B n) (A n) (z n v.1) (Z n ω) * P1 *
          Jmat (B n) (A n) (z n v.1) (Z n ω) * 1) *ᵥ v.2.2.1))
```

**In Lean.** `AnisotropicLocalLaws.Standing.product_two` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Standing.product_two (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × (Bool × Bool) × Ball p n × Ball p n × MBall p n)
      (fun n u ω => ‖u.2.2.1.1 ⬝ᵥ ((Jc u.2.1.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) *
        u.2.2.2.2.1 * Jc u.2.1.2 (Jmat (B n) (A n) (z n u.1) (Z n ω))) *ᵥ u.2.2.2.1.1)‖)
      (fun n u _ => nrho z im_m φ n u.1)
```

**In Lean.** `AnisotropicLocalLaws.ninv_nrho` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ninv_nrho (S : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (hn : (0 : ℝ) < n) (u : U n) :
    ‖ninv (Fin n)‖ * nrho z im_m φ n u = rho2 z im_m φ n u
```

**In Lean.** `AnisotropicLocalLaws.QAssAS.Gamo_entry_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAssAS.Gamo_entry_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ‖v.2.1.1 ⬝ᵥ ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun n v _ => rho2 z im_m φ n v.1)
```

**In Lean.** `AnisotropicLocalLaws.QAss.Gamo_entry` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAss.Gamo_entry (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ‖v.2.1.1 ⬝ᵥ ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun n v _ => rho2 z im_m φ n v.1)
```

**In Lean.** `AnisotropicLocalLaws.integral_version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem integral_version {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X' =ᵐ[P] X) (F : α → E) : ∫ ω, F (X' ω) ∂P = ∫ ω, F (X ω) ∂P
```

**In Lean.** `AnisotropicLocalLaws.Gamo_J_row2` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Gamo_J_row2 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (m : n)
    (b : Idx p n) :
    (Gamo (Jmat B A z Z) * Jmat B A z Z) (lab2 m) b =
      ninv n * (Jmat B A z Z * P1 * Jmat B A z Z : Matrix (Idx p n) (Idx p n) ℂ) (lab2 m) b
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** The gamma\_o declarations bound the off-diagonal part of the self-energy, as in the proof. Those ending in \_as assume the entry bound almost surely, as the paper does, the others at every outcome. gamma\_o\_bound\_as holds for every nonnegative φ. QAssAS.Gamo\_entry\_as treats general bilinear forms and needs eventually rho2 ≤ 1.

### Lemma 3.17: Residual bounds

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Under the assumptions of Proposition 3.16, let $\Omega$ be an event on which $\|\mathbf Z\|\leq C$ and $\|\widetilde M\|+\|\widetilde R\|\leq K$ for a constant $K$. Then
\[\mathbf 1(\Omega)\Bigl(|\Delta(m_n,z)|+|\varphi(m_n)-q_n|\Bigr) \prec\Phi_\phi^2.\]
```

**In Lean.** `AnisotropicLocalLaws.residual_bounds_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem residual_bounds_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : EntriesAS μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ ct / 10)
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    (Ξ : ∀ n, U n → Set (Ω' n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Zt n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Zt n ω))‖ ≤ K₁) :
    SDom μ' (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Zt n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Zt n ω)) - qn (B n) (A n) (z n u) (Zt n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n u ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.residual_bounds` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem residual_bounds (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ ct / 10)
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    (Ξ : ∀ n, U n → Set (Ω' n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Zt n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Zt n ω))‖ ≤ K₁) :
    SDom μ' (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Zt n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Zt n ω)) - qn (B n) (A n) (z n u) (Zt n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n u ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.Model.residual_event_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.residual_event_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    {τ c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ c / 10)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (Ξ : ∀ n, U n → Set (Ω n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Z n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Z n ω))‖ ≤ K₁) :
    SDom μ (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.Model.residual_event` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.residual_event (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ c / 10)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (Ξ : ∀ n, U n → Set (Ω n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Z n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Z n ω))‖ ≤ K₁) :
    SDom μ (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** residual\_bounds\_as and Model.residual\_event\_as use EntriesAS. Their counterparts without \_as use Entries. Both versions require the auxiliary resolvent bound at every outcome of each event. Lean omits the paper's event bound on ‖Z‖ and allows φ ≥ 0 in place of φ ≥ 1/n. The domain version takes SubDom and an auxiliary ModelSeq, available from DetSeq.modelSeq. Spectral labels start at N.

### Lemma 3.18: Self-improving estimate

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2) and the conclusion of Proposition 3.16, and let $\phi:\mathcal S\to[n^{-1},n^{-c_1}]$ be deterministic, with $c_1>0$ fixed, such that $\eta\mapsto\phi(E+\mathrm i\eta)$ is nonincreasing. Suppose that $\mathbf J-\Pi=O_\prec(\phi)$ uniformly on $\mathcal S$. Then, uniformly in $z\in\mathcal S$,
\[\Lambda:=|m_n-m|\prec\frac{\Phi_\phi^2}{g+\Phi_\phi}, \qquad \mathbf J-\Pi=O_\prec\bigl(\Phi_\phi\bigr).\]
Here, $g$ depends on the subdomain $\mathcal S$ as in Proposition 2.6: $g(z)=\sqrt{|E-e|+\eta}$ if $\mathcal S=\Theta^{\mathrm{edge}}_e$, and $g\equiv1$ if $\mathcal S=\Theta^{\mathrm{bulk}}_k$ or $\mathcal S=\Theta^{\mathrm{out}}$.
```

**In Lean.** `AnisotropicLocalLaws.self_improving_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem self_improving_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : EntriesAS μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ S n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N S n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt g φ N S
```

**In Lean.** `AnisotropicLocalLaws.self_improving` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem self_improving (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ S n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N S n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt g φ N S
```

**In Lean.** `AnisotropicLocalLaws.Model.congr_version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.congr_version {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}
    (H : Model μ p B A Z z φ K) (hZ : ∀ᶠ n : ℕ in atTop, Z' n =ᵐ[μ n] Z n) :
    Model μ p B A Z' z φ K
```

**In Lean.** `AnisotropicLocalLaws.TruncAS.version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem TruncAS.version (T : TruncAS μ p Z χ C4 cχ) :
    (∀ n, clipZ χ Z n =ᵐ[μ n] Z n) ∧ Entries μ p (clipZ χ Z) χ C4 cχ ∧
      ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** self\_improving\_as uses the almost sure entry bound, self\_improving the bound at every outcome. The auxiliary ModelSeq only fixes the conditions on A, B and p/n, and DetSeq.modelSeq supplies one. The profile is nonnegative, nonincreasing in height and eventually polynomially small. The conclusion also controls q\_n.

### Proposition 3.19: Local laws on a general subdomain

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2) and the regularity assumption of the relevant part of Proposition 2.6. Then, uniformly in $z\in\mathcal S$,
\[\mathbf J-\Pi=O_\prec\bigl(\varpi+\Psi\bigr), \qquad |m_n-m|\prec\frac{\varpi^2}{g+\varpi}+\frac1{n\eta}. \tag{3.13}\]
Moreover, with $\Phi_{\varpi+\Psi}$ as in (3.4),
\[|m_n-m|\prec\frac{\Phi_{\varpi+\Psi}^2}{g+\Phi_{\varpi+\Psi}}. \tag{3.14}\]
```

**In Lean.** `AnisotropicLocalLaws.trunc_bddLaw_ext_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem trunc_bddLaw_ext_uniform {τ₀ C4 cχ τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BddLawsAt M ε D z 1
```

**In Lean.** `AnisotropicLocalLaws.trunc_bddLaw_strip_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem trunc_bddLaw_strip_uniform {τ₀ C4 cχ α τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hα : 0 < α) (hατ : α ≤ τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (e : ℝ) (At : Set ℝ),
        ((edgeStrip α τ τA τ' (fun _ => At) (fun _ => e) n).Nonempty →
          ∃ he, IsRegularEdge M.B M.A τ e he) →
        ∀ z ∈ edgeStrip α τ τA τ' (fun _ => At) (fun _ => e) n,
          BddLawsAt M ε D z (√(|z.re - e| + z.im))
```

**In Lean.** `AnisotropicLocalLaws.trunc_bddLaw_bulk_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem trunc_bddLaw_bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (l r : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l r τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l r, BddLawsAt M ε D z 1
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.20: Local laws near a regular edge

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2). Let $e\in\mathcal E$ be regular with parameter $\tau$, and let $\tau'\in(0,\tau'_0]$. Then, uniformly in $z=E+\mathrm i\eta\in\Theta^{\mathrm{edge}}_e(\tau,\tau',n)$,
\[\mathbf J-\Pi=O_\prec(\varpi+\Psi), \qquad |m_n-m|\prec\Psi_{\mathrm{av}},\]
where, with $\kappa=|E-e|$,
\[\Psi\asymp \begin{cases} \bigl(\frac{\sqrt{\kappa+\eta}}{n\eta}\bigr)^{1/2}+\frac1{n\eta}, & E\in\operatorname{supp}(F),\\[4pt] \bigl(\frac{1}{n\sqrt{\kappa+\eta}}\bigr)^{1/2}+\frac1{n\eta}, & E\notin\operatorname{supp}(F). \end{cases}\]
```

**In Lean.** `AnisotropicLocalLaws.truncated_edge_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem truncated_edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (e he : ℝ), IsRegularEdge M.B M.A τ e he → e ∈ detEdges M.B M.A →
        ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At e,
          TruncLawsAt M ε D z ∧ EdgePsiAt M τ₀ τ e z
```

**In Lean.** `AnisotropicLocalLaws.truncated_edge_large_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem truncated_edge_large_as (H : DeterministicSeq p B A τ₀) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N) {e he : ℕ → ℝ}
    (hR : ∀ n, N ≤ n → IsRegularEdge (B n) (A n) τ (e n) (he n))
    (hE : ∀ n, N ≤ n → e n ∈ detEdges (B n) (A n))
    (E : EntriesAS μ' p Z' χ' C4' c') (hχ' : ∀ᶠ n : ℕ in atTop, χ' n ≤ (n : ℝ) ^ (-c')) :
    ODomMat μ' (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) ω =>
        Jmat (B n) (A n) u.1 (Z' n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ' n + PsiT (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ' (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) ω =>
        ‖mn (B n) (A n) u.1 (Z' n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => PsiAv (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
        (fun n u => infDist u.1.re (detEdges (B n) (A n))) χ' n u) ∧
    (0 < edgeClo τ₀ τ ∧ 0 < edgeCup τ₀ τ ∧
      ∀ n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n),
        √(edgeClo τ₀ τ) * √(edgeX (detLaw (B n) (A n)) (e n) u.1 / ((n : ℝ) * u.1.im)) +
            ((n : ℝ) * u.1.im)⁻¹ ≤
          PsiT (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
            (fun n u => (mdet (B n) (A n) u.1).im) n u ∧
        PsiT (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
            (fun n u => (mdet (B n) (A n) u.1).im) n u ≤
          √(edgeCup τ₀ τ) * √(edgeX (detLaw (B n) (A n)) (e n) u.1 / ((n : ℝ) * u.1.im)) +
            ((n : ℝ) * u.1.im)⁻¹)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.21: Local laws in a regular bulk component

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2). Let $(l_k,u_k)$ be a bulk component that is regular with parameter $\tau$, and let $\tau'\in(0, \tau_{\mathcal{A}}]$. Then, uniformly in $z\in\Theta^{\mathrm{bulk}}_k(\tau,\tau',n)$,
\[\mathbf J-\Pi=O_\prec(\varpi+\Psi), \qquad |m_n-m|\prec\Psi_{\mathrm{av}}, \qquad \Psi\asymp\frac1{\sqrt{n\eta}}.\]
The threshold $n_0(\varepsilon,D)$ in Definition 1.1 and the constant implicit in $\asymp$ depend on $(l_k,u_k)$ only through the constant $c_{\tau,\tau'/2}$ of Definition 1.9(ii).
```

**In Lean.** `AnisotropicLocalLaws.truncated_bulk_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem truncated_bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (l r : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l r τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l r,
          TruncLawsAt M ε D z ∧ BulkPsiAt M τ₀ τ τ' c₀ z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.22: Local laws outside the spectrum

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2), and let $\tau'\in(0,\tau_{\mathcal{A}}]$. No regularity condition is assumed. Then, uniformly in $z\in\Theta^{\mathrm{out}}(\tau,\tau',n)$,
\[\mathbf J-\Pi=O_\prec(\varpi+\Psi), \qquad |m_n-m|\prec\Psi_{\mathrm{av}}, \qquad \Psi\asymp\frac1{\sqrt n}+\frac1{n\eta}.\]
```

**In Lean.** `AnisotropicLocalLaws.truncated_exterior_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem truncated_exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At,
        TruncLawsAt M ε D z ∧ ExteriorPsiAt M τ₀ τ τ' z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.23: Local laws on the common domain

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2) and that all edges $e\in\mathcal E$ and all bulk components $(l_k,u_k)$ are regular with parameter $\tau$. Then, uniformly in $z\in\Theta^{\mathrm{all}}(\tau,n)$,
\[\mathbf J-\Pi=O_\prec(\varpi+\Psi), \qquad |m_n-m|\prec\Psi_{\mathrm{av}}.\]
```

**In Lean.** `AnisotropicLocalLaws.truncated_common_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem truncated_common_uniform {τ₀ C4 cχ τ τA : ℝ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, TruncLawsAt M ε D z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** Lean takes one lower-bound function c for all bulk components. The paper obtains it as the smallest of finitely many constants, one for each component.

### Lemma 3.24: Cancellation identities

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For every deterministic $F\in\mathbb C^{\mathcal I\times\mathcal I}$,
\[\begin{aligned} &\text{(a)}\quad \frac1n\sum_{\mu,i}\partial_{\mu i} \bigl(\mathsf D_{\mu i}\mathbf J\bigr) =-\Gamma[\mathbf J]\mathbf J, \qquad \text{(b)}\quad \frac1n\sum_{\mu,i}\partial_{\mu i}\operatorname{Tr} \bigl(F\mathsf D_{\mu i}\mathbf J\bigr) =-\operatorname{Tr}\bigl(F\Gamma[\mathbf J]\mathbf J\bigr),\\ &\text{(c)}\quad \frac1n\sum_{\mu,i}\partial_{\mu i} \bigl(\mathbf JF\mathsf D_{\mu i}\mathbf J\bigr) =-\mathbf JF\Gamma[\mathbf J]\mathbf J-\mathbf J\Gamma[\mathbf JF] \mathbf J . \end{aligned}\]
```

**In Lean.** `AnisotropicLocalLaws.cancellation_a` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem cancellation_a (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ninv n • ∑ μ : n, ∑ i : p,
        deriv (fun t => Dmat μ i * Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
      -(Gam (Jmat B A z Z) * Jmat B A z Z)
```

**In Lean.** `AnisotropicLocalLaws.cancellation_b` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem cancellation_b (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ninv n * ∑ μ : n, ∑ i : p,
        deriv (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) (Z μ i) =
      -Matrix.trace (F * Gam (Jmat B A z Z) * Jmat B A z Z)
```

**In Lean.** `AnisotropicLocalLaws.cancellation_c` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem cancellation_c (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ninv n • ∑ μ : n, ∑ i : p,
        deriv (fun t => Jmat B A z (replaceRealEntry Z μ i t) * F * Dmat μ i *
          Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
      -(Jmat B A z Z * F * Gam (Jmat B A z Z) * Jmat B A z Z) -
        Jmat B A z Z * Gam (Jmat B A z Z * F) * Jmat B A z Z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.25: From moments to stochastic domination

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\{Y(u):u\in U\}$ be complex random variables with finite moments of all orders, and let $\psi>0$ be deterministic. Suppose that, for each fixed $d\in\mathbb N$, uniformly in $u$,
\[\|Y(u)\|_{2d}^{2d}\prec\sum_{s=1}^{2d}\psi^s\|Y(u)\|_{2d}^{2d-s}+\psi^{2d}.\]
Then $|Y(u)|\prec\psi$ uniformly in $u$.
```

**In Lean.** `AnisotropicLocalLaws.moment_reduction` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem moment_reduction {Y : ∀ n, U n → Ω n → ℂ} {ψ : ∀ n, U n → ℝ} (hψ : ∀ n u, 0 ≤ ψ n u)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (h : ∀ e : ℕ, 1 ≤ e →
      DDom (fun n u => momNorm (μ n) (Y n u) e ^ (2 * e))
        (fun n u => ∑ s ∈ Icc 1 (2 * e), ψ n u ^ s * momNorm (μ n) (Y n u) e ^ (2 * e - s) +
          ψ n u ^ (2 * e))) :
    ODom μ Y (fun n u _ => ψ n u)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.26: Higher-cumulant terms

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $d\in\mathbb N$ and $k\geq2$ be fixed, and let $\psi\geq n^{-C}$ be deterministic. Let $Y$ and $a_{\mu i}$, for $\mu\in\mathcal I_2$ and $i\in\mathcal I_1$, be complex-valued smooth functions of the entries of $\mathbf Z$. Suppose that, for each fixed $r\geq0$, there is a constant $C_r$ such that $|\partial_{\mu i}^{\,r}Y|+|\partial_{\mu i}^{\,r}a_{\mu i}|\leq n^{C_r}$ almost surely for all $\mu,i$. For integers $r,w\geq0$ and $l_1,\dots,l_w\geq1$, let
\[\mathcal W(r;l_1,\dots,l_w):= n^{-3/2}\varpi^{k-2}\sum_{\mu,i} \bigl|\partial_{\mu i}^{\,r}a_{\mu i}\bigr|\prod_{m=1}^w \bigl|\partial_{\mu i}^{\,l_m}Y\bigr|.\]
(i) If $\mathcal W(r;l_1,\dots,l_w)\prec\psi^{w+1}$ whenever $r+l_1+\dots+l_w=k$ and $w\leq2d-1$, then
\[\sum_{\mu,i}\frac{\kappa_{k+1}(\mathbf z_{\mu i})}{k!}\, \mathbb E\Bigl[\partial_{\mu i}^{\,k} \bigl(a_{\mu i}Y^{d-1}\overline Y^{d}\bigr)\Bigr] \prec\sum_{s=1}^{2d}\psi^s\|Y\|_{2d}^{2d-s}.\]
(ii) Suppose that there are deterministic $\alpha,\beta,\gamma_0,\gamma_1,\gamma_2\geq0$ such that, for each fixed $r\geq0$ and $l\geq1$, uniformly in $\mu,i$,
\[\sum_{\mu,i}\bigl|\partial_{\mu i}^{\,r}a_{\mu i}\bigr| \prec(1+\phi)^r\alpha, \qquad \bigl|\partial_{\mu i}^{\,l}Y\bigr|\prec(1+\phi)^{l-1}\beta,\]
\[\sum_{\mu,i}|a_{\mu i}|\,|\partial_{\mu i}Y|\prec\gamma_0, \qquad \sum_{\mu,i}|\partial_{\mu i}a_{\mu i}|\,|\partial_{\mu i}Y| \prec\gamma_1, \qquad \sum_{\mu,i}|a_{\mu i}|\,|\partial_{\mu i}^{\,2}Y|\prec\gamma_2.\]
Let $r+l_1+\dots+l_w=k$. Then $\mathcal W(r;l_1,\dots,l_w)\prec n^{-3/2}\varpi^{k-2}(1+\phi)^{k-w}\beta^w\alpha$. Moreover, if $w\geq k-1$, then $(r,w)$ is $(0,k)$, $(1,k-1)$, or $(0,k-1)$, and, respectively,
\[\mathcal W\prec n^{-3/2}\varpi^{k-2}\beta^{k-1}\gamma_0, \qquad \mathcal W\prec n^{-3/2}\varpi^{k-2}\beta^{k-2}\gamma_1, \qquad \mathcal W\prec n^{-3/2}\varpi^{k-2}\beta^{k-2}\gamma_2 .\]
```

**In Lean.** `AnisotropicLocalLaws.higher_cumulants_i_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem higher_cumulants_i_as {a Y : ∀ n, U n → St n → Ω n → ℝ → ℂ} {t₀ : ∀ n, St n → Ω n → ℝ}
    {Y₀ : ∀ n, U n → Ω n → ℂ}
    (H : SiteDataAS μ c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
      (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) (fun n u ω => ‖Y₀ n u ω‖) C)
    {e k : ℕ} (he : 1 ≤ e) (hY₀ : ∀ n u s ω, Y n u s ω (t₀ n s ω) = Y₀ n u ω)
    (ha : ∀ n u s ω, ContDiff ℝ k (a n u s ω)) (hY : ∀ n u s ω, ContDiff ℝ k (Y n u s ω))
    (hdA : ∀ᶠ n : ℕ in atTop, ∀ u s, ∀ᵐ ω ∂(μ n), ∀ r ≤ k,
      ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    (hdY : ∀ᶠ n : ℕ in atTop, ∀ u s, ∀ᵐ ω ∂(μ n), ∀ l ≤ k,
      ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    {kap : ∀ n, St n → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck) (hkap : ∀ n u s, |kap n s| ≤ Ck * c n u)
    {ψ : ∀ n, U n → ℝ} (hψ0 : ∀ n u, 0 ≤ ψ n u)
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hW : ∀ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
      SDom μ (famW he c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
        (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) κ)
        (fun n u _ => ψ n u ^ ((act κ).card + 1))) :
    DDom (fun n u => ‖∑ s, ((kap n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
        (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) * (starRingEnd ℂ (Y n u s ω t)) ^ e)
        (t₀ n s ω) ∂(μ n)‖)
      (fun n u => ∑ j ∈ Icc 1 (2 * e),
        ψ n u ^ j * momR (μ n) (fun ω => ‖Y₀ n u ω‖) e ^ (2 * e - j))
```

**In Lean.** `AnisotropicLocalLaws.higher_cumulants_ii_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem higher_cumulants_ii_as (H : SiteDataAS μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u *
      ((1 + φ n u) ^ (k - (act κ).card) * β n u ^ (act κ).card * α n u))
```

**In Lean.** `AnisotropicLocalLaws.higher_cumulants_ii_cases_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem higher_cumulants_ii_cases_as (H : SiteDataAS μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) (hk : 2 ≤ k)
    {κ : Fin (2 * e) → ℕ} (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k)
    (hw : k - 1 ≤ (act κ).card) :
    (ordA he κ = 0 ∧ (act κ).card = k ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 1) * γ₀ n u))) ∨
    (ordA he κ = 1 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₁ n u))) ∨
    (ordA he κ = 0 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₂ n u)))
```

**In Lean.** `AnisotropicLocalLaws.SiteDataAS_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SiteDataAS_def (c : ∀ n, U n → ℝ) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (Yabs : ∀ n, U n → Ω n → ℝ) (C : ℝ) :
    SiteDataAS μ c dA dY Yabs C ↔ 0 ≤ C ∧ (∀ n u, 0 ≤ c n u ∧ c n u ≤ 1) ∧
      (∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ n u s r, (∀ ω, 0 ≤ dA n u s r ω) ∧ AEStronglyMeasurable (dA n u s r) (μ n)) ∧
      (∀ n u s l, (∀ ω, 0 ≤ dY n u s l ω) ∧ AEStronglyMeasurable (dY n u s l) (μ n)) ∧
      (∀ n u, (∀ ω, 0 ≤ Yabs n u ω) ∧ AEStronglyMeasurable (Yabs n u) (μ n)) ∧
      (∀ n u s ω, dY n u s 0 ω = Yabs n u ω) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u, ∀ᵐ ω ∂(μ n), Yabs n u ω ≤ (n : ℝ) ^ C
```

**In Lean.** `AnisotropicLocalLaws.higher_cumulants_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem higher_cumulants_i {a Y : ∀ n, U n → St n → Ω n → ℝ → ℂ} {t₀ : ∀ n, St n → Ω n → ℝ}
    {Y₀ : ∀ n, U n → Ω n → ℂ}
    (H : SiteData μ c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
      (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) (fun n u ω => ‖Y₀ n u ω‖) C)
    {e k : ℕ} (he : 1 ≤ e) (hY₀ : ∀ n u s ω, Y n u s ω (t₀ n s ω) = Y₀ n u ω)
    (ha : ∀ n u s ω, ContDiff ℝ k (a n u s ω)) (hY : ∀ n u s ω, ContDiff ℝ k (Y n u s ω))
    (hdA : ∀ᶠ n : ℕ in atTop, ∀ u s ω, ∀ r ≤ k,
      ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    (hdY : ∀ᶠ n : ℕ in atTop, ∀ u s ω, ∀ l ≤ k,
      ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    {kap : ∀ n, St n → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck) (hkap : ∀ n u s, |kap n s| ≤ Ck * c n u)
    {ψ : ∀ n, U n → ℝ} (hψ0 : ∀ n u, 0 ≤ ψ n u)
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hW : ∀ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
      SDom μ (famW he c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
        (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) κ)
        (fun n u _ => ψ n u ^ ((act κ).card + 1))) :
    DDom (fun n u => ‖∑ s, ((kap n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
        (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) * (starRingEnd ℂ (Y n u s ω t)) ^ e)
        (t₀ n s ω) ∂(μ n)‖)
      (fun n u => ∑ j ∈ Icc 1 (2 * e),
        ψ n u ^ j * momR (μ n) (fun ω => ‖Y₀ n u ω‖) e ^ (2 * e - j))
```

**In Lean.** `AnisotropicLocalLaws.higher_cumulants_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem higher_cumulants_ii (H : SiteData μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u *
      ((1 + φ n u) ^ (k - (act κ).card) * β n u ^ (act κ).card * α n u))
```

**In Lean.** `AnisotropicLocalLaws.SiteBounds_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SiteBounds_def (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ) :
    SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂ ↔
      ((∀ n u, 0 ≤ φ n u) ∧ (∀ n u, 0 ≤ α n u) ∧ ∀ n u, 0 ≤ β n u) ∧
      (∀ r, SDom μ (fun n u ω => ∑ s, dA n u s r ω) (fun n u _ => (1 + φ n u) ^ r * α n u)) ∧
      (∀ l, 1 ≤ l → SDom μ (U := fun n => U n × St n) (fun n u ω => dY n u.1 u.2 l ω)
        (fun n u _ => (1 + φ n u.1) ^ (l - 1) * β n u.1)) ∧
      SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 1 ω) (fun n u _ => γ₀ n u) ∧
      SDom μ (fun n u ω => ∑ s, dA n u s 1 ω * dY n u s 1 ω) (fun n u _ => γ₁ n u) ∧
      SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 2 ω) (fun n u _ => γ₂ n u)
```

**In Lean.** `AnisotropicLocalLaws.higher_cumulants_ii_cases` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem higher_cumulants_ii_cases (H : SiteData μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) (hk : 2 ≤ k)
    {κ : Fin (2 * e) → ℕ} (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k)
    (hw : k - 1 ≤ (act κ).card) :
    (ordA he κ = 0 ∧ (act κ).card = k ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 1) * γ₀ n u))) ∨
    (ordA he κ = 1 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₁ n u))) ∨
    (ordA he κ = 0 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₂ n u)))
```

**In Lean.** `AnisotropicLocalLaws.act_cases` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem act_cases {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) (hw : k - 1 ≤ (act κ).card) (hk : 2 ≤ k) :
    (ordA he κ = 0 ∧ (act κ).card = k ∧ ∀ i ∈ act κ, κ i = 1) ∨
    (ordA he κ = 1 ∧ (act κ).card = k - 1 ∧ ∀ i ∈ act κ, κ i = 1) ∨
    (ordA he κ = 0 ∧ (act κ).card = k - 1 ∧
      ∃ i₀ ∈ act κ, κ i₀ = 2 ∧ ∀ i ∈ act κ, i ≠ i₀ → κ i = 1)
```

**In Lean.** `AnisotropicLocalLaws.famW_keep_one` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem famW_keep_one (H : SiteData μ c dA dY Yabs C) (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂)
    {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) {i₀ : Fin (2 * e)} (hi₀ : i₀ ∈ act κ)
    (h1 : ∀ i ∈ act κ, i ≠ i₀ → κ i = 1) {G : ∀ n, U n → ℝ}
    (hG : SDom μ (fun n u ω => ∑ s, dA n u s (ordA he κ) ω * dY n u s (κ i₀) ω)
      (fun n u _ => G n u)) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ ((act κ).card - 1) * G n u))
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** The theorems ending in \_as match the paper; the others assume the polynomial bounds at every outcome. Lean takes a weight c(n,u) in \[0,1\] common to all sites and real coefficients with \|kap(n,s)\| ≤ Ck c(n,u); the paper takes entry cumulants. C is common to all labels and bounds the site count, in (i) also the derivatives through order k, in (ii) the undifferentiated factor. The paper has φ ≥ 0.

### Lemma 3.27: Derivative bound for Upsilon^o

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
For each fixed $r\in\mathbb N$, $|\partial_{\mu i}^{\,r}\boldsymbol\Upsilon^\circ_{\mathbf u\mathbf v}|\prec(1+\phi)^{r+2}$, uniformly in $\mu,i$.
```

**In Lean.** `AnisotropicLocalLaws.QAssAS.Upsilon_derivative_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAssAS.Upsilon_derivative_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ) :
    SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (yU B A z Z n u.1 u.2 ω)
      (Z n ω u.2.1 u.2.2)‖) (fun n u _ => (1 + φ n u.1.1) ^ (r + 2))
```

**In Lean.** `AnisotropicLocalLaws.QAss.Upsilon_derivative` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAss.Upsilon_derivative (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ) :
    SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (yU B A z Z n u.1 u.2 ω)
      (Z n ω u.2.1 u.2.2)‖) (fun n u _ => (1 + φ n u.1.1) ^ (r + 2))
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** QAssAS.Upsilon\_derivative\_as uses almost sure entry bounds and QAss.Upsilon\_derivative uses pointwise bounds. ModelDet.qAss\_as in the next row supplies QAssAS from ModelDet, EntriesAS and the scale and comparison hypotheses of Proposition 3.16 on the chosen labels, with a reduced support exponent. The bound is uniform over spectral labels, sites and complex unit-ball vectors.

### Lemma 3.28: (no printed title) The three terms of the moment expansion

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
(i) $\mathbb E\bigl[(\Gamma[\mathbf J]\mathbf J)_{\mathbf u\mathbf v} (\boldsymbol\Upsilon^\circ_{\mathbf u\mathbf v})^{d-1} (\overline{\boldsymbol\Upsilon^\circ_{\mathbf u\mathbf v}})^{d}\bigr] +\mathcal X_1 \prec\Phi^2\mathcal M^{2d-2}$.
(ii) For each fixed $k\geq2$, $\mathcal X_k\prec\sum_{s=1}^{2d}\Phi^s\mathcal M^{2d-s}$.
(iii) For each fixed $D>0$, there is $\ell=\ell(D,d, c_{\varpi})$ such that $\mathcal R^{\mu i}_{\ell+1}=O(n^{-D})$, uniformly in $\mu,i$.
```

**In Lean.** `AnisotropicLocalLaws.QAssAS.aniso_terms_i_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAssAS.aniso_terms_i_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n (v : Ux U p n) => ‖anFirst μ B A z Z e n v + anX μ B A z Z e 1 n v‖)
      (fun n v => PhiT z im_m φ χ n v.1 ^ 2 *
        momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - 2))
```

**In Lean.** `AnisotropicLocalLaws.QAss.aniso_terms_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAss.aniso_terms_i (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n (v : Ux U p n) => ‖anFirst μ B A z Z e n v + anX μ B A z Z e 1 n v‖)
      (fun n v => PhiT z im_m φ χ n v.1 ^ 2 *
        momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - 2))
```

**In Lean.** `AnisotropicLocalLaws.ModelDet.qAss_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelDet.qAss_as (D : ModelDet p B A z K) (E : EntriesAS μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hδc : 2 * δ₀ < cχ) (hφ0 : ∀ n u, 0 ≤ φ n u) (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    QAssAS μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * (K + 5) ^ 11) χ C4 (cχ - 2 * δ₀)
      (4 * (K + 5))
```

**In Lean.** `AnisotropicLocalLaws.ModelDet.qAss` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelDet.qAss (D : ModelDet p B A z K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hδc : 2 * δ₀ < cχ) (hφ0 : ∀ n u, 0 ≤ φ n u) (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    QAss μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * (K + 5) ^ 11) χ C4 (cχ - 2 * δ₀)
      (4 * (K + 5))
```

**In Lean.** `AnisotropicLocalLaws.integral_version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem integral_version {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X' =ᵐ[P] X) (F : α → E) : ∫ ω, F (X' ω) ∂P = ∫ ω, F (X ω) ∂P
```

**In Lean.** `AnisotropicLocalLaws.QAssAS.aniso_terms_ii_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAssAS.aniso_terms_ii_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {e : ℕ} (he : 1 ≤ e)
    {k : ℕ} (hk : 2 ≤ k) :
    DDom (fun n (v : Ux U p n) => ‖anX μ B A z Z e k n v‖)
      (fun n v => ∑ j ∈ Icc 1 (2 * e),
        PhiT z im_m φ χ n v.1 ^ j * momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - j))
```

**In Lean.** `AnisotropicLocalLaws.QAss.aniso_terms_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAss.aniso_terms_ii (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {e : ℕ} (he : 1 ≤ e)
    {k : ℕ} (hk : 2 ≤ k) :
    DDom (fun n (v : Ux U p n) => ‖anX μ B A z Z e k n v‖)
      (fun n v => ∑ j ∈ Icc 1 (2 * e),
        PhiT z im_m φ χ n v.1 ^ j * momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - j))
```

**In Lean.** `AnisotropicLocalLaws.ModelDet.aniso_terms_iii_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelDet.aniso_terms_iii_as (D : ModelDet p B A z K) (E : EntriesAS μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hδc : 4 * δ₀ ≤ cχ) (hφ0 : ∀ n u, 0 ≤ φ n u) (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    {e : ℕ} (he : 1 ≤ e) {d : ℝ} (hd : 0 < d) {l : ℕ} (hl : cumulantOrder d (cχ / 2) e ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n,
      (∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-d)) ∧
        ∀ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-d)
```

**In Lean.** `AnisotropicLocalLaws.cumulantOrder_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem cumulantOrder_def (D c : ℝ) (e : ℕ) :
    cumulantOrder D c e = ⌊4 * (((12 + 26 * (2 * e - 1) : ℕ) : ℝ) + D + 4) / c + 1⌋₊ + 1
```

**In Lean.** `AnisotropicLocalLaws.QAssAS.aniso_terms_iii_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAssAS.aniso_terms_iii_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {e : ℕ} (he : 1 ≤ e) {D : ℝ} (hD : 0 < D) {l : ℕ} (hl : cumulantOrder D cχ e ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n,
      (∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D)) ∧
        ∀ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.QAss.aniso_terms_iii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem QAss.aniso_terms_iii (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {e : ℕ} (he : 1 ≤ e)
    {D : ℝ} (hD : 0 < D) {l : ℕ} (hl : cumulantOrder D cχ e ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n,
      (∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D)) ∧
        ∀ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.ModelDet.aniso_terms_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelDet.aniso_terms_as (D : ModelDet p B A z K) (E : EntriesAS μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀)
    (hδm : δ₀ < min τ cχ / 10) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n (v : Ux U p n) => ‖anFirst μ B A z Z e n v + anX μ B A z Z e 1 n v‖)
        (fun n v => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1 ^ 2 *
          momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - 2)) ∧
      (∀ k : ℕ, 2 ≤ k → DDom (fun n (v : Ux U p n) => ‖anX μ B A z Z e k n v‖)
        (fun n v => ∑ j ∈ Icc 1 (2 * e),
          PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1 ^ j *
            momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - j))) ∧
      ∀ d : ℝ, 0 < d → ∀ l : ℕ, cumulantOrder d (cχ / 2) e ≤ l →
        ∀ᶠ n : ℕ in atTop, ∀ (v : Ux U p n) s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-d)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** Lean writes e for the paper's d and χ for ϖ. ModelDet.aniso\_terms\_as states (i)–(iii) under the hypotheses of Proposition 3.16. In (iii) every ℓ ≥ cumulantOrder D (cχ/2) e works, so the order depends only on D, e and cχ. The bounds hold for large n, where how large may depend on the family. M is the normalized moment of order 2e ≥ 2. The other claims give the parts separately.

### Lemma 3.29: Bounds on Q

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Uniformly in deterministic unit vectors $\mathbf x,\mathbf y$ and in $\mu,i$, we have
(i) for each fixed $l\geq0$, $|\partial_{\mu i}^{\,l}\mathbf Q_{\mathbf x\mathbf y}|\prec(1+\phi)^{l+1}\varrho^2$; (ii) $|\mathbf Q_{\mathbf x\mathbf y}|\prec\Xi_\phi :=(1+\phi)^4(\varpi+\varrho)^3$.
```

**In Lean.** `AnisotropicLocalLaws.Q_bounds_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Q_bounds_i (H : Standing μ p B A Z z PiD im_m φ K) {KL : ℝ} (hKL : 1 ≤ KL)
    (hL : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1) (l : ℕ) :
    SDom μ (derQ B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ (l + 1) * rho2 z im_m φ n u.1.1)
```

**In Lean.** `AnisotropicLocalLaws.Model.Q_bounds_i` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.Q_bounds_i (H : Model μ p B A Z z φ K)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1) (l : ℕ) :
    SDom μ (derQ B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ (l + 1) *
        rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u.1.1)
```

**In Lean.** `AnisotropicLocalLaws.Model.Q_bounds_ii_as` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.Q_bounds_ii_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in Filter.atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => (1 + φ n v.1) ^ 4 *
        (χ n + √(rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1)) ^ 3)
```

**In Lean.** `AnisotropicLocalLaws.Model.Q_bounds_ii` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.Q_bounds_ii (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in Filter.atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => (1 + φ n v.1) ^ 4 *
        (χ n + √(rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1)) ^ 3)
```

**In Lean.** `AnisotropicLocalLaws.TruncAS.version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem TruncAS.version (T : TruncAS μ p Z χ C4 cχ) :
    (∀ n, clipZ χ Z n =ᵐ[μ n] Z n) ∧ Entries μ p (clipZ χ Z) χ C4 cχ ∧
      ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
```

**In Lean.** `AnisotropicLocalLaws.Model.congr_version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Model.congr_version {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}
    (H : Model μ p B A Z z φ K) (hZ : ∀ᶠ n : ℕ in atTop, Z' n =ᵐ[μ n] Z n) :
    Model μ p B A Z' z φ K
```

**In Lean.** `AnisotropicLocalLaws.SDom.of_version` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem SDom.of_version {U : ℕ → Type*} (hZ : ∀ᶠ n : ℕ in atTop, Z' n =ᵐ[μ n] Z n)
    (F G : ∀ n, U n → Matrix (Fin n) (Fin (p n)) ℝ → ℝ)
    (h : SDom μ (fun n u ω => F n u (Z' n ω)) (fun n u ω => G n u (Z' n ω))) :
    SDom μ (fun n u ω => F n u (Z n ω)) (fun n u ω => G n u (Z n ω))
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** Part (i) needs eventually rho2 ≤ 1 and no entry bound. In (ii) Model.Q\_bounds\_ii\_as uses the almost sure entry bound and Model.Q\_bounds\_ii the bound at every outcome. Both need eventually rho2 ≤ 1, (1 + φ)χ ≤ n^(-c) for some c &gt; 0 and η ≥ 1/n. The other declarations construct or transfer versions.

### Lemma 3.30: Moment matching

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
There is a constant $C_{\mathrm m}\geq1$, depending only on $\mathcal{K}$, with the following property. Let $\mathbf Z$ satisfy the truncation assumption with parameters $(\mathcal{K},\varpi,c_\varpi)$. Then there is a random matrix $\check{\mathbf Z}^{(\mathrm m)}=(\check{\mathbf z}^{(\mathrm m)}_{ij})$ with i.i.d. entries such that, for all $i,j$,
\[\mathbb E\bigl(\check{\mathbf z}^{(\mathrm m)}_{ij}\bigr)^k =\mathbb E\mathbf z_{ij}^k, \quad k=1,2,3,4, \qquad |\check{\mathbf z}^{(\mathrm m)}_{ij}| \leq C_{\mathrm m}n^{-1/2}\ \text{almost surely}.\]
```

**In Lean.** `AnisotropicLocalLaws.moment_matching` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem moment_matching {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C4 : ℝ}
    (H : IidEntries P n p Z (16 * C4)) :
    ∃ (Q : Measure (Fin n × Fin p → ℝ)) (Y : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ),
      IsProbabilityMeasure Q ∧ (∀ a b, Measurable fun w => Y w a b) ∧
      iIndepFun (fun (q : Fin n × Fin p) w => Y w q.1 q.2) Q ∧
      (∀ q q' : Fin n × Fin p,
        IdentDistrib (fun w => Y w q.1 q.2) (fun w => Y w q'.1 q'.2) Q Q) ∧
      (∀ a b, ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∫ w, Y w a b ^ k ∂Q = ∫ ω, Z ω a b ^ k ∂P) ∧
      ∀ w a b, |Y w a b| ≤ 8 * √C4 * (n : ℝ) ^ (-(1 / 2) : ℝ)
```

**In Lean.** `AnisotropicLocalLaws.IidEntries.moment_matching_gen` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem IidEntries.moment_matching_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C : ℝ}
    (H : IidEntries P n p Z C) :
    ∃ (Q : Measure (Fin n × Fin p → ℝ)) (Y : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ),
      IsProbabilityMeasure Q ∧ (∀ a b, Measurable fun w => Y w a b) ∧
      iIndepFun (fun (q : Fin n × Fin p) w => Y w q.1 q.2) Q ∧
      (∀ q q' : Fin n × Fin p,
        IdentDistrib (fun w => Y w q.1 q.2) (fun w => Y w q'.1 q'.2) Q Q) ∧
      (∀ a b, ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∫ w, Y w a b ^ k ∂Q = ∫ ω, Z ω a b ^ k ∂P) ∧
      ∀ w a b, |Y w a b| ≤ 2 * √C * (n : ℝ) ^ (-(1 / 2) : ℝ)
```

**In Lean.** `AnisotropicLocalLaws.NormalizedEntry.exists_partner` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem NormalizedEntry.exists_partner (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) :
    ∃ ν, IsPartner (P.map ξ) ν (2 * √(C4 / n))
```

**In Lean.** `AnisotropicLocalLaws.normalized_four_moment_partner` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem normalized_four_moment_partner
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → ℝ) (hh : AEStronglyMeasurable h μ)
    (hfour : Integrable (fun ω => h ω^4) μ)
    (n C : ℝ) (hn : 0 < n)
    (hmean : ∫ ω, h ω ∂μ = 0) (hvar : ∫ ω, h ω^2 ∂μ = 1/n)
    (hbound : (∫ ω, h ω^4 ∂μ) ≤ C/n^2) :
    ∃ p : PMF (Fin 3), ∃ Z : Fin 3 → ℝ,
      Measurable Z ∧ (∀ i, |Z i| ≤ 2*Real.sqrt (C/n)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∫ i, Z i^j ∂p.toMeasure) = ∫ ω, h ω^j ∂μ
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 3.31: Green function comparison

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $z=z_n\in\mathcal S$ be deterministic, and fix $\ell\in\mathbb N$. Let $\mathsf J=\mathsf J(z)\geq0$ and $\mathsf K=\mathsf K(z)\geq0$ be deterministic with $\mathsf J+\mathsf K\prec1$, $\check{\mathbf J}^{(\mathrm m)}-\Pi=O_\prec(\mathsf J)$, and $|\check m^{(\mathrm m)}_n-m|\prec\mathsf K$ at $z$. Then
\[\mathbb E|m_n-m|^{2\ell} \prec\mathbb E|\check m^{(\mathrm m)}_n-m|^{2\ell} +\bigl(\varrho_{\mathsf J}^2+\mathsf J^2+\mathsf K\bigr)^{2\ell}, \tag{3.41}\]
where $\varrho_{\mathsf J}$ is defined in (3.4). If the hypotheses hold uniformly in $z\in\mathcal S$, then so does (3.41).
```

**In Lean.** `AnisotropicLocalLaws.norm_interp_le` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem norm_interp_le (Z₁ Z₂ : Matrix (Fin n) (Fin p) ℝ) (i₀ : Fin n) (j₀ : Fin p) :
    ‖(interpM Z₁ Z₂ i₀ j₀).map Complex.ofReal‖ ≤
      2 * ‖Z₁.map Complex.ofReal‖ + 2 * ‖Z₂.map Complex.ofReal‖
```

**In Lean.** `AnisotropicLocalLaws.interpM_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem interpM_def {n p : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin p) ℝ) (i₀ : Fin n) (j₀ : Fin p)
    (a : Fin n) (b : Fin p) :
    interpM Z₁ Z₂ i₀ j₀ a b = if a < i₀ ∨ (a = i₀ ∧ b < j₀) then Z₁ a b else Z₂ a b
```

**In Lean.** `AnisotropicLocalLaws.comparison_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem comparison_uniform {τ₀ C4 cχ Cm τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hc₀ : 0 < c₀) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK →
      (∀ At : Set ℝ, T.S ⊆ ThetaExtM M τ τA τ' At →
        ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z) ∧
      (∀ x : ℝ, (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
        T.S ⊆ ThetaEdgeM n τ τA τ' At x → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z) ∧
      (∀ (l u : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, T.S ⊆ ThetaBulkM n τ τA τ' At l u →
        ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z)
```

**In Lean.** `AnisotropicLocalLaws.comparison_uniform_ext` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem comparison_uniform_ext {τ₀ C4 cχ Cm τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK → ∀ At : Set ℝ,
      T.S ⊆ ThetaExtM M τ τA τ' At → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z
```

**In Lean.** `AnisotropicLocalLaws.comparison_uniform_bulk` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem comparison_uniform_bulk {τ₀ C4 cχ Cm τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
      T.S ⊆ ThetaBulkM n τ τA τ' At l u → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Proposition 3.32: Averaged law without varpi

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the truncation assumption (Definition 3.2) and the regularity assumption of the relevant part of Proposition 2.6. Then, uniformly in $z\in\mathcal S$,
\[|m_n-m|\prec\frac{\Psi^2}{g+\Psi}. \tag{3.43}\]
In particular, uniformly in $z\in\mathcal S$,
\[|m_n-m|\prec\frac1{n\eta}. \tag{3.44}\]
If all edges $e\in\mathcal E$ and all bulk components $(l_k,u_k)$ are regular with parameter $\tau$, then (3.44) holds uniformly in $z\in\Theta^{\mathrm{all}}(\tau,n)$.
```

**In Lean.** `AnisotropicLocalLaws.full_spectrum_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem full_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA) {ε D : ℝ}
    (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.edge_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.bulk_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
        ∀ z ∈ ThetaBulkM n τ τA τ' At l u, BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.exterior_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BothLaws M ε D z
```

**In Lean.** `AnisotropicLocalLaws.comparison_general_uniform_edge` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem comparison_general_uniform_edge {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        ComparisonLawAt M ε D (max 1 (2 * √C4)) (√(|z.re - x| + z.im)) z
```

**In Lean.** `AnisotropicLocalLaws.comparison_general_uniform_ext` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem comparison_general_uniform_ext {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At,
        ComparisonLawAt M ε D (max 1 (2 * √C4)) 1 z
```

**In Lean.** `AnisotropicLocalLaws.comparison_general_uniform_bulk` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem comparison_general_uniform_bulk {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaBulkM n τ τA τ' At l u,
        ComparisonLawAt M ε D (max 1 (2 * √C4)) 1 z
```

**In Lean.** `AnisotropicLocalLaws.compErr_le_shortErr` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem compErr_le_shortErr {c Cm P Cg : ℝ} (hc : 0 < c) (hCm : 0 ≤ Cm) (hn : 1 ≤ n)
    (hz : 0 < (z n u).im) (him : c * (z n u).im ≤ im_m n u) (hP : PsiT z im_m n u ≤ P)
    (hg : 0 ≤ g n u) (hgC : g n u ≤ Cg) :
    compErr z im_m g Cm n u ≤ shortK c Cm P Cg * shortErr z im_m g n u
```

**In Lean.** `AnisotropicLocalLaws.averaged_short_uniform_edge` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem averaged_short_uniform_edge {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaEdgeM n τ τA τ' At x, ShortLawAt M ε D (√(|z.re - x| + z.im)) z
```

**In Lean.** `AnisotropicLocalLaws.averaged_short_uniform_ext` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem averaged_short_uniform_ext {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, ShortLawAt M ε D 1 z
```

**In Lean.** `AnisotropicLocalLaws.averaged_short_uniform_bulk` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem averaged_short_uniform_bulk {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaBulkM n τ τA τ' At l u, ShortLawAt M ε D 1 z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

**Note.** Ψ²/(g + Ψ) is proved for entries almost surely bounded by χ, the paper's ϖ, on the edge, exterior and bulk domains, with g = √(\|E−e\| + η) at a regular edge and g = 1 otherwise. The bulk threshold uses a common lower bound c₀ &gt; 0 for the regularity constants. 1/(nη) is proved there and, if all edges and bulk components are regular, on the full domain, under the bounded support condition.

### Lemma 3.33: Removing the truncation

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume the regularity assumptions of one of Lemmas 3.20–3.23, and let $\mathcal S$ be the corresponding domain. Then, uniformly in $z\in\mathcal S$ and deterministic unit vectors $\mathbf u,\mathbf v$,
\[\bigl|(\mathbf J-\widetilde{\mathbf J})_{\mathbf u\mathbf v}\bigr| +|m_n-\widetilde m_n|\prec\frac1{n^2\eta}. \tag{3.45}\]
```

**In Lean.** `AnisotropicLocalLaws.transfer_edge_models_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem transfer_edge_models_uniform {τ₀ C4 cχ τ τA τ' δ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
        ∀ z ∈ ThetaEdgeM n τ τA τ' At x, TransferBound M δ ε D z
```

**In Lean.** `AnisotropicLocalLaws.transfer_bulk_models_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem transfer_bulk_models_uniform {τ₀ C4 cχ τ τA τ' c₀ δ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      ∀ (l u : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l u, TransferBound M δ ε D z
```

**In Lean.** `AnisotropicLocalLaws.transfer_exterior_models_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem transfer_exterior_models_uniform {τ₀ C4 cχ τ τA τ' δ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, TransferBound M δ ε D z
```

**In Lean.** `AnisotropicLocalLaws.transfer_common_models_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem transfer_common_models_uniform {τ₀ C4 cχ τ τA δ : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, TransferBound M δ ε D z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 4.1: Location of z

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\varepsilon\in(0,\tau]$ and $z=E+\mathrm i\eta\in\Theta^{\mathrm{all}}(\tau,n;\varepsilon)$ with $E\notin\operatorname{supp}(F)$. If $\kappa<\tau'$, then $z\in\Theta^{\mathrm{edge}}_e(\tau,\tau',n;\varepsilon)$ for an edge $e$ with $|E-e|=\kappa$, and $E$ is not on the support side of $e$. If $\kappa\geq\tau'$, then $z\in\Theta^{\mathrm{out}}(\tau,\tau',n;\varepsilon)$. In both cases, the subdomain is $g$-stable with $g\geq\sqrt{\hat\kappa}$, and
\[c\frac{\eta}{\sqrt{\hat\kappa+\eta}}\leq\Im m(z) \leq C\frac{\eta}{\sqrt{\hat\kappa+\eta}}. \tag{4.1}\]
```

**In Lean.** `AnisotropicLocalLaws.outside_location` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem outside_location (H : RegularModel B A τ₀ τ atoms l u) {τA ε : ℝ} (hτA : 0 < τA) {z : ℂ}
    (hz : z ∈ allEps atoms τ τA ε n) (hE : z.re ∉ (detLaw B A).support) :
    (Metric.infDist z.re (detLaw B A).support < tauP τ₀ τ τA →
      ∃ e : Bool × ι, z ∈ edgeEps atoms τ (tauP τ₀ τ τA) τA ε (endPt l u e) n ∧
        |z.re - endPt l u e| = Metric.infDist z.re (detLaw B A).support ∧
        (if e.1 then endPt l u e < z.re else z.re < endPt l u e) ∧
        √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u (some e) z) ∧
    (tauP τ₀ τ τA ≤ Metric.infDist z.re (detLaw B A).support →
      z ∈ outAllEps (detLaw B A) atoms τ (tauP τ₀ τ τA) τA ε n ∧
        √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u none z) ∧
    (olocLo τ₀ τ (tauP τ₀ τ τA) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re + z.im)) ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ olocUp τ₀ τ (tauP τ₀ τ τA) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re + z.im))) ∧
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ olocCM τ₀ τ (tauP τ₀ τ τA)
```

**In Lean.** `AnisotropicLocalLaws.RegularModel_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem RegularModel_def {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ₀ τ : ℝ) (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) :
    RegularModel B A τ₀ τ atoms l u ↔ (Bᵀ = B ∧ Aᵀ = A) ∧ ((0 < τ₀ ∧ τ₀ ≤ 1) ∧ 0 < τ ∧ τ ≤ 1) ∧
      (‖cx A‖ ≤ τ₀⁻¹ ∧ ‖cx B‖ ≤ τ₀⁻¹) ∧ (τ₀ ≤ (p : ℝ) / n ∧ (p : ℝ) / n ≤ τ₀⁻¹) ∧
      (detLaw B A).support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k) ∧
      ∀ e : Bool × ι, ∃ he, IsRegularEdge B A τ (if e.1 then u e.2 else l e.2) he
```

**In Lean.** `AnisotropicLocalLaws.regularModel_detLaw` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem regularModel_detLaw {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {τ₀ τ : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹) (hy1 : τ₀ ≤ (p : ℝ) / n)
    (hy2 : (p : ℝ) / n ≤ τ₀⁻¹)
    (hreg : ∀ e : Bool × Fin (detN B A), ∃ he,
      IsRegularEdge B A τ (endPt (detL B A) (detR B A) e) he) :
    RegularModel B A τ₀ τ (detAtoms B A) (detL B A) (detR B A)
```

**In Lean.** `AnisotropicLocalLaws.ModelSeq.regularModel` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem ModelSeq.regularModel (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}
    (hS : (detLaw (B n) (A n)).support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k))
    (hR : ∀ e : Bool × ι, ∃ he, IsRegularEdge (B n) (A n) τ (endPt l u e) he) :
    RegularModel (B n) (A n) τ₀ τ atoms l u
```

**In Lean.** `AnisotropicLocalLaws.suppInput_detLaw` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem suppInput_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) :
    SuppInput hA B (detAtoms B A) (detL B A) (detR B A)
```

**In Lean.** `AnisotropicLocalLaws.outside_location_gStable` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem outside_location_gStable {τ τ₀ τA : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hτA : 0 < τA) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
        (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ), RegularModel B A τ₀ τ atoms l u →
        ∀ ε : ℝ, 0 ≤ ε →
          (∀ c : Option (Bool × ι), GStableAt B A τ
            (fun m => subDom (detLaw B A) atoms l u τ (tauP τ₀ τ τA) τA ε m c) n
            (subG l u c) C0) ∧
          ∀ z ∈ allEps atoms τ τA ε n, z.re ∉ (detLaw B A).support →
            ∃ c : Option (Bool × ι),
              z ∈ subDom (detLaw B A) atoms l u τ (tauP τ₀ τ τA) τA ε n c ∧
                √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u c z
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 4.2: No eigenvalues at a fixed distance from the support

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold, and let $\alpha\in(0,1)$ be fixed. Then, with high probability,
\[\operatorname{spec}(\mathbf H)\cap\{E\in\mathbb R:\operatorname{dist}(E,\operatorname{supp}(F)) \geq\alpha\}=\varnothing.\]
No regularity condition is assumed, and the bound on the probability is uniform in all $A$ and $B$ that satisfy (C2) with the given $\tau_0$.
```

**In Lean.** `AnisotropicLocalLaws.fixed_distance_class` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem fixed_distance_class (r : ℝ → ℝ → ℕ) (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ)
    (h' : 0 < τ') (h1' : τ' < 1) :
    UWHP.{u} (fun _ M => ModelAt M τ₀ C4 cχ r) (distEvent τ')
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 4.3: Compressed sample covariance

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1), (C3), and (C4) hold, and let $\theta_0\in(0,1)$ be fixed. Let $U\in\mathbb R^{n\times r}$ be deterministic with $U^{\mathsf T}U=I_r$, and let $P\in\mathbb R^{p\times p}$ be a deterministic orthogonal projection of rank $k$, where $r\geq1$ and $k-r\geq\theta_0n$. Then, with high probability,
\[\lambda_{\min}\bigl(U^{\mathsf T}\mathbf ZP\mathbf Z^{\mathsf T}U\bigr) \geq\lambda_0:=\frac{\tau_0\theta_0^2}{20},\]
and the bound on the probability is uniform in $U$ and $P$.
```

**In Lean.** `AnisotropicLocalLaws.compressed_covariance_class` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem compressed_covariance_class (r : ℝ → ℝ → ℕ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hc : 0 < cχ)
    (hθ : 0 < θ₀) (hθ1 : θ₀ ≤ 1) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelZ M τ₀ C4 cχ r →
      ∀ (m : ℕ) (U : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin M.p) (Fin M.p) ℝ), 1 ≤ m →
        Uᵀ * U = 1 → Pᵀ = P → P * P = P → θ₀ * n ≤ (P.rank : ℝ) - m →
        M.μ.real {ω | ∀ x ∈ spectrum ℝ (Uᵀ * M.Z ω * P * (M.Z ω)ᵀ * U), covLam τ₀ θ₀ ≤ x}ᶜ ≤
          (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 4.4: No eigenvalues beyond a regular extreme edge

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Suppose that (C1)–(C4) hold, and let $\varepsilon>0$ be fixed. If $e_+=\sup\operatorname{supp}(F)$ is a regular edge with parameter $\tau$, then, with high probability, $\operatorname{spec}(\mathbf H)\cap[e_++n^{-2/3+\varepsilon},\infty)=\varnothing$. If $e_-=\inf\operatorname{supp}(F)$ is a regular edge with parameter $\tau$, then, with high probability, $\operatorname{spec}(\mathbf H)\cap(-\infty,e_--n^{-2/3+\varepsilon}]=\varnothing$.
```

**In Lean.** `AnisotropicLocalLaws.one_sided_right_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem one_sided_right_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (hc : 0 < cχ) (hτ : 0 < τ) (_hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (_H : ModelAt M τ₀ C4 cχ r),
      ∀ e : ℝ, IsGreatest (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        M.μ.real {ω | ¬ (∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
          x < e + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε))} ≤ (n : ℝ) ^ (-D)
```

**In Lean.** `AnisotropicLocalLaws.one_sided_left_uniform` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem one_sided_left_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (hc : 0 < cχ) (hτ : 0 < τ) (_hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (_H : ModelAt M τ₀ C4 cχ r),
      ∀ e : ℝ, IsLeast (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        M.μ.real {ω | ¬ (∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
          e - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) < x)} ≤ (n : ℝ) ^ (-D)
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma 4.5: Derivative of Pi

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $w\in\mathbb C^+$ with $\|M(w)\|+\|R(w)\|\leq\vartheta^{-1}$. Then
\[\|\partial_w\Pi(w)\|\leq C_\vartheta\bigl(1+|m'(w)|\bigr), \qquad |m'(w)|\leq\frac{\Im m(w)}{\Im w},\]
where $C_\vartheta$ depends only on $\vartheta$ and $\tau_0$.
```

**In Lean.** `AnisotropicLocalLaws.Pi_derivative` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Pi_derivative [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hw : 0 < w.im)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hMR : ‖Mof B w (phi A (mdet B A w))‖ + ‖Rof A (mdet B A w)‖ ≤ b) :
    DifferentiableAt ℂ
        (fun v => (Pimat B A v (mdet B A v) : Matrix (Idx p n) (Idx p n) ℂ)) w ∧
      ‖deriv (fun v => (Pimat B A v (mdet B A v) : Matrix (Idx p n) (Idx p n) ℂ)) w‖ ≤
        piDerC τ₀ b * (1 + ‖deriv (mdet B A) w‖) ∧
      ‖deriv (mdet B A) w‖ ≤ (mdet B A w).im / w.im
```

**In Lean.** `AnisotropicLocalLaws.piDerC_def` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem piDerC_def (τ₀ b : ℝ) :
    piDerC τ₀ b = (b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2) ^ 2 * (1 + τ₀⁻¹ ^ 2 * b ^ 2)
```

**In Lean.** `AnisotropicLocalLaws.norm_deriv_mdet_le` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem norm_deriv_mdet_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ‖deriv (mdet B A) z‖ ≤ (mdet B A z).im / z.im
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma A.1: (no printed title) Perturbation of the deterministic resolvent

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $m_0\in\mathbb{C}$ and $L>0$ satisfy $\|(I_n+m_0A)^{-1}\|\leq L$. Then, for every $u\in\mathbb{C}$ with $|u-m_0|\leq(2L\|A\|)^{-1}$,
\[\|(I_n+uA)^{-1}\|\leq2L, \qquad |\varphi(u)-\varphi(m_0)|\leq2L^2\|A\|^2|u-m_0|.\]
```

**In Lean.** `AnisotropicLocalLaws.R_perturbation_model` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem R_perturbation_model {m₀ u : ℂ} {L : ℝ} (hm : IsUnit (1 + m₀ • cx A)) (hL0 : 0 < L)
    (hL : ‖Rof A m₀‖ ≤ L) (hu : ‖u - m₀‖ ≤ (2 * L * ‖cx A‖)⁻¹) :
    ‖Rof A u‖ ≤ 2 * L ∧ ‖phi A u - phi A m₀‖ ≤ 2 * L ^ 2 * ‖cx A‖ ^ 2 * ‖u - m₀‖
```

**In Lean.** `AnisotropicLocalLaws.R_perturbation` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem R_perturbation {m₀ u : ℂ} {L : ℝ} (hm : IsUnit (1 + m₀ • cx A)) (hL : ‖Rof A m₀‖ ≤ L)
    (hu : ‖u - m₀‖ * (2 * L * ‖cx A‖) ≤ 1) :
    IsUnit (1 + u • cx A) ∧ ‖Rof A u‖ ≤ 2 * L ∧
      ‖phi A u - phi A m₀‖ ≤ 2 * L ^ 2 * ‖cx A‖ ^ 2 * ‖u - m₀‖
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma A.2: (no printed title) An interval inside the admissible domain

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $h_0\in\mathbb{R}$ and $\delta\in(0,1]$ satisfy $(h_0-\delta,h_0+\delta)\subset\mathcal{D}$. Then
\[\|(B-h_0I_p)^{-1}\|\leq\delta^{-1}, \qquad \|(I_n+\widetilde m(h_0)A)^{-1}\| \leq\frac{2(\|B\|+|h_0|+1)^2}{\delta^2}.\]
```

**In Lean.** `AnisotropicLocalLaws.interval_in_D` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem interval_in_D (hB : Bᵀ = B) (hA : Aᵀ = A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : Set.Ioo (h0 - δ) (h0 + δ) ⊆ admD B A) :
    ‖(B - h0 • (1 : Matrix p p ℝ))⁻¹‖ ≤ δ⁻¹ ∧
      ‖(1 + mtilde n B h0 • A)⁻¹‖ ≤ 2 * (‖B‖ + |h0| + 1) ^ 2 / δ ^ 2
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma A.3: (no printed title) Criterion for a lower bound of Im h

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $\mathfrak{b}\in(0,1]$, and let $z\in\mathbb{C}^+$ satisfy $|z|\leq2\tau^{-1}$ and $\Im h(z)\geq\mathfrak{b}$. Then $\|M(z)\|+\|R(z)\|\leq C$ and $\Im m(z)\geq c$, where $c,C$ depend only on $\tau, \tau_0$, and $\mathfrak{b}$.
```

**In Lean.** `AnisotropicLocalLaws.Imh_criterion` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem Imh_criterion {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {ω τ τ0 : ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ0 : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hnA : ‖cx A‖ ≤ τ0⁻¹) (hnB : ‖cx B‖ ≤ τ0⁻¹)
    (hy0 : τ0 ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ0⁻¹)
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hτ : 0 < τ) (hz : 0 < z.im) (hzτ : ‖z‖ ≤ 2 * τ⁻¹)
    (hh : ω ≤ (z - phi A (mdet B A z)).im) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp ω τ τ0 ∧
      imhLow ω τ τ0 ≤ (mdet B A z).im
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma B.1: Separation of regular edges from atoms

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume (C2) and (C3). Let $e\in\mathcal{E}$ be a regular edge with parameter $\tau\in(0,1)$ in the sense of Definition 1.9(i). There exists a constant $\tau_*>0$, depending only on $\tau$ and $\tau_0$, such that
\[|e-\omega|>\tau_* \qquad\text{for every atom }\omega\in\mathcal{A}.\]
```

**In Lean.** `AnisotropicLocalLaws.edge_atom_separation_detLaw` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem edge_atom_separation_detLaw (H : EdgeData B A τ₀ τ e he) {γ : ℝ}
    (hγ : detLaw B A {γ} ≠ 0) : edgeTau τ₀ τ < |e - γ|
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma B.2: (no printed title) Boundary values of m and h stay bounded

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Let $b\in\operatorname{spec}(B)$ with $k:= k_B(b)<r$. Then there exists $\varepsilon>0$ such that $m(z)$ is bounded on $\{z\in\mathbb{C}^+:|z-b|<\varepsilon\}$. Consequently, the conclusions of (R2) hold on a neighborhood of $b$.
```

**In Lean.** `AnisotropicLocalLaws.density_regular_near_eigenvalue` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem density_regular_near_eigenvalue (hB : Bᵀ = B) (hA : Aᵀ = A) {b : ℝ} (hb : b ∈ spectrum ℝ B)
    (hk : kerDim B b < A.rank) :
    ∃ ε : ℝ, 0 < ε ∧
      (∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖z - (b : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M) ∧
      (∀ E ∈ Ioo (b - ε) (b + ε),
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) (Ioo (b - ε) (b + ε)) ∧
      ContinuousOn (hBdry B A) (Ioo (b - ε) (b + ε)) ∧
      (detLaw B A).restrict (Ioo (b - ε) (b + ε)) =
        (volume.restrict (Ioo (b - ε) (b + ε))).withDensity
          (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) (Ioo (b - ε) (b + ε)) ∧
      ∀ E ∈ Ioo (b - ε) (b + ε), 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

### Lemma B.3: Consequences of edge regularity at an atom

**Verified.** Lean accepts the proof, and lean-pkg's record shows every check of this result passed (the build, and the statement comparison).

**In the paper.**

```latex
Assume (C2) and (C3), and let all edges be regular with parameter $\tau$. Let $\tau_*$ be the constant of Lemma B.1, let $\omega\in\mathcal A$ and write $k:= k_B(\omega)$. Then:
(a) $\operatorname{supp}(F)\cap(\omega-\tau_*,\omega+\tau_*)=\{\omega\}$;
(b) $\operatorname{spec}(B)\cap(\omega-\tau_*,\omega+\tau_*)=\{\omega\}$;
(c) every nonzero eigenvalue $a$ of $A$ satisfies $|a|\geq\tau_*/(2y)$;
(d) $k-r\geq\dfrac{\tau_*^2}{y\|A\|^2}\,n\geq\tau_0^3\tau_*^2\,n$.
```

**In Lean.** `AnisotropicLocalLaws.atom_gap_detLaw` in [Challenge.lean](https://github.com/chenle02/anisotropic-local-laws-lean/blob/81810ecf162b89af9763a8c9a064081a2e473bc4/Challenge.lean): the statement the proof was checked against (the proof is in a separate file, and a second checker confirmed it proves exactly this).

```lean
theorem atom_gap_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hAlow : τ₀ ≤ ‖cx A‖) (hAn : ‖cx A‖ ≤ τ₀⁻¹) (hBn : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hR : ∀ e : Bool × Fin (detN B A),
      ∃ he, IsRegularEdge B A τ (endPt (detL B A) (detR B A) e) he)
    (hγ : γ ∈ detAtoms B A) :
    (detLaw B A).support ∩ Ioo (γ - edgeTau τ₀ τ) (γ + edgeTau τ₀ τ) = {γ} ∧
      spectrum ℝ B ∩ Ioo (γ - edgeTau τ₀ τ) (γ + edgeTau τ₀ τ) = {γ} ∧
      (∀ a ∈ spectrum ℝ A, a ≠ 0 →
        edgeTau τ₀ τ / (2 * ((Fintype.card p : ℝ) / Fintype.card n)) ≤ |a|) ∧
      edgeTau τ₀ τ ^ 2 / ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) *
          Fintype.card n ≤ (kerDim B γ : ℝ) - A.rank ∧
      τ₀ ^ 3 * edgeTau τ₀ τ ^ 2 * Fintype.card n ≤
        edgeTau τ₀ τ ^ 2 / ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) *
          Fintype.card n
```

**Hypotheses.** The paper's own: the Lean statement assumes nothing the paper does not.

**Axioms.** At most `Classical.choice`, `Quot.sound`, `propext` (what the build check records for the whole package).

## Not formalized

Nothing in the manuscript is excluded: every numbered statement of the paper version compared here has a row

## What the checks establish

- **Every proof is checked by Lean.** The package builds; no `sorry` (an unfinished proof) remains; the only axioms used are `Classical.choice`, `Quot.sound`, `propext` (allowed: `propext`, `Quot.sound`, `Classical.choice`).
- **The statements shown are the ones proved.** For 263 statement(s), a second checker (comparator) confirmed that the proof proves exactly the statement shown, with only the permitted axioms, and independent Lean kernels replayed the proof.
- **Not checked by any tool:** that a Lean statement says what the paper says. That is the comparison this page asks you to make. A definition listed under *Definitions checked by a person* is compared by name and type only.

The full account of what each check covers and what it takes on trust is lean-pkg's [trust model](https://github.com/lean-pkg/lean-pkg/blob/main/docs/trust-model.md).

## How this was checked

- lean-pkg's claims ledger: **ready**, every required claim is closed by the recorded receipts; 239 of 239 required claim(s) verified (`sha256:8b2ed8746af3f627…`).
- Build check (`lean-pkg gate`) at commit `81810ecf162b`: `sorry` count 0; axioms used: `Classical.choice`, `Quot.sound`, `propext`.
- Axioms of every claim: read from the built environment (Lean's `collectAxioms`) for all 294 claim(s) in `claims.yaml`, not only the theorems the build prints; none uses an axiom beyond `propext`, `Quot.sound` and `Classical.choice`.
- Statement comparison (comparator) at commit `81810ecf162b`: 1 configuration(s), 263 theorem(s) compared (each Challenge statement against its Solution proof); permitted axioms: `Classical.choice`, `Quot.sound`, `propext`; definitions compared by name only: none.

### Receipts

| Receipt | Check | Commit | Date | Job | SHA-256 |
|---|---|---|---|---|---|
| `.lean-receipts/81810ecf162b-comparator.json` (used here) | statement comparison | `81810ecf162b` | 2026-12-31 | — | `102a9b195ea60ecff59fab4c49a839ccf0610d026f849924421febfe5e95d465` |
| `.lean-receipts/81810ecf162b-slurm-5903950.json` (used here) | build | `81810ecf162b` | 2026-12-31 | slurm-5903950 | `9485c295a734a4a5a6685454d287835921ecc010e616f57b14c9c80e54d33df5` |

*(used here)*: the receipt the lean-pkg registry holds for this package, which the lines above read. SHA-256 is of the file as committed.

### Reproduce

- Lean toolchain: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679` (lake-manifest.json).

```bash
git clone https://github.com/chenle02/anisotropic-local-laws-lean
cd anisotropic-local-laws-lean
git checkout 81810ecf162b89af9763a8c9a064081a2e473bc4   # the commit the build check binds
lake exe cache get
lake build
```

Expected: `#print axioms` on any declaration above reports a subset of {`Classical.choice`, `Quot.sound`, `propext`} (the union the build check records); `sorryAx` never appears.

## Citation

Le Chen and Haoran Li. *anisotropic-local-laws-lean: local laws and rigidity for additively deformed quadratic random matrices in Lean 4*. Version 0.1.0.

It formalizes results of *Anisotropic Local Laws for Additively Deformed Quadratic Random Matrices*, an unposted draft. See [CITATION.cff](CITATION.cff).

## License

Released under `Apache-2.0`; see [LICENSE](LICENSE).

## Acknowledgments

Developed and verified with [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([doi:10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098)).
This work was completed in part with resources provided by the [Auburn University Easley Cluster](https://hpc.auburn.edu/hpc/docs/hpcdocs/build/html/easley/intro.html).

<!-- lean-pkg:page:end -->
