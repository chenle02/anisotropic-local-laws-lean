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
