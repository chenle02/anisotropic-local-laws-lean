# Build and check

How to build the library, repeat the checks, and read the names in the theorems.

## Build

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
[controls](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/lean-pkg-controls.yaml). Check that `ctl-done` reports 4 run, 4 passed and 0 failed.
A zero exit status alone does not establish that the controls passed.

Two controls test rejection of specific applications, one omitting regular edges and one setting
$`\varepsilon=0`$. Their diagnostic checks use substrings. These tests do not establish that the
stronger propositions are false. The other controls exclude $`A=0`$ when $`n\ge1`$ and
$`\tau_0>0`$, and exhibit `ModelAt` at every size for $`p=n`$, $`A=I`$, $`B=0`$ and independent
normalized fair signs. `ModelAt` does not include edge or bulk regularity.

## Reading the statements without the library

[`Challenge.lean`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/Challenge.lean) states every theorem listed in `claims.yaml`, without its proof. The definitions
that these statements use are copied into [`ChallengeDefs/`](https://github.com/chenle02/anisotropic-local-laws-lean/tree/main/ChallengeDefs), which does not import the library.
Both keep the library's names, so [`Solution.lean`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/Solution.lean) is just the library. Lean's comparator checks
that the library proves exactly these statements, from the three standard axioms and with the same definitions.

[`CompareStatements.lean`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/CompareStatements.lean) is a quicker check of the statements and definitions alone. It
reads the compiled files, so build first. Neither check compares anything with the paper, and `verify.sh` runs
neither.

```sh
lake build AnisotropicLocalLaws Challenge Solution
lake env lean --run CompareStatements.lean
```

The Challenge files are generated from the library; [`generate.py`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/scripts/comparator/generate.py) says how.

## Trust and axioms

The library contains no `sorry` and declares no axiom. (`Challenge.lean`, which is not part of the
library, uses `sorry` in place of each proof.) The declarations in `claims.yaml` depend only
on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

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

## Names in the theorems

For fixed $`\varepsilon,D>0`$, the probability bounds give failure probability at most $`n^{-D}`$
for all $`n\ge n_0`$. The size threshold is common to models sharing the numerical parameters,
the stated regularity bounds and the entry-tail threshold function $`r`$. The exceptional event may
depend on the deterministic vectors, weight or spectral point. The almost sure result concerns
one sequence of input matrices on a common probability space.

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

**Assumptions of `full_spectrum_uniform`** (`ModelAt`, in [`LocalLaw/Assumptions`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/Assumptions.lean), with the parameter ranges stated in the theorem):

- the entries of $`Z`$ are independent and identically distributed, with mean $`0`$, variance $`1/n`$
  and fourth moment at most $`C_4/n^2`$;
- for $`c_\chi>0`$ and $`n^{-1/2}\le\chi\le n^{-c_\chi}`$, the maximum absolute entry $`\max_{i,j}|Z_{ij}|`$ is stochastically dominated by $`\chi`$.
  For each $`\varepsilon,D>0`$ it exceeds $`n^{\varepsilon}\chi`$ with probability at most $`n^{-D}`$ once $`n\ge r(\varepsilon,D)`$, for a function $`r`$
  fixed in advance;
- $`0<\tau_0<1`$, and at positive sizes $`\tau_0\le\|A\|\le\tau_0^{-1}`$, $`\|B\|\le\tau_0^{-1}`$ and $`\tau_0\le p/n\le\tau_0^{-1}`$.

The limiting spectral law `detLaw` is defined by a choice, with a default value when no such law
exists. The theorem `detLaw_spec` shows that it exists for all symmetric $`A`$ and $`B`$ of positive size.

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
