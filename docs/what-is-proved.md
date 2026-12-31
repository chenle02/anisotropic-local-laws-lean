# What is proved

Let $`\mathbf H=\mathbf Z^{\mathsf T}A\mathbf Z+B`$, where $`\mathbf Z`$ is an $`n\times p`$ random matrix with i.i.d. centred real entries of variance $`1/n`$, and $`A`$, $`B`$ are deterministic real symmetric matrices. The paper *Anisotropic Local Laws for Additively Deformed Quadratic Random Matrices* by Haoran Li and Le Chen compares $`\mathbf H`$ and its resolvent with explicit deterministic equivalents. This package proves its results in Lean 4.

Each card below gives one main theorem of the paper: the statement as printed, the Lean theorem, and the differences between the two. Lean checks only the Lean statement. The [verification page](verification.md) lists all 74 numbered statements in the same way.

## Notation

(C1)–(C4) are the assumptions on the model: i.i.d. centred entries with variance $`1/n`$, a bound on the fourth moment of $`\sqrt n\,\mathbf z_{ij}`$ that does not depend on $`n`$, $`A`$ and $`B`$ bounded with $`\|A\|`$ bounded below, $`p/n`$ bounded above and below, and entries of size at most about $`\chi`$. $`F`$ is the deterministic law that approximates the eigenvalue distribution, $`\mathcal A`$ is the set of its atoms, and $`\mathcal E`$ is the set of endpoints of the intervals in its support. $`\Pi(z)`$ and $`m(z)`$ are the deterministic equivalents of the linearized resolvent $`\mathbf J(z)`$ and of $`m_n(z)`$. They may depend on $`n`$. The [notation page](notation.md) has the exact definitions.

In Lean:

| Name | Meaning |
|---|---|
| `RowModel n` | a probability space with $`p`$, $`A`$, $`B`$, the random matrix $`\mathbf Z`$ and the number $`\chi`$ |
| `ModelAt M τ₀ C4 cχ r` | (C1)–(C4) for `M` at size $`n`$, with $`\mathcal K_4=`$ `C4`. The tail bound in (C4) is asked for each $`\varepsilon,D>0`$ with `r ε D` at most $`n`$. Each theorem states the conditions on $`\tau_0`$ that it needs and asks for $`c_\chi>0`$ |
| `ModelSeq` | (C1)–(C4) for a sequence of models, one for each $`n`$ |
| `detLaw B A` | the law $`F`$ |
| `detAtoms B A` | the set $`\mathcal A`$ |
| `detL`, `detR`, `endPt` | the left endpoints $`l_k`$, the right endpoints $`u_k`$, and a function that returns one of them: `endPt` gives $`l_k`$ for `false` and $`u_k`$ for `true`. In Lean $`k`$ starts at $`0`$ |
| `IsRegularEdge B A τ e he` | the four conditions of Definition 1.9(i) for the point $`e`$ and a given real number `he` in place of $`h_e`$. That $`e`$ is an edge is stated separately where it is needed. Lean does not ask that `he` comes from the gap next to $`e`$ |
| `RegBulk B A l u τ c` | the conditions of Definition 1.9(ii) for the interval $`(l,u)`$, with `c τ'` in place of $`c_{\tau,\tau'}`$. That $`[l,u]`$ is a component of the support is stated separately where it is needed |
| `BothLaws M ε D z` | both local laws at $`z`$: for each pair of real vectors the anisotropic bound, and the averaged bound, each with a factor $`n^\varepsilon`$ and failure probability at most $`n^{-D}`$ |
| `∀ᶠ n in atTop` | for all sufficiently large $`n`$ |

In the theorems on this page whose names contain `uniform`, the size threshold is fixed before the model. It may depend on the constants, on $`D`$, on $`\varepsilon`$ where it occurs, on `r`, and on the function `c` where it is fixed in advance. For these fixed data it is the same for all models, all points $`z`$, all vectors and all test functions.

## Main results

| # | Result | Paper | Lean |
|---|---|---|---|
| 1 | [Local laws on the whole spectral domain](#theorem-1-11) | Theorem 1.11 | `full_spectrum_uniform` |
| 2 | [Local laws near a regular edge](#theorem-1-12) | Theorem 1.12 | `edge_uniform`, `edge_uniform_exists` |
| 3 | [Local laws inside a regular bulk component](#theorem-1-13) | Theorem 1.13 | `bulk_uniform` |
| 4 | [Local laws outside the spectrum](#theorem-1-14) | Theorem 1.14 | `exterior_uniform` |
| 5 | [Eigenvalues near the atoms and outside the support](#theorem-1-16) | Theorem 1.16 | `atom_isolation_uniform`, `eigenvalues_near_support_uniform` |
| 6 | [Rigidity at the extreme edges](#theorem-1-17) | Theorem 1.17 | `rigidity_right_uniform`, `rigidity_left_uniform` |
| 7 | [Almost sure convergence of the extreme eigenvalues](#corollary-1-18) | Corollary 1.18 | `as_extreme_right`, `as_extreme_left` |
| 8 | [Anisotropic law outside the support for small $`\eta`$](#theorem-1-20) | Theorem 1.20 | `outside_spectrum_uniform` |
| 9 | [Rate for linear spectral statistics](#theorem-1-22) | Theorem 1.22 | `lss_rate_uniform`, `lss_rate_sdom_uniform` |
| 10 | [Regularized weighted sample covariance](#theorem-1-23) | Theorem 1.23 | `ridge_regularized_uniform`, `ridge_regularized_of_model`, `ridge_support` |

<a id="theorem-1-11"></a>

### 1. Local laws on the whole spectral domain

If every edge and every bulk component is regular, then on the domain $`\Theta^{\mathrm{all}}(\tau,n)`$ the bilinear forms of the linearized resolvent and the normalized trace $`m_n(z)`$ are close to their deterministic equivalents, which may depend on $`n`$.

**Statement (Theorem 1.11).** Suppose that (C1)–(C4) hold. Assume that all edges $`e\in\mathcal{E}`$ and all bulk components $`(l_k,u_k)`$ are regular with parameter $`\tau`$ in the sense of Definition 1.9. Then the estimates

```math
\begin{aligned}\mathbf{J}(z)-\Pi(z) &=O_{\prec}\bigl(\chi+\Psi(z)\bigr), \quad(1.13)\\ m_n(z)-m(z) &=O_{\prec}\Bigl(\frac{1}{n\eta}\Bigr), \quad(1.14)\end{aligned}
```

hold uniformly for $`z\in\Theta^{\mathrm{all}}(\tau,n)`$, where $`m_n(z):= n^{-1}\operatorname{Tr}\mathbf{G}(z)`$.

**Compared with the paper.** The two estimates and the domain are those of the paper. Lean fixes one lower-bound function `c` for the regularity of all bulk components before the model. It stands for the constants $`c_{\tau,\tau'}`$ of Definition 1.9. Lean allows any fixed $`\tau_{\mathcal A}>0`$.

**Lean.** [`AnisotropicLocalLaws.full_spectrum_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/UniformFullSpectrum.lean#L50)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `full_spectrum_uniform` is stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-12"></a>

### 2. Local laws near a regular edge

Near one regular edge both laws hold, with no assumption on the other edges or components.

**Statement (Theorem 1.12).** Suppose that (C1)–(C4) hold. Let $`e\in\mathcal{E}`$ be regular with parameter $`\tau`$ in the sense of Definition 1.9(i). Then, there exists a constant $`\tau'_0>0`$, depending only on $`\tau`$ and $`\tau_0`$, such that, for every fixed $`\tau'\in(0,\tau'_0]`$, the estimates (1.13) and (1.14) hold uniformly for $`z\in\Theta^{\mathrm{edge}}_e(\tau,\tau',n)`$.

**Compared with the paper.** The two estimates are those of the paper. Lean states them near any real point that satisfies the four conditions of Definition 1.9(i), and does not ask separately that the point is in $`\mathcal E`$. `edge_uniform` allows every $`\tau'\leq`$ `edgeTau τ₀ τ`, an explicit constant, while the paper takes half of it. `edge_uniform_exists` states that a positive radius depending only on $`\tau_0`$ and $`\tau`$ exists. Lean allows any excluded set in place of the atoms, including the empty set, and any value of $`\tau_{\mathcal A}`$.

**Lean.** [`AnisotropicLocalLaws.edge_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/UniformEdge.lean#L20)

<details markdown="1">
<summary>Lean statement</summary>

```lean
theorem edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        BothLaws M ε D z
```

</details>

**Lean.** [`AnisotropicLocalLaws.edge_uniform_exists`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/UniformEdge.lean#L75)

<details markdown="1">
<summary>Lean statement</summary>

```lean
theorem edge_uniform_exists {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ {C4 cχ τA : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ULaws.{u} (fun _ M => ModelAt M τ₀ C4 cχ r)
        (fun _ M (w : ℝ × Set ℝ) => ∃ he, IsRegularEdge M.B M.A τ w.1 he)
        (fun n _ w => ThetaEdgeM n τ τA τ' w.2 w.1)
```

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `edge_uniform` and `edge_uniform_exists` are stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-13"></a>

### 3. Local laws inside a regular bulk component

Inside one regular bulk component, at a fixed distance from its ends, both laws hold.

**Statement (Theorem 1.13).** Suppose that (C1)–(C4) hold and let $`(l_k,u_k)`$ be a bulk component that is regular with parameter $`\tau`$ in the sense of Definition 1.9(ii). Then the estimates (1.13) and (1.14) hold uniformly for $`z\in\Theta^{\mathrm{bulk}}_k(\tau,\tau',n)`$ for every fixed $`\tau' \in (0, \tau_{\mathcal{A}}]`$.

**Compared with the paper.** The two estimates are those of the paper. Lean states them for any interval that satisfies the conditions of Definition 1.9(ii), and does not ask separately that the interval is a whole component of the support. The interval and its lower-bound function `c` may change with the model, provided $`c(\tau'/2)\geq c_0`$ for a constant $`c_0>0`$ fixed in advance. Lean allows any $`\tau'\in(0,1)`$, any excluded set in place of the atoms, including the empty set, and any value of $`\tau_{\mathcal A}`$.

**Lean.** [`AnisotropicLocalLaws.bulk_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/UniformBulk.lean#L21)

<details markdown="1">
<summary>Lean statement</summary>

```lean
theorem bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
        ∀ z ∈ ThetaBulkM n τ τA τ' At l u, BothLaws M ε D z
```

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `bulk_uniform` is stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-14"></a>

### 4. Local laws outside the spectrum

At a fixed distance from the support both laws hold without any regularity assumption.

**Statement (Theorem 1.14).** Suppose that (C1)–(C4) hold. Then, for every fixed $`\tau' \in (0, \tau_{\mathcal{A}}]`$, the estimates (1.13) and (1.14) hold uniformly for $`z \in\Theta^{\mathrm{out}}(\tau,\tau',n)`$.

**Compared with the paper.** The two estimates are those of the paper. Lean allows any $`\tau'\in(0,1)`$, any excluded set in place of the atoms, including the empty set, and any value of $`\tau_{\mathcal A}`$.

**Lean.** [`AnisotropicLocalLaws.exterior_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/UniformExterior.lean#L19)

<details markdown="1">
<summary>Lean statement</summary>

```lean
theorem exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BothLaws M ε D z
```

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `exterior_uniform` is stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-16"></a>

### 5. Eigenvalues near the atoms and outside the support

If all edges are regular, then with high probability every atom of $`F`$ is an isolated eigenvalue of $`\mathbf H`$ with the predicted multiplicity, and every eigenvalue lies within $`n^{-2/3+\varepsilon}`$ of the support, for each fixed $`\varepsilon>0`$.

**Statement (Theorem 1.16).** Suppose that (C1)–(C4) hold, and that all edges $`e\in\mathcal E`$ are regular with parameter $`\tau`$ in the sense of Definition 1.9(i).

(i) (Eigenvalues near the atoms.) There exists a constant $`c_{\mathcal A}>0`$, depending only on $`\tau_0`$ and $`\tau`$, such that, with high probability, simultaneously for all atoms $`\omega\in\mathcal A`$,

```math
\begin{gathered} \operatorname{spec}(\mathbf H)\cap(\omega-c_{\mathcal A},\omega+c_{\mathcal A}) =\{\omega\},\\ \dim\ker(\mathbf H-\omega I_p)=k_B(\omega)-\operatorname{rank}(A) =pF(\{\omega\}). \end{gathered}
```

(ii) (No eigenvalues away from the support.) For every fixed $`\varepsilon>0`$, with high probability,

```math
\operatorname{spec}(\mathbf H)\cap\bigl\{E\in\mathbb R: \operatorname{dist}(E,\operatorname{supp}(F))\geq n^{-2/3+\varepsilon}\bigr\} =\varnothing.
```

**Compared with the paper.** The conclusions are those of the paper. The first theorem is part (i), with the explicit radius `rigCA τ₀ τ`, and allows $`\tau_0`$ and $`\tau`$ up to and including $`1`$. The second is part (ii) and asks only that $`\tau_0`$ and $`\tau`$ are positive.

**Lean.** [`AnisotropicLocalLaws.atom_isolation_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Eigenvalues/UniformAtoms.lean#L46)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

**Lean.** [`AnisotropicLocalLaws.eigenvalues_near_support_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Eigenvalues/UniformNoEigenvalues.lean#L37)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `atom_isolation_uniform` and `eigenvalues_near_support_uniform` are stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-17"></a>

### 6. Rigidity at the extreme edges

If the largest point of the support is a regular edge, the eigenvalues whose classical locations lie in a fixed window at this edge are close to those locations. The same holds at the smallest point.

**Statement (Theorem 1.17).** Suppose that (C1)–(C4) hold. Let $`e_+:=\sup\operatorname{supp}(F)`$ and $`e_-:=\inf\operatorname{supp}(F)`$.

(i) If $`e_+`$ is a regular edge with parameter $`\tau`$ in the sense of Definition 1.9(i), then there exists a constant $`c_*>0`$, depending only on $`\tau_0`$ and $`\tau`$, such that

```math
|\lambda_j-\gamma_j|\prec j^{-1/3}n^{-2/3}
```

uniformly in $`j`$ with $`e_+-c_*\leq\gamma_j\leq e_+`$.

(ii) If $`e_-`$ is a regular edge with parameter $`\tau`$ in the sense of Definition 1.9(i), then there exists a constant $`c_*>0`$, depending only on $`\tau_0`$ and $`\tau`$, such that

```math
|\lambda_j-\gamma_j|\prec (p+1-j)^{-1/3}n^{-2/3}
```

uniformly in $`j`$ with $`e_-\leq\gamma_j\leq e_-+c_*`$.

**Compared with the paper.** The conclusions are those of the paper. The width $`c_*`$ of the window is chosen before $`\mathcal K_4`$, $`c_\chi`$, $`\varepsilon`$ and $`D`$, so it depends only on $`\tau_0`$ and $`\tau`$. Lean asks for $`\tau_0>0`$ and $`0<\tau<1`$.

**Lean.** [`AnisotropicLocalLaws.rigidity_right_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Eigenvalues/UniformRigidity.lean#L20)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

**Lean.** [`AnisotropicLocalLaws.rigidity_left_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Eigenvalues/UniformRigidity.lean#L60)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `rigidity_right_uniform` and `rigidity_left_uniform` are stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="corollary-1-18"></a>

### 7. Almost sure convergence of the extreme eigenvalues

For matrices of all sizes on one probability space, if the largest point $`e_+`$ of the support is a regular edge from some size on, then almost surely $`|\lambda_1-e_+|=o(n^{-2/3+\varepsilon})`$ for every fixed $`\varepsilon>0`$. The same holds for the smallest eigenvalue.

**Statement (Corollary 1.18).** Suppose that the matrices $`\mathbf H=\mathbf H_n`$, $`n\in\mathbb N`$, are defined on a common probability space, with arbitrary dependence across $`n`$. Under the assumption of Theorem 1.17(i), for every fixed $`\varepsilon>0`$,

```math
\lim_{n\to\infty}n^{2/3-\varepsilon}\,|\lambda_1-e_+|=0, \quad \text{almost surely}.
```

If, in addition, $`e_+\to e_+^{\infty}`$, as $`n\to\infty`$, then $`\lambda_1\to e_+^{\infty}`$, almost surely. Under the assumption of Theorem 1.17(ii), the same statements hold with $`\lambda_p`$ and $`e_-`$ in place of $`\lambda_1`$ and $`e_+`$.

**Compared with the paper.** Lean puts the matrices $`\mathbf Z_n`$ on one probability space, while the paper puts the matrices $`\mathbf H_n`$ on one space. Neither asks for independence across sizes. Lean asks for the conditions on the model at every size, except that the lower bound on $`\|A\|`$ is asked for $`n\geq1`$ and the tail bound in (C4) for large $`n`$. Edge regularity is needed only from some size on. Lean also states that $`\lambda_1-e_+\to0`$ and, in the second theorem, $`\lambda_p-e_-\to0`$ almost surely.

**Lean.** [`AnisotropicLocalLaws.as_extreme_right`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Eigenvalues/OneSidedAlmostSure.lean#L93)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

**Lean.** [`AnisotropicLocalLaws.as_extreme_left`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Eigenvalues/OneSidedAlmostSure.lean#L133)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `as_extreme_right` and `as_extreme_left` are stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-20"></a>

### 8. Anisotropic law outside the support for small $`\eta`$

If all edges are regular, the anisotropic law holds without the term $`1/(n\eta)`$ for arbitrarily small $`\eta>0`$, provided that $`|E|\leq\tau^{-1}`$, $`\eta\leq\tau^{-1}`$, $`E`$ is at distance at least $`n^{-2/3+\tau}`$ from the support and at distance at least $`\tau_{\mathcal A}`$ from the atoms.

**Statement (Theorem 1.20).** Suppose that (C1)–(C4) hold and all edges $`e\in\mathcal{E}`$ are regular with parameter $`\tau`$ in the sense of Definition 1.9(i). Then

```math
\mathbf{J}(z)-\Pi(z) =O_{\prec}\!\left(\chi+\sqrt{\frac{\Im m(z)}{n\eta}}\right) \tag{1.15}
```

uniformly in $`z=E+\mathrm{i}\eta`$ with

```math
|E|\leq\tau^{-1}, \quad 0<\eta\leq\tau^{-1}, \quad \operatorname{dist}(E,\operatorname{supp}(F))\geq n^{-2/3+\tau}, \quad \operatorname{dist}(E,\mathcal A)\geq\tau_{\mathcal A}.
```

**Compared with the paper.** The estimate and the domain are those of the paper. The bound is stated for each point $`z`$ and each pair of real vectors, with a common size threshold. Lean asks only that $`\tau_0`$, $`\tau`$ and $`\tau_{\mathcal A}`$ are positive.

**Lean.** [`AnisotropicLocalLaws.outside_spectrum_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LocalLaw/UniformOutsideSpectrum.lean#L63)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `outside_spectrum_uniform` is stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-22"></a>

### 9. Rate for linear spectral statistics

If all edges and bulk components are regular, sums over the eigenvalues of a real $`C^2`$ function, uniformly bounded together with its first two derivatives on a fixed neighbourhood of the support, differ from their deterministic value by $`O_\prec(1)`$.

**Statement (Theorem 1.22).** Suppose that the assumptions of Theorem 1.11 hold, and fix $`K>0`$ and $`\delta\in(0,1]`$. Let

```math
\mathcal N_\delta:=\{x \in\mathbb R:\operatorname{dist}(x,\operatorname{supp}(F))<\delta\}
```

be the $`\delta`$-neighborhood of $`\operatorname{supp}(F)`$, and let $`f\in C^2(\mathcal N_\delta)`$ satisfy

```math
\max_{0\leq k\leq2}\sup_{x\in\mathcal N_\delta}|f^{(k)}(x)|\leq K.
```

We extend $`f`$ by zero outside $`\mathcal N_\delta`$. Then $`\operatorname{spec}(\mathbf H)\subset\mathcal N_\delta`$ with high probability, and

```math
\sum_{j=1}^p f(\lambda_j)-p\int f\,\mathrm dF=O_\prec(1), \quad\text{equivalently,}\quad \int f\,\mathrm d(\mu_{\mathbf H}-F)=O_\prec\Bigl(\frac1n\Bigr),
```

uniformly in such $`f`$.

**Compared with the paper.** The test functions are real-valued functions on $`\mathbb R`$. Lean asks for the $`C^2`$ regularity and the three bounds by $`K`$ on $`\mathcal N_\delta`$ only, and puts no condition on the values elsewhere. The extension by zero in the paper is thus one case. `lss_rate_uniform` states more than Theorem 1.22, though the proof in the paper also works on one event for all functions: outside one event of probability at most $`n^{-D}`$, the spectrum lies in $`\mathcal N_\delta`$ and both bounds hold for all test functions at once. `lss_rate_sdom_uniform` bounds the two error probabilities for each function separately and says nothing about the position of the spectrum. Both theorems fix one lower-bound function `c` for the bulk components before the model, as in Theorem 1.11. They ask only that $`\tau_0`$ and $`\tau`$ are positive, and do not ask for $`K>0`$.

**Lean.** [`AnisotropicLocalLaws.lss_rate_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LinearStatistics/UniformRate.lean#L76)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

**Lean.** [`AnisotropicLocalLaws.lss_rate_sdom_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/LinearStatistics/UniformRate.lean#L105)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `lss_rate_uniform` and `lss_rate_sdom_uniform` are stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

<a id="theorem-1-23"></a>

### 10. Regularized weighted sample covariance

With high probability the regularized inverse $`\mathbf Q_V`$ exists, and it is close to an explicit deterministic matrix, both in bilinear forms and in normalized traces.

**Statement (Theorem 1.23).** Fix a deterministic symmetric positive definite $`V\in\mathbb R^{p\times p}`$. Suppose that (C1)–(C4) hold with $`B=B_V`$, $`\tau_0 \leq \lambda_{\min}(\Sigma)\leq \|\Sigma\| \leq \tau_0^{-1}`$, and that (1.16) holds with $`\tau>0`$. Then $`m_0:= m_V(0)`$ and $`q_0:= q_V(0)`$, the values at $`z=0`$ of the analytic continuations of $`m_V`$ and $`q_V`$, are real and satisfy

```math
m_0=\frac1n\operatorname{Tr}\bigl[\Sigma(V+q_0\Sigma)^{-1}\bigr], \qquad q_0=\frac1n\operatorname{Tr}\bigl[A(I_n+m_0A)^{-1}\bigr],
```

and $`\overline{Q}_V:=(V+q_0\Sigma)^{-1} =\Sigma^{-1/2}M_V(0)\Sigma^{-1/2}`$ satisfies $`\|\overline Q_V\|\leq C`$, for a constant $`C>0`$ depending only on $`\tau_0`$ and $`\tau`$. Moreover,

```math
\begin{aligned}\mathbf Q_V-\overline Q_V &=O_\prec\bigl(\chi+n^{-1/2}\bigr), \quad(1.17)\\ \frac1p\operatorname{Tr}\bigl[\bigl(\mathbf Q_V-\overline Q_V\bigr)W\bigr] &=O_\prec\bigl(\chi+n^{-1/2}\bigr), \quad(1.18)\\ \frac1p\operatorname{Tr}\bigl[ \bigl(\mathbf Q_V-\overline Q_V\bigr)\Sigma\bigr] &=O_\prec\Bigl(\frac1n\Bigr), \quad(1.19)\end{aligned}
```

uniformly in deterministic $`W\in\mathbb R^{p\times p}`$ with $`\|W\|\leq1`$.

**Compared with the paper.** `ridge_regularized_of_model` treats a sequence of models and contains all conclusions of the paper: the formulas for $`m_0`$, $`q_0`$ and $`\overline Q_V`$, the bound on $`\|\overline Q_V\|`$ and the three estimates. It asks that $`\Sigma`$ and $`V`$ are positive definite with $`\|\Sigma^{-1}\|\leq\tau_0^{-1}`$ at every size, and that (1.16) holds for every $`n\geq1`$. It allows any $`\tau>0`$ and needs no upper bound on $`\|\Sigma\|`$. It also states that $`m_V`$ and $`q_V`$ are analytic on the disks around $`0`$ of radius $`\tau`$ and $`\min\{\tau,1\}/2`$, that $`I_n+m_0A`$ and $`V+q_0\Sigma`$ are invertible, and that with high probability $`\mathbf Q_V`$ exists with $`\|\mathbf Q_V\|\leq(\tau_0\tau)^{-1}`$.

`ridge_regularized_uniform` gives this last bound and the three estimates, each with its own probability bound and with one size threshold for all models, for $`0<\tau<1`$ and with both covariance bounds. It does not contain the formulas for $`m_0`$ and $`q_0`$. `ridge_support` is deterministic: the support of $`F_V`$ lies in $`[2\tau,\infty)`$, at distance at least $`2\tau`$ from $`0`$.

**Lean.** [`AnisotropicLocalLaws.ridge_regularized_uniform`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Ridge/Uniform.lean#L49)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

**Lean.** [`AnisotropicLocalLaws.ridge_regularized_of_model`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Ridge/Theorem.lean#L26)

<details markdown="1">
<summary>Lean statement</summary>

```lean
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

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

</details>

**Lean.** [`AnisotropicLocalLaws.ridge_support`](https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/AnisotropicLocalLaws/Ridge/Support.lean#L53)

<details markdown="1">
<summary>Lean statement</summary>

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

</details>

<details markdown="1">
<summary>Sign-off</summary>

| Field | Value |
|---|---|
| Status | proved |
| Sorry count, axioms | see the [verification page](verification.md) |
| Statement comparison | `ridge_regularized_uniform`, `ridge_regularized_of_model` and `ridge_support` are stated in `Challenge.lean`, which does not import the library |
| Human review | none recorded |

</details>

## Not proved here

- The matrices are real. Complex and quaternion entries are not treated.
- Lean proves the statements, not the text of the paper. Some Lean proofs take another route.
- Rigidity at internal edges is not claimed, as in Remark 1.19 of the paper.
- Whether a Lean statement says the same as the statement in the paper was judged by AI-assisted review, not by an independent human referee.

## How this was checked

`verify.sh` builds the library from scratch, lists the axioms of every indexed theorem and runs four control tests. The [verification page](verification.md) shows which checks are recorded for the commit you are reading. [Build and check](build.html) explains how to repeat them.

## References

1. H. Li and L. Chen, *Anisotropic Local Laws for Additively Deformed Quadratic Random Matrices*. Not posted yet.
2. H. Li, *Analysis of the limiting spectral distribution of large random matrices of the Marčenko–Pastur type*, Random Matrices Theory Appl. 14 (2025), 2550007.
