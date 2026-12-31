import AnisotropicLocalLaws.BoundedSupport.SelfImprovingEdge

/-! # Improvement on the three spectral subdomains

`SubDom.model` supplies model bounds on exterior, regular bulk, or regular edge domains.
`self_improving` improves a polynomially small anisotropic profile, nonincreasing in height,
on any such domain. Its conclusion includes averaged, auxiliary scalar, and anisotropic control.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws


inductive SubDom (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) :
    ℝ → ℕ → (ℕ → Set ℂ) → (ℕ → ℂ → ℝ) → Prop
  | ext {τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
      (h1' : τ' < 1) : SubDom p B A τ₀ τ 1 (ThetaExt p B A τ τA τ' Atoms) (fun _ _ => 1)
  | bulk {τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ} {N : ℕ} (hτ : 0 < τ) (hτ1 : τ < 1)
      (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
      (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
        ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
      SubDom p B A τ₀ τ N (ThetaBulkN τ τA τ' Atoms l r) (fun _ _ => 1)
  | edge {τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e he : ℕ → ℝ} {N : ℕ} (hτ : 0 < τ) (hτ1 : τ < 1)
      (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
      (hR : ∀ n, N ≤ n → IsRegularEdge (B n) (A n) τ (e n) (he n)) :
      SubDom p B A τ₀ τ N (ThetaEdgeN τ τA τ' Atoms e) (gEdge e)

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {g : ℕ → ℂ → ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χt : ℕ → ℝ} {C4t ct : ℝ}

/-- The subdomain and bounded entry assumptions give a positive height exponent,
vertical closure, and model bounds for a suitable deterministic constant. -/
theorem SubDom.model (hS : SubDom p B A τ₀ τ N S g) (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) :
    0 < τ ∧ VertDom τ S ∧ ∃ K : ℝ,
      Model μ' p B A Zt (fun n (u : DomLab N S n) => u.1) (fun n _ => KJ K * n) K := by
  cases hS with
  | ext hτ hτ1 h' h1' =>
    rename_i τA τ' Atoms
    exact ⟨hτ, vertDom_out τ τA τ' Atoms _, _,
      (H.ext_modelDet hτ hτ1 h' h1').model_of_entries E hχ (ThetaExt.eta_ge hτ)⟩
  | bulk hτ hτ1 h' h1' hN hc hR =>
    rename_i τA τ' c₀ Atoms l r
    obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
    have V := vertDom_bulk τ τA τ' Atoms l r
    exact ⟨hτ, V, _, (H.imh_modelDet V hτ hN w0 w1
      (H.bulk_imh_ge hτ h' h1' hN Atoms l r hR)).model_of_entries E hχ (V.eta_ge hτ hN)⟩
  | edge hτ hτ1 hτ' hN hR =>
    rename_i τA τ' Atoms e he
    rw [← edgeStrip_self τ τA τ' Atoms e]
    exact ⟨hτ, vertDom_strip _ _ _ _, _,
      (H.strip_modelDet hτ le_rfl hτ1.le hτ' hN (fun n hn _ => hR n hn)).model_of_entries E hχ
        (edgeStrip.eta_ge hτ hN)⟩

/-- A polynomially small nonnegative profile, nonincreasing in height and controlling
the anisotropic error, gives the improved averaged, auxiliary scalar, and
anisotropic bounds on the chosen spectral subdomain. -/
theorem self_improving (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ S n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N S n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt g φ N S := by
  cases hS with
  | ext hτ hτ1 h' h1' => exact self_improving_ext H hτ hτ1 h' h1' E hχ φ hφ0 hc₁ hφs hφm hJ
  | bulk hτ hτ1 h' h1' hN hc hR =>
    exact self_improving_bulk H hτ hτ1 h' h1' hN hc hR E hχ φ hφ0 hc₁ hφs hφm hJ
  | edge hτ hτ1 hτ' hN hR =>
    exact self_improving_edge H hτ hτ1 hτ' hN hR E hχ φ hφ0 hc₁ hφs hφm hJ

end ModelSection

end AnisotropicLocalLaws
