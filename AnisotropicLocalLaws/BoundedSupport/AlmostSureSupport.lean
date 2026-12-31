import AnisotropicLocalLaws.BoundedSupport.CommonDomain
import AnisotropicLocalLaws.BoundedSupport.DeterministicSequences

/-! # Local laws with almost sure entry support bounds

`truncated_exterior_as` gives anisotropic and averaged local laws outside the support.
`truncated_edge_large_as` gives the corresponding laws near a sequence of regular edges.
Both include two-sided deterministic bounds for the control parameter.
-/


open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe v

namespace AnisotropicLocalLaws

variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {τ₀ τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ}
  {N : ℕ}


/-! ### Local laws -/

variable {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Z' : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ' : ℕ → ℝ} {C4' c' : ℝ}

/-- `Ψ_av` at one size and one label depends only on the values there of `z`, `κ_E` and `χ`. -/
theorem PsiAv_eq_of_eq {U V : ℕ → Type*} {z : ∀ n, U n → ℂ} {z₁ : ∀ n, V n → ℂ}
    {κE : ∀ n, U n → ℝ} {κE₁ : ∀ n, V n → ℝ} (χ : ℕ → ℝ) {n : ℕ} {u : U n} {v : V n}
    (hz : z n u = z₁ n v) (hκ : κE n u = κE₁ n v) : PsiAv z κE χ n u = PsiAv z₁ κE₁ χ n v := by
  rw [PsiAv, PsiAv, hz, hκ]

/-- Bounded deterministic norms and aspect ratio, together with almost sure entry bounds,
give exterior anisotropic and averaged local laws and the exterior control-parameter scale. -/
theorem truncated_exterior_as (H : DeterministicSeq p B A τ₀) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1)
    (E : EntriesAS μ' p Z' χ' C4' c') (hχ' : ∀ᶠ n : ℕ in atTop, χ' n ≤ (n : ℝ) ^ (-c')) :
    ODomMat μ' (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        Jmat (B n) (A n) u.1 (Z' n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ' n + PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ' (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        ‖mn (B n) (A n) u.1 (Z' n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => PsiAv (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => infDist u.1.re (detEdges (B n) (A n))) χ' n u) ∧
    (0 < extPsiLo τ₀ τ ∧ 0 < extPsiUp τ₀ τ' ∧
      ∀ n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n),
        extPsiLo τ₀ τ * ((√(n : ℝ))⁻¹ + ((n : ℝ) * u.1.im)⁻¹) ≤
            PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n u ∧
          PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n u ≤
            extPsiUp τ₀ τ' * ((√(n : ℝ))⁻¹ + ((n : ℝ) * u.1.im)⁻¹)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := truncated_exterior (τA := τA) (Atoms := Atoms) H.void.modelSeq hτ
    hτ1 h' h1' E.void.entries_clip hχ'
  refine ⟨SDom.of_succ_ae h1 fun m u => ⟨u, ?_, rfl⟩, SDom.of_succ_ae h2 fun m u =>
      ⟨u, ?_, funext fun _ => PsiAv_eq_of_eq χ' rfl rfl⟩,
    h3, h4, fun n u => ?_⟩
  · filter_upwards [E.clip_ae_eq (m + 1)] with ω hω
    rw [← hω]
    rfl
  · filter_upwards [E.clip_ae_eq (m + 1)] with ω hω
    rw [← hω]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := u.2.1; omega⟩
    exact h5 (m + 1) u

/-- For regular support edges at all sufficiently large sizes, almost sure entry bounds
give anisotropic and averaged local laws and two-sided square-root control-parameter bounds. -/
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
            ((n : ℝ) * u.1.im)⁻¹) := by
  have D0 := H.void.modelSeq
  have hR0 : ∀ n, N ≤ n → (edgeStrip τ τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (voidB B n) (A n) τ (e n) (he n) := fun n hn _ => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hR (m + 1) hn
  have hE0 : ∀ n, N ≤ n → (edgeStrip τ τ τA τ' Atoms e n).Nonempty →
      e n ∈ detEdges (voidB B n) (A n) := fun n hn _ => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hE (m + 1) hn
  obtain ⟨h1, h2⟩ := truncated_strip D0 hτ hτ1 hτ' hN hR0 hE0 E.void.entries_clip hχ'
  rw [edgeStrip_self] at h1 h2
  refine ⟨SDom.of_succ_ae h1 fun m u => ⟨u, ?_, rfl⟩, SDom.of_succ_ae h2 fun m u =>
      ⟨u, ?_, funext fun _ => PsiAv_eq_of_eq χ' rfl rfl⟩,
    edgeClo_pos H.tau_pos hτ, edgeCup_pos hτ, fun n u => ?_⟩
  · filter_upwards [E.clip_ae_eq (m + 1)] with ω hω
    rw [← hω]
    rfl
  · filter_upwards [E.clip_ae_eq (m + 1)] with ω hω
    rw [← hω]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := u.2.1; omega⟩
    have HD : EdgeData (B (m + 1)) (A (m + 1)) τ₀ τ (e (m + 1)) (he (m + 1)) :=
      D0.edgeData hτ hτ1.le (n := m + 1) (by omega) (hR (m + 1) u.2.1)
    have hz : u.1 ∈ ThetaEdge τ τ' (e (m + 1)) :=
      ⟨u.2.2.1.2.1, u.2.2.2, u.2.2.1.1, u.2.2.1.2.2.2.1⟩
    have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have k := HD.im_two_sided hτ' hz
    exact Psi_two_sided (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
      (fun n u => (mdet (B n) (A n) u.1).im) u hn0 hz.2.2.1
      (edgeClo_pos HD.tau0_pos HD.tau_pos).le (edgeCup_pos HD.tau_pos).le k.1 k.2

end AnisotropicLocalLaws
