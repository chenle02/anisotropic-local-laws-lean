import AnisotropicLocalLaws.LocalLaw.EdgeAndBulk

/-! # Truncation transfer on edge, bulk, and exterior domains

`transfer_of_bddLaw` bounds both the anisotropic resolvent difference and the
averaged transform difference by 1/(n²η) on domains with a bounded-entry law.
`transfer_aniso_strip`, `transfer_aniso_bulk`, and `transfer_aniso_ext` specialize
the anisotropic bound to regular edge strips, regular bulk components, and exterior domains.
The corresponding averaged bounds hold on the same domains.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ K ε ε₀ τ τA τ' c₀ : ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}
  {Atoms : ℕ → Set ℝ} {e he l r : ℕ → ℝ}

/-- Under deterministic bounds, entry moments and tails, height at least 1/n, and a
bounded-entry local law, truncation at `0 < ε < cχ/2` changes J anisotropically and
mₙ in stochastic domination by at most `1/(n²η)` on S. -/
theorem transfer_of_bddLaw (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (C : EntryTailControl μ p Z χ cχ) (hC4 : 0 ≤ C4)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hg : ∀ n (u : DomLab N S n), 0 ≤ g n u.1)
    (L : BddLaw.{u} p B A g N S) (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
          Jmat (B n) (A n) u.1 (truncZ μ Z χ ε n ω))
        (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) ∧
      SDom μ (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Z n ω) -
          mn (B n) (A n) u.1 (truncZ μ Z χ ε n ω)‖)
        (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) := by
  have hL := L.domLaw (SuppEv.of_trunc H C hC4 hε hε2)
  have M := D.trunc_model H C hε hε2 hη hL.2.2
  have hK := D.one_le
  have hηK : ∀ n (u : DomLab N S n), u.1.im ≤ K + 5 := fun n u =>
    ((Complex.im_le_norm _).trans (D.norm_z n u)).trans (by linarith)
  have hclose := trunc_close H C hε hε2 D.aspect
  exact ⟨untrunc_aniso (U := DomLab N S) (z := fun n u => u.1) Z (truncZ μ Z χ ε) M.one_le
      M.symm_B M.symm_A M.norm_A M.im_z hη hηK hclose M.norm_Z (D.J_bdd (by linarith) M.close),
    untrunc_avg_sdom (U := DomLab N S) (z := fun n u => u.1) Z (truncZ μ Z χ ε) M.one_le
      M.symm_B M.symm_A M.norm_A M.im_z hη hηK M.aspect hclose M.norm_Z
      (D.m_bdd C hε hε2 hη (by linarith) (g := fun n u => g n u.1) hg hL.2.1)⟩

/-! ### Near a regular edge -/

/-- Under the standing assumptions and regular edge data, truncation at
`0 < ε < cχ/2` changes J by anisotropic scale `1/(n²η)` on the edge strip. -/
theorem transfer_aniso_strip (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε₀) (hετ : ε₀ ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε₀ τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    ODomMat μ (fun n (u : DomLab N (edgeStrip ε₀ τ τA τ' Atoms e) n) ω =>
        Jmat (B n) (A n) u.1 (Z n ω) - Jmat (B n) (A n) u.1 (truncZ μ Z χ ε n ω))
      (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) :=
  (transfer_of_bddLaw (H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR) H.c1 H.c4 H.C4_pos.le
    (edgeStrip.eta_ge hε0 hN) (fun _ _ => Real.sqrt_nonneg _)
    (H.bddLaw_strip hε0 hετ hτ1 hτ' hN hR) hε hε2).1

/-- Under the standing assumptions and regular edge data, truncation at
`0 < ε < cχ/2` changes mₙ by stochastic scale `1/(n²η)` on the edge strip. -/
theorem transfer_avg_strip (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε₀) (hετ : ε₀ ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε₀ τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    SDom μ (fun n (u : DomLab N (edgeStrip ε₀ τ τA τ' Atoms e) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mn (B n) (A n) u.1 (truncZ μ Z χ ε n ω)‖)
      (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) :=
  (transfer_of_bddLaw (H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR) H.c1 H.c4 H.C4_pos.le
    (edgeStrip.eta_ge hε0 hN) (fun _ _ => Real.sqrt_nonneg _)
    (H.bddLaw_strip hε0 hετ hτ1 hτ' hN hR) hε hε2).2

/-! ### In a regular bulk component -/

/-- Under the standing assumptions and bulk regularity with a common positive
interior bound, truncation changes J by anisotropic scale `1/(n²η)` on the bulk domain. -/
theorem transfer_aniso_bulk (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2))
    (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    ODomMat μ (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        Jmat (B n) (A n) u.1 (Z n ω) - Jmat (B n) (A n) u.1 (truncZ μ Z χ ε n ω))
      (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact (transfer_of_bddLaw (H.imh_modelDet V hτ hN w0 w1 hh) H.c1 H.c4 H.C4_pos.le
    (V.eta_ge hτ hN) (fun _ _ => zero_le_one) (H.bddLaw_imh V hτ hτ1 hN w0 w1 hh) hε hε2).1

/-- Under the standing assumptions and bulk regularity with a common positive
interior bound, truncation changes mₙ by stochastic scale `1/(n²η)` on the bulk domain. -/
theorem transfer_avg_bulk (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2))
    (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    SDom μ (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mn (B n) (A n) u.1 (truncZ μ Z χ ε n ω)‖)
      (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact (transfer_of_bddLaw (H.imh_modelDet V hτ hN w0 w1 hh) H.c1 H.c4 H.C4_pos.le
    (V.eta_ge hτ hN) (fun _ _ => zero_le_one) (H.bddLaw_imh V hτ hτ1 hN w0 w1 hh) hε hε2).2

/-! ### Outside the support -/

/-- Under the standing assumptions, truncation at `0 < ε < cχ/2` changes J by
anisotropic scale `1/(n²η)` on the exterior domain. -/
theorem transfer_aniso_ext (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    ODomMat μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        Jmat (B n) (A n) u.1 (Z n ω) - Jmat (B n) (A n) u.1 (truncZ μ Z χ ε n ω))
      (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) :=
  (transfer_of_bddLaw (H.ext_modelDet hτ hτ1 h' h1') H.c1 H.c4 H.C4_pos.le (ThetaExt.eta_ge hτ)
    (fun _ _ => zero_le_one) (H.bddLaw_ext hτ hτ1 h' h1') hε hε2).1

/-- Under the standing assumptions, truncation at `0 < ε < cχ/2` changes mₙ by
stochastic scale `1/(n²η)` on the exterior domain. -/
theorem transfer_avg_ext (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    SDom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mn (B n) (A n) u.1 (truncZ μ Z χ ε n ω)‖)
      (fun n u _ => ((n : ℝ) ^ 2 * u.1.im)⁻¹) :=
  (transfer_of_bddLaw (H.ext_modelDet hτ hτ1 h' h1') H.c1 H.c4 H.C4_pos.le (ThetaExt.eta_ge hτ)
    (fun _ _ => zero_le_one) (H.bddLaw_ext hτ hτ1 h' h1') hε hε2).2

end AnisotropicLocalLaws
