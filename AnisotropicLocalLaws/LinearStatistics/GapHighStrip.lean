import AnisotropicLocalLaws.LinearStatistics.GapIndicator

/-! # Averaged local laws on a high spectral strip

`gapHighStrip` describes a bounded spectral domain with height at least one.
`gapHighStrip_vert` verifies its vertical domain property.
`high_strip_average` gives averaged scale 1/(nη) under the standing assumptions.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

universe u

namespace AnisotropicLocalLaws

/-- The bounded spectral strip with imaginary part at least one and lower cutoff `n^(-1 + τ)`. -/
def gapHighStrip (τ : ℝ) (n : ℕ) : Set ℂ :=
  {z | 1 ≤ z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹}

theorem gapHighStrip_vert (τ : ℝ) : VertDom τ (gapHighStrip τ) where
  im_pos _ _ hz := zero_lt_one.trans_le hz.1
  re_le _ _ hz := hz.2.1
  low _ _ hz := hz.2.2.1
  high _ _ hz := hz.2.2.2
  vert _ _ _ hz hre him htop :=
    ⟨hz.1.trans him, by rw [hre]; exact hz.2.1, hz.2.2.1.trans him, htop⟩

/-- The standing assumptions imply averaged error dominated by `1/(nη)` on the
bounded high strip. -/
theorem high_strip_average
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ}
    {τ₀ C4 cχ τ : ℝ} (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hτ : 0 < τ) (hτ1 : τ < 1) :
    SDom μ (fun n (v : DomLab 1 (gapHighStrip τ) n) ω =>
      ‖mn (B n) (A n) v.1 (Z n ω) - mdet (B n) (A n) v.1‖)
      (fun n v _ => ((n : ℝ) * v.1.im)⁻¹) := by
  let V := gapHighStrip_vert τ
  have hh : ∀ n, 1 ≤ n → ∀ w ∈ gapHighStrip τ n,
      (1 : ℝ) ≤ (w - phi (A n) (mdet (B n) (A n) w)).im := by
    intro n hn w hw
    obtain ⟨_, _, -, -⟩ := H.at_size hn
    have hp := phi_im_nonpos (H.symm_A n)
      (mdet_spec (H.symm_B n) (H.symm_A n) (V.im_pos n w hw)).1
    rw [Complex.sub_im]
    linarith [hw.1]
  have D := H.imh_modelDet V hτ (N := 1) le_rfl one_pos le_rfl hh
  have L : BddLaw.{0} p B A (fun _ _ => 1) 1 (gapHighStrip τ) :=
    H.bddLaw_imh V hτ hτ1 le_rfl one_pos le_rfl hh
  have Lu : BddLaw.{u} p B A (fun _ _ => 1) 1 (gapHighStrip τ) :=
    H.bddLaw_imh V hτ hτ1 le_rfl one_pos le_rfl hh
  have G := greenComparison D (V.eta_ge hτ le_rfl) Lu
  exact chi_free_transfer (g := fun _ _ => 1) D H.c1 H.c4 H.C4_pos.le hτ
    (V.eta_ge hτ le_rfl) (fun n v => V.high n _ v.2.2)
    (fun n v => tau_eta_le_one hτ (V.high n _ v.2.2))
    (mul_pos (imhLow_pos one_pos hτ H.tau_pos) hτ)
    (fun n v => H.imh_im V hτ le_rfl one_pos le_rfl hh v.2.1 v.2.2) L G

end AnisotropicLocalLaws
