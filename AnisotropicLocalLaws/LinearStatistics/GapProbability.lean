import AnisotropicLocalLaws.Eigenvalues.CovarianceClass
import AnisotropicLocalLaws.LinearStatistics.GapDeterministic
import AnisotropicLocalLaws.LinearStatistics.GapHighStrip

/-! # A high probability event for gap counts

`gapCount_good_whp` combines spectral confinement with simultaneous averaged
resolvent bounds on high-strip and exterior domains.
The event holds with high probability under the standing assumptions.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator Topology

universe u

namespace AnisotropicLocalLaws

/-- Under the standing assumptions, the event combining spectral confinement
and simultaneous averaged bounds on high-strip and exterior domains has high probability. -/
theorem gapCount_good_whp
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ}
    {τ₀ C4 cχ τ δ ε : ℝ} (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) :
    WHP μ fun n => {ω | GapCountGood (B n) (A n) τ δ ε (Z n ω)} := by
  have hτ1 : τ < 1 := by linarith
  have ht2 : 2 ≤ τ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hτ]
    linarith
  have hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ τ₀⁻¹ * n := Eventually.of_forall H.aspect
  have hrep : ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, 0 < w.im →
      mdet (B n) (A n) w =
        (((Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) : ℝ) : ℂ) *
          AnisotropicLocalLaws.StieltjesTransform.stieltjes (detLaw (B n) (A n)) w := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_, _, -, -⟩ := H.at_size hn
    exact mdet_rep (H.symm_B n) (H.symm_A n)
  have hlip := mdet_lip_of_rep hp (fun n => detLaw (B n) (A n)) hrep
  let S₁ : ℕ → Set ℂ := fun _ => {z | |z.re| ≤ τ⁻¹ ∧ 1 ≤ z.im ∧ z.im ≤ 2}
  let S₂ : ℕ → Set ℂ := fun n => {z | 0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧
    (n : ℝ) ^ (-1 + τ) ≤ z.im ∧ z.im ≤ 2 ∧
      δ / 2 ≤ infDist z.re (detLaw (B n) (A n)).support}
  have law₁ : SDom μ (U := fun n => S₁ n)
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹) := by
    have law := high_strip_average H hτ hτ1
    intro a ha D hD
    filter_upwards [law a ha D hD, eventually_ge_atTop 1] with n hn hn1 z
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlow : (n : ℝ) ^ (-1 + τ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
    exact hn ⟨z.1, hn1, z.2.2.1, z.2.1, hlow.trans z.2.2.1, z.2.2.2.trans ht2⟩
  have law₂ : SDom μ (U := fun n => S₂ n)
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹) := by
    have law := (exterior_local_laws (τA := 0) (Atoms := fun _ => ∅) H hτ hτ1
      (show 0 < δ / 2 by linarith) (show δ / 2 < 1 by linarith)).2
    intro a ha D hD
    filter_upwards [law a ha D hD, eventually_ge_atTop 1] with n hn hn1 z
    apply hn ⟨z.1, hn1, ?_⟩
    refine ⟨⟨z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1.trans ht2, by simp⟩, ?_⟩
    intro x hx
    have hs := z.2.2.2.2.2.trans (infDist_le_dist_of_mem hx)
    simpa only [Real.dist_eq] using hs
  have wh₁ := mn_whp_of_law (Z := Z) (R := τ⁻¹ + 2) H.symm_B H.symm_A hp hlip
    (S := S₁) (by
      filter_upwards [eventually_one_le_natCast] with n hn z hz
      refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 ?_),
        (inv_le_one_of_one_le₀ hn).trans hz.2.1⟩
      rw [abs_of_pos (zero_lt_one.trans_le hz.2.1)]
      exact hz.2.2) law₁ hε
  have wh₂ := mn_whp_of_law (Z := Z) (R := τ⁻¹ + 2) H.symm_B H.symm_A hp hlip
    (S := S₂) (by
      filter_upwards [eventually_one_le_natCast] with n hn z hz
      refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.2.1 ?_),
        (inv_natCast_le_rpow hn hτ.le).trans hz.2.2.1⟩
      rw [abs_of_pos hz.1]
      exact hz.2.2.2.1) law₂ hε
  have whs : WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      infDist x (detLaw (B n) (A n)).support < δ / 2} := by
    intro D hD
    filter_upwards [fixed_distance_uniform_AB H (show 0 < δ / 2 by linarith)
      (show δ / 2 < 1 by linarith) hD, eventually_ge_atTop 1] with n hn hn1
    exact hn (A n) (B n) (H.symm_A n) (H.symm_B n)
      (H.norm_A_low n hn1) (H.norm_A n) (H.norm_B n)
  refine ((whs.inter wh₁).inter wh₂).mono_eventually ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rintro ω ⟨⟨hs, hh⟩, he⟩
  obtain ⟨_, _, -, -⟩ := H.at_size hn
  have hH := physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)
  refine ⟨fun j => ?_, fun z hre hlo hhi => hh z ⟨hre, hlo, hhi⟩,
    fun z h0 hre hlo hhi hdist => he z ⟨h0, hre, hlo, hhi, hdist⟩⟩
  rw [lssEig_eq hH, mem_thickening_iff_infDist_lt
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))]
  apply hs
  rw [add_comm]
  exact (mem_spectrum_iff_eig hH _).mpr ⟨j, rfl⟩

end AnisotropicLocalLaws
