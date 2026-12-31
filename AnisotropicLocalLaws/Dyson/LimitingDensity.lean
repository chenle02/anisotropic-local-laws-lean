import AnisotropicLocalLaws.Dyson.BoundaryValues

/-! # The deterministic density where m is locally bounded

`detLaw_Ioo_local` identifies interval masses with integrals of the boundary density.
`detLaw_restrict_local` gives the corresponding equality of restricted measures.
`detLaw_restrict_bddSet` proves absolute continuity on the open set of local boundedness,
and `detLaw_restrict_of_subset` gives the same density on any subset.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

noncomputable section

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- A bound for `m` on the half-disc of radius `ε` around `E₀` gives local boundedness at
every point of `(E₀ - ε/2, E₀ + ε/2)`. -/
theorem Ioo_subset_bddSet {E₀ ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ z : ℂ, 0 < z.im → ‖z - (E₀ : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M) :
    Ioo (E₀ - ε / 2) (E₀ + ε / 2) ⊆ bddSet B A := by
  intro x hx
  refine ⟨ε / 2, by positivity, M, fun z hz hzx => hM z hz ?_⟩
  have h1 : ‖z - (E₀ : ℂ)‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (E₀ : ℂ)‖ := by
    have h := norm_add_le (z - (x : ℂ)) ((x : ℂ) - (E₀ : ℂ))
    rwa [sub_add_sub_cancel] at h
  have h2 : ‖(x : ℂ) - (E₀ : ℂ)‖ = |x - E₀| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |x - E₀| < ε / 2 := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  linarith

variable [Nonempty p] [Nonempty n]

/-- Stieltjes inversion near a point where `m` is bounded: `F((α, β)) = ∫_α^β ρ`. -/
theorem detLaw_Ioo_local (hB : Bᵀ = B) (hA : Aᵀ = A) {E₀ ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ z : ℂ, 0 < z.im → ‖z - (E₀ : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M) {α β : ℝ}
    (hα : E₀ - ε / 2 < α) (hβ : β < E₀ + ε / 2) :
    detLaw B A (Ioo α β) = ∫⁻ x in Ioo α β, ENNReal.ofReal (rhoDet B A x) := by
  by_cases hαβ : α < β
  swap
  · rw [Ioo_eq_empty hαβ]
    simp
  have hsub := Ioo_subset_bddSet (B := B) (A := A) hε hM
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card p : ℝ) / Fintype.card n := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos hp hn
  have hrep : ∀ w : ℂ, 0 < w.im → mdet B A w = (c : ℂ) * stieltjes (detLaw B A) w := by
    rw [hc]
    exact mdet_rep hB hA
  have hst : ∀ w : ℂ, 0 < w.im →
      (stieltjes (detLaw B A) w).im = c⁻¹ * (mdet B A w).im := by
    intro w hw
    rw [hrep w hw, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  have hconv : ∀ x ∈ Ioo (E₀ - ε / 2) (E₀ + ε / 2), Tendsto (fun η : ℝ =>
      (stieltjes (detLaw B A) ((x : ℂ) + (η : ℂ) * Complex.I)).im) (𝓝[>] 0)
      (𝓝 (Real.pi * rhoDet B A x)) := by
    intro x hx
    have h1 := ((Complex.continuous_im.tendsto _).comp
      (tendsto_mdet_vertical hB hA (hsub hx))).const_mul c⁻¹
    have h3 : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
    have h2 : Real.pi * rhoDet B A x = c⁻¹ * (mBdry B A x).im := by
      unfold rhoDet
      rw [hc, inv_div]
      linear_combination
        ((Fintype.card n : ℝ) * (Fintype.card p : ℝ)⁻¹ * (mBdry B A x).im) * h3
    rw [h2]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη' : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := by simpa using hη
    exact (hst _ hη').symm
  have hbd : ∀ a b, E₀ - ε / 2 < a → b < E₀ + ε / 2 → ∃ C, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Icc a b, |(stieltjes (detLaw B A) ((x : ℂ) + (η : ℂ) * Complex.I)).im| ≤ C := by
    intro a b ha hb
    refine ⟨c⁻¹ * M, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by positivity)] with η hη x hx
    have hη' : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := by simpa using hη.1
    have hz : ‖(x : ℂ) + (η : ℂ) * Complex.I - (E₀ : ℂ)‖ < ε := by
      have e : (x : ℂ) + (η : ℂ) * Complex.I - (E₀ : ℂ) =
          ((x - E₀ : ℝ) : ℂ) + (η : ℂ) * Complex.I := by
        push_cast
        ring
      have h1 : ‖((x - E₀ : ℝ) : ℂ) + (η : ℂ) * Complex.I‖ ≤ |x - E₀| + η := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1]
      have h2 : |x - E₀| < ε / 2 := by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      rw [e]
      linarith [hη.2]
    rw [hst _ hη', abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hM _ hη' hz))
      (inv_pos.mpr hc0).le
  have key := Density.stieltjes_density (detLaw B A) (E₀ - ε / 2) (E₀ + ε / 2)
    (rhoDet B A) hconv hbd α β hα hαβ hβ
  have hIcc : Icc α β ⊆ bddSet B A := fun x hx =>
    hsub ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : IntegrableOn (rhoDet B A) (Ioo α β) volume :=
    ((continuousOn_rhoDet hB hA).mono hIcc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo α β)] rhoDet B A :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      rhoDet_nonneg hB hA (hIcc (Ioo_subset_Icc_self hx))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hαβ.le, ← key,
    ofReal_measureReal (measure_ne_top (detLaw B A) (Ioo α β))]

/-- `F` has density `ρ` on every small interval around a point where `m` is bounded. -/
theorem detLaw_restrict_local (hB : Bᵀ = B) (hA : Aᵀ = A) {E₀ ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ z : ℂ, 0 < z.im → ‖z - (E₀ : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M) {a b : ℝ}
    (ha : E₀ - ε / 2 < a) (hb : b < E₀ + ε / 2) :
    (detLaw B A).restrict (Ioo a b) =
      (volume.withDensity fun x => ENNReal.ofReal (rhoDet B A x)).restrict (Ioo a b) := by
  refine Real.measure_ext_Ioo_rat fun a' b' => ?_
  rw [Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
    Ioo_inter_Ioo, withDensity_apply _ measurableSet_Ioo]
  exact detLaw_Ioo_local hB hA hε hM (ha.trans_le le_sup_right) (inf_le_right.trans_lt hb)

/-- For real symmetric A and B, the deterministic law has density
`ρ(E) = (n/(πp)) Im m(E + i0)` on the open set where m is locally bounded. -/
theorem detLaw_restrict_bddSet (hB : Bᵀ = B) (hA : Aᵀ = A) :
    (detLaw B A).restrict (bddSet B A) =
      (volume.restrict (bddSet B A)).withDensity fun E => ENNReal.ofReal (rhoDet B A E) := by
  rw [← restrict_withDensity (isOpen_bddSet (B := B) (A := A)).measurableSet]
  obtain ⟨S, hS⟩ : ∃ S : Set (ℚ × ℚ), ∀ q : ℚ × ℚ, q ∈ S ↔
      (Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ bddSet B A ∧
        (detLaw B A).restrict (Ioo (q.1 : ℝ) (q.2 : ℝ)) =
          (volume.withDensity fun x => ENNReal.ofReal (rhoDet B A x)).restrict
            (Ioo (q.1 : ℝ) (q.2 : ℝ))) := ⟨{q | _}, fun q => Iff.rfl⟩
  have hU : bddSet B A = ⋃ q ∈ S, Ioo (q.1 : ℝ) (q.2 : ℝ) := by
    apply Subset.antisymm
    · rintro E ⟨ε, hε, M, hM⟩
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show E - ε / 2 < E by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show E < E + ε / 2 by linarith)
      refine mem_iUnion₂.mpr ⟨(a, b), (hS (a, b)).mpr
        ⟨fun x hx => Ioo_subset_bddSet hε hM ⟨ha1.trans hx.1, hx.2.trans hb2⟩,
          detLaw_restrict_local hB hA hε hM ha1 hb2⟩, ha2, hb1⟩
    · exact iUnion₂_subset fun q hq => ((hS q).mp hq).1
  rw [hU]
  exact (Measure.restrict_biUnion_congr S.to_countable).mpr fun q hq => ((hS q).mp hq).2

/-- The deterministic law has density ρ on any subset where m is locally bounded. -/
theorem detLaw_restrict_of_subset (hB : Bᵀ = B) (hA : Aᵀ = A) {S : Set ℝ}
    (hS : S ⊆ bddSet B A) :
    (detLaw B A).restrict S =
      (volume.restrict S).withDensity fun E => ENNReal.ofReal (rhoDet B A E) := by
  rw [← Measure.restrict_restrict_of_subset (μ := detLaw B A) hS, detLaw_restrict_bddSet hB hA,
    restrict_withDensity', Measure.restrict_restrict_of_subset hS]

end AnisotropicLocalLaws
