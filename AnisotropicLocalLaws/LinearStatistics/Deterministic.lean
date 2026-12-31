import AnisotropicLocalLaws.LinearStatistics.Atoms
import AnisotropicLocalLaws.LinearStatistics.Rate
import AnisotropicLocalLaws.LinearStatistics.TestFunctions

/-! # Deterministic linear-statistics estimates

`lss_away_det` bounds a centered eigenvalue statistic from resolvent estimates
when the test function is constant near the atoms and the eigenvalues stay near the support.
`lss_near_det` controls the part near atoms using singleton mass domination
and a nonnegative cutoff.
-/

open MeasureTheory Filter Set Topology Metric
open scoped Matrix BigOperators

namespace AnisotropicLocalLaws

section Away
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- A smooth cutoff, spectral confinement, averaged transform bounds, and a bound
for Im m give the displayed linear-statistics estimate for functions constant near atoms. -/
theorem lss_away_det (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) {δ L K D τA η₀ a C c : ℝ} {At : Set ℝ} {f ψ : ℝ → ℝ}
    (hL : 0 ≤ L) (hN : thickening δ (detLaw B A).support ⊆ Icc (-L) L)
    (hD : 1 ≤ D) (hψ : ContDiff ℝ 2 ψ) (h01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ1 : ∀ x ∈ thickening (δ / 2) (detLaw B A).support, ψ x = 1) (hδ : 0 < δ)
    (hψs : tsupport ψ ⊆ thickening δ (detLaw B A).support)
    (d1 : ∀ x, |deriv ψ x| ≤ D) (d2 : ∀ x, |deriv (deriv ψ) x| ≤ D)
    (hsp : ∀ j, hH.eigenvalues j ∈ thickening (δ / 2) (detLaw B A).support)
    (hf : LssClass (detLaw B A).support δ K f) (hK : 0 ≤ K) (hcK : |c| ≤ K)
    (hfc : ∀ x ∈ thickening δ (detLaw B A).support, x ∈ thickening τA At → f x = c)
    (h0 : 0 < η₀) (h1 : η₀ ≤ 1) (ha0 : 0 ≤ a) (hC0 : 0 ≤ C)
    (ha : ∀ x ∈ thickening δ (detLaw B A).support, x ∉ thickening τA At → ∀ η ∈ Icc η₀ 2,
      ‖mn B A ⟨x, η⟩ Z - mdet B A ⟨x, η⟩‖ ≤ a / η)
    (hC : ∀ x ∈ thickening δ (detLaw B A).support, x ∉ thickening τA At →
      (mdet B A ⟨x, η₀⟩).im ≤ C) :
    Real.pi * |∑ j, f (hH.eigenvalues j) - Fintype.card p * ∫ x, f x ∂(detLaw B A)| ≤
      2 * L * (5 * K * D) * Fintype.card n * (a * (4 + Real.log (1 / η₀)) + 2 * C * η₀ ^ 2) := by
  set F := detLaw B A with hF
  set N := thickening δ F.support with hNd
  have hNo : IsOpen N := isOpen_thickening
  have hKD : K ≤ K * D := le_mul_of_one_le_right hK hD
  have du : ∀ x, deriv (fun y => f y - c) x = deriv f x := fun x => deriv_sub_const c
  have ddu : deriv (fun y => f y - c) = deriv f := funext du
  obtain ⟨g2, gb⟩ := lss_mul_cutoff (u := fun y => f y - c) (v := ψ) (a0 := 2 * K) (a1 := K)
    (a2 := K) (D := D) hNo (by linarith) hK hK (by linarith) (hf.smooth.sub contDiffOn_const) hψ hψs
    (fun x hx => (abs_sub _ _).trans (by linarith [hf.bound0 x hx]))
    (fun x hx => by rw [du]; exact hf.bound1 x hx)
    (fun x hx => by rw [ddu]; exact hf.bound2 x hx)
    (fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2) d1 d2
  set g : ℝ → ℝ := fun y => (f y - c) * ψ y with hg
  have gS : tsupport g ⊆ {x | x ∈ N ∧ x ∉ thickening τA At} := by
    have h2 : tsupport g ⊆ tsupport ψ ∩ (thickening τA At)ᶜ := by
      refine closure_minimal (fun x hx => ?_)
        ((isClosed_tsupport ψ).inter isOpen_thickening.isClosed_compl)
      have hx1 : ψ x ≠ 0 := right_ne_zero_of_mul hx
      have hx2 : f x - c ≠ 0 := left_ne_zero_of_mul hx
      have hx3 := subset_tsupport ψ hx1
      exact ⟨hx3, fun h => hx2 (sub_eq_zero.mpr (hfc x (hψs hx3) h))⟩
    exact fun x hx => ⟨hψs (h2 hx).1, (h2 hx).2⟩
  have key := hs_rate_model hB hA Z hH (g := g) (L := L) (K := 5 * K * D) (a := a) (C := C) g2 gS
    (fun x hx => hN hx.1) hL (fun x => (gb x).1.trans (by linarith))
    (fun x => (gb x).2.1.trans (by linarith))
    (fun x => (gb x).2.2.trans (by linarith)) h0 h1 ha0 hC0 (fun x hx => ha x hx.1 hx.2)
    fun x hx => hC x hx.1 hx.2
  have gc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) fun x hx => hN (gS hx).1
  have gi : Integrable g F := g2.continuous.integrable_of_hasCompactSupport gc
  have e1 : ∑ j, f (hH.eigenvalues j) = ∑ j, g (hH.eigenvalues j) + Fintype.card p * c := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
    simp only [hψ1 _ (hsp j), mul_one, sub_add_cancel]
  have e2 : ∫ x, f x ∂F = ∫ x, g x ∂F + c := by
    have h3 : ∫ x, f x ∂F = ∫ x, (g x + c) ∂F := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.support_mem_ae (μ := F)] with x hx
      rw [hg]
      simp only [hψ1 _ (self_subset_thickening (by linarith) _ hx), mul_one, sub_add_cancel]
    rw [h3, integral_add gi (integrable_const c), integral_const, probReal_univ, one_smul]
  have e3 : ∑ j, f (hH.eigenvalues j) - Fintype.card p * ∫ x, f x ∂F =
      ∑ j, g (hH.eigenvalues j) - Fintype.card p * ∫ x, g x ∂F := by rw [e1, e2]; ring
  rw [e3]
  exact key

end Away

/-- If F is carried by finitely many atoms inside U and their masses are dominated
by M, then a nonnegative cutoff b supported in U gives
`|∫ fb dM - ∫ fb dF| ≤ K (∫ b dM - ∫ b dF)` when `|f| ≤ K` on U. -/
theorem lss_near_det {F M : Measure ℝ} [IsFiniteMeasure F] [IsFiniteMeasure M] {U : Set ℝ}
    {atoms : Finset ℝ} (hF : F (U \ atoms) = 0)
    (hFM : ∀ γ ∈ atoms, F {γ} ≤ M {γ}) {f b : ℝ → ℝ} {K : ℝ} (hb0 : ∀ x, 0 ≤ b x)
    (hbU : ∀ x, x ∉ U → b x = 0) (hfK : ∀ x ∈ U, |f x| ≤ K)
    (bF : Integrable b F) (bM : Integrable b M) (hF1 : Integrable (fun x => f x * b x) F)
    (hM1 : Integrable (fun x => f x * b x) M) :
    |∫ x, f x * b x ∂M - ∫ x, f x * b x ∂F| ≤ K * (∫ x, b x ∂M - ∫ x, b x ∂F) := by
  have hle : F.restrict U ≤ M.restrict U := by
    classical
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    set T := atoms.filter fun γ => γ ∈ s ∩ U with hT
    have h1 : s ∩ U ⊆ (T : Set ℝ) ∪ U \ atoms := fun x hx => by
      by_cases h : x ∈ atoms
      · exact Or.inl (by rw [hT, Finset.coe_filter]; exact ⟨h, hx⟩)
      · exact Or.inr ⟨hx.2, h⟩
    have h2 : (T : Set ℝ) ⊆ s ∩ U := fun x hx => by
      rw [hT, Finset.coe_filter] at hx; exact hx.2
    calc F (s ∩ U) ≤ F T + F (U \ atoms) := (measure_mono h1).trans (measure_union_le _ _)
      _ = ∑ γ ∈ T, F {γ} := by rw [hF, add_zero, sum_measure_singleton]
      _ ≤ ∑ γ ∈ T, M {γ} := Finset.sum_le_sum fun γ hγ => hFM γ (Finset.mem_filter.mp hγ).1
      _ = M T := sum_measure_singleton
      _ ≤ M (s ∩ U) := measure_mono h2
  set ρ := M.restrict U - F.restrict U with hρ
  have hadd : ρ + F.restrict U = M.restrict U := Measure.sub_add_cancel_of_le hle
  have hρle : ρ ≤ M.restrict U := Measure.sub_le
  have split : ∀ h : ℝ → ℝ, (∀ x, x ∉ U → h x = 0) → Integrable h F → Integrable h M →
      ∫ x, h x ∂M - ∫ x, h x ∂F = ∫ x, h x ∂ρ := fun h h0 h1 h2 => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := F) h0, ← hadd,
      integral_add_measure (Integrable.mono_measure (ν := M.restrict U) h2.restrict hρle)
        h1.restrict,
      add_sub_cancel_right]
  rw [split _ (fun x hx => by rw [hbU x hx, mul_zero]) hF1 hM1, split b hbU bF bM,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _)
    ((Integrable.mono_measure (ν := M.restrict U) bM.restrict hρle).const_mul K)
    (Eventually.of_forall fun x => ?_))
  change |f x * b x| ≤ K * b x
  by_cases hx : x ∈ U
  · rw [abs_mul, abs_of_nonneg (hb0 x)]
    exact mul_le_mul_of_nonneg_right (hfK x hx) (hb0 x)
  · simp [hbU x hx]

end AnisotropicLocalLaws
