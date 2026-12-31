import AnisotropicLocalLaws.LocalLaw.AveragedEdgeAndExterior
import AnisotropicLocalLaws.LocalLaw.EventualRegularity

/-! # Deterministic bounds beyond one regular edge

`oneSided_infDist_right` computes support distance beyond its greatest point.
`ModelSeq.oneSided_data` constructs edge data from a regular edge in a model sequence.
`oneSided_right_location` assigns an edge or exterior domain and gives deterministic
resolvent and imaginary-part bounds to the right of a regular greatest support point.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- To the right of the greatest support point e, the distance to the support is E - e. -/
theorem oneSided_infDist_right {F : Measure ℝ} {e E : ℝ}
    (hm : IsGreatest F.support e) (hE : e ≤ E) : Metric.infDist E F.support = E - e := by
  apply le_antisymm
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hE)] using
      (Metric.infDist_le_dist_of_mem (x := E) hm.1)
  · rw [Metric.le_infDist ⟨e, hm.1⟩]
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hm.2 ht])]
    linarith [hm.2 ht]

/-- A model sequence and a regular edge at a positive size give EdgeData at that size. -/
theorem ModelSeq.oneSided_data {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ e he : ℝ}
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (hR : IsRegularEdge (B n) (A n) τ e he) :
    EdgeData (B n) (A n) τ₀ τ e he := by
  obtain ⟨_, _, hlo, hup⟩ := H.at_size hn
  exact ⟨H.symm_B n, H.symm_A n, H.tau_pos, H.tau_lt.le, hτ, hτ1,
    by rw [← norm_cx]; exact H.norm_A n,
    by rw [← norm_cx]; exact H.norm_B n, hlo, hup, hR⟩

section Matrix
variable {q m : ℕ} {B : Matrix (Fin q) (Fin q) ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
  {τ₀ τ e he : ℝ}

/-- Near a regular edge and outside the support, bound M and R and compare Im m
with `Im z / √(|Re z - e| + Im z)`. -/
theorem oneSided_edge_im (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (h' : 0 < τ')
    (hτ' : τ' ≤ edgeTau τ₀ τ) {z : ℂ} (hz : z ∈ ThetaEdge τ τ' e)
    (hE : z.re ∉ (detLaw B A).support) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ edgeCM τ₀ τ ∧
      edgeClo τ₀ τ * (z.im / √(|z.re - e| + z.im)) ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ edgeCup τ₀ τ * (z.im / √(|z.re - e| + z.im)) := by
  obtain ⟨hp, hn⟩ := H.nonempty
  obtain ⟨h1, -, -, h4⟩ := (regular_edge_bounds H H.isSpec).2.1 τ' h' hτ' z hz
  exact ⟨h1, (h4 hE).1⟩

/-- On an exterior domain, edge data give bounds on M and R and compare Im m with Im z. -/
theorem oneSided_out_im (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (h' : 0 < τ')
    (h1' : τ' ≤ 1) {z : ℂ} (hz : z ∈ ThetaOut (detLaw B A) τ τ') :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ Kext τ τ₀ τ' ∧
      τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ τ₀⁻¹ / τ' ^ 2 * z.im := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hF : IsLimitLaw B A (detLaw B A) :=
    ⟨inferInstance, fun z hz => mdet_eq_detLaw H.symm_B H.symm_A hz⟩
  have h := bulk_ext_bounds_ii H.symm_B H.symm_A hF H.tau_pos H.tau_le H.tau0_pos H.tau0_le h' h1'
    (by rw [norm_cx]; exact H.norm_A) (by rw [norm_cx]; exact H.norm_B)
    H.aspect_low H.aspect_up z hz
  exact ⟨h.1, h.2.2⟩

/-- A spectral point to the right of a regular greatest support point lies in an edge
or exterior domain with weight at least √κ̂, bounded resolvents and
`Im m` comparable to `Im z / √(κ̂ + Im z)`. -/
theorem oneSided_right_location (H : EdgeData B A τ₀ τ e he)
    (hm : IsGreatest (detLaw B A).support e) {ε : ℝ} {z : ℂ}
    (hz : z ∈ allEps ∅ τ 1 ε m) (hE : e < z.re) :
    (∃ c, z ∈ subDom (detLaw B A) ∅ (fun _ : Unit => e) (fun _ : Unit => e)
        τ (tauP τ₀ τ 1) 1 ε m c ∧
      √(kapHat (detLaw B A) (tauP τ₀ τ 1) z.re) ≤
        subG (fun _ : Unit => e) (fun _ : Unit => e) c z) ∧
    (olocLo τ₀ τ (tauP τ₀ τ 1) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ 1) z.re + z.im)) ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ olocUp τ₀ τ (tauP τ₀ τ 1) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ 1) z.re + z.im))) ∧
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ olocCM τ₀ τ (tauP τ₀ τ 1) := by
  have hη := allEps_im_pos hz
  have h' := tauP_pos H.tau0_pos H.tau_pos zero_lt_one
  have h1' : tauP τ₀ τ 1 ≤ 1 := tauP_le_one H.tau0_pos H.tau_pos H.tau_le
  have hsupp : z.re ∉ (detLaw B A).support := fun hs => (hm.2 hs).not_gt hE
  have hd := oneSided_infDist_right hm hE.le
  have hab : |z.re - e| = Metric.infDist z.re (detLaw B A).support := by
    rw [hd, abs_of_pos (sub_pos.mpr hE)]
  set τ' := tauP τ₀ τ 1
  set κ := Metric.infDist z.re (detLaw B A).support
  rcases lt_or_ge κ τ' with h | h
  · have hg : √(kapHat (detLaw B A) τ' z.re) ≤
        subG (fun _ : Unit => e) (fun _ : Unit => e) (some (true, ())) z := by
      change √(min κ τ') ≤ √(|z.re - e| + z.im)
      rw [min_eq_left h.le, hab]
      exact Real.sqrt_le_sqrt (by linarith)
    refine ⟨⟨some (true, ()), ⟨hz, ?_⟩, hg⟩, ?_⟩
    · change |z.re - e| ≤ τ'
      exact hab.le.trans h.le
    obtain ⟨b1, b2, b3⟩ := oneSided_edge_im H h' (min_le_right _ _)
      (z := z) ⟨hz.2.1, hab.le.trans h.le, hη, hz.2.2.2.2⟩ hsupp
    rw [hab] at b2 b3
    rw [kapHat, min_eq_left h.le]
    have hX : 0 ≤ z.im / √(κ + z.im) := div_nonneg hη.le (Real.sqrt_nonneg _)
    exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hX).trans b2,
      b3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)⟩, b1.trans (le_max_left _ _)⟩
  · have hg : √(kapHat (detLaw B A) τ' z.re) ≤
        subG (fun _ : Unit => e) (fun _ : Unit => e) none z := by
      rw [subG, kapHat, min_eq_right h]
      exact Real.sqrt_le_one.mpr h1'
    refine ⟨⟨none, ⟨hz, h⟩, hg⟩, ?_⟩
    obtain ⟨b1, b2, b3⟩ := oneSided_out_im H h' h1' (z := z) ⟨hz.2.1, h, hη, hz.2.2.2.2⟩
    rw [kapHat, min_eq_right h]
    set S := √(τ' + z.im)
    have hS0 : 0 < S := Real.sqrt_pos.mpr (by linarith)
    have hS1 : √τ' ≤ S := Real.sqrt_le_sqrt (by linarith)
    have hS2 : S ≤ √(τ' + τ⁻¹) := Real.sqrt_le_sqrt (by linarith [hz.2.2.2.2])
    have hX : 0 ≤ z.im / S := div_nonneg hη.le hS0.le
    have e1 : z.im = S * (z.im / S) := by field_simp
    have h0 := H.tau0_pos
    have hH := imhH_pos H.tau_pos h0
    refine ⟨⟨?_, ?_⟩, b1.trans (le_max_right _ _)⟩
    · calc _ ≤ τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * √τ' * (z.im / S) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hX
        _ ≤ τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * S * (z.im / S) := by gcongr
        _ = τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im := by rw [mul_assoc, ← e1]
        _ ≤ _ := b2
    · calc _ ≤ τ₀⁻¹ / τ' ^ 2 * z.im := b3
        _ = τ₀⁻¹ / τ' ^ 2 * S * (z.im / S) := by rw [mul_assoc, ← e1]
        _ ≤ τ₀⁻¹ / τ' ^ 2 * √(τ' + τ⁻¹) * (z.im / S) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hX

end Matrix

end AnisotropicLocalLaws
