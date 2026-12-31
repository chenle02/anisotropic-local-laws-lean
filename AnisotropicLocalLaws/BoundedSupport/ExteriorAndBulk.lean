import AnisotropicLocalLaws.BoundedSupport.FromGrid
import AnisotropicLocalLaws.Dyson.ModelPerturbation

/-! # Local laws from uniform scalar stability

`Model.local_law_dom_iii` obtains domain local laws from imaginary-part comparisons.
`Model.local_law_out` specializes these estimates to exterior domains.
`Model.local_law_dom_D` uses a positive lower bound on the scalar stability factor.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- **The choice of `λ₁`**: for `c > 0`, a radius `r > 0` and any `Lc`, `K`, there are `L ≥ 1, Lc,
K`
and `0 < λ ≤ r` with `2L¹²λ ≤ c/2`. -/
theorem radius_choice {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (Lc K : ℝ) :
    ∃ L lam : ℝ, 1 ≤ L ∧ Lc ≤ L ∧ K ≤ L ∧ 0 < lam ∧ lam ≤ r ∧ 2 * L ^ 12 * lam ≤ c / 2 := by
  set L := max 1 (max Lc K)
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  refine ⟨L, min r (c / (4 * L ^ 12)), hL, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), lt_min hr (by positivity), min_le_left _ _, ?_⟩
  calc 2 * L ^ 12 * min r (c / (4 * L ^ 12)) ≤ 2 * L ^ 12 * (c / (4 * L ^ 12)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = c / 2 := by field_simp; ring

section Laws
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- On a vertically closed domain, scalar imaginary-part bounds and vertical
monotonicity give local laws with constant stability scale. -/
theorem Model.local_law_dom_iii {χ : ℕ → ℝ} {C4 cχ τ c : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hc : 0 < c) {S : ℕ → Set ℂ} (V : VertDom τ S) {N : ℕ} {φ : ∀ n, DomLab N S n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n, N ≤ n → ∀ w ∈ S n, cm * w.im ≤ (mdet (B n) (A n) w).im)
    (hmono : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im →
      (mdet (B n) (A n) w').im / w'.im ≤ (mdet (B n) (A n) w).im / w.im)
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ n, N ≤ n → ∀ w ∈ S n, (w - phi (A n) (mdet (B n) (A n) w)).im ≤ C * w.im) :
    DomLaw μ p B A Z χ (fun _ _ => 1) N S := by
  have hK0 : 0 < K := by linarith [H.one_le]
  have hκm : 0 < 1 / K := one_div_pos.mpr hK0
  have hr : 0 < 1 / (4 * K ^ 5) := by positivity
  have hmlip := fun n (hn : N ≤ n) w (hw : w ∈ S n) w' (hw' : w' ∈ S n) =>
    H.hmlip_K n ⟨w, hn, hw⟩ ⟨w', hn, hw'⟩
  have hmκ := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hmκ_top n ⟨w, hn, hw⟩
  have hmY := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hmY_sq n ⟨w, hn, hw⟩
  have hpert := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hpert_of_le le_rfl n ⟨w, hn, hw⟩
  obtain ⟨δ₀, hδ₀, hδ6, hsδ⟩ := slab_exponent hτ0 hc hχ
  obtain ⟨M, hM, hNM, -⟩ := exists_gridOK hτ0 hτ1 N one_pos
  obtain ⟨L, lam, hL1, hLL, hKL, hlam0, hlamr, hlam⟩ :=
    radius_choice (one_div_pos.mpr hC0) hr (2 * K) K
  have hY : ∀ k n (u : Lev M S δ₀ k n), (mdet (B n) (A n) u.1).im ≤ max (K ^ 2) 0 := fun k n u =>
    (Complex.im_le_norm _).trans ((hmY n (hNM.trans u.2.1) _ u.2.2.1).trans (le_max_left _ _))
  refine law_of_levels hτ0.le V hδ₀ hM.1 (fun _ _ => 1) ?_
  exact Model.local_law_slabs_iii (U := fun k n => Lev M S δ₀ k n) (z := fun k n u => u.1)
    (fun k => H.comap (fun n (u : Lev M S δ₀ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩))
    (E.withExp hδ₀) hδ₀ hδ6 (le_max_right (K ^ 2) 0) hτ1.le
    (fun k => Eventually.of_forall fun n u => lev_low V u)
    (fun k => Eventually.of_forall fun n u => lev_im_inv hτ0.le hM.1 V u) hY hχ hsδ
    (fun n u => lev_zero_im u) (fun k n => levTp hδ₀.le hM V) (fun k n => levTop)
    (fun k n u => levTp_re hδ₀.le hM V u) (fun k n u => levTp_im hδ₀.le hM V u)
    (fun k n u => levTp_ratio hδ₀.le hM V u) (fun k n u => levTp_top hδ₀.le hM V u)
    (L := fun k n u => levSeg hM.1 V u) (fun k => levSeg_card_le hτ0.le hM.1 V k) hcm
    (fun k n u => him n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n w w' => hmono n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1)
    (le_max_right (K ^ 2) 0) (fun k n u => by rw [mul_one]; exact hY k n u)
    (fun k n => levPred hM.1 V) (fun k n u => self_mem_levSeg hM.1 V u)
    (fun k n u w => levSeg_subset hM.1 V u w) (fun k n w w' => levSeg_high hM.1 V w w')
    (fun k n u w => levPred_spec hδ₀.le hM V u w) hK0.le
    (fun k n w w' => hmlip n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1)
    (fun k n u => levSeq hM.1 V u) (fun k n u => levJ τ u)
    (fun k n u j _ => levSeq_mem hM.1 V u j) (fun k n u => levSeq_last hM.1 V u)
    (fun k n u => levSeq_top hM V u) (s := fun _ n => (n : ℝ) ^ (-3 : ℝ))
    (fun k n u j hj => levSeq_gap hτ0.le hM.1 V u hj) hκm
    (fun k n u => hmκ n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n u => hmY n (hNM.trans u.2.1) _ u.2.2.1) hC0 hL1 hKL hlam0
    (fun k n u => hC n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n u v hv hvl => by
      obtain ⟨h1, h2⟩ := hpert n (hNM.trans u.2.1) _ u.2.2.1 v hv (hvl.trans hlamr)
      exact ⟨h1.trans hLL, h2.trans hLL⟩)
    hlam (fun k => gap_small _ (half_pos hlam0))

/-- On an exterior domain, the stated scalar imaginary-part comparisons and
monotonicity give the anisotropic and two averaged local-law estimates. -/
theorem Model.local_law_out {χ : ℕ → ℝ} {C4 cχ τ τA τ' c : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hc : 0 < c) (Atoms Supp : ℕ → Set ℝ) {N : ℕ}
    {φ : ∀ n, DomLab N (ThetaOutN τ τA τ' Atoms Supp) n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N (ThetaOutN τ τA τ' Atoms Supp) n) => u.1) φ K)
    (E : Entries μ p Z χ C4 cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n, N ≤ n → ∀ w ∈ ThetaOutN τ τA τ' Atoms Supp n,
      cm * w.im ≤ (mdet (B n) (A n) w).im)
    (hmono : ∀ n, N ≤ n → ∀ w ∈ ThetaOutN τ τA τ' Atoms Supp n,
      ∀ w' ∈ ThetaOutN τ τA τ' Atoms Supp n, w.re = w'.re → w.im ≤ w'.im →
      (mdet (B n) (A n) w').im / w'.im ≤ (mdet (B n) (A n) w).im / w.im)
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ n, N ≤ n → ∀ w ∈ ThetaOutN τ τA τ' Atoms Supp n,
      (w - phi (A n) (mdet (B n) (A n) w)).im ≤ C * w.im) :
    DomLaw μ p B A Z χ (fun _ _ => 1) N (ThetaOutN τ τA τ' Atoms Supp) :=
  H.local_law_dom_iii hτ0 hτ1 hc (vertDom_out τ τA τ' Atoms Supp) E hχ hcm him hmono hC0 hC

/-- A uniform positive lower bound on the scalar stability factor gives local laws
with constant stability scale on a vertically closed domain. -/
theorem Model.local_law_dom_D {χ : ℕ → ℝ} {C4 cχ τ c : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hc : 0 < c) {S : ℕ → Set ℂ} (V : VertDom τ S) {N : ℕ} {φ : ∀ n, DomLab N S n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n, N ≤ n → ∀ w ∈ S n, cm * w.im ≤ (mdet (B n) (A n) w).im)
    (hmono : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im →
      (mdet (B n) (A n) w').im / w'.im ≤ (mdet (B n) (A n) w).im / w.im)
    {cD : ℝ} (hcD : 0 < cD)
    (hD : ∀ n, N ≤ n → ∀ w ∈ S n, cD ≤ ‖1 - Sfac1 (B n) (A n) w (mdet (B n) (A n) w)
      (mdet (B n) (A n) w) * Sfac2 (A n) (mdet (B n) (A n) w) (mdet (B n) (A n) w)‖) :
    DomLaw μ p B A Z χ (fun _ _ => 1) N S := by
  have hK0 : 0 < K := by linarith [H.one_le]
  have hκm : 0 < 1 / K := one_div_pos.mpr hK0
  have hr : 0 < 1 / (4 * K ^ 5) := by positivity
  have hmlip := fun n (hn : N ≤ n) w (hw : w ∈ S n) w' (hw' : w' ∈ S n) =>
    H.hmlip_K n ⟨w, hn, hw⟩ ⟨w', hn, hw'⟩
  have hmκ := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hmκ_top n ⟨w, hn, hw⟩
  have hmY := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hmY_sq n ⟨w, hn, hw⟩
  have hpert := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hpert_of_le le_rfl n ⟨w, hn, hw⟩
  obtain ⟨δ₀, hδ₀, hδ6, hsδ⟩ := slab_exponent hτ0 hc hχ
  obtain ⟨M, hM, hNM, -⟩ := exists_gridOK hτ0 hτ1 N one_pos
  obtain ⟨L, lam, hL1, hLL, hKL, hlam0, hlamr, hlam⟩ := radius_choice hcD hr (2 * K) K
  have hY : ∀ k n (u : Lev M S δ₀ k n), (mdet (B n) (A n) u.1).im ≤ max (K ^ 2) 0 := fun k n u =>
    (Complex.im_le_norm _).trans ((hmY n (hNM.trans u.2.1) _ u.2.2.1).trans (le_max_left _ _))
  have H' : ∀ k, Model μ p B A Z (fun n (u : Lev M S δ₀ k n) => u.1)
      (fun n u => φ n ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩) K := fun k =>
    H.comap (fun n (u : Lev M S δ₀ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩)
  refine law_of_levels hτ0.le V hδ₀ hM.1 (fun _ _ => 1) ?_
  exact Model.local_law_slabs (U := fun k n => Lev M S δ₀ k n) (z := fun k n u => u.1) H'
    (E.withExp hδ₀) hδ₀ hδ6 (le_max_right (K ^ 2) 0) hτ1.le
    (fun k => Eventually.of_forall fun n u => lev_low V u)
    (fun k => Eventually.of_forall fun n u => lev_im_inv hτ0.le hM.1 V u) hY hχ hsδ
    (fun n u => lev_zero_im u) (fun k n => levTp hδ₀.le hM V) (fun k n => levTop)
    (fun k n u => levTp_re hδ₀.le hM V u) (fun k n u => levTp_im hδ₀.le hM V u)
    (fun k n u => levTp_ratio hδ₀.le hM V u) (fun k n u => levTp_top hδ₀.le hM V u)
    (L := fun k n u => levSeg hM.1 V u) (g := fun _ _ _ => 1) (C0 := 4 / cD)
    (fun k => (H' k).gstab_of_D (fun n u => levSeg hM.1 V u) (fun n u => levSeq hM.1 V u)
      (fun n u => levJ τ u) (fun n u j _ => levSeq_mem hM.1 V u j)
      (fun n u => levSeq_last hM.1 V u) (fun n u => levSeq_top hM V u)
      (s := fun n => (n : ℝ) ^ (-3 : ℝ))
      (fun n u j hj => levSeq_gap hτ0.le hM.1 V u hj) hK0.le
      (fun n w w' => hmlip n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1) hκm
      (fun n u => hmκ n (hNM.trans u.2.1) _ u.2.2.1)
      (fun n u => hmY n (hNM.trans u.2.1) _ u.2.2.1) hcD hL1 hKL hlam0
      (fun n u => hD n (hNM.trans u.2.1) _ u.2.2.1)
      (fun n u v hv hvl => by
        obtain ⟨h1, h2⟩ := hpert n (hNM.trans u.2.1) _ u.2.2.1 v hv (hvl.trans hlamr)
        exact ⟨h1.trans hLL, h2.trans hLL⟩)
      hlam (gap_small _ (half_pos hlam0)))
    (by positivity) (fun k => levSeg_card_le hτ0.le hM.1 V k) (fun _ _ _ => zero_le_one) hcm
    (fun k n u => him n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n w w' => hmono n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1)
    (le_max_right (K ^ 2) 0) (fun k n u => by rw [mul_one]; exact hY k n u)
    (fun k n => levPred hM.1 V) (fun k n u => self_mem_levSeg hM.1 V u)
    (fun k n u w => levSeg_subset hM.1 V u w) (fun k n w w' => levSeg_high hM.1 V w w')
    (fun k n u w => levPred_spec hδ₀.le hM V u w) hK0.le
    (fun k n w w' => hmlip n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1)

end Laws

end AnisotropicLocalLaws
