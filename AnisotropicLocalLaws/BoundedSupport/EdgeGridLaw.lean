import AnisotropicLocalLaws.BoundedSupport.EdgeGrid

/-! # A local law from quadratic stability on an edge domain

`Model.local_law_dom_edge` proves local laws with stability scale √(|E - e| + η).
It uses quadratic coordinate bounds near the edge and a stability-factor lower bound
away from it, together with bounds on coordinate changes along vertical grids.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Laws
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- Quadratic stability near an edge, a stability-factor lower bound away from it,
and the stated vertical comparison bounds give the three local-law estimates on the domain. -/
theorem Model.local_law_dom_edge {χ : ℕ → ℝ} {C4 cχ τ τ' c a : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1) {S : ℕ → Set ℂ} (V : VertDom τ S) (e : ℕ → ℝ)
    (hκ : ∀ n, ∀ w ∈ S n, |w.re - e n| ≤ τ') {N : ℕ} {φ : ∀ n, DomLab N S n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n, N ≤ n → ∀ w ∈ S n, cm * w.im ≤ (mdet (B n) (A n) w).im)
    (hmono : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im →
      (mdet (B n) (A n) w').im / w'.im ≤ (mdet (B n) (A n) w).im / w.im)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hmg : ∀ n, N ≤ n → ∀ w ∈ S n, (mdet (B n) (A n) w).im ≤ Cg * gEdge e n w)
    {cD : ℝ} (hcD : 0 < cD)
    (hD : ∀ n, N ≤ n → ∀ w ∈ S n, a ≤ |w.re - e n| ∨ a ≤ w.im →
      cD ≤ ‖1 - Sfac1 (B n) (A n) w (mdet (B n) (A n) w) (mdet (B n) (A n) w) *
        Sfac2 (A n) (mdet (B n) (A n) w) (mdet (B n) (A n) w)‖)
    (Pf : ℕ → ℂ → ℂ → ℂ) (Qf : ℕ → ℂ → ℂ) {Γ c8 c3 lam2 δmax cQ cg : ℝ} {εP εQ : ℕ → ℝ}
    (hlam2 : 0 < lam2) (hδmax : 0 < δmax) (hcQ : 0 < cQ)
    (hEQ : ∀ n, N ≤ n → ∀ w ∈ S n, nearE e a n w → ∀ (v : ℂ) (δ' : ℝ), 0 < v.im → 0 ≤ δ' →
      δ' ≤ δmax → ‖v - mdet (B n) (A n) w‖ ≤ lam2 → ‖Resid (B n) (A n) v w‖ ≤ δ' →
      ‖Pf n w v - Qf n w‖ * ‖Pf n w v + Qf n w‖ ≤ Γ * δ' ∧
        ‖v - mdet (B n) (A n) w‖ ≤ c8 * ‖Pf n w v - Qf n w‖ + δ' ∧
        ‖Pf n w v - Qf n w‖ ≤ c3 * ‖v - mdet (B n) (A n) w‖)
    (hPmove : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, nearE e a n w → nearE e a n w' →
      w'.re = w.re → w'.im ≤ w.im → ‖w' - w‖ ≤ mesh n → ∀ v v' : ℂ, 0 < v.im → 0 < v'.im →
      ‖v - mdet (B n) (A n) w‖ ≤ lam2 → ‖v' - mdet (B n) (A n) w'‖ ≤ lam2 →
      ‖v' - v‖ ≤ K * (n : ℝ) ^ (-3 : ℝ) → ‖Pf n w' v' - Pf n w v‖ ≤ εP n)
    (hQmove : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, nearE e a n w → nearE e a n w' →
      w'.re = w.re → w'.im ≤ w.im → ‖w' - w‖ ≤ mesh n →
      ‖Qf n w' - Qf n w‖ ≤ εQ n ∧ ‖Qf n w'‖ ≤ ‖Qf n w‖)
    (hε : ∀ᶠ n : ℕ in atTop, 2 * (εP n + εQ n) ≤ 1)
    (hQpos : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S n, nearE e a n w →
      0 < ‖Qf n w‖ ∧ 2 * (εP n + εQ n) ≤ ‖Qf n w‖)
    (hQ1 : ∀ n, N ≤ n → ∀ w ∈ S n, nearE e a n w → a ≤ w.im → cQ ≤ ‖Qf n w‖)
    (hgQ : ∀ n, N ≤ n → ∀ w ∈ S n, nearE e a n w → gEdge e n w ≤ cg * ‖Qf n w‖) :
    DomLaw μ p B A Z χ (gEdge e) N S := by
  have hK0 : 0 < K := by linarith [H.one_le]
  have hκm : 0 < 1 / K := one_div_pos.mpr hK0
  have hr : 0 < 1 / (4 * K ^ 5) := by positivity
  have hmlip := fun n (hn : N ≤ n) w (hw : w ∈ S n) w' (hw' : w' ∈ S n) =>
    H.hmlip_K n ⟨w, hn, hw⟩ ⟨w', hn, hw'⟩
  have hmκ := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hmκ_top n ⟨w, hn, hw⟩
  have hmY := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hmY_sq n ⟨w, hn, hw⟩
  have hpert := fun n (hn : N ≤ n) w (hw : w ∈ S n) => H.hpert_of_le le_rfl n ⟨w, hn, hw⟩
  obtain ⟨δ₀, hδ₀, hδ6, hsδ⟩ := slab_exponent hτ0 hc hχ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hε.and hQpos)
  obtain ⟨M, hM, hNM', hMa⟩ := exists_gridOK hτ0 hτ1 (max N M₀) ha0
  have hNM : N ≤ M := (le_max_left _ _).trans hNM'
  have hMM : M₀ ≤ M := (le_max_right _ _).trans hNM'
  obtain ⟨L, lam, hL1, hLL, hKL, hlam0, hlamr, hlam⟩ :=
    radius_choice hcD (lt_min hr one_pos) (2 * K) K
  have hlam1 : lam ≤ 1 := hlamr.trans (min_le_right _ _)
  have hY : ∀ k n (u : Lev M S δ₀ k n), (mdet (B n) (A n) u.1).im ≤ max (K ^ 2) 0 := fun k n u =>
    (Complex.im_le_norm _).trans ((hmY n (hNM.trans u.2.1) _ u.2.2.1).trans (le_max_left _ _))
  have hP : ∀ k n (u : Lev M S δ₀ k n) (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) u.1‖ ≤ lam →
      ‖Mof (B n) u.1 (phi (A n) v)‖ ≤ L ∧ ‖Rof (A n) v‖ ≤ L := fun k n u v hv hvl => by
    obtain ⟨h1, h2⟩ := hpert n (hNM.trans u.2.1) _ u.2.2.1 v hv
      (hvl.trans (hlamr.trans (min_le_left _ _)))
    exact ⟨h1.trans hLL, h2.trans hLL⟩
  have hnear : ∀ k n (u : Lev M S δ₀ k n) j, levJ1 e a hM.1 V u < levJ τ u →
      levJ1 e a hM.1 V u ≤ j → j ≤ levJ τ u → nearE e a n (levSeq hM.1 V u j).1 :=
    fun k n u j h1 h2 h3 =>
      levJ1_near hτ0.le hM.1 V u ((mesh_anti hM.1 u.2.1).trans hMa) h1 h2 h3
  set md : ℕ → ℂ → ℂ := fun n w => mdet (B n) (A n) w with hmd
  -- the estimates for `P`, `Q` at every grid point from `j₁` on
  have hEQ' : ∀ k n (u : Lev M S δ₀ k n) j, levJ1 e a hM.1 V u ≤ j → j ≤ levJ τ u →
      ∀ (v : ℂ) (δ' : ℝ), 0 < v.im → 0 ≤ δ' → δ' ≤ δmax →
      ‖v - mdet (B n) (A n) (levSeq hM.1 V u j).1‖ ≤ min lam2 lam →
      ‖Resid (B n) (A n) v (levSeq hM.1 V u j).1‖ ≤ δ' →
      ‖extP e a md Pf n (levSeq hM.1 V u j).1 v - extQ e a Qf n (levSeq hM.1 V u j).1‖ *
          ‖extP e a md Pf n (levSeq hM.1 V u j).1 v + extQ e a Qf n (levSeq hM.1 V u j).1‖ ≤
            max (max Γ (1 / 4)) (6 / cD) * δ' ∧
        ‖v - mdet (B n) (A n) (levSeq hM.1 V u j).1‖ ≤ max c8 1 *
          ‖extP e a md Pf n (levSeq hM.1 V u j).1 v - extQ e a Qf n (levSeq hM.1 V u j).1‖ + δ' ∧
        ‖extP e a md Pf n (levSeq hM.1 V u j).1 v - extQ e a Qf n (levSeq hM.1 V u j).1‖ ≤
          max c3 1 * ‖v - mdet (B n) (A n) (levSeq hM.1 V u j).1‖ := by
    intro k n u j hj1 hjJ v δ' hv hδ0 hδm hvl hΔ
    set w := levSeq hM.1 V u j with hw
    have hn : N ≤ n := hNM.trans u.2.1
    by_cases h : nearE e a n w.1
    · rw [extP_near h, extQ_near h]
      obtain ⟨h1, h2, h3⟩ := hEQ n hn _ w.2.2.1 h v δ' hv hδ0 hδm
        (hvl.trans (min_le_left _ _)) hΔ
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right ?_ hδ0), h2.trans ?_, h3.trans ?_⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · have := mul_le_mul_of_nonneg_right (le_max_left c8 1)
          (norm_nonneg (Pf n w.1 v - Qf n w.1))
        linarith
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [extP_far h, extQ_far h]
      have hJ1 : j ≤ levJ1 e a hM.1 V u := by
        by_contra hc'
        exact h (hnear k n u j (by omega) hj1 hjJ)
      have hx := Model.far_fact (H.comap
          (fun n (u : Lev M S δ₀ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩)) w hL1 hKL hcD hv
        (hD n hn _ w.2.2.1 (levJ1_far hτ0.le hM V u ha1 hJ1))
        (hP k n w v hv (hvl.trans (min_le_right _ _))) hlam (hvl.trans (min_le_right _ _)) hΔ
      obtain ⟨h1, h2⟩ := far_edge_facts ((hvl.trans (min_le_right _ _)).trans hlam1) hx
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0), ?_, ?_⟩
      · rw [hmd]; simp only; rw [h2]
        have := mul_le_mul_of_nonneg_right (le_max_right c8 1)
          (norm_nonneg (v - mdet (B n) (A n) w.1))
        linarith
      · rw [hmd]; simp only; rw [h2]
        have := mul_le_mul_of_nonneg_right (le_max_right c3 1)
          (norm_nonneg (v - mdet (B n) (A n) w.1))
        linarith
  have hPm : ∀ k n (u : Lev M S δ₀ k n) j, levJ1 e a hM.1 V u ≤ j → j < levJ τ u →
      ∀ v v' : ℂ, 0 < v.im → 0 < v'.im →
      ‖v - mdet (B n) (A n) (levSeq hM.1 V u j).1‖ ≤ min lam2 lam →
      ‖v' - mdet (B n) (A n) (levSeq hM.1 V u (j + 1)).1‖ ≤ min lam2 lam →
      ‖v' - v‖ ≤ K * (n : ℝ) ^ (-3 : ℝ) →
      ‖extP e a md Pf n (levSeq hM.1 V u (j + 1)).1 v' -
        extP e a md Pf n (levSeq hM.1 V u j).1 v‖ ≤ εP n := by
    intro k n u j hj1 hjJ v v' hv hv' h1 h2 h3
    have hw := hnear k n u j (by omega) hj1 hjJ.le
    have hw' := hnear k n u (j + 1) (by omega) (by omega) hjJ
    rw [extP_near hw, extP_near hw']
    exact hPmove n (hNM.trans u.2.1) _ (levSeq hM.1 V u j).2.2.1 _
      (levSeq hM.1 V u (j + 1)).2.2.1 hw hw' rfl (levSeq_step hτ0.le hM.1 V u hjJ).1.le
      (levSeq_dist hτ0.le hM.1 V u hjJ) v v' hv hv' (h1.trans (min_le_left _ _))
      (h2.trans (min_le_left _ _)) h3
  have hQm : ∀ k n (u : Lev M S δ₀ k n) j, levJ1 e a hM.1 V u ≤ j → j < levJ τ u →
      ‖extQ e a Qf n (levSeq hM.1 V u (j + 1)).1 - extQ e a Qf n (levSeq hM.1 V u j).1‖ ≤ εQ n ∧
        ‖extQ e a Qf n (levSeq hM.1 V u (j + 1)).1‖ ≤
          ‖extQ e a Qf n (levSeq hM.1 V u j).1‖ := by
    intro k n u j hj1 hjJ
    have hw := hnear k n u j (by omega) hj1 hjJ.le
    have hw' := hnear k n u (j + 1) (by omega) (by omega) hjJ
    rw [extQ_near hw, extQ_near hw']
    exact hQmove n (hNM.trans u.2.1) _ (levSeq hM.1 V u j).2.2.1 _
      (levSeq hM.1 V u (j + 1)).2.2.1 hw hw' rfl (levSeq_step hτ0.le hM.1 V u hjJ).1.le
      (levSeq_dist hτ0.le hM.1 V u hjJ)
  have hQp : ∀ k n (u : Lev M S δ₀ k n) j, levJ1 e a hM.1 V u ≤ j → j ≤ levJ τ u →
      0 < ‖extQ e a Qf n (levSeq hM.1 V u j).1‖ ∧
        2 * (εP n + εQ n) ≤ ‖extQ e a Qf n (levSeq hM.1 V u j).1‖ := by
    intro k n u j _ _
    obtain ⟨h1, h2⟩ := hM₀ n (hMM.trans u.2.1)
    by_cases h : nearE e a n (levSeq hM.1 V u j).1
    · rw [extQ_near h]; exact h2 _ (levSeq hM.1 V u j).2.2.1 h
    · rw [extQ_far h, norm_one]; exact ⟨one_pos, h1⟩
  have hQ1' : ∀ k n (u : Lev M S δ₀ k n),
      min cQ 1 ≤ ‖extQ e a Qf n (levSeq hM.1 V u (levJ1 e a hM.1 V u)).1‖ := by
    intro k n u
    by_cases h : nearE e a n (levSeq hM.1 V u (levJ1 e a hM.1 V u)).1
    · rw [extQ_near h]
      exact (min_le_left _ _).trans (hQ1 n (hNM.trans u.2.1) _
        (levSeq hM.1 V u _).2.2.1 h (levJ1_im hM V u ha1 h.1))
    · rw [extQ_far h, norm_one]; exact min_le_right _ _
  have hgQ' : ∀ k n (u : Lev M S δ₀ k n), levJ1 e a hM.1 V u < levJ τ u →
      gEdge e n u.1 ≤ max cg 0 * ‖extQ e a Qf n u.1‖ := by
    intro k n u hlt
    have h := hnear k n u (levJ τ u) hlt hlt.le le_rfl
    rw [levSeq_last] at h
    rw [extQ_near h]
    exact (hgQ n (hNM.trans u.2.1) _ u.2.2.1 h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlam2' : 0 < min lam2 lam := lt_min hlam2 hlam0
  refine law_of_levels hτ0.le V hδ₀ hM.1 (gEdge e) ?_
  exact Model.local_law_slabs_edge (U := fun k n => Lev M S δ₀ k n) (z := fun k n u => u.1)
    (fun k => H.comap (fun n (u : Lev M S δ₀ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩))
    (E.withExp hδ₀) hδ₀ hδ6 (le_max_right (K ^ 2) 0) hτ1.le
    (fun k => Eventually.of_forall fun n u => lev_low V u)
    (fun k => Eventually.of_forall fun n u => lev_im_inv hτ0.le hM.1 V u) hY hχ hsδ
    (fun n u => lev_zero_im u) (fun k n => levTp hδ₀.le hM V) (fun k n => levTop)
    (fun k n u => levTp_re hδ₀.le hM V u) (fun k n u => levTp_im hδ₀.le hM V u)
    (fun k n u => levTp_ratio hδ₀.le hM V u) (fun k n u => levTp_top hδ₀.le hM V u)
    (L := fun k n u => levSeg hM.1 V u) (g := fun k n u => gEdge e n u.1)
    (fun k => levSeg_card_le hτ0.le hM.1 V k) (fun k n u => Real.sqrt_nonneg _) hcm
    (fun k n u => him n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n w w' => hmono n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1)
    hCg (fun k n u => hmg n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n => levPred hM.1 V) (fun k n u => self_mem_levSeg hM.1 V u)
    (fun k n u w => levSeg_subset hM.1 V u w) (fun k n w w' => levSeg_high hM.1 V w w')
    (fun k n u w => levPred_spec hδ₀.le hM V u w) hK0.le
    (fun k n w w' => hmlip n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1)
    (fun k n u => levSeq hM.1 V u) (fun k n u => levJ τ u) (fun k n u => levJ1 e a hM.1 V u)
    (fun k n u j _ => levSeq_mem hM.1 V u j) (fun k n u => levSeq_last hM.1 V u)
    (fun k n u => levJ1_le hM.1 V u) (fun k n u j _ => rfl)
    (fun k n u j hj => (levSeq_step hτ0.le hM.1 V u hj).1.le)
    (fun k n u => levSeq_top hM V u) (s := fun _ n => (n : ℝ) ^ (-3 : ℝ))
    (fun k n u j hj => levSeq_gap hτ0.le hM.1 V u hj) hκm
    (fun k n u => hmκ n (hNM.trans u.2.1) _ u.2.2.1)
    (fun k n u => hmY n (hNM.trans u.2.1) _ u.2.2.1) hcD hL1 hKL hlam0
    (fun k n u j hj => hD n (hNM.trans u.2.1) _ (levSeq hM.1 V u j).2.2.1
      (levJ1_far hτ0.le hM V u ha1 hj))
    hP hlam (fun _ => extP e a md Pf) (fun _ => extQ e a Qf)
    (εP := fun _ => εP) (εQ := fun _ => εQ)
    ((le_max_right _ _).trans (le_max_left _ _)) (zero_le_one.trans (le_max_right _ _))
    (one_pos.trans_le (le_max_right _ _)) hlam2' hδmax (lt_min hcQ one_pos) (le_max_right _ _)
    hEQ' hPm hQm hQp hQ1' (Real.sqrt_nonneg (τ' + τ⁻¹))
    (fun k n u => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt
      (add_le_add (hκ n _ u.2.2.1) (V.high n _ u.2.2.1))⟩)
    hgQ' (fun k => gap_small _ (half_pos hlam0)) (fun k => gap_small _ (half_pos hlam2'))
    (edge_log_small _ _ (half_pos hlam2'))

end Laws

end AnisotropicLocalLaws
