import AnisotropicLocalLaws.BoundedSupport.SelfImprovingBulk

/-! # Scalar stability and error improvement near regular edges

`Model.gstab_dom_edge` obtains square-root stability from quadratic coordinate estimates.
`Model.gstab_strip` supplies those estimates on a regular edge strip.
`self_improving_edge` improves an initial anisotropic profile on regular edge domains.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- The constant of `Model.gstab_edge` is nonnegative. -/
theorem edgeStabConst_nonneg {c8 Γ cg Bg cD : ℝ} (hc8 : 0 ≤ c8) (hΓ : 0 ≤ Γ) (hcg : 0 ≤ cg)
    (hBg : 0 ≤ Bg) (hcD : 0 < cD) :
    0 ≤ (c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * (Bg + 1)) +
      2 / cD * (Bg + 1) := by
  have h1 : 0 ≤ c8 * Γ * (cg + 1) := mul_nonneg (mul_nonneg hc8 hΓ) (by linarith)
  have h2 : 0 ≤ 2 * cg * √Γ + 1 := by nlinarith [mul_nonneg hcg (Real.sqrt_nonneg Γ)]
  have h3 : 0 ≤ c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc8 (by positivity)) (Real.sqrt_nonneg _)) h2
  have h4 : 0 ≤ 2 / cD * (Bg + 1) := mul_nonneg (div_nonneg (by norm_num) hcD.le) (by linarith)
  linarith

section Stab
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- Quadratic coordinate bounds, controlled vertical changes, and a stability-factor
lower bound away from the edge give square-root stability on each height level. -/
theorem Model.gstab_dom_edge {τ τ' a : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ha0 : 0 < a)
    (ha1 : a ≤ 1) {S : ℕ → Set ℂ} (V : VertDom τ S) (e : ℕ → ℝ)
    (hκ : ∀ n, ∀ w ∈ S n, |w.re - e n| ≤ τ') {N : ℕ} {φ : ∀ n, DomLab N S n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ K)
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
    (hgQ : ∀ n, N ≤ n → ∀ w ∈ S n, nearE e a n w → gEdge e n w ≤ cg * ‖Qf n w‖)
    (δ₁ : ℝ) (k : ℕ) :
    ∃ (M : ℕ) (hM : GridOK τ M), N ≤ M ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧
      GStab (fun n (u : Lev M S δ₁ k n) => levSeg hM.1 V u)
        (AdmS fun n (u : Lev M S δ₁ k n) => u.1)
        (fun n u ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
        (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) w.1 (Z n ω)) w.1‖)
        (fun n u => gEdge e n u.1) C0 := by
  have hK0 : 0 < K := by linarith [H.one_le]
  have hκm : 0 < 1 / K := one_div_pos.mpr hK0
  have hr : 0 < 1 / (4 * K ^ 5) := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hε.and hQpos)
  obtain ⟨M, hM, hNM', hMa⟩ := exists_gridOK hτ0 hτ1 (max N M₀) ha0
  have hNM : N ≤ M := (le_max_left _ _).trans hNM'
  have hMM : M₀ ≤ M := (le_max_right _ _).trans hNM'
  have H' : Model μ p B A Z (fun n (u : Lev M S δ₁ k n) => u.1)
      (fun n u => φ n ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩) K :=
    H.comap (fun n (u : Lev M S δ₁ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩)
  obtain ⟨L, lam, hL1, hLL, hKL, hlam0, hlamr, hlam⟩ :=
    radius_choice hcD (lt_min hr one_pos) (2 * K) K
  have hlam1 : lam ≤ 1 := hlamr.trans (min_le_right _ _)
  have hP : ∀ n (u : Lev M S δ₁ k n) (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) u.1‖ ≤ lam →
      ‖Mof (B n) u.1 (phi (A n) v)‖ ≤ L ∧ ‖Rof (A n) v‖ ≤ L := fun n u v hv hvl => by
    obtain ⟨h1, h2⟩ := H'.hpert_of_le le_rfl n u v hv (hvl.trans (hlamr.trans (min_le_left _ _)))
    exact ⟨h1.trans hLL, h2.trans hLL⟩
  have hnear : ∀ n (u : Lev M S δ₁ k n) j, levJ1 e a hM.1 V u < levJ τ u →
      levJ1 e a hM.1 V u ≤ j → j ≤ levJ τ u → nearE e a n (levSeq hM.1 V u j).1 :=
    fun n u j h1 h2 h3 =>
      levJ1_near hτ0.le hM.1 V u ((mesh_anti hM.1 u.2.1).trans hMa) h1 h2 h3
  set md : ℕ → ℂ → ℂ := fun n w => mdet (B n) (A n) w with hmd
  -- the estimates for `P`, `Q` at every grid point from `j₁` on
  have hEQ' : ∀ n (u : Lev M S δ₁ k n) j, levJ1 e a hM.1 V u ≤ j → j ≤ levJ τ u →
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
    intro n u j hj1 hjJ v δ' hv hδ0 hδm hvl hΔ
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
        exact h (hnear n u j (by omega) hj1 hjJ)
      have hx := Model.far_fact H' w hL1 hKL hcD hv
        (hD n hn _ w.2.2.1 (levJ1_far hτ0.le hM V u ha1 hJ1))
        (hP n w v hv (hvl.trans (min_le_right _ _))) hlam (hvl.trans (min_le_right _ _)) hΔ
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
  have hPm : ∀ n (u : Lev M S δ₁ k n) j, levJ1 e a hM.1 V u ≤ j → j < levJ τ u →
      ∀ v v' : ℂ, 0 < v.im → 0 < v'.im →
      ‖v - mdet (B n) (A n) (levSeq hM.1 V u j).1‖ ≤ min lam2 lam →
      ‖v' - mdet (B n) (A n) (levSeq hM.1 V u (j + 1)).1‖ ≤ min lam2 lam →
      ‖v' - v‖ ≤ K * (n : ℝ) ^ (-3 : ℝ) →
      ‖extP e a md Pf n (levSeq hM.1 V u (j + 1)).1 v' -
        extP e a md Pf n (levSeq hM.1 V u j).1 v‖ ≤ εP n := by
    intro n u j hj1 hjJ v v' hv hv' h1 h2 h3
    have hw := hnear n u j (by omega) hj1 hjJ.le
    have hw' := hnear n u (j + 1) (by omega) (by omega) hjJ
    rw [extP_near hw, extP_near hw']
    exact hPmove n (hNM.trans u.2.1) _ (levSeq hM.1 V u j).2.2.1 _
      (levSeq hM.1 V u (j + 1)).2.2.1 hw hw' rfl (levSeq_step hτ0.le hM.1 V u hjJ).1.le
      (levSeq_dist hτ0.le hM.1 V u hjJ) v v' hv hv' (h1.trans (min_le_left _ _))
      (h2.trans (min_le_left _ _)) h3
  have hQm : ∀ n (u : Lev M S δ₁ k n) j, levJ1 e a hM.1 V u ≤ j → j < levJ τ u →
      ‖extQ e a Qf n (levSeq hM.1 V u (j + 1)).1 - extQ e a Qf n (levSeq hM.1 V u j).1‖ ≤ εQ n ∧
        ‖extQ e a Qf n (levSeq hM.1 V u (j + 1)).1‖ ≤
          ‖extQ e a Qf n (levSeq hM.1 V u j).1‖ := by
    intro n u j hj1 hjJ
    have hw := hnear n u j (by omega) hj1 hjJ.le
    have hw' := hnear n u (j + 1) (by omega) (by omega) hjJ
    rw [extQ_near hw, extQ_near hw']
    exact hQmove n (hNM.trans u.2.1) _ (levSeq hM.1 V u j).2.2.1 _
      (levSeq hM.1 V u (j + 1)).2.2.1 hw hw' rfl (levSeq_step hτ0.le hM.1 V u hjJ).1.le
      (levSeq_dist hτ0.le hM.1 V u hjJ)
  have hQp : ∀ n (u : Lev M S δ₁ k n) j, levJ1 e a hM.1 V u ≤ j → j ≤ levJ τ u →
      0 < ‖extQ e a Qf n (levSeq hM.1 V u j).1‖ ∧
        2 * (εP n + εQ n) ≤ ‖extQ e a Qf n (levSeq hM.1 V u j).1‖ := by
    intro n u j _ _
    obtain ⟨h1, h2⟩ := hM₀ n (hMM.trans u.2.1)
    by_cases h : nearE e a n (levSeq hM.1 V u j).1
    · rw [extQ_near h]; exact h2 _ (levSeq hM.1 V u j).2.2.1 h
    · rw [extQ_far h, norm_one]; exact ⟨one_pos, h1⟩
  have hQ1' : ∀ n (u : Lev M S δ₁ k n),
      min cQ 1 ≤ ‖extQ e a Qf n (levSeq hM.1 V u (levJ1 e a hM.1 V u)).1‖ := by
    intro n u
    by_cases h : nearE e a n (levSeq hM.1 V u (levJ1 e a hM.1 V u)).1
    · rw [extQ_near h]
      exact (min_le_left _ _).trans (hQ1 n (hNM.trans u.2.1) _
        (levSeq hM.1 V u _).2.2.1 h (levJ1_im hM V u ha1 h.1))
    · rw [extQ_far h, norm_one]; exact min_le_right _ _
  have hgQ' : ∀ n (u : Lev M S δ₁ k n), levJ1 e a hM.1 V u < levJ τ u →
      gEdge e n u.1 ≤ max cg 0 * ‖extQ e a Qf n u.1‖ := by
    intro n u hlt
    have h := hnear n u (levJ τ u) hlt hlt.le le_rfl
    rw [levSeq_last] at h
    rw [extQ_near h]
    exact (hgQ n (hNM.trans u.2.1) _ u.2.2.1 h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlam2' : 0 < min lam2 lam := lt_min hlam2 hlam0
  have hG : (1 : ℝ) / 4 ≤ max (max Γ (1 / 4)) (6 / cD) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hS := H'.gstab_edge (fun n u => levSeg hM.1 V u) (fun n u => levSeq hM.1 V u)
    (fun n u => levJ τ u) (fun n u => levJ1 e a hM.1 V u)
    (fun n u j _ => levSeq_mem hM.1 V u j) (fun n u => levSeq_last hM.1 V u)
    (fun n u => levJ1_le hM.1 V u) (fun n u j _ => rfl)
    (fun n u j hj => (levSeq_step hτ0.le hM.1 V u hj).1.le)
    (fun n u => levSeq_top hM V u) (s := fun n => (n : ℝ) ^ (-3 : ℝ))
    (fun n u j hj => levSeq_gap hτ0.le hM.1 V u hj) hK0.le
    (fun n w w' => H'.hmlip_K n w w') hκm (fun n u => H'.hmκ_top n u)
    (fun n u => H'.hmY_sq n u) hcD hL1 hKL hlam0
    (fun n u j hj => hD n (hNM.trans u.2.1) _ (levSeq hM.1 V u j).2.2.1
      (levJ1_far hτ0.le hM V u ha1 hj))
    hP hlam (extP e a md Pf) (extQ e a Qf) (εP := εP) (εQ := εQ)
    hG (zero_le_one.trans (le_max_right c8 1))
    (one_pos.trans_le (le_max_right c3 1)) hlam2' hδmax (lt_min hcQ one_pos)
    (le_max_right cg 0) hEQ' hPm hQm hQp hQ1' (fun n u => gEdge e n u.1)
    (Bg := √(τ' + τ⁻¹))
    (fun n u => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt
      (add_le_add (hκ n _ u.2.2.1) (V.high n _ u.2.2.1))⟩)
    hgQ' (gap_small _ (half_pos hlam0)) (gap_small _ (half_pos hlam2'))
    (edge_log_small _ _ (half_pos hlam2'))
  exact ⟨M, hM, hNM, _, edgeStabConst_nonneg (zero_le_one.trans (le_max_right c8 1))
    (by linarith) (le_max_right cg 0) (Real.sqrt_nonneg (τ' + τ⁻¹)) hcD, hS⟩

/-- Regular edge data give square-root stability on vertical grids of an edge strip
with lower height cutoff `n^(-1+ε)` for `0 < ε ≤ τ`. -/
theorem Model.gstab_strip {τ₀ ε τ τA τ' : ℝ} (hε0 : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1)
    (h0 : 0 < τ₀) (hτ' : τ' ≤ edgeTau τ₀ τ) (Atoms : ℕ → Set ℝ) (e he : ℕ → ℝ) {N : ℕ}
    (V : VertDom ε (edgeStrip ε τ τA τ' Atoms e))
    {φ : ∀ n, DomLab N (edgeStrip ε τ τA τ' Atoms e) n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) => u.1) φ K)
    (hE : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      EdgeData (B n) (A n) τ₀ τ (e n) (he n)) (δ₁ : ℝ) (k : ℕ) :
    ∃ (M : ℕ) (hM : GridOK ε M), N ≤ M ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧
      GStab (fun n (u : Lev M (edgeStrip ε τ τA τ' Atoms e) δ₁ k n) => levSeg hM.1 V u)
        (AdmS fun n (u : Lev M (edgeStrip ε τ τA τ' Atoms e) δ₁ k n) => u.1)
        (fun n u ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
        (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) w.1 (Z n ω)) w.1‖)
        (fun n u => gEdge e n u.1) C0 := by
  have hτ0 : 0 < τ := hε0.trans_le hετ
  have hK0 : 0 ≤ K := by linarith [H.one_le]
  have hT := edgeTau_pos h0 hτ0
  have hT1 : edgeTau τ₀ τ ≤ 1 := (edgeTau_le h0 hτ0 hτ1.le).trans hτ1.le
  have hKc := edgeKc_pos h0 hτ0
  have hL := edgeL_pos h0 hτ0
  have hS : 0 < √(1 / (2 * edgeKc τ₀ τ)) := by positivity
  have hsub : ∀ n, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, w ∈ EdgeStripPt ε τ τ' (e n) :=
    fun n w hw => edgeStrip.pt hw
  have hpos : ∀ n, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, 0 < w.im := fun n w hw => hw.1.1
  have hE' : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      EdgeData (B n) (A n) τ₀ τ (e n) (he n) := fun n hn w hw => hE n hn ⟨w, hw⟩
  have hnpos : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, 1 ≤ n := fun n hn w hw => by
    obtain ⟨-, ⟨i⟩⟩ := (hE' n hn w hw).nonempty
    exact i.pos
  have hlow : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, (n : ℝ) ^ (-1 : ℝ) ≤ w.im :=
    fun n hn w hw => (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos n hn w hw)
      (by linarith)).trans hw.1.2.2.1
  have hnear : ∀ n, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, nearE e (edgeTau τ₀ τ / 32) n w →
      ‖w - e n‖ < edgeTau τ₀ τ / 8 := fun n w hw h => norm_sub_lt_eighth (hpos n w hw) h.1 h.2
  have hψ' : ∀ n, ∃ ψ : ℂ → ℂ, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsEdgeChart (B n) (A n) τ₀ τ (e n) (he n) ψ := by
    intro n
    by_cases hn : N ≤ n ∧ (edgeStrip ε τ τA τ' Atoms e n).Nonempty
    · obtain ⟨ψ, hψ⟩ := (hE n hn.1 hn.2).exists_chart
      exact ⟨ψ, fun _ _ => hψ⟩
    · exact ⟨id, fun h h' => absurd ⟨h, h'⟩ hn⟩
  choose ψ hψ using hψ'
  -- the size of `Q`
  have hQ : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, nearE e (edgeTau τ₀ τ / 32) n w →
      √(1 / (2 * edgeKc τ₀ τ)) * gEdge e n w ≤
        ‖ψ n (w - phi (A n) (mdet (B n) (A n) w))‖ := fun n hn w hw h =>
    ((hE' n hn w hw).Q_size (hψ n hn ⟨w, hw⟩) (hpos n w hw)
      ((hnear n w hw h).trans (by linarith))).2.2.1
  have hg : ∀ n, ∀ w : ℂ, √w.im ≤ gEdge e n w := fun n w =>
    Real.sqrt_le_sqrt (by linarith [abs_nonneg (w.re - e n)])
  -- the move of `P`
  have hmove : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      ∀ w' ∈ edgeStrip ε τ τA τ' Atoms e n, nearE e (edgeTau τ₀ τ / 32) n w →
      nearE e (edgeTau τ₀ τ / 32) n w' → ‖w' - w‖ ≤ mesh n → ∀ v v' : ℂ,
      ‖v - mdet (B n) (A n) w‖ ≤ edgeLam τ₀ τ → ‖v' - mdet (B n) (A n) w'‖ ≤ edgeLam τ₀ τ →
      ‖v' - v‖ ≤ K * (n : ℝ) ^ (-3 : ℝ) →
      ‖ψ n (w' - phi (A n) v') - ψ n (w - phi (A n) v)‖ ≤ edgeLawEps τ₀ τ K n := by
    intro n hn w hw w' hw' h h' hd v v' hv hv' hvv
    refine ((hE' n hn w hw).P_move (hψ n hn ⟨w, hw⟩) (hpos n w hw) (hnear n w hw h) hv
      (hpos n w' hw') (hnear n w' hw' h') hv').trans ?_
    have := mul_le_mul_of_nonneg_left hvv (edgeCphi_pos h0 hτ0).le
    unfold edgeLawEps
    linarith
  refine H.gstab_dom_edge (τ' := τ') hε0 (hετ.trans_lt hτ1) (a := edgeTau τ₀ τ / 32)
    (by positivity) (by linarith) V e (fun _ _ hw => hw.2.2) (stripCD_pos hε0 h0 hτ0)
    (fun n hn w hw h => (hE' n hn w hw).strip_D hε0 hετ hτ' (hsub n w hw) h)
    (fun n w v => ψ n (w - phi (A n) v)) (fun n w => ψ n (w - phi (A n) (mdet (B n) (A n) w)))
    (Γ := edgeGam τ₀ τ) (c8 := 8 * τ₀⁻¹ / τ ^ 2) (c3 := 3 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2))
    (lam2 := edgeLam τ₀ τ) (δmax := τ₀ / (4 * edgeL τ₀ τ))
    (cQ := √(1 / (2 * edgeKc τ₀ τ)) * √(edgeTau τ₀ τ / 32))
    (cg := (√(1 / (2 * edgeKc τ₀ τ)))⁻¹)
    (εP := edgeLawEps τ₀ τ K) (εQ := edgeLawEps τ₀ τ K) (edgeLam_pos h0 hτ0) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ δ₁ k
  · -- Quadratic coordinate estimate.
    intro n hn w hw h v δ' hv _ hδ hvm hR
    exact (hE' n hn w hw).edge_quadratic (hψ n hn ⟨w, hw⟩) (hpos n w hw) (hnear n w hw h) hv hvm
      hR hδ
  · -- Change of the perturbed coordinate.
    intro n hn w hw w' hw' h h' _ _ hd v v' _ _ hv hv' hvv
    exact hmove n hn w hw w' hw' h h' hd v v' hv hv' hvv
  · -- Change of the deterministic coordinate.
    intro n hn w hw w' hw' h h' hre hle hd
    have hl := (edgeLam_pos h0 hτ0).le
    refine ⟨hmove n hn w hw w' hw' h h' hd _ _ (by simpa using hl) (by simpa using hl) ?_,
      (hE' n hn w hw).Q_mono (hψ n hn ⟨w, hw⟩) (hpos n w hw) ((hnear n w hw h).trans (by linarith))
        (hpos n w' hw') (norm_sub_le_of_below hre (hpos n w' hw') hle)⟩
    refine (H.hmlip_K n ⟨w', hn, hw'⟩ ⟨w, hn, hw⟩).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact mesh_heights_le (hnpos n hn w hw) (hlow n hn w' hw') (hlow n hn w hw) hd
  · -- Small coordinate increments.
    filter_upwards [edgeLawEps_small h0 hτ0 hK0 one_pos, eventually_ge_atTop 1] with n h hn
    refine h.trans ?_
    rw [one_mul]
    refine Real.sqrt_le_one.mpr ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  · -- Positive deterministic coordinate size.
    filter_upwards [edgeLawEps_small h0 hτ0 hK0 hS, eventually_ge_atTop N] with n h hn w hw hnE
    have h1 := (mul_le_mul_of_nonneg_left (hg n w) hS.le).trans (hQ n hn w hw hnE)
    have h2 : 0 < √w.im := Real.sqrt_pos.mpr (hpos n w hw)
    refine ⟨(mul_pos hS h2).trans_le h1, h.trans (le_trans ?_ h1)⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlow n hn w hw)) hS.le
  · -- Coordinate size above the transition height.
    intro n hn w hw hnE ha
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hg n w) hS.le).trans (hQ n hn w hw hnE))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) hS.le
  · -- Comparison with the square-root stability scale.
    intro n hn w hw hnE
    rw [inv_mul_eq_div, le_div_iff₀ hS, mul_comm]
    exact hQ n hn w hw hnE

end Stab

section Law
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- On a regular edge strip, a polynomially small nonnegative monotone anisotropic
profile gives improved averaged, auxiliary scalar, and anisotropic bounds. -/
theorem Model.selfImp_strip {χ : ℕ → ℝ} {C4 cχ τ₀ ε τ τA τ' c : ℝ} (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (h0 : 0 < τ₀) (hc : 0 < c) (hτ' : τ' ≤ edgeTau τ₀ τ) (Atoms : ℕ → Set ℝ)
    (e he : ℕ → ℝ) {N : ℕ} {φ₀ : ∀ n, DomLab N (edgeStrip ε τ τA τ' Atoms e) n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) => u.1) φ₀ K)
    (E : Entries μ p Z χ C4 cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hE : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      EdgeData (B n) (A n) τ₀ τ (e n) (he n)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      ∀ w' ∈ edgeStrip ε τ τA τ' Atoms e n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) ω =>
      Jmat (B n) (A n) u.1 (Z n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ p B A Z χ (gEdge e) φ N (edgeStrip ε τ τA τ' Atoms e) := by
  have hτ0 : 0 < τ := hε0.trans_le hετ
  have V : VertDom ε (edgeStrip ε τ τA τ' Atoms e) := vertDom_strip _ _ _ _
  obtain ⟨M, hM, hNM, C0, hC0, hS⟩ := H.gstab_strip hε0 hετ hτ1 h0 hτ' Atoms e he V hE 1
    ⌈1 / (1 : ℝ)⌉₊
  have hE' : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      EdgeData (B n) (A n) τ₀ τ (e n) (he n) := fun n hn w hw => hE n hn ⟨w, hw⟩
  exact H.selfImp_dom hε0 hc V hM hNM E hχ (gEdge e) φ hφ0 hc₁ hφs hφm hJ
    (fun _ _ _ _ => Real.sqrt_nonneg _) hC0 (δ₁ := 1) one_pos hS
    (cm := stripClo ε τ₀ τ) (stripClo_pos hε0 h0 hτ0)
    (fun n hn w hw => (hE' n hn w hw).strip_im_ge hε0 hετ hτ' (edgeStrip.pt hw))
    (fun n hn w hw w' _ hre hle => by
      obtain ⟨_, _⟩ := (hE' n hn w hw).nonempty
      exact im_mdet_div_le (hE' n hn w hw).symm_B (hE' n hn w hw).symm_A hre hw.1.1 hle)

end Law

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ ε τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e he : ℕ → ℝ} {N : ℕ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χt : ℕ → ℝ} {C4t ct : ℝ}

/-- The model sequence and bounded entry assumptions give error improvement on strips
around regular edges with lower height cutoff `n^(-1+ε)` for `0 < ε ≤ τ`. -/
theorem self_improving_strip (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n))
    (E : Entries μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      ∀ w' ∈ edgeStrip ε τ τA τ' Atoms e n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt (gEdge e) φ N (edgeStrip ε τ τA τ' Atoms e) :=
  ((H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR).model_of_entries E hχ
    (edgeStrip.eta_ge hε0 hN)).selfImp_strip hε0 hετ hτ1 H.tau_pos E.c_pos hτ' Atoms e he E hχ
    (fun n hn hne => H.edgeData (hε0.trans_le hετ) hτ1.le (hN.trans hn) (hR n hn hne)) φ hφ0
    hc₁ hφs hφm hJ

/-- Near a sequence of regular edges, a polynomially small nonnegative monotone
anisotropic profile improves with stability scale `√(|E - e| + η)`. -/
theorem self_improving_edge (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → IsRegularEdge (B n) (A n) τ (e n) (he n))
    (E : Entries μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ ThetaEdgeN τ τA τ' Atoms e n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ ThetaEdgeN τ τA τ' Atoms e n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ ThetaEdgeN τ τA τ' Atoms e n,
      ∀ w' ∈ ThetaEdgeN τ τA τ' Atoms e n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt (gEdge e) φ N (ThetaEdgeN τ τA τ' Atoms e) := by
  rw [← edgeStrip_self τ τA τ' Atoms e] at hφ0 hφs hφm hJ ⊢
  exact self_improving_strip H hτ le_rfl hτ1 hτ' hN (fun n hn _ => hR n hn) E hχ φ hφ0 hc₁ hφs
    hφm hJ

end ModelSection

end AnisotropicLocalLaws
