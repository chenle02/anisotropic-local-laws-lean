import AnisotropicLocalLaws.BoundedSupport.Induction
import AnisotropicLocalLaws.Stability.Core

/-! # Stability of empirical Stieltjes transforms on grids

`mn_stieltjes` proves the Stieltjes inequality for the empirical normalized trace.
`Model.gstab_of_D` gives grid stability from a determinant lower bound.
`Model.gstab_edge` handles edge coordinates with quadratic estimates.
`Model.local_law_slabs_edge` combines this stability with entry and slab hypotheses
to obtain the local law on each level.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stieltjes
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- The empirical normalized trace satisfies `η |m_n|² ≤ (p/n) Im m_n`. -/
theorem mn_stieltjes (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    z.im * ‖mn B A z Z‖ ^ 2 ≤
      ((Fintype.card n : ℝ)⁻¹ * Fintype.card p) * (mn B A z Z).im := by
  set G := Gres B A z Z
  set c : ℝ := (Fintype.card n : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hm : mn B A z Z = (c : ℂ) * ∑ i, G i i := by
    rw [mn, blk11_J hB hA hz, ninv_eq_real, Matrix.trace]; rfl
  have him : (mn B A z Z).im = c * ∑ i, z.im * vectorEnergy (G *ᵥ Pi.single i 1) := by
    rw [hm, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => im_G_diag hB hA hz Z i
  have hE : ∀ i, ‖G i i‖ ^ 2 ≤ vectorEnergy (G *ᵥ Pi.single i 1) := by
    intro i
    rw [vectorEnergy]
    have := Finset.single_le_sum (f := fun k => ‖(G *ᵥ Pi.single i 1) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using this
  have hcs : ‖∑ i, G i i‖ ^ 2 ≤ Fintype.card p * ∑ i, ‖G i i‖ ^ 2 := by
    calc ‖∑ i, G i i‖ ^ 2 ≤ (∑ i, ‖G i i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ : Finset p).card * ∑ i, ‖G i i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = Fintype.card p * ∑ i, ‖G i i‖ ^ 2 := by rw [Finset.card_univ]
  have hnorm : ‖mn B A z Z‖ ^ 2 = c ^ 2 * ‖∑ i, G i i‖ ^ 2 := by
    rw [hm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  rw [hnorm, him]
  have hsum : ∑ i, ‖G i i‖ ^ 2 ≤ ∑ i, vectorEnergy (G *ᵥ Pi.single i 1) :=
    Finset.sum_le_sum fun i _ => hE i
  have hz0 := hz.le
  calc z.im * (c ^ 2 * ‖∑ i, G i i‖ ^ 2)
      ≤ z.im * (c ^ 2 * (Fintype.card p * ∑ i, ‖G i i‖ ^ 2)) := by gcongr
    _ ≤ z.im * (c ^ 2 * (Fintype.card p * ∑ i, vectorEnergy (G *ᵥ Pi.single i 1))) := by gcongr
    _ = c * Fintype.card p * (c * ∑ i, z.im * vectorEnergy (G *ᵥ Pi.single i 1)) := by
        rw [← Finset.mul_sum]; ring

end Stieltjes

section GStab
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- Grids reaching height one, a determinant lower bound, local resolvent bounds
and Stieltjes and Lipschitz bounds give empirical grid stability with g = 1. -/
theorem Model.gstab_of_D (H : Model μ p B A Z z φ K)
    (L : ∀ n, U n → Finset (U n)) (seq : ∀ n, U n → ℕ → U n) (J : ∀ n, U n → ℕ)
    (hseqL : ∀ n u j, j ≤ J n u → seq n u j ∈ L n u) (hseqJ : ∀ n u, seq n u (J n u) = u)
    (htop : ∀ n u, 1 ≤ (z n (seq n u 0)).im) {s : ℕ → ℝ}
    (hgap : ∀ n u j, j < J n u → ‖z n (seq n u (j + 1)) - z n (seq n u j)‖ *
      ((z n (seq n u (j + 1))).im⁻¹ * (z n (seq n u j)).im⁻¹) ≤ s n)
    {Cm' : ℝ} (hCm : 0 ≤ Cm')
    (hmlip : ∀ n w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      Cm' * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹)))
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ n w, 1 ≤ (z n w).im →
      κm * ‖mdet (B n) (A n) (z n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z n w)).im)
    (hmY : ∀ n w, ‖mdet (B n) (A n) (z n w)‖ ≤ Ym)
    {cD Lc lam1 : ℝ} (hcD : 0 < cD) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hD : ∀ n w, cD ≤ ‖1 - Sfac1 (B n) (A n) (z n w) (mdet (B n) (A n) (z n w))
      (mdet (B n) (A n) (z n w)) * Sfac2 (A n) (mdet (B n) (A n) (z n w))
      (mdet (B n) (A n) (z n w))‖)
    (hpert : ∀ n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z n w)‖ ≤ lam1 →
      ‖Mof (B n) (z n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ cD / 2)
    (hs : ∀ᶠ n : ℕ in atTop, (K + Cm') * s n ≤ lam1 / 2) :
    GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖)
      (fun _ _ => 1) (4 / cD) := by
  have hK1 := H.one_le
  have hK0 : 0 < K := by linarith
  -- constants for the initial estimate
  set κ := min κm (1 / K)
  have hκ : 0 < κ := lt_min hκm (by positivity)
  set Y := max Ym K
  have hY : 0 < Y := lt_of_lt_of_le hK0 (le_max_right _ _)
  set c' := min (1 / 2) (κ / (4 * K))
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  set Kb := 2 * K + K * c'⁻¹
  have hKb : 0 < Kb := by positivity
  set ε0 := min (min 1 ((1 / K) / Kb ^ 2 / 2)) (min (lam1 / (2 * Y * K * Kb ^ 2)) (cD * lam1 / 4))
  have hε0 : 0 < ε0 := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hlog : ∀ᶠ n : ℕ in atTop, (Real.log n)⁻¹ ≤ ε0 := by
    have h : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (nhds 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact h.eventually (ge_mem_nhds hε0)
  filter_upwards [hlog, hs] with n hn1 hn2
  intro δ hadm u ω hΔ
  -- this `n`
  have hnpos : 1 ≤ n := H.pos n u
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpn' : (n : ℝ) ≤ K * p n := H.aspect_low n
  have hp1 : 1 ≤ p n := by
    by_contra h; push Not at h
    have : p n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hpn'
    have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    linarith
  have : Nonempty (Fin (p n)) := ⟨⟨0, by omega⟩⟩
  have hcardn : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hcardp : (Fintype.card (Fin (p n)) : ℝ) = p n := by simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hratio_hi : (Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n)) ≤ K := by
    rw [hcardn, hcardp, inv_mul_le_iff₀ hn0]; linarith [H.aspect n]
  have hratio_lo : 1 / K ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n)) := by
    rw [hcardn, hcardp, div_le_iff₀ hK0, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn0]
    linarith
  have hB := H.symm_B n
  have hA := H.symm_A n
  have hδ0 : ∀ w, 0 ≤ δ w := fun w => (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (hadm.1 w).1
  have hδε : ∀ w, δ w ≤ ε0 := fun w => (hadm.1 w).2.trans hn1
  -- the grid
  set w : ℕ → ℂ := fun j => z n (seq n u j)
  set uu : ℕ → ℂ := fun j => mn (B n) (A n) (w j) (Z n ω)
  set m : ℕ → ℂ := fun j => mdet (B n) (A n) (w j)
  have hw : ∀ j, 0 < (w j).im := fun j => H.im_z n _
  have hu : ∀ j, 0 < (uu j).im := fun j => mn_im_pos hB hA (hw j) _
  have hspec : ∀ j, SolvesDyson (B n) (A n) (w j) (m j) := fun j => mdet_spec hB hA (hw j)
  -- Stieltjes bounds for `m_n` and `m` at the top
  have hw0 : 1 ≤ (w 0).im := htop n u
  have huκ : κ * ‖uu 0‖ ^ 2 ≤ (uu 0).im := by
    have h := mn_stieltjes hB hA (hw 0) (Z n ω)
    have h1 : ‖uu 0‖ ^ 2 ≤ (w 0).im * ‖uu 0‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hw0
    have h2 : (uu 0).im * ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) ≤
        (uu 0).im * K := mul_le_mul_of_nonneg_left hratio_hi (hu 0).le
    have h3 : κ ≤ 1 / K := min_le_right _ _
    have h4 : 1 / K * ‖uu 0‖ ^ 2 ≤ (uu 0).im := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK0]; nlinarith
    calc κ * ‖uu 0‖ ^ 2 ≤ 1 / K * ‖uu 0‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ (uu 0).im := h4
  have hmκ0 : κ * ‖m 0‖ ^ 2 ≤ (m 0).im :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hmκ n _ hw0)
  have huY : (uu 0).im ≤ Y := by
    have h := norm_mn_le hB hA (hw 0) (Z n ω)
    have hinv : (w 0).im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw0
    have : ‖uu 0‖ ≤ K := by
      refine h.trans ?_
      calc (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) * (w 0).im⁻¹)
          = ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) * (w 0).im⁻¹ := by ring
        _ ≤ K * 1 := mul_le_mul hratio_hi hinv (by positivity) hK0.le
        _ = K := mul_one K
    exact (Complex.im_le_norm _).trans (this.trans (le_max_right _ _))
  have hmY0 : (m 0).im ≤ Y := (Complex.im_le_norm _).trans ((hmY n _).trans (le_max_left _ _))
  have hKof : ∀ v : ℂ, 0 < v.im → κ * ‖v‖ ^ 2 ≤ v.im →
      ‖cx (B n)‖ + ‖w 0 - phi (A n) v‖ ≤ Kb := by
    intro v hv hvκ
    have hR := norm_Rof_le_of_stieltjes hA hκ hK0 (H.norm_A n) hv hvκ
    have h1 : ‖phi (A n) v‖ ≤ K * c'⁻¹ :=
      (norm_phi_le v).trans (mul_le_mul (H.norm_A n) hR (norm_nonneg _) hK0.le)
    have h2 := norm_sub_le (w 0) (phi (A n) v)
    have h3 := H.norm_B n
    have h4 : ‖w 0‖ ≤ K := H.norm_z n _
    simp only [Kb]; linarith
  -- the initial estimate
  have hδbase : δ (seq n u 0) ≤
      (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) / Kb ^ 2) / 2 := by
    have h1 : δ (seq n u 0) ≤ (1 / K) / Kb ^ 2 / 2 :=
      (hδε _).trans ((min_le_left _ _).trans (min_le_right _ _))
    refine h1.trans ?_
    have : (1 / K) / Kb ^ 2 ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) / Kb ^ 2) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hratio_lo (by positivity)
    linarith
  have hbase := large_eta_stab hB hA hw0 (hu 0) (hspec 0).1 huY hmY0 (hspec 0).2
    (isUnit_Mof_of_im hB hA (hw 0) (hu 0)) (isUnit_Mof_of_im hB hA (hw 0) (hspec 0).1) hKb
    (hKof _ (hu 0) huκ) (hKof _ (hspec 0).1 hmκ0) (hΔ _ (hseqL n u 0 (Nat.zero_le _))) hδbase
  have h0 : ‖uu 0 - m 0‖ ≤ lam1 := by
    refine hbase.trans ?_
    have ha0 : (1 / K) / Kb ^ 2 ≤
        (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) / Kb ^ 2) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hratio_lo (by positivity)
    have h1 : 2 * Y / ((Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) / Kb ^ 2)) ≤
        2 * Y * K * Kb ^ 2 := by
      calc _ ≤ 2 * Y / ((1 / K) / Kb ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ha0
        _ = 2 * Y * K * Kb ^ 2 := by field_simp
    have h2 : δ (seq n u 0) ≤ lam1 / (2 * Y * K * Kb ^ 2) :=
      (hδε _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc _ ≤ 2 * Y * K * Kb ^ 2 * δ (seq n u 0) := mul_le_mul_of_nonneg_right h1 (hδ0 _)
      _ ≤ 2 * Y * K * Kb ^ 2 * (lam1 / (2 * Y * K * Kb ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = lam1 := by field_simp
  -- the steps
  have hlip : ∀ j < J n u, ‖uu (j + 1) - m (j + 1)‖ ≤ ‖uu j - m j‖ + (K + Cm') * s n := by
    intro j hj
    have hg := hgap n u j hj
    have hg0 : 0 ≤ ‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹) := by
      have := (hw (j + 1)).le; have := (hw j).le; positivity
    have h1 : ‖uu (j + 1) - uu j‖ ≤ K * s n := by
      refine (mn_lip hB hA (hw (j + 1)) (hw j) (Z n ω)).trans ?_
      calc (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) *
            (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)))
          = ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) *
            (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)) := by ring
        _ ≤ K * s n := mul_le_mul hratio_hi hg hg0 hK0.le
    have h2 : ‖m (j + 1) - m j‖ ≤ Cm' * s n :=
      (hmlip n _ _).trans (mul_le_mul_of_nonneg_left hg hCm)
    have e : uu (j + 1) - m (j + 1) = (uu j - m j) + (uu (j + 1) - uu j) - (m (j + 1) - m j) := by
      ring
    rw [e]
    have := norm_sub_le ((uu j - m j) + (uu (j + 1) - uu j)) (m (j + 1) - m j)
    have := norm_add_le (uu j - m j) (uu (j + 1) - uu j)
    linarith
  have hδs : ∀ j ≤ J n u, 2 * δ (seq n u j) / cD ≤ lam1 / 2 := by
    intro j _
    have h := (hδε (seq n u j)).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_le_iff₀ hcD]; nlinarith
  have hst := stab_of_D hB hA w uu m (fun j => δ (seq n u j)) (J n u) hL1 hcD
    (fun j _ => hw j) (fun j _ => hu j) (fun j _ => (hspec j).1) (fun j _ => (hspec j).2)
    (fun j _ => hD n _) (fun j hj => hΔ _ (hseqL n u j hj))
    (fun j _ hj => ⟨(hpert n _ _ (hu j) hj).1, (H.norm_M n _).trans hKL,
      (hpert n _ _ (hu j) hj).2, (H.norm_R n _).trans hKL⟩)
    ((H.norm_A n).trans hKL)
    (by rw [hcardp, hcardn]; nlinarith [H.aspect n])
    h0 hlip hn2 hδs hlam (J n u) le_rfl
  have hfin := stab_one_of_descent hcD (hδ0 _) ((hδε _).trans ((min_le_left _ _).trans
    (min_le_left _ _))) hst
  simp only [uu, m, w, hseqJ] at hfin
  exact hfin

/-- A bound `Im h ≤ Cη` and local perturbation estimates give empirical grid stability
with g = 1 and constant 4C. -/
theorem Model.gstab_iii (H : Model μ p B A Z z φ K)
    (L : ∀ n, U n → Finset (U n)) (seq : ∀ n, U n → ℕ → U n) (J : ∀ n, U n → ℕ)
    (hseqL : ∀ n u j, j ≤ J n u → seq n u j ∈ L n u) (hseqJ : ∀ n u, seq n u (J n u) = u)
    (htop : ∀ n u, 1 ≤ (z n (seq n u 0)).im) {s : ℕ → ℝ}
    (hgap : ∀ n u j, j < J n u → ‖z n (seq n u (j + 1)) - z n (seq n u j)‖ *
      ((z n (seq n u (j + 1))).im⁻¹ * (z n (seq n u j)).im⁻¹) ≤ s n)
    {Cm' : ℝ} (hCm : 0 ≤ Cm')
    (hmlip : ∀ n w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      Cm' * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹)))
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ n w, 1 ≤ (z n w).im →
      κm * ‖mdet (B n) (A n) (z n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z n w)).im)
    (hmY : ∀ n w, ‖mdet (B n) (A n) (z n w)‖ ≤ Ym)
    {C Lc lam1 : ℝ} (hC0 : 0 < C) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hC : ∀ n w, (z n w - phi (A n) (mdet (B n) (A n) (z n w))).im ≤ C * (z n w).im)
    (hpert : ∀ n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z n w)‖ ≤ lam1 →
      ‖Mof (B n) (z n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ 1 / C / 2)
    (hs : ∀ᶠ n : ℕ in atTop, (K + Cm') * s n ≤ lam1 / 2) :
    GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖)
      (fun _ _ => 1) (4 / (1 / C)) := by
  refine H.gstab_of_D L seq J hseqL hseqJ htop hgap hCm hmlip hκm hmκ hmY (one_div_pos.mpr hC0)
    hL1 hKL hlam0 (fun n w => ?_) hpert hlam hs
  have hnpos : 1 ≤ n := H.pos n w
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hp1 : 1 ≤ p n := by
    have hpn' : (n : ℝ) ≤ K * p n := H.aspect_low n
    by_contra h; push Not at h
    have : p n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hpn'
    have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    linarith
  have : Nonempty (Fin (p n)) := ⟨⟨0, by omega⟩⟩
  have hB := H.symm_B n
  have hA := H.symm_A n
  have hw := H.im_z n w
  have hspec := mdet_spec (B := B n) (A := A n) hB hA hw
  exact D_lower_of_imh hB hA hw hspec.1 hspec.2 (isUnit_one_add_smul hA hspec.1)
    (isUnit_Mof_of_im hB hA hw hspec.1) (hC n w)

/-- On every level, `Im h ≤ Cη` and the grid, perturbation and Stieltjes hypotheses give
empirical grid stability with g = 1 and constant 4C. -/
theorem Model.gstab_levels_iii {U : ℕ → ℕ → Type*} {z : ∀ k n, U k n → ℂ}
    {φ : ∀ k n, U k n → ℝ} (H : ∀ k, Model μ p B A Z (z k) (φ k) K)
    (L : ∀ k n, U k n → Finset (U k n)) (seq : ∀ k n, U k n → ℕ → U k n)
    (J : ∀ k n, U k n → ℕ)
    (hseqL : ∀ k n u j, j ≤ J k n u → seq k n u j ∈ L k n u)
    (hseqJ : ∀ k n u, seq k n u (J k n u) = u)
    (htop : ∀ k n u, 1 ≤ (z k n (seq k n u 0)).im) {s : ℕ → ℕ → ℝ}
    (hgap : ∀ k n u j, j < J k n u → ‖z k n (seq k n u (j + 1)) - z k n (seq k n u j)‖ *
      ((z k n (seq k n u (j + 1))).im⁻¹ * (z k n (seq k n u j)).im⁻¹) ≤ s k n)
    {Cm' : ℝ} (hCm : 0 ≤ Cm')
    (hmlip : ∀ k n w w', ‖mdet (B n) (A n) (z k n w) - mdet (B n) (A n) (z k n w')‖ ≤
      Cm' * (‖z k n w - z k n w'‖ * ((z k n w).im⁻¹ * (z k n w').im⁻¹)))
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ k n w, 1 ≤ (z k n w).im →
      κm * ‖mdet (B n) (A n) (z k n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z k n w)).im)
    (hmY : ∀ k n w, ‖mdet (B n) (A n) (z k n w)‖ ≤ Ym)
    {C Lc lam1 : ℝ} (hC0 : 0 < C) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hC : ∀ k n w, (z k n w - phi (A n) (mdet (B n) (A n) (z k n w))).im ≤ C * (z k n w).im)
    (hpert : ∀ k n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z k n w)‖ ≤ lam1 →
      ‖Mof (B n) (z k n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ 1 / C / 2)
    (hs : ∀ k, ∀ᶠ n : ℕ in atTop, (K + Cm') * s k n ≤ lam1 / 2) :
    ∀ k, GStab (L k) (AdmS (z k))
      (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z k n w) (Z n ω)) (z k n w)‖)
      ((fun _ _ _ => (1 : ℝ)) k) (4 / (1 / C)) := fun k =>
  (H k).gstab_iii (L k) (seq k) (J k) (hseqL k) (hseqJ k) (htop k) (hgap k) hCm (hmlip k) hκm
    (hmκ k) (hmY k) hC0 hL1 hKL hlam0 (hC k) (hpert k) hlam (hs k)

/-- Downward closure along a grid: if `P (j+1) → P j` on `[j₁, J)`, then `P` at `j + k` gives
`P` at `j`. -/
theorem grid_down {Pr : ℕ → Prop} {j1 J : ℕ} (hstep : ∀ j, j1 ≤ j → j < J → Pr (j + 1) → Pr j) :
    ∀ k j, j1 ≤ j → j + k ≤ J → Pr (j + k) → Pr j := by
  intro k
  induction k with
  | zero => intro j _ _ h; simpa using h
  | succ k ih =>
    intro j hj hjk h
    have h1 : Pr (j + 1 + k) := by
      rw [show j + 1 + k = j + (k + 1) by ring]; exact h
    have := ih (j + 1) (by omega) (by omega) h1
    exact hstep j hj (by omega) this

/-- The initial resolvent bound `2K + K/c'`, where
`c' = min(1/2, min(κ_m, 1/K)/(4K))`. -/
noncomputable def topKb (K κm : ℝ) : ℝ := 2 * K + K * (min (1 / 2) (min κm (1 / K) / (4 * K)))⁻¹

/-- A residual threshold ensuring that the initial scalar error is at most λ₁. -/
noncomputable def topEps (K κm Ym lam1 : ℝ) : ℝ :=
  min ((1 / K) / topKb K κm ^ 2 / 2) (lam1 / (2 * max Ym K * K * topKb K κm ^ 2))

theorem topKb_pos {K κm : ℝ} (hK : 1 ≤ K) (hκm : 0 < κm) : 0 < topKb K κm := by
  have hK0 : 0 < K := by linarith
  have : 0 < min (1 / 2 : ℝ) (min κm (1 / K) / (4 * K)) :=
    lt_min (by norm_num) (div_pos (lt_min hκm (by positivity)) (by positivity))
  unfold topKb; positivity

theorem topEps_pos {K κm Ym lam1 : ℝ} (hK : 1 ≤ K) (hκm : 0 < κm) (hlam : 0 < lam1) :
    0 < topEps K κm Ym lam1 := by
  have hK0 : 0 < K := by linarith
  have := topKb_pos hK hκm
  have hY : 0 < max Ym K := lt_of_lt_of_le hK0 (le_max_right _ _)
  unfold topEps
  exact lt_min (by positivity) (by positivity)

/-- On one grid at a fixed size and outcome, a small initial residual gives error at most
λ₁ at the top. Successive empirical traces move by at most Ks, and their errors relative
to m increase by at most `(K + Cm')s`. -/
theorem Model.grid_head (H : Model μ p B A Z z φ K) (n : ℕ) (u : U n) (ω : Ω n)
    (seq : ℕ → U n) (J : ℕ) (htop : 1 ≤ (z n (seq 0)).im) {s : ℝ}
    (hgap : ∀ j < J, ‖z n (seq (j + 1)) - z n (seq j)‖ *
      ((z n (seq (j + 1))).im⁻¹ * (z n (seq j)).im⁻¹) ≤ s)
    {Cm' : ℝ} (hCm : 0 ≤ Cm')
    (hmlip : ∀ w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      Cm' * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹)))
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ w, 1 ≤ (z n w).im →
      κm * ‖mdet (B n) (A n) (z n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z n w)).im)
    (hmY : ∀ w, ‖mdet (B n) (A n) (z n w)‖ ≤ Ym) {lam1 δ0 : ℝ} (hlam0 : 0 < lam1)
    (hδ0 : 0 ≤ δ0) (hδ0e : δ0 ≤ topEps K κm Ym lam1)
    (hΔ0 : ‖Resid (B n) (A n) (mn (B n) (A n) (z n (seq 0)) (Z n ω)) (z n (seq 0))‖ ≤ δ0) :
    ‖mn (B n) (A n) (z n (seq 0)) (Z n ω) - mdet (B n) (A n) (z n (seq 0))‖ ≤ lam1 ∧
      (∀ j < J, ‖mn (B n) (A n) (z n (seq (j + 1))) (Z n ω) -
        mn (B n) (A n) (z n (seq j)) (Z n ω)‖ ≤ K * s) ∧
      (∀ j < J, ‖mn (B n) (A n) (z n (seq (j + 1))) (Z n ω) -
          mdet (B n) (A n) (z n (seq (j + 1)))‖ ≤
        ‖mn (B n) (A n) (z n (seq j)) (Z n ω) - mdet (B n) (A n) (z n (seq j))‖ +
          (K + Cm') * s) := by
  have hK1 := H.one_le
  have hK0 : 0 < K := by linarith
  set κ := min κm (1 / K)
  have hκ : 0 < κ := lt_min hκm (by positivity)
  set Y := max Ym K
  have hY : 0 < Y := lt_of_lt_of_le hK0 (le_max_right _ _)
  set c' := min (1 / 2) (κ / (4 * K))
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  have hKbdef : topKb K κm = 2 * K + K * c'⁻¹ := rfl
  set Kb := topKb K κm
  have hKb : 0 < Kb := topKb_pos hK1 hκm
  have hnpos : 1 ≤ n := H.pos n u
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpn' : (n : ℝ) ≤ K * p n := H.aspect_low n
  have hp1 : 1 ≤ p n := by
    by_contra h; push Not at h
    have : p n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hpn'
    have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    linarith
  have : Nonempty (Fin (p n)) := ⟨⟨0, by omega⟩⟩
  have hcardn : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hcardp : (Fintype.card (Fin (p n)) : ℝ) = p n := by simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hratio_hi : (Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n)) ≤ K := by
    rw [hcardn, hcardp, inv_mul_le_iff₀ hn0]; linarith [H.aspect n]
  have hratio_lo : 1 / K ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n)) := by
    rw [hcardn, hcardp, div_le_iff₀ hK0, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn0]
    linarith
  have hB := H.symm_B n
  have hA := H.symm_A n
  set w : ℕ → ℂ := fun j => z n (seq j)
  set uu : ℕ → ℂ := fun j => mn (B n) (A n) (w j) (Z n ω)
  set m : ℕ → ℂ := fun j => mdet (B n) (A n) (w j)
  have hw : ∀ j, 0 < (w j).im := fun j => H.im_z n _
  have hu : ∀ j, 0 < (uu j).im := fun j => mn_im_pos hB hA (hw j) _
  have hspec : ∀ j, SolvesDyson (B n) (A n) (w j) (m j) := fun j => mdet_spec hB hA (hw j)
  have hw0 : 1 ≤ (w 0).im := htop
  have huκ : κ * ‖uu 0‖ ^ 2 ≤ (uu 0).im := by
    have h := mn_stieltjes hB hA (hw 0) (Z n ω)
    have h1 : ‖uu 0‖ ^ 2 ≤ (w 0).im * ‖uu 0‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hw0
    have h2 : (uu 0).im * ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) ≤
        (uu 0).im * K := mul_le_mul_of_nonneg_left hratio_hi (hu 0).le
    have h3 : κ ≤ 1 / K := min_le_right _ _
    have h4 : 1 / K * ‖uu 0‖ ^ 2 ≤ (uu 0).im := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK0]; nlinarith
    calc κ * ‖uu 0‖ ^ 2 ≤ 1 / K * ‖uu 0‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ (uu 0).im := h4
  have hmκ0 : κ * ‖m 0‖ ^ 2 ≤ (m 0).im :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hmκ _ hw0)
  have huY : (uu 0).im ≤ Y := by
    have h := norm_mn_le hB hA (hw 0) (Z n ω)
    have hinv : (w 0).im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw0
    have : ‖uu 0‖ ≤ K := by
      refine h.trans ?_
      calc (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) * (w 0).im⁻¹)
          = ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) * (w 0).im⁻¹ := by ring
        _ ≤ K * 1 := mul_le_mul hratio_hi hinv (by positivity) hK0.le
        _ = K := mul_one K
    exact (Complex.im_le_norm _).trans (this.trans (le_max_right _ _))
  have hmY0 : (m 0).im ≤ Y := (Complex.im_le_norm _).trans ((hmY _).trans (le_max_left _ _))
  have hKof : ∀ v : ℂ, 0 < v.im → κ * ‖v‖ ^ 2 ≤ v.im →
      ‖cx (B n)‖ + ‖w 0 - phi (A n) v‖ ≤ Kb := by
    intro v hv hvκ
    have hR := norm_Rof_le_of_stieltjes hA hκ hK0 (H.norm_A n) hv hvκ
    have h1 : ‖phi (A n) v‖ ≤ K * c'⁻¹ :=
      (norm_phi_le v).trans (mul_le_mul (H.norm_A n) hR (norm_nonneg _) hK0.le)
    have h2 := norm_sub_le (w 0) (phi (A n) v)
    have h3 := H.norm_B n
    have h4 : ‖w 0‖ ≤ K := H.norm_z n _
    rw [hKbdef]; linarith
  have ha0 : (1 / K) / Kb ^ 2 ≤
      (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) / Kb ^ 2) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hratio_lo (by positivity)
  have hδa : δ0 ≤ (1 / K) / Kb ^ 2 / 2 := hδ0e.trans (min_le_left _ _)
  have hδb : δ0 ≤ lam1 / (2 * Y * K * Kb ^ 2) := hδ0e.trans (min_le_right _ _)
  have hbase := large_eta_stab hB hA hw0 (hu 0) (hspec 0).1 huY hmY0 (hspec 0).2
    (isUnit_Mof_of_im hB hA (hw 0) (hu 0)) (isUnit_Mof_of_im hB hA (hw 0) (hspec 0).1) hKb
    (hKof _ (hu 0) huκ) (hKof _ (hspec 0).1 hmκ0) hΔ0 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine hbase.trans ?_
    have h1 : 2 * Y / ((Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) / Kb ^ 2)) ≤
        2 * Y * K * Kb ^ 2 := by
      calc _ ≤ 2 * Y / ((1 / K) / Kb ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ha0
        _ = 2 * Y * K * Kb ^ 2 := by field_simp
    calc _ ≤ 2 * Y * K * Kb ^ 2 * δ0 := mul_le_mul_of_nonneg_right h1 hδ0
      _ ≤ 2 * Y * K * Kb ^ 2 * (lam1 / (2 * Y * K * Kb ^ 2)) :=
          mul_le_mul_of_nonneg_left hδb (by positivity)
      _ = lam1 := by field_simp
  · intro j hj
    have hg := hgap j hj
    have hg0 : 0 ≤ ‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹) := by
      have := (hw (j + 1)).le; have := (hw j).le; positivity
    refine (mn_lip hB hA (hw (j + 1)) (hw j) (Z n ω)).trans ?_
    calc (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) *
          (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)))
        = ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) *
          (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)) := by ring
      _ ≤ K * s := mul_le_mul hratio_hi hg hg0 hK0.le
  · intro j hj
    have hg := hgap j hj
    have hg0 : 0 ≤ ‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹) := by
      have := (hw (j + 1)).le; have := (hw j).le; positivity
    have h1 : ‖uu (j + 1) - uu j‖ ≤ K * s := by
      refine (mn_lip hB hA (hw (j + 1)) (hw j) (Z n ω)).trans ?_
      calc (Fintype.card (Fin n) : ℝ)⁻¹ * ((Fintype.card (Fin (p n)) : ℝ) *
            (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)))
          = ((Fintype.card (Fin n) : ℝ)⁻¹ * Fintype.card (Fin (p n))) *
            (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)) := by ring
        _ ≤ K * s := mul_le_mul hratio_hi hg hg0 hK0.le
    have h2 : ‖m (j + 1) - m j‖ ≤ Cm' * s :=
      (hmlip _ _).trans (mul_le_mul_of_nonneg_left hg hCm)
    have e : uu (j + 1) - m (j + 1) = (uu j - m j) + (uu (j + 1) - uu j) - (m (j + 1) - m j) := by
      ring
    rw [e]
    have := norm_sub_le ((uu j - m j) + (uu (j + 1) - uu j)) (m (j + 1) - m j)
    have := norm_add_le (uu j - m j) (uu (j + 1) - uu j)
    linarith

/-- Initial linear stability and subsequent quadratic edge estimates give a final bound
`|u_J - m_J| ≤ Cδ_J/(g + √δ_J)` under the coordinate movement and smallness hypotheses. -/
theorem edge_tail (uu m Pq Qq : ℕ → ℂ) (dl : ℕ → ℝ) (j1 J : ℕ)
    {cD lam2 ℓ Γ c8 c3 cQ cg Bg g εP εQ ε : ℝ}
    (hcD : 0 < cD) (hΓ : 1 / 4 ≤ Γ) (hc8 : 0 ≤ c8) (hc3 : 0 < c3) (hcQ : 0 < cQ) (hcg : 0 ≤ cg)
    (hj1J : j1 ≤ J) (hst : ∀ j ≤ j1, ‖uu j - m j‖ ≤ 2 * dl j / cD)
    (hlip : ∀ j < J, ‖uu (j + 1) - m (j + 1)‖ ≤ ‖uu j - m j‖ + ℓ) (hℓ : ℓ ≤ lam2 / 2)
    (hδpos : ∀ j, 0 < dl j) (hε : ∀ j, dl j ≤ ε) (hε1 : ε ≤ 1) (hε5 : ε ≤ cD * lam2 / 4)
    (hε7 : ε ≤ cD * cQ / (16 * c3)) (hε8 : ε ≤ cQ ^ 2 / (4 * Γ))
    (hEQ : ∀ j, j1 ≤ j → j ≤ J → ‖uu j - m j‖ ≤ lam2 →
      ‖Pq j - Qq j‖ * ‖Pq j + Qq j‖ ≤ Γ * dl j ∧ ‖uu j - m j‖ ≤ c8 * ‖Pq j - Qq j‖ + dl j ∧
        ‖Pq j - Qq j‖ ≤ c3 * ‖uu j - m j‖)
    (hPmove : ∀ j, j1 ≤ j → j < J → ‖uu j - m j‖ ≤ lam2 → ‖uu (j + 1) - m (j + 1)‖ ≤ lam2 →
      ‖Pq (j + 1) - Pq j‖ ≤ εP)
    (hQmove : ∀ j, j1 ≤ j → j < J → ‖Qq (j + 1) - Qq j‖ ≤ εQ ∧ ‖Qq (j + 1)‖ ≤ ‖Qq j‖)
    (hdl : ∀ j, j1 ≤ j → j < J → dl j ≤ dl (j + 1))
    (hQpos : ∀ j, j1 ≤ j → j ≤ J → 0 < ‖Qq j‖ ∧ 2 * (εP + εQ) ≤ ‖Qq j‖)
    (hQ1 : cQ ≤ ‖Qq j1‖)
    (hsmall : ∀ j, j1 ≤ j → j ≤ J → c8 * ((2 + √5) * √(Γ * dl j)) + dl j ≤ lam2 / 2)
    (hg0 : 0 ≤ g) (hgB : g ≤ Bg) (hgQ : j1 < J → g ≤ cg * ‖Qq J‖) :
    ‖uu J - m J‖ ≤ ((c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * (Bg + 1)) +
        2 / cD * (Bg + 1)) * dl J / (g + √(dl J)) := by
  classical
  have hΓ0 : 0 ≤ Γ := by linarith
  set Bt := Bg + 1
  have hS : 0 < g + √(dl J) := by have := Real.sqrt_pos.mpr (hδpos J); linarith
  have hBt : g + √(dl J) ≤ Bt := by
    have : √(dl J) ≤ 1 := Real.sqrt_le_one.mpr ((hε J).trans hε1)
    linarith
  have hBt0 : 0 ≤ Bt := by linarith
  have hCe0 : 0 ≤ c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * Bt := by
    positivity
  have hq0 : 0 ≤ dl J / (g + √(dl J)) := (div_pos (hδpos J) hS).le
  have e : ∀ K' : ℝ, K' * dl J / (g + √(dl J)) = K' * (dl J / (g + √(dl J))) :=
    fun K' => by ring
  rw [e]
  by_cases hjJ : j1 = J
  · -- the transition index is the endpoint
    have h := hst j1 le_rfl
    rw [hjJ] at h
    have h2 : dl J ≤ Bt * (dl J / (g + √(dl J))) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; nlinarith [hδpos J]
    have h1 : 2 * dl J / cD ≤ 2 / cD * Bt * (dl J / (g + √(dl J))) := by
      calc 2 * dl J / cD = 2 / cD * dl J := by ring
        _ ≤ 2 / cD * (Bt * (dl J / (g + √(dl J)))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 / cD * Bt * (dl J / (g + √(dl J))) := by ring
    refine h.trans (h1.trans ?_)
    have : 0 ≤ (c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * Bt) *
        (dl J / (g + √(dl J))) := mul_nonneg hCe0 hq0
    nlinarith
  · -- the transition index precedes the endpoint
    have hlt : j1 < J := lt_of_le_of_ne hj1J hjJ
    set Λ : ℕ → ℝ := fun j => ‖uu j - m j‖
    set Pr : ℕ → Prop := fun j => 4 * (Γ * dl j) ≤ ‖Qq j‖ ^ 2
    have hPr1 : Pr j1 := by
      show 4 * (Γ * dl j1) ≤ ‖Qq j1‖ ^ 2
      have h1 : dl j1 ≤ cQ ^ 2 / (4 * Γ) := (hε _).trans hε8
      have hΓp : 0 < Γ := by linarith
      have h2 : 4 * (Γ * dl j1) ≤ cQ ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at h1; linarith
      exact h2.trans (pow_le_pow_left₀ hcQ.le hQ1 2)
    have hstep : ∀ j, j1 ≤ j → j < J → Pr (j + 1) → Pr j := by
      intro j hj1 hj h
      have hd := hdl j hj1 hj
      have hq : ‖Qq (j + 1)‖ ≤ ‖Qq j‖ := (hQmove j hj1 hj).2
      show 4 * (Γ * dl j) ≤ ‖Qq j‖ ^ 2
      have h' : 4 * (Γ * dl (j + 1)) ≤ ‖Qq (j + 1)‖ ^ 2 := h
      have h3 : ‖Qq (j + 1)‖ ^ 2 ≤ ‖Qq j‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
      have h4 : Γ * dl j ≤ Γ * dl (j + 1) := mul_le_mul_of_nonneg_left hd hΓ0
      linarith
    set j2 := Nat.findGreatest Pr J
    have hPr2 : Pr j2 := Nat.findGreatest_spec hj1J hPr1
    have hj2J : j2 ≤ J := Nat.findGreatest_le _
    have hthr : ∀ j, j1 ≤ j → j ≤ J → (j ≤ j2 ↔ 4 * (Γ * dl j) ≤ ‖Qq j‖ ^ 2) := by
      intro j hj1 hjJ'
      constructor
      · intro hj
        exact grid_down hstep (j2 - j) j hj1 (by omega)
          (by rw [show j + (j2 - j) = j2 by omega]; exact hPr2)
      · intro hP
        by_contra hc; push Not at hc
        exact Nat.findGreatest_is_greatest hc hjJ' hP
    have hpt : ∀ j, j1 ≤ j → j ≤ J → Λ j ≤ lam2 →
        ‖Pq j - Qq j‖ * ‖Pq j + Qq j‖ ≤ Γ * dl j ∧ Λ j ≤ c8 * ‖Pq j - Qq j‖ + dl j :=
      fun j hj1 hjJ' hΛ => ⟨(hEQ j hj1 hjJ' hΛ).1, (hEQ j hj1 hjJ' hΛ).2.1⟩
    have hmove : ∀ j, j1 ≤ j → j < J → Λ j ≤ lam2 → Λ (j + 1) ≤ lam2 →
        ‖Pq (j + 1) - Qq (j + 1)‖ ≤ ‖Pq j - Qq j‖ + (εP + εQ) ∧
          ‖Qq j‖ ≤ ‖Qq (j + 1)‖ + (εP + εQ) := by
      intro j hj1 hj hΛ hΛ1
      have hP := hPmove j hj1 hj hΛ hΛ1
      have hQ := (hQmove j hj1 hj).1
      have hεP : 0 ≤ εP := (norm_nonneg _).trans hP
      have e1 : Pq (j + 1) - Qq (j + 1) = (Pq j - Qq j) + (Pq (j + 1) - Pq j) -
          (Qq (j + 1) - Qq j) := by ring
      constructor
      · rw [e1]
        have := norm_sub_le ((Pq j - Qq j) + (Pq (j + 1) - Pq j)) (Qq (j + 1) - Qq j)
        have := norm_add_le (Pq j - Qq j) (Pq (j + 1) - Pq j)
        linarith
      · have e2 : Qq j = Qq (j + 1) - (Qq (j + 1) - Qq j) := by ring
        have := norm_sub_le (Qq (j + 1)) (Qq (j + 1) - Qq j)
        rw [← e2] at this
        linarith
    have hqpos : ∀ j, j1 ≤ j → j ≤ j2 → 0 < ‖Qq j‖ ∧ 2 * (εP + εQ) ≤ ‖Qq j‖ :=
      fun j hj1 hj => hQpos j hj1 (hj.trans hj2J)
    have hΛ1 : Λ j1 ≤ 2 * dl j1 / cD := hst j1 le_rfl
    have hb1 : Λ j1 ≤ lam2 / 2 := by
      refine hΛ1.trans ?_
      have h := (hε j1).trans hε5
      rw [div_le_iff₀ hcD]; nlinarith
    have hlam2 : 0 ≤ lam2 := by
      have := hsmall J hlt.le le_rfl
      have : 0 ≤ c8 * ((2 + √5) * √(Γ * dl J)) := by positivity
      linarith [hδpos J]
    have hb2 : ‖Pq j1 - Qq j1‖ < ‖Qq j1‖ / 4 := by
      have h3 := (hEQ j1 le_rfl hj1J (hb1.trans (by linarith))).2.2
      have hd : dl j1 ≤ cD * cQ / (16 * c3) := (hε _).trans hε7
      have h4 : c3 * Λ j1 ≤ c3 * (2 * dl j1 / cD) := mul_le_mul_of_nonneg_left hΛ1 hc3.le
      have h5 : c3 * (2 * dl j1 / cD) ≤ cQ / 8 := by
        have e3 : c3 * (2 * dl j1 / cD) = 2 * c3 * dl j1 / cD := by ring
        rw [e3, div_le_iff₀ hcD]
        rw [le_div_iff₀ (by positivity)] at hd
        nlinarith
      have h3' : ‖Pq j1 - Qq j1‖ ≤ c3 * Λ j1 := h3
      linarith
    have hBJ : g + √(dl J) ≤ Bt := hBt
    have hfin := edge_stab Pq Qq Λ dl j1 j2 J hΓ hc8 hℓ (fun j => (hδpos j).le) hpt
      (fun j _ hj => hlip j hj) hmove hthr hqpos hsmall hb1 hb2 hj1J (hδpos J) hg0 hcg
      (hgQ hlt) hBJ
    rw [e] at hfin
    refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hq0)
    have : 0 ≤ 2 / cD * Bt := by positivity
    linarith

/-- Determinant bounds above a transition index and quadratic coordinate estimates below it
give empirical grid stability. The hypotheses control perturbations, coordinate increments,
residuals and comparison of the weight with the deterministic edge coordinate. -/
theorem Model.gstab_edge (H : Model μ p B A Z z φ K)
    (L : ∀ n, U n → Finset (U n)) (seq : ∀ n, U n → ℕ → U n) (J j1 : ∀ n, U n → ℕ)
    (hseqL : ∀ n u j, j ≤ J n u → seq n u j ∈ L n u) (hseqJ : ∀ n u, seq n u (J n u) = u)
    (hj1J : ∀ n u, j1 n u ≤ J n u)
    (hseqRe : ∀ n u j, j < J n u → (z n (seq n u (j + 1))).re = (z n (seq n u j)).re)
    (hseqIm : ∀ n u j, j < J n u → (z n (seq n u (j + 1))).im ≤ (z n (seq n u j)).im)
    (htop : ∀ n u, 1 ≤ (z n (seq n u 0)).im) {s : ℕ → ℝ}
    (hgap : ∀ n u j, j < J n u → ‖z n (seq n u (j + 1)) - z n (seq n u j)‖ *
      ((z n (seq n u (j + 1))).im⁻¹ * (z n (seq n u j)).im⁻¹) ≤ s n)
    {Cm' : ℝ} (hCm : 0 ≤ Cm')
    (hmlip : ∀ n w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      Cm' * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹)))
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ n w, 1 ≤ (z n w).im →
      κm * ‖mdet (B n) (A n) (z n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z n w)).im)
    (hmY : ∀ n w, ‖mdet (B n) (A n) (z n w)‖ ≤ Ym)
    {cD Lc lam1 : ℝ} (hcD : 0 < cD) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hD : ∀ n u j, j ≤ j1 n u → cD ≤ ‖1 - Sfac1 (B n) (A n) (z n (seq n u j))
      (mdet (B n) (A n) (z n (seq n u j))) (mdet (B n) (A n) (z n (seq n u j))) *
      Sfac2 (A n) (mdet (B n) (A n) (z n (seq n u j))) (mdet (B n) (A n) (z n (seq n u j)))‖)
    (hpert : ∀ n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z n w)‖ ≤ lam1 →
      ‖Mof (B n) (z n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ cD / 2)
    (Pf : ℕ → ℂ → ℂ → ℂ) (Qf : ℕ → ℂ → ℂ) {Γ c8 c3 lam2 δmax cQ cg Bg : ℝ}
    {εP εQ : ℕ → ℝ} (hΓ : 1 / 4 ≤ Γ) (hc8 : 0 ≤ c8) (hc3 : 0 < c3) (hlam2 : 0 < lam2)
    (hδmax : 0 < δmax) (hcQ : 0 < cQ) (hcg : 0 ≤ cg)
    (hEQ : ∀ n u j, j1 n u ≤ j → j ≤ J n u → ∀ (v : ℂ) (δ' : ℝ), 0 < v.im → 0 ≤ δ' →
      δ' ≤ δmax → ‖v - mdet (B n) (A n) (z n (seq n u j))‖ ≤ lam2 →
      ‖Resid (B n) (A n) v (z n (seq n u j))‖ ≤ δ' →
      ‖Pf n (z n (seq n u j)) v - Qf n (z n (seq n u j))‖ *
          ‖Pf n (z n (seq n u j)) v + Qf n (z n (seq n u j))‖ ≤ Γ * δ' ∧
        ‖v - mdet (B n) (A n) (z n (seq n u j))‖ ≤
          c8 * ‖Pf n (z n (seq n u j)) v - Qf n (z n (seq n u j))‖ + δ' ∧
        ‖Pf n (z n (seq n u j)) v - Qf n (z n (seq n u j))‖ ≤
          c3 * ‖v - mdet (B n) (A n) (z n (seq n u j))‖)
    (hPmove : ∀ n u j, j1 n u ≤ j → j < J n u → ∀ v v' : ℂ, 0 < v.im → 0 < v'.im →
      ‖v - mdet (B n) (A n) (z n (seq n u j))‖ ≤ lam2 →
      ‖v' - mdet (B n) (A n) (z n (seq n u (j + 1)))‖ ≤ lam2 → ‖v' - v‖ ≤ K * s n →
      ‖Pf n (z n (seq n u (j + 1))) v' - Pf n (z n (seq n u j)) v‖ ≤ εP n)
    (hQmove : ∀ n u j, j1 n u ≤ j → j < J n u →
      ‖Qf n (z n (seq n u (j + 1))) - Qf n (z n (seq n u j))‖ ≤ εQ n ∧
        ‖Qf n (z n (seq n u (j + 1)))‖ ≤ ‖Qf n (z n (seq n u j))‖)
    (hQpos : ∀ n u j, j1 n u ≤ j → j ≤ J n u →
      0 < ‖Qf n (z n (seq n u j))‖ ∧ 2 * (εP n + εQ n) ≤ ‖Qf n (z n (seq n u j))‖)
    (hQ1 : ∀ n u, cQ ≤ ‖Qf n (z n (seq n u (j1 n u)))‖)
    (g : ∀ n, U n → ℝ) (hg : ∀ n u, 0 ≤ g n u ∧ g n u ≤ Bg)
    (hgQ : ∀ n u, j1 n u < J n u → g n u ≤ cg * ‖Qf n (z n u)‖)
    (hs1 : ∀ᶠ n : ℕ in atTop, (K + Cm') * s n ≤ lam1 / 2)
    (hs2 : ∀ᶠ n : ℕ in atTop, (K + Cm') * s n ≤ lam2 / 2)
    (hsmallE : ∀ᶠ n : ℕ in atTop,
      c8 * ((2 + √5) * √(Γ * (Real.log n)⁻¹)) + (Real.log n)⁻¹ ≤ lam2 / 2) :
    GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g
      ((c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * (Bg + 1)) +
        2 / cD * (Bg + 1)) := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have hΓp : 0 < Γ := by linarith
  have hE := topEps_pos (Ym := Ym) H.one_le hκm hlam0
  have hlog : ∀ᶠ n : ℕ in atTop, (Real.log n)⁻¹ ≤ 1 ∧ (Real.log n)⁻¹ ≤ topEps K κm Ym lam1 ∧
      (Real.log n)⁻¹ ≤ cD * lam1 / 4 ∧ (Real.log n)⁻¹ ≤ cD * lam2 / 4 ∧ (Real.log n)⁻¹ ≤ δmax ∧
      (Real.log n)⁻¹ ≤ cD * cQ / (16 * c3) ∧ (Real.log n)⁻¹ ≤ cQ ^ 2 / (4 * Γ) := by
    have h : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (nhds 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    filter_upwards [h.eventually (ge_mem_nhds one_pos), h.eventually (ge_mem_nhds hE),
      h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < cD * lam1 / 4)),
      h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < cD * lam2 / 4)),
      h.eventually (ge_mem_nhds hδmax),
      h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < cD * cQ / (16 * c3))),
      h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < cQ ^ 2 / (4 * Γ)))]
      with n h1 h2 h3 h3' h4 h5 h6
    exact ⟨h1, h2, h3, h3', h4, h5, h6⟩
  filter_upwards [hlog, hs1, hs2, hsmallE] with n hn1 hn2 hn3 hn4
  obtain ⟨hl1, hlE, hl4, hl5, hlδ, hl7, hl8⟩ := hn1
  intro δ hadm u ω hΔ
  have hnpos : 1 ≤ n := H.pos n u
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hp1 : 1 ≤ p n := by
    have hpn' : (n : ℝ) ≤ K * p n := H.aspect_low n
    by_contra h; push Not at h
    have : p n = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hpn'
    have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    linarith
  have : Nonempty (Fin (p n)) := ⟨⟨0, by omega⟩⟩
  have hB := H.symm_B n
  have hA := H.symm_A n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hδpos : ∀ w, 0 < δ w := fun w => (Real.rpow_pos_of_pos hn0 _).trans_le (hadm.1 w).1
  have hδlog : ∀ w, δ w ≤ (Real.log n)⁻¹ := fun w => (hadm.1 w).2
  have hu : ∀ j, 0 < (mn (B n) (A n) (z n (seq n u j)) (Z n ω)).im :=
    fun j => mn_im_pos hB hA (H.im_z n _) _
  obtain ⟨h0, hustep, hlip⟩ := H.grid_head n u ω (seq n u) (J n u) (htop n u) (hgap n u) hCm
    (hmlip n) hκm (hmκ n) (hmY n) hlam0 (hδpos _).le ((hδlog _).trans hlE)
    (hΔ _ (hseqL n u 0 (Nat.zero_le _)))
  have hpn : (Fintype.card (Fin (p n)) : ℝ) ≤ Lc * Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; nlinarith [H.aspect n]
  have hst := stab_of_D hB hA (fun j => z n (seq n u j))
    (fun j => mn (B n) (A n) (z n (seq n u j)) (Z n ω))
    (fun j => mdet (B n) (A n) (z n (seq n u j))) (fun j => δ (seq n u j)) (j1 n u) hL1 hcD
    (fun j _ => H.im_z n _) (fun j _ => hu j)
    (fun j _ => (mdet_spec hB hA (H.im_z n _)).1) (fun j _ => (mdet_spec hB hA (H.im_z n _)).2)
    (fun j hj => hD n u j hj) (fun j hj => hΔ _ (hseqL n u j (hj.trans (hj1J n u))))
    (fun j _ hj => ⟨(hpert n _ _ (hu j) hj).1, (H.norm_M n _).trans hKL,
      (hpert n _ _ (hu j) hj).2, (H.norm_R n _).trans hKL⟩)
    ((H.norm_A n).trans hKL) hpn h0 (fun j hj => hlip j (lt_of_lt_of_le hj (hj1J n u))) hn2
    (fun j _ => by
      have h := (hδlog (seq n u j)).trans hl4
      rw [div_le_iff₀ hcD]; nlinarith) hlam
  have hfin := edge_tail (fun j => mn (B n) (A n) (z n (seq n u j)) (Z n ω))
    (fun j => mdet (B n) (A n) (z n (seq n u j)))
    (fun j => Pf n (z n (seq n u j)) (mn (B n) (A n) (z n (seq n u j)) (Z n ω)))
    (fun j => Qf n (z n (seq n u j))) (fun j => δ (seq n u j)) (j1 n u) (J n u)
    (ε := (Real.log n)⁻¹) (εP := εP n) (εQ := εQ n) (g := g n u)
    hcD hΓ hc8 hc3 hcQ hcg (hj1J n u) hst hlip hn3 (fun j => hδpos _) (fun j => hδlog _)
    hl1 hl5
    hl7 hl8
    (fun j h1 h2 hΛ => hEQ n u j h1 h2 _ _ (hu j) (hδpos _).le ((hδlog _).trans hlδ) hΛ
      (hΔ _ (hseqL n u j h2)))
    (fun j h1 h2 hΛ hΛ1 => hPmove n u j h1 h2 _ _ (hu j) (hu (j + 1)) hΛ hΛ1 (hustep j h2))
    (fun j h1 h2 => hQmove n u j h1 h2)
    (fun j _ hj => hadm.2 _ _ (hseqRe n u j hj) (hseqIm n u j hj))
    (fun j h1 h2 => hQpos n u j h1 h2) (hQ1 n u)
    (fun j _ _ => by
      have h1 : √(Γ * δ (seq n u j)) ≤ √(Γ * (Real.log n)⁻¹) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hδlog _) hΓ0)
      have h2 : c8 * ((2 + √5) * √(Γ * δ (seq n u j))) ≤
          c8 * ((2 + √5) * √(Γ * (Real.log n)⁻¹)) := by gcongr
      linarith [hδlog (seq n u j)])
    (hg n u).1 (hg n u).2 (fun hlt => by simpa only [hseqJ] using hgQ n u hlt)
  simpa only [hseqJ] using hfin

/-- The edge coordinate, perturbation and grid hypotheses give empirical stability
on every level with a common explicit constant. -/
theorem Model.gstab_levels_edge {U : ℕ → ℕ → Type*} {z : ∀ k n, U k n → ℂ}
    {φ : ∀ k n, U k n → ℝ} (H : ∀ k, Model μ p B A Z (z k) (φ k) K)
    (L : ∀ k n, U k n → Finset (U k n)) (seq : ∀ k n, U k n → ℕ → U k n)
    (J j1 : ∀ k n, U k n → ℕ)
    (hseqL : ∀ k n u j, j ≤ J k n u → seq k n u j ∈ L k n u) (hseqJ : ∀ k n u, seq k n u (J k n u) = u)
    (hj1J : ∀ k n u, j1 k n u ≤ J k n u)
    (hseqRe : ∀ k n u j, j < J k n u → (z k n (seq k n u (j + 1))).re = (z k n (seq k n u j)).re)
    (hseqIm : ∀ k n u j, j < J k n u → (z k n (seq k n u (j + 1))).im ≤ (z k n (seq k n u j)).im)
    (htop : ∀ k n u, 1 ≤ (z k n (seq k n u 0)).im) {s : ℕ → ℕ → ℝ}
    (hgap : ∀ k n u j, j < J k n u → ‖z k n (seq k n u (j + 1)) - z k n (seq k n u j)‖ *
      ((z k n (seq k n u (j + 1))).im⁻¹ * (z k n (seq k n u j)).im⁻¹) ≤ s k n)
    {Cm' : ℝ} (hCm : 0 ≤ Cm')
    (hmlip : ∀ k n w w', ‖mdet (B n) (A n) (z k n w) - mdet (B n) (A n) (z k n w')‖ ≤
      Cm' * (‖z k n w - z k n w'‖ * ((z k n w).im⁻¹ * (z k n w').im⁻¹)))
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ k n w, 1 ≤ (z k n w).im →
      κm * ‖mdet (B n) (A n) (z k n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z k n w)).im)
    (hmY : ∀ k n w, ‖mdet (B n) (A n) (z k n w)‖ ≤ Ym)
    {cD Lc lam1 : ℝ} (hcD : 0 < cD) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hD : ∀ k n u j, j ≤ j1 k n u → cD ≤ ‖1 - Sfac1 (B n) (A n) (z k n (seq k n u j))
      (mdet (B n) (A n) (z k n (seq k n u j))) (mdet (B n) (A n) (z k n (seq k n u j))) *
      Sfac2 (A n) (mdet (B n) (A n) (z k n (seq k n u j))) (mdet (B n) (A n) (z k n (seq k n u j)))‖)
    (hpert : ∀ k n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z k n w)‖ ≤ lam1 →
      ‖Mof (B n) (z k n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ cD / 2)
    (Pf : ℕ → ℕ → ℂ → ℂ → ℂ) (Qf : ℕ → ℕ → ℂ → ℂ) {Γ c8 c3 lam2 δmax cQ cg Bg : ℝ}
    {εP εQ : ℕ → ℕ → ℝ} (hΓ : 1 / 4 ≤ Γ) (hc8 : 0 ≤ c8) (hc3 : 0 < c3) (hlam2 : 0 < lam2)
    (hδmax : 0 < δmax) (hcQ : 0 < cQ) (hcg : 0 ≤ cg)
    (hEQ : ∀ k n u j, j1 k n u ≤ j → j ≤ J k n u → ∀ (v : ℂ) (δ' : ℝ), 0 < v.im → 0 ≤ δ' →
      δ' ≤ δmax → ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖ ≤ lam2 →
      ‖Resid (B n) (A n) v (z k n (seq k n u j))‖ ≤ δ' →
      ‖Pf k n (z k n (seq k n u j)) v - Qf k n (z k n (seq k n u j))‖ *
          ‖Pf k n (z k n (seq k n u j)) v + Qf k n (z k n (seq k n u j))‖ ≤ Γ * δ' ∧
        ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖ ≤
          c8 * ‖Pf k n (z k n (seq k n u j)) v - Qf k n (z k n (seq k n u j))‖ + δ' ∧
        ‖Pf k n (z k n (seq k n u j)) v - Qf k n (z k n (seq k n u j))‖ ≤
          c3 * ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖)
    (hPmove : ∀ k n u j, j1 k n u ≤ j → j < J k n u → ∀ v v' : ℂ, 0 < v.im → 0 < v'.im →
      ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖ ≤ lam2 →
      ‖v' - mdet (B n) (A n) (z k n (seq k n u (j + 1)))‖ ≤ lam2 → ‖v' - v‖ ≤ K * s k n →
      ‖Pf k n (z k n (seq k n u (j + 1))) v' - Pf k n (z k n (seq k n u j)) v‖ ≤ εP k n)
    (hQmove : ∀ k n u j, j1 k n u ≤ j → j < J k n u →
      ‖Qf k n (z k n (seq k n u (j + 1))) - Qf k n (z k n (seq k n u j))‖ ≤ εQ k n ∧
        ‖Qf k n (z k n (seq k n u (j + 1)))‖ ≤ ‖Qf k n (z k n (seq k n u j))‖)
    (hQpos : ∀ k n u j, j1 k n u ≤ j → j ≤ J k n u →
      0 < ‖Qf k n (z k n (seq k n u j))‖ ∧ 2 * (εP k n + εQ k n) ≤ ‖Qf k n (z k n (seq k n u j))‖)
    (hQ1 : ∀ k n u, cQ ≤ ‖Qf k n (z k n (seq k n u (j1 k n u)))‖)
    (g : ∀ k n, U k n → ℝ) (hg : ∀ k n u, 0 ≤ g k n u ∧ g k n u ≤ Bg)
    (hgQ : ∀ k n u, j1 k n u < J k n u → g k n u ≤ cg * ‖Qf k n (z k n u)‖)
    (hs1 : ∀ k, ∀ᶠ n : ℕ in atTop, (K + Cm') * s k n ≤ lam1 / 2)
    (hs2 : ∀ k, ∀ᶠ n : ℕ in atTop, (K + Cm') * s k n ≤ lam2 / 2)
    (hsmallE : ∀ᶠ n : ℕ in atTop,
      c8 * ((2 + √5) * √(Γ * (Real.log n)⁻¹)) + (Real.log n)⁻¹ ≤ lam2 / 2) :
    ∀ k, GStab (L k) (AdmS (z k))
      (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z k n w) (Z n ω)) (z k n w)‖) (g k)
      ((c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * (Bg + 1)) +
        2 / cD * (Bg + 1)) := fun k =>
  (H k).gstab_edge (L k) (seq k) (J k) (j1 k) (hseqL k) (hseqJ k) (hj1J k) (hseqRe k) (hseqIm k) (htop k) (hgap k) hCm (hmlip k) hκm (hmκ k) (hmY k) hcD hL1 hKL hlam0 (hD k) (hpert k) hlam (Pf k) (Qf k) hΓ hc8 hc3 hlam2 hδmax hcQ hcg (hEQ k) (hPmove k) (hQmove k) (hQpos k) (hQ1 k) (g k) (hg k) (hgQ k) (hs1 k) (hs2 k) hsmallE

end GStab

section Slabs
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- Entry, slab and grid hypotheses, together with `Im h ≤ Cη`, local resolvent estimates
and Stieltjes bounds, imply the local law on every level. -/
theorem Model.local_law_slabs_iii {χ : ℕ → ℝ} {C4 cχ : ℝ} {U : ℕ → ℕ → Type*}
    {z : ∀ k n, U k n → ℂ} {φ : ∀ k n, U k n → ℝ}
    (H : ∀ k, Model μ p B A Z (z k) (φ k) K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ6 : 6 * δ₀ < min c (τ / 2) - 4 * δ₀) (hCm : 0 ≤ Cm)
    (hτ1 : τ ≤ 1)
    (hη : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z k n u).im)
    (hη1 : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z k n u).im)
    (hm : ∀ k n u, (mdet (B n) (A n) (z k n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hsδ : ∀ᶠ n : ℕ in atTop, (1 + (n : ℝ) ^ δ₀) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη0 : ∀ n u, 1 ≤ (z 0 n u).im)
    (tp : ∀ k n, U (k + 1) n → U k n) (top : ∀ k n, U (k + 1) n → Bool)
    (hre : ∀ k n u, (z k n (tp k n u)).re = (z (k + 1) n u).re)
    (hle : ∀ k n u, (z (k + 1) n u).im ≤ (z k n (tp k n u)).im)
    (hL : ∀ k n u, (z k n (tp k n u)).im ≤ (n : ℝ) ^ δ₀ * (z (k + 1) n u).im)
    (htopz : ∀ k n u, top k n u = true → z k n (tp k n u) = z (k + 1) n u)
    {L : ∀ k n, U k n → Finset (U k n)} {Cl : ℝ}
    (hLc : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, ((L k n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ k n u, cm * (z k n u).im ≤ (mdet (B n) (A n) (z k n u)).im)
    (hmono : ∀ k n w w', (z k n w).re = (z k n w').re → (z k n w).im ≤ (z k n w').im →
      (mdet (B n) (A n) (z k n w')).im / (z k n w').im ≤
        (mdet (B n) (A n) (z k n w)).im / (z k n w).im)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hmg : ∀ k n u, (mdet (B n) (A n) (z k n u)).im ≤ Cg * 1)
    (pred : ∀ k n, U (k + 1) n → U (k + 1) n)
    (hu : ∀ k n u, u ∈ L (k + 1) n u)
    (hLsub : ∀ k n u w, w ∈ L (k + 1) n u → L (k + 1) n w ⊆ L (k + 1) n u)
    (hLhigh : ∀ k n w w', w' ∈ L (k + 1) n w → w' = w ∨ (z (k + 1) n w).im < (z (k + 1) n w').im)
    (hpred : ∀ k n u w, w ∈ L (k + 1) n u → top k n w = false →
      pred k n w ∈ L (k + 1) n u ∧ (z (k + 1) n w).im < (z (k + 1) n (pred k n w)).im ∧
        ‖z (k + 1) n w - z (k + 1) n (pred k n w)‖ ≤ (n : ℝ) ^ (-5 : ℝ))
    {Cm' : ℝ} (hCm' : 0 ≤ Cm')
    (hmlip : ∀ k n w w', ‖mdet (B n) (A n) (z k n w) - mdet (B n) (A n) (z k n w')‖ ≤
      Cm' * (‖z k n w - z k n w'‖ * ((z k n w).im⁻¹ * (z k n w').im⁻¹)))
    -- deterministic bounds for exterior stability
    (seq : ∀ k n, U k n → ℕ → U k n) (J : ∀ k n, U k n → ℕ)
    (hseqL : ∀ k n u j, j ≤ J k n u → seq k n u j ∈ L k n u)
    (hseqJ : ∀ k n u, seq k n u (J k n u) = u)
    (htop : ∀ k n u, 1 ≤ (z k n (seq k n u 0)).im) {s : ℕ → ℕ → ℝ}
    (hgap : ∀ k n u j, j < J k n u → ‖z k n (seq k n u (j + 1)) - z k n (seq k n u j)‖ *
      ((z k n (seq k n u (j + 1))).im⁻¹ * (z k n (seq k n u j)).im⁻¹) ≤ s k n)
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ k n w, 1 ≤ (z k n w).im →
      κm * ‖mdet (B n) (A n) (z k n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z k n w)).im)
    (hmY : ∀ k n w, ‖mdet (B n) (A n) (z k n w)‖ ≤ Ym)
    {C Lc lam1 : ℝ} (hC0 : 0 < C) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hC : ∀ k n w, (z k n w - phi (A n) (mdet (B n) (A n) (z k n w))).im ≤ C * (z k n w).im)
    (hpert : ∀ k n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z k n w)‖ ≤ lam1 →
      ‖Mof (B n) (z k n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ 1 / C / 2)
    (hs : ∀ k, ∀ᶠ n : ℕ in atTop, (K + Cm') * s k n ≤ lam1 / 2) :
    ∀ k, SDom μ (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
        (fun n u _ =>
          PhiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im)
              (fun n u => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u)
              χ n u ^ 2 /
            (1 + PhiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im)
              (fun n u => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u)
              χ n u)) ∧
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
        (fun n u _ => χ n ^ 2 / (1 + χ n) + ((n : ℝ) * (z k n u).im)⁻¹) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z k n u) (Z n ω) -
          Pimat (B n) (A n) (z k n u) (mdet (B n) (A n) (z k n u)))
        (fun n u _ => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u) :=
  Model.local_law_slabs H E hδ₀ hδ6 hCm hτ1 hη hη1 hm hχ hsδ hη0 tp top hre hle hL htopz
    (g := fun _ _ _ => (1 : ℝ)) (C0 := 4 / (1 / C))
    (Model.gstab_levels_iii H L seq J hseqL hseqJ htop hgap hCm' hmlip hκm hmκ hmY hC0 hL1 hKL
      hlam0 hC hpert hlam hs)
    (by positivity) hLc (fun _ _ _ => zero_le_one) hcm him hmono hCg hmg pred hu hLsub hLhigh
    hpred hCm' hmlip

/-- Entry, slab and grid hypotheses, with determinant bounds above the transition
and quadratic edge coordinate estimates below it, imply the local law on every level. -/
theorem Model.local_law_slabs_edge {χ : ℕ → ℝ} {C4 cχ : ℝ} {U : ℕ → ℕ → Type*}
    {z : ∀ k n, U k n → ℂ} {φ : ∀ k n, U k n → ℝ}
    (H : ∀ k, Model μ p B A Z (z k) (φ k) K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ6 : 6 * δ₀ < min c (τ / 2) - 4 * δ₀) (hCm : 0 ≤ Cm)
    (hτ1 : τ ≤ 1)
    (hη : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z k n u).im)
    (hη1 : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z k n u).im)
    (hm : ∀ k n u, (mdet (B n) (A n) (z k n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hsδ : ∀ᶠ n : ℕ in atTop, (1 + (n : ℝ) ^ δ₀) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη0 : ∀ n u, 1 ≤ (z 0 n u).im)
    (tp : ∀ k n, U (k + 1) n → U k n) (top : ∀ k n, U (k + 1) n → Bool)
    (hre : ∀ k n u, (z k n (tp k n u)).re = (z (k + 1) n u).re)
    (hle : ∀ k n u, (z (k + 1) n u).im ≤ (z k n (tp k n u)).im)
    (hL : ∀ k n u, (z k n (tp k n u)).im ≤ (n : ℝ) ^ δ₀ * (z (k + 1) n u).im)
    (htopz : ∀ k n u, top k n u = true → z k n (tp k n u) = z (k + 1) n u)
    {L : ∀ k n, U k n → Finset (U k n)} {g : ∀ k n, U k n → ℝ} {Cl : ℝ}
    (hLc : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, ((L k n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ k n u, 0 ≤ g k n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ k n u, cm * (z k n u).im ≤ (mdet (B n) (A n) (z k n u)).im)
    (hmono : ∀ k n w w', (z k n w).re = (z k n w').re → (z k n w).im ≤ (z k n w').im →
      (mdet (B n) (A n) (z k n w')).im / (z k n w').im ≤
        (mdet (B n) (A n) (z k n w)).im / (z k n w).im)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hmg : ∀ k n u, (mdet (B n) (A n) (z k n u)).im ≤ Cg * g k n u)
    (pred : ∀ k n, U (k + 1) n → U (k + 1) n)
    (hu : ∀ k n u, u ∈ L (k + 1) n u)
    (hLsub : ∀ k n u w, w ∈ L (k + 1) n u → L (k + 1) n w ⊆ L (k + 1) n u)
    (hLhigh : ∀ k n w w', w' ∈ L (k + 1) n w → w' = w ∨ (z (k + 1) n w).im < (z (k + 1) n w').im)
    (hpred : ∀ k n u w, w ∈ L (k + 1) n u → top k n w = false →
      pred k n w ∈ L (k + 1) n u ∧ (z (k + 1) n w).im < (z (k + 1) n (pred k n w)).im ∧
        ‖z (k + 1) n w - z (k + 1) n (pred k n w)‖ ≤ (n : ℝ) ^ (-5 : ℝ))
    {Cm' : ℝ} (hCm' : 0 ≤ Cm')
    (hmlip : ∀ k n w w', ‖mdet (B n) (A n) (z k n w) - mdet (B n) (A n) (z k n w')‖ ≤
      Cm' * (‖z k n w - z k n w'‖ * ((z k n w).im⁻¹ * (z k n w').im⁻¹)))
    -- deterministic bounds for edge stability
    (seq : ∀ k n, U k n → ℕ → U k n)
    (J j1 : ∀ k n, U k n → ℕ)
    (hseqL : ∀ k n u j, j ≤ J k n u → seq k n u j ∈ L k n u) (hseqJ : ∀ k n u, seq k n u (J k n u) = u)
    (hj1J : ∀ k n u, j1 k n u ≤ J k n u)
    (hseqRe : ∀ k n u j, j < J k n u → (z k n (seq k n u (j + 1))).re = (z k n (seq k n u j)).re)
    (hseqIm : ∀ k n u j, j < J k n u → (z k n (seq k n u (j + 1))).im ≤ (z k n (seq k n u j)).im)
    (htop : ∀ k n u, 1 ≤ (z k n (seq k n u 0)).im) {s : ℕ → ℕ → ℝ}
    (hgap : ∀ k n u j, j < J k n u → ‖z k n (seq k n u (j + 1)) - z k n (seq k n u j)‖ *
      ((z k n (seq k n u (j + 1))).im⁻¹ * (z k n (seq k n u j)).im⁻¹) ≤ s k n)
    {κm Ym : ℝ} (hκm : 0 < κm)
    (hmκ : ∀ k n w, 1 ≤ (z k n w).im →
      κm * ‖mdet (B n) (A n) (z k n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z k n w)).im)
    (hmY : ∀ k n w, ‖mdet (B n) (A n) (z k n w)‖ ≤ Ym)
    {cD Lc lam1 : ℝ} (hcD : 0 < cD) (hL1 : 1 ≤ Lc) (hKL : K ≤ Lc) (hlam0 : 0 < lam1)
    (hD : ∀ k n u j, j ≤ j1 k n u → cD ≤ ‖1 - Sfac1 (B n) (A n) (z k n (seq k n u j))
      (mdet (B n) (A n) (z k n (seq k n u j))) (mdet (B n) (A n) (z k n (seq k n u j))) *
      Sfac2 (A n) (mdet (B n) (A n) (z k n (seq k n u j))) (mdet (B n) (A n) (z k n (seq k n u j)))‖)
    (hpert : ∀ k n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z k n w)‖ ≤ lam1 →
      ‖Mof (B n) (z k n w) (phi (A n) v)‖ ≤ Lc ∧ ‖Rof (A n) v‖ ≤ Lc)
    (hlam : 2 * Lc ^ 12 * lam1 ≤ cD / 2)
    (Pf : ℕ → ℕ → ℂ → ℂ → ℂ) (Qf : ℕ → ℕ → ℂ → ℂ) {Γ c8 c3 lam2 δmax cQ cg Bg : ℝ}
    {εP εQ : ℕ → ℕ → ℝ} (hΓ : 1 / 4 ≤ Γ) (hc8 : 0 ≤ c8) (hc3 : 0 < c3) (hlam2 : 0 < lam2)
    (hδmax : 0 < δmax) (hcQ : 0 < cQ) (hcg : 0 ≤ cg)
    (hEQ : ∀ k n u j, j1 k n u ≤ j → j ≤ J k n u → ∀ (v : ℂ) (δ' : ℝ), 0 < v.im → 0 ≤ δ' →
      δ' ≤ δmax → ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖ ≤ lam2 →
      ‖Resid (B n) (A n) v (z k n (seq k n u j))‖ ≤ δ' →
      ‖Pf k n (z k n (seq k n u j)) v - Qf k n (z k n (seq k n u j))‖ *
          ‖Pf k n (z k n (seq k n u j)) v + Qf k n (z k n (seq k n u j))‖ ≤ Γ * δ' ∧
        ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖ ≤
          c8 * ‖Pf k n (z k n (seq k n u j)) v - Qf k n (z k n (seq k n u j))‖ + δ' ∧
        ‖Pf k n (z k n (seq k n u j)) v - Qf k n (z k n (seq k n u j))‖ ≤
          c3 * ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖)
    (hPmove : ∀ k n u j, j1 k n u ≤ j → j < J k n u → ∀ v v' : ℂ, 0 < v.im → 0 < v'.im →
      ‖v - mdet (B n) (A n) (z k n (seq k n u j))‖ ≤ lam2 →
      ‖v' - mdet (B n) (A n) (z k n (seq k n u (j + 1)))‖ ≤ lam2 → ‖v' - v‖ ≤ K * s k n →
      ‖Pf k n (z k n (seq k n u (j + 1))) v' - Pf k n (z k n (seq k n u j)) v‖ ≤ εP k n)
    (hQmove : ∀ k n u j, j1 k n u ≤ j → j < J k n u →
      ‖Qf k n (z k n (seq k n u (j + 1))) - Qf k n (z k n (seq k n u j))‖ ≤ εQ k n ∧
        ‖Qf k n (z k n (seq k n u (j + 1)))‖ ≤ ‖Qf k n (z k n (seq k n u j))‖)
    (hQpos : ∀ k n u j, j1 k n u ≤ j → j ≤ J k n u →
      0 < ‖Qf k n (z k n (seq k n u j))‖ ∧ 2 * (εP k n + εQ k n) ≤ ‖Qf k n (z k n (seq k n u j))‖)
    (hQ1 : ∀ k n u, cQ ≤ ‖Qf k n (z k n (seq k n u (j1 k n u)))‖)
    (hBg : 0 ≤ Bg) (hgB : ∀ k n u, 0 ≤ g k n u ∧ g k n u ≤ Bg)
    (hgQ : ∀ k n u, j1 k n u < J k n u → g k n u ≤ cg * ‖Qf k n (z k n u)‖)
    (hs1 : ∀ k, ∀ᶠ n : ℕ in atTop, (K + Cm') * s k n ≤ lam1 / 2)
    (hs2 : ∀ k, ∀ᶠ n : ℕ in atTop, (K + Cm') * s k n ≤ lam2 / 2)
    (hsmallE : ∀ᶠ n : ℕ in atTop,
      c8 * ((2 + √5) * √(Γ * (Real.log n)⁻¹)) + (Real.log n)⁻¹ ≤ lam2 / 2) :
    ∀ k, SDom μ (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
        (fun n u _ =>
          PhiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im)
              (fun n u => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u)
              χ n u ^ 2 /
            (g k n u + PhiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im)
              (fun n u => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u)
              χ n u)) ∧
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
        (fun n u _ => χ n ^ 2 / (g k n u + χ n) + ((n : ℝ) * (z k n u).im)⁻¹) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z k n u) (Z n ω) -
          Pimat (B n) (A n) (z k n u) (mdet (B n) (A n) (z k n u)))
        (fun n u _ => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u) := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have hC0 : 0 ≤ ((c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * (Bg + 1)) +
        2 / cD * (Bg + 1)) := by
    have h1 : 0 ≤ c8 * Γ * (cg + 1) := mul_nonneg (mul_nonneg hc8 hΓ0) (by linarith)
    have h2 : 0 ≤ 2 * cg * √Γ + 1 := by nlinarith [mul_nonneg hcg (Real.sqrt_nonneg Γ)]
    have h3 : 0 ≤ c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc8 (by positivity)) (Real.sqrt_nonneg _)) h2
    have h4 : 0 ≤ 2 / cD * (Bg + 1) := mul_nonneg (div_nonneg (by norm_num) hcD.le) (by linarith)
    linarith
  exact Model.local_law_slabs H E hδ₀ hδ6 hCm hτ1 hη hη1 hm hχ hsδ hη0 tp top hre hle hL htopz
    (Model.gstab_levels_edge H L seq J j1 hseqL hseqJ hj1J hseqRe hseqIm htop hgap hCm' hmlip
      hκm hmκ hmY hcD hL1 hKL hlam0 hD hpert hlam Pf Qf hΓ hc8 hc3 hlam2 hδmax hcQ hcg hEQ hPmove
      hQmove hQpos hQ1 g hgB hgQ hs1 hs2 hsmallE)
    hC0 hLc hg hcm him hmono hCg hmg pred hu hLsub hLhigh hpred hCm' hmlip

end Slabs

end AnisotropicLocalLaws
