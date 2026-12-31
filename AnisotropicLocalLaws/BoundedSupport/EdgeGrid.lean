import AnisotropicLocalLaws.BoundedSupport.ExteriorAndBulk

/-! # Vertical grids near a spectral edge

`levJ1` selects where a vertical grid first enters a small edge neighborhood.
`extP` and `extQ` extend edge coordinates to the rest of the domain.
`Model.far_fact` controls scalar error by the residual when the stability factor is bounded below.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Transition index on a vertical grid -/

/-- The region `κ < a`, `Im w < 2a` near the edge `e`. -/
def nearE (e : ℕ → ℝ) (a : ℝ) (n : ℕ) (w : ℂ) : Prop := |w.re - e n| < a ∧ w.im < 2 * a

/-- `g(z) = √(κ + η)`, `κ = |E - e|`. -/
noncomputable def gEdge (e : ℕ → ℝ) (n : ℕ) (w : ℂ) : ℝ := √(|w.re - e n| + w.im)

section J1
variable {τ δ₀ a : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {k n : ℕ} {e : ℕ → ℝ}

open Classical in
/-- `j₁`: the largest index with `Im w_{j₁} ≥ a` if `κ < a` and `η < a`; otherwise `J`. -/
noncomputable def levJ1 (e : ℕ → ℝ) (a : ℝ) (hN : 1 ≤ N) (V : VertDom τ S)
    (u : Lev N S δ₀ k n) : ℕ :=
  if |u.1.re - e n| < a ∧ u.1.im < a then
    Nat.findGreatest (fun j => a ≤ (levSeq hN V u j).1.im) (levJ τ u)
  else levJ τ u

theorem levJ1_le (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    levJ1 e a hN V u ≤ levJ τ u := by
  unfold levJ1; split
  · exact Nat.findGreatest_le _
  · exact le_rfl

/-- The heights are nonincreasing down the grid. -/
theorem levSeq_anti (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ levJ τ u) : (levSeq hN V u j).1.im ≤ (levSeq hN V u i).1.im := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (levSeq_step hτ hN V u hj).1.le.trans (ih (by omega))

theorem levJ1_im (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ k n)
    (ha : a ≤ 1) (hκ : |u.1.re - e n| < a) :
    a ≤ (levSeq hN.1 V u (levJ1 e a hN.1 V u)).1.im := by
  classical
  unfold levJ1; split
  · exact Nat.findGreatest_spec (P := fun j => a ≤ (levSeq hN.1 V u j).1.im) (Nat.zero_le _)
      (ha.trans (levSeq_top hN V u))
  · next h =>
    rw [levSeq_last]
    exact not_lt.mp fun h' => h ⟨hκ, h'⟩

/-- Up to `j₁`, every point has `κ ≥ a` or `Im w ≥ a`. -/
theorem levJ1_far (hτ : 0 ≤ τ) (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ k n)
    (ha : a ≤ 1) {j : ℕ} (hj : j ≤ levJ1 e a hN.1 V u) :
    a ≤ |(levSeq hN.1 V u j).1.re - e n| ∨ a ≤ (levSeq hN.1 V u j).1.im := by
  by_cases hκ : |u.1.re - e n| < a
  · exact Or.inr ((levJ1_im hN V u ha hκ).trans (levSeq_anti hτ hN.1 V u hj (levJ1_le hN.1 V u)))
  · exact Or.inl (not_lt.mp hκ)

/-- If `j₁ < J`, every point from `j₁` on is near the edge. -/
theorem levJ1_near (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n)
    (hm : mesh n ≤ a) (hlt : levJ1 e a hN V u < levJ τ u) {j : ℕ} (hj : levJ1 e a hN V u ≤ j)
    (hjJ : j ≤ levJ τ u) : nearE e a n (levSeq hN V u j).1 := by
  classical
  by_cases h : |u.1.re - e n| < a ∧ u.1.im < a
  · refine ⟨h.1, ?_⟩
    have e1 : levJ1 e a hN V u =
        Nat.findGreatest (fun j => a ≤ (levSeq hN V u j).1.im) (levJ τ u) := ite_eq_left h
    have h1 : ¬ a ≤ (levSeq hN V u (levJ1 e a hN V u + 1)).1.im := by
      rw [e1] at hlt ⊢
      exact Nat.findGreatest_is_greatest (P := fun j => a ≤ (levSeq hN V u j).1.im)
        (Nat.lt_succ_self _) hlt
    have h2 := (levSeq_step hτ hN V u hlt).2
    have h3 := levSeq_anti hτ hN V u hj hjJ
    linarith [not_le.mp h1]
  · have : levJ1 e a hN V u = levJ τ u := ite_eq_right h
    omega

end J1

/-! ### Coordinates away from the edge -/

open Classical in
/-- `P` on `nearE`, and `1 + (v - m)` elsewhere. -/
noncomputable def extP (e : ℕ → ℝ) (a : ℝ) (m : ℕ → ℂ → ℂ) (Pf : ℕ → ℂ → ℂ → ℂ) (n : ℕ)
    (w v : ℂ) : ℂ := if nearE e a n w then Pf n w v else 1 + (v - m n w)

open Classical in
/-- `Q` on `nearE`, and `1` elsewhere. -/
noncomputable def extQ (e : ℕ → ℝ) (a : ℝ) (Qf : ℕ → ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  if nearE e a n w then Qf n w else 1

section Ext
variable {e : ℕ → ℝ} {a : ℝ} {m : ℕ → ℂ → ℂ} {Pf : ℕ → ℂ → ℂ → ℂ} {Qf : ℕ → ℂ → ℂ} {n : ℕ} {w : ℂ}

theorem extP_near (h : nearE e a n w) (v : ℂ) : extP e a m Pf n w v = Pf n w v := ite_eq_left h
theorem extQ_near (h : nearE e a n w) : extQ e a Qf n w = Qf n w := ite_eq_left h
theorem extP_far (h : ¬ nearE e a n w) (v : ℂ) : extP e a m Pf n w v = 1 + (v - m n w) :=
  ite_eq_right h
theorem extQ_far (h : ¬ nearE e a n w) : extQ e a Qf n w = 1 := ite_eq_right h

/-- For `P = 1 + x` and `Q = 1`, the bound `‖x‖ ≤ 2*δ/cD` and `‖x‖ ≤ 1`
control the product of the coordinate sum and difference. -/
theorem far_edge_facts {x : ℂ} {cD δ : ℝ} (hx1 : ‖x‖ ≤ 1) (hx : ‖x‖ ≤ 2 * δ / cD) :
    ‖1 + x - 1‖ * ‖1 + x + 1‖ ≤ 6 / cD * δ ∧ ‖1 + x - 1‖ = ‖x‖ := by
  have e1 : 1 + x - 1 = x := by ring
  have h2 : ‖1 + x + 1‖ ≤ 3 := by
    calc ‖1 + x + 1‖ = ‖x + 2‖ := by congr 1; ring
      _ ≤ ‖x‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [Complex.norm_ofNat]; linarith
  refine ⟨?_, by rw [e1]⟩
  rw [e1]
  calc ‖x‖ * ‖1 + x + 1‖ ≤ ‖x‖ * 3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ 2 * δ / cD * 3 := mul_le_mul_of_nonneg_right hx (by norm_num)
    _ = 6 / cD * δ := by ring

end Ext

/-- `c (2 + √5) √(Γ/log n) + 1/log n → 0` (`hsmallE`). -/
theorem edge_log_small (c Γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * ((2 + √5) * √(Γ * (Real.log n)⁻¹)) + (Real.log n)⁻¹ ≤ ε := by
  have h : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h2 : Tendsto (fun n : ℕ => c * ((2 + √5) * √(Γ * (Real.log n)⁻¹)) + (Real.log n)⁻¹) atTop
      (nhds (c * ((2 + √5) * √(Γ * 0)) + 0)) :=
    (((((h.const_mul Γ).sqrt).const_mul (2 + √5)).const_mul c).add h)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h2
  exact h2.eventually (ge_mem_nhds hε)

section Far
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- A stability-factor lower bound and a sufficiently small parameter error imply
that the error is at most `2*δ/cD` when the residual norm is at most `δ`. -/
theorem Model.far_fact (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) {L cD lam δ : ℝ} {v : ℂ}
    (hL1 : 1 ≤ L) (hKL : K ≤ L) (hcD : 0 < cD) (hv : 0 < v.im)
    (hD : cD ≤ ‖1 - Sfac1 (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))
      (mdet (B n) (A n) (z n u)) * Sfac2 (A n) (mdet (B n) (A n) (z n u))
      (mdet (B n) (A n) (z n u))‖)
    (hp : ‖Mof (B n) (z n u) (phi (A n) v)‖ ≤ L ∧ ‖Rof (A n) v‖ ≤ L)
    (hlam : 2 * L ^ 12 * lam ≤ cD / 2) (hvl : ‖v - mdet (B n) (A n) (z n u)‖ ≤ lam)
    (hΔ : ‖Resid (B n) (A n) v (z n u)‖ ≤ δ) :
    ‖v - mdet (B n) (A n) (z n u)‖ ≤ 2 * δ / cD := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  have hB := H.symm_B n
  have hA := H.symm_A n
  have hw := H.im_z n u
  have hs := mdet_spec (B := B n) (A := A n) hB hA hw
  have hpn : (Fintype.card (Fin (p n)) : ℝ) ≤ L * Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact (H.aspect n).trans (mul_le_mul_of_nonneg_right hKL (Nat.cast_nonneg n))
  exact point_fact hL1 hcD hs.2 (isUnit_one_add_smul hA hv) (isUnit_one_add_smul hA hs.1)
    (isUnit_Mof_of_im hB hA hw hv) (isUnit_Mof_of_im hB hA hw hs.1) hp.1
    ((H.norm_M n u).trans hKL) hp.2 ((H.norm_R n u).trans hKL) ((H.norm_A n).trans hKL) hpn hD hΔ
    hlam hvl

end Far

end AnisotropicLocalLaws
