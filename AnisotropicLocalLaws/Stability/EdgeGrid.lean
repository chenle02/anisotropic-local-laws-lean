import AnisotropicLocalLaws.BoundedSupport.EdgeGrid
import AnisotropicLocalLaws.Stability.Grid

/-! # Splitting a vertical grid near an edge

`segPt_dist` and `segPt_anti` control successive points and heights of the grid.
`segJ1` divides the grid at a height threshold when the real part is near the edge.
`segJ1_near` bounds the heights after this index. Auxiliary functions describe the two
branches of the scalar edge coordinate.
-/

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section J1
variable {τ a e : ℝ} {N : ℕ} {z : ℂ}

/-- `|w_{j+1} - w_j| ≤ N⁻⁵` on the grid. -/
theorem segPt_dist (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hz0 : 0 ≤ z.im) {j : ℕ} (hj : j < segJ τ N z) :
    ‖segPt τ N z (j + 1) - segPt τ N z j‖ ≤ mesh N := by
  obtain ⟨s1, s2⟩ := segPt_step hN hτ hz0 hj
  rw [norm_sub_of_re_eq (z := segPt τ N z (j + 1)) (w := segPt τ N z j) rfl, abs_sub_comm,
    abs_of_pos (sub_pos.mpr s1)]
  exact s2

/-- The heights do not increase down the grid. -/
theorem segPt_anti (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hz0 : 0 ≤ z.im) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ segJ τ N z) : (segPt τ N z j).im ≤ (segPt τ N z i).im := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (segPt_step hN hτ hz0 (Nat.lt_of_succ_le hj)).1.le.trans (ih (by omega))

open Classical in
/-- `j₁`: the largest index with `Im w_{j₁} ≥ a` if `κ < a` and `η < a`; otherwise the last. -/
noncomputable def segJ1 (τ : ℝ) (N : ℕ) (e a : ℝ) (z : ℂ) : ℕ :=
  if |z.re - e| < a ∧ z.im < a then
    Nat.findGreatest (fun j => a ≤ (segPt τ N z j).im) (segJ τ N z)
  else segJ τ N z

theorem segJ1_le : segJ1 τ N e a z ≤ segJ τ N z := by
  unfold segJ1; split
  · exact Nat.findGreatest_le _
  · exact le_rfl

theorem segJ1_im (hN : 1 ≤ N) (hT : 1 + mesh N ≤ τ⁻¹) (hz0 : 0 ≤ z.im) (ha : a ≤ 1)
    (hκ : |z.re - e| < a) : a ≤ (segPt τ N z (segJ1 τ N e a z)).im := by
  classical
  unfold segJ1; split
  · exact Nat.findGreatest_spec (P := fun j => a ≤ (segPt τ N z j).im) (Nat.zero_le _)
      (ha.trans (segPt_top hN hT hz0))
  · next h =>
    rw [segPt_last]
    exact not_lt.mp fun h' => h ⟨hκ, h'⟩

/-- Up to `j₁`, every point has `κ ≥ a` or `Im w ≥ a`. -/
theorem segJ1_far (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hT : 1 + mesh N ≤ τ⁻¹) (hz0 : 0 ≤ z.im)
    (ha : a ≤ 1) {j : ℕ} (hj : j ≤ segJ1 τ N e a z) :
    a ≤ |(segPt τ N z j).re - e| ∨ a ≤ (segPt τ N z j).im := by
  by_cases hκ : |z.re - e| < a
  · exact Or.inr ((segJ1_im hN hT hz0 ha hκ).trans (segPt_anti hN hτ hz0 hj segJ1_le))
  · exact Or.inl (not_lt.mp hκ)

/-- If `j₁` is not the last index, every point from `j₁` on has `κ < a` and `Im w < 2a`. -/
theorem segJ1_near (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hz0 : 0 ≤ z.im) (hm : mesh N ≤ a)
    (hlt : segJ1 τ N e a z < segJ τ N z) {j : ℕ} (hj : segJ1 τ N e a z ≤ j)
    (hjJ : j ≤ segJ τ N z) :
    |(segPt τ N z j).re - e| < a ∧ (segPt τ N z j).im < 2 * a := by
  classical
  by_cases h : |z.re - e| < a ∧ z.im < a
  · refine ⟨h.1, ?_⟩
    have e1 : segJ1 τ N e a z =
        Nat.findGreatest (fun j => a ≤ (segPt τ N z j).im) (segJ τ N z) := by
      unfold segJ1; exact ite_eq_left h
    have h1 : ¬ a ≤ (segPt τ N z (segJ1 τ N e a z + 1)).im := by
      rw [e1] at hlt ⊢
      exact Nat.findGreatest_is_greatest (P := fun j => a ≤ (segPt τ N z j).im)
        (Nat.lt_succ_self _) hlt
    have h2 := (segPt_step hN hτ hz0 hlt).2
    have h3 := segPt_anti hN hτ hz0 hj hjJ
    linarith [not_le.mp h1]
  · have : segJ1 τ N e a z = segJ τ N z := by
      unfold segJ1; exact ite_eq_right h
    omega

end J1

section Ext
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {ψ : ℂ → ℂ} {B : Matrix p p ℝ} {A : Matrix n n ℝ} {e a : ℝ} {w : ℂ}

open Classical in
/-- `P = ψ(w - φ(v))` where `κ < a`, `Im w < 2a`, and `1 + (v - m(w))` elsewhere. -/
noncomputable def edgeP (ψ : ℂ → ℂ) (B : Matrix p p ℝ) (A : Matrix n n ℝ) (e a : ℝ)
    (w v : ℂ) : ℂ :=
  if |w.re - e| < a ∧ w.im < 2 * a then ψ (w - phi A v) else 1 + (v - mdet B A w)

open Classical in
/-- `Q = ψ(w - φ(m(w)))` where `κ < a`, `Im w < 2a`, and `1` elsewhere. -/
noncomputable def edgeQ (ψ : ℂ → ℂ) (B : Matrix p p ℝ) (A : Matrix n n ℝ) (e a : ℝ)
    (w : ℂ) : ℂ :=
  if |w.re - e| < a ∧ w.im < 2 * a then ψ (w - phi A (mdet B A w)) else 1

theorem edgeP_near (h : |w.re - e| < a ∧ w.im < 2 * a) (v : ℂ) :
    edgeP ψ B A e a w v = ψ (w - phi A v) := by
  unfold edgeP; exact ite_eq_left h

theorem edgeQ_near (h : |w.re - e| < a ∧ w.im < 2 * a) :
    edgeQ ψ B A e a w = ψ (w - phi A (mdet B A w)) := by
  unfold edgeQ; exact ite_eq_left h

theorem edgeP_far (h : ¬ (|w.re - e| < a ∧ w.im < 2 * a)) (v : ℂ) :
    edgeP ψ B A e a w v = 1 + (v - mdet B A w) := by
  unfold edgeP; exact ite_eq_right h

theorem edgeQ_far (h : ¬ (|w.re - e| < a ∧ w.im < 2 * a)) : edgeQ ψ B A e a w = 1 := by
  unfold edgeQ; exact ite_eq_right h

end Ext

end AnisotropicLocalLaws
