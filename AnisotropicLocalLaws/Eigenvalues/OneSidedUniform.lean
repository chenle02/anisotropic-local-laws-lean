import AnisotropicLocalLaws.Eigenvalues.OneSidedSelection

/-! # Uniform exclusion beyond a regular extreme edge

`one_sided_right_uniform` and `one_sided_left_uniform` give common size thresholds
for all models with fixed standing parameters and a regular greatest or least support point.
The exclusion distance is n^{-2/3+ε}, with failure probability at most n^{-D}.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- For fixed standing parameters and positive ε and D, a common threshold bounds
by n^{-D} the probability of an eigenvalue at or above `e + n^{-2/3+ε}`,
for all models with a regular greatest support point. -/
theorem one_sided_right_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (hc : 0 < cχ) (hτ : 0 < τ) (_hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (_H : ModelAt M τ₀ C4 cχ r),
      ∀ e : ℝ, IsGreatest (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        M.μ.real {ω | ¬ (∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
          x < e + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε))} ≤ (n : ℝ) ^ (-D) := by
  have h0' : 0 < min τ₀ (1 / 2 : ℝ) := lt_min h0 (by norm_num)
  have hc' : 0 < min cχ (1 / 2 : ℝ) := lt_min hc (by norm_num)
  have ht : 0 < min τ (1 / 8 : ℝ) := lt_min hτ (by norm_num)
  have key := oneSided_select_right (τ₀ := min τ₀ (1 / 2)) (τ := min τ (1 / 8))
    (C4 := max C4 1) (cχ := min cχ (1 / 2)) (r := r)
    h0' (min_le_right _ _) (le_max_right _ _) hc' (min_le_right _ _) (min_le_right _ _)
    (P := fun n T => T.1.μ.real {ω | ¬ (∀ x ∈
      spectrum ℝ ((T.1.Z ω)ᵀ * T.1.A * T.1.Z ω + T.1.B), x < T.2 + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε))} ≤ (n : ℝ) ^ (-D))
    (fun s e hs he => by
      have H := modelSeq_of_modelAt h0' (by linarith [min_le_right τ₀ (1 / 2 : ℝ)])
        (by linarith [le_max_right C4 1]) hc' hs
      exact one_sided_right H ht (by linarith [min_le_right τ (1 / 8 : ℝ)])
        (by norm_num : 1 ≤ 2) he ε hε D hD)
  filter_upwards [key, eventually_ge_atTop 2] with n hn hn2 M H e hm hr
  exact hn (M, e) ⟨H.relax (by omega) h0' (min_le_left _ _)
    (le_max_left _ _) (min_le_left _ _), fun _ => ⟨hm,
      hr.imp (fun _ h => h.mono_tau (min_le_left _ _))⟩⟩

/-- For fixed standing parameters and positive ε and D, a common threshold bounds
by n^{-D} the probability of an eigenvalue at or below `e - n^{-2/3+ε}`,
for all models with a regular least support point. -/
theorem one_sided_left_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (hc : 0 < cχ) (hτ : 0 < τ) (_hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (_H : ModelAt M τ₀ C4 cχ r),
      ∀ e : ℝ, IsLeast (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        M.μ.real {ω | ¬ (∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
          e - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) < x)} ≤ (n : ℝ) ^ (-D) := by
  have h0' : 0 < min τ₀ (1 / 2 : ℝ) := lt_min h0 (by norm_num)
  have hc' : 0 < min cχ (1 / 2 : ℝ) := lt_min hc (by norm_num)
  have ht : 0 < min τ (1 / 8 : ℝ) := lt_min hτ (by norm_num)
  have key := oneSided_select_left (τ₀ := min τ₀ (1 / 2)) (τ := min τ (1 / 8))
    (C4 := max C4 1) (cχ := min cχ (1 / 2)) (r := r)
    h0' (min_le_right _ _) (le_max_right _ _) hc' (min_le_right _ _) (min_le_right _ _)
    (P := fun n T => T.1.μ.real {ω | ¬ (∀ x ∈
      spectrum ℝ ((T.1.Z ω)ᵀ * T.1.A * T.1.Z ω + T.1.B), T.2 - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) < x)} ≤ (n : ℝ) ^ (-D))
    (fun s e hs he => by
      have H := modelSeq_of_modelAt h0' (by linarith [min_le_right τ₀ (1 / 2 : ℝ)])
        (by linarith [le_max_right C4 1]) hc' hs
      exact one_sided_left H ht (by linarith [min_le_right τ (1 / 8 : ℝ)])
        (by norm_num : 1 ≤ 2) he ε hε D hD)
  filter_upwards [key, eventually_ge_atTop 2] with n hn hn2 M H e hm hr
  exact hn (M, e) ⟨H.relax (by omega) h0' (min_le_left _ _)
    (le_max_left _ _) (min_le_left _ _), fun _ => ⟨hm,
      hr.imp (fun _ h => h.mono_tau (min_le_left _ _))⟩⟩

end AnisotropicLocalLaws
