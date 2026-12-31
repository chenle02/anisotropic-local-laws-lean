import AnisotropicLocalLaws.Eigenvalues.OneSidedUniform

/-! # Uniform rigidity near a regular extreme edge

`rigidity_right_uniform` and `rigidity_left_uniform` choose a positive edge window
from the deterministic parameters alone. For fixed standing parameters they give
common probability thresholds over all admissible models and indices in the window.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- A window width depending only on τ₀ and τ gives a common size threshold for
rigidity tail bounds at scale `j^{-1/3}n^{-2/3}`, uniformly over models with a
regular greatest support point and deterministic indices in that window. -/
theorem rigidity_right_uniform {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (_hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ∀ {ε D : ℝ}, 0 < ε → 0 < D →
      ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (H : ModelAt M τ₀ C4 cχ r),
        ∀ e : ℝ, IsGreatest (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        ∀ j : ℕ, 1 ≤ j → j ≤ M.p →
          e - c ≤ classLoc (detLaw M.B M.A) M.p j →
          classLoc (detLaw M.B M.A) M.p j ≤ e →
          M.μ.real {ω | (n : ℝ) ^ ε * ((j : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) <
            |ordEig (physH_hermitian H.symm_B H.symm_A (M.Z ω)) j -
              classLoc (detLaw M.B M.A) M.p j|} ≤ (n : ℝ) ^ (-D) := by
  have h0' : 0 < min τ₀ (1 / 2 : ℝ) := lt_min h0 (by norm_num)
  have ht : 0 < min τ (1 / 8 : ℝ) := lt_min hτ (by norm_num)
  obtain ⟨c, hc0, h⟩ := rigidity_right.{u} h0' ht (by linarith [min_le_right τ (1 / 8 : ℝ)])
  refine ⟨c, hc0, ?_⟩
  intro C4 cχ r hc ε D hε hD
  have hc' : 0 < min cχ (1 / 2 : ℝ) := lt_min hc (by norm_num)
  have key := oneSided_select_right (τ₀ := min τ₀ (1 / 2)) (τ := min τ (1 / 8))
    (C4 := max C4 1) (cχ := min cχ (1 / 2)) (r := r)
    h0' (min_le_right _ _) (le_max_right _ _) hc' (min_le_right _ _) (min_le_right _ _)
    (P := fun n T => ∀ (hB : T.1.Bᵀ = T.1.B) (hA : T.1.Aᵀ = T.1.A) (j : ℕ),
      1 ≤ j → j ≤ T.1.p → T.2 - c ≤ classLoc (detLaw T.1.B T.1.A) T.1.p j → classLoc (detLaw T.1.B T.1.A) T.1.p j ≤ T.2 →
      T.1.μ.real {ω | (n : ℝ) ^ ε * ((j : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) <
        |ordEig (physH_hermitian hB hA (T.1.Z ω)) j - classLoc (detLaw T.1.B T.1.A) T.1.p j|} ≤ (n : ℝ) ^ (-D))
    (fun s e hs he => by
      have H := modelSeq_of_modelAt h0' (by linarith [min_le_right τ₀ (1 / 2 : ℝ)])
        (by linarith [le_max_right C4 1]) hc' hs
      have hsdom := h H (by norm_num : 1 ≤ 2) he
      filter_upwards [hsdom ε hε D hD] with n hn hB hA j hj1 hj2 hg1 hg2
      exact hn ⟨j, ⟨hj1, hj2⟩, hg1, hg2⟩)
  filter_upwards [key, eventually_ge_atTop 2] with n hn hn2 M H e hm hr j hj1 hj2 hg1 hg2
  exact hn (M, e) ⟨H.relax (by omega) h0' (min_le_left _ _)
    (le_max_left _ _) (min_le_left _ _), fun _ => ⟨hm,
      hr.imp (fun _ hh => hh.mono_tau (min_le_left _ _))⟩⟩
    H.symm_B H.symm_A j hj1 hj2 hg1 hg2

/-- A window width depending only on τ₀ and τ gives a common size threshold for
rigidity tail bounds at scale `(p + 1 - j)^{-1/3}n^{-2/3}`, uniformly over models with a
regular least support point and deterministic indices in that window. -/
theorem rigidity_left_uniform {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (_hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ∀ {ε D : ℝ}, 0 < ε → 0 < D →
      ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (H : ModelAt M τ₀ C4 cχ r),
        ∀ e : ℝ, IsLeast (detLaw M.B M.A).support e →
        (∃ he, IsRegularEdge M.B M.A τ e he) →
        ∀ j : ℕ, 1 ≤ j → j ≤ M.p →
          e ≤ classLoc (detLaw M.B M.A) M.p j →
          classLoc (detLaw M.B M.A) M.p j ≤ e + c →
          M.μ.real {ω | (n : ℝ) ^ ε * (((M.p : ℝ) + 1 - (j : ℝ)) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) <
            |ordEig (physH_hermitian H.symm_B H.symm_A (M.Z ω)) j -
              classLoc (detLaw M.B M.A) M.p j|} ≤ (n : ℝ) ^ (-D) := by
  have h0' : 0 < min τ₀ (1 / 2 : ℝ) := lt_min h0 (by norm_num)
  have ht : 0 < min τ (1 / 8 : ℝ) := lt_min hτ (by norm_num)
  obtain ⟨c, hc0, h⟩ := rigidity_left.{u} h0' ht (by linarith [min_le_right τ (1 / 8 : ℝ)])
  refine ⟨c, hc0, ?_⟩
  intro C4 cχ r hc ε D hε hD
  have hc' : 0 < min cχ (1 / 2 : ℝ) := lt_min hc (by norm_num)
  have key := oneSided_select_left (τ₀ := min τ₀ (1 / 2)) (τ := min τ (1 / 8))
    (C4 := max C4 1) (cχ := min cχ (1 / 2)) (r := r)
    h0' (min_le_right _ _) (le_max_right _ _) hc' (min_le_right _ _) (min_le_right _ _)
    (P := fun n T => ∀ (hB : T.1.Bᵀ = T.1.B) (hA : T.1.Aᵀ = T.1.A) (j : ℕ),
      1 ≤ j → j ≤ T.1.p → T.2 ≤ classLoc (detLaw T.1.B T.1.A) T.1.p j → classLoc (detLaw T.1.B T.1.A) T.1.p j ≤ T.2 + c →
      T.1.μ.real {ω | (n : ℝ) ^ ε * (((T.1.p : ℝ) + 1 - (j : ℝ)) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) <
        |ordEig (physH_hermitian hB hA (T.1.Z ω)) j - classLoc (detLaw T.1.B T.1.A) T.1.p j|} ≤ (n : ℝ) ^ (-D))
    (fun s e hs he => by
      have H := modelSeq_of_modelAt h0' (by linarith [min_le_right τ₀ (1 / 2 : ℝ)])
        (by linarith [le_max_right C4 1]) hc' hs
      have hsdom := h H (by norm_num : 1 ≤ 2) he
      filter_upwards [hsdom ε hε D hD] with n hn hB hA j hj1 hj2 hg1 hg2
      exact hn ⟨j, ⟨hj1, hj2⟩, hg1, hg2⟩)
  filter_upwards [key, eventually_ge_atTop 2] with n hn hn2 M H e hm hr j hj1 hj2 hg1 hg2
  exact hn (M, e) ⟨H.relax (by omega) h0' (min_le_left _ _)
    (le_max_left _ _) (min_le_left _ _), fun _ => ⟨hm,
      hr.imp (fun _ hh => hh.mono_tau (min_le_left _ _))⟩⟩
    H.symm_B H.symm_A j hj1 hj2 hg1 hg2

end AnisotropicLocalLaws
