import AnisotropicLocalLaws.Dyson.RegularityOfDensity
import AnisotropicLocalLaws.Dyson.SupportDecomposition
import AnisotropicLocalLaws.Edge.EdgeMass

/-! # The deterministic density on support components

`density_regular_near_eigenvalue` gives continuous boundary values and a density near eigenvalues of B
whose multiplicity is less than the rank of A.
`detLaw_restrict_of_no_atom` identifies the density on sets without atoms.
`decomposition_support_density` separates isolated atoms from interval components
and gives the density on each interval.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

noncomputable section

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeCoefficients (cQA)
open AnisotropicLocalLaws.EdgeBranch (pC)
open AnisotropicLocalLaws.DysonExistence (alphaT)

section Matrix

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-! ### Density near eigenvalues of B -/

/-- Near an eigenvalue b of B with multiplicity less than the rank of A, m is bounded.
The vertical boundary values of m and h exist and are continuous on a real neighborhood.
There the deterministic law has continuous density ρ, analytic wherever positive. -/
theorem density_regular_near_eigenvalue (hB : Bᵀ = B) (hA : Aᵀ = A) {b : ℝ} (hb : b ∈ spectrum ℝ B)
    (hk : kerDim B b < A.rank) :
    ∃ ε : ℝ, 0 < ε ∧
      (∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖z - (b : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M) ∧
      (∀ E ∈ Ioo (b - ε) (b + ε),
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) (Ioo (b - ε) (b + ε)) ∧
      ContinuousOn (hBdry B A) (Ioo (b - ε) (b + ε)) ∧
      (detLaw B A).restrict (Ioo (b - ε) (b + ε)) =
        (volume.restrict (Ioo (b - ε) (b + ε))).withDensity
          (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) (Ioo (b - ε) (b + ε)) ∧
      ∀ E ∈ Ioo (b - ε) (b + ε), 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E := by
  obtain ⟨ε, hε, M, hM⟩ := mdet_bounded_near_eigenvalue hB hA hb hk
  exact ⟨ε / 2, by positivity, ⟨M, fun z hz hzb => hM z hz (by linarith)⟩,
    density_regular_of_subset hB hA (Ioo_subset_bddSet hε hM)⟩

/-! ### The density on the interval components -/

omit [Nonempty p] [Nonempty n] [DecidableEq n] in
/-- The exceptional set `𝒳_n` is finite. -/
theorem excSet_finite (hB : Bᵀ = B) : (excSet B A).Finite := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  exact (Set.finite_range hBh.eigenvalues).subset fun E hE =>
    (mem_spectrum_iff_eig hBh E).mp hE.1

/-- `F` restricted to a set that contains no atom of `F` is absolutely continuous with
density `ρ`.  `A`, `B` are real symmetric. -/
theorem detLaw_restrict_of_no_atom (hB : Bᵀ = B) (hA : Aᵀ = A) {I : Set ℝ}
    (hI : ∀ E ∈ I, (detLaw B A).real {E} = 0) :
    (detLaw B A).restrict I =
      (volume.restrict I).withDensity fun E => ENNReal.ofReal (rhoDet B A E) := by
  have hfin : (excSet B A ∩ I).Finite := (excSet_finite hB).subset inter_subset_left
  have h1 : detLaw B A (excSet B A ∩ I) = 0 := by
    rw [← Set.biUnion_of_singleton (excSet B A ∩ I), measure_biUnion_null_iff hfin.countable]
    intro E hE
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (hI E hE.2)
  have h2 : volume (excSet B A ∩ I) = 0 := hfin.measure_zero volume
  have e1 : (I \ (excSet B A ∩ I) : Set ℝ) =ᵐ[detLaw B A] I := sdiff_null_ae_eq_self h1
  have e2 : (I \ (excSet B A ∩ I) : Set ℝ) =ᵐ[volume] I := sdiff_null_ae_eq_self h2
  have hsub : I \ (excSet B A ∩ I) ⊆ bddSet B A := fun E hE =>
    compl_excSet_subset_bddSet hB hA fun hex => hE.2 ⟨hex, hE.1⟩
  rw [← Measure.restrict_congr_set e1, ← Measure.restrict_congr_set e2]
  exact detLaw_restrict_of_subset hB hA hsub

/-- The restriction of `F` to an interval of a decomposition of `supp F` is absolutely
continuous with density `ρ`. -/
theorem IsSuppDecomp.restrict_Icc (hB : Bᵀ = B) (hA : Aᵀ = A) {N : ℕ} {l u : Fin N → ℝ}
    (H : IsSuppDecomp B A l u) (k : Fin N) :
    (detLaw B A).restrict (Icc (l k) (u k)) =
      (volume.restrict (Icc (l k) (u k))).withDensity
        fun E => ENNReal.ofReal (rhoDet B A E) := by
  refine detLaw_restrict_of_no_atom hB hA fun E hE => ?_
  by_contra h0
  have hpos : 0 < (detLaw B A).real {E} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  rcases H.comp_atom hB hA k ((mem_detAtoms hB hA).mpr hpos) with h | h
  · exact absurd hE.1 (not_le.mpr h)
  · exact absurd hE.2 (not_le.mpr h)

/-- The support is a finite union of ordered nondegenerate compact intervals and
isolated atoms. Each atom is an eigenvalue of B and lies outside the intervals;
on each interval the deterministic law has density ρ. -/
theorem decomposition_support_density (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (N : ℕ) (l u : Fin N → ℝ), IsSuppDecomp B A l u ∧
      (∀ k, ∀ g ∈ detAtoms B A, g < l k ∨ u k < g) ∧
      (∀ g ∈ detAtoms B A, g ∈ spectrum ℝ B ∧
        ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ (detLaw B A).support = {g}) ∧
      ∀ k, (detLaw B A).restrict (Icc (l k) (u k)) =
        (volume.restrict (Icc (l k) (u k))).withDensity
          fun E => ENNReal.ofReal (rhoDet B A E) := by
  obtain ⟨N, l, u, h1, h2, h3⟩ := decomposition_support hB hA
  exact ⟨N, l, u, h1, h2, h3, fun k => h1.restrict_Icc hB hA k⟩

end Matrix

end AnisotropicLocalLaws
