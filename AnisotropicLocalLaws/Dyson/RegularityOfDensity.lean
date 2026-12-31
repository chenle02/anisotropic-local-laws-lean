import AnisotropicLocalLaws.Dyson.AnalyticContinuation
import AnisotropicLocalLaws.Dyson.LimitingDensity

/-! # Regularity of the deterministic density

`analyticAt_rhoDet` proves real analyticity where the boundary density is positive
and m is locally bounded. `density_regular_of_subset` combines boundary limits and the density identity.
`density_regular` gives these properties outside the exceptional eigenvalues.
`detLaw_atoms_and_density` combines them with the atom mass formula.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

noncomputable section

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeCoefficients (cQA)
open AnisotropicLocalLaws.EdgeBranch (pC)

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- For symmetric A and B, the density is real analytic at any point where m is
locally bounded and the density is positive. -/
theorem analyticAt_rhoDet (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A)
    (hρ : 0 < rhoDet B A E) : AnalyticAt ℝ (rhoDet B A) E := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  obtain ⟨h0, -, -, hz, hm, hh, -⟩ := bdry_spec hB hA hBh hAh hE
  have hc : 0 < (Fintype.card n : ℝ) / (Real.pi * Fintype.card p) :=
    div_pos hN (mul_pos Real.pi_pos hp)
  have hmim : 0 < (mBdry B A E).im := (mul_pos_iff_of_pos_left hc).mp hρ
  have hhim : 0 < (hBdry B A E).im := by
    rcases h0.eq_or_lt with h1 | h1
    · rw [hm, Denominators.im_pC, ← h1, mul_zero] at hmim
      exact absurd hmim (lt_irrefl 0)
    · exact h1
  have hlim : Tendsto (fun z => z - cQA (Fintype.card n : ℝ) hAh.eigenvalues (mdet B A z))
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (hBdry B A E)) := by
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz'
    unfold hdet
    rw [phi_eq_cQA hAh (mdet_spec hB hA hz').1]
  obtain ⟨G, hG, hGs⟩ := (mdet_isSol hB hA hBh hAh).analytic_bdry hN hhim hz hlim
  -- `m(x + i0) = G(x)` for real `x` near `E`
  have hev : ∀ᶠ x : ℝ in 𝓝 E, mBdry B A x = G (x : ℂ) := by
    have h1 : ∀ᶠ w in 𝓝 (E : ℂ), (0 < w.im → mdet B A w = G w) ∧ ContinuousAt G w :=
      hGs.and (hG.eventually_analyticAt.mono fun w hw => hw.continuousAt)
    have h2 : ∀ᶠ x : ℝ in 𝓝 E, ∀ᶠ w in 𝓝 (x : ℂ),
        (0 < w.im → mdet B A w = G w) ∧ ContinuousAt G w :=
      (Complex.continuous_ofReal.tendsto E).eventually h1.eventually_nhds
    filter_upwards [h2] with x hx
    have hGx : ContinuousAt G (x : ℂ) := hx.self_of_nhds.2
    have h3 : Tendsto (fun η : ℝ => G ((x : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
        (𝓝 (G (x : ℂ))) :=
      hGx.tendsto.comp ((tendsto_vertical x).mono_right nhdsWithin_le_nhds)
    have h4 : ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (x : ℂ), mdet B A w = G w :=
      eventually_nhdsWithin_iff.mpr (hx.mono fun w hw => hw.1)
    have h5 : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        mdet B A ((x : ℂ) + (η : ℂ) * Complex.I) = G ((x : ℂ) + (η : ℂ) * Complex.I) :=
      (tendsto_vertical x).eventually h4
    exact (h3.congr' (h5.mono fun η hη => hη.symm)).limUnder_eq
  have han : AnalyticAt ℝ (fun x : ℝ =>
      (Fintype.card n : ℝ) / (Real.pi * Fintype.card p) * (G (x : ℂ)).im) E :=
    analyticAt_const.mul hG.im_ofReal
  refine han.congr ?_
  filter_upwards [hev] with x hx
  unfold rhoDet
  rw [hx]

/-- On a set where m is locally bounded, the vertical boundary values of m and h
exist and are continuous. The deterministic law has continuous density ρ there,
and ρ is real analytic at points where it is positive. -/
theorem density_regular_of_subset (hB : Bᵀ = B) (hA : Aᵀ = A) {S : Set ℝ} (hS : S ⊆ bddSet B A) :
    (∀ E ∈ S,
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) S ∧ ContinuousOn (hBdry B A) S ∧
      (detLaw B A).restrict S =
        (volume.restrict S).withDensity (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) S ∧
      ∀ E ∈ S, 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E :=
  ⟨fun _ hE => ⟨tendsto_mdet_vertical hB hA (hS hE), tendsto_hdet_vertical hB hA (hS hE)⟩,
    (continuousOn_mBdry hB hA).mono hS, (continuousOn_hBdry hB hA).mono hS,
    detLaw_restrict_of_subset hB hA hS, (continuousOn_rhoDet hB hA).mono hS,
    fun _ hE hρ => analyticAt_rhoDet hB hA (hS hE) hρ⟩

/-- The exceptional eigenvalues contain every atom, and multiplicity equal to the
rank of A gives zero mass. Outside this set, the vertical boundary values of m and h
exist and are continuous, and the law has continuous density ρ, analytic where positive. -/
theorem density_regular (hB : Bᵀ = B) (hA : Aᵀ = A) :
    (∀ E : ℝ, 0 < (detLaw B A).real {E} → E ∈ excSet B A) ∧
      (∀ E ∈ spectrum ℝ B, kerDim B E = A.rank → (detLaw B A).real {E} = 0) ∧
      (∀ E ∈ (excSet B A)ᶜ,
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) (excSet B A)ᶜ ∧ ContinuousOn (hBdry B A) (excSet B A)ᶜ ∧
      (detLaw B A).restrict (excSet B A)ᶜ =
        (volume.restrict (excSet B A)ᶜ).withDensity
          (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) (excSet B A)ᶜ ∧
      ∀ E ∈ (excSet B A)ᶜ, 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E := by
  refine ⟨fun E hE => ⟨atom_mem_spectrum hB hA hE, ((atom_pos_iff hB hA).mp hE).le⟩,
    fun E _ hk => ?_, density_regular_of_subset hB hA (compl_excSet_subset_bddSet hB hA)⟩
  rw [detLaw_atom_mass hB hA E, hk]
  simp

/-- The deterministic law has atom mass `p⁻¹ max (kerDim B E - rank A) 0`.
Its atoms are exactly the points with multiplicity greater than the rank of A.
Outside the exceptional eigenvalues it has continuous boundary values and a continuous
density that is analytic where positive. -/
theorem detLaw_atoms_and_density (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ((∀ E : ℝ, (detLaw B A).real {E} =
          (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0) ∧
        ∀ E : ℝ, 0 < (detLaw B A).real {E} ↔ A.rank < kerDim B E) ∧
      (∀ E : ℝ, 0 < (detLaw B A).real {E} → E ∈ excSet B A) ∧
      (∀ E ∈ spectrum ℝ B, kerDim B E = A.rank → (detLaw B A).real {E} = 0) ∧
      (∀ E ∈ (excSet B A)ᶜ,
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (mBdry B A E)) ∧
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
          (𝓝 (hBdry B A E))) ∧
      ContinuousOn (mBdry B A) (excSet B A)ᶜ ∧ ContinuousOn (hBdry B A) (excSet B A)ᶜ ∧
      (detLaw B A).restrict (excSet B A)ᶜ =
        (volume.restrict (excSet B A)ᶜ).withDensity
          (fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ContinuousOn (rhoDet B A) (excSet B A)ᶜ ∧
      ∀ E ∈ (excSet B A)ᶜ, 0 < rhoDet B A E → AnalyticAt ℝ (rhoDet B A) E :=
  ⟨⟨detLaw_atom_mass hB hA, fun _ => atom_pos_iff hB hA⟩, density_regular hB hA⟩

end AnisotropicLocalLaws
