import AnisotropicLocalLaws.Dyson.LimitingMeasure

/-! # Support data and real boundary limits

`SuppData` records interval components, atoms, and nonzero denominators off the support.
`SuppData.gap_a` and `SuppData.gap_c` derive separation bounds from this data.
The remaining declarations specialize the data to matrix eigenvalues and identify
vertical limits of m and h outside the deterministic support.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

/-- A support decomposition into a finite atom set and disjoint nondegenerate intervals,
with denominator and spectral avoidance conditions outside the support. -/
structure SuppData (F : Measure ℝ) (y n : ℝ) {N : ℕ} (a : Fin N → ℝ) (specB : Set ℝ)
    (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) : Prop where
  /-- `supp F` is the union of the atoms and the interval components. -/
  supp_eq : F.support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k)
  /-- The interval components are nondegenerate. -/
  lt : ∀ k, l k < u k
  /-- The interval components are pairwise disjoint. -/
  comp_disj : Pairwise fun j k => Disjoint (Icc (l j) (u j)) (Icc (l k) (u k))
  /-- Every atom has positive mass. -/
  atom_pos : ∀ g ∈ atoms, 0 < F.real {g}
  /-- An interval component contains no atom. -/
  comp_atom : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g
  /-- Off the support, `1 + a m(x)` is nonzero for each listed eigenvalue a. -/
  gapA : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0
  /-- Off the support, the transformed parameter h(x) avoids the spectrum of B. -/
  gapB : ∀ x, OffSupp atoms l u x → x - phiA a n (y * stj F x) ∉ specB

/-- Off the support of a measure there is a positive distance to its mass. -/
theorem exists_dist_of_notMem_support {F : Measure ℝ} {x : ℝ} (hx : x ∉ F.support) :
    ∃ d > 0, ∀ᵐ t ∂F, d ≤ |t - x| := by
  obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp Measure.isOpen_compl_support x hx
  refine ⟨d, hd, ?_⟩
  filter_upwards [Measure.support_mem_ae (μ := F)] with t ht
  by_contra hlt
  exact hb (by rw [Metric.mem_ball, Real.dist_eq]; exact not_le.mp hlt) ht

section SuppData
variable {F : Measure ℝ} {y n : ℝ} {N : ℕ} {a : Fin N → ℝ} {specB : Set ℝ} {atoms : Finset ℝ}
  {ι : Type*} {l u : ι → ℝ} {τs γ : ℝ}

/-- The measure is carried by the listed atoms and interval components. -/
theorem SuppData.carried (H : SuppData F y n a specB atoms l u) :
    ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Icc (l k) (u k) := by
  filter_upwards [Measure.support_mem_ae (μ := F)] with t ht
  rwa [H.supp_eq, mem_union, mem_iUnion, Finset.mem_coe] at ht

/-- If atoms are separated from interval endpoints and some listed a is nonzero,
each atom is separated from all other atoms and all interval components. -/
theorem SuppData.gap_a [IsProbabilityMeasure F] (H : SuppData F y n a specB atoms l u) (hy : 0 < y)
    (hτ : 0 < τs) (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms) :
    (∀ g ∈ atoms, g ≠ γ → τs ≤ |g - γ|) ∧ ∀ k, ∀ t ∈ Icc (l k) (u k), τs < |t - γ| :=
  atom_gap_a a hy hτ H.carried H.atom_pos H.comp_atom hsep H.gapA hA hγ

/-- Under atom and endpoint separation by τs, the presence of an atom implies
`|a_i| ≥ τs / (2y)` for each nonzero listed a_i. -/
theorem SuppData.gap_c [IsProbabilityMeasure F] (H : SuppData F y n a specB atoms l u) (hy : 0 < y)
    (hτ : 0 < τs) (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms) : ∀ i, a i ≠ 0 → τs / (2 * y) ≤ |a i| :=
  atom_gap_c a hy hτ H.carried H.atom_pos H.comp_atom hsep H.gapA hA hγ

end SuppData

section Model
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The eigenvalues of real symmetric A in decreasing order, indexed by its dimension. -/
noncomputable def eigList (hA : Aᵀ = A) : Fin (Fintype.card n) → ℝ :=
  (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues₀

/-- Support data for the deterministic law, its aspect ratio, the eigenvalues of A,
and the spectrum of B. -/
abbrev ModelSupp (hA : Aᵀ = A) (B : Matrix p p ℝ) (atoms : Finset ℝ) {ι : Type*}
    (l u : ι → ℝ) : Prop :=
  SuppData (detLaw B A) ((Fintype.card p : ℝ) / Fintype.card n) (Fintype.card n) (eigList hA)
    (spectrum ℝ B) atoms l u

/-- The complex self-energy at a real argument equals the real eigenvalue sum. -/
theorem cQA_ofReal_eq_phiA (hA : Aᵀ = A) (hAh : (cx A).IsHermitian) (x : ℝ) :
    EdgeCoefficients.cQA (Fintype.card n : ℝ) hAh.eigenvalues (x : ℂ) =
      (phiA (eigList hA) (Fintype.card n) x : ℂ) := by
  rw [EdgeCoefficients.cQA, phiA]
  push_cast
  congr 1
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    fun i => (eigList hA i : ℂ) / (1 + (eigList hA i : ℂ) * (x : ℂ))

section Limits
variable [Nonempty p] [Nonempty n]

/-- **The boundary value of `m` off the support**: `m(x + iη) → (p/n) ∫ (t - x)⁻¹ F(dt)`. -/
theorem tendsto_mdet_off (hB : Bᵀ = B) (hA : Aᵀ = A) {x : ℝ} (hx : x ∉ (detLaw B A).support) :
    Tendsto (fun η : ℝ => mdet B A ⟨x, η⟩) (𝓝[>] 0)
      (𝓝 (((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x : ℝ) : ℂ)) := by
  obtain ⟨d, hd, h⟩ := exists_dist_of_notMem_support hx
  rw [Complex.ofReal_mul]
  refine ((stieltjes_tendsto_off (detLaw B A) hd h).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (mdet_rep hB hA ⟨x, η⟩ hη).symm

/-- Outside the support, h(x + iη) tends to `x - φ(m(x))` as η decreases to zero
when all self-energy denominators at x are nonzero. -/
theorem tendsto_h_off (hB : Bᵀ = B) (hA : Aᵀ = A) {x : ℝ} (hx : x ∉ (detLaw B A).support)
    (hne : ∀ i, 1 + eigList hA i *
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) ≠ 0) :
    Tendsto (fun η : ℝ => (⟨x, η⟩ : ℂ) - phi A (mdet B A ⟨x, η⟩)) (𝓝[>] 0)
      (𝓝 ((x - phiA (eigList hA) (Fintype.card n)
        ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) : ℝ) : ℂ)) := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hl : Tendsto (fun η : ℝ => (⟨x, η⟩ : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h1 : Continuous fun η : ℝ => (⟨x, η⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact tendsto_nhdsWithin_of_tendsto_nhds (h1.tendsto 0)
  have hc := (DysonExistence.cQA_differentiableAt (N := (Fintype.card n : ℝ))
    (d := hAh.eigenvalues)
    (s := (((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x : ℝ) : ℂ))
    fun i => by exact_mod_cast hne _).continuousAt
  have h2 := hc.tendsto.comp (tendsto_mdet_off hB hA hx)
  rw [cQA_ofReal_eq_phiA hA hAh] at h2
  rw [Complex.ofReal_sub]
  refine hl.sub (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (phi_eq_cQA hAh (mdet_spec (z := ⟨x, η⟩) hB hA hη).1).symm

end Limits

/-! ### The real spectrum -/

section Example

/-- The real spectrum of a real symmetric matrix is the list of the eigenvalues of `cx B`. -/
theorem spectrum_eq_range_cx (hBh : (cx B).IsHermitian) :
    spectrum ℝ B = Set.range hBh.eigenvalues := by
  rw [← hBh.spectrum_real_eq_range_eigenvalues]
  ext x
  have e : cx (algebraMap ℝ (Matrix p p ℝ) x - B) = algebraMap ℝ (Matrix p p ℂ) x - cx B := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.algebraMap_matrix_apply]
  have hd : (cx (algebraMap ℝ (Matrix p p ℝ) x - B)).det =
      (((algebraMap ℝ (Matrix p p ℝ) x - B).det : ℝ) : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  rw [spectrum.mem_iff, spectrum.mem_iff, ← e, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, hd, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    Complex.ofReal_ne_zero]

variable [Nonempty p] [Nonempty n]

end Example

end Model

end AnisotropicLocalLaws
