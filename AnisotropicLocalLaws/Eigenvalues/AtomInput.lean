import AnisotropicLocalLaws.Eigenvalues.CompressedCovariance

/-! # Deterministic atom data and multiplicities

`AtomInput` combines support decomposition, atom separation, an atom mass formula
and an integral representation for the scalar correction.
`AtomInput.gaps` gives spectral separation and multiplicity bounds at atoms.
`kerProj_rank` identifies the rank of an eigenspace projection with its eigenspace dimension.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `k_B(E) = dim ker(B - E I)`. -/
noncomputable def kerDim (B : Matrix p p ℝ) (E : ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (B - E • 1)))

/-- Support decomposition and scalar denominator bounds, separation of atoms from endpoints,
the formula `F({E}) = max(kerDim B E - rank A, 0)/p`, and an integral representation
of the scalar correction by a finite measure on the interval components with a mass bound. -/
structure AtomInput (hA : Aᵀ = A) (B : Matrix p p ℝ) (τs : ℝ) (atoms : Finset ℝ) {ι : Type*}
    (l u : ι → ℝ) : Prop where
  supp : ModelSupp hA B atoms l u
  sep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|
  R1 : ∀ E : ℝ, (detLaw B A).real {E} =
    (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0
  rep : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ t ∂ν, ∃ k, t ∈ Icc (l k) (u k)) ∧
    ν.real univ ≤ (Fintype.card p : ℝ) / Fintype.card n / Fintype.card n *
      ∑ i, eigList hA i ^ 2 ∧
    ∀ x, OffSupp atoms l u x → phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) =
        (Fintype.card n : ℝ)⁻¹ * A.trace - stj ν x

theorem kerProj_rank {γ : ℝ} {P : Matrix p p ℝ} (h : KerProj B γ P) : P.rank = kerDim B γ := by
  have e : LinearMap.range P.mulVecLin = LinearMap.ker (Matrix.toLin' (B - γ • 1)) := by
    ext v
    rw [mem_ker_sub, ← h.fix_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h.idem]
    · intro hv
      exact ⟨v, hv⟩
  exact congrArg (fun S : Submodule ℝ (p → ℝ) => Module.finrank ℝ S) e

theorem map_ofReal_mul {a b c : Type*} [Fintype b] (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [DecidableEq n] in
theorem rank_cx_of_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix n ι ℝ}
    {Ar : Matrix ι ι ℝ} (hf : RankFactor A U Ar) : (cx A).rank = Fintype.card ι := by
  apply le_antisymm
  · have e : cx A = U.map Complex.ofReal * Ar.map Complex.ofReal * Uᵀ.map Complex.ofReal := by
      rw [← map_ofReal_mul, ← map_ofReal_mul, ← hf.eq]
    rw [e]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
      (Matrix.rank_le_card_width _)
  · have e0 : Uᵀ * A * U = Ar := by
      rw [hf.eq]
      calc Uᵀ * (U * Ar * Uᵀ) * U = (Uᵀ * U) * Ar * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Ar := by rw [hf.isom, Matrix.one_mul, Matrix.mul_one]
    have e : cx Ar = Uᵀ.map Complex.ofReal * cx A * U.map Complex.ofReal := by
      rw [← map_ofReal_mul, ← map_ofReal_mul, e0]
    rw [← Matrix.rank_of_isUnit (cx Ar) ((isUnit_cx_iff_real Ar).mpr hf.unit), e]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The rank of a real symmetric matrix does not change over `ℂ`. -/
theorem rank_cx_of_symm (hA : Aᵀ = A) : (cx A).rank = A.rank := by
  obtain ⟨U, Ar, hf⟩ := exists_rankFactor hA
  rw [rank_cx_of_factor hf, Fintype.card_fin]

theorem eigList_card (hA : Aᵀ = A) :
    A.rank = (Finset.univ.filter fun i => eigList hA i ≠ 0).card := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  rw [← rank_cx_of_symm hA, hAh.rank_eq_card_non_zero_eigs, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.subtypeEquiv
    fun _ => Iff.rfl)

theorem eigList_abs_le (hA : Aᵀ = A) (i) : |eigList hA i| ≤ ‖cx A‖ := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have h := HermitianEigenvalueBound.herm_eig_le_norm _ hAh (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  rwa [show hAh.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) i) = eigList hA i by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]; rfl] at h

section Input
variable [Nonempty p] [Nonempty n] {hA : Aᵀ = A} {τs τ₀ γ : ℝ} {atoms : Finset ℝ} {ι : Type*}
  {l u : ι → ℝ}

/-- At an atom γ, the multiplicity excess is at least one and
`(p/n) F({γ}) = (kerDim B γ - rank A)/n`. -/
theorem AtomInput.atom_multiplicity (H : AtomInput hA B τs atoms l u) (hγ : γ ∈ atoms) :
    (1 : ℝ) ≤ (kerDim B γ : ℝ) - A.rank ∧
      (Fintype.card p : ℝ) / Fintype.card n * (detLaw B A).real {γ} =
        ((kerDim B γ : ℝ) - A.rank) / Fintype.card n := by
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have h1 := H.supp.atom_pos γ hγ
  have h2 := H.R1 γ
  rw [h2] at h1
  have h3 : 0 < max ((kerDim B γ : ℝ) - A.rank) 0 := pos_of_mul_pos_right h1 (inv_nonneg.mpr hp.le)
  have h4 : (0 : ℝ) < (kerDim B γ : ℝ) - A.rank := by
    rcases lt_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · have h5 : A.rank < kerDim B γ := by exact_mod_cast sub_pos.mp h4
    have h6 : (A.rank : ℝ) + 1 ≤ kerDim B γ := by exact_mod_cast h5
    linarith
  · rw [h2, max_eq_left h4.le]; field_simp

/-- The specified atom set has at most p elements. -/
theorem AtomInput.card_le (H : AtomInput hA B τs atoms l u) :
    (atoms.card : ℝ) ≤ Fintype.card p := by
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ g ∈ atoms, (Fintype.card p : ℝ)⁻¹ ≤ (detLaw B A).real {g} := fun g hg => by
    obtain ⟨h2, -⟩ := H.atom_multiplicity hg
    rw [H.R1 g, max_eq_left (by linarith)]
    exact le_mul_of_one_le_right (inv_nonneg.mpr hp.le) h2
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, nsmul_eq_mul, sum_measureReal_singleton] at h2
  have h3 := h2.trans (measureReal_le_one (μ := detLaw B A))
  rwa [mul_inv_le_iff₀ hp, one_mul] at h3

/-- The atom assumptions give isolation in the spectrum of B, separation of nonzero
eigenvalues of A from zero, a lower multiplicity bound and positive rank of A. -/
theorem AtomInput.gaps (H : AtomInput hA B τs atoms l u) (hτs : 0 < τs) (h0 : 0 < τ₀)
    (hAn : ‖cx A‖ ≤ τ₀⁻¹) (hA0 : 0 < ‖cx A‖)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hγ : γ ∈ atoms) :
    (∀ b ∈ spectrum ℝ B, b ∈ Ioo (γ - τs) (γ + τs) → b = γ) ∧
      (∀ a ∈ spectrum ℝ A, a ≠ 0 →
        τs / (2 * ((Fintype.card p : ℝ) / Fintype.card n)) ≤ |a|) ∧
      τ₀ ^ 3 * τs ^ 2 * Fintype.card n ≤ (kerDim B γ : ℝ) - A.rank ∧ 1 ≤ A.rank := by
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hy0 : 0 < (Fintype.card p : ℝ) / Fintype.card n := by positivity
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hr1 : 1 ≤ A.rank := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    obtain ⟨U, Ar, hf⟩ := exists_rankFactor hA
    have : A = 0 := by
      have he : IsEmpty (Fin A.rank) := by rw [h]; infer_instance
      rw [hf.eq]
      ext i j
      simp [Matrix.mul_apply]
    rw [this, show cx (0 : Matrix n n ℝ) = 0 from Matrix.map_zero _ Complex.ofReal_zero,
      norm_zero] at hA0
    exact lt_irrefl _ hA0
  have hAne : ∃ i, eigList hA i ≠ 0 := by
    have h1 := eigList_card hA
    have h2 : 0 < (Finset.univ.filter fun i => eigList hA i ≠ 0).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h2
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨ν, hν, hνS, hνm, hrep⟩ := H.rep
  have hS := H.supp
  set c := (Fintype.card n : ℝ)⁻¹ * A.trace
  have hbv : ∀ x, OffSupp atoms l u x → x - c + stj ν x = x - phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) := fun x hx => by
    rw [hrep x hx]; ring
  refine ⟨?_, ?_, ?_, hr1⟩
  · exact (atom_gap_b (eigList hA) (Fintype.card n) (c := c) hy0 hτs hS.carried hS.atom_pos
      hS.comp_atom H.sep hS.gapA hAne hγ ν (fun x => x - c + stj ν x) (spectrum ℝ B) hνS
      (fun _ _ => rfl) hbv fun x hx => by rw [hbv x hx]; exact hS.gapB x hx).2
  · refine spec_lower_of_cx_eigenvalues hAh fun i hi => ?_
    exact hS.gap_c hy0 hτs H.sep hAne hγ _ hi
  · exact (atom_gap_d (eigList hA) (Fintype.card n) (c := c) hy0 hτs hS.carried hS.atom_pos
      hS.comp_atom H.sep hS.gapA hAne hγ ν (fun x => x - c + stj ν x) hνS (fun _ _ => rfl) hbv
      (eigList_card hA) hn (H.atom_multiplicity hγ).2 hνm (eigList_abs_le hA) h0 hy hAn).2

end Input

end AnisotropicLocalLaws
