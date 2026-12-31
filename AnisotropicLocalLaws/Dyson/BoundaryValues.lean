import AnisotropicLocalLaws.Component.LineAboveGap
import AnisotropicLocalLaws.Dyson.AtomMass
import AnisotropicLocalLaws.Dyson.BoundaryLimit

/-! # Boundary values of the deterministic Dyson solution

`excSet` records eigenvalues of B whose multiplicity is at least the rank of A.
`compl_excSet_subset_bddSet` proves local boundedness of m outside this set.
`tendsto_mdet_bdry` gives the upper half-plane boundary limit wherever m is locally bounded.
`continuousOn_rhoDet` proves continuity of the density defined from this limit.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

noncomputable section

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeCoefficients (cQA)
open AnisotropicLocalLaws.EdgeBranch (pC)

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-! ### The sets and the boundary values -/

/-- Eigenvalues of B whose multiplicity is at least the rank of A. -/
def excSet (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {E | E ∈ spectrum ℝ B ∧ A.rank ≤ kerDim B E}

/-- The real points near which `m` is bounded on the upper half-plane. -/
def bddSet (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {E | ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖z - (E : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M}

/-- The value selected by `limUnder` for the vertical approach of m at E. -/
def mBdry (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)

/-- The value selected by `limUnder` for the vertical approach of h at E. -/
def hBdry (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)

/-- The boundary density `ρ(E) = (n/(πp)) Im m(E + i0)`. -/
def rhoDet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℝ :=
  (Fintype.card n : ℝ) / (Real.pi * Fintype.card p) * (mBdry B A E).im

/-- The set where `m` is locally bounded is open. -/
theorem isOpen_bddSet : IsOpen (bddSet B A) := by
  rw [Metric.isOpen_iff]
  rintro E ⟨ε, hε, M, hM⟩
  refine ⟨ε / 2, by positivity, fun E' hE' =>
    ⟨ε / 2, by positivity, M, fun z hz hzE' => hM z hz ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq] at hE'
  have h1 : ‖z - (E : ℂ)‖ ≤ ‖z - (E' : ℂ)‖ + ‖(E' : ℂ) - (E : ℂ)‖ := by
    have h := norm_add_le (z - (E' : ℂ)) ((E' : ℂ) - (E : ℂ))
    rwa [sub_add_sub_cancel] at h
  have h2 : ‖(E' : ℂ) - (E : ℂ)‖ = |E' - E| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- `k_B(E)` is the multiplicity of `E` among the eigenvalues of `B`. -/
theorem eigMult_eq_kerDim (hB : Bᵀ = B) (hBh : (cx B).IsHermitian) (E : ℝ) :
    eigMult hBh.eigenvalues E = kerDim B E := lss_card_eig hB hBh E

/-- `rank(A)` is the number of nonzero eigenvalues of `A`. -/
theorem eigNz_eq_rank (hA : Aᵀ = A) (hAh : (cx A).IsHermitian) :
    eigNz hAh.eigenvalues = A.rank := card_eig_ne_zero hA hAh

/-- The vertical approach `E + iη`, `η ↓ 0`, stays in the upper half-plane and tends to
`E`. -/
theorem tendsto_vertical (E : ℝ) :
    Tendsto (fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Continuous fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h2 : Tendsto (fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I) (𝓝 0) (𝓝 (E : ℂ)) := by
      have h3 := h.tendsto 0
      simpa using h3
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with η hη
    simpa using hη

variable [Nonempty p] [Nonempty n]

/-! ### The eigenvalue form of the system -/

/-- `m(z)` solves the scalar Dyson equation in the eigenvalues of `B` and `A`. -/
theorem mdet_solAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hBh : (cx B).IsHermitian)
    (hAh : (cx A).IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    SolAt (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues z (mdet B A z) := by
  obtain ⟨hm, he⟩ := mdet_spec hB hA hz
  have hw := im_sub_phi_pos hA hz hm
  have e1 := phi_eq_cQA hAh hm
  have e2 := trace_Mof_eq_pC (n := n) hBh hw
  refine ⟨hm, ?_⟩
  rw [← e1, ← e2]
  exact he

/-- `m` is a continuous solution of the scalar Dyson equation on the upper half-plane. -/
theorem mdet_isSol (hB : Bᵀ = B) (hA : Aᵀ = A) (hBh : (cx B).IsHermitian)
    (hAh : (cx A).IsHermitian) :
    IsSol (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues (mdet B A) where
  sol := fun _ hz => mdet_solAt hB hA hBh hAh hz
  cont := fun _ hz => (mdet_hasDerivAt hB hA hz).continuousAt.continuousWithinAt

/-! ### Local boundedness -/

/-- `m` is bounded near every real `E` that is not an eigenvalue of `B` or has
`k_B(E) < rank(A)`. -/
theorem mem_bddSet (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ}
    (hk : E ∉ spectrum ℝ B ∨ kerDim B E < A.rank) : E ∈ bddSet B A := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hk' : eigMult hBh.eigenvalues E = 0 ∨
      eigMult hBh.eigenvalues E < eigNz hAh.eigenvalues := by
    rcases hk with h | h
    · left
      unfold eigMult
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ hj =>
        h ((mem_spectrum_iff_eig hBh E).mpr ⟨j, hj⟩))
    · right
      rw [eigMult_eq_kerDim hB hBh, eigNz_eq_rank hA hAh]
      exact h
  obtain ⟨ε, hε, M, hM⟩ := sol_bounded_near hN hBh.eigenvalues hAh.eigenvalues E hk'
  exact ⟨ε, hε, M, fun z hz hzE => hM z (mdet B A z) hz (mdet_solAt hB hA hBh hAh hz) hzE⟩

/-- If an eigenvalue b of B has multiplicity less than the rank of A, then m is
bounded on some upper half-disc centered at b. -/
theorem mdet_bounded_near_eigenvalue (hB : Bᵀ = B) (hA : Aᵀ = A) {b : ℝ} (_hb : b ∈ spectrum ℝ B)
    (hk : kerDim B b < A.rank) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖z - (b : ℂ)‖ < ε → ‖mdet B A z‖ ≤ M :=
  mem_bddSet hB hA (Or.inr hk)

/-- `m` is locally bounded at every point outside the exceptional set `𝒳_n`. -/
theorem compl_excSet_subset_bddSet (hB : Bᵀ = B) (hA : Aᵀ = A) :
    (excSet B A)ᶜ ⊆ bddSet B A := by
  intro E hE
  by_cases hs : E ∈ spectrum ℝ B
  · refine mem_bddSet hB hA (Or.inr ?_)
    by_contra hcon
    exact absurd (show E ∈ excSet B A from ⟨hs, not_lt.mp hcon⟩) hE
  · exact mem_bddSet hB hA (Or.inl hs)

/-! ### The boundary values -/

/-- At a point where m is locally bounded, h has a boundary value c with nonnegative
imaginary part and nonzero Dyson denominators. The inverse Dyson map sends c to E,
the boundary value of m is `P_B(c)`, and m and h converge from the upper half-plane. -/
theorem bdry_spec (hB : Bᵀ = B) (hA : Aᵀ = A) (hBh : (cx B).IsHermitian)
    (hAh : (cx A).IsHermitian) {E : ℝ} (hE : E ∈ bddSet B A) :
    0 ≤ (hBdry B A E).im ∧ (∀ j, (hBh.eigenvalues j : ℂ) - hBdry B A E ≠ 0) ∧
      (∀ i, 1 + (hAh.eigenvalues i : ℂ) *
        pC (Fintype.card n : ℝ) hBh.eigenvalues (hBdry B A E) ≠ 0) ∧
      zS (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues (hBdry B A E) = (E : ℂ) ∧
      mBdry B A E = pC (Fintype.card n : ℝ) hBh.eigenvalues (hBdry B A E) ∧
      Tendsto (hdet B A) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (hBdry B A E)) ∧
      Tendsto (mdet B A) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (mBdry B A E)) := by
  obtain ⟨ε, hε, M, hM⟩ := hE
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨c, ha, hb, hc, hd, hh, hm⟩ := (mdet_isSol hB hA hBh hAh).exists_tendsto hN hε hM
  have hh' : Tendsto (hdet B A) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 c) := by
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold hdet
    rw [phi_eq_cQA hAh (mdet_spec hB hA hz).1]
  have e1 : hBdry B A E = c := (hh'.comp (tendsto_vertical E)).limUnder_eq
  have e2 : mBdry B A E = pC (Fintype.card n : ℝ) hBh.eigenvalues c :=
    (hm.comp (tendsto_vertical E)).limUnder_eq
  rw [e1, e2]
  exact ⟨ha, hb, hc, hd, rfl, hh', hm⟩

/-- The upper half-plane limit of m exists wherever m is locally bounded. -/
theorem tendsto_mdet_bdry (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A) :
    Tendsto (mdet B A) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (mBdry B A E)) :=
  (bdry_spec hB hA (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) hE).2.2.2.2.2.2

/-- The upper half-plane limit of h exists wherever m is locally bounded. -/
theorem tendsto_hdet_bdry (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A) :
    Tendsto (hdet B A) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (hBdry B A E)) :=
  (bdry_spec hB hA (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) hE).2.2.2.2.2.1

/-- The vertical limit `m(E + iη) → m(E + i0)`, `η ↓ 0`. -/
theorem tendsto_mdet_vertical (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A) :
    Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (mBdry B A E)) :=
  (tendsto_mdet_bdry hB hA hE).comp (tendsto_vertical E)

/-- The vertical limit `h(E + iη) → h(E + i0)`, `η ↓ 0`. -/
theorem tendsto_hdet_vertical (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A) :
    Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
      (𝓝 (hBdry B A E)) :=
  (tendsto_hdet_bdry hB hA hE).comp (tendsto_vertical E)

/-- The real points are in the closure of the upper half-plane. -/
theorem ofReal_mem_closure_upper (E : ℝ) : (E : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
  rw [Complex.closure_setOfPred_lt_im]
  simp

/-- A function on the upper half-plane with a limit at each real point of S has
continuous boundary values on S. -/
theorem continuousOn_of_tendsto_bdry {f : ℂ → ℂ} {g : ℝ → ℂ} {S : Set ℝ}
    (h : ∀ E ∈ S, Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (g E))) :
    ContinuousOn g S := by
  have hsub : (fun E : ℝ => (E : ℂ)) '' S ⊆ closure {z : ℂ | 0 < z.im} := by
    rintro _ ⟨E, -, rfl⟩
    exact ofReal_mem_closure_upper E
  have h1 : ContinuousOn (extendFrom {z : ℂ | 0 < z.im} f) ((fun E : ℝ => (E : ℂ)) '' S) :=
    continuousOn_extendFrom hsub (by
      rintro _ ⟨E, hE, rfl⟩
      exact ⟨_, h E hE⟩)
  have h2 : ContinuousOn (fun E : ℝ => extendFrom {z : ℂ | 0 < z.im} f (E : ℂ)) S :=
    h1.comp Complex.continuous_ofReal.continuousOn (Set.mapsTo_image _ _)
  refine h2.congr fun E hE => ?_
  exact (extendFrom_eq (ofReal_mem_closure_upper E) (h E hE)).symm

/-- The boundary value of m is continuous where m is locally bounded. -/
theorem continuousOn_mBdry (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ContinuousOn (mBdry B A) (bddSet B A) :=
  continuousOn_of_tendsto_bdry fun _ hE => tendsto_mdet_bdry hB hA hE

/-- The boundary value of h is continuous where m is locally bounded. -/
theorem continuousOn_hBdry (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ContinuousOn (hBdry B A) (bddSet B A) :=
  continuousOn_of_tendsto_bdry fun _ hE => tendsto_hdet_bdry hB hA hE

/-- `Im m(E + i0) ≥ 0`. -/
theorem mBdry_im_nonneg (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A) :
    0 ≤ (mBdry B A E).im := by
  have ht : Tendsto (fun z => (mdet B A z).im) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ))
      (𝓝 (mBdry B A E).im) :=
    (Complex.continuous_im.tendsto _).comp (tendsto_mdet_bdry hB hA hE)
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (ofReal_mem_closure_upper E)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (mdet_spec hB hA hz).1.le

/-- The density `ρ` is nonnegative where `m` is locally bounded. -/
theorem rhoDet_nonneg (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∈ bddSet B A) :
    0 ≤ rhoDet B A E := by
  unfold rhoDet
  have h := mBdry_im_nonneg hB hA hE
  positivity

/-- The boundary density is continuous where m is locally bounded. -/
theorem continuousOn_rhoDet (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ContinuousOn (rhoDet B A) (bddSet B A) :=
  continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (continuousOn_mBdry hB hA))

end AnisotropicLocalLaws
