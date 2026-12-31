import AnisotropicLocalLaws.Truncation.Untruncation

/-! # Excluding eigenvalues using imaginary parts

`half_le_of_mem_spectrum` bounds nη Im m_n below when an eigenvalue is within η of Re z.
`exists_interval_net` builds a finite net inside a bounded real set.
`exclusion` excludes eigenvalues from a set covered by a polynomial-sized family
of spectral parameters with small empirical imaginary part.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
/-- The complex form of `H = ZᵀAZ + B`. -/
theorem cx_hmat (B : Matrix p p ℝ) (A : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    cx (Zᵀ * A * Z + B) = cx B + (cx Z)ᵀ * cx A * cx Z := by
  ext i j
  simp [Matrix.mul_apply, add_comm]

/-- A real eigenvalue of a real matrix is an eigenvalue of its complex form. -/
theorem mem_spectrum_cx {H : Matrix p p ℝ} {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    x ∈ spectrum ℝ (cx H) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hx ⊢
  have e : x • (1 : Matrix p p ℂ) - cx H = Complex.ofRealHom.mapMatrix (x • 1 - H) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [e, ← RingHom.map_det, hx, map_zero]

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
/-- `H = ZᵀAZ + B` is Hermitian. -/
theorem hmat_herm (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) :
    (cx (Zᵀ * A * Z + B)).IsHermitian :=
  real_symmetric_matrix_hermitian _ (by
    simp [Matrix.transpose_mul, hB, hA, Matrix.mul_assoc])

/-- An eigenvalue within Im z of Re z forces `n Im z Im m_n(z) ≥ 1/2`
for positive Im z and symmetric A and B. -/
theorem half_le_of_mem_spectrum [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {z : ℂ} (hz : 0 < z.im)
    (Z : Matrix n p ℝ) {x : ℝ} (hx : x ∈ spectrum ℝ (Zᵀ * A * Z + B)) (hxz : |x - z.re| ≤ z.im) :
    1 / 2 ≤ (Fintype.card n : ℝ) * z.im * (mn B A z Z).im := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hH := hmat_herm hB hA Z
  have h1 := mem_spectrum_cx hx
  rw [hH.spectrum_real_eq_range_eigenvalues] at h1
  obtain ⟨i, hi⟩ := h1
  have h2 := spectral_local_count _ hH z.re z.im hz
  have h3 : (1 : ℝ) ≤ ((univ.filter fun i => |hH.eigenvalues i - z.re| ≤ z.im).card : ℝ) := by
    have : 0 < (univ.filter fun i => |hH.eigenvalues i - z.re| ≤ z.im).card :=
      Finset.card_pos.mpr ⟨i, by simpa [hi] using hxz⟩
    exact_mod_cast this
  have e1 : ((z.re : ℂ) + Complex.I * z.im) = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have e2 : mn B A z Z = ninv n * Matrix.trace ((cx (Zᵀ * A * Z + B) - z • 1)⁻¹) := by
    rw [mn, blk11_J hB hA hz Z, Gres, physicalShift, cx_hmat]
  have e3 : (mn B A z Z).im = (Fintype.card n : ℝ)⁻¹ *
      (Matrix.trace ((cx (Zᵀ * A * Z + B) - z • 1)⁻¹)).im := by
    rw [e2, ninv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
  rw [e1] at h2
  rw [e3]
  have e4 : (Fintype.card n : ℝ) * z.im * ((Fintype.card n : ℝ)⁻¹ *
      (Matrix.trace ((cx (Zᵀ * A * Z + B) - z • 1)⁻¹)).im) =
      z.im * (Matrix.trace ((cx (Zᵀ * A * Z + B) - z • 1)⁻¹)).im := by
    field_simp
  rw [e4]
  linarith

end Det

/-- Every subset of `[-L,L]` has a net of its own points with at most `2Ln + 2` elements
and approximation distance at most n⁻¹, for `L ≥ 0` and `n ≥ 1`. -/
theorem exists_interval_net {S : Set ℝ} {L : ℝ} (hL : 0 ≤ L) (hS : ∀ x ∈ S, |x| ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : Finset ℝ, (N : Set ℝ) ⊆ S ∧ (N.card : ℝ) ≤ 2 * L * n + 2 ∧
      ∀ x ∈ S, ∃ y ∈ N, |x - y| ≤ (n : ℝ)⁻¹ := by
  classical
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  set J : Finset ℤ := Finset.Icc ⌊-(L * n)⌋ ⌊L * n⌋
  set f : ℤ → ℝ := fun k => if h : ∃ x ∈ S, ⌊x * n⌋ = k then h.choose else 0
  set J' := J.filter fun k => ∃ x ∈ S, ⌊x * n⌋ = k
  have hf : ∀ k, (∃ x ∈ S, ⌊x * n⌋ = k) → f k ∈ S ∧ ⌊f k * n⌋ = k := by
    intro k h
    simp only [f, dite_eq_left h]
    exact h.choose_spec
  refine ⟨J'.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (hf k (Finset.mem_filter.mp hk).2).1
  · have h1 : ((J'.image f).card : ℝ) ≤ J.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine h1.trans ?_
    have hLn : 0 ≤ L * n := by positivity
    have h2 : ⌊-(L * n)⌋ ≤ ⌊L * n⌋ + 1 := by
      have := Int.floor_le_floor (by linarith : -(L * n) ≤ L * n)
      omega
    have h3 : (J.card : ℝ) = ⌊L * n⌋ + 1 - ⌊-(L * n)⌋ := by
      have h4 : ((J.card : ℤ)) = ⌊L * n⌋ + 1 - ⌊-(L * n)⌋ := by
        rw [Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast h4
    rw [h3]
    linarith [Int.floor_le (L * n), Int.lt_floor_add_one (-(L * n))]
  · intro x hx
    have hxL := abs_le.mp (hS x hx)
    have hk : ∃ y ∈ S, ⌊y * n⌋ = ⌊x * n⌋ := ⟨x, hx, rfl⟩
    refine ⟨f ⌊x * n⌋, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩, hk⟩, rfl⟩, ?_⟩
    · nlinarith
    · nlinarith
    · have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (hf _ hk).2
      rw [← sub_mul, abs_mul, abs_of_pos h0, abs_sub_comm] at h1
      rw [← one_div, le_div_iff₀ h0]
      exact h1.le

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ}

/-- If `nη Im m_n ≺ n^{-c}` for `c > 0`, heights are at least n⁻¹, and a polynomial-sized
family of the real parts covers S within n⁻¹, then H has no eigenvalue in S
with high probability. -/
theorem exclusion (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) {S : ℕ → Set ℝ} {c C : ℝ} (hc : 0 < c)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (h : SDom μ (fun n u ω => (n : ℝ) * (z n u).im * (mn (B n) (A n) (z n u) (Z n ω)).im)
      (fun n _ _ => (n : ℝ) ^ (-c)))
    (N : ∀ n, Finset (U n)) (hN : ∀ᶠ n : ℕ in atTop, ((N n).card : ℝ) ≤ (n : ℝ) ^ C)
    (hcov : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S n, ∃ u ∈ N n, |x - (z n u).re| ≤ (n : ℝ)⁻¹) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n), x ∉ S n} := by
  intro D hD
  filter_upwards [h (c / 2) (by linarith) (D + |C|) (by positivity), hN, hcov, hη,
    eventually_le_rpow 3 (half_pos hc), eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsmall : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) < 1 / 2 := by
    have e : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) = ((n : ℝ) ^ (c / 2))⁻¹ := by
      rw [← Real.rpow_add h0, ← Real.rpow_neg h0.le]; congr 1; ring
    rw [e]
    calc ((n : ℝ) ^ (c / 2))⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h5
      _ < 1 / 2 := by norm_num
  calc (μ n).real {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n), x ∉ S n}ᶜ
      ≤ (μ n).real (⋃ u ∈ N n, {ω | (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) <
          (n : ℝ) * (z n u).im * (mn (B n) (A n) (z n u) (Z n ω)).im}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hω
        obtain ⟨x, hx, hxS⟩ := hω
        obtain ⟨u, hu, hxu⟩ := h3 x hxS
        refine Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩
        have hz : 0 < (z n u).im := lt_of_lt_of_le (inv_pos.mpr h0) (h4 u)
        have h6 := half_le_of_mem_spectrum (hB n) (hA n) hz (Z n ω) hx (hxu.trans (h4 u))
        rw [Fintype.card_fin] at h6
        exact lt_of_lt_of_le hsmall h6
    _ ≤ ∑ u ∈ N n, (μ n).real {ω | (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) <
          (n : ℝ) * (z n u).im * (mn (B n) (A n) (z n u) (Z n ω)).im} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ N n, (n : ℝ) ^ (-(D + |C|)) := sum_le_sum fun u _ => h1 u
    _ = ((N n).card : ℝ) * (n : ℝ) ^ (-(D + |C|)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := card_mul_rpow_le hn1 h2

/-- If S is uniformly bounded and consists of real parts of spectral parameters with
`η ≥ n⁻¹` and `nη Im m_n ≺ n^{-c}` for `c > 0`, then H has no eigenvalue in S
with high probability. -/
theorem exclusion_of_subset (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) {S : ℕ → Set ℝ} {c L : ℝ} (hc : 0 < c)
    (hL : 0 ≤ L) (hS : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S n, |x| ≤ L ∧ ∃ u, (z n u).re = x)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (h : SDom μ (fun n u ω => (n : ℝ) * (z n u).im * (mn (B n) (A n) (z n u) (Z n ω)).im)
      (fun n _ _ => (n : ℝ) ^ (-c))) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n), x ∉ S n} := by
  classical
  have key : ∀ n : ℕ, ∃ N : Finset (U n), 1 ≤ n → (∀ x ∈ S n, |x| ≤ L ∧ ∃ u, (z n u).re = x) →
      (N.card : ℝ) ≤ 2 * L * n + 2 ∧ ∀ x ∈ S n, ∃ u ∈ N, |x - (z n u).re| ≤ (n : ℝ)⁻¹ := by
    intro n
    by_cases hc : 1 ≤ n ∧ ∀ x ∈ S n, |x| ≤ L ∧ ∃ u, (z n u).re = x
    · obtain ⟨hn, hSn⟩ := hc
      obtain ⟨N, h1, h2, h3⟩ := exists_interval_net hL (fun x hx => (hSn x hx).1) hn
      choose f hf using fun x : N => (hSn x (h1 x.2)).2
      refine ⟨univ.image f, fun _ _ => ⟨?_, fun x hx => ?_⟩⟩
      · refine le_trans ?_ h2
        have h4 : (univ.image f).card ≤ (univ : Finset N).card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_coe] at h4
        exact_mod_cast h4
      · obtain ⟨y, hy, hxy⟩ := h3 x hx
        exact ⟨f ⟨y, hy⟩, Finset.mem_image_of_mem _ (mem_univ _), by rw [hf ⟨y, hy⟩]; exact hxy⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose N hN using key
  refine exclusion (C := 2) Z hB hA hc hη h N ?_ ?_
  · filter_upwards [hS, eventually_ge_atTop 1, eventually_le_rpow (2 * L + 2) one_pos]
      with n h1 hn h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ((hN n hn h1).1).trans ?_
    rw [Real.rpow_one] at h2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    nlinarith
  · filter_upwards [hS, eventually_ge_atTop 1] with n h1 hn
    exact (hN n hn h1).2

end Prob

end AnisotropicLocalLaws
