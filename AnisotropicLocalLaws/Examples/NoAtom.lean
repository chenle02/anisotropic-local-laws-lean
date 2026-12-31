import AnisotropicLocalLaws.Examples.TwoToOneData

/-! # An identity-population model with no deterministic atoms

`noAtom_supp` identifies the support interval when the column-to-row ratio is `s² < 1`.
`noAtom_detAtoms_low` gives the empty deterministic atom set below ratio one.
`noAtom_modelSeq` constructs sign matrices on a common probability space.
`noAtom_consistent_from_two` gives regular edges and support extrema from size two onward.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The scalar functions -/

section Scalar
variable {p n : ℕ} {s h : ℝ}

theorem noAtom_mtilde (h : ℝ) :
    mtilde (Fin n) (0 : Matrix (Fin p) (Fin p) ℝ) h = -((p : ℝ) / n * h⁻¹) := by
  have e : (0 : Matrix (Fin p) (Fin p) ℝ) - h • 1 = (-h) • 1 := by simp
  rw [mtilde, e, edgeLaw_scalar_inv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul, inv_neg, div_eq_mul_inv]
  ring

theorem noAtom_xtilde (hn : 1 ≤ n) (hs : (p : ℝ) / n = s ^ 2) (h0 : h ≠ 0) (h1 : h ≠ s ^ 2) :
    xtilde (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) h =
      h + 1 + s ^ 2 * (h - s ^ 2)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : h - s ^ 2 ≠ 0 := sub_ne_zero.mpr h1
  have e : (1 : Matrix (Fin n) (Fin n) ℝ) + (-(s ^ 2 * h⁻¹)) • 1 = ((h - s ^ 2) / h) • 1 := by
    have : (h - s ^ 2) / h = 1 + -(s ^ 2 * h⁻¹) := by field_simp; ring
    rw [this, add_smul, one_smul]
  rw [xtilde, noAtom_mtilde, hs, Matrix.one_mul, e, edgeLaw_scalar_inv, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

theorem noAtom_xtilde_deriv (hn : 1 ≤ n) (hs : (p : ℝ) / n = s ^ 2) (h0 : h ≠ 0) (h1 : h ≠ s ^ 2) :
    HasDerivAt (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))
      (1 - s ^ 2 * ((h - s ^ 2) ^ 2)⁻¹) h := by
  have h2 := ((hasDerivAt_id h).add_const (1 : ℝ)).add
    ((((hasDerivAt_id h).sub_const (s ^ 2)).inv (sub_ne_zero.mpr h1)).const_mul (s ^ 2))
  have h3 : HasDerivAt (fun h : ℝ => h + 1 + s ^ 2 * (h - s ^ 2)⁻¹)
      (1 - s ^ 2 * ((h - s ^ 2) ^ 2)⁻¹) h := by
    refine h2.congr_deriv ?_
    simp only [id_eq]; ring
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with t t0 t1
  exact noAtom_xtilde hn hs t0 t1

theorem noAtom_xtilde_deriv2 (hn : 1 ≤ n) (hs : (p : ℝ) / n = s ^ 2) (h0 : h ≠ 0) (h1 : h ≠ s ^ 2) :
    deriv (deriv (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))) h =
      2 * s ^ 2 * ((h - s ^ 2) ^ 3)⁻¹ := by
  have h2 : h - s ^ 2 ≠ 0 := sub_ne_zero.mpr h1
  have hd : deriv (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) =ᶠ[𝓝 h]
      fun t => 1 - s ^ 2 * ((t - s ^ 2) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with t t0 t1
    exact (noAtom_xtilde_deriv hn hs t0 t1).deriv
  rw [hd.deriv_eq]
  have h3 := ((((hasDerivAt_id h).sub_const (s ^ 2)).pow 2).inv
    (pow_ne_zero 2 h2)).const_mul (s ^ 2) |>.const_sub 1
  refine h3.deriv.trans ?_
  simp only [id_eq]
  field_simp
  norm_num
  ring

/-- `𝒟 = ℝ \ {0, s²}`. -/
theorem noAtom_mem_admD (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : (p : ℝ) / n = s ^ 2) :
    h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) ↔
      h ≠ 0 ∧ h ≠ s ^ 2 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hs0 : 0 < s ^ 2 := by
    rw [← hs]; exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  have e : (1 : Matrix (Fin n) (Fin n) ℝ) + (-(s ^ 2 * h⁻¹)) • 1 = (1 + -(s ^ 2 * h⁻¹)) • 1 := by
    rw [add_smul, one_smul]
  have hdet : ((1 : Matrix (Fin n) (Fin n) ℝ) +
      mtilde (Fin n) (0 : Matrix (Fin p) (Fin p) ℝ) h • 1).det = (1 + -(s ^ 2 * h⁻¹)) ^ n := by
    rw [noAtom_mtilde, hs, e, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fun h0 => a (by rw [spectrum.zero_eq, h0]; rfl), fun h1 => b ?_⟩
    rw [hdet, h1, mul_inv_cancel₀ hs0.ne', add_neg_cancel, zero_pow (by omega)]
  · rintro ⟨h0, h1⟩
    refine ⟨fun hc => ?_, ?_⟩
    · rw [spectrum.zero_eq] at hc
      exact h0 hc
    · rw [hdet]
      refine pow_ne_zero _ fun hc => h1 ?_
      field_simp at hc
      linarith

/-- `𝒟₊` for this model. -/
theorem noAtom_mem_domPlus_low (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : (p : ℝ) / n = s ^ 2) :
    h ∈ DomPlus (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) ↔
      (h ≠ 0 ∧ h ≠ s ^ 2) ∧ s ^ 2 < (h - s ^ 2) ^ 2 := by
  refine Iff.trans (and_congr_left' (noAtom_mem_admD hn hp hs)) (and_congr_right fun hh => ?_)
  have hd : deriv (xReal (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) h =
      1 - s ^ 2 * ((h - s ^ 2) ^ 2)⁻¹ := (noAtom_xtilde_deriv hn hs hh.1 hh.2).deriv
  have h2 : 0 < (h - s ^ 2) ^ 2 := by
    have := sub_ne_zero.mpr hh.2
    positivity
  rw [hd, sub_pos, ← div_eq_mul_inv, div_lt_one h2]

end Scalar

/-! ### The support -/

section Supp
variable {p n : ℕ} {s : ℝ}

/-- `x(𝒟₊)` is the complement of `[(1 - s)², (1 + s)²]`. Scalar part. -/
theorem noAtom_image_iff (hs0 : 0 < s) (hs1 : s < 1) (E : ℝ) :
    (∃ h : ℝ, ((h ≠ 0 ∧ h ≠ s ^ 2) ∧ s ^ 2 < (h - s ^ 2) ^ 2) ∧
      h + 1 + s ^ 2 * (h - s ^ 2)⁻¹ = E) ↔ E ∉ Icc ((1 - s) ^ 2) ((1 + s) ^ 2) := by
  constructor
  · rintro ⟨h, ⟨⟨-, h1⟩, h2⟩, rfl⟩ ⟨g1, g2⟩
    have ht : h - s ^ 2 ≠ 0 := sub_ne_zero.mpr h1
    obtain ⟨t, rfl⟩ : ∃ t, h = t + s ^ 2 := ⟨h - s ^ 2, by ring⟩
    rw [add_sub_cancel_right] at ht h2 g1 g2
    set r := s ^ 2 * t⁻¹ with hr
    have hrt : r * t = s ^ 2 := by rw [hr, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have hne : t - r ≠ 0 := fun h0 => by
      have : r = t := by linarith
      rw [this] at hrt
      nlinarith
    have h3 : 0 < (t - r) ^ 2 := by positivity
    have h4 : (t + s ^ 2 + 1 + r - (1 - s) ^ 2) * ((1 + s) ^ 2 - (t + s ^ 2 + 1 + r)) =
        -(t - r) ^ 2 := by linear_combination -4 * hrt
    have h5 := mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr g2)
    linarith
  · intro hE
    set w := E - 1 - s ^ 2 with hw
    have hw2 : 2 * s < |w| := by
      by_contra hc
      obtain ⟨g1, g2⟩ := abs_le.mp (not_lt.mp hc)
      exact hE ⟨by nlinarith, by nlinarith⟩
    -- a root `t` of `t² - w t + s² = 0` with `|t| > s`
    obtain ⟨t, ht, hst⟩ : ∃ t : ℝ, t ^ 2 - w * t + s ^ 2 = 0 ∧ s < |t| := by
      have hD : 0 ≤ w ^ 2 - 4 * s ^ 2 := by
        have := mul_self_lt_mul_self (by linarith) hw2
        rw [abs_mul_abs_self] at this
        nlinarith
      have hr := Real.sq_sqrt hD
      have hr0 := Real.sqrt_nonneg (w ^ 2 - 4 * s ^ 2)
      set D := √(w ^ 2 - 4 * s ^ 2)
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0] at hw2
        exact ⟨(w + D) / 2, by linear_combination (1 / 4 : ℝ) * hr,
          (by linarith : s < (w + D) / 2).trans_le (le_abs_self _)⟩
      · rw [abs_of_neg hw0] at hw2
        exact ⟨(w - D) / 2, by linear_combination (1 / 4 : ℝ) * hr,
          (by linarith : s < -((w - D) / 2)).trans_le (neg_le_abs _)⟩
    have ht0 : t ≠ 0 := by rintro rfl; rw [abs_zero] at hst; linarith
    refine ⟨t + s ^ 2, ⟨⟨fun h0 => ?_, fun h0 => ht0 (by linarith)⟩, ?_⟩, ?_⟩
    · have : t = -s ^ 2 := by linarith
      rw [this, abs_neg, abs_of_pos (by positivity)] at hst
      nlinarith
    · rw [add_sub_cancel_right, ← sq_abs t]
      exact pow_lt_pow_left₀ hst hs0.le two_ne_zero
    · rw [add_sub_cancel_right]
      have h3 : t + s ^ 2 * t⁻¹ = w := by
        field_simp
        linear_combination ht
      rw [hw] at h3
      linarith

/-- **`supp F = [(1 - s)², (1 + s)²]`** for `A = I`, `B = 0`, `p/n = s²`, `0 < s < 1`. -/
theorem noAtom_supp (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : (p : ℝ) / n = s ^ 2) (hs0 : 0 < s) (hs1 : s < 1) :
    (detLaw (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).support =
      Icc ((1 - s) ^ 2) ((1 + s) ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hR3 := (gap_image_bijOn (B := (0 : Matrix (Fin p) (Fin p) ℝ)) (A := (1 : Matrix (Fin n) (Fin n) ℝ))
    Matrix.transpose_zero Matrix.transpose_one).image_eq
  ext E
  rw [← not_iff_not, ← noAtom_image_iff hs0 hs1 E, ← mem_compl_iff, ← hR3]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have h1 := (noAtom_mem_domPlus_low hn hp hs).mp hh
    exact ⟨h, h1, (noAtom_xtilde hn hs h1.1.1 h1.1.2).symm⟩
  · rintro ⟨h, h1, rfl⟩
    exact ⟨h, (noAtom_mem_domPlus_low hn hp hs).mpr h1, noAtom_xtilde hn hs h1.1.1 h1.1.2⟩

/-- **`F` has no atom** if `p < n`: `dim ker(B - γ) ≤ p < n = rank A`. -/
theorem noAtom_detAtoms_low (hp : 1 ≤ p) (hpn : p < n) :
    detAtoms (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = ∅ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
  rw [mem_detAtoms_iff Matrix.transpose_zero Matrix.transpose_one, Matrix.rank_one,
    Fintype.card_fin] at hγ
  have h1 : kerDim (0 : Matrix (Fin p) (Fin p) ℝ) γ ≤ p := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fin_fun]
  omega

/-- `detN = 1`, `detL = (1 - s)²`, `detR = (1 + s)²`. -/
theorem noAtom_low_ends (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : (p : ℝ) / n = s ^ 2) (hs0 : 0 < s)
    (hs1 : s < 1) :
    detN (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 ∧
      ∀ k, detL (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) k = (1 - s) ^ 2 ∧
        detR (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) k = (1 + s) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact noAtom_detEnds Matrix.transpose_zero Matrix.transpose_one (s := ∅) (by nlinarith)
    (by rw [empty_union]; exact noAtom_supp hn hp hs hs0 hs1) fun g hg => absurd hg (notMem_empty g)

/-! ### The edges -/

/-- For `7/10 ≤ s ≤ 41/50` and `τ ≤ 1/8`, the lower edge `(1 - s)²`
is regular with reciprocal parameter `s² - s`. -/
theorem noAtom_edge_low (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : (p : ℝ) / n = s ^ 2) (h1 : 7 / 10 ≤ s)
    (h2 : s ≤ 41 / 50) {τ : ℝ} (hτ : τ ≤ 1 / 8) :
    IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) τ ((1 - s) ^ 2)
      (s ^ 2 - s) := by
  have hs0 : s ≠ 0 := by linarith
  have hq : 1 / 8 < s - s ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have e0 : s ^ 2 - s ≠ 0 := by linarith
  have e1 : s ^ 2 - s ≠ s ^ 2 := fun h => hs0 (by linarith)
  have e : s ^ 2 - s - s ^ 2 = -s := by ring
  refine ⟨fun h hh => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hh
    exact (noAtom_mem_admD hn hp hs).mpr
      ⟨ne_of_lt (by linarith), ne_of_lt (by linarith [sq_nonneg s])⟩
  · rw [noAtom_xtilde hn hs e0 e1, e]
    field_simp
    ring
  · rw [(noAtom_xtilde_deriv hn hs e0 e1).deriv, e, neg_sq, mul_inv_cancel₀ (pow_ne_zero 2 hs0),
      sub_self]
  · rw [noAtom_xtilde_deriv2 hn hs e0 e1, e]
    have h3 : 2 * s ^ 2 * ((-s) ^ 3)⁻¹ = -(2 / s) := by
      rw [Odd.neg_pow (by decide), inv_neg]
      field_simp
    have h4 : 2 ≤ 2 / s := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [h3, abs_neg, abs_of_pos (by linarith)]
    linarith

/-- For `7/10 ≤ s ≤ 41/50` and `τ ≤ 1/8`, the upper edge `(1 + s)²`
is regular with reciprocal parameter `s² + s`. -/
theorem noAtom_edge_up (hn : 1 ≤ n) (hp : 1 ≤ p) (hs : (p : ℝ) / n = s ^ 2) (h1 : 7 / 10 ≤ s)
    (h2 : s ≤ 41 / 50) {τ : ℝ} (hτ : τ ≤ 1 / 8) :
    IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) τ ((1 + s) ^ 2)
      (s ^ 2 + s) := by
  have hs0 : s ≠ 0 := by linarith
  have hq := sq_nonneg s
  have e0 : s ^ 2 + s ≠ 0 := by linarith
  have e1 : s ^ 2 + s ≠ s ^ 2 := fun h => hs0 (by linarith)
  have e : s ^ 2 + s - s ^ 2 = s := by ring
  refine ⟨fun h hh => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hh
    exact (noAtom_mem_admD hn hp hs).mpr ⟨ne_of_gt (by linarith), ne_of_gt (by linarith)⟩
  · rw [noAtom_xtilde hn hs e0 e1, e]
    field_simp
    ring
  · rw [(noAtom_xtilde_deriv hn hs e0 e1).deriv, e, mul_inv_cancel₀ (pow_ne_zero 2 hs0), sub_self]
  · rw [noAtom_xtilde_deriv2 hn hs e0 e1, e]
    have h3 : 2 * s ^ 2 * (s ^ 3)⁻¹ = 2 / s := by field_simp
    have h4 : 2 ≤ 2 / s := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [h3, abs_of_pos (by linarith)]
    linarith

end Supp

/-! ### The sequence `p = ⌈n/2⌉` -/

/-- `p = ⌈n/2⌉`. -/
def noAtomP (n : ℕ) : ℕ := (n + 1) / 2

theorem noAtomP_bounds (n : ℕ) : n ≤ 2 * noAtomP n ∧ noAtomP n ≤ 2 * n := by
  unfold noAtomP; omega

/-- For `n ≥ 2`, the column count is positive and smaller than `n`,
and its ratio to `n` lies in `[1/2, 2/3]`. -/
theorem noAtomP_ratio {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ noAtomP n ∧ noAtomP n < n ∧ 1 / 2 ≤ (noAtomP n : ℝ) / n ∧ (noAtomP n : ℝ) / n ≤ 2 / 3 := by
  have h1 : 1 ≤ noAtomP n ∧ noAtomP n < n ∧ n ≤ 2 * noAtomP n ∧ 3 * noAtomP n ≤ 2 * n := by
    unfold noAtomP; omega
  obtain ⟨a, b, c, d⟩ := h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c' : (n : ℝ) ≤ 2 * noAtomP n := by exact_mod_cast c
  have d' : 3 * (noAtomP n : ℝ) ≤ 2 * n := by exact_mod_cast d
  exact ⟨a, b, by rw [le_div_iff₀ hn0]; linarith, by rw [div_le_iff₀ hn0]; linarith⟩

/-- `s = √(p/n)`. -/
noncomputable def noAtomS (n : ℕ) : ℝ := √((noAtomP n : ℝ) / n)

theorem noAtomS_spec {n : ℕ} (hn : 2 ≤ n) :
    (noAtomP n : ℝ) / n = noAtomS n ^ 2 ∧ 7 / 10 ≤ noAtomS n ∧ noAtomS n ≤ 41 / 50 := by
  obtain ⟨-, -, h1, h2⟩ := noAtomP_ratio hn
  have h3 : noAtomS n ^ 2 = (noAtomP n : ℝ) / n := Real.sq_sqrt (by linarith)
  have h4 : 0 ≤ noAtomS n := Real.sqrt_nonneg _
  exact ⟨h3.symm, by nlinarith, by nlinarith⟩

/-! ### One probability space -/

/-- The independent-entry moment conditions are preserved by composition
with a measure-preserving map. -/
theorem IidEntries.comp_mp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {n p : ℕ}
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C4 : ℝ} (H : IidEntries P n p Z C4) {g : Ω' → Ω}
    (hg : MeasurePreserving g Q P) : IidEntries Q n p (fun ω => Z (g ω)) C4 := by
  have hm : ∀ q : Fin n × Fin p, Measurable fun ω => Z ω q.1 q.2 := fun q =>
    (H.entry q.1 q.2).meas
  have e : ∀ q : Fin n × Fin p,
      Q.map (fun ω => Z (g ω) q.1 q.2) = P.map fun ω => Z ω q.1 q.2 := fun q => by
    rw [← hg.map_eq, Measure.map_map (hm q) hg.measurable]; rfl
  refine ⟨fun a b => (H.entry a b).comp_mp hg,
    indep_comp_mp (f := fun (q : Fin n × Fin p) ω => Z ω q.1 q.2) hm H.indep hg, fun q q' =>
      ⟨((hm q).comp hg.measurable).aemeasurable, ((hm q').comp hg.measurable).aemeasurable, ?_⟩⟩
  rw [e, e]
  exact (H.ident q q').map_eq

/-- The product, over all `n`, of the tables of `n × ⌈n/2⌉` independent fair coins. -/
noncomputable def noAtomPr : Measure (∀ n : ℕ, Sx noAtomP n → Bool) :=
  Measure.infinitePi fun n => Measure.pi fun _ : Sx noAtomP n => WalkShapeCount.coin

instance noAtom_isProbabilityMeasure : IsProbabilityMeasure noAtomPr := by
  unfold noAtomPr; infer_instance

/-- The `n × ⌈n/2⌉` matrix of signs `± n^{-1/2}`, read from the `n`-th coordinate. -/
noncomputable def noAtomZ (n : ℕ) (ω : ∀ n : ℕ, Sx noAtomP n → Bool) :
    Matrix (Fin n) (Fin (noAtomP n)) ℝ := signsZ noAtomP n (ω n)

/-- The sign matrices on the common probability space satisfy the standing
assumptions with norm and aspect parameter `1/2`, fourth-moment constant one,
and support exponent `1/2`. -/
theorem noAtom_modelSeq :
    ModelSeq (fun _ => noAtomPr) noAtomP (fun _ => 0) (fun _ => 1) noAtomZ
      (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2) 1 (1 / 2) := by
  obtain ⟨h1, -⟩ := sign_example noAtomP
  have hmp : ∀ n : ℕ, MeasurePreserving (fun ω : ∀ n : ℕ, Sx noAtomP n → Bool => ω n) noAtomPr
      (Measure.pi fun _ : Sx noAtomP n => WalkShapeCount.coin) := fun n =>
    measurePreserving_eval_infinitePi
      (fun n => Measure.pi fun _ : Sx noAtomP n => WalkShapeCount.coin) n
  have e0 : ∀ n : ℕ, cx (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ) = 0 := fun n =>
    Matrix.map_zero _ Complex.ofReal_zero
  refine ⟨by norm_num, by norm_num, one_pos, fun _ => Matrix.transpose_zero,
    fun _ => Matrix.transpose_one, fun n => (h1 n).comp_mp (hmp n), fun n hn => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, by norm_num, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [cx_one_id, norm_one]; norm_num
  · rw [cx_one_id]; exact matrix_identity_norm_le_one.trans (by norm_num)
  · rw [e0, norm_zero]; norm_num
  · have h : (n : ℝ) ≤ 2 * noAtomP n := by exact_mod_cast (noAtomP_bounds n).1
    linarith
  · have h : (noAtomP n : ℝ) ≤ 2 * n := by exact_mod_cast (noAtomP_bounds n).2
    norm_num
    exact h
  · refine SDom.of_le (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) fun n _ ω => ?_
    have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2) : ℝ)
    refine maxE_le h0 fun a b => ?_
    simp only [noAtomZ, signsZ, Matrix.of_apply, signE]
    split_ifs
    · exact (abs_of_nonneg h0).le
    · rw [abs_neg]; exact (abs_of_nonneg h0).le

/-- The sign model satisfies the standing assumptions. For `n ≥ 2` and
`τ ≤ 1/8`, it has one interval component, all endpoints are regular,
and the displayed upper and lower support extrema are not deterministic atoms. -/
theorem noAtom_consistent_from_two {τ : ℝ} (hτ1 : τ ≤ 1 / 8) :
    ModelSeq (fun _ => noAtomPr) noAtomP (fun _ => 0) (fun _ => 1) noAtomZ
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2) 1 (1 / 2) ∧
      ∀ n, 2 ≤ n →
        detN (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 ∧
        (∀ e : Bool × Fin (detN (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
            (1 : Matrix (Fin n) (Fin n) ℝ)),
          ∃ he, IsRegularEdge (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
            (1 : Matrix (Fin n) (Fin n) ℝ) τ
            (endPt (detL (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
              (1 : Matrix (Fin n) (Fin n) ℝ))
              (detR (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
                (1 : Matrix (Fin n) (Fin n) ℝ)) e) he) ∧
        (IsGreatest (detLaw (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
            (1 : Matrix (Fin n) (Fin n) ℝ)).support ((1 + noAtomS n) ^ 2) ∧
          (1 + noAtomS n) ^ 2 ∉ detAtoms (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
            (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
        (IsLeast (detLaw (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
            (1 : Matrix (Fin n) (Fin n) ℝ)).support ((1 - noAtomS n) ^ 2) ∧
          (1 - noAtomS n) ^ 2 ∉ detAtoms (0 : Matrix (Fin (noAtomP n)) (Fin (noAtomP n)) ℝ)
            (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine ⟨noAtom_modelSeq, fun n hn => ?_⟩
  obtain ⟨hp, hpn, -, -⟩ := noAtomP_ratio hn
  obtain ⟨hs, s1, s2⟩ := noAtomS_spec hn
  have hn1 : 1 ≤ n := by omega
  have hs0 : 0 < noAtomS n := by linarith
  have hs1 : noAtomS n < 1 := by linarith
  have hle : (1 - noAtomS n) ^ 2 ≤ (1 + noAtomS n) ^ 2 := by nlinarith
  obtain ⟨hN, hE⟩ := noAtom_low_ends hn1 hp hs hs0 hs1
  refine ⟨hN, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨b, k⟩
    obtain ⟨g1, g2⟩ := hE k
    cases b
    · refine ⟨noAtomS n ^ 2 - noAtomS n, ?_⟩
      have h := noAtom_edge_low hn1 hp hs s1 s2 hτ1
      rw [← g1] at h
      exact h
    · refine ⟨noAtomS n ^ 2 + noAtomS n, ?_⟩
      have h := noAtom_edge_up hn1 hp hs s1 s2 hτ1
      rw [← g2] at h
      exact h
  · rw [noAtom_supp hn1 hp hs hs0 hs1]; exact isGreatest_Icc hle
  · rw [noAtom_detAtoms_low hp hpn]; exact Finset.notMem_empty _
  · rw [noAtom_supp hn1 hp hs hs0 hs1]; exact isLeast_Icc hle
  · rw [noAtom_detAtoms_low hp hpn]; exact Finset.notMem_empty _

end AnisotropicLocalLaws
