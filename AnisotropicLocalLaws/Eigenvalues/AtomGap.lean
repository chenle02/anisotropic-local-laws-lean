import AnisotropicLocalLaws.Truncation.AveragedLaw

/-! # Gaps around isolated atoms

`stj_split` separates the pole at an isolated atom from a bounded Stieltjes remainder.
`atom_gap_a` separates atoms and interval components under scalar denominator assumptions.
`atom_gap_b` controls spectral points near an atom using an integral representation of h.
`atom_gap_d` bounds a multiplicity excess from below using the representation's mass bound.
The hypotheses include a Herglotz integral representation for h.
-/

open MeasureTheory Filter Set Topology
open scoped BigOperators

namespace AnisotropicLocalLaws

section Stieltjes
variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The real Stieltjes transform `∫ (t - x)⁻¹ ν(dt)`. -/
noncomputable def stj (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ t, (t - x)⁻¹ ∂ν

theorem norm_inv_le_of_le {d s : ℝ} (hd : 0 < d) (h : d ≤ |s|) : ‖s⁻¹‖ ≤ d⁻¹ := by
  rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hd h

theorem stj_integrable {x d : ℝ} (hd : 0 < d) (h : ∀ᵐ t ∂ν, d ≤ |t - x|) :
    Integrable (fun t => (t - x)⁻¹) ν :=
  Integrable.of_bound ((measurable_id.sub_const x).inv.aestronglyMeasurable) d⁻¹
    (h.mono fun _ ht => norm_inv_le_of_le hd ht)

/-- `|∫ (t - x)⁻¹ ν(dt)| ≤ ν(ℝ)/d` when `ν` is carried at distance `d` from `x`. -/
theorem abs_stj_le {x d : ℝ} (hd : 0 < d) (h : ∀ᵐ t ∂ν, d ≤ |t - x|) :
    |stj ν x| ≤ d⁻¹ * ν.real univ := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun t => (t - x)⁻¹)
    (h.mono fun _ ht => norm_inv_le_of_le hd ht)
  rw [Real.norm_eq_abs] at this
  exact this

theorem abs_sub_ge {t x γ : ℝ} : |t - γ| - |x - γ| ≤ |t - x| := by
  have := abs_sub_abs_le_abs_sub (t - γ) (x - γ)
  have e : (t - γ) - (x - γ) = t - x := by ring
  rwa [e] at this

/-- `S(x') - S(x) = (x' - x) ∫ ((t - x)(t - x'))⁻¹ ν(dt)`. -/
theorem stj_sub {x x' d : ℝ} (hd : 0 < d) (h : ∀ᵐ t ∂ν, d ≤ |t - x|)
    (h' : ∀ᵐ t ∂ν, d ≤ |t - x'|) :
    stj ν x' - stj ν x = (x' - x) * ∫ t, ((t - x) * (t - x'))⁻¹ ∂ν := by
  unfold stj
  rw [← integral_sub (stj_integrable hd h') (stj_integrable hd h), ← integral_const_mul]
  refine integral_congr_ae ((h.and h').mono fun t ht => ?_)
  have h1 : t - x ≠ 0 := by
    intro e; rw [e, abs_zero] at ht; linarith [ht.1]
  have h2 : t - x' ≠ 0 := by
    intro e; rw [e, abs_zero] at ht; linarith [ht.2]
  field_simp
  ring

theorem stj_continuousAt {x₀ d : ℝ} (hd : 0 < d) (h : ∀ᵐ t ∂ν, d ≤ |t - x₀|) :
    ContinuousAt (stj ν) x₀ := by
  have hb : ∀ᶠ x in 𝓝 x₀, ∀ᵐ t ∂ν, ‖(t - x)⁻¹‖ ≤ (d / 2)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hd)] with x hx
    refine h.mono fun t ht => norm_inv_le_of_le (half_pos hd) ?_
    have hx' : |x - x₀| < d / 2 := by rwa [Metric.mem_ball, Real.dist_eq] at hx
    have := abs_sub_ge (t := t) (x := x) (γ := x₀)
    linarith
  refine continuousAt_of_dominated
    (Eventually.of_forall fun x => (measurable_id.sub_const x).inv.aestronglyMeasurable) hb
    (integrable_const _) (h.mono fun t ht => ?_)
  have hne : t - x₀ ≠ 0 := by
    intro e; rw [e, abs_zero] at ht; linarith
  exact (continuousAt_const.sub continuousAt_id).inv₀ hne

/-- Near an atom `γ` isolated at distance `δ`: the atom term and a bounded remainder. -/
theorem stj_split {γ x δ : ℝ} (hiso : ∀ᵐ t ∂ν, t = γ ∨ δ ≤ |t - γ|)
    (hx0 : 0 < |x - γ|) (hxδ : |x - γ| < δ) :
    stj ν x = ν.real {γ} * (γ - x)⁻¹ + ∫ t in {γ}ᶜ, (t - x)⁻¹ ∂ν ∧
      |∫ t in {γ}ᶜ, (t - x)⁻¹ ∂ν| ≤ (δ - |x - γ|)⁻¹ * (ν.restrict {γ}ᶜ).real univ := by
  have hd : 0 < min |x - γ| (δ - |x - γ|) := lt_min hx0 (by linarith)
  have hsep : ∀ᵐ t ∂ν, min |x - γ| (δ - |x - γ|) ≤ |t - x| := hiso.mono fun t ht => by
    rcases ht with ht | ht
    · rw [ht, abs_sub_comm]; exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have := abs_sub_ge (t := t) (x := x) (γ := γ)
      linarith
  constructor
  · unfold stj
    rw [← integral_add_compl (measurableSet_singleton γ) (stj_integrable hd hsep),
      integral_singleton, smul_eq_mul]
  · have hae : ∀ᵐ t ∂(ν.restrict {γ}ᶜ), δ - |x - γ| ≤ |t - x| := by
      filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_singleton γ).compl,
        ae_restrict_of_ae (s := ({γ}ᶜ : Set ℝ)) hiso] with t h1 h2
      rcases h2 with h2 | h2
      · exact absurd h2 h1
      · have := abs_sub_ge (t := t) (x := x) (γ := γ)
        linarith
    have := norm_integral_le_of_norm_le_const (μ := ν.restrict {γ}ᶜ) (f := fun t => (t - x)⁻¹)
      (hae.mono fun _ ht => norm_inv_le_of_le (by linarith) ht)
    rw [Real.norm_eq_abs] at this
    exact this

/-- At an isolated atom of positive mass, the real Stieltjes transform tends to -∞
from the right. -/
theorem stj_eventually_lt_right {γ δ : ℝ} (hδ : 0 < δ) (hiso : ∀ᵐ t ∂ν, t = γ ∨ δ ≤ |t - γ|)
    (hw : 0 < ν.real {γ}) (b : ℝ) : ∀ᶠ x in 𝓝[>] γ, stj ν x < b := by
  obtain ⟨C, hC⟩ : ∃ C, (δ / 2)⁻¹ * (ν.restrict {γ}ᶜ).real univ ≤ C := ⟨_, le_rfl⟩
  set w := ν.real {γ}
  obtain ⟨ε, hε, hε2, hε3⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ / 2 ∧ ε * (|b - C| + 1) ≤ w := by
    refine ⟨min (δ / 2) (w / (|b - C| + 1)), lt_min (half_pos hδ) (div_pos hw (by positivity)),
      min_le_left _ _, ?_⟩
    calc min (δ / 2) (w / (|b - C| + 1)) * (|b - C| + 1)
        ≤ w / (|b - C| + 1) * (|b - C| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = w := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show γ < γ + ε by linarith)] with x hx
  obtain ⟨h1, h2⟩ := hx
  have hs : 0 < x - γ := by linarith
  have hxa : |x - γ| = x - γ := abs_of_pos hs
  have hx0 : 0 < |x - γ| := by rw [hxa]; exact hs
  have hxδ : |x - γ| < δ := by rw [hxa]; linarith
  have hd2 : δ / 2 ≤ δ - |x - γ| := by rw [hxa]; linarith
  have hR' : |∫ t in {γ}ᶜ, (t - x)⁻¹ ∂ν| ≤ C :=
    ((stj_split (ν := ν) hiso hx0 hxδ).2.trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hδ) hd2) measureReal_nonneg)).trans hC
  have hk : |b - C| + 1 ≤ w / (x - γ) := by
    rw [le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left (show x - γ ≤ ε by linarith)
      (show (0 : ℝ) ≤ |b - C| + 1 by positivity)
    linarith [mul_comm ε (|b - C| + 1)]
  have e2 : w * (γ - x)⁻¹ = -(w / (x - γ)) := by
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]; ring
  rw [(stj_split (ν := ν) hiso hx0 hxδ).1, e2]
  clear e2
  have := neg_le_abs (b - C)
  generalize w / (x - γ) = W at hk ⊢
  linarith [(abs_le.mp hR').2]

/-- At an isolated atom of positive mass, the real Stieltjes transform tends to +∞
from the left. -/
theorem stj_eventually_gt_left {γ δ : ℝ} (hδ : 0 < δ) (hiso : ∀ᵐ t ∂ν, t = γ ∨ δ ≤ |t - γ|)
    (hw : 0 < ν.real {γ}) (b : ℝ) : ∀ᶠ x in 𝓝[<] γ, b < stj ν x := by
  obtain ⟨C, hC⟩ : ∃ C, (δ / 2)⁻¹ * (ν.restrict {γ}ᶜ).real univ ≤ C := ⟨_, le_rfl⟩
  set w := ν.real {γ}
  obtain ⟨ε, hε, hε2, hε3⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ / 2 ∧ ε * (|b + C| + 1) ≤ w := by
    refine ⟨min (δ / 2) (w / (|b + C| + 1)), lt_min (half_pos hδ) (div_pos hw (by positivity)),
      min_le_left _ _, ?_⟩
    calc min (δ / 2) (w / (|b + C| + 1)) * (|b + C| + 1)
        ≤ w / (|b + C| + 1) * (|b + C| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = w := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show γ - ε < γ by linarith)] with x hx
  obtain ⟨h1, h2⟩ := hx
  have hs : 0 < γ - x := by linarith
  have hxa : |x - γ| = γ - x := by rw [abs_sub_comm]; exact abs_of_pos hs
  have hx0 : 0 < |x - γ| := by rw [hxa]; exact hs
  have hxδ : |x - γ| < δ := by rw [hxa]; linarith
  have hd2 : δ / 2 ≤ δ - |x - γ| := by rw [hxa]; linarith
  have hR' : |∫ t in {γ}ᶜ, (t - x)⁻¹ ∂ν| ≤ C :=
    ((stj_split (ν := ν) hiso hx0 hxδ).2.trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hδ) hd2) measureReal_nonneg)).trans hC
  have hk : |b + C| + 1 ≤ w / (γ - x) := by
    rw [le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left (show γ - x ≤ ε by linarith)
      (show (0 : ℝ) ≤ |b + C| + 1 by positivity)
    linarith [mul_comm ε (|b + C| + 1)]
  have e2 : w * (γ - x)⁻¹ = w / (γ - x) := by rw [div_eq_mul_inv]
  rw [(stj_split (ν := ν) hiso hx0 hxδ).1, e2]
  clear e2
  have := le_abs_self (b + C)
  generalize w / (γ - x) = W at hk ⊢
  linarith [(abs_le.mp hR').1]

/-- **`(γ - x) S(x) → ν({γ})`** as `x ↓ γ`. -/
theorem stj_mul_tendsto {γ δ : ℝ} (hδ : 0 < δ) (hiso : ∀ᵐ t ∂ν, t = γ ∨ δ ≤ |t - γ|) :
    Tendsto (fun x => (γ - x) * stj ν x) (𝓝[>] γ) (𝓝 (ν.real {γ})) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨C, hC, hC0⟩ : ∃ C, (δ / 2)⁻¹ * (ν.restrict {γ}ᶜ).real univ ≤ C ∧ 0 ≤ C :=
    ⟨_, le_rfl, mul_nonneg (inv_nonneg.mpr (by linarith)) measureReal_nonneg⟩
  obtain ⟨ε, hε, hε2, hε3⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ / 2 ∧ ε * (C + 1) ≤ e := by
    refine ⟨min (δ / 2) (e / (C + 1)), lt_min (half_pos hδ) (div_pos he (by positivity)),
      min_le_left _ _, ?_⟩
    calc min (δ / 2) (e / (C + 1)) * (C + 1) ≤ e / (C + 1) * (C + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = e := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show γ < γ + ε by linarith)] with x hx
  obtain ⟨h1, h2⟩ := hx
  have hs : 0 < x - γ := by linarith
  have hxa : |x - γ| = x - γ := abs_of_pos hs
  have hx0 : 0 < |x - γ| := by rw [hxa]; exact hs
  have hxδ : |x - γ| < δ := by rw [hxa]; linarith
  have hd2 : δ / 2 ≤ δ - |x - γ| := by rw [hxa]; linarith
  have hR' : |∫ t in {γ}ᶜ, (t - x)⁻¹ ∂ν| ≤ C :=
    ((stj_split (ν := ν) hiso hx0 hxδ).2.trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hδ) hd2) measureReal_nonneg)).trans hC
  have hne : γ - x ≠ 0 := by linarith
  have e2 : (γ - x) * stj ν x - ν.real {γ} = (γ - x) * ∫ t in {γ}ᶜ, (t - x)⁻¹ ∂ν := by
    rw [(stj_split (ν := ν) hiso hx0 hxδ).1]; field_simp; ring
  rw [Real.dist_eq, e2, abs_mul]
  have h4 : |γ - x| = x - γ := by rw [abs_sub_comm]; exact hxa
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left hR' hs.le
  have h6 : (x - γ) * (C + 1) < ε * (C + 1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
  nlinarith

end Stieltjes

section Phi

/-- `φ(u) = n⁻¹ Tr A(I + uA)⁻¹ = n⁻¹ Σ_i a_i/(1 + a_i u)`, for the eigenvalues `a_i` of `A`. -/
noncomputable def phiA {N : ℕ} (a : Fin N → ℝ) (n : ℝ) (u : ℝ) : ℝ :=
  n⁻¹ * ∑ i, a i / (1 + a i * u)

theorem one_add_mul_tendsto {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun u : ℝ => (1 + c * u)⁻¹) atBot (𝓝 0) := by
  rcases hc.lt_or_gt with h | h
  · exact (tendsto_atTop_add_const_left _ 1
      (Tendsto.const_mul_atBot_of_neg h tendsto_id)).inv_tendsto_atTop
  · exact (tendsto_atBot_add_const_left _ 1
      (Tendsto.const_mul_atBot h tendsto_id)).inv_tendsto_atBot

/-- `φ(u) → 0` as `u → -∞`. -/
theorem phiA_tendsto_zero {N : ℕ} (a : Fin N → ℝ) (n : ℝ) :
    Tendsto (phiA a n) atBot (𝓝 0) := by
  have h : ∀ i, Tendsto (fun u : ℝ => a i / (1 + a i * u)) atBot (𝓝 0) := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · have := (one_add_mul_tendsto hi).const_mul (a i)
      simpa [div_eq_mul_inv] using this
  have := (tendsto_finsetSum Finset.univ fun i _ => h i).const_mul n⁻¹
  show Tendsto (fun u => n⁻¹ * ∑ i, a i / (1 + a i * u)) atBot (𝓝 0)
  simpa using this

/-- `u φ(u) → r/n` as `u → -∞`, `r` the number of nonzero `a_i`. -/
theorem mul_phiA_tendsto {N : ℕ} (a : Fin N → ℝ) (n : ℝ) :
    Tendsto (fun u => u * phiA a n u) atBot
      (𝓝 (n⁻¹ * ((Finset.univ.filter fun i => a i ≠ 0).card : ℝ))) := by
  have h : ∀ i, Tendsto (fun u : ℝ => u * (a i / (1 + a i * u))) atBot
      (𝓝 (if a i ≠ 0 then (1 : ℝ) else 0)) := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
      have ht : Tendsto (fun u : ℝ => 1 - (1 + a i * u)⁻¹) atBot (𝓝 1) := by
        simpa using (one_add_mul_tendsto hi).const_sub 1
      refine ht.congr' ?_
      have hev : ∀ᶠ u : ℝ in atBot, 1 + a i * u ≠ 0 := by
        rcases (Ne.lt_or_gt hi) with h | h
        · exact ((tendsto_atTop_add_const_left _ 1
            (Tendsto.const_mul_atBot_of_neg h tendsto_id)).eventually_gt_atTop 0).mono
            fun u hu => hu.ne'
        · exact ((tendsto_atBot_add_const_left _ 1
            (Tendsto.const_mul_atBot h tendsto_id)).eventually_lt_atBot 0).mono
            fun u hu => hu.ne
      filter_upwards [hev] with u hu
      field_simp
      ring
  have := (tendsto_finsetSum Finset.univ fun i _ => h i).const_mul n⁻¹
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at this
  refine this.congr fun u => ?_
  simp only [phiA, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Phi

section AtomGap
variable {F : Measure ℝ} [IsProbabilityMeasure F] {atoms : Finset ℝ} {ι : Type*}
  {l u : ι → ℝ} {τs : ℝ}

/-- `x` is off the support: not an atom and in no interval component. -/
def OffSupp (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) (x : ℝ) : Prop :=
  x ∉ atoms ∧ ∀ k, x ∉ Set.Icc (l k) (u k)

omit [IsProbabilityMeasure F] in
/-- If no component contains an atom and its endpoints are farther than τs from that atom,
every point of the component is farther than τs from it. -/
theorem comp_far {γ : ℝ} (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|) (hγ : γ ∈ atoms) :
    ∀ k, ∀ t ∈ Set.Icc (l k) (u k), τs < |t - γ| := by
  intro k t ht
  rcases hcompA k γ hγ with h | h
  · have h1 := (hsep k γ hγ).1
    rw [abs_of_pos (by linarith)] at h1
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.1]
  · have h1 := (hsep k γ hγ).2
    rw [abs_of_neg (by linarith)] at h1
    rw [abs_of_neg (by linarith [ht.2])]
    linarith [ht.2]

/-- The points of a finite set other than `γ` are at distance at least some `δ > 0` from `γ`. -/
theorem finset_sep (s : Finset ℝ) (γ : ℝ) : ∃ δ > 0, ∀ g ∈ s, g ≠ γ → δ ≤ |g - γ| := by
  by_cases h : ((s.erase γ).image fun g => |g - γ|).Nonempty
  · refine ⟨((s.erase γ).image fun g => |g - γ|).min' h, ?_, fun g hg hne => Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩, rfl⟩)⟩
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
    rw [← he]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hg).1)
  · exact ⟨1, one_pos, fun g hg hne =>
      absurd ⟨_, Finset.mem_image.mpr ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩, rfl⟩⟩ h⟩

omit [IsProbabilityMeasure F] in
/-- Every atom is isolated: `F` is carried by `{γ}` and the complement of a ball around `γ`. -/
theorem atom_iso (hτ : 0 < τs) (hS : ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Set.Icc (l k) (u k))
    (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|) {γ : ℝ} (hγ : γ ∈ atoms) :
    ∃ δ > 0, ∀ᵐ t ∂F, t = γ ∨ δ ≤ |t - γ| := by
  obtain ⟨δ₀, hδ₀, hs⟩ := finset_sep atoms γ
  refine ⟨min δ₀ τs, lt_min hδ₀ hτ, hS.mono fun t ht => ?_⟩
  rcases ht with ht | ⟨k, hk⟩
  · by_cases he : t = γ
    · exact Or.inl he
    · exact Or.inr ((min_le_left _ _).trans (hs t ht he))
  · exact Or.inr ((min_le_right _ _).trans (comp_far hcompA hsep hγ k t hk).le)

/-- Two isolated atoms of positive mass with no intervening mass contradict nonvanishing
of every denominator `1 + a_i y stj F x` between them if some a_i is nonzero. -/
theorem between_atoms_false {N : ℕ} (a : Fin N → ℝ) {y p q : ℝ} (hy : 0 < y) (hpq : p < q)
    (hp : ∃ δ > 0, ∀ᵐ t ∂F, t = p ∨ δ ≤ |t - p|) (hq : ∃ δ > 0, ∀ᵐ t ∂F, t = q ∨ δ ≤ |t - q|)
    (hwp : 0 < F.real {p}) (hwq : 0 < F.real {q}) (hempty : ∀ᵐ t ∂F, t ≤ p ∨ q ≤ t)
    (hgap : ∀ x ∈ Set.Ioo p q, ∀ i, 1 + a i * (y * stj F x) ≠ 0) (hA : ∃ i, a i ≠ 0) :
    False := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨δp, hδp, hisop⟩ := hp
  obtain ⟨δq, hδq, hisoq⟩ := hq
  set s₀ := -(a i)⁻¹ / y
  obtain ⟨x₁, hx₁, hx₁m⟩ :=
    ((stj_eventually_lt_right hδp hisop hwp s₀).and (Ioo_mem_nhdsGT hpq)).exists
  obtain ⟨x₂, hx₂, hx₂m⟩ :=
    ((stj_eventually_gt_left hδq hisoq hwq s₀).and (Ioo_mem_nhdsLT hx₁m.2)).exists
  have hcont : ContinuousOn (stj F) (Set.Icc x₁ x₂) := by
    intro x hx
    refine (stj_continuousAt (d := min (x - p) (q - x)) (lt_min (by linarith [hx.1, hx₁m.1])
      (by linarith [hx.2, hx₂m.2])) (hempty.mono fun t ht => ?_)).continuousWithinAt
    rcases ht with ht | ht
    · refine (min_le_left _ _).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1, hx₁m.1])]
      linarith
    · refine (min_le_right _ _).trans ?_
      rw [abs_of_nonneg (by linarith [hx.2, hx₂m.2])]
      linarith
  obtain ⟨x, hx, hxs⟩ := intermediate_value_Icc hx₂m.1.le hcont ⟨hx₁.le, hx₂.le⟩
  have hs₀ : y * s₀ = -(a i)⁻¹ := by
    rw [show s₀ = -(a i)⁻¹ / y from rfl]; field_simp
  refine hgap x ⟨by linarith [hx.1, hx₁m.1], by linarith [hx.2, hx₂m.2]⟩ i ?_
  rw [hxs, hs₀, mul_neg, mul_inv_cancel₀ hi]
  ring

/-- Under the support decomposition and scalar denominator assumptions, every other atom
is at distance at least τs from γ, and each interval component is at distance greater than τs. -/
theorem atom_gap_a {N : ℕ} (a : Fin N → ℝ) {y γ : ℝ} (hy : 0 < y) (hτ : 0 < τs)
    (hS : ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Set.Icc (l k) (u k))
    (hatoms : ∀ g ∈ atoms, 0 < F.real {g})
    (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hgap : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms) :
    (∀ g ∈ atoms, g ≠ γ → τs ≤ |g - γ|) ∧ ∀ k, ∀ t ∈ Set.Icc (l k) (u k), τs < |t - γ| := by
  refine ⟨fun g hg hne => ?_, comp_far hcompA hsep hγ⟩
  by_contra hlt
  push Not at hlt
  have hfar := comp_far hcompA hsep hγ
  rcases hne.lt_or_gt with hgl | hgr
  · -- an atom to the left: take the largest atom in `[g, γ)`
    set T := atoms.filter fun z => g ≤ z ∧ z < γ
    have hT : T.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨hg, le_rfl, hgl⟩⟩
    set p := T.max' hT
    have hpT := Finset.mem_filter.mp (Finset.max'_mem T hT)
    have hpmax : ∀ z ∈ atoms, g ≤ z → z < γ → z ≤ p := fun z hz h1 h2 =>
      Finset.le_max' T z (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
    have hgabs : γ - g < τs := by rwa [abs_sub_comm, abs_of_pos (by linarith)] at hlt
    refine between_atoms_false a hy hpT.2.2 (atom_iso hτ hS hcompA hsep hpT.1)
      (atom_iso hτ hS hcompA hsep hγ) (hatoms p hpT.1) (hatoms γ hγ) (hS.mono fun t ht => ?_)
      (fun x hx => hgap x ⟨fun hxa => ?_, fun k hk => ?_⟩) hA
    · by_contra hc
      push Not at hc
      rcases ht with ht | ⟨k, hk⟩
      · have := hpmax t ht (by linarith [hpT.2.1]) hc.2
        linarith [hc.1]
      · have := hfar k t hk
        rw [abs_of_neg (by linarith [hc.2])] at this
        linarith [hc.1, hpT.2.1]
    · have := hpmax x hxa (by linarith [hx.1, hpT.2.1]) hx.2
      linarith [hx.1]
    · have := hfar k x hk
      rw [abs_of_neg (by linarith [hx.2])] at this
      linarith [hx.1, hpT.2.1]
  · -- an atom to the right: take the smallest atom in `(γ, g]`
    set T := atoms.filter fun z => γ < z ∧ z ≤ g
    have hT : T.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨hg, hgr, le_rfl⟩⟩
    set q := T.min' hT
    have hqT := Finset.mem_filter.mp (Finset.min'_mem T hT)
    have hqmin : ∀ z ∈ atoms, γ < z → z ≤ g → q ≤ z := fun z hz h1 h2 =>
      Finset.min'_le T z (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
    have hgabs : g - γ < τs := by rwa [abs_of_pos (by linarith)] at hlt
    refine between_atoms_false a hy hqT.2.1 (atom_iso hτ hS hcompA hsep hγ)
      (atom_iso hτ hS hcompA hsep hqT.1) (hatoms γ hγ) (hatoms q hqT.1) (hS.mono fun t ht => ?_)
      (fun x hx => hgap x ⟨fun hxa => ?_, fun k hk => ?_⟩) hA
    · by_contra hc
      push Not at hc
      rcases ht with ht | ⟨k, hk⟩
      · have := hqmin t ht hc.1 (by linarith [hqT.2.2])
        linarith [hc.2]
      · have := hfar k t hk
        rw [abs_of_pos (by linarith [hc.1])] at this
        linarith [hc.2, hqT.2.2]
    · have := hqmin x hxa hx.1 (by linarith [hx.2, hqT.2.2])
      linarith [hx.2]
    · have := hfar k x hk
      rw [abs_of_pos (by linarith [hx.1])] at this
      linarith [hx.2, hqT.2.2]

/-- A point x with `0 < |x - γ| < τs` is outside the specified atoms and components,
and the measure is carried at distance at least `min(|x - γ|, τs - |x - γ|)` from x. -/
theorem near_atom_off {N : ℕ} (a : Fin N → ℝ) {y γ : ℝ} (hy : 0 < y) (hτ : 0 < τs)
    (hS : ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Set.Icc (l k) (u k))
    (hatoms : ∀ g ∈ atoms, 0 < F.real {g})
    (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hgap : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms) {x : ℝ} (hx0 : 0 < |x - γ|) (hxτ : |x - γ| < τs) :
    OffSupp atoms l u x ∧ ∀ᵐ t ∂F, min |x - γ| (τs - |x - γ|) ≤ |t - x| := by
  obtain ⟨ha, hc⟩ := atom_gap_a a hy hτ hS hatoms hcompA hsep hgap hA hγ
  refine ⟨⟨fun hxa => ?_, fun k hk => ?_⟩, hS.mono fun t ht => ?_⟩
  · have := ha x hxa (fun e => by rw [e, sub_self, abs_zero] at hx0; exact lt_irrefl 0 hx0)
    linarith
  · have := hc k x hk; linarith
  · rcases ht with ht | ⟨k, hk⟩
    · by_cases he : t = γ
      · rw [he, abs_sub_comm]; exact min_le_left _ _
      · have := ha t ht he
        have := abs_sub_ge (t := t) (x := x) (γ := γ)
        exact (min_le_right _ _).trans (by linarith)
    · have := hc k t hk
      have := abs_sub_ge (t := t) (x := x) (γ := γ)
      exact (min_le_right _ _).trans (by linarith)

/-- The integral representation of h, its scalar boundary formula and the spectral avoidance
assumption imply `h(γ) = γ` and that every point of specB within τs of γ equals γ. -/
theorem atom_gap_b {N : ℕ} (a : Fin N → ℝ) (n : ℝ) {y γ c : ℝ} (hy : 0 < y) (hτ : 0 < τs)
    (hS : ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Set.Icc (l k) (u k))
    (hatoms : ∀ g ∈ atoms, 0 < F.real {g})
    (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hgap : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ℝ → ℝ) (specB : Set ℝ)
    (hνS : ∀ᵐ t ∂ν, ∃ k, t ∈ Set.Icc (l k) (u k))
    (hrep : ∀ x ∈ Set.Ioo (γ - τs) (γ + τs), h x = x - c + stj ν x)
    (hbv : ∀ x, OffSupp atoms l u x → h x = x - phiA a n (y * stj F x))
    (hgapB : ∀ x, OffSupp atoms l u x → h x ∉ specB) :
    h γ = γ ∧ ∀ b ∈ specB, b ∈ Set.Ioo (γ - τs) (γ + τs) → b = γ := by
  have hfar := comp_far hcompA hsep hγ
  -- `ν` is carried at distance `τ_* - |x - γ|` from the points of the interval
  have hνd : ∀ x ∈ Set.Ioo (γ - τs) (γ + τs), ∀ᵐ t ∂ν, τs - |x - γ| ≤ |t - x| :=
    fun x _ => hνS.mono fun t ⟨k, hk⟩ => by
      have := hfar k t hk
      have := abs_sub_ge (t := t) (x := x) (γ := γ)
      linarith
  have habs : ∀ x ∈ Set.Ioo (γ - τs) (γ + τs), |x - γ| < τs := fun x hx =>
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ∀ x ∈ Set.Ioo (γ - τs) (γ + τs), ContinuousAt h x := by
    intro x hx
    have he : h =ᶠ[𝓝 x] fun x => x - c + stj ν x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun x hx => hrep x hx
    refine ContinuousAt.congr ?_ he.symm
    exact (continuousAt_id.sub continuousAt_const).add
      (stj_continuousAt (by linarith [habs x hx]) (hνd x hx))
  -- `h(x') - h(x) ≥ x' - x`
  have hmono : ∀ x ∈ Set.Ioo (γ - τs) (γ + τs), ∀ x' ∈ Set.Ioo (γ - τs) (γ + τs), x ≤ x' →
      x' - x ≤ h x' - h x := by
    intro x hx x' hx' hxx
    set d := min (τs - |x - γ|) (τs - |x' - γ|)
    have hd : 0 < d := lt_min (by linarith [habs x hx]) (by linarith [habs x' hx'])
    have e := stj_sub (ν := ν) hd ((hνd x hx).mono fun t ht => (min_le_left _ _).trans ht)
      ((hνd x' hx').mono fun t ht => (min_le_right _ _).trans ht)
    have hpos : 0 ≤ ∫ t, ((t - x) * (t - x'))⁻¹ ∂ν := by
      refine integral_nonneg_of_ae (hνS.mono fun t ⟨k, hk⟩ => ?_)
      have := hfar k t hk
      rcases le_or_gt 0 (t - γ) with h0 | h0
      · rw [abs_of_nonneg h0] at this
        exact (inv_pos.mpr (mul_pos (by linarith [hx.2]) (by linarith [hx'.2]))).le
      · rw [abs_of_neg h0] at this
        exact (inv_pos.mpr (mul_pos_of_neg_of_neg (by linarith [hx.1]) (by linarith [hx'.1]))).le
    rw [hrep x hx, hrep x' hx']
    nlinarith [mul_nonneg (sub_nonneg.mpr hxx) hpos]
  -- `h(γ) = γ`: `h(x) = x - φ(m(x)) → γ` as `x ↓ γ`, since `m(x) → -∞`
  obtain ⟨δ, hδ, hiso⟩ := atom_iso hτ hS hcompA hsep hγ
  have hmBot : Tendsto (fun x => y * stj F x) (𝓝[>] γ) atBot :=
    Tendsto.const_mul_atBot hy (tendsto_atBot.mpr fun b =>
      (stj_eventually_lt_right hδ hiso (hatoms γ hγ) b).mono fun _ hx => hx.le)
  have hlim : Tendsto h (𝓝[>] γ) (𝓝 γ) := by
    have h1 : Tendsto (fun x => x - phiA a n (y * stj F x)) (𝓝[>] γ) (𝓝 (γ - 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub ((phiA_tendsto_zero a n).comp hmBot)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show γ < γ + τs by linarith)] with x hx
    have hx0 : 0 < |x - γ| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
    have hxτ : |x - γ| < τs := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
    exact (hbv x (near_atom_off a hy hτ hS hatoms hcompA hsep hgap hA hγ hx0 hxτ).1).symm
  have hγI : γ ∈ Set.Ioo (γ - τs) (γ + τs) := ⟨by linarith, by linarith⟩
  have hγγ : h γ = γ :=
    tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds (hcont γ hγI)) hlim
  refine ⟨hγγ, fun b hb hbI => ?_⟩
  by_contra hne
  have hoff : ∀ x, x ≠ γ → x ∈ Set.Ioo (γ - τs) (γ + τs) → OffSupp atoms l u x := fun x hne' hx =>
    (near_atom_off a hy hτ hS hatoms hcompA hsep hgap hA hγ
      (abs_pos.mpr (sub_ne_zero.mpr hne')) (habs x hx)).1
  rcases Ne.lt_or_gt hne with hbl | hbr
  · -- `b < γ`: `h(b) ≤ b < γ = h(γ)`
    have hsub : Set.Icc b γ ⊆ Set.Ioo (γ - τs) (γ + τs) := fun x hx =>
      ⟨by linarith [hbI.1, hx.1], by linarith [hx.2]⟩
    have hhb : h b ≤ b := by have := hmono b hbI γ hγI hbl.le; linarith
    obtain ⟨x, hx, hxb⟩ := intermediate_value_Icc hbl.le
      (fun x hx => (hcont x (hsub hx)).continuousWithinAt) ⟨hhb, by rw [hγγ]; exact hbl.le⟩
    have hxγ : x ≠ γ := fun e => by rw [e, hγγ] at hxb; exact hne hxb.symm
    exact hgapB x (hoff x hxγ (hsub hx)) (hxb ▸ hb)
  · -- `γ < b`: `h(γ) = γ < b ≤ h(b)`
    have hsub : Set.Icc γ b ⊆ Set.Ioo (γ - τs) (γ + τs) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hbI.2, hx.2]⟩
    have hhb : b ≤ h b := by have := hmono γ hγI b hbI hbr.le; linarith
    obtain ⟨x, hx, hxb⟩ := intermediate_value_Icc hbr.le
      (fun x hx => (hcont x (hsub hx)).continuousWithinAt) ⟨by rw [hγγ]; exact hbr.le, hhb⟩
    have hxγ : x ≠ γ := fun e => by rw [e, hγγ] at hxb; exact hne hxb.symm
    exact hgapB x (hoff x hxγ (hsub hx)) (hxb ▸ hb)

/-- Under the support, separation and denominator assumptions at an atom,
every nonzero scalar eigenvalue a_i satisfies `|a_i| ≥ τs/(2y)`. -/
theorem atom_gap_c {N : ℕ} (a : Fin N → ℝ) {y γ : ℝ} (hy : 0 < y) (hτ : 0 < τs)
    (hS : ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Set.Icc (l k) (u k))
    (hatoms : ∀ g ∈ atoms, 0 < F.real {g})
    (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hgap : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms) :
    ∀ i, a i ≠ 0 → τs / (2 * y) ≤ |a i| := by
  intro i hi
  obtain ⟨δ, hδ, hiso⟩ := atom_iso hτ hS hcompA hsep hγ
  have hw := hatoms γ hγ
  have hoff := fun x (hx0 : 0 < |x - γ|) (hxτ : |x - γ| < τs) =>
    near_atom_off a hy hτ hS hatoms hcompA hsep hgap hA hγ hx0 hxτ
  have hbound : ∀ x₀, |x₀ - γ| = τs / 2 → |y * stj F x₀| ≤ 2 * y / τs := by
    intro x₀ hx₀
    have h := (hoff x₀ (by rw [hx₀]; linarith) (by rw [hx₀]; linarith)).2
    rw [hx₀, show τs - τs / 2 = τs / 2 by ring, min_self] at h
    have h2 := abs_stj_le (half_pos hτ) h
    rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at h2
    rw [abs_mul, abs_of_pos hy]
    calc y * |stj F x₀| ≤ y * (τs / 2)⁻¹ := mul_le_mul_of_nonneg_left h2 hy.le
      _ = 2 * y / τs := by field_simp
  have hgc : ∀ x, 0 < |x - γ| → |x - γ| < τs →
      ContinuousAt (fun x => 1 + a i * (y * stj F x)) x := fun x h0 h1 =>
    continuousAt_const.add (continuousAt_const.mul (continuousAt_const.mul
      (stj_continuousAt (lt_min h0 (by linarith)) (hoff x h0 h1).2)))
  have hinv : a i * -(a i)⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ hi]
  rcases Ne.lt_or_gt hi with hneg | hpos
  · -- `a < 0`: work on `(γ - τ_*, γ)`, where `m → +∞` at `γ`
    set x₀ := γ - τs / 2 with hx₀def
    have hx₀ : |x₀ - γ| = τs / 2 := by
      rw [hx₀def, show γ - τs / 2 - γ = -(τs / 2) by ring, abs_neg, abs_of_pos (half_pos hτ)]
    obtain ⟨x', hx', hx'm⟩ := ((stj_eventually_gt_left hδ hiso hw (-(a i)⁻¹ / y)).and
      (Ioo_mem_nhdsLT (show x₀ < γ by rw [hx₀def]; linarith))).exists
    have hg' : 1 + a i * (y * stj F x') < 0 := by
      have h1 : -(a i)⁻¹ < y * stj F x' := by
        have := (div_lt_iff₀ hy).mp hx'; linarith [mul_comm (stj F x') y]
      have h2 := mul_lt_mul_of_neg_left h1 hneg
      linarith
    have hg₀ : 1 + a i * (y * stj F x₀) < 0 := by
      by_contra hc
      push Not at hc
      have hsub : ∀ x ∈ Set.Icc x₀ x', 0 < |x - γ| ∧ |x - γ| < τs := fun x hx => by
        have : x - γ < 0 := by linarith [hx.2, hx'm.2]
        rw [abs_of_neg this]
        exact ⟨by linarith, by linarith [hx.1, hx₀def]⟩
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hx'm.1.le
        (fun x hx => (hgc x (hsub x hx).1 (hsub x hx).2).continuousWithinAt) ⟨hg'.le, hc⟩
      exact hgap x (hoff x (hsub x hx).1 (hsub x hx).2).1 i hx0
    have hY := (abs_le.mp (hbound x₀ hx₀)).2
    have h1 : 1 < (-a i) * (y * stj F x₀) := by linarith
    have h2 : (-a i) * (y * stj F x₀) ≤ (-a i) * (2 * y / τs) :=
      mul_le_mul_of_nonneg_left hY (by linarith)
    have h3 : τs < (-a i) * (2 * y) := by
      have h4 : 1 < (-a i) * (2 * y / τs) := lt_of_lt_of_le h1 h2
      have e : (-a i) * (2 * y / τs) * τs = (-a i) * (2 * y) := by field_simp
      nlinarith
    rw [abs_of_neg hneg, div_le_iff₀ (by positivity)]
    linarith
  · -- `a > 0`: work on `(γ, γ + τ_*)`, where `m → -∞` at `γ`
    set x₀ := γ + τs / 2 with hx₀def
    have hx₀ : |x₀ - γ| = τs / 2 := by
      rw [hx₀def, show γ + τs / 2 - γ = τs / 2 by ring, abs_of_pos (half_pos hτ)]
    obtain ⟨x', hx', hx'm⟩ := ((stj_eventually_lt_right hδ hiso hw (-(a i)⁻¹ / y)).and
      (Ioo_mem_nhdsGT (show γ < x₀ by rw [hx₀def]; linarith))).exists
    have hg' : 1 + a i * (y * stj F x') < 0 := by
      have h1 : y * stj F x' < -(a i)⁻¹ := by
        have := (lt_div_iff₀ hy).mp hx'; linarith [mul_comm (stj F x') y]
      have h2 := mul_lt_mul_of_pos_left h1 hpos
      linarith
    have hg₀ : 1 + a i * (y * stj F x₀) < 0 := by
      by_contra hc
      push Not at hc
      have hsub : ∀ x ∈ Set.Icc x' x₀, 0 < |x - γ| ∧ |x - γ| < τs := fun x hx => by
        have : 0 < x - γ := by linarith [hx.1, hx'm.1]
        rw [abs_of_pos this]
        exact ⟨this, by linarith [hx.2, hx₀def]⟩
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hx'm.2.le
        (fun x hx => (hgc x (hsub x hx).1 (hsub x hx).2).continuousWithinAt) ⟨hg'.le, hc⟩
      exact hgap x (hoff x (hsub x hx).1 (hsub x hx).2).1 i hx0
    have hY := (abs_le.mp (hbound x₀ hx₀)).1
    have h1 : 1 < a i * (-(y * stj F x₀)) := by linarith
    have h2 : a i * (-(y * stj F x₀)) ≤ a i * (2 * y / τs) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    have h3 : τs < a i * (2 * y) := by
      have h4 : 1 < a i * (2 * y / τs) := lt_of_lt_of_le h1 h2
      have e : a i * (2 * y / τs) * τs = a i * (2 * y) := by field_simp
      nlinarith
    rw [abs_of_pos hpos, div_le_iff₀ (by positivity)]
    linarith

/-- `Σ a_i² ≤ r ‖A‖²`, `r` the number of nonzero `a_i`. -/
theorem sum_sq_le_card {N : ℕ} (a : Fin N → ℝ) {normA : ℝ} (hnorm : ∀ i, |a i| ≤ normA) :
    ∑ i, a i ^ 2 ≤ ((Finset.univ.filter fun i => a i ≠ 0).card : ℝ) * normA ^ 2 := by
  have h : ∀ i, a i ^ 2 ≤ if a i ≠ 0 then normA ^ 2 else 0 := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hnorm i) 2
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The atom mass formula, integral representation and its mass bound give
`k - r ≥ τs² n/(y normA²) ≥ τ₀³ τs² n` under the stated norm and aspect ratio bounds. -/
theorem atom_gap_d {N : ℕ} (a : Fin N → ℝ) (n : ℝ) {y γ c : ℝ} (hy : 0 < y) (hτ : 0 < τs)
    (hS : ∀ᵐ t ∂F, t ∈ atoms ∨ ∃ k, t ∈ Set.Icc (l k) (u k))
    (hatoms : ∀ g ∈ atoms, 0 < F.real {g})
    (hcompA : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g)
    (hsep : ∀ k, ∀ g ∈ atoms, τs < |l k - g| ∧ τs < |u k - g|)
    (hgap : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0)
    (hA : ∃ i, a i ≠ 0) (hγ : γ ∈ atoms)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ℝ → ℝ)
    (hνS : ∀ᵐ t ∂ν, ∃ k, t ∈ Set.Icc (l k) (u k))
    (hrep : ∀ x ∈ Set.Ioo (γ - τs) (γ + τs), h x = x - c + stj ν x)
    (hbv : ∀ x, OffSupp atoms l u x → h x = x - phiA a n (y * stj F x))
    {k r : ℕ} (hr : r = (Finset.univ.filter fun i => a i ≠ 0).card) (hn : 0 < n)
    (hR1 : y * F.real {γ} = ((k : ℝ) - r) / n)
    (hνmass : ν.real univ ≤ y / n * ∑ i, a i ^ 2)
    {normA τ₀ : ℝ} (hnorm : ∀ i, |a i| ≤ normA) (hτ₀ : 0 < τ₀) (hyτ : y ≤ τ₀⁻¹)
    (hAτ : normA ≤ τ₀⁻¹) :
    τs ^ 2 / (y * normA ^ 2) * n ≤ (k : ℝ) - r ∧ τ₀ ^ 3 * τs ^ 2 * n ≤ (k : ℝ) - r := by
  set K : ℝ := (k : ℝ) - r with hKdef
  have hw := hatoms γ hγ
  have hK : 0 < K := by
    have : 0 < K / n := by rw [← hR1]; positivity
    exact (div_pos_iff_of_pos_right hn).mp this
  obtain ⟨i₀, hi₀⟩ := hA
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hr]; exact_mod_cast Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hN : 0 < normA := lt_of_lt_of_le (abs_pos.mpr hi₀) (hnorm i₀)
  have hγγ := (atom_gap_b a n hy hτ hS hatoms hcompA hsep hgap ⟨i₀, hi₀⟩ hγ ν h ∅ hνS hrep hbv
    (fun _ _ => Set.notMem_empty _)).1
  obtain ⟨δ, hδ, hiso⟩ := atom_iso hτ hS hcompA hsep hγ
  have hfar := comp_far hcompA hsep hγ
  have hmBot : Tendsto (fun x => y * stj F x) (𝓝[>] γ) atBot :=
    Tendsto.const_mul_atBot hy (tendsto_atBot.mpr fun b =>
      (stj_eventually_lt_right hδ hiso hw b).mono fun _ hx => hx.le)
  have hright : ∀ᶠ x in 𝓝[>] γ, x ∈ Set.Ioo γ (γ + τs) :=
    Ioo_mem_nhdsGT (show γ < γ + τs by linarith)
  -- the limit of the difference quotient from the atom mass formula
  have hnum : Tendsto (fun x => y * stj F x * phiA a n (y * stj F x)) (𝓝[>] γ)
      (𝓝 (n⁻¹ * r)) := by
    have := (mul_phiA_tendsto a n).comp hmBot
    rw [← hr] at this
    exact this
  have hden : Tendsto (fun x => y * stj F x * (x - γ)) (𝓝[>] γ) (𝓝 (-(K / n))) := by
    have := (stj_mul_tendsto (ν := F) hδ hiso).const_mul (-y)
    rw [show -y * F.real {γ} = -(K / n) by rw [← hR1]; ring] at this
    refine this.congr fun x => by ring
  have hlim : Tendsto (fun x => (h x - γ) / (x - γ)) (𝓝[>] γ) (𝓝 (1 + r / K)) := by
    have hq := hnum.div hden (by have := div_pos hK hn; linarith)
    have hq' := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    have e1 : (1 : ℝ) - n⁻¹ * r / -(K / n) = 1 + r / K := by
      rw [div_neg, sub_neg_eq_add]
      congr 1
      field_simp
    rw [e1] at hq'
    refine hq'.congr' ?_
    filter_upwards [hright, hmBot.eventually_lt_atBot 0] with x hx hm
    have hx0 : 0 < |x - γ| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
    have hxτ : |x - γ| < τs := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
    rw [hbv x (near_atom_off a hy hτ hS hatoms hcompA hsep hgap ⟨i₀, hi₀⟩ hγ hx0 hxτ).1]
    have hxne : x - γ ≠ 0 := by linarith [hx.1]
    have hmne : y * stj F x ≠ 0 := hm.ne
    have hs0 : stj F x ≠ 0 := fun e => hmne (by rw [e, mul_zero])
    simp only [Pi.div_apply]
    field_simp
    ring
  -- the bound from the integral representation
  have hγI : γ ∈ Set.Ioo (γ - τs) (γ + τs) := ⟨by linarith, by linarith⟩
  have hbd : ∀ᶠ x in 𝓝[>] γ,
      (h x - γ) / (x - γ) ≤ 1 + (τs * (τs - (x - γ)))⁻¹ * ν.real univ := by
    filter_upwards [hright] with x hx
    have hxI : x ∈ Set.Ioo (γ - τs) (γ + τs) := ⟨by linarith [hx.1], hx.2⟩
    have hs : 0 < x - γ := by linarith [hx.1]
    have hd : 0 < τs - (x - γ) := by linarith [hx.2]
    have hνγ : ∀ᵐ t ∂ν, τs - (x - γ) ≤ |t - γ| := hνS.mono fun t ⟨k, hk⟩ => by
      have := hfar k t hk; linarith
    have hνx : ∀ᵐ t ∂ν, τs - (x - γ) ≤ |t - x| := hνS.mono fun t ⟨k, hk⟩ => by
      have := hfar k t hk
      have := abs_sub_ge (t := t) (x := x) (γ := γ)
      rw [abs_of_pos hs] at this; linarith
    have e := stj_sub (ν := ν) hd hνγ hνx
    have hI : ∫ t, ((t - γ) * (t - x))⁻¹ ∂ν ≤ (τs * (τs - (x - γ)))⁻¹ * ν.real univ := by
      have hb : ∀ᵐ t ∂ν, ‖((t - γ) * (t - x))⁻¹‖ ≤ (τs * (τs - (x - γ)))⁻¹ :=
        hνS.mono fun t ⟨k, hk⟩ => by
          have h1 := hfar k t hk
          have h2 := abs_sub_ge (t := t) (x := x) (γ := γ)
          rw [abs_of_pos hs] at h2
          refine norm_inv_le_of_le (mul_pos hτ hd) ?_
          rw [abs_mul]
          exact mul_le_mul h1.le (by linarith) hd.le (abs_nonneg _)
      exact (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_of_norm_le_const hb))
    rw [hrep x hxI]
    have hγrep := hrep γ hγI
    rw [hγγ] at hγrep
    rw [div_le_iff₀ hs]
    have : x - c + stj ν x - γ = (x - γ) + (stj ν x - stj ν γ) := by linarith
    rw [this, e]
    nlinarith [mul_le_mul_of_nonneg_left hI hs.le]
  have hcont : Tendsto (fun x => 1 + (τs * (τs - (x - γ)))⁻¹ * ν.real univ) (𝓝[>] γ)
      (𝓝 (1 + (τs * (τs - (γ - γ)))⁻¹ * ν.real univ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    refine continuousAt_const.add (ContinuousAt.mul ?_ continuousAt_const)
    refine (continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_id.sub continuousAt_const))).inv₀ ?_
    show τs * (τs - (γ - γ)) ≠ 0
    rw [sub_self, sub_zero]; positivity
  have hle := le_of_tendsto_of_tendsto hlim hcont hbd
  rw [sub_self, sub_zero] at hle
  -- the algebra
  have hsum := sum_sq_le_card a hnorm
  rw [← hr] at hsum
  have hr0 : (0 : ℝ) < r := by linarith
  have h1 : (r : ℝ) / K ≤ y * r * normA ^ 2 / (n * τs ^ 2) := by
    have h2 : (r : ℝ) / K ≤ (τs * τs)⁻¹ * ν.real univ := by linarith
    refine h2.trans ?_
    rw [show (τs * τs)⁻¹ * ν.real univ = ν.real univ / τs ^ 2 by rw [sq]; field_simp,
      show y * r * normA ^ 2 / (n * τs ^ 2) = (y * r * normA ^ 2 / n) / τs ^ 2 by field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ν.real univ ≤ y / n * ∑ i, a i ^ 2 := hνmass
      _ ≤ y / n * (r * normA ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = y * r * normA ^ 2 / n := by field_simp
  have h3 : n * τs ^ 2 ≤ K * (y * normA ^ 2) := by
    rw [div_le_div_iff₀ hK (by positivity)] at h1
    nlinarith
  have hfirst : τs ^ 2 / (y * normA ^ 2) * n ≤ K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hfirst, le_trans ?_ hfirst⟩
  have hyA : y * normA ^ 2 ≤ τ₀⁻¹ ^ 3 := by
    calc y * normA ^ 2 ≤ τ₀⁻¹ * τ₀⁻¹ ^ 2 :=
          mul_le_mul hyτ (pow_le_pow_left₀ hN.le hAτ 2) (by positivity) (by positivity)
      _ = τ₀⁻¹ ^ 3 := by ring
  have h4 : τ₀ ^ 3 ≤ 1 / (y * normA ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc τ₀ ^ 3 * (y * normA ^ 2) ≤ τ₀ ^ 3 * τ₀⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_left hyA (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ₀.ne', one_pow]
  calc τ₀ ^ 3 * τs ^ 2 * n ≤ 1 / (y * normA ^ 2) * τs ^ 2 * n := by gcongr
    _ = τs ^ 2 / (y * normA ^ 2) * n := by ring

end AtomGap

end AnisotropicLocalLaws
