import AnisotropicLocalLaws.Examples.HeavyEntry

/-! # Matrices with normalized heavy-tail truncations

`exZ` applies the normalized scalar truncation to every array entry.
`ex_c1` gives the eventual entry conditions, and `ex_c4` gives the stochastic support scale.
`ex_all_n` changes finitely many cutoffs to obtain the entry conditions at every size.
The remaining estimates give moment growth and the probability of any truncation.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators Topology

namespace AnisotropicLocalLaws

/-- An eventual deterministic bound `max |z_ij| ≤ M n^(-e)` with
`0 < e ≤ 1/2` gives stochastic support scale `n^(-e)` and exponent `e`. -/
theorem c4Supp_of_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {e M : ℝ}
    (he0 : 0 < e) (he : e ≤ 1 / 2) (hχ : ∀ n : ℕ, χ n = (n : ℝ) ^ (-e))
    (hb : ∀ᶠ n in atTop, ∀ ω a b, |Z n ω a b| ≤ M * χ n) : EntryTailControl μ p Z χ e := by
  refine ⟨he0, fun n => ?_, fun n => (hχ n).le, ?_⟩
  · rw [hχ n]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (neg_ne_zero.mpr he0.ne')]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by linarith)
  · intro ε hε D hD
    have hM : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ ε :=
      ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
    filter_upwards [hb, hM, eventually_ge_atTop 1] with n hn hMn hn1 u
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hχ0 : 0 ≤ χ n := by rw [hχ n]; exact Real.rpow_nonneg hn0.le _
    have hempty : {ω | (n : ℝ) ^ ε * χ n < maxE (Z n ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact maxE_le (mul_nonneg (Real.rpow_nonneg hn0.le _) hχ0) fun a b =>
        (hn ω a b).trans (mul_le_mul_of_nonneg_right hMn hχ0)
    show (μ n).real {ω | (n : ℝ) ^ ε * χ n < maxE (Z n ω)} ≤ (n : ℝ) ^ (-D)
    rw [hempty, measureReal_empty]
    exact Real.rpow_nonneg hn0.le _

/-- The normalized truncated entry with cutoff `max(n, n₀)^(2/ν + δ)`
and normalization from the corresponding truncated second moment. -/
noncomputable def exGm (ρ : Measure ℝ) (ν δ : ℝ) (n₀ n : ℕ) (x : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ (max n n₀))))⁻¹ * cutE (exK ν δ (max n n₀)) x)

theorem exGm_eq (ρ : Measure ℝ) (ν δ : ℝ) {n₀ n : ℕ} (h : n₀ ≤ n) :
    exGm ρ ν δ n₀ n = exG ρ ν δ n := by
  funext x
  unfold exGm exG
  rw [max_eq_left h]

theorem measurable_exGm (ρ : Measure ℝ) (ν δ : ℝ) (n₀ n : ℕ) : Measurable (exGm ρ ν δ n₀ n) := by
  show Measurable fun x => (√(n : ℝ))⁻¹ *
    ((√(exS2 ρ (exK ν δ (max n n₀))))⁻¹ * cutE (exK ν δ (max n n₀)) x)
  exact ((cutE_measurable _).const_mul _).const_mul _

section Model
variable {Ω : ℕ → Type*} {p : ℕ → ℕ}

/-- The matrix obtained by applying `exG` to each array entry. -/
noncomputable def exZ (ρ : Measure ℝ) (ν δ : ℝ) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (n : ℕ) (ω : Ω n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  (Y n ω).map (exG ρ ν δ n)

/-- The same matrix with the cutoff of index `max(n, n₀)`. -/
noncomputable def exZm (ρ : Measure ℝ) (ν δ : ℝ) (n₀ : ℕ)
    (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (ω : Ω n) :
    Matrix (Fin n) (Fin (p n)) ℝ :=
  (Y n ω).map (exGm ρ ν δ n₀ n)

theorem exZm_eq (ρ : Measure ℝ) (ν δ : ℝ) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    {n₀ n : ℕ} (h : n₀ ≤ n) : exZm ρ ν δ n₀ Y n = exZ ρ ν δ Y n := by
  funext ω
  unfold exZm exZ
  rw [exGm_eq ρ ν δ h]

/-- If no entry is truncated, then `z_ij = n^{-1/2} s_n^{-1} y_ij` for all `i, j`. -/
theorem exZ_of_not_truncated (ρ : Measure ℝ) (ν δ : ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) {n : ℕ} {ω : Ω n}
    (h : ¬ ∃ a b, exK ν δ n < |Y n ω a b|) (a : Fin n) (b : Fin (p n)) :
    exZ ρ ν δ Y n ω a b = (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * Y n ω a b) := by
  have hab : |Y n ω a b| ≤ exK ν δ n := not_lt.mp fun h' => h ⟨a, b, h'⟩
  show exG ρ ν δ n (Y n ω a b) = _
  unfold exG
  rw [cutE_of_le hab]

variable [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {ρ : Measure ℝ} {ν c C δ : ℝ}

/-- For independent copies of a heavy-tailed law and `δ > 0`, the truncated
matrix eventually has independent centered entries with second moment `1/n`
and fourth moment at most `exC4 ρ / n²`. -/
theorem ex_c1 (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hY : ∀ n, IidArray (μ n) (Y n) ρ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → IidEntries (μ n) n (p n) (exZ ρ ν δ Y n) (exC4 ρ) := by
  have he : 0 < 2 / ν + δ := add_pos (div_pos two_pos H.nu_pos) hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (H.eventually_exS2 he)
  exact ⟨n₀, fun n hn => (hY n).c1At (measurable_exG ρ ν δ n) (fun _ => H.entryC1 (hn₀ n hn))
    fun ω a b => rfl⟩

/-- For `0 < δ < 1/2 - 2/ν`, the normalized truncated matrix has stochastic
support scale `n^(-1/2 + 2/ν + δ)` and exponent `1/2 - 2/ν - δ`. -/
theorem ex_c4 (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hδ' : δ < 1 / 2 - 2 / ν)
    (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) :
    EntryTailControl μ p (exZ ρ ν δ Y) (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ))
      (1 / 2 - 2 / ν - δ) := by
  have hν := H.nu_pos
  have he : 0 < 2 / ν + δ := add_pos (div_pos two_pos hν) hδ
  refine c4Supp_of_bound μ (M := 2) (by linarith) (by linarith)
    (fun n => by
      show (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ) = (n : ℝ) ^ (-(1 / 2 - 2 / ν - δ))
      congr 1
      ring) ?_
  filter_upwards [H.eventually_exS2 he, eventually_ge_atTop 1] with n hs hn ω a b
  show |exG ρ ν δ n (Y n ω a b)| ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ)
  exact abs_exG_le hn hs _

/-- For each real `k ≥ ν`, the rescaled absolute moments of all entries
eventually exceed any prescribed bound, uniformly in the entry indices. -/
theorem ex_moments (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hY : ∀ n, IidArray (μ n) (Y n) ρ)
    {k : ℝ} (hk : ν ≤ k) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b,
      B ≤ ∫ ω, |√(n : ℝ) * exZ ρ ν δ Y n ω a b| ^ k ∂(μ n) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (H.moment_growth hδ hk B)
  refine ⟨n₀, fun n hn a b => ?_⟩
  have e : ∫ ω, |√(n : ℝ) * exZ ρ ν δ Y n ω a b| ^ k ∂(μ n) =
      ∫ x, |√(n : ℝ) * exG ρ ν δ n x| ^ k ∂ρ :=
    (hY n).integral_entry a b (measurable_moment ρ ν δ k n)
  rw [e]
  exact hn₀ n hn

/-- Under the bound `p ≤ K₀ n`, the probability that any entry exceeds
the cutoff `n^(2/ν + δ)` is at most `K₀ C n^(-νδ)` for `n ≥ 1`. -/
theorem ex_no_truncation [∀ n, IsProbabilityMeasure (μ n)] (H : HeavyLaw ρ ν c C) (hδ : 0 < δ)
    {K₀ : ℝ} (hp : ∀ n : ℕ, (p n : ℝ) ≤ K₀ * n) (hY : ∀ n, IidArray (μ n) (Y n) ρ) {n : ℕ}
    (hn : 1 ≤ n) :
    (μ n).real {ω | ∃ a b, exK ν δ n < |Y n ω a b|} ≤ K₀ * C * (n : ℝ) ^ (-(ν * δ)) := by
  have hν := H.nu_pos
  have he : 0 < 2 / ν + δ := add_pos (div_pos two_pos hν) hδ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK1 : 1 ≤ exK ν δ n := one_le_exK he.le hn
  have hC := H.C_pos
  have hsub : {ω | ∃ a b, exK ν δ n < |Y n ω a b|} ⊆
      ⋃ q ∈ (Finset.univ : Finset (Fin n × Fin (p n))), {ω | exK ν δ n < |Y n ω q.1 q.2|} := by
    rintro ω ⟨a, b, hab⟩
    exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_univ _, hab⟩
  have hq : ∀ q : Fin n × Fin (p n),
      (μ n).real {ω | exK ν δ n < |Y n ω q.1 q.2|} ≤ C * exK ν δ n ^ (-ν) := fun q => by
    have e : (μ n).real {ω | exK ν δ n < |Y n ω q.1 q.2|} = ρ.real {x | exK ν δ n < |x|} :=
      (hY n).real_entry q.1 q.2 (measurableSet_abs_gt (exK ν δ n))
    rw [e]
    exact H.upper _ hK1
  have e1 : (2 / ν + δ) * -ν = -(2 : ℝ) + -(ν * δ) := by
    have h2 : 2 / ν * ν = 2 := div_mul_cancel₀ 2 hν.ne'
    linear_combination -h2
  have hKν : exK ν δ n ^ (-ν) = (n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(ν * δ)) := by
    unfold exK
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0, e1]
  have hn2 : (n : ℝ) * n * (n : ℝ) ^ (-(2 : ℝ)) = 1 := by
    rw [Real.rpow_neg hn0.le, Real.rpow_two, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hn0.ne')]
  have hCK : 0 ≤ C * exK ν δ n ^ (-ν) := mul_nonneg hC.le (Real.rpow_nonneg (exK_nonneg ν δ n) _)
  have e2 : (n : ℝ) * (K₀ * n) * (C * ((n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(ν * δ)))) =
      K₀ * C * (n : ℝ) ^ (-(ν * δ)) * ((n : ℝ) * n * (n : ℝ) ^ (-(2 : ℝ))) := by ring
  calc (μ n).real {ω | ∃ a b, exK ν δ n < |Y n ω a b|}
      ≤ (μ n).real (⋃ q ∈ (Finset.univ : Finset (Fin n × Fin (p n))),
          {ω | exK ν δ n < |Y n ω q.1 q.2|}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin n × Fin (p n))),
          (μ n).real {ω | exK ν δ n < |Y n ω q.1 q.2|} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin n × Fin (p n))), C * exK ν δ n ^ (-ν) :=
        Finset.sum_le_sum fun q _ => hq q
    _ = (n : ℝ) * (p n : ℝ) * (C * exK ν δ n ^ (-ν)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (n : ℝ) * (K₀ * n) * (C * exK ν δ n ^ (-ν)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp n) hn0.le) hCK
    _ = K₀ * C * (n : ℝ) ^ (-(ν * δ)) := by rw [hKν, e2, hn2, mul_one]

/-- Using the cutoff indexed by `max(n, n₀)` for a suitable `n₀` gives
independent centered entries with the stated second and fourth moments at
every size, and preserves the stochastic support scale. -/
theorem ex_all_n (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hδ' : δ < 1 / 2 - 2 / ν)
    (hY : ∀ n, IidArray (μ n) (Y n) ρ) :
    ∃ n₀ : ℕ, (∀ n, n₀ ≤ n → exZm ρ ν δ n₀ Y n = exZ ρ ν δ Y n) ∧
      (∀ n, IidEntries (μ n) n (p n) (exZm ρ ν δ n₀ Y n) (exC4 ρ)) ∧
      EntryTailControl μ p (exZm ρ ν δ n₀ Y) (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ))
        (1 / 2 - 2 / ν - δ) := by
  have hν := H.nu_pos
  have he : 0 < 2 / ν + δ := add_pos (div_pos two_pos hν) hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (H.eventually_exS2 he)
  refine ⟨n₀, fun n hn => exZm_eq ρ ν δ Y hn, fun n => ?_, ?_⟩
  · exact (hY n).c1At (measurable_exGm ρ ν δ n₀ n)
      (fun _ => H.entryC1_cut n (exK_nonneg ν δ _) (hn₀ _ (le_max_right n n₀))) fun ω a b => rfl
  · refine c4Supp_of_bound μ (M := 2) (by linarith) (by linarith)
      (fun n => by
        show (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ) = (n : ℝ) ^ (-(1 / 2 - 2 / ν - δ))
        congr 1
        ring) ?_
    filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn1 ω a b
    rw [exZm_eq ρ ν δ Y hn]
    show |exG ρ ν δ n (Y n ω a b)| ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ)
    exact abs_exG_le hn1 (hn₀ n hn) _

end Model

end AnisotropicLocalLaws
