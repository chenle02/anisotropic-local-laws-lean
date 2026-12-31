import AnisotropicLocalLaws.SampleNorm.Interpolation
import AnisotropicLocalLaws.Truncation.BoundedLaw

/-! # Almost sure truncation and pointwise bounded versions

`EntriesAS` records independent entries with normalized moments and almost sure support bounds.
`clipZ` clips every entry to the prescribed interval.
`EntriesAS.entries_clip` supplies pointwise bounded entries with the same parameters.
`TruncAS` also records support decay and identical distribution or an interpolation form.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The projection onto `[-c, c]` -/

/-- The clipping formula `max (-c) (min c x)`, the projection onto `[-c, c]` when `c ≥ 0`. -/
def clipE (c x : ℝ) : ℝ := max (-c) (min c x)

theorem clipE_of_abs_le {c x : ℝ} (h : |x| ≤ c) : clipE c x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [clipE, min_eq_right h2, max_eq_right h1]

theorem abs_clipE_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clipE c x| ≤ c := by
  rw [clipE, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem measurable_clipE (c : ℝ) : Measurable (clipE c) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- The matrix obtained by applying the scalar clipping formula to every entry. -/
def clipMat {m k : Type*} (c : ℝ) (M : Matrix m k ℝ) : Matrix m k ℝ := M.map (clipE c)

@[simp]
theorem clipMat_apply {m k : Type*} (c : ℝ) (M : Matrix m k ℝ) (a : m) (b : k) :
    clipMat c M a b = clipE c (M a b) := rfl

theorem clipMat_of_abs_le {m k : Type*} {c : ℝ} {M : Matrix m k ℝ} (h : ∀ a b, |M a b| ≤ c) :
    clipMat c M = M :=
  Matrix.ext fun a b => clipE_of_abs_le (h a b)

/-! ### One matrix size -/

section OneSize
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
  {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {c C4 : ℝ}

/-- Where `max |z_ij| ≤ c` almost surely, the projected matrix is almost surely equal to `Z`. -/
theorem clipMat_ae_eq (hb : ∀ᵐ ω ∂P, ∀ a b, |Z ω a b| ≤ c) :
    (fun ω => clipMat c (Z ω)) =ᵐ[P] Z :=
  hb.mono fun _ h => clipMat_of_abs_le h

/-- Scalar centering, variance, and fourth-moment conditions pass to clipping
when the entry already lies in the clipping interval almost surely. -/
theorem NormalizedEntry.clip {ξ : Ω → ℝ} {k : ℕ} (H : NormalizedEntry P ξ k C4) (hb : ∀ᵐ ω ∂P, |ξ ω| ≤ c) :
    NormalizedEntry P (fun ω => clipE c (ξ ω)) k C4 := by
  have e : ∀ j : ℕ, (fun ω => clipE c (ξ ω) ^ j) =ᵐ[P] fun ω => ξ ω ^ j := fun j =>
    hb.mono fun ω h => by simp only [clipE_of_abs_le h]
  refine ⟨(measurable_clipE c).comp H.meas, H.int4.congr (e 4).symm, ?_, ?_, ?_⟩
  · have h := integral_congr_ae (e 1)
    simp only [pow_one] at h
    exact h.trans H.mean
  · exact (integral_congr_ae (e 2)).trans H.var
  · exact (integral_congr_ae (e 4)).trans_le H.fourth

/-- Measurability, the stated moments, and an almost sure support bound give
a clipped entry satisfying `EntryLaw` with a pointwise support bound. -/
theorem entryLaw_clip {ξ : Ω → ℝ} {k : ℕ} (hm : Measurable ξ) (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂P, |ξ ω| ≤ c) (h1 : ∫ ω, ξ ω ∂P = 0) (h2 : ∫ ω, ξ ω ^ 2 ∂P = (k : ℝ)⁻¹)
    (h4 : ∫ ω, ξ ω ^ 4 ∂P ≤ C4 / (k : ℝ) ^ 2) :
    EntryLaw P (fun ω => clipE c (ξ ω)) k c C4 := by
  have e : ∀ j : ℕ, (fun ω => clipE c (ξ ω) ^ j) =ᵐ[P] fun ω => ξ ω ^ j := fun j =>
    hb.mono fun ω h => by simp only [clipE_of_abs_le h]
  refine ⟨((measurable_clipE c).comp hm).aestronglyMeasurable, fun ω => abs_clipE_le hc _,
    ?_, ?_, ?_⟩
  · have h := integral_congr_ae (e 1)
    simp only [pow_one] at h
    exact h.trans h1
  · exact (integral_congr_ae (e 2)).trans h2
  · exact (integral_congr_ae (e 4)).trans_le h4

/-- Clipping preserves the independent identically distributed entry
conditions and moments when all entries already satisfy the bound almost surely. -/
theorem IidEntries.clip (H : IidEntries P n p Z C4) (hb : ∀ᵐ ω ∂P, ∀ a b, |Z ω a b| ≤ c) :
    IidEntries P n p (fun ω => clipMat c (Z ω)) C4 where
  entry a b := (H.entry a b).clip (hb.mono fun _ h => h a b)
  indep := H.indep.comp (fun _ => clipE c) fun _ => measurable_clipE c
  ident q q' := (H.ident q q').comp (measurable_clipE c)

/-- Independent identically distributed entries with the stated centering,
variance, fourth-moment, and almost sure support bounds at one size. -/
structure IidAS (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (χ C4 : ℝ) :
    Prop where
  c1 : IidEntries P n p Z C4
  bdd : ∀ᵐ ω ∂P, ∀ a b, |Z ω a b| ≤ χ

end OneSize

/-! ### The sequence of matrices -/

section Seq
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- Measurable independent centered entries with second moment `1/n`,
fourth moment at most `C4/n²`, and almost sure bound `χ`, where
`n^(-1/2) ≤ χ ≤ 1` and the decay parameter is positive. -/
structure EntriesAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => Z n ω q.1 q.2) (μ n)
  mean : ∀ n a b, ∫ ω, Z n ω a b ∂μ n = 0
  var : ∀ n a b, ∫ ω, Z n ω a b ^ 2 ∂μ n = (n : ℝ)⁻¹
  fourth : ∀ n a b, ∫ ω, Z n ω a b ^ 4 ∂μ n ≤ C4 / (n : ℝ) ^ 2
  bdd : ∀ n, ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  le_one : ∀ n, χ n ≤ 1
  c_pos : 0 < cχ

/-- **The version of `Z`**: every entry is projected onto `[-χ_n, χ_n]`. -/
def clipZ (χ : ℕ → ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (ω : Ω n) :
    Matrix (Fin n) (Fin (p n)) ℝ := clipMat (χ n) (Z n ω)

/-- The bound at every point is a special case of the bound almost surely. -/
theorem Entries.entriesAS (E : Entries μ p Z χ C4 cχ) : EntriesAS μ p Z χ C4 cχ :=
  ⟨E.C4_nonneg, E.meas, E.indep, fun n a b => (E.law n a b).mean, fun n a b => (E.law n a b).var,
    fun n a b => (E.law n a b).fourth,
    fun n => Eventually.of_forall fun ω a b => (E.law n a b).bdd ω, E.low, E.le_one, E.c_pos⟩

theorem EntriesAS.χ_nonneg (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) : 0 ≤ χ n :=
  (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (E.low n)

/-- Under `EntriesAS`, clipping gives a matrix almost surely equal to the
original matrix at every size. -/
theorem EntriesAS.clip_ae_eq (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) :
    clipZ χ Z n =ᵐ[μ n] Z n :=
  clipMat_ae_eq (E.bdd n)

/-- Clipping an entry family satisfying `EntriesAS` gives pointwise bounded
entries satisfying `Entries` with the same parameters. -/
theorem EntriesAS.entries_clip (E : EntriesAS μ p Z χ C4 cχ) :
    Entries μ p (clipZ χ Z) χ C4 cχ :=
  ⟨E.C4_nonneg, fun n a b => (measurable_clipE (χ n)).comp (E.meas n a b),
    fun n a b => entryLaw_clip (E.meas n a b) (E.χ_nonneg n) ((E.bdd n).mono fun _ h => h a b)
      (E.mean n a b) (E.var n a b) (E.fourth n a b),
    fun n => (E.indep n).comp (fun _ => clipE (χ n)) fun _ => measurable_clipE (χ n),
    E.low, E.le_one, E.c_pos⟩

/-! ### The assumption for large `n`, with i.i.d. entries -/

/-- Measurable entries that eventually are independent and identically
distributed with the stated moments and almost sure support bound,
where `n^(-1/2) ≤ χ ≤ n^(-c)`. -/
structure SuppEvAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 c : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  c_pos : 0 < c
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  ev : ∀ᶠ n : ℕ in atTop, IidEntries (μ n) n (p n) (Z n) C4 ∧
    (∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n) ∧
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c)

open Classical in
/-- **The version of `Z` when the bound is known for large `n` only**: at the sizes `n` where
`max_{i,j} |z_ij| ≤ χ_n` almost surely every entry is projected onto `[-χ_n, χ_n]`; at the other
sizes `Z_n` is not changed. -/
noncomputable def asZ (μ : ∀ n, Measure (Ω n)) (χ : ℕ → ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) :
    Ω n → Matrix (Fin n) (Fin (p n)) ℝ :=
  if ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n then clipZ χ Z n else Z n

theorem asZ_of_bdd {n : ℕ} (h : ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n) :
    asZ μ χ Z n = clipZ χ Z n := by
  rw [asZ, ite_eq_left h]

/-- **`asZ μ χ Z n = Z n` almost surely, at every `n`**, with no hypothesis. -/
theorem asZ_ae_eq (μ : ∀ n, Measure (Ω n)) (χ : ℕ → ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) : asZ μ χ Z n =ᵐ[μ n] Z n := by
  by_cases h : ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n
  · rw [asZ_of_bdd h]
    exact clipMat_ae_eq h
  · rw [asZ, ite_eq_right h]

theorem asZ_meas (hZ : ∀ n a b, Measurable fun ω => Z n ω a b) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) : Measurable fun ω => asZ μ χ Z n ω a b := by
  by_cases h : ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n
  · rw [asZ_of_bdd h]
    exact (measurable_clipE (χ n)).comp (hZ n a b)
  · rw [asZ, ite_eq_right h]
    exact hZ n a b

/-- The size-dependent clipped version of a family satisfying `SuppEvAS`
satisfies the eventual pointwise entry conditions `SuppEv`. -/
theorem SuppEvAS.suppEv (H : SuppEvAS μ p Z χ C4 cχ) : SuppEv μ p (asZ μ χ Z) χ C4 cχ := by
  refine ⟨H.C4_nonneg, H.c_pos, asZ_meas H.meas, ?_⟩
  filter_upwards [H.ev] with n hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  have h0 : 0 ≤ χ n := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h3
  rw [asZ_of_bdd h2]
  exact ⟨h1.clip h2, fun ω a b => abs_clipE_le h0 _, h3, h4⟩

/-! ### Support decay and distributional form -/

/-- Independent centered entries with normalized second and fourth moments,
almost sure bound `χ`, and `n^(-1/2) ≤ χ ≤ n^(-cχ)`. At each size the entries
are identically distributed or form the stated interpolation of two such arrays. -/
structure TruncAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  c_pos : 0 < cχ
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => Z n ω q.1 q.2) (μ n)
  mean : ∀ n a b, ∫ ω, Z n ω a b ∂μ n = 0
  var : ∀ n a b, ∫ ω, Z n ω a b ^ 2 ∂μ n = (n : ℝ)⁻¹
  fourth : ∀ n a b, ∫ ω, Z n ω a b ^ 4 ∂μ n ≤ C4 / (n : ℝ) ^ 2
  bdd : ∀ n, ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  up : ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
  shape : ∀ n, (∀ q q' : Sx p n,
      IdentDistrib (fun ω => Z n ω q.1 q.2) (fun ω => Z n ω q'.1 q'.2) (μ n) (μ n)) ∨
    ∃ (Z₁ Z₂ : Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (i₀ : Fin n) (j₀ : Fin (p n)),
      IidAS (μ n) n (p n) Z₁ (χ n) C4 ∧ IidAS (μ n) n (p n) Z₂ (χ n) C4 ∧
        ∀ ω, Z n ω = interpM (Z₁ ω) (Z₂ ω) i₀ j₀

/-- `n^{-c} ≤ 1` for `c > 0`, at every `n` (also `n = 0`, where Lean's `0^{-c}` is `0`). -/
theorem rpow_neg_le_one {c : ℝ} (hc : 0 < c) (n : ℕ) : (n : ℝ) ^ (-c) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
    exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by linarith)

/-- The entry and support conditions in `TruncAS` imply `EntriesAS`. -/
theorem TruncAS.entriesAS (T : TruncAS μ p Z χ C4 cχ) : EntriesAS μ p Z χ C4 cχ :=
  ⟨T.C4_nonneg, T.meas, T.indep, T.mean, T.var, T.fourth, T.bdd, T.low,
    fun n => (T.up n).trans (rpow_neg_le_one T.c_pos n), T.c_pos⟩

theorem TruncAS.up_ev (T : TruncAS μ p Z χ C4 cχ) :
    ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ) :=
  Eventually.of_forall T.up

/-- Under `TruncAS`, clipping preserves the matrix almost surely at every
size, gives pointwise entry bounds through `Entries`, and retains `χ ≤ n^(-cχ)`. -/
theorem TruncAS.version (T : TruncAS μ p Z χ C4 cχ) :
    (∀ n, clipZ χ Z n =ᵐ[μ n] Z n) ∧ Entries μ p (clipZ χ Z) χ C4 cχ ∧
      ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ) :=
  ⟨T.entriesAS.clip_ae_eq, T.entriesAS.entries_clip, T.up⟩

end Seq

end AnisotropicLocalLaws
