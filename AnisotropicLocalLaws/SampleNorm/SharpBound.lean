import AnisotropicLocalLaws.Examples.NoAtom
import AnisotropicLocalLaws.SampleNorm.LocalLawBound

/-! # Sharp sample norm bounds under eventual assumptions

`IidEntries.mono_const` enlarges the fourth moment constant, and `IidEntries.cast_cols` renames columns.
Auxiliary sequences replace small sizes by square sign matrices.
`modelSeq_of_eventually` verifies the standing assumptions for these sequences.
`norm_Z_general_sharp` gives the sharp squared norm bound with high probability.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### Entry bounds and column relabelling -/

section Cast
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p q : ℕ}

/-- The standing entry assumptions remain valid with a larger fourth moment constant. -/
theorem IidEntries.mono_const {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C C' : ℝ} (H : IidEntries P n p Z C)
    (h : C ≤ C') : IidEntries P n p Z C' :=
  ⟨fun a b => ⟨(H.entry a b).meas, (H.entry a b).int4, (H.entry a b).mean, (H.entry a b).var,
    (H.entry a b).fourth.trans (by gcongr)⟩, H.indep, H.ident⟩

/-- Relabelling columns along an equality of dimensions preserves the entry assumptions. -/
theorem IidEntries.cast_cols {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C : ℝ} (e : q = p)
    (H : IidEntries P n p Z C) : IidEntries P n q (fun ω => (Z ω).submatrix id (Fin.cast e)) C := by
  subst e
  have h : (fun ω => (Z ω).submatrix id (Fin.cast rfl)) = Z := by
    funext ω; ext i j; rfl
  rw [h]; exact H

/-- The operator norm does not change under the renaming of the columns. -/
theorem norm_cast_cols (e : q = p) (M : Matrix (Fin n) (Fin p) ℝ) :
    ‖cx (M.submatrix id (Fin.cast e))‖ = ‖cx M‖ := by
  subst e
  have h : M.submatrix id (Fin.cast rfl) = M := by ext i j; rfl
  rw [h]

end Cast

/-! ### The sequence changed at the small `n` -/

section Glue
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]

/-- The number of columns: `p n` for `n ≥ n₀`, and `n` for `n < n₀`. -/
def gluP (p : ℕ → ℕ) (n₀ n : ℕ) : ℕ := if n₀ ≤ n then p n else n

/-- For `n ≥ n₀` the number of columns is `p n`. -/
theorem gluP_big {p : ℕ → ℕ} {n₀ n : ℕ} (h : n₀ ≤ n) : gluP p n₀ n = p n := ite_eq_left h

/-- For `n < n₀` the number of columns is `n`. -/
theorem gluP_small {p : ℕ → ℕ} {n₀ n : ℕ} (h : ¬ n₀ ≤ n) : gluP p n₀ n = n := ite_eq_right h

/-- `Z n` for `n ≥ n₀`, and an `n × n` matrix of independent signs `± n^{-1/2}` for `n < n₀`. -/
noncomputable def gluZ {p : ℕ → ℕ} (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n₀ n : ℕ)
    (ω : ExtΩ Ω (gluP p n₀) n) : Matrix (Fin n) (Fin (gluP p n₀ n)) ℝ :=
  if h : n₀ ≤ n then (Z n ω.1).submatrix id (Fin.cast (gluP_big h))
  else Matrix.of fun a b => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (ω.2 (a, b))

/-- `max (χ n) n^{-1/2}` for `n ≥ n₀`, and `n^{-1/2}` for `n < n₀`. -/
noncomputable def gluChi (χ : ℕ → ℝ) (n₀ n : ℕ) : ℝ :=
  if n₀ ≤ n then max (χ n) ((n : ℝ) ^ (-(1 / 2 : ℝ))) else (n : ℝ) ^ (-(1 / 2 : ℝ))

variable {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 cχ τ₀ : ℝ}

/-- Replacing small sizes by square sign matrices gives a model sequence with identity
weight and zero additive matrix, provided the entry and support assumptions hold eventually.
The constants become `min τ₀ (1/2)`, `max C4 1` and `min cχ (1/2)`. -/
theorem modelSeq_of_eventually (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹) (hc : 0 < cχ) {n₀ : ℕ}
    (h₀ : ∀ n, n₀ ≤ n → 1 ≤ n ∧ IidEntries (μ n) n (p n) (Z n) C4 ∧
      (∀ a b, ∀ᵐ ω ∂(μ n), |Z n ω a b| ≤ χ n) ∧ χ n ≤ (n : ℝ) ^ (-cχ)) :
    ModelSeq (extMu μ (gluP p n₀)) (gluP p n₀) (fun _ => 0) (fun _ => 1) (gluZ Z n₀)
      (gluChi χ n₀) (min τ₀ (1 / 2)) (max C4 1) (min cχ (1 / 2)) := by
  have t0 : 0 < min τ₀ (1 / 2) := lt_min hτ (by norm_num)
  have t1 : min τ₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have t2 : min τ₀ (1 / 2) ≤ τ₀ := min_le_left _ _
  have hT : 1 ≤ (min τ₀ (1 / 2))⁻¹ := (one_le_inv₀ t0).mpr (by linarith)
  have hTT : τ₀⁻¹ ≤ (min τ₀ (1 / 2))⁻¹ := inv_anti₀ t0 t2
  have c0 : 0 < min cχ (1 / 2) := lt_min hc (by norm_num)
  have hfst : ∀ n, MeasurePreserving Prod.fst (extMu μ (gluP p n₀) n) (μ n) := fun n =>
    measurePreserving_fst
  have hsnd : ∀ n, MeasurePreserving Prod.snd (extMu μ (gluP p n₀) n)
      (Measure.pi fun _ : Sx (gluP p n₀) n => WalkShapeCount.coin) := fun n =>
    measurePreserving_snd
  obtain ⟨hs1, -⟩ := sign_example (gluP p n₀)
  have hbig : ∀ n (hn : n₀ ≤ n), gluZ Z n₀ n = fun ω : ExtΩ Ω (gluP p n₀) n =>
      (Z n ω.1).submatrix id (Fin.cast (gluP_big hn)) := fun n hn => by
    funext ω; rw [gluZ, dite_eq_left hn]
  have hsmall : ∀ n, ¬ n₀ ≤ n → gluZ Z n₀ n = fun ω : ExtΩ Ω (gluP p n₀) n =>
      Matrix.of fun a b => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (ω.2 (a, b)) := fun n hn => by
    funext ω; rw [gluZ, dite_eq_right hn]
  have hχb : ∀ n, n₀ ≤ n → gluChi χ n₀ n = max (χ n) ((n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    fun n hn => ite_eq_left hn
  have hχs : ∀ n, ¬ n₀ ≤ n → gluChi χ n₀ n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n hn => ite_eq_right hn
  -- entry assumptions
  have hc1 : ∀ n, IidEntries (extMu μ (gluP p n₀) n) n (gluP p n₀ n) (gluZ Z n₀ n) (max C4 1) :=
    fun n => by
      by_cases hn : n₀ ≤ n
      · rw [hbig n hn]
        exact (((h₀ n hn).2.1.comp_mp (hfst n)).cast_cols (gluP_big hn)).mono_const
          (le_max_left _ _)
      · rw [hsmall n hn]
        exact ((hs1 n).comp_mp (hsnd n)).mono_const (le_max_right _ _)
  -- aspect ratio bounds
  have hasp : ∀ n : ℕ, min τ₀ (1 / 2) * n ≤ (gluP p n₀ n : ℝ) ∧
      (gluP p n₀ n : ℝ) ≤ (min τ₀ (1 / 2))⁻¹ * n := fun n => by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hn : n₀ ≤ n
    · rw [gluP_big hn]
      have hn1 : (0 : ℝ) < n := by exact_mod_cast (h₀ n hn).1
      obtain ⟨h1, h2⟩ := hy n (h₀ n hn).1
      rw [le_div_iff₀ hn1] at h1
      rw [div_le_iff₀ hn1] at h2
      exact ⟨(mul_le_mul_of_nonneg_right t2 hn0).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hTT hn0)⟩
    · rw [gluP_small hn]
      exact ⟨mul_le_of_le_one_left hn0 (by linarith), le_mul_of_one_le_left hn0 hT⟩
  -- support bounds
  have hrp : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(min cχ (1 / 2))) := fun n => by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (neg_ne_zero.mpr c0.ne')]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt h)
        (by linarith [min_le_right cχ (1 / 2 : ℝ)])
  have hlow : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ gluChi χ n₀ n := fun n => by
    by_cases hn : n₀ ≤ n
    · rw [hχb n hn]; exact le_max_right _ _
    · rw [hχs n hn]
  have hhigh : ∀ n : ℕ, gluChi χ n₀ n ≤ (n : ℝ) ^ (-(min cχ (1 / 2))) := fun n => by
    by_cases hn : n₀ ≤ n
    · rw [hχb n hn]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h₀ n hn).1
      exact max_le ((h₀ n hn).2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hn1
        (by linarith [min_le_left cχ (1 / 2 : ℝ)]))) (hrp n)
    · rw [hχs n hn]; exact hrp n
  have hsupp : SDom (extMu μ (gluP p n₀)) (U := fun _ => Unit)
      (fun n _ ω => maxE (gluZ Z n₀ n ω)) (fun n _ _ => gluChi χ n₀ n) := by
    intro ε hε D hD
    filter_upwards [eventually_ge_atTop n₀] with n hn u
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h₀ n hn).1
    have hχ0 : 0 ≤ gluChi χ n₀ n := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (hlow n)
    have h1 : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
    have hae0 : ∀ᵐ x ∂(μ n), ∀ a b, |Z n x a b| ≤ χ n :=
      ae_all_iff.mpr fun a => ae_all_iff.mpr ((h₀ n hn).2.2.1 a)
    have hae : ∀ᵐ ω ∂(extMu μ (gluP p n₀) n), ∀ a b, |Z n ω.1 a b| ≤ χ n :=
      (hfst n).quasiMeasurePreserving.ae hae0
    have hnull : (extMu μ (gluP p n₀) n)
        {ω | (n : ℝ) ^ ε * gluChi χ n₀ n < maxE (gluZ Z n₀ n ω)} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae)
      have hω' : (n : ℝ) ^ ε * gluChi χ n₀ n < maxE (gluZ Z n₀ n ω) := hω
      intro hall
      refine not_le.mpr hω' (maxE_le (mul_nonneg (zero_le_one.trans h1) hχ0) fun a b => ?_)
      have e : gluZ Z n₀ n ω a b = Z n ω.1 a (Fin.cast (gluP_big hn) b) :=
        congrFun (congrFun (congrFun (hbig n hn) ω) a) b
      rw [e]
      exact (hall a _).trans (((le_max_left _ _).trans (hχb n hn).ge).trans
        (le_mul_of_one_le_left hχ0 h1))
    have hr : (extMu μ (gluP p n₀) n).real
        {ω | (n : ℝ) ^ ε * gluChi χ n₀ n < maxE (gluZ Z n₀ n ω)} = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact hr.le.trans (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have e1 : ∀ m : ℕ, cx (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := fun m =>
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have e0 : ∀ m : ℕ, cx (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := fun m =>
    Matrix.map_zero _ Complex.ofReal_zero
  refine ⟨t0, by linarith, one_pos.trans_le (le_max_right _ _), fun _ => Matrix.transpose_zero,
    fun _ => Matrix.transpose_one, hc1, fun n hn => ?_, fun n => ?_, fun n => ?_,
    fun n => (hasp n).1, fun n => (hasp n).2, ⟨c0, hlow, hhigh, hsupp⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [e1, norm_one]; linarith
  · rw [e1]; exact matrix_identity_norm_le_one.trans hT
  · rw [e0, norm_zero]; linarith

/-! ### The sharp bound -/

/-- For bounded positive aspect ratio and eventual standing entry assumptions,
a polynomially decaying entry bound gives `‖Z‖² ≤ (1 + √(p/n))² + ε`
with high probability for every positive ε. -/
theorem norm_Z_general_sharp (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹)
    (H : ∀ᶠ n : ℕ in atTop, IidEntries (μ n) n (p n) (Z n) C4 ∧ ∀ a b, ∀ᵐ ω ∂(μ n), |Z n ω a b| ≤ χ n)
    (hc : 0 < cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ)) {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n =>
      {ω | ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + ε} := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (H.and hχ))
  have S := modelSeq_of_eventually (μ := μ) (Z := Z) (χ := χ) (C4 := C4) hτ hy hc (n₀ := n₀)
    fun n hn => ⟨(h₀ n hn).1, (h₀ n hn).2.1.1, (h₀ n hn).2.1.2, (h₀ n hn).2.2⟩
  intro D hD
  filter_upwards [norm_sq_whp S hε D hD, eventually_ge_atTop n₀] with n h hn
  have e : {ω : ExtΩ Ω (gluP p n₀) n | ‖cx (gluZ Z n₀ n ω)‖ ^ 2 ≤
      (1 + √((gluP p n₀ n : ℝ) / n)) ^ 2 + ε}ᶜ =
      {ω : Ω n | ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤
        (1 + √((p n : ℝ) / n)) ^ 2 + ε}ᶜ ×ˢ Set.univ := by
    ext ω
    have e1 : ‖cx (gluZ Z n₀ n ω)‖ = ‖(Z n ω.1).map Complex.ofReal‖ := by
      rw [gluZ, dite_eq_left hn]; exact norm_cast_cols _ _
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, e1,
      gluP_big hn]
  have key : (μ n).real {ω : Ω n | ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤
      (1 + √((p n : ℝ) / n)) ^ 2 + ε}ᶜ =
      (extMu μ (gluP p n₀) n).real {ω : ExtΩ Ω (gluP p n₀) n | ‖cx (gluZ Z n₀ n ω)‖ ^ 2 ≤
        (1 + √((gluP p n₀ n : ℝ) / n)) ^ 2 + ε}ᶜ := by
    rw [e, measureReal_def, measureReal_def, extMu, Measure.prod_prod, measure_univ, mul_one]
  exact key.le.trans h

end Glue

end AnisotropicLocalLaws
