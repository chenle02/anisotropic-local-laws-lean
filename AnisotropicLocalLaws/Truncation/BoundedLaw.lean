import AnisotropicLocalLaws.BoundedSupport.ExteriorAndBulk
import AnisotropicLocalLaws.Truncation.Entries
import AnisotropicLocalLaws.Truncation.Transfer

/-! # Bounded-entry laws as properties of spectral domains

`SuppEv` records eventual entry moment and support bounds.
`BddLaw` states the local laws for every matrix with bounded entries on a domain.
`BddLaw.domLaw` extends this to eventual entry bounds by filling small sizes with signs.
`ModelDet.model_of_entries` combines deterministic bounds and bounded entries into a model.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Glue
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]

/-- Measurable entries satisfy the standing moment assumptions and deterministic
support bounds at sufficiently large sizes, with `n⁻¹ᐟ² ≤ χ ≤ n⁻ᶜ`. -/
structure SuppEv (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 c : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  c_pos : 0 < c
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  ev : ∀ᶠ n : ℕ in atTop, IidEntries (μ n) n (p n) (Z n) C4 ∧ (∀ ω a b, |Z n ω a b| ≤ χ n) ∧
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c)

/-- `Z` for `n ≥ n₀`, independent signs `± n^{-1/2}` for `n < n₀`. -/
noncomputable def glueZ {p : ℕ → ℕ} (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n₀ n : ℕ)
    (ω : ExtΩ Ω p n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  if n₀ ≤ n then Z n ω.1
  else Matrix.of fun a b => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (ω.2 (a, b))

/-- `χ` for `n ≥ n₀`, and `1` for `n < n₀`. -/
noncomputable def glueChi (χ : ℕ → ℝ) (n₀ n : ℕ) : ℝ := if n₀ ≤ n then χ n else 1

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 c : ℝ} [∀ n, IsProbabilityMeasure (μ n)]

/-- **`Entries` on the enlarged space**, from the truncation assumption for large `n`. The
constant is `max C₄ 1`. -/
theorem SuppEv.entries (H : SuppEv μ p Z χ C4 c) :
    ∃ n₀ : ℕ, Entries (extMu μ p) p (glueZ Z n₀) (glueChi χ n₀) (max C4 1) c ∧
      ∀ n, n₀ ≤ n → glueChi χ n₀ n ≤ (n : ℝ) ^ (-c) := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp (H.ev.and (eventually_ge_atTop 1))
  have hfst : ∀ n, MeasurePreserving Prod.fst (extMu μ p n) (μ n) := fun n =>
    measurePreserving_fst
  have hsnd : ∀ n, MeasurePreserving Prod.snd (extMu μ p n)
      (Measure.pi fun _ : Sx p n => WalkShapeCount.coin) := fun n => measurePreserving_snd
  have hsign : ∀ n (a : Fin n) (b : Fin (p n)), NormalizedEntry (extMu μ p n)
      (fun ω => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (ω.2 (a, b))) n (max C4 1) := fun n a b => by
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by have := a.2; omega)
    have h1 := (signE_C1 (C4 := max C4 1) hn (le_max_right _ _)).comp_mp
      (measurePreserving_eval (fun _ : Sx p n => WalkShapeCount.coin) (a, b))
    exact h1.comp_mp (hsnd n)
  have hbig : ∀ n, n₀ ≤ n → glueZ Z n₀ n = fun ω : ExtΩ Ω p n => Z n ω.1 := fun n hn => by
    funext ω; simp [glueZ, hn]
  have hsmall : ∀ n, ¬ n₀ ≤ n → glueZ Z n₀ n = fun ω : ExtΩ Ω p n => Matrix.of fun a b =>
      signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (ω.2 (a, b)) := fun n hn => by
    funext ω; simp [glueZ, hn]
  have hχb : ∀ n, n₀ ≤ n → glueChi χ n₀ n = χ n := fun n hn => by simp [glueChi, hn]
  have hχs : ∀ n, ¬ n₀ ≤ n → glueChi χ n₀ n = 1 := fun n hn => by simp [glueChi, hn]
  have hent : ∀ n a b, NormalizedEntry (extMu μ p n) (fun ω => glueZ Z n₀ n ω a b) n (max C4 1) ∧
      ∀ ω, |glueZ Z n₀ n ω a b| ≤ glueChi χ n₀ n := fun n a b => by
    by_cases hn : n₀ ≤ n
    · rw [hbig n hn, hχb n hn]
      have h1 := ((h₀ n hn).1.1.entry a b).comp_mp (hfst n)
      exact ⟨⟨h1.meas, h1.int4, h1.mean, h1.var, h1.fourth.trans
        (by gcongr; exact le_max_left _ _)⟩, fun ω => (h₀ n hn).1.2.1 ω.1 a b⟩
    · rw [hsmall n hn, hχs n hn]
      refine ⟨hsign n a b, fun ω => ?_⟩
      have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2) : ℝ)
      simp only [Matrix.of_apply, signE]
      split_ifs
      · rw [abs_of_nonneg h0]; exact half_le_one n
      · rw [abs_neg, abs_of_nonneg h0]; exact half_le_one n
  refine ⟨n₀, ⟨H.C4_nonneg.trans (le_max_left _ _), fun n a b => (hent n a b).1.meas,
    fun n a b => (hent n a b).1.law (hent n a b).2, fun n => ?_, fun n => ?_, fun n => ?_,
    H.c_pos⟩, fun n hn => ?_⟩
  · by_cases hn : n₀ ≤ n
    · rw [hbig n hn]
      exact indep_comp_mp (f := fun (q : Sx p n) ω => Z n ω q.1 q.2)
        (fun q => H.meas n q.1 q.2) (h₀ n hn).1.1.indep (hfst n)
    · rw [hsmall n hn]
      exact indep_comp_mp (g := Prod.snd)
        (f := fun (q : Sx p n) (b : Sx p n → Bool) => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (b q))
        (fun q => (measurable_from_top (f := signE _)).comp (measurable_pi_apply q))
        (iIndepFun_pi (X := fun _ : Sx p n => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)))
          fun _ => (measurable_from_top (f := signE _)).aemeasurable) (hsnd n)
  · by_cases hn : n₀ ≤ n
    · rw [hχb n hn]; exact (h₀ n hn).1.2.2.1
    · rw [hχs n hn]; exact half_le_one n
  · by_cases hn : n₀ ≤ n
    · rw [hχb n hn]
      exact (h₀ n hn).1.2.2.2.trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (h₀ n hn).2) (by linarith [H.c_pos]))
    · exact (hχs n hn).le
  · rw [hχb n hn]; exact (h₀ n hn).1.2.2.2

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- **Back to the original space**: `F(glueZ) ≺ ζ(glueChi)` gives `F(Z) ≺ ζ(χ)`. -/
theorem SDom.of_glue {U : ℕ → Type*} (F : ∀ n, U n → Matrix (Fin n) (Fin (p n)) ℝ → ℝ)
    (ζ : ∀ n, U n → ℝ → ℝ) {n₀ : ℕ}
    (h : SDom (extMu μ p) (fun n u ω => F n u (glueZ Z n₀ n ω))
      (fun n u _ => ζ n u (glueChi χ n₀ n))) :
    SDom μ (fun n u ω => F n u (Z n ω)) (fun n u _ => ζ n u (χ n)) := by
  intro ε' hε' D hD
  filter_upwards [h ε' hε' D hD, eventually_ge_atTop n₀] with n hn h0 u
  refine le_trans (le_of_eq ?_) (hn u)
  have e : {ω : ExtΩ Ω p n | (n : ℝ) ^ ε' * ζ n u (glueChi χ n₀ n) <
      F n u (glueZ Z n₀ n ω)} = {ω : Ω n | (n : ℝ) ^ ε' * ζ n u (χ n) <
        F n u (Z n ω)} ×ˢ Set.univ := by
    ext ω; simp [glueChi, glueZ, h0]
  rw [e, measureReal_def, measureReal_def, extMu, Measure.prod_prod, measure_univ, mul_one]

end Glue

/-! ### The law for bounded support, as a property of the domain -/

section Law
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- Every matrix satisfying the entry moment and support assumptions, with support
decaying by a positive power of n, has the local laws on S with separation function g. -/
def BddLaw (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (g : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (C4 c : ℝ), Entries μ p Z χ C4 c →
    (∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) → DomLaw μ p B A Z χ g N S

/-- **The laws under the truncation assumption for large `n`.** -/
theorem BddLaw.domLaw (L : BddLaw.{u} p B A g N S) {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 c : ℝ}
    (H : SuppEv μ p Z χ C4 c) : DomLaw μ p B A Z χ g N S := by
  obtain ⟨n₀, E, hχ⟩ := H.entries
  obtain ⟨h1, h2, h3⟩ := L _ (extMu μ p) (glueZ Z n₀) (glueChi χ n₀) _ c E
    (eventually_atTop.mpr ⟨n₀, hχ⟩)
  refine ⟨?_, ?_, ?_⟩
  · exact SDom.of_glue (U := DomLab N S)
      (fun n u M => ‖mn (B n) (A n) u.1 M - mdet (B n) (A n) u.1‖)
      (fun n u t => PhiT (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im)
          (fun n u => t + PsiT (fun n (u : DomLab N S n) => u.1)
            (fun n u => (mdet (B n) (A n) u.1).im) n u) (fun _ => t) n u ^ 2 /
        (g n u.1 + PhiT (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im)
          (fun n u => t + PsiT (fun n (u : DomLab N S n) => u.1)
            (fun n u => (mdet (B n) (A n) u.1).im) n u) (fun _ => t) n u)) h1
  · exact SDom.of_glue (U := DomLab N S)
      (fun n u M => ‖mn (B n) (A n) u.1 M - mdet (B n) (A n) u.1‖)
      (fun n u t => t ^ 2 / (g n u.1 + t) + ((n : ℝ) * u.1.im)⁻¹) h2
  · exact SDom.of_glue (U := fun n => DomLab N S n × (Ix p n → ℝ) × (Ix p n → ℝ))
      (fun n u M => ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (Jmat (B n) (A n) u.1.1 M -
        Pimat (B n) (A n) u.1.1 (mdet (B n) (A n) u.1.1)).mulVec (fun a => (u.2.2 a : ℂ))‖)
      (fun n u t => (t + PsiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u.1) *
          (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2))) h3

end Law

/-! ### `Model` for a matrix of bounded support -/

section Apriori
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {χ : ℕ → ℝ} {C4 cχ K : ℝ}

omit [∀ n, MeasurableSpace (Ω n)] in
/-- The trivial bound `‖J - Π‖ ≤ KJ K · n` on `η ≥ 1/n`, `‖Z‖ ≤ K`. -/
theorem ModelDet.norm_JmP_le (D : ModelDet p B A z K) {n : ℕ} (u : U n) (ω : Ω n)
    (hη : (n : ℝ)⁻¹ ≤ (z n u).im) (hZ : ‖cx (Z n ω)‖ ≤ K) :
    ‖JmP B A z Z n u ω‖ ≤ KJ K * n := by
  have hK : 1 ≤ K := D.one_le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast D.pos n u
  have hzp := D.im_z n u
  have hJ := norm_J_le (D.symm_B n) (D.symm_A n) hzp (Z n ω)
  have hD := norm_D0_le (p := Fin (p n)) (A n)
  have hW := norm_W_sq_le (A n) (Z n ω)
  have hA := D.norm_A n
  have hi : (z n u).im⁻¹ ≤ n := by
    have := inv_anti₀ (inv_pos.mpr (by linarith : (0 : ℝ) < n)) hη
    rwa [inv_inv] at this
  have h1 : ‖(A n).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have h2 : ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have hW1 : ‖Wmat (A n) (Z n ω)‖ ^ 2 ≤ 1 + (1 + K ^ 2) * K ^ 2 := by
    refine hW.trans ?_
    have := mul_le_mul (add_le_add_right h1 1) h2 (sq_nonneg _) (by positivity)
    linarith
  have hW' : ‖Wmat (A n) (Z n ω)‖ ^ 2 / (z n u).im ≤ (1 + (1 + K ^ 2) * K ^ 2) * n := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hW1 hi (inv_nonneg.mpr hzp.le) (by positivity)
  obtain ⟨_, _⟩ := D.nonempty u
  have hPi := (D.detBounds n u).norm_Pi
  have h3 : 2 * K ^ 3 ≤ 40 * K ^ 11 := by
    have : K ^ 3 ≤ K ^ 11 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [pow_pos (zero_lt_one.trans_le hK) 3]
  have h4 : (1 + K) + 40 * K ^ 11 ≤ ((1 + K) + 40 * K ^ 11) * n :=
    le_mul_of_one_le_right (by positivity) hn
  have h5 : ‖(D0 (A n) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ 1 + K := hD.trans (by linarith)
  unfold JmP KJ
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ (1 + K) + (1 + (1 + K ^ 2) * K ^ 2) * n + 40 * K ^ 11 := by linarith
    _ ≤ ((1 + K) + (1 + (1 + K ^ 2) * K ^ 2) + 40 * K ^ 11) * n := by linarith

/-- Deterministic bounds and entry moment and support assumptions give a model
with error bound `KJ (K + 5) * n` on a domain of height at least 1/n. -/
theorem ModelDet.model_of_entries (D : ModelDet p B A z K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ)) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    Model μ p B A Z z (fun n _ => KJ (K + 5) * n) (K + 5) := by
  have hK := D.one_le
  have D' := D.mono (K' := K + 5) (by linarith)
  have hKJ : 0 ≤ KJ (K + 5) := by unfold KJ; positivity
  have hnorm : WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K + 5} := by
    refine iid_norm_whp (C4' := C4) (φ := cχ) E.c_pos (by linarith) (two_sqrt_lt hK) D.aspect ?_
    filter_upwards [hχ] with n h
    have he : ∀ a b, NormalizedEntry (μ n) (fun ω => Z n ω a b) n C4 := fun a b => by
      have L := E.law n a b
      refine ⟨E.meas n a b, ?_, L.mean, L.var, L.fourth⟩
      refine Integrable.of_bound ((E.meas n a b).pow_const 4).aestronglyMeasurable (χ n ^ 4)
        (Eventually.of_forall fun ω => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (L.bdd ω) 4
    exact ⟨he, E.indep n, fun a b => Eventually.of_forall fun ω => ((E.law n a b).bdd ω).trans h⟩
  refine ⟨D'.one_le, D'.pos, D'.symm_B, D'.symm_A, D'.aspect, D'.aspect_low, D'.norm_A, D'.norm_B,
    D'.im_z, D'.norm_z, fun n _ => mul_nonneg hKJ (Nat.cast_nonneg n), D'.norm_M, D'.norm_R,
    hnorm, ?_⟩
  refine odom_of_ball (ζ := fun n _ => KJ (K + 5) * n) ?_
  refine SDom.of_whp hnorm (fun n _ _ => mul_nonneg hKJ (Nat.cast_nonneg n)) fun n v ω hω => ?_
  have hZ : ‖cx (Z n ω)‖ ≤ K + 5 := hω
  have hf := norm_form_le v.2.1.2 v.2.2.2 (JmP B A z Z n v.1 ω)
  change ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖ ≤ 1 * ‖JmP B A z Z n v.1 ω‖ at hf
  rw [one_mul] at hf
  exact hf.trans (D'.norm_JmP_le v.1 ω (hη n v.1) hZ)

end Apriori

end AnisotropicLocalLaws
