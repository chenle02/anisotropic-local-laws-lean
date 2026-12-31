import AnisotropicLocalLaws.Truncation.PartnerMatrix
import AnisotropicLocalLaws.Truncation.TransferLaw

/-! # Transferring averaged local laws by Green function comparison

`GreenComparison` states the moment comparison property for matrices matching
four entry moments, in the form used by Yang.
`chi_free_bdd` gives averaged scale 1/(nη) for bounded entries.
`chi_free_transfer` gives that scale under entry tail control and deterministic domain bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- For matrices satisfying bounded entry assumptions and eventually matching four
moments, anisotropic and averaged control of one matrix bounds the even averaged
error moments of the other, uniformly over the domain, with the stated residual scale. -/
def GreenComparison (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Ω' : ℕ → Type) [∀ n, MeasurableSpace (Ω' n)] (μ' : ∀ n, Measure (Ω' n))
    [∀ n, IsProbabilityMeasure (μ' n)] (Zm : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (C4 c Cm c' : ℝ),
    SuppEv μ p Z χ C4 c →
    SuppEv μ' p Zm (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) C4 c' →
    (∀ᶠ n : ℕ in atTop, ∀ a b, ∀ k ∈ Finset.Icc 1 4,
      ∫ ω, Zm n ω a b ^ k ∂(μ' n) = ∫ ω, Z n ω a b ^ k ∂(μ n)) →
    ∀ J K : ∀ n, DomLab N S n → ℝ, (∀ n u, 0 ≤ J n u) → (∀ n u, 0 ≤ K n u) →
    DDom (fun n u => J n u + K n u) (fun _ _ => 1) →
    ODomMat μ' (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Zm n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u) →
    SDom μ' (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => K n u) →
    ∀ k : ℕ, 1 ≤ k →
      DDom (fun n (u : DomLab N S n) =>
          ∫ ω, ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k) ∂(μ n))
        (fun n u =>
          ∫ ω, ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k) ∂(μ' n) +
            (rho2 (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im) J n u +
              J n u ^ 2 + K n u) ^ (2 * k))

/-- `m_n` is a measurable function of the entries. -/
theorem measurable_mn {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {w : ℂ} (hB : Bᵀ = B) (hA : Aᵀ = A) (hw : 0 < w.im)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ a b, Measurable fun ω => Z ω a b) :
    Measurable fun ω => mn B A w (Z ω) := by
  have hc : Continuous fun M : Fin n → Fin p → ℝ => mn B A w (Matrix.of M) := by
    have hJ : Continuous fun M : Matrix (Fin n) (Fin p) ℝ => Jmat B A w M :=
      (J_contDiff_matrix hB hA hw).continuous
    unfold mn
    refine continuous_const.mul (Continuous.matrix_trace ?_)
    exact Continuous.matrix_submatrix hJ _ _
  exact hc.measurable.comp (measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => hZ a b)

section Main
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 c cχ K τ cm : ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `|m_n - m| ≤ K n + K²` for `η ≥ 1/n`. -/
theorem ModelDet.norm_mn_sub_le (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (n : ℕ) (u : DomLab N S n)
    (M : Matrix (Fin n) (Fin (p n)) ℝ) :
    ‖mn (B n) (A n) u.1 M - mdet (B n) (A n) u.1‖ ≤ K * n + K ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast D.pos n u
  have h1 := norm_mn_le (D.symm_B n) (D.symm_A n) (D.im_z n u) M
  simp only [Fintype.card_fin] at h1
  have hi : (u.1.im)⁻¹ ≤ n := by
    have := inv_anti₀ (inv_pos.mpr hn) (hη n u)
    rwa [inv_inv] at this
  have h2 : (n : ℝ)⁻¹ * ((p n : ℝ) * (u.1.im)⁻¹) ≤ K * n := by
    have h3 : (p n : ℝ) * (u.1.im)⁻¹ ≤ (K * n) * n :=
      mul_le_mul (D.aspect n) hi (inv_nonneg.mpr (D.im_z n u).le)
        (mul_nonneg (by linarith [D.one_le]) hn.le)
    calc (n : ℝ)⁻¹ * ((p n : ℝ) * (u.1.im)⁻¹) ≤ (n : ℝ)⁻¹ * ((K * n) * n) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hn.le)
      _ = K * n := by field_simp
  exact (norm_sub_le _ _).trans (add_le_add (h1.trans h2) (D.norm_m n u))

/-- Every even power of the absolute averaged error is integrable. -/
theorem ModelDet.integrable_mn (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hZ : ∀ n a b, Measurable fun ω => Z n ω a b) (k n : ℕ) (u : DomLab N S n) :
    Integrable (fun ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k)) (μ n) := by
  refine Integrable.of_bound ((((measurable_mn (D.symm_B n) (D.symm_A n) (D.im_z n u)
    (hZ n)).sub_const _).norm.pow_const _).aestronglyMeasurable) ((K * n + K ^ 2) ^ (2 * k))
    (Eventually.of_forall fun ω => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.norm_mn_sub_le hη n u _) _

/-- A bounded-entry local law and Green function comparison give averaged scale
`1/(nη)` under the deterministic, height, separation, and imaginary-part bounds. -/
theorem chi_free_bdd (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (H : SuppEv μ p Z χ C4 c) (hτ : 0 < τ)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hητ : ∀ n (u : DomLab N S n), u.1.im ≤ τ⁻¹) (hg : ∀ n (u : DomLab N S n), τ * u.1.im ≤ g n u.1)
    (hcm : 0 < cm) (him : ∀ n (u : DomLab N S n), cm * u.1.im ≤ (mdet (B n) (A n) u.1).im)
    (L : BddLaw.{0} p B A g N S) (G : GreenComparison.{u} p B A N S) :
    SDom μ (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) := by
  obtain ⟨μ', _, Zm, Hm, hmom⟩ := partner_matrix H
  set Cm : ℝ := max 1 (2 * √C4)
  have hCm : 1 ≤ Cm := le_max_left _ _
  obtain ⟨-, hav, han⟩ := L.domLaw Hm
  have hK := D.one_le
  let z : ∀ n, DomLab N S n → ℂ := fun n u => u.1
  let imm : ∀ n, DomLab N S n → ℝ := fun n u => (mdet (B n) (A n) u.1).im
  let χm : ℕ → ℝ := fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))
  let cJ : ℝ := Cm / √cm + 1
  let J : ∀ n, DomLab N S n → ℝ := fun n u => cJ * PsiT z imm n u
  let Kc : ∀ n, DomLab N S n → ℝ := fun n u =>
    χm n ^ 2 / (g n u.1 + χm n) + ((n : ℝ) * u.1.im)⁻¹
  have hz : ∀ n (u : DomLab N S n), 0 < u.1.im := D.im_z
  have hn0 : ∀ n (_ : DomLab N S n), (0 : ℝ) < n := fun n u => by exact_mod_cast D.pos n u
  have himm : ∀ n u, 0 ≤ imm n u := fun n u => (mul_pos hcm (hz n u)).le.trans (him n u)
  have hinv : ∀ n (u : DomLab N S n), 0 ≤ ((n : ℝ) * u.1.im)⁻¹ := fun n u =>
    inv_nonneg.mpr (mul_nonneg (hn0 n u).le (hz n u).le)
  have hinv1 : ∀ n (u : DomLab N S n), ((n : ℝ) * u.1.im)⁻¹ ≤ 1 := fun n u => by
    refine inv_le_one_of_one_le₀ ?_
    have := mul_le_mul_of_nonneg_left (hη n u) (hn0 n u).le
    rwa [mul_inv_cancel₀ (hn0 n u).ne'] at this
  have hΨ0 : ∀ n u, 0 ≤ PsiT z imm n u := fun n u =>
    add_nonneg (Real.sqrt_nonneg _) (hinv n u)
  have hcJ : 0 < cJ := by positivity
  have hJ0 : ∀ n u, 0 ≤ J n u := fun n u => mul_nonneg hcJ.le (hΨ0 n u)
  have hχm : ∀ n, 0 ≤ χm n := fun n =>
    mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hg0 : ∀ n (u : DomLab N S n), 0 < g n u.1 := fun n u =>
    (mul_pos hτ (hz n u)).trans_le (hg n u)
  have hKc0 : ∀ n u, 0 ≤ Kc n u := fun n u =>
    add_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (hg0 n u).le (hχm n))) (hinv n u)
  -- `Ψ ≥ √cm n^{-1/2}`
  have hΨlow : ∀ n u, χm n + PsiT z imm n u ≤ J n u := fun n u => by
    have h1 : √cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ PsiT z imm n u := by
      have e : √cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) = √((n : ℝ)⁻¹ * cm) := by
        rw [Real.rpow_neg (hn0 n u).le, ← Real.sqrt_eq_rpow, mul_comm,
          Real.sqrt_mul (inv_nonneg.mpr (hn0 n u).le), Real.sqrt_inv]
      rw [e]
      refine le_trans (Real.sqrt_le_sqrt ?_) (le_add_of_nonneg_right (hinv n u))
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hz n u)).mpr (him n u))
        (inv_nonneg.mpr (hn0 n u).le)
    have hs : 0 < √cm := Real.sqrt_pos.mpr hcm
    have h2 : χm n = Cm / √cm * (√cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      show Cm * _ = _
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Cm / √cm by positivity)
    show χm n + PsiT z imm n u ≤ (Cm / √cm + 1) * PsiT z imm n u
    rw [h2]; linarith
  have hΨK : ∀ n u, PsiT z imm n u ≤ K + 1 := D.PsiT_le hη
  have hJK : ∀ n u, J n u ≤ cJ * (K + 1) := fun n u => mul_le_mul_of_nonneg_left (hΨK n u) hcJ.le
  have hKcle : ∀ n u, Kc n u ≤ Cm + 1 := fun n u => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast D.pos n u
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have h2 : χm n ≤ Cm := mul_le_of_le_one_right (by linarith) h1
    have h3 : χm n ^ 2 / (g n u.1 + χm n) ≤ χm n := by
      rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (hg0 n u) (hχm n))]
      nlinarith [hχm n, mul_nonneg (hχm n) (hg0 n u).le]
    exact add_le_add (h3.trans h2) (hinv1 n u)
  have hone : DDom (fun n u => J n u + Kc n u) (fun _ _ => 1) := fun ε hε => by
    filter_upwards [eventually_le_rpow (cJ * (K + 1) + (Cm + 1)) hε] with n h u
    rw [mul_one]
    exact (add_le_add (hJK n u) (hKcle n u)).trans h
  have hanJ : ODomMat μ' (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Zm n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u) :=
    SDom.mono_right han fun n v _ => mul_le_mul_of_nonneg_right (hΨlow n v.1)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcmp := G Ω μ Z _ μ' Zm χ C4 c Cm (1 / 4) H Hm hmom J Kc hJ0 hKc0 hone hanJ hav
  have hKlow : ∀ᶠ n : ℕ in atTop, ∀ u : DomLab N S n, (n : ℝ) ^ (-(2 : ℝ)) ≤ Kc n u := by
    filter_upwards [inv_neta_ge z hz hητ] with n h u
    exact (h u).trans (le_add_of_nonneg_left
      (div_nonneg (sq_nonneg _) (add_nonneg (hg0 n u).le (hχm n))))
  have hbdd : ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) ω,
      ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖ ≤ (n : ℝ) ^ (2 : ℝ) := by
    filter_upwards [eventually_le_rpow (K + K ^ 2) one_pos, eventually_one_le_natCast]
      with n h1 hn u ω
    refine (D.norm_mn_sub_le hη n u _).trans ?_
    rw [Real.rpow_one] at h1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg K]
  have hY := chi_free_on_S (μ := μ)
    (Y := fun n (u : DomLab N S n) ω => mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1)
    (Yc := fun n u _ => ((Kc n u : ℝ) : ℂ)) z imm (fun n u => g n u.1) J (τ := τ) (Cm := Cm)
    (C := K ^ 2 + cJ * (K + 1)) (cJ := cJ) hτ (by linarith) hz hη hητ hg himm hJ0
    (fun n u => add_le_add ((Complex.im_le_norm _).trans (D.norm_m n u)) (hJK n u))
    (fun _ _ => le_rfl) ?_ (fun k _ n u => integrable_const _)
    (fun k _ n u => D.integrable_mn hη H.meas k n u) ?_ (fun k hk => ?_)
  · exact hY
  · filter_upwards [eventually_le_rpow (Cm + 1) (show (0 : ℝ) < 2 by norm_num)] with n h u _
    rw [Complex.norm_real, Real.norm_of_nonneg (hKc0 n u)]
    exact (hKcle n u).trans h
  · refine SDom.of_le (fun n u _ => hKc0 n u) fun n u _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hKc0 n u)]
  · have hmo := moments_of_sdom (μ := μ') (C := 2) (by norm_num) hKc0 hKlow hbdd
      (fun k _ n u => D.integrable_mn hη Hm.meas k n u) hav k hk
    intro ε hε
    filter_upwards [hcmp k hk (ε / 2) (by linarith), hmo (ε / 2) (by linarith),
      eventually_one_le_natCast] with n h1 h2 hn u
    have hx1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn (by linarith)
    have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hc : ∫ _ω, ‖((Kc n u : ℝ) : ℂ)‖ ^ (2 * k) ∂(μ n) = Kc n u ^ (2 * k) := by
      rw [integral_const, probReal_univ, one_smul, Complex.norm_real,
        Real.norm_of_nonneg (hKc0 n u)]
    have hR : 0 ≤ (rho2 z imm J n u + J n u ^ 2 + Kc n u) ^ (2 * k) :=
      (even_two_mul k).pow_nonneg _
    have h1' := h1 u
    have h2' := h2 u
    rw [hc, e]
    refine h1'.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_add]
    exact add_le_add h2' (le_mul_of_one_le_left hR hx1)

/-- Entry moments and tails, a bounded-entry local law, and Green function comparison
give averaged scale `1/(nη)` under the stated deterministic domain bounds. -/
theorem chi_free_transfer (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (C : EntryTailControl μ p Z χ cχ) (hC4 : 0 ≤ C4) (hτ : 0 < τ)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hητ : ∀ n (u : DomLab N S n), u.1.im ≤ τ⁻¹) (hg : ∀ n (u : DomLab N S n), τ * u.1.im ≤ g n u.1)
    (hcm : 0 < cm) (him : ∀ n (u : DomLab N S n), cm * u.1.im ≤ (mdet (B n) (A n) u.1).im)
    (L : BddLaw.{0} p B A g N S) (G : GreenComparison.{u} p B A N S) :
    SDom μ (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) := by
  have hK := D.one_le
  have hc := C.c_pos
  have h1 : 0 < cχ / 4 := by linarith
  have h2 : cχ / 4 < cχ / 2 := by linarith
  have htr := chi_free_bdd D (SuppEv.of_trunc H C hC4 h1 h2) hτ hη hητ hg hcm him L G
  refine chi_free_untrunc (z := fun n (u : DomLab N S n) => u.1) Z (truncZ μ Z χ (cχ / 4))
    (K := K + 5) (by linarith) D.symm_B D.symm_A (fun n => (D.norm_A n).trans (by linarith))
    D.im_z hη (fun n u => ((Complex.im_le_norm _).trans (D.norm_z n u)).trans (by linarith))
    (D.mono (K' := K + 5) (by linarith)).aspect (trunc_close H C h1 h2 D.aspect)
    (trunc_norm H C h1 h2 (by linarith) (two_sqrt_lt hK) D.aspect) ?_ htr
  have hm : SDom μ (fun n (u : DomLab N S n) (_ : Ω n) => ‖mdet (B n) (A n) u.1‖)
      (fun _ _ _ => K ^ 2) := SDom.of_le (fun _ _ _ => by positivity) fun n u _ => D.norm_m n u
  refine SDom.of_const_mul (1 + K ^ 2) (fun _ _ _ => by linarith)
    (((htr.add hm).mono_left fun n u ω => ?_).mono_right fun n u ω => ?_)
  · have := norm_add_le (mn (B n) (A n) u.1 (truncZ μ Z χ (cχ / 4) n ω) - mdet (B n) (A n) u.1)
      (mdet (B n) (A n) u.1)
    rwa [sub_add_cancel] at this
  · have hn : (0 : ℝ) < n := by exact_mod_cast D.pos n u
    have hi : ((n : ℝ) * u.1.im)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have := mul_le_mul_of_nonneg_left (hη n u) hn.le
      rwa [mul_inv_cancel₀ hn.ne'] at this
    show ((n : ℝ) * u.1.im)⁻¹ + K ^ 2 ≤ (1 + K ^ 2) * (K + 5)
    nlinarith [sq_nonneg K]

end Main

end AnisotropicLocalLaws
