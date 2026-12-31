import AnisotropicLocalLaws.Comparison.EntryLine
import AnisotropicLocalLaws.Comparison.UniformEntries

/-! # Moments of normalized diagonal imaginary parts

`cmpMom_s_dom` controls normalized diagonal imaginary parts from an anisotropic bound.
`cmpMom_moments` gives uniform even-moment bounds using polynomial deterministic bounds.
`cmpMom_moments_sup` takes the supremum over all matrix indices.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### Deterministic bounds -/

section Det
variable {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ} {K : ℝ}

/-- `Im J_aa ≤ 40K¹¹ Im m + |(J - Π)_aa|`, for any matrix `M`. -/
theorem cmpMom_im_le (D : ModelDet p B A z K) (n : ℕ) (u : U n) (M : Matrix (Fin n) (Fin (p n)) ℝ)
    (a : Ix p n) : (Jmat (B n) (A n) (z n u) M a a).im ≤
      40 * K ^ 11 * (mdet (B n) (A n) (z n u)).im + ‖(Jmat (B n) (A n) (z n u) M -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) a a‖ := by
  have := (D.nonempty u).1
  set P := Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))
  have h1 : (P a a).im ≤ 40 * K ^ 11 * (mdet (B n) (A n) (z n u)).im := by
    have h2 := norm_entry_le (matrixImaginaryPart P) a a
    rw [cmpLine_imPart_diag, Complex.norm_real, Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans (h2.trans (D.detBounds n u).im_Pi)
  have h3 := Complex.im_le_norm ((Jmat (B n) (A n) (z n u) M - P) a a)
  rw [Matrix.sub_apply, Complex.sub_im] at h3
  rw [Matrix.sub_apply]
  linarith

/-- `Im m ≥ η/(9K⁵)`. -/
theorem cmpMom_im_m_ge (D : ModelDet p B A z K) (n : ℕ) (u : U n) :
    (z n u).im ≤ 9 * K ^ 5 * (mdet (B n) (A n) (z n u)).im := by
  have := (D.nonempty u).1
  exact (D.detBounds n u).eta_le_im_h.trans (D.detBounds n u).im_h_le

/-- **`ϱ_𝖩² ≥ 1/(9K⁵ n)`** for `𝖩 ≥ 0`. -/
theorem cmpMom_rho2_ge (D : ModelDet p B A z K) {J : ∀ n, U n → ℝ} (hJ : ∀ n u, 0 ≤ J n u)
    (n : ℕ) (u : U n) : (9 * K ^ 5 * n)⁻¹ ≤
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n u := by
  have hK : 0 < K := zero_lt_one.trans_le D.one_le
  have hn : (0 : ℝ) < n := by exact_mod_cast D.pos n u
  have hz := D.im_z n u
  have h := cmpMom_im_m_ge D n u
  unfold rho2 nrho
  rw [mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn.le)
  rw [le_div_iff₀ hz, inv_mul_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hJ n u)) (by positivity))

/-- The constant of `cmpMom_norm_J_le`. -/
noncomputable def cJn (K : ℝ) : ℝ := 2 + K + (1 + K ^ 2) * K ^ 2

/-- `‖J‖ ≤ cJn K · n⁵` if the entries of the matrix are at most one and `η ≥ 1/n`. -/
theorem cmpMom_norm_J_le (D : ModelDet p B A z K) {n : ℕ} (u : U n) (hη : (n : ℝ)⁻¹ ≤ (z n u).im)
    {M : Matrix (Fin n) (Fin (p n)) ℝ} (hM : ∀ a b, |M a b| ≤ 1) :
    ‖Jmat (B n) (A n) (z n u) M‖ ≤ cJn K * (n : ℝ) ^ 5 := by
  have hK : 1 ≤ K := D.one_le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast D.pos n u
  have hzp := D.im_z n u
  have hJ := norm_J_le (D.symm_B n) (D.symm_A n) hzp M
  have hD := norm_D0_le (p := Fin (p n)) (A n)
  have hW := norm_W_sq_le (A n) M
  have hA := D.norm_A n
  have hi : (z n u).im⁻¹ ≤ n := by
    have := inv_anti₀ (inv_pos.mpr (by linarith : (0 : ℝ) < n)) hη
    rwa [inv_inv] at this
  have hZ : ‖M.map Complex.ofReal‖ ≤ K * (n : ℝ) ^ 2 := by
    refine (norm_le_card M hM).trans ?_
    rw [Fintype.card_fin, Fintype.card_fin]
    calc (n : ℝ) * p n ≤ n * (K * n) := mul_le_mul_of_nonneg_left (D.aspect n) (by linarith)
      _ = _ := by ring
  have h1 : ‖(A n).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have h2 : ‖M.map Complex.ofReal‖ ^ 2 ≤ (K * (n : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn
  have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn
  have hW1 : ‖Wmat (A n) M‖ ^ 2 ≤ (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 4 := by
    refine hW.trans ?_
    have := mul_le_mul (add_le_add_right h1 1) h2 (sq_nonneg _) (by positivity)
    nlinarith
  have hW' : ‖Wmat (A n) M‖ ^ 2 / (z n u).im ≤ (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 4 * n := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hW1 hi (inv_nonneg.mpr hzp.le) (by positivity)
  have h3 : ‖(D0 (A n) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ (1 + K) * (n : ℝ) ^ 5 :=
    (hD.trans (by linarith)).trans (le_mul_of_one_le_right (by linarith) hn5)
  unfold cJn
  calc _ ≤ _ := hJ
    _ ≤ (1 + K) * (n : ℝ) ^ 5 + (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 4 * n := add_le_add h3 hW'
    _ = _ := by ring

/-- `0 ≤ s_a`. -/
theorem cmpMom_s_nonneg (D : ModelDet p B A z K) (n : ℕ) (u : U n)
    (M : Matrix (Fin n) (Fin (p n)) ℝ) (a : Ix p n) :
    0 ≤ (Jmat (B n) (A n) (z n u) M a a).im / ((n : ℝ) * (z n u).im) :=
  div_nonneg (cmpLine_im_nonneg (D.symm_B n) (D.symm_A n) (D.im_z n u) M a)
    (mul_nonneg (Nat.cast_nonneg n) (D.im_z n u).le)

/-- `s_a ≤ cJn K · n⁵` if the entries of the matrix are at most one and `η ≥ 1/n`. -/
theorem cmpMom_s_le (D : ModelDet p B A z K) {n : ℕ} (u : U n) (hη : (n : ℝ)⁻¹ ≤ (z n u).im)
    {M : Matrix (Fin n) (Fin (p n)) ℝ} (hM : ∀ a b, |M a b| ≤ 1) (a : Ix p n) :
    (Jmat (B n) (A n) (z n u) M a a).im / ((n : ℝ) * (z n u).im) ≤ cJn K * (n : ℝ) ^ 5 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast D.pos n u
  have h1 : 1 ≤ (n : ℝ) * (z n u).im := by
    have := mul_le_mul_of_nonneg_left hη hn.le
    rwa [mul_inv_cancel₀ hn.ne'] at this
  refine (div_le_self (cmpLine_im_nonneg (D.symm_B n) (D.symm_A n) (D.im_z n u) M a) h1).trans ?_
  exact (Complex.im_le_norm _).trans ((norm_entry_le _ a a).trans
    (cmpMom_norm_J_le D u hη hM))

end Det

/-! ### Moment bounds -/

section Mom
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ} {K : ℝ}
  {Zm : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {J : ∀ n, U n → ℝ}

/-- **`s_a ≺ ϱ_𝖩²`**, uniformly in the point `u` and the label `a`, from `J - Π = O_≺(𝖩)`. -/
theorem cmpMom_s_dom (D : ModelDet p B A z K) (hJ0 : ∀ n u, 0 ≤ J n u)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zm n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => J n u)) :
    SDom μ (U := fun n => U n × Ix p n)
      (fun n v ω => (Jmat (B n) (A n) (z n v.1) (Zm n ω) v.2 v.2).im / ((n : ℝ) * (z n v.1).im))
      (fun n v _ => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1) := by
  have hK := D.one_le
  have hK11 : 1 ≤ 40 * K ^ 11 := by linarith [one_le_pow₀ (n := 11) hK]
  have him : ∀ n u, 0 ≤ (mdet (B n) (A n) (z n u)).im := fun n u => by
    have h1 := cmpMom_im_m_ge D n u
    have h2 := D.im_z n u
    have h3 : 0 < 9 * K ^ 5 := by positivity
    by_contra hc
    nlinarith [mul_neg_of_pos_of_neg h3 (not_le.mp hc)]
  have hc : ∀ (n : ℕ) u, 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := fun n u =>
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (D.im_z n u).le)
  have h1 := hJ.entry.comap (V := fun n => U n × Ix p n) fun n v => (v.1, v.2, v.2)
  have h2 : SDom μ (U := fun n => U n × Ix p n)
      (fun n v (_ : Ω n) => 40 * K ^ 11 * (mdet (B n) (A n) (z n v.1)).im)
      (fun n v _ => 40 * K ^ 11 * (mdet (B n) (A n) (z n v.1)).im) :=
    SDom.refl fun n v _ => mul_nonneg (by linarith) (him n v.1)
  have h3 := (h2.add h1).det_mul (fun n v => ((n : ℝ) * (z n v.1).im)⁻¹) fun n v => hc n v.1
  have e : ∀ n (v : U n × Ix p n), rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1 =
      ((n : ℝ) * (z n v.1).im)⁻¹ * ((mdet (B n) (A n) (z n v.1)).im + J n v.1) := fun n v => by
    rw [rho2, nrho, mul_inv, div_eq_mul_inv]; ring
  have hr : ∀ n (v : U n × Ix p n),
      0 ≤ rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1 := fun n v => by
    rw [e]; exact mul_nonneg (hc n v.1) (add_nonneg (him n v.1) (hJ0 n v.1))
  refine SDom.of_const_mul (40 * K ^ 11) (fun n v _ => hr n v)
    ((h3.mono_left fun n v ω => ?_).mono_right fun n v ω => ?_)
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (cmpMom_im_le D n v.1 _ v.2) (hc n v.1)
  · rw [e, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hc n v.1)
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (hJ0 n v.1) hK11)

/-- An anisotropic resolvent bound and bounded measurable entries give uniform even-moment
bounds for normalized diagonal imaginary parts at every positive moment order. -/
theorem cmpMom_moments (D : ModelDet p B A z K) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hm : ∀ n a b, Measurable fun ω => Zm n ω a b)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ ω a b, |Zm n ω a b| ≤ 1) (hJ0 : ∀ n u, 0 ≤ J n u)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zm n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => J n u))
    (k : ℕ) (hk : 1 ≤ k) :
    DDom (U := fun n => U n × Ix p n)
      (fun n v => ∫ ω, ((Jmat (B n) (A n) (z n v.1) (Zm n ω) v.2 v.2).im /
        ((n : ℝ) * (z n v.1).im)) ^ (2 * k) ∂(μ n))
      (fun n v => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1 ^ (2 * k)) := by
  have hK := D.one_le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hb
  -- the labels at sizes `n ≥ n₀`; for these the entries are bounded
  let V : ℕ → Type _ := fun n => {v : U n × Ix p n // n₀ ≤ n}
  let s : ∀ n, V n → Ω n → ℝ := fun n v ω =>
    (Jmat (B n) (A n) (z n v.1.1) (Zm n ω) v.1.2 v.1.2).im / ((n : ℝ) * (z n v.1.1).im)
  have hs0 : ∀ n (v : V n) ω, 0 ≤ s n v ω := fun n v ω => cmpMom_s_nonneg D n v.1.1 _ _
  have hsn : ∀ n (v : V n) ω, ‖((s n v ω : ℝ) : ℂ)‖ = s n v ω := fun n v ω => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hs0 n v ω)]
  have hsb : ∀ n (v : V n) ω, s n v ω ≤ cJn K * (n : ℝ) ^ 5 := fun n v ω =>
    cmpMom_s_le D v.1.1 (hη n v.1.1) (hn₀ n v.2 ω) v.1.2
  have hsm : ∀ n (v : V n), Measurable (s n v) := fun n v =>
    (Complex.measurable_im.comp (measurable_Jmat_entry (D.symm_B n) (D.symm_A n)
      (D.im_z n v.1.1) (hm n) v.1.2 v.1.2)).div_const _
  have hd : SDom μ s (fun n v _ =>
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1.1) :=
    (cmpMom_s_dom D hJ0 hJ).comap (V := V) fun n v => v.1
  have hlow : ∀ᶠ n : ℕ in atTop, ∀ v : V n, (n : ℝ) ^ (-(6 : ℝ)) ≤
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1.1 := by
    filter_upwards [eventually_le_rpow (9 * K ^ 5) (show (0 : ℝ) < 5 by norm_num),
      eventually_natCast_pos] with n h1 hn v
    refine le_trans ?_ (cmpMom_rho2_ge D hJ0 n v.1.1)
    rw [Real.rpow_neg hn.le]
    refine inv_anti₀ (by positivity) ?_
    calc 9 * K ^ 5 * n ≤ (n : ℝ) ^ (5 : ℝ) * n := mul_le_mul_of_nonneg_right h1 hn.le
      _ = (n : ℝ) ^ (6 : ℝ) := by rw [← Real.rpow_add_one hn.ne']; norm_num
  have hbd : ∀ᶠ n : ℕ in atTop, ∀ (v : V n) ω, ‖((s n v ω : ℝ) : ℂ)‖ ≤ (n : ℝ) ^ (6 : ℝ) := by
    filter_upwards [eventually_le_rpow (cJn K) one_pos, eventually_natCast_pos] with n h1 hn v ω
    rw [hsn]
    rw [Real.rpow_one] at h1
    refine (hsb n v ω).trans ?_
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc cJn K * (n : ℝ) ^ 5 ≤ n * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have h := moments_of_sdom (μ := μ) (Y := fun n (v : V n) ω => ((s n v ω : ℝ) : ℂ))
    (ψ := fun n v => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n v.1.1) (C := 6)
    (by norm_num) (fun n v => le_trans (by have := hK; positivity) (cmpMom_rho2_ge D hJ0 n v.1.1))
    hlow hbd (fun k _ n v => ?_) (by simpa only [ODom, hsn] using hd) k hk
  · intro ε hε
    filter_upwards [h ε hε, eventually_ge_atTop n₀] with n h1 hn v
    have h2 := h1 ⟨v, hn⟩
    simpa only [hsn] using h2
  · simp only [hsn]
    refine Integrable.of_bound ((hsm n v).pow_const _).aestronglyMeasurable
      ((cJn K * (n : ℝ) ^ 5) ^ (2 * k)) (Eventually.of_forall fun ω => ?_)
    rw [norm_pow, Real.norm_of_nonneg (hs0 n v ω)]
    exact pow_le_pow_left₀ (hs0 n v ω) (hsb n v ω) _

/-- The same even-moment bound holds for the supremum over the matrix indices. -/
theorem cmpMom_moments_sup (D : ModelDet p B A z K) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hm : ∀ n a b, Measurable fun ω => Zm n ω a b)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ ω a b, |Zm n ω a b| ≤ 1) (hJ0 : ∀ n u, 0 ≤ J n u)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zm n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => J n u))
    (k : ℕ) (hk : 1 ≤ k) :
    DDom (fun n u => ⨆ a : Ix p n, ∫ ω, ((Jmat (B n) (A n) (z n u) (Zm n ω) a a).im /
        ((n : ℝ) * (z n u).im)) ^ (2 * k) ∂(μ n))
      (fun n u => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) J n u ^ (2 * k)) := by
  intro ε hε
  filter_upwards [cmpMom_moments D hη hm hb hJ0 hJ k hk ε hε] with n h u
  exact Real.iSup_le (fun a => h (u, a))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) ((even_two_mul k).pow_nonneg _))

end Mom


section Cases
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {K C4 : ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- Bounded support entry assumptions and an anisotropic bound imply uniform control
of the supremum of the normalized diagonal moments. -/
theorem cmpMom_supp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Zm : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χm : ℕ → ℝ} {c : ℝ} {J : ∀ n, DomLab N S n → ℝ}
    (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (H : SuppEv μ p Zm χm C4 c)
    (hJ0 : ∀ n u, 0 ≤ J n u)
    (hJ : ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Zm n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u)) (k : ℕ) (hk : 1 ≤ k) :
    DDom (fun n (u : DomLab N S n) => ⨆ a : Ix p n,
        ∫ ω, ((Jmat (B n) (A n) u.1 (Zm n ω) a a).im / ((n : ℝ) * u.1.im)) ^ (2 * k) ∂(μ n))
      (fun n u => rho2 (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) J n u ^ (2 * k)) := by
  refine cmpMom_moments_sup D hη H.meas ?_ hJ0 hJ k hk
  filter_upwards [H.ev, eventually_one_le_natCast] with n h hn ω a b
  exact ((h.2.1 ω a b).trans h.2.2.2).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [H.c_pos]))

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {cχ : ℝ} {g : ℕ → ℂ → ℝ}

end Cases

end AnisotropicLocalLaws
