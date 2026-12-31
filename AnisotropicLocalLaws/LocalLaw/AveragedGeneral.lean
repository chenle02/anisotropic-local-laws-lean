import AnisotropicLocalLaws.Eigenvalues.FixedDistance
import AnisotropicLocalLaws.Truncation.AveragedTransfer

/-! # Averaged comparison on a spectral domain

`comparison_general_dom` combines a bounded-entry local law with Green function
comparison to control the averaged resolvent error by the comparison error scale.
Its hypotheses include a lower bound for Im m, bounded separation, and height at least 1/n.
Elementary estimates compare the error scales used in this bound.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Point
variable {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {im_m : ∀ n, U n → ℝ} {n : ℕ} {u : U n}

/-- `ϱ_φ² ≤ Im m + φ` for `nη ≥ 1`. -/
theorem rho2_le_of_eta (φ : ∀ n, U n → ℝ) (hn : 1 ≤ n) (hz : 0 < (z n u).im)
    (hη : (n : ℝ)⁻¹ ≤ (z n u).im) (h : 0 ≤ im_m n u + φ n u) :
    rho2 z im_m φ n u ≤ im_m n u + φ n u := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rho2 nrho
  rw [mul_div_assoc', div_le_iff₀ hz, mul_comm]
  exact mul_le_mul_of_nonneg_left hη h

/-- `ϱ_{cφ}² ≤ c ϱ_φ²` for `c ≥ 1`. -/
theorem rho2_const_mul_le (φ : ∀ n, U n → ℝ) {c : ℝ} (hc : 1 ≤ c) (hz : 0 < (z n u).im)
    (him : 0 ≤ im_m n u) :
    rho2 z im_m (fun n u => c * φ n u) n u ≤ c * rho2 z im_m φ n u := by
  unfold rho2 nrho
  calc (n : ℝ)⁻¹ * ((im_m n u + c * φ n u) / (z n u).im)
      ≤ (n : ℝ)⁻¹ * ((c * (im_m n u + φ n u)) / (z n u).im) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hz.le)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
        nlinarith
    _ = _ := by ring

/-- For `0 < x ≤ 1`, `x ≤ Φ`, and `0 ≤ g ≤ Cg`, one has `x²/(Cg + 1) ≤ Φ²/(g + Φ)`. -/
theorem sq_div_ge {x Φ g Cg : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hΦ : x ≤ Φ) (hg : 0 ≤ g)
    (hgC : g ≤ Cg) : x ^ 2 / (Cg + 1) ≤ Φ ^ 2 / (g + Φ) := by
  have hΦ0 : 0 < Φ := hx0.trans_le hΦ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : x ^ 2 ≤ Φ ^ 2 := pow_le_pow_left₀ hx0.le hΦ 2
  have h2 : x ^ 2 * g ≤ Φ ^ 2 * Cg := mul_le_mul h1 hgC hg (sq_nonneg _)
  have h3 : x ^ 2 ≤ Φ := (by nlinarith : x ^ 2 ≤ x).trans hΦ
  have h4 : x ^ 2 * Φ ≤ Φ * Φ := mul_le_mul_of_nonneg_right h3 hΦ0.le
  nlinarith

/-- `0 ≤ a²/(g + a) ≤ a`. -/
theorem sq_div_le {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) : a ^ 2 / (g + a) ≤ a := by
  rcases ha.eq_or_lt with rfl | h
  · simp
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg ha hg]

end Point

section Main
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 c K cm Cg : ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- A bounded-entry local law and Green function comparison on S imply domination
of the averaged error by `compErr`, under the stated height and deterministic bounds. -/
theorem comparison_general_dom (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (H : SuppEv μ p Z χ C4 c) (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hg0 : ∀ n (u : DomLab N S n), 0 ≤ g n u.1) (hCg : 0 ≤ Cg)
    (hgC : ∀ n (u : DomLab N S n), g n u.1 ≤ Cg)
    (hcm : 0 < cm) (him : ∀ n (u : DomLab N S n), cm * u.1.im ≤ (mdet (B n) (A n) u.1).im)
    (L : BddLaw.{0} p B A g N S) (G : GreenComparison.{u} p B A N S) :
    ODom μ (fun n (u : DomLab N S n) ω => mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => g n u.1) (max 1 (2 * √C4)) n u) := by
  obtain ⟨μ', _, Zm, Hm, hmom⟩ := partner_matrix H
  set Cm : ℝ := max 1 (2 * √C4)
  have hCm : 1 ≤ Cm := le_max_left _ _
  obtain ⟨hav, -, han⟩ := L.domLaw Hm
  have hK := D.one_le
  let z : ∀ n, DomLab N S n → ℂ := fun n u => u.1
  let imm : ∀ n, DomLab N S n → ℝ := fun n u => (mdet (B n) (A n) u.1).im
  let χm : ℕ → ℝ := fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))
  let cJ : ℝ := Cm / √cm + 1
  let J : ∀ n, DomLab N S n → ℝ := fun n u => cJ * PsiT z imm n u
  let φ : ∀ n, DomLab N S n → ℝ := fun n u => χm n + PsiT z imm n u
  let Φ : ∀ n, DomLab N S n → ℝ := fun n u => PhiT z imm φ χm n u
  let Kc : ∀ n, DomLab N S n → ℝ := fun n u => Φ n u ^ 2 / (g n u.1 + Φ n u)
  let R : ∀ n, DomLab N S n → ℝ := fun n u =>
    cJ ^ 2 * compErr z imm (fun n u => g n u.1) Cm n u
  have hz : ∀ n (u : DomLab N S n), 0 < u.1.im := D.im_z
  have hn1 : ∀ (n : ℕ) (_ : DomLab N S n), (1 : ℝ) ≤ n := fun n u => by exact_mod_cast D.pos n u
  have hn0 : ∀ (n : ℕ) (_ : DomLab N S n), (0 : ℝ) < n := fun n u => one_pos.trans_le (hn1 n u)
  have himm : ∀ n u, 0 ≤ imm n u := fun n u => (mul_pos hcm (hz n u)).le.trans (him n u)
  have himK : ∀ n u, imm n u ≤ K ^ 2 := fun n u => (Complex.im_le_norm _).trans (D.norm_m n u)
  have hinv : ∀ n (u : DomLab N S n), 0 ≤ ((n : ℝ) * u.1.im)⁻¹ := fun n u =>
    inv_nonneg.mpr (mul_nonneg (hn0 n u).le (hz n u).le)
  have hΨ0 : ∀ n u, 0 ≤ PsiT z imm n u := fun n u => PsiT_nonneg z imm n u (hz n u)
  have hcJ1 : 1 ≤ cJ := le_add_of_nonneg_left (by positivity)
  have hcJ : 0 < cJ := by linarith
  have hJ0 : ∀ n u, 0 ≤ J n u := fun n u => mul_nonneg hcJ.le (hΨ0 n u)
  have hx0 : ∀ (n : ℕ) (_ : DomLab N S n), 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n u =>
    Real.rpow_pos_of_pos (hn0 n u) _
  have hx1 : ∀ (n : ℕ) (_ : DomLab N S n), (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := fun n u =>
    Real.rpow_le_one_of_one_le_of_nonpos (hn1 n u) (by norm_num)
  have hχm : ∀ (n : ℕ) (_ : DomLab N S n), 0 ≤ χm n := fun n u =>
    mul_nonneg (by linarith) (hx0 n u).le
  have hχmC : ∀ (n : ℕ) (_ : DomLab N S n), χm n ≤ Cm := fun n u =>
    mul_le_of_le_one_right (by linarith) (hx1 n u)
  have hφ0 : ∀ n u, 0 ≤ φ n u := fun n u => add_nonneg (hχm n u) (hΨ0 n u)
  have hΨK : ∀ n u, PsiT z imm n u ≤ K + 1 := D.PsiT_le hη
  have hφK : ∀ n u, φ n u ≤ Cm + (K + 1) := fun n u => add_le_add (hχmC n u) (hΨK n u)
  -- the size of `Φ`
  have hrr0 : ∀ n u, 0 ≤ rr z imm φ n u := fun n u => Real.sqrt_nonneg _
  have hΦlow : ∀ (n : ℕ) u, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Φ n u := fun n u => by
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χm n + rr z imm φ n u :=
      (le_mul_of_one_le_left (hx0 n u).le hCm).trans (le_add_of_nonneg_right (hrr0 n u))
    exact h1.trans (le_mul_of_one_le_left ((hx0 n u).le.trans h1)
      (one_le_pow₀ (by linarith [hφ0 n u])))
  have hΦ0 : ∀ n u, 0 < Φ n u := fun n u => (hx0 n u).trans_le (hΦlow n u)
  let CΦ : ℝ := (1 + (Cm + (K + 1))) ^ 3 * (Cm + √(K ^ 2 + (Cm + (K + 1))))
  have hΦK : ∀ n u, Φ n u ≤ CΦ := fun n u => by
    have h1 : rr z imm φ n u ≤ √(K ^ 2 + (Cm + (K + 1))) :=
      Real.sqrt_le_sqrt ((rho2_le_of_eta φ (D.pos n u) (hz n u) (hη n u)
        (add_nonneg (himm n u) (hφ0 n u))).trans (add_le_add (himK n u) (hφK n u)))
    have h2 := hφ0 n u
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hφK n u]) 3)
      (add_le_add (hχmC n u) h1) (add_nonneg (hχm n u) (hrr0 n u)) (by positivity)
  have hKc0 : ∀ n u, 0 ≤ Kc n u := fun n u =>
    div_nonneg (sq_nonneg _) (add_nonneg (hg0 n u) (hΦ0 n u).le)
  have hKcle : ∀ n u, Kc n u ≤ CΦ := fun n u =>
    (sq_div_le (hΦ0 n u).le (hg0 n u)).trans (hΦK n u)
  have hρΨ : ∀ n u, 0 ≤ rho2 z imm (PsiT z imm) n u := fun n u =>
    mul_nonneg (inv_nonneg.mpr (hn0 n u).le)
      (div_nonneg (add_nonneg (himm n u) (hΨ0 n u)) (hz n u).le)
  have hcE : ∀ n u, compErr z imm (fun n u => g n u.1) Cm n u =
      rho2 z imm (PsiT z imm) n u + PsiT z imm n u ^ 2 + Kc n u := fun n u => rfl
  -- `ϱ_𝖩² + 𝖩² + 𝖪 ≤ cJ² compErr`
  have hrem : ∀ n u, rho2 z imm J n u + J n u ^ 2 + Kc n u ≤ R n u := fun n u => by
    have h1 : rho2 z imm J n u ≤ cJ * rho2 z imm (PsiT z imm) n u :=
      rho2_const_mul_le (PsiT z imm) hcJ1 (hz n u) (himm n u)
    have h2 : cJ ≤ cJ ^ 2 := by nlinarith
    have h3 : 1 ≤ cJ ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h2 (hρΨ n u)
    have h5 := le_mul_of_one_le_left (hKc0 n u) h3
    have h6 : J n u ^ 2 = cJ ^ 2 * PsiT z imm n u ^ 2 := mul_pow _ _ _
    show _ ≤ cJ ^ 2 * _
    rw [hcE, mul_add, mul_add, h6]
    linarith
  have hrem0 : ∀ n u, 0 ≤ rho2 z imm J n u + J n u ^ 2 + Kc n u := fun n u =>
    add_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr (hn0 n u).le)
      (div_nonneg (add_nonneg (himm n u) (hJ0 n u)) (hz n u).le)) (sq_nonneg _)) (hKc0 n u)
  have hKcR : ∀ n u, Kc n u ≤ R n u := fun n u => by
    refine le_trans (le_add_of_nonneg_left (add_nonneg ?_ (sq_nonneg _))) (hrem n u)
    exact mul_nonneg (inv_nonneg.mpr (hn0 n u).le)
      (div_nonneg (add_nonneg (himm n u) (hJ0 n u)) (hz n u).le)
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
  have hone : DDom (fun n u => J n u + Kc n u) (fun _ _ => 1) := fun ε hε => by
    filter_upwards [eventually_le_rpow (cJ * (K + 1) + CΦ) hε] with n h u
    rw [mul_one]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hΨK n u) hcJ.le) (hKcle n u)).trans h
  have hanJ : ODomMat μ' (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Zm n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u) :=
    SDom.mono_right han fun n v _ => mul_le_mul_of_nonneg_right (hΨlow n v.1)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcmp := G Ω μ Z _ μ' Zm χ C4 c Cm (1 / 4) H Hm hmom J Kc hJ0 hKc0 hone hanJ hav
  have hKlow : ∀ᶠ n : ℕ in atTop, ∀ u : DomLab N S n, (n : ℝ) ^ (-(2 : ℝ)) ≤ Kc n u := by
    filter_upwards [eventually_le_rpow (Cg + 1) one_pos] with n h u
    rw [Real.rpow_one] at h
    refine le_trans ?_ (sq_div_ge (hx0 n u) (hx1 n u) (hΦlow n u) (hg0 n u) (hgC n u))
    have e1 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hn0 n u).le]; norm_num [Real.rpow_neg_one]
    have e2 : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      rw [Real.rpow_neg (hn0 n u).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq, mul_inv]
    rw [e1, e2, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) h) (inv_nonneg.mpr (hn0 n u).le)
  have hbdd : ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) ω,
      ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖ ≤ (n : ℝ) ^ (2 : ℝ) := by
    filter_upwards [eventually_le_rpow (K + K ^ 2) one_pos, eventually_one_le_natCast]
      with n h1 hn u ω
    refine (D.norm_mn_sub_le hη n u _).trans ?_
    rw [Real.rpow_one] at h1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg K]
  have hfin : ODom μ (fun n (u : DomLab N S n) ω =>
      mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1) (fun n u _ => R n u) := by
    refine chi_free_of_comparison (Yc := fun n u _ => ((Kc n u : ℝ) : ℂ)) (C := 2) (by norm_num)
      hKc0 hKcR hKlow ?_ (fun k _ n u => integrable_const _)
      (fun k _ n u => D.integrable_mn hη H.meas k n u) ?_ (fun k hk => ?_)
    · filter_upwards [eventually_le_rpow CΦ (show (0 : ℝ) < 2 by norm_num)] with n h u _
      rw [Complex.norm_real, Real.norm_of_nonneg (hKc0 n u)]
      exact (hKcle n u).trans h
    · refine SDom.of_le (fun n u _ => hKc0 n u) fun n u _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hKc0 n u)]
    · have hmo := moments_of_sdom (μ := μ') (C := 2) (by norm_num) hKc0 hKlow hbdd
        (fun k _ n u => D.integrable_mn hη Hm.meas k n u) hav k hk
      intro ε hε
      filter_upwards [hcmp k hk (ε / 2) (by linarith), hmo (ε / 2) (by linarith),
        eventually_one_le_natCast] with n h1 h2 hn u
      have hx : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn (by linarith)
      have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have hc : ∫ _ω, ‖((Kc n u : ℝ) : ℂ)‖ ^ (2 * k) ∂(μ n) = Kc n u ^ (2 * k) := by
        rw [integral_const, probReal_univ, one_smul, Complex.norm_real,
          Real.norm_of_nonneg (hKc0 n u)]
      have h3 : (rho2 z imm J n u + J n u ^ 2 + Kc n u) ^ (2 * k) ≤
          (n : ℝ) ^ (ε / 2) * R n u ^ (2 * k) :=
        (pow_le_pow_left₀ (hrem0 n u) (hrem n u) _).trans
          (le_mul_of_one_le_left (pow_nonneg ((hrem0 n u).trans (hrem n u)) _) hx)
      have h1' := h1 u
      have h2' := h2 u
      rw [hc, e]
      refine h1'.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [mul_add]
      exact add_le_add h2' h3
  refine SDom.of_const_mul (cJ ^ 2) (fun n u _ => ?_) hfin
  exact (add_nonneg (add_nonneg (hρΨ n u) (sq_nonneg _)) (hKc0 n u))

end Main

end AnisotropicLocalLaws
