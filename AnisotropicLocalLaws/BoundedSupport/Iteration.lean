import AnisotropicLocalLaws.BoundedSupport.SelfImproving

/-! # Iterative improvement to local-law error scales

`phiSeq` iterates the control profile and `phiSeq_final` identifies its limiting error scale.
`Model.local_law_iter` improves polynomial anisotropic control to χ + PsiT.
`Model.local_law_strong` also gives two averaged error bounds using scalar stability.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Iter
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- Domination by every iterated profile implies domination by a limiting scale
when some iterate is within every positive power of `n` of that scale. -/
theorem SDom.of_iter {ξ ψ : ∀ n, U n → Ω n → ℝ} {Φs : ℕ → ∀ n, U n → Ω n → ℝ}
    (h : ∀ t, SDom μ ξ (Φs t))
    (hT : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ n : ℕ in atTop, ∀ u ω, Φs t n u ω ≤ (n : ℝ) ^ ε * ψ n u ω) :
    SDom μ ξ ψ := by
  intro ε hε D hD
  obtain ⟨t, ht⟩ := hT (ε / 2) (half_pos hε)
  filter_upwards [h t (ε / 2) (half_pos hε) D hD, ht, eventually_natCast_pos] with n h1 h2 h0 u
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (h1 u)
  have hω' : (n : ℝ) ^ ε * ψ n u ω < ξ n u ω := hω
  show (n : ℝ) ^ (ε / 2) * Φs t n u ω < ξ n u ω
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  calc (n : ℝ) ^ (ε / 2) * Φs t n u ω ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * ψ n u ω) :=
        mul_le_mul_of_nonneg_left (h2 u ω) (by positivity)
    _ = (n : ℝ) ^ ε * ψ n u ω := by rw [e, mul_assoc]
    _ < ξ n u ω := hω'

variable {p : ℕ → ℕ}

theorem rv_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (h : √(∑ a, x a ^ 2) = 0) : rv x = 0 := by
  have h2 : ∑ a, x a ^ 2 = 0 := by
    have := Real.sqrt_eq_zero'.mp h
    linarith [Finset.sum_nonneg fun a (_ : a ∈ (univ : Finset ι)) => sq_nonneg (x a)]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (x a)).mp h2
  ext a
  simp [rv, pow_eq_zero_iff (two_ne_zero) |>.mp (h3 a (mem_univ a))]

/-- Uniform bilinear bounds on the complex Euclidean unit ball imply domination
in the real-vector weak operator formulation. -/
theorem odom_of_ball {K : ∀ n, U n → Ω n → Matrix (Ix p n) (Ix p n) ℂ} {ζ : ∀ n, U n → ℝ}
    (h : SDom μ (fun n (v : Ux U p n) ω => ‖v.2.1.1 ⬝ᵥ (K n v.1 ω *ᵥ v.2.2.1)‖)
      (fun n v _ => ζ n v.1)) :
    ODomMat μ K (fun n u _ => ζ n u) := by
  have h1 := h.comp (U' := fun n => U n × (Ix p n → ℝ) × (Ix p n → ℝ))
    (fun n w => (w.1, toBall (√(∑ a, w.2.1 a ^ 2)) (rv w.2.1),
      toBall (√(∑ a, w.2.2 a ^ 2)) (rv w.2.2)))
  have h2 := h1.det_mul (fun n w => √(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))
    (fun n w => by positivity)
  refine (h2.mono_left fun n w ω => ?_).mono_right fun n w ω => le_of_eq (by ring)
  set nx := √(∑ a, w.2.1 a ^ 2)
  set ny := √(∑ a, w.2.2 a ^ 2)
  have hx0 : 0 ≤ nx := Real.sqrt_nonneg _
  have hy0 : 0 ≤ ny := Real.sqrt_nonneg _
  change ‖rv w.2.1 ⬝ᵥ (K n w.1 ω *ᵥ rv w.2.2)‖ ≤ _
  rcases hx0.lt_or_eq with hx | hx
  · rcases hy0.lt_or_eq with hy | hy
    · have ex := toBall_eq hx (w := rv w.2.1) (by
        rw [Standing.energy_rv, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)])
      have ey := toBall_eq hy (w := rv w.2.2) (by
        rw [Standing.energy_rv, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)])
      refine le_of_eq ?_
      conv_lhs => rw [← ex, ← ey]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx0,
        Real.norm_of_nonneg hy0]
      ring
    · rw [rv_eq_zero hy.symm, Matrix.mulVec_zero, dotProduct_zero, norm_zero]
      positivity
  · rw [rv_eq_zero hx.symm, zero_dotProduct, norm_zero]
    positivity

end Iter

section ModelPhi
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The same model with another control parameter `φ'`, given `J - Π = O_≺(φ')`. -/
theorem Model.withPhi (H : Model μ p B A Z z φ K) {φ' : ∀ n, U n → ℝ}
    (h0 : ∀ n u, 0 ≤ φ' n u)
    (hc : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ' n u)) :
    Model μ p B A Z z φ' K :=
  { H with phi_nonneg := h0, close := hc }

end ModelPhi

/-! ### Iterated control profiles -/

section Seq
variable {U : ℕ → Type*}

/-- The recursive profile starts at `n^(-c₁)` and applies `PhiT` at each iteration. -/
noncomputable def phiSeq (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (c₁ : ℝ) :
    ℕ → ∀ n, U n → ℝ
  | 0 => fun n _ => (n : ℝ) ^ (-c₁)
  | t + 1 => PhiT z im_m (phiSeq z im_m χ c₁ t) χ

/-- The control parameter `√(Im m/(n*η)) + 1/(n*η)`. -/
noncomputable def PsiT (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) + ((n : ℝ) * (z n u).im)⁻¹

theorem PsiT_nonneg (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (n : ℕ) (u : U n)
    (hη : 0 < (z n u).im) : 0 ≤ PsiT z im_m n u := by
  unfold PsiT
  have := Real.sqrt_nonneg ((n : ℝ)⁻¹ * (im_m n u / (z n u).im))
  have : 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := inv_nonneg.mpr (by positivity)
  linarith

/-- `Φ_φ` is nondecreasing in `φ`. -/
theorem PhiT_mono_phi (z : ∀ n, U n → ℂ) (im_m φ φ' : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ)
    (u : U n) (hη : 0 < (z n u).im) (hχ : 0 ≤ χ n) (h0 : 0 ≤ φ n u) (h : φ n u ≤ φ' n u) :
    PhiT z im_m φ χ n u ≤ PhiT z im_m φ' χ n u := by
  unfold PhiT rr rho2 nrho
  have hr : √((n : ℝ)⁻¹ * ((im_m n u + φ n u) / (z n u).im)) ≤
      √((n : ℝ)⁻¹ * ((im_m n u + φ' n u) / (z n u).im)) := by
    apply Real.sqrt_le_sqrt
    have : (im_m n u + φ n u) / (z n u).im ≤ (im_m n u + φ' n u) / (z n u).im :=
      div_le_div_of_nonneg_right (by linarith) hη.le
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (Nat.cast_nonneg n))
  have h3 : (1 + φ n u) ^ 3 ≤ (1 + φ' n u) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  exact mul_le_mul h3 (by linarith) (add_nonneg hχ (Real.sqrt_nonneg _))
    (pow_nonneg (by linarith) 3)

/-- **One step of the iteration:** for `0 ≤ φ ≤ 1`, `Φ_φ ≤ 8 (a + √(φ a))` with `a = χ + Ψ`
(`ϱ_φ ≤ Ψ + √(φΨ)`). -/
theorem PhiT_le_rec (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n)
    (hη : 0 < (z n u).im) (hn : 0 < (n : ℝ)) (hm : 0 ≤ im_m n u) (hχ : 0 ≤ χ n)
    (h0 : 0 ≤ φ n u) (h1 : φ n u ≤ 1) :
    PhiT z im_m φ χ n u ≤
      8 * ((χ n + PsiT z im_m n u) + √(φ n u * (χ n + PsiT z im_m n u))) := by
  have hr := rho_le_iter hη hn hm h0
  have hΨ := PsiT_nonneg z im_m n u hη
  have hs : √(φ n u * PsiT z im_m n u) ≤ √(φ n u * (χ n + PsiT z im_m n u)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) h0)
  have h8 : (1 + φ n u) ^ 3 ≤ 8 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + φ n u) (by linarith : 1 + φ n u ≤ 2) 3
    norm_num at this; linarith
  have hrr : rr z im_m φ n u ≤ PsiT z im_m n u + √(φ n u * PsiT z im_m n u) := by
    unfold rr rho2 nrho PsiT; exact hr
  have hrr0 : 0 ≤ χ n + rr z im_m φ n u := add_nonneg hχ (Real.sqrt_nonneg _)
  unfold PhiT
  calc (1 + φ n u) ^ 3 * (χ n + rr z im_m φ n u) ≤ 8 * (χ n + rr z im_m φ n u) :=
        mul_le_mul_of_nonneg_right h8 hrr0
    _ ≤ 8 * ((χ n + PsiT z im_m n u) + √(φ n u * (χ n + PsiT z im_m n u))) := by
        have : χ n + rr z im_m φ n u ≤
            (χ n + PsiT z im_m n u) + √(φ n u * (χ n + PsiT z im_m n u)) := by linarith
        linarith

variable (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (c₁ : ℝ)

theorem phiSeq_succ (t : ℕ) :
    phiSeq z im_m χ c₁ (t + 1) = PhiT z im_m (phiSeq z im_m χ c₁ t) χ := rfl

theorem phiSeq_nonneg (hχ : ∀ n, 0 ≤ χ n) : ∀ t n u, 0 ≤ phiSeq z im_m χ c₁ t n u
  | 0, n, _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  | t + 1, n, u => PhiT_nonneg z im_m _ χ n u (phiSeq_nonneg hχ t n u) (hχ n)

/-- **`φ_t ≤ n^{-min(c₁, c₂)}` uniformly in `t`**, if `Φ_1 ≤ n^{-c₂}`. -/
theorem phiSeq_small {c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : ∀ n u, 0 < (z n u).im)
    (hχ : ∀ n, 0 ≤ χ n)
    (hΦ1 : ∀ᶠ n : ℕ in atTop, ∀ u, PhiT z im_m (fun _ _ => 1) χ n u ≤ (n : ℝ) ^ (-c₂)) :
    ∀ᶠ n : ℕ in atTop, ∀ t u, phiSeq z im_m χ c₁ t n u ≤ (n : ℝ) ^ (-min c₁ c₂) := by
  filter_upwards [hΦ1, eventually_one_le_natCast] with n h hn t
  induction t with
  | zero =>
    intro u
    exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))
  | succ t ih =>
    intro u
    have h1 : phiSeq z im_m χ c₁ t n u ≤ 1 :=
      (ih u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by
        have := lt_min hc₁ hc₂; linarith))
    rw [phiSeq_succ]
    calc PhiT z im_m (phiSeq z im_m χ c₁ t) χ n u ≤ PhiT z im_m (fun _ _ => 1) χ n u :=
          PhiT_mono_phi z im_m _ _ χ n u (hη n u) (hχ n) (phiSeq_nonneg z im_m χ c₁ hχ t n u) h1
      _ ≤ (n : ℝ) ^ (-c₂) := h u
      _ ≤ (n : ℝ) ^ (-min c₁ c₂) :=
          Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right _ _))

/-- **`φ_t` is nonincreasing in `η`** when `Im m/η` is. -/
theorem phiSeq_mono (hη : ∀ n u, 0 < (z n u).im) (hχ : ∀ n, 0 ≤ χ n)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      im_m n w' / (z n w').im ≤ im_m n w / (z n w).im) :
    ∀ t n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      phiSeq z im_m χ c₁ t n w' ≤ phiSeq z im_m χ c₁ t n w
  | 0, _, _, _, _, _ => le_rfl
  | t + 1, n, w, w', hre, hle =>
    PhiT_mono z im_m _ χ n w w' (hη n w) hle (hmono n w w' hre hle)
      (phiSeq_mono hη hχ hmono t n w w' hre hle) (phiSeq_nonneg z im_m χ c₁ hχ t n w') (hχ n)
      (Nat.cast_nonneg n)

/-- **The end of the iteration:** for every `ε > 0` there is `t` with
`φ_t ≤ n^ε (χ + Ψ)` for large `n`, if `χ ≥ n^{-1/2}`. -/
theorem phiSeq_final {c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : ∀ n u, 0 < (z n u).im)
    (hm : ∀ n u, 0 ≤ im_m n u) (hχ : ∀ n, 0 ≤ χ n)
    (hlow : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n)
    (hΦ1 : ∀ᶠ n : ℕ in atTop, ∀ u, PhiT z im_m (fun _ _ => 1) χ n u ≤ (n : ℝ) ^ (-c₂)) :
    ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ n : ℕ in atTop, ∀ u,
      phiSeq z im_m χ c₁ t n u ≤ (n : ℝ) ^ ε * (χ n + PsiT z im_m n u) := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨t, ?_⟩
  filter_upwards [phiSeq_small z im_m χ c₁ hc₁ hc₂ hη hχ hΦ1,
    eventually_le_rpow 256 (half_pos hε), eventually_one_le_natCast] with n hsm h256 hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hle1 : ∀ s, phiSeq z im_m χ c₁ s n u ≤ 1 := fun s =>
    (hsm s u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by
      have := lt_min hc₁ hc₂; linarith))
  set a := χ n + PsiT z im_m n u
  have ha : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ a := by
    have := PsiT_nonneg z im_m n u (hη n u); linarith [hlow n]
  have hrec : ∀ s, phiSeq z im_m χ c₁ (s + 1) n u ≤ 8 * (a + √(phiSeq z im_m χ c₁ s n u * a)) :=
    fun s => PhiT_le_rec z im_m _ χ n u (hη n u) hn0 (hm n u) (hχ n)
      (phiSeq_nonneg z im_m χ c₁ hχ s n u) (hle1 s)
  have hit := iter_rpow (C := 8) (by norm_num) hn ha (fun s => phiSeq z im_m χ c₁ s n u)
    (hle1 0) hrec t
  have hpow : (1 / 2 : ℝ) ^ (t + 1) ≤ ε / 2 := by
    have : (1 / 2 : ℝ) ^ (t + 1) ≤ (1 / 2 : ℝ) ^ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t)
    linarith
  have h3 : (n : ℝ) ^ ((1 / 2 : ℝ) ^ (t + 1)) ≤ (n : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn hpow
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have ha0 : 0 ≤ a := le_trans (Real.rpow_nonneg hn0.le _) ha
  calc phiSeq z im_m χ c₁ t n u ≤ 4 * 8 ^ 2 * a * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (t + 1)) := hit
    _ ≤ (n : ℝ) ^ (ε / 2) * a * (n : ℝ) ^ (ε / 2) := by
        have : (4 : ℝ) * 8 ^ 2 = 256 := by norm_num
        rw [this]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h256 ha0) h3 (by positivity) (by positivity)
    _ = (n : ℝ) ^ ε * a := by rw [e]; ring

end Seq

/-! ### Deterministic averaged-error estimates -/

section LambdaDet

/-- `x ↦ x²/(g + x)` is nondecreasing on `x ≥ 0`. -/
theorem sq_div_mono {g x y : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 / (g + x) ≤ y ^ 2 / (g + y) := by
  rcases (add_nonneg hg hx).lt_or_eq with h | h
  · have hy : 0 < g + y := by linarith
    rw [div_le_div_iff₀ h hy]
    nlinarith [mul_nonneg hg (by linarith : (0 : ℝ) ≤ y - x), mul_nonneg hx (by linarith : (0 : ℝ) ≤ y - x),
      mul_nonneg (mul_nonneg hx hx) (by linarith : (0 : ℝ) ≤ y - x)]
  · have : x = 0 := by linarith
    subst this; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg _) (by linarith)

/-- `(Cx)²/(g + Cx) ≤ C² x²/(g + x)` for `C ≥ 1`. -/
theorem sq_div_scale {g x C : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) (hC : 1 ≤ C) :
    (C * x) ^ 2 / (g + C * x) ≤ C ^ 2 * (x ^ 2 / (g + x)) := by
  rcases (add_nonneg hg hx).lt_or_eq with h | h
  · have h2 : g + x ≤ g + C * x := by nlinarith
    rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) h h2) (sq_nonneg _)
  · have : x = 0 := by linarith
    subst this; simp

/-- `(a + b)²/(g + a + b) ≤ 2a²/(g + a) + 2b²/(g + b)`. -/
theorem sq_div_split {g a b : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 2 / (g + (a + b)) ≤ 2 * (a ^ 2 / (g + a)) + 2 * (b ^ 2 / (g + b)) := by
  have h1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hab : 0 ≤ g + (a + b) := by linarith
  calc (a + b) ^ 2 / (g + (a + b)) ≤ (2 * a ^ 2 + 2 * b ^ 2) / (g + (a + b)) :=
        div_le_div_of_nonneg_right h1 hab
    _ = 2 * (a ^ 2 / (g + (a + b))) + 2 * (b ^ 2 / (g + (a + b))) := by ring
    _ ≤ 2 * (a ^ 2 / (g + a)) + 2 * (b ^ 2 / (g + b)) := by
        have key : ∀ c : ℝ, 0 ≤ c → c ≤ a + b →
            c ^ 2 / (g + (a + b)) ≤ c ^ 2 / (g + c) := by
          intro c hc hcab
          rcases (add_nonneg hg hc).lt_or_eq with h | h
          · exact div_le_div_of_nonneg_left (sq_nonneg _) h (by linarith)
          · have : c = 0 := by linarith
            subst this; simp
        have k1 := key a ha (by linarith)
        have k2 := key b hb (by linarith)
        linarith

end LambdaDet

/-! ### Improvement of the local-law scale -/

section Step1
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {K : ℝ}

/-- `ϱ_φ² ≤ 1` for large `n` when `0 ≤ φ ≤ 1`, `η ≥ n^{-1+τ}` and `Im m ≤ C`. -/
theorem rho2_le_one_of (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) {τ Cm : ℝ} (hτ : 0 < τ)
    (hCm : 0 ≤ Cm) (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, im_m n u ≤ Cm) (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1 := by
  filter_upwards [hη, hφ, eventually_le_rpow (Cm + 1) hτ, eventually_one_le_natCast]
    with n hηn hφn hC hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hp : 0 < (n : ℝ) ^ (-1 + τ) := Real.rpow_pos_of_pos hn0 _
  have hzi : 0 < (z n u).im := lt_of_lt_of_le hp (hηn u)
  unfold rho2 nrho
  have h1 : im_m n u + φ n u ≤ Cm + 1 := by linarith [hm n u, hφn u]
  have e : (n : ℝ)⁻¹ / (n : ℝ) ^ (-1 + τ) = ((n : ℝ) ^ τ)⁻¹ := by
    rw [Real.rpow_add hn0, Real.rpow_neg_one, ← Real.rpow_neg hn0.le]
    field_simp
    rw [← Real.rpow_add hn0]; simp
  rcases le_or_gt (im_m n u + φ n u) 0 with h0 | h0
  · have : (im_m n u + φ n u) / (z n u).im ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hzi.le
    nlinarith [inv_nonneg.mpr hn0.le]
  calc (n : ℝ)⁻¹ * ((im_m n u + φ n u) / (z n u).im)
      ≤ (n : ℝ)⁻¹ * ((Cm + 1) / (n : ℝ) ^ (-1 + τ)) := by
        gcongr
        exact hηn u
    _ = (Cm + 1) * ((n : ℝ)⁻¹ / (n : ℝ) ^ (-1 + τ)) := by ring
    _ = (Cm + 1) / (n : ℝ) ^ τ := by rw [e]; ring
    _ ≤ 1 := by rw [div_le_one (Real.rpow_pos_of_pos hn0 _)]; exact hC

/-- Polynomially small anisotropic control improves to `χ + PsiT` under the stated
scalar stability, height, and bounded entry hypotheses. -/
theorem Model.local_law_iter {χ : ℕ → ℝ} {C4 cχ c₁ : ℝ}
    (H : Model μ p B A Z z (fun n _ => (n : ℝ) ^ (-c₁)) K) (E : Entries μ p Z χ C4 cχ)
    (hc₁ : 0 < c₁) (hs0 : ∀ᶠ n : ℕ in atTop, 2 * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {L : ∀ n, U n → Finset (U n)} {g : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g C0)
    (hC0 : 0 ≤ C0) (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n u, cm * (z n u).im ≤ (mdet (B n) (A n) (z n u)).im)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      (mdet (B n) (A n) (z n w')).im / (z n w').im ≤ (mdet (B n) (A n) (z n w)).im / (z n w).im) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u _ => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) := by
  set im_m : ∀ n, U n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  have S := H.standing (μ := μ)
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  have hc₂ : 0 < min c (τ / 2) - 4 * δ₀ := by linarith
  have hχ0 : ∀ n, 0 ≤ χ n := E.χ_nonneg
  have hm0 : ∀ n u, 0 ≤ im_m n u := fun n u => (S.im_m_pos n u).le
  -- `Φ_1 ≤ n^{-c₂}`
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨hχ0 n, h⟩
  have hone : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [eventually_one_le_natCast] with n hn u
    exact ⟨zero_le_one, Real.one_le_rpow hn hδ₀.le⟩
  have hΦ1 := Phi_le_of_domain z im_m (fun _ _ => 1) χ hδ₀ hCm hη
    (fun n u => ⟨hm0 n u, hm n u⟩) hχ' hone
  set φs := phiSeq z im_m χ c₁
  set c' := min c₁ (min c (τ / 2) - 4 * δ₀)
  have hc' : 0 < c' := lt_min hc₁ hc₂
  have hsmall := phiSeq_small z im_m χ c₁ hc₁ hc₂ H.im_z hχ0 hΦ1
  have hle1 : ∀ t, ∀ᶠ n : ℕ in atTop, ∀ u, φs t n u ≤ 1 := fun t => by
    filter_upwards [hsmall, eventually_one_le_natCast] with n h hn u
    exact (h t u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hModel : ∀ t, Model μ p B A Z z (φs t) K := by
    intro t
    induction t with
    | zero => exact H
    | succ t ih =>
      have hρ := rho2_le_one_of z im_m (φs t) hτ hCm hη hm (hle1 t)
      have hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φs t n u) * χ n ≤ (n : ℝ) ^ (-cχ) := by
        filter_upwards [hs0, hle1 t] with n h0 h1 u
        nlinarith [h1 u, hχ0 n]
      have hφs : ∀ᶠ n : ℕ in atTop, ∀ u, φs t n u ≤ (n : ℝ) ^ (-c') := by
        filter_upwards [hsmall] with n h u using h t u
      have hmo : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
          im_m n w' / (z n w').im ≤ im_m n w / (z n w).im ∧ φs t n w' ≤ φs t n w :=
        fun n w w' hre hle => ⟨hmono n w w' hre hle,
          phiSeq_mono z im_m χ c₁ H.im_z hχ0 hmono t n w w' hre hle⟩
      have r := ih.self_improving E hρ hs hη1 hδ₀ hδ hCm hη hm hχ hc' hφs hS hC0 hL hg hcm him hmo
      exact ih.withPhi (phiSeq_nonneg z im_m χ c₁ hχ0 (t + 1)) (odom_of_ball r.2.2)
  have hfin := phiSeq_final z im_m χ c₁ hc₁ hc₂ H.im_z hm0 hχ0 E.low hΦ1
  refine SDom.of_iter (Φs := fun t n w _ => φs t n w.1 *
      (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) (fun t => (hModel t).close) ?_
  intro ε hε
  obtain ⟨t, ht⟩ := hfin ε hε
  refine ⟨t, ?_⟩
  filter_upwards [ht] with n h w ω
  have hN : 0 ≤ √(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2) := by positivity
  calc φs t n w.1 * (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))
      ≤ (n : ℝ) ^ ε * (χ n + PsiT z im_m n w.1) * (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2)) :=
        mul_le_mul_of_nonneg_right (h w.1) hN
    _ = (n : ℝ) ^ ε * ((χ n + PsiT z im_m n w.1) *
          (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) := by ring

/-- Polynomially small anisotropic control improves to `χ + PsiT` and gives the
profile-based and explicit averaged bounds when `Im m` is controlled by the stability scale. -/
theorem Model.local_law_strong {χ : ℕ → ℝ} {C4 cχ c₁ : ℝ}
    (H : Model μ p B A Z z (fun n _ => (n : ℝ) ^ (-c₁)) K) (E : Entries μ p Z χ C4 cχ)
    (hc₁ : 0 < c₁) (hs0 : ∀ᶠ n : ℕ in atTop, 2 * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {L : ∀ n, U n → Finset (U n)} {g : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g C0)
    (hC0 : 0 ≤ C0) (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n u, cm * (z n u).im ≤ (mdet (B n) (A n) (z n u)).im)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      (mdet (B n) (A n) (z n w')).im / (z n w').im ≤ (mdet (B n) (A n) (z n w)).im / (z n w).im)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hmg : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cg * g n u) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ =>
          PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im)
              (fun n u => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) χ n u ^ 2 /
            (g n u + PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im)
              (fun n u => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) χ n u)) ∧
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) := by
  set im_m : ∀ n, U n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  have S := H.standing (μ := μ)
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  have hc₂ : 0 < min c (τ / 2) - 4 * δ₀ := by linarith
  have hχ0 : ∀ n, 0 ≤ χ n := E.χ_nonneg
  have hm0 : ∀ n u, 0 ≤ im_m n u := fun n u => (S.im_m_pos n u).le
  have hJ := H.local_law_iter E hc₁ hs0 hη1 hδ₀ hδ hCm hη hm hχ hS hC0 hL hg hcm him hmono
  set a : ∀ n, U n → ℝ := fun n u => χ n + PsiT z im_m n u
  have ha0 : ∀ n u, 0 ≤ a n u := fun n u => add_nonneg (hχ0 n) (PsiT_nonneg z im_m n u (H.im_z n u))
  -- The initial profile is polynomially small.
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨hχ0 n, h⟩
  have hone : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [eventually_one_le_natCast] with n hn u
    exact ⟨zero_le_one, Real.one_le_rpow hn hδ₀.le⟩
  have hΦ1 := Phi_le_of_domain z im_m (fun _ _ => 1) χ hδ₀ hCm hη
    (fun n u => ⟨hm0 n u, hm n u⟩) hχ' hone
  set c₂ := min c (τ / 2) - 4 * δ₀
  set c₃ := min c₂ τ / 2
  have hc₃ : 0 < c₃ := by have := lt_min hc₂ hτ; positivity
  -- `χ + Ψ ≤ n^{-c₃}`
  have hasmall : ∀ᶠ n : ℕ in atTop, ∀ u, a n u ≤ (n : ℝ) ^ (-c₃) := by
    filter_upwards [hΦ1, hη, eventually_le_rpow 2 hc₃, eventually_one_le_natCast]
      with n h1 hηn h2 hn u
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have hzi : 0 < (z n u).im := H.im_z n u
    -- `χ + √(Im m/(nη)) ≤ Φ_1`
    have hA : χ n + √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) ≤
        PhiT z im_m (fun _ _ => 1) χ n u := by
      unfold PhiT rr rho2 nrho
      have hs : √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) ≤
          √((n : ℝ)⁻¹ * ((im_m n u + 1) / (z n u).im)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hzi.le)
          (inv_nonneg.mpr hn0.le)
      have : 0 ≤ χ n + √((n : ℝ)⁻¹ * ((im_m n u + 1) / (z n u).im)) :=
        add_nonneg (hχ0 n) (Real.sqrt_nonneg _)
      show χ n + √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) ≤
        (1 + 1) ^ 3 * (χ n + √((n : ℝ)⁻¹ * ((im_m n u + 1) / (z n u).im)))
      nlinarith
    -- `1/(nη) ≤ n^{-τ}`
    have hB : ((n : ℝ) * (z n u).im)⁻¹ ≤ (n : ℝ) ^ (-τ) := by
      have e : (n : ℝ) * (n : ℝ) ^ (-1 + τ) = (n : ℝ) ^ τ := by
        rw [Real.rpow_add hn0, Real.rpow_neg_one]; field_simp
      rw [Real.rpow_neg hn0.le, ← e]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hηn u) hn0.le)
    have hC2 : (n : ℝ) ^ (-c₂) ≤ (n : ℝ) ^ (-min c₂ τ) :=
      Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))
    have hCτ : (n : ℝ) ^ (-τ) ≤ (n : ℝ) ^ (-min c₂ τ) :=
      Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right _ _))
    have e2 : (n : ℝ) ^ (-min c₂ τ) = (n : ℝ) ^ (-c₃) * ((n : ℝ) ^ c₃)⁻¹ := by
      rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; ring
    have hp : 0 < (n : ℝ) ^ c₃ := Real.rpow_pos_of_pos hn0 _
    have h3 : 2 * ((n : ℝ) ^ c₃)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; exact h2
    have hq : 0 ≤ (n : ℝ) ^ (-c₃) := (Real.rpow_pos_of_pos hn0 _).le
    show χ n + PsiT z im_m n u ≤ _
    unfold PsiT
    have h4 : χ n + PsiT z im_m n u ≤ 2 * (n : ℝ) ^ (-min c₂ τ) := by
      unfold PsiT; linarith [h1 u]
    unfold PsiT at h4
    calc χ n + (√((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) + ((n : ℝ) * (z n u).im)⁻¹)
        ≤ 2 * (n : ℝ) ^ (-min c₂ τ) := h4
      _ = (n : ℝ) ^ (-c₃) * (2 * ((n : ℝ) ^ c₃)⁻¹) := by rw [e2]; ring
      _ ≤ (n : ℝ) ^ (-c₃) * 1 := mul_le_mul_of_nonneg_left h3 hq
      _ = (n : ℝ) ^ (-c₃) := mul_one _
  have hale1 : ∀ᶠ n : ℕ in atTop, ∀ u, a n u ≤ 1 := by
    filter_upwards [hasmall, eventually_one_le_natCast] with n h hn u
    exact (h u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have H' := H.withPhi ha0 hJ
  have hρ := rho2_le_one_of z im_m a hτ hCm hη hm hale1
  have hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + a n u) * χ n ≤ (n : ℝ) ^ (-cχ) := by
    filter_upwards [hs0, hale1] with n h0 h1 u
    nlinarith [h1 u, hχ0 n]
  have hmo : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      im_m n w' / (z n w').im ≤ im_m n w / (z n w).im ∧ a n w' ≤ a n w := by
    intro n w w' hre hle
    refine ⟨hmono n w w' hre hle, ?_⟩
    show χ n + PsiT z im_m n w' ≤ χ n + PsiT z im_m n w
    unfold PsiT
    have hw : 0 < (z n w).im := H.im_z n w
    have h1 : √((n : ℝ)⁻¹ * (im_m n w' / (z n w').im)) ≤ √((n : ℝ)⁻¹ * (im_m n w / (z n w).im)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmono n w w' hre hle)
        (inv_nonneg.mpr (Nat.cast_nonneg n)))
    have h2 : ((n : ℝ) * (z n w').im)⁻¹ ≤ ((n : ℝ) * (z n w).im)⁻¹ := by
      rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h0 | h0
      · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hle h0.le)
      · rw [← h0]; simp
    linarith
  have r := H'.self_improving E hρ hs hη1 hδ₀ hδ hCm hη hm hχ hc₃ hasmall hS hC0 hL hg hcm him hmo
  refine ⟨r.1, ?_, hJ⟩
  set C' : ℝ := 512 + 1024 * (Cg + 1)
  have hC' : 0 ≤ C' := by positivity
  refine SDom.of_const_mul C' (fun n u _ => by
      have : 0 ≤ χ n ^ 2 / (g n u + χ n) := div_nonneg (sq_nonneg _) (add_nonneg (hg n u) (hχ0 n))
      have : 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := inv_nonneg.mpr (by
        have := H.im_z n u; positivity)
      linarith) (r.1.mono_right_ev ?_)
  filter_upwards [hale1, eventually_natCast_pos] with n h1 hn0 u _
  have hzi : 0 < (z n u).im := H.im_z n u
  set Φa := PhiT z im_m a χ n u
  have hΦ0 : 0 ≤ Φa := PhiT_nonneg z im_m a χ n u (ha0 n u) (hχ0 n)
  have hΦ16 : Φa ≤ 16 * a n u := by
    have := PhiT_le_rec z im_m a χ n u hzi hn0 (hm0 n u) (hχ0 n) (ha0 n u) (h1 u)
    rw [Real.sqrt_mul_self (ha0 n u)] at this
    linarith
  have hg0 := hg n u
  have hx : 0 < ((n : ℝ) * (z n u).im)⁻¹ := inv_pos.mpr (by positivity)
  have esq : √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) =
      √(im_m n u * ((n : ℝ) * (z n u).im)⁻¹) := by
    congr 1; field_simp
  have hPsi : PsiT z im_m n u =
      √(im_m n u * ((n : ℝ) * (z n u).im)⁻¹) + ((n : ℝ) * (z n u).im)⁻¹ := by
    unfold PsiT; rw [esq]
  have hPs := psi_sq_div_le hx (hm0 n u) hg0 hCg (hmg n u)
  rw [← hPsi] at hPs
  have hP0 := PsiT_nonneg z im_m n u hzi
  have hsplit := sq_div_split hg0 (hχ0 n) hP0
  calc Φa ^ 2 / (g n u + Φa) ≤ (16 * a n u) ^ 2 / (g n u + 16 * a n u) :=
        sq_div_mono hg0 hΦ0 hΦ16
    _ ≤ 16 ^ 2 * (a n u ^ 2 / (g n u + a n u)) := sq_div_scale hg0 (ha0 n u) (by norm_num)
    _ ≤ 16 ^ 2 * (2 * (χ n ^ 2 / (g n u + χ n)) + 2 * (PsiT z im_m n u ^ 2 /
          (g n u + PsiT z im_m n u))) := mul_le_mul_of_nonneg_left hsplit (by norm_num)
    _ ≤ 16 ^ 2 * (2 * (χ n ^ 2 / (g n u + χ n)) +
          2 * (2 * (Cg + 1) * ((n : ℝ) * (z n u).im)⁻¹)) := by gcongr
    _ ≤ C' * (χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹) := by
        have : 0 ≤ χ n ^ 2 / (g n u + χ n) := div_nonneg (sq_nonneg _) (by linarith [hχ0 n])
        nlinarith

end Step1

end AnisotropicLocalLaws
