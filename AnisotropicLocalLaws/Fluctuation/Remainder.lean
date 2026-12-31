import AnisotropicLocalLaws.Fluctuation.TruncatedEntries

/-! # Cumulant remainders for quadratic fluctuations

`QAss` collects the model and truncated-entry bounds used in the moment estimates.
`CumExp` records the scalar cumulant expansion with an explicit derivative remainder bound.
`QAss.site_remainder` bounds each quadratic-fluctuation remainder.
`QAss.remainder` gives decay of their sum to any fixed negative power of size.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

section Defs
variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (z : ∀ n, U n → ℂ)

/-- The normalized coefficient `n⁻¹ s_{μi}` as a function of the matrix. -/
noncomputable def HA (n : ℕ) (v : Vx U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  ninv (Fin n) * (v.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n v.1) M * (v.2.2.1 * Dmat s.1 s.2) *
    Jmat (B n) (A n) (z n v.1) M) *ᵥ v.2.1.2.1))
noncomputable def HY (n : ℕ) (v : Vx U p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  v.2.1.1.1 ⬝ᵥ (Qmat (B n) (A n) (z n v.1) v.2.2.1 M *ᵥ v.2.1.2.1)
noncomputable def HE (e n : ℕ) (v : Vx U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  HA B A z n v s M * Wpow e (HY B A z n v M)
end Defs

omit [∀ n, MeasurableSpace (Ω n)] in
theorem aF_eq (n : ℕ) (v : Vx U p n) (s : Sx p n) (ω : Ω n) :
    aF B A Z z n v s ω = fun r => HA B A z n v s (replaceRealEntry (Z n ω) s.1 s.2 r) := rfl

omit [∀ n, MeasurableSpace (Ω n)] in
theorem yF_eq' (n : ℕ) (v : Vx U p n) (s : Sx p n) (ω : Ω n) :
    yF B A Z z n v s ω = fun r => HY B A z n v (replaceRealEntry (Z n ω) s.1 s.2 r) := rfl

/-- Resolvent comparison and truncated-entry data, a bound on `L₀`,
and eventual bounds on `rho2`, `(1 + φ)χ`, and the spectral height. -/
structure QAss (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ) (im_m φ : ∀ n, U n → ℝ)
    (K : ℝ) (χ : ℕ → ℝ) (C4 cχ KL : ℝ) : Prop where
  std : Standing μ p B A Z z PiD im_m φ K
  ent : Entries μ p Z χ C4 cχ
  one_le_KL : 1 ≤ KL
  norm_L0 : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL
  rho_le : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1
  small : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ)
  eta : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im

/-- For each entry and smooth scalar test, the cumulant expansion through
order `l` has remainder bounded by `hkrConst l` times its absolute moment
of order `l + 2` and a bound on the next derivative. -/
def CumExp (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (s : Sx p n) (l : ℕ) (f : ℝ → ℂ), (∀ k : ℕ, ContDiff ℝ k f) → ∀ m : ℝ,
    (∀ t, |t| ≤ χ n → ‖iteratedDeriv (l + 1) f t‖ ≤ m) →
    ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * f (Z n ω s.1 s.2) ∂(μ n)) - ∑ k ∈ Finset.Icc 1 l,
      ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k f (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      PowerCounting.hkrConst l * (∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n)) * m

/-! ### Deterministic bounds -/

/-- At sufficiently large sizes, `‖J‖ ≤ n⁶` uniformly in the spectral labels
and in matrices with entries bounded by one. -/
theorem QAss.norm_J (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : U n) (M : Matrix (Fin n) (Fin (p n)) ℝ), (∀ a b, |M a b| ≤ 1) →
      ‖Jmat (B n) (A n) (z n u) M‖ ≤ (n : ℝ) ^ 6 := by
  have S := H.std
  have hK := S.one_le
  set c := 1 + K + (1 + (1 + K ^ 2) * K ^ 2) with hc
  filter_upwards [H.eta, eventually_ge_atTop (Nat.ceil c), eventually_one_le_natCast]
    with n hη hcn hn u M hM
  have hcn' : c ≤ n := (Nat.le_ceil c).trans (by exact_mod_cast hcn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hz := S.im_z n u
  have h1 := norm_J_le (S.symm_B n) (S.symm_A n) hz M
  have h2 := norm_D0_le (p := Fin (p n)) (A n)
  have h3 := norm_W_sq_le (A n) M
  have h4 := norm_le_card M hM
  rw [Fintype.card_fin, Fintype.card_fin] at h4
  have hA := S.norm_A n
  have h5 : ‖M.map Complex.ofReal‖ ≤ K * (n : ℝ) ^ 2 :=
    h4.trans ((mul_le_mul_of_nonneg_left (S.aspect n) hn0.le).trans (le_of_eq (by ring)))
  have h6 : ‖Wmat (A n) M‖ ^ 2 ≤ (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 4 := by
    have e1 : 1 + ‖(A n).map Complex.ofReal‖ ^ 2 ≤ 1 + K ^ 2 := by gcongr
    have e2 : ‖M.map Complex.ofReal‖ ^ 2 ≤ (K * (n : ℝ) ^ 2) ^ 2 := by gcongr
    have e3 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn
    calc _ ≤ 1 + (1 + K ^ 2) * (K * (n : ℝ) ^ 2) ^ 2 :=
          h3.trans (add_le_add le_rfl (mul_le_mul e1 e2 (sq_nonneg _) (by positivity)))
      _ ≤ (n : ℝ) ^ 4 + (1 + K ^ 2) * (K * (n : ℝ) ^ 2) ^ 2 := by linarith
      _ = _ := by ring
  have h7 : ‖Wmat (A n) M‖ ^ 2 / (z n u).im ≤ (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 5 := by
    rw [div_le_iff₀ hz]
    have e4 : 1 ≤ n * (z n u).im := by
      have := mul_le_mul_of_nonneg_left (hη u) hn0.le
      rwa [mul_inv_cancel₀ hn0.ne'] at this
    calc _ ≤ (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 4 * 1 := by rw [mul_one]; exact h6
      _ ≤ (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 4 * (n * (z n u).im) :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by ring
  have e5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn
  calc _ ≤ (1 + K) + (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 5 := by linarith
    _ ≤ (1 + K) * (n : ℝ) ^ 5 + (1 + (1 + K ^ 2) * K ^ 2) * (n : ℝ) ^ 5 := by
        have := mul_le_mul_of_nonneg_left e5 (by linarith : (0 : ℝ) ≤ 1 + K)
        linarith
    _ = c * (n : ℝ) ^ 5 := by rw [hc]; ring
    _ ≤ n * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hcn' (by positivity)
    _ = _ := by ring

/-- The growth of `a`, `Y` and `a Y^{e-1} conj(Y)^e` in one entry. -/
theorem QAss.growth (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ),
      (∀ a b, |M a b| ≤ 1) → ∀ b : ℝ, 1 ≤ b →
      beta2 (Jmat (B n) (A n) (z n v.1) M) s.1 s.2 ≤ b →
      Growth (fun r => HA B A z n v s (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
        ((n : ℝ) ^ 24) cS ∧
      Growth (fun r => HY B A z n v (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
        ((n : ℝ) ^ 38) cQ ∧
      ∀ e : ℕ, 1 ≤ e → Growth (fun r => HE B A z e n v s (replaceRealEntry M s.1 s.2 r))
        (M s.1 s.2) b ((n : ℝ) ^ 24 * ((n : ℝ) ^ 38) ^ (2 * e - 1)) (cF e) := by
  have S := H.std
  have hK := S.one_le
  filter_upwards [H.norm_J, eventually_ge_atTop (Nat.ceil (max K KL)), eventually_one_le_natCast]
    with n hJ hcn hn v s M hM b hb1 hb
  have hcn' : max K KL ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hcn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hj1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have g1 := growth_s (F := v.2.2.1) (x := v.2.1.1.1) (y := v.2.1.2.1) (μ := s.1) (i := s.2)
    (S.symm_B n) (S.symm_A n) (S.im_z n v.1) M hb1 hb hj1 (hJ v.1 M hM) v.2.2.2 v.2.1.1.2 v.2.1.2.2
  have hb0 : 0 ≤ b := by linarith
  have a1 : Growth (fun r => HA B A z n v s (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
      ((n : ℝ) ^ 24) cS := by
    have h := g1.clm (ContinuousLinearMap.mul ℝ ℂ (ninv (Fin n))) (R := 1) (fun w => by
      rw [ContinuousLinearMap.mul_apply', norm_mul, ninv_norm, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) zero_le_one
    have e : (1 : ℝ) * ((n : ℝ) ^ 6) ^ 4 = (n : ℝ) ^ 24 := by rw [one_mul, ← pow_mul]
    rw [e] at h
    exact h
  have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  have hnn : (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
  have y1 : Growth (fun r => HY B A z n v (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
      ((n : ℝ) ^ 38) cQ := by
    have h := growth_nQ (F := v.2.2.1) (x := v.2.1.1.1) (y := v.2.1.2.1) (μ := s.1) (i := s.2)
      (S.symm_B n) (S.symm_A n) (S.im_z n v.1) M hb1 hb hj1 (hJ v.1 M hM) v.2.2.2 v.2.1.1.2
      v.2.1.2.2 hq1
      (by
        rw [Fintype.card_fin, ← hnn]
        exact (S.aspect n).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hcn') hn0.le))
      ((H.norm_L0 n v.1).trans (((le_max_right _ _).trans hcn').trans (le_self_pow₀ hn two_ne_zero)))
    refine h.mono hb0 cQ_nonneg ?_ (fun _ => le_rfl) (by positivity)
    rw [Fintype.card_fin]
    calc (n : ℝ)⁻¹ * (((n : ℝ) ^ 6) ^ 6 * (n : ℝ) ^ 2) ≤ 1 * (((n : ℝ) ^ 6) ^ 6 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = _ := by rw [one_mul, ← pow_mul, ← pow_add]
  exact ⟨a1, y1, fun e he => a1.Wpow y1 hb1 he⟩

/-- The replaced matrix: entries, and the function of the entry it defines. -/
theorem replace_facts {n q : ℕ} (M : Matrix (Fin n) (Fin q) ℝ) (hM : ∀ a b, |M a b| ≤ 1)
    (s : Fin n × Fin q) {t : ℝ} (ht : |t| ≤ 1) :
    (∀ a b, |replaceRealEntry M s.1 s.2 t a b| ≤ 1) ∧
      ∀ G : Matrix (Fin n) (Fin q) ℝ → ℂ,
        (fun r => G (replaceRealEntry (replaceRealEntry M s.1 s.2 t) s.1 s.2 r)) =
          fun r => G (replaceRealEntry M s.1 s.2 r) := by
  refine ⟨fun a b => ?_, fun G => ?_⟩
  · by_cases h : a = s.1 ∧ b = s.2
    · obtain ⟨rfl, rfl⟩ := h
      rwa [replaceRealEntry_at]
    · rw [replaceRealEntry_other _ _ _ _ _ _ (not_and_or.mp h)]
      exact hM a b
  · funext r
    rw [replace_replace]

theorem Entries.abs_le_one (E : Entries μ p Z χ C4 cχ) (n : ℕ) (ω : Ω n) (a : Fin n)
    (b : Fin (p n)) : |Z n ω a b| ≤ 1 := ((E.law n a b).bdd ω).trans (E.le_one n)

/-- Crude bounds on all derivatives along an entry, `b = n⁷`. -/
theorem QAss.crude (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (s : Sx p n) (ω : Ω n) (t : ℝ), |t| ≤ 1 → ∀ k,
      ‖iteratedDeriv k (aF B A Z z n v s ω) t‖ ≤ cS k * ((n : ℝ) ^ 7) ^ k * (n : ℝ) ^ 24 ∧
      ‖iteratedDeriv k (yF B A Z z n v s ω) t‖ ≤ cQ k * ((n : ℝ) ^ 7) ^ k * (n : ℝ) ^ 38 ∧
      ∀ e : ℕ, 1 ≤ e → ‖iteratedDeriv k
        (fun r => HE B A z e n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) t‖ ≤
          cF e k * ((n : ℝ) ^ 7) ^ k * ((n : ℝ) ^ 24 * ((n : ℝ) ^ 38) ^ (2 * e - 1)) := by
  filter_upwards [H.growth, H.norm_J, eventually_ge_atTop 16] with n hG hJ hn v s ω t ht k
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := replace_facts (Z n ω) (H.ent.abs_le_one n ω) s ht
  have hb : beta2 (Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) s.1 s.2 t)) s.1 s.2 ≤
      (n : ℝ) ^ 7 := by
    refine (beta2_le_norm _ _ _).trans ?_
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ 6 := mul_le_mul hn' (hJ v.1 _ h1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨g1, g2, g3⟩ := hG v s _ h1 _ (one_le_pow₀ (by linarith)) hb
  rw [replaceRealEntry_at] at g1 g2
  rw [h2 (HA B A z n v s)] at g1
  rw [h2 (HY B A z n v)] at g2
  refine ⟨g1.2 k, g2.2 k, fun e he => ?_⟩
  have g := g3 e he
  rw [replaceRealEntry_at, h2 (HE B A z e n v s)] at g
  exact g.2 k

/-- The better bound along the entry when `b` is small. -/
theorem QAss.fine (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (s : Sx p n) (ω : Ω n) (T : ℝ), 1 ≤ 2 * T →
      8 * χ n * T ≤ 1 → beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2 ≤ T →
      ∀ t, |t| ≤ χ n → ∀ e : ℕ, 1 ≤ e → ∀ k, ‖iteratedDeriv k
        (fun r => HE B A z e n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) t‖ ≤
          cF e k * (2 * T) ^ k * ((n : ℝ) ^ 24 * ((n : ℝ) ^ 38) ^ (2 * e - 1)) := by
  filter_upwards [H.growth] with n hG v s ω T hT1 hT hβ t ht e he k
  have hχ := H.ent.χ_nonneg n
  obtain ⟨h1, h2⟩ := replace_facts (Z n ω) (H.ent.abs_le_one n ω) s (ht.trans (H.ent.le_one n))
  have hb0 := beta2_nonneg (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2
  have hd : |t - Z n ω s.1 s.2| ≤ 2 * χ n := by
    have := (H.ent.law n s.1 s.2).bdd ω
    exact (abs_sub _ _).trans (by linarith)
  have hl := beta2_line (H.std.symm_B n) (H.std.symm_A n) (H.std.im_z n v.1) (Z n ω) s.1 s.2 t (by
    calc _ ≤ 4 * (2 * χ n) * T := by gcongr
      _ ≤ 1 := by linarith)
  obtain ⟨-, -, g3⟩ := hG v s _ h1 _ hT1 (hl.trans (by linarith))
  have g := g3 e he
  rw [replaceRealEntry_at, h2 (HE B A z e n v s)] at g
  exact g.2 k

/-! ### The remainder -/

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem QAss.beta2_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := fun n => U n × Sx p n)
      (fun n u ω => beta2 (Jmat (B n) (A n) (z n u.1) (Z n ω)) u.2.1 u.2.2)
      (fun n u _ => 1 + φ n u.1) := by
  refine (H.std.betaS_dom.comap (V := fun n => U n × Sx p n) fun n u =>
    (u.1, (Standing.eB (lab1 u.2.2), Standing.eB (lab1 u.2.2)), u.2)).mono_left
      fun n u ω => le_of_eq ?_
  simp only [Standing.betaS, Standing.LabB_val, Standing.eB, beta2]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem HE_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (e n : ℕ) (v : Vx U p n) (s : Sx p n) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HE B A z e n v s) :=
  Wpow_contDiff_matrix (s_contDiff_matrix v.2.1.1.1 v.2.1.2.1 (S.symm_B n) (S.symm_A n)
    (S.im_z n v.1) (ninv (Fin n)) (v.2.2.1 * Dmat s.1 s.2))
    (Q_contDiff_matrix v.2.2.1 v.2.1.1.1 v.2.1.2.1 (S.symm_B n) (S.symm_A n) (S.im_z n v.1)) e

/-- A continuous function of a matrix with measurable entries is measurable. -/
theorem measurable_of_matrix {Ω' : Type*} [MeasurableSpace Ω'] {n q : ℕ}
    {Z : Ω' → Matrix (Fin n) (Fin q) ℝ} (hZ : ∀ a b, Measurable fun ω => Z ω a b)
    {E' : Type*} [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']
    {G : Matrix (Fin n) (Fin q) ℝ → E'} (hG : Continuous G) : Measurable fun ω => G (Z ω) := by
  have h1 : Measurable fun r : Fin n × Fin q → ℝ => G (matOf r) := (hG.comp matOf_continuous).measurable
  have h2 : Measurable fun ω => fun s : Fin n × Fin q => Z ω s.1 s.2 :=
    measurable_pi_iff.mpr fun s => hZ s.1 s.2
  exact h1.comp h2

theorem beta2_continuous {n q : ℕ} {B : Matrix (Fin q) (Fin q) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (s : Fin n × Fin q) :
    Continuous fun M : Matrix (Fin n) (Fin q) ℝ => beta2 (Jmat B A z M) s.1 s.2 := by
  have hJ := (J_contDiff_matrix (n := Fin n) (p := Fin q) hB hA hz).continuous
  unfold beta2
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((matrixBilinearCLM _ _).continuous.comp hJ).norm

/-- One site: the remainder in terms of `T` and the probability that `b > T`. -/
theorem QAss.site_remainder (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (hX : CumExp μ p Z χ)
    {e : ℕ} (he : 1 ≤ e) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (s : Sx p n) (T : ℝ), 1 ≤ 2 * T → 8 * χ n * T ≤ 1 →
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * HE B A z e n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => HE B A z e n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      PowerCounting.hkrConst l * χ n ^ (l + 1) *
        (cF e (l + 1) * ((n : ℝ) ^ 24 * ((n : ℝ) ^ 38) ^ (2 * e - 1)) * ((2 * T) ^ (l + 1) +
          (μ n).real {ω | T < beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2} *
            ((n : ℝ) ^ 7) ^ (l + 1))) := by
  filter_upwards [H.crude, H.fine] with n hC hF v s T hT1 hT
  have S := H.std
  have E := H.ent
  have hχ := E.χ_nonneg n
  have hH := HE_contDiff S e n v s
  set N0 := (n : ℝ) ^ 24 * ((n : ℝ) ^ 38) ^ (2 * e - 1) with hN0
  have hN : 0 ≤ N0 := by positivity
  have hcF := cF_nonneg e
  let R : Ω n → Sx p n → ℝ := fun ω => dropE (Z n ω) s
  let g : (Sx p n → ℝ) → ℝ → ℂ := fun r t => HE B A z e n v s (replaceRealEntry (matOf r) s.1 s.2 t)
  have hg : ∀ ω, g (R ω) = fun t => HE B A z e n v s (replaceRealEntry (Z n ω) s.1 s.2 t) :=
    fun ω => funext fun t => by simp only [g, R, replace_dropE]
  let bad : Set (Ω n) := {ω | T < beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2}
  have hbm : MeasurableSet bad := measurableSet_lt measurable_const
    (measurable_of_matrix (E.meas n) (beta2_continuous (S.symm_B n) (S.symm_A n) (S.im_z n v.1) s))
  let M : Ω n → ℝ := fun ω => cF e (l + 1) * N0 * ((2 * T) ^ (l + 1) +
    bad.indicator (fun _ => ((n : ℝ) ^ 7) ^ (l + 1)) ω)
  have hMi : Integrable M (μ n) :=
    ((integrable_const _).add ((integrable_const _).indicator hbm)).const_mul _
  have hMI : ∫ ω, M ω ∂(μ n) = cF e (l + 1) * N0 * ((2 * T) ^ (l + 1) +
      (μ n).real bad * ((n : ℝ) ^ 7) ^ (l + 1)) := by
    simp only [M]
    rw [integral_const_mul, integral_add (integrable_const _) ((integrable_const _).indicator hbm),
      integral_const, integral_indicator_const _ hbm]
    simp
  have hmom : ∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n) ≤ χ n ^ (l + 1) := by
    have h1 : ∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n) ≤ ∫ _ω, χ n ^ (l + 1) ∂(μ n) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
        (integrable_const _) (Eventually.of_forall fun ω => ?_)
      calc |Z n ω s.1 s.2| ^ (l + 2) ≤ χ n ^ (l + 2) :=
            pow_le_pow_left₀ (abs_nonneg _) ((E.law n s.1 s.2).bdd ω) _
        _ ≤ _ := pow_le_pow_of_le_one hχ (E.le_one n) (Nat.le_succ _)
    simpa using h1
  have key := site_expansion (P := μ n) (R := R) (ξ := fun ω => Z n ω s.1 s.2) (χ := χ n) (l := l)
    (kp := fun k => kpZ μ Z k n s)
    (c0 := PowerCounting.hkrConst l * ∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n)) (g := g)
    (N := ∑ k ∈ range (l + 1), cF e k * ((n : ℝ) ^ 7) ^ k * N0) (M := M)
    (dropE_measurable (E.meas n) s) (E.meas n s.1 s.2) (dropE_indep (E.meas n) (E.indep n) s)
    (E.law n s.1 s.2).bdd (hX n s l) (fun r k => line_contDiff hH (matOf r) s.1 s.2 k)
    (fun k => line_measurable hH s k) (fun k hk ω t ht => ?_) hMi (fun ω t ht => ?_)
  · simp only [hg, replaceRealEntry_original] at key
    refine key.trans ?_
    rw [hMI]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmom
      (PowerCounting.hkrConst_nonneg l)) ?_
    have := hcF (l + 1)
    have : 0 ≤ 2 * T := by linarith
    positivity
  · rw [hg]
    refine ((hC v s ω t (ht.trans (E.le_one n)) k).2.2 e he).trans ?_
    exact single_le_sum (f := fun k => cF e k * ((n : ℝ) ^ 7) ^ k * N0)
      (fun j _ => mul_nonneg (mul_nonneg (hcF j) (by positivity)) hN)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [hg]
    have hc := hcF (l + 1)
    have hT0 : 0 ≤ 2 * T := by linarith
    by_cases hω : ω ∈ bad
    · refine ((hC v s ω t (ht.trans (E.le_one n)) (l + 1)).2.2 e he).trans ?_
      simp only [M, Set.indicator_of_mem hω]
      have : 0 ≤ cF e (l + 1) * N0 * (2 * T) ^ (l + 1) := by positivity
      linarith
    · refine (hF v s ω T hT1 hT (not_lt.mp hω) t ht e he (l + 1)).trans ?_
      simp only [M, Set.indicator_of_notMem hω]
      exact le_of_eq (by ring)

/-- **The remainder**: for every `D` there is an order `ℓ` with `∑_{μ,i} |ℛ''| ≤ n^{-D}`. -/
theorem QAss.remainder (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (hX : CumExp μ p Z χ)
    {e : ℕ} (he : 1 ≤ e) {D : ℝ} (hD : 0 < D) : ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ n : ℕ in atTop,
    ∀ v : Vx U p n, ∑ s : Sx p n,
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * HE B A z e n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => HE B A z e n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      (n : ℝ) ^ (-D) := by
  have hc := H.ent.c_pos
  set E0 : ℕ := 24 + 38 * (2 * e - 1) with hE0
  set F0 : ℝ := E0 + D + 4 with hF0
  have hF0p : 0 < F0 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt (4 * F0 / cχ + 1)
  have hl1 : (1 : ℝ) < l := by have : 0 < 4 * F0 / cχ := by positivity
                               linarith
  have hlF : F0 ≤ cχ / 4 * ((l + 1 : ℕ) : ℝ) := by
    have h1 : 4 * F0 / cχ < ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hc] at h1
    linarith
  set c1 := PowerCounting.hkrConst l * cF e (l + 1) * 2 with hc1
  have hhk := PowerCounting.hkrConst_nonneg l
  have hcF := cF_nonneg e (l + 1)
  refine ⟨l, by exact_mod_cast hl1.le, ?_⟩
  filter_upwards [H.site_remainder hX he l, H.small, card_sites H.std,
    H.beta2_dom (cχ / 2) (by linarith) (7 * ((l + 1 : ℕ) : ℝ) + F0) (by positivity),
    eventually_le_rpow 8 (half_pos hc), eventually_le_rpow 2 (by linarith : 0 < cχ / 4),
    eventually_ge_atTop (Nat.ceil c1), eventually_one_le_natCast]
    with n h1 h2 h3 h4 h5 h6 h7 hn v
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hχ0 : 0 < χ n := (Real.rpow_pos_of_pos hn0 _).trans_le (H.ent.low n)
  have hφ := H.std.phi_nonneg n v.1
  set T : ℝ := (n : ℝ) ^ (-(cχ / 2)) / χ n with hTd
  have hTχ : χ n * T = (n : ℝ) ^ (-(cχ / 2)) := by rw [hTd]; field_simp
  have hinv : (n : ℝ) ^ (cχ / 2) * (n : ℝ) ^ (-(cχ / 2)) = 1 := by
    rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
  have hT1 : (n : ℝ) ^ (cχ / 2) * (1 + φ n v.1) ≤ T := by
    rw [hTd, le_div_iff₀ hχ0, mul_assoc]
    calc _ ≤ (n : ℝ) ^ (cχ / 2) * (n : ℝ) ^ (-cχ) :=
          mul_le_mul_of_nonneg_left (h2 v.1) (Real.rpow_pos_of_pos hn0 _).le
      _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
  have hT2 : 1 ≤ 2 * T := by
    have : 1 ≤ (n : ℝ) ^ (cχ / 2) * (1 + φ n v.1) := by nlinarith
    linarith
  have hT3 : 8 * χ n * T ≤ 1 := by
    rw [mul_assoc, hTχ, ← hinv]
    exact mul_le_mul_of_nonneg_right h5 (Real.rpow_pos_of_pos hn0 _).le
  have hc1n : c1 ≤ n := (Nat.le_ceil c1).trans (by exact_mod_cast h7)
  have hNe : (n : ℝ) ^ 24 * ((n : ℝ) ^ 38) ^ (2 * e - 1) = (n : ℝ) ^ (E0 : ℝ) := by
    rw [Real.rpow_natCast, hE0, pow_add, pow_mul]
  have hs : ∀ s : Sx p n,
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * HE B A z e n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => HE B A z e n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      (n : ℝ) ^ (-(D + 3)) := by
    intro s
    refine (h1 v s T hT2 hT3).trans ?_
    have q1 : χ n ^ (l + 1) * (2 * T) ^ (l + 1) ≤ (n : ℝ) ^ (-F0) := by
      rw [← mul_pow]
      have e1 : χ n * (2 * T) ≤ (n : ℝ) ^ (-(cχ / 4)) := by
        calc _ = 2 * (n : ℝ) ^ (-(cχ / 2)) := by rw [← hTχ]; ring
          _ ≤ (n : ℝ) ^ (cχ / 4) * (n : ℝ) ^ (-(cχ / 2)) :=
              mul_le_mul_of_nonneg_right h6 (Real.rpow_pos_of_pos hn0 _).le
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
      calc _ ≤ ((n : ℝ) ^ (-(cχ / 4))) ^ (l + 1) :=
            pow_le_pow_left₀ (mul_nonneg hχ0.le (by linarith)) e1 _
        _ = (n : ℝ) ^ (-(cχ / 4) * ((l + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have hp : (μ n).real {ω | T < beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2} ≤
        (n : ℝ) ^ (-(7 * ((l + 1 : ℕ) : ℝ) + F0)) :=
      (measureReal_mono (fun ω hω => lt_of_le_of_lt hT1 hω) (measure_ne_top _ _)).trans (h4 (v.1, s))
    have q2 : χ n ^ (l + 1) * ((μ n).real {ω | T < beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2} *
        ((n : ℝ) ^ 7) ^ (l + 1)) ≤ (n : ℝ) ^ (-F0) := by
      calc _ ≤ 1 * ((n : ℝ) ^ (-(7 * ((l + 1 : ℕ) : ℝ) + F0)) * ((n : ℝ) ^ 7) ^ (l + 1)) :=
            mul_le_mul (pow_le_one₀ hχ0.le (H.ent.le_one n))
              (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity) zero_le_one
        _ = _ := by
            have e2 : ((n : ℝ) ^ 7) ^ (l + 1) = (n : ℝ) ^ (7 * ((l + 1 : ℕ) : ℝ)) := by
              rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
            rw [one_mul, e2, ← Real.rpow_add hn0]; congr 1; ring
    rw [hNe]
    calc _ = PowerCounting.hkrConst l * cF e (l + 1) * (n : ℝ) ^ (E0 : ℝ) *
          (χ n ^ (l + 1) * (2 * T) ^ (l + 1) + χ n ^ (l + 1) * ((μ n).real
            {ω | T < beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2} *
              ((n : ℝ) ^ 7) ^ (l + 1))) := by ring
      _ ≤ PowerCounting.hkrConst l * cF e (l + 1) * (n : ℝ) ^ (E0 : ℝ) *
          ((n : ℝ) ^ (-F0) + (n : ℝ) ^ (-F0)) :=
          mul_le_mul_of_nonneg_left (add_le_add q1 q2) (by positivity)
      _ = c1 * ((n : ℝ) ^ (E0 : ℝ) * (n : ℝ) ^ (-F0)) := by rw [hc1]; ring
      _ ≤ n * ((n : ℝ) ^ (E0 : ℝ) * (n : ℝ) ^ (-F0)) :=
          mul_le_mul_of_nonneg_right hc1n (by positivity)
      _ = _ := by
          nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; rw [hF0]; ring
  refine (sum_le_sum fun s _ => hs s).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(D + 3)) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn0 _).le
    _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring

end Stoch

end AnisotropicLocalLaws
