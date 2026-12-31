import AnisotropicLocalLaws.Probability.PolynomialNet
import AnisotropicLocalLaws.Stability.Core
import AnisotropicLocalLaws.Truncation.Untruncation

/-! # Uniform resolvent bounds on spectral domains

`SDom.all_inv_height` extends pointwise domination across bounded spectral domains.
`norm_GM_sub_le` bounds differences of the resolvent error using deterministic norm bounds.
`mn_all_of_law` gives a simultaneous averaged law, and `GM_all` gives the corresponding
bilinear estimate with thresholds uniform over deterministic real test vectors.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Families with the Lipschitz bound of a resolvent -/

section General
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V : ℕ → Type*}

/-- **One event for all points at height at least `1/n`.** Let `S n v` lie in `|z| ≤ R`,
`|Im z| ≥ n⁻¹`. Suppose `ξ(v, z) ≺ (a_n + 1/(n|Im z|)) s(v)` at each point, and
`ξ(v, z) ≤ ξ(v, z') + L s(v) |z - z'|/(|Im z||Im z'|)` on an event of high probability. Then the
bound holds with `n^ε` at all points of `S n v` on one event of high probability, uniformly
in `v`. -/
theorem SDom.all_inv_height {S : ∀ n, V n → Set ℂ} {ξ : ∀ n, V n → ℂ → Ω n → ℝ}
    {s : ∀ n, V n → ℝ} {a : ℕ → ℝ} {L R : ℝ} (hs : ∀ n v, 0 ≤ s n v) (ha : ∀ n, 0 ≤ a n)
    (hS : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ z ∈ S n v, ‖z‖ ≤ R ∧ (n : ℝ)⁻¹ ≤ |z.im|)
    {Ξ : ∀ n, Set (Ω n)} (hΞ : WHP μ Ξ)
    (hlaw : SDom μ (U := SLab S) (fun n q ω => ξ n q.1.1 q.1.2 ω)
      (fun n q _ => (a n + ((n : ℝ) * |q.1.2.im|)⁻¹) * s n q.1.1))
    (hlip : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ z ∈ S n v, ∀ z' ∈ S n v, ∀ ω ∈ Ξ n,
      ξ n v z ω ≤ ξ n v z' ω + L * (‖z - z'‖ * (|z.im|⁻¹ * |z'.im|⁻¹)) * s n v) :
    SDomAll μ S ξ (fun n v z _ => (a n + ((n : ℝ) * |z.im|)⁻¹) * s n v) := by
  have hnet : PolyNet S := by
    refine polyNet_of_bounded (b := 1) ?_
    filter_upwards [hS, eventually_le_rpow R one_pos] with n h1 h2 v z hz
    exact (h1 v z hz).1.trans h2
  refine SDom.all_of_rel_lipschitz hnet hΞ (C := 3) (K := 2) (a₀ := 1) one_le_two
    (fun n v z _ _ => mul_nonneg (add_nonneg (ha n) (by positivity)) (hs n v)) hlaw ?_ ?_
  · filter_upwards [hS, hlip, eventually_le_rpow L one_pos, eventually_natCast_pos]
      with n h1 h2 h3 h0 v z hz z' hz' _ ω hω
    refine (h2 v z hz z' hz' ω hω).trans (add_le_add le_rfl ?_)
    rw [← mul_assoc ((n : ℝ) ^ (3 : ℝ) * dist z z')]
    refine mul_le_mul_of_nonneg_right ?_ (hs n v)
    rw [Real.rpow_one] at h3
    have hi' : |z'.im|⁻¹ ≤ n := inv_le_of_inv_le₀ h0 (h1 v z' hz').2
    have e : |z.im|⁻¹ = (n : ℝ) * ((n : ℝ) * |z.im|)⁻¹ := by
      rw [mul_inv, mul_inv_cancel_left₀ h0.ne']
    have e3 : (n : ℝ) ^ (3 : ℝ) = n * n * n := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [e, e3, Complex.dist_eq]
    have ht : 0 ≤ ((n : ℝ) * |z.im|)⁻¹ := by positivity
    set t := ((n : ℝ) * |z.im|)⁻¹
    calc L * (‖z - z'‖ * (n * t * |z'.im|⁻¹)) ≤ n * (‖z - z'‖ * (n * t * n)) := by
          gcongr
      _ = n * n * n * ‖z - z'‖ * t := by ring
      _ ≤ n * n * n * ‖z - z'‖ * (a n + t) :=
          mul_le_mul_of_nonneg_left (by linarith [ha n]) (by positivity)
  · filter_upwards [hS, eventually_natCast_pos] with n h1 h0 v z hz z' hz' hd ω _
    rw [Real.rpow_neg_one, Complex.dist_eq] at hd
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hs n v)
    have hz'0 : 0 < |z'.im| := lt_of_lt_of_le (by positivity) (h1 v z' hz').2
    have hz0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) (h1 v z hz).2
    have h4 : |z.im| ≤ 2 * |z'.im| := by
      have b1 := (Complex.abs_im_le_norm (z - z')).trans (hd.trans (h1 v z' hz').2)
      rw [Complex.sub_im] at b1
      have b2 := abs_sub_abs_le_abs_sub z.im z'.im
      linarith
    have h5 : ((n : ℝ) * |z'.im|)⁻¹ ≤ 2 * ((n : ℝ) * |z.im|)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      nlinarith
    linarith [ha n]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- A pointwise statement on `S n`, as a statement with a trivial outer label. -/
theorem SDom.toSLab {P : Type*} {S : ℕ → Set P} {ξ ζ : ∀ n, P → Ω n → ℝ}
    (h : SDom μ (U := fun n => S n) (fun n z ω => ξ n z ω) (fun n z ω => ζ n z ω)) :
    SDom μ (U := SLab (V := fun _ => Unit) fun n _ => S n) (fun n q ω => ξ n q.1.2 ω)
      (fun n q ω => ζ n q.1.2 ω) :=
  h.comp (U' := SLab (V := fun _ => Unit) fun n _ => S n) fun _ q => ⟨q.1.2, q.2⟩

end General

theorem inv_natCast_le_rpow {n : ℕ} (hn : (1 : ℝ) ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-1 + ε) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

/-! ### Lipschitz bounds for the deterministic matrix `M` and for `G - M` -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `|φ(m) - φ(m')| ≤ K⁴ |m - m'|` if `‖A‖, ‖R_m‖, ‖R_{m'}‖ ≤ K`. -/
theorem norm_phi_sub_le [Nonempty n] (hA : Aᵀ = A) {m m' : ℂ} (hm : 0 < m.im) (hm' : 0 < m'.im)
    {K : ℝ} (hAK : ‖cx A‖ ≤ K) (hR : ‖Rof A m‖ ≤ K) (hR' : ‖Rof A m'‖ ≤ K) :
    ‖phi A m - phi A m'‖ ≤ K ^ 4 * ‖m - m'‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hAK
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : ‖cx A * Rof A m * cx A * Rof A m'‖ ≤ K * K * K * K :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hAK hR (norm_nonneg _) hK)) hAK (norm_nonneg _)
      (by positivity))) hR' (norm_nonneg _) (by positivity))
  have h2 : ‖Sfac2 A m m'‖ ≤ K ^ 4 := by
    refine (norm_ninv_trace_le' _).trans ?_
    rw [inv_mul_cancel_left₀ hc.ne']
    exact h1.trans (le_of_eq (by ring))
  rw [phi_sub (isUnit_one_add_smul hA hm) (isUnit_one_add_smul hA hm'), norm_mul,
    norm_sub_rev m' m, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- `‖M(z) - M(z')‖ ≤ K² (|z - z'| + K⁴ |m - m'|)` if `‖A‖`, `‖M‖`, `‖R‖ ≤ K` at both points. -/
theorem norm_Mof_sub_le [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {z z' m m' : ℂ}
    (hz : 0 < z.im) (hz' : 0 < z'.im) (hm : 0 < m.im) (hm' : 0 < m'.im) {K : ℝ}
    (hAK : ‖cx A‖ ≤ K) (hR : ‖Rof A m‖ ≤ K) (hR' : ‖Rof A m'‖ ≤ K)
    (hM : ‖Mof B z (phi A m)‖ ≤ K) (hM' : ‖Mof B z' (phi A m')‖ ≤ K) :
    ‖Mof B z (phi A m) - Mof B z' (phi A m')‖ ≤ K ^ 2 * (‖z - z'‖ + K ^ 4 * ‖m - m'‖) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hAK
  have e : ∀ w q : ℂ, Mof B w q = Mof B 0 (q - w) := fun w q => by rw [Mof, Mof, sub_zero]
  have hU : IsUnit (cx B + ((phi A m - z) - 0) • (1 : Matrix p p ℂ)) := by
    rw [sub_zero]; exact isUnit_Mof_of_im hB hA hz hm
  have hU' : IsUnit (cx B + ((phi A m' - z') - 0) • (1 : Matrix p p ℂ)) := by
    rw [sub_zero]; exact isUnit_Mof_of_im hB hA hz' hm'
  rw [e z, e z', Mof_sub hU hU', ← e z, ← e z']
  refine (norm_smul_le _ _).trans ?_
  have h1 : ‖phi A m' - z' - (phi A m - z)‖ ≤ ‖z - z'‖ + K ^ 4 * ‖m - m'‖ := by
    have e2 : phi A m' - z' - (phi A m - z) = (z - z') - (phi A m - phi A m') := by ring
    rw [e2]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_phi_sub_le hA hm hm' hAK hR hR'))
  have h2 : ‖Mof B z (phi A m) * Mof B z' (phi A m')‖ ≤ K ^ 2 := by
    rw [sq]; exact (norm_mul_le _ _).trans (mul_le_mul hM hM' (norm_nonneg _) hK)
  rw [mul_comm (K ^ 2)]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- **The Lipschitz bound for `G - M`** on `|z| ≤ R`, `Im z > 0`:
`‖(G - M)(z) - (G - M)(z')‖ ≤ (1 + K²(R² + K⁴ C_m)) |z - z'|/(ηη')`. -/
theorem norm_GM_sub_le [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {z z' m m' : ℂ}
    (hz : 0 < z.im) (hz' : 0 < z'.im) (hm : 0 < m.im) (hm' : 0 < m'.im) {K R Cm : ℝ}
    (hzR : ‖z‖ ≤ R) (hzR' : ‖z'‖ ≤ R)
    (hAK : ‖cx A‖ ≤ K) (hR : ‖Rof A m‖ ≤ K) (hR' : ‖Rof A m'‖ ≤ K)
    (hM : ‖Mof B z (phi A m)‖ ≤ K) (hM' : ‖Mof B z' (phi A m')‖ ≤ K)
    (hmm : ‖m - m'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹))) (Z : Matrix n p ℝ) :
    ‖(Gres B A z Z - Mof B z (phi A m)) - (Gres B A z' Z - Mof B z' (phi A m'))‖ ≤
      (1 + K ^ 2 * (R ^ 2 + K ^ 4 * Cm)) * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hzR
  set D := ‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹) with hD
  have h1 : ‖Gres B A z Z - Gres B A z' Z‖ ≤ D := by
    rw [Gres_sub hB hA hz hz' Z]
    refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_Gres_le hB hA hz Z)
      (norm_Gres_le hB hA hz' Z) (norm_nonneg _) (by positivity))
  have h2 : ‖z - z'‖ ≤ R ^ 2 * D := by
    have a1 : z.im ≤ R := (Complex.im_le_norm z).trans hzR
    have a2 : z'.im ≤ R := (Complex.im_le_norm z').trans hzR'
    have a3 : z.im * z'.im ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul a1 a2 hz'.le hR0
    have a4 : ‖z - z'‖ = z.im * z'.im * D := by rw [hD]; field_simp
    calc ‖z - z'‖ = z.im * z'.im * D := a4
      _ ≤ R ^ 2 * D := mul_le_mul_of_nonneg_right a3 (by positivity)
  have h3 := norm_Mof_sub_le hB hA hz hz' hm hm' hAK hR hR' hM hM'
  have h4 : K ^ 2 * (‖z - z'‖ + K ^ 4 * ‖m - m'‖) ≤ K ^ 2 * (R ^ 2 * D + K ^ 4 * (Cm * D)) := by
    gcongr
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add h1 (h3.trans h4)).trans (le_of_eq ?_))
  ring

end Det

/-! ### The normalized trace `m_n - m` -/

section Trace
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V : ℕ → Type*} {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K Cm : ℝ}

/-- **The averaged law on one event, general domain.** On any family of sets `S n v` with
`|z| ≤ R`, `Im z ≥ n⁻¹`, the pointwise law `|m_n - m| ≺ 1/(nη)` gives, for all `ε, D > 0`, large
`n` and every `v`, the bound `|m_n - m| ≤ n^ε/(nη)` for all `z ∈ S n v` at once, off an event of
probability at most `n^{-D}`. -/
theorem mn_all_of_law (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ K * n)
    (hmlip : ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)))
    {S : ∀ n, V n → Set ℂ} {R : ℝ}
    (hS : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ z ∈ S n v, ‖z‖ ≤ R ∧ (n : ℝ)⁻¹ ≤ z.im)
    (hlaw : SDom μ (U := SLab S)
      (fun n q ω => ‖mn (B n) (A n) q.1.2 (Z n ω) - mdet (B n) (A n) q.1.2‖)
      (fun n q _ => ((n : ℝ) * q.1.2.im)⁻¹)) :
    SDomAll μ S (fun n _ z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n _ z _ => ((n : ℝ) * z.im)⁻¹) := by
  have h := SDom.all_inv_height (μ := μ) (S := S)
    (ξ := fun n _ z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
    (s := fun _ _ => 1) (a := fun _ => 0) (L := K + Cm) (R := R) (Ξ := fun _ => Set.univ)
    (fun _ _ => zero_le_one) (fun _ => le_rfl) ?_ ?_ ?_ ?_
  · refine h.mono_on ?_
    filter_upwards [hS, eventually_natCast_pos] with n h1 h0 v z hz ω
    have hi : 0 < z.im := lt_of_lt_of_le (by positivity) (h1 v z hz).2
    refine ⟨le_rfl, le_of_eq ?_⟩
    rw [abs_of_pos hi, zero_add, mul_one]
  · filter_upwards [hS] with n h1 v z hz
    exact ⟨(h1 v z hz).1, (h1 v z hz).2.trans (le_abs_self _)⟩
  · intro D _
    refine Eventually.of_forall fun n => ?_
    rw [Set.compl_univ, measureReal_empty]; positivity
  · refine hlaw.mono_right fun n q ω => ?_
    rw [zero_add, mul_one, mul_inv, mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← abs_inv]; exact le_abs_self _
  · filter_upwards [hS, hp, hmlip, eventually_natCast_pos] with n h1 h2 h3 h0 v z hz z' hz' ω _
    have hi : 0 < z.im := lt_of_lt_of_le (by positivity) (h1 v z hz).2
    have hi' : 0 < z'.im := lt_of_lt_of_le (by positivity) (h1 v z' hz').2
    rw [abs_of_pos hi, abs_of_pos hi', mul_one, add_mul]
    have b1 := mn_lip (hB n) (hA n) hi hi' (Z n ω)
    rw [Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at b1
    have b2 : (n : ℝ)⁻¹ * (p n : ℝ) ≤ K := by
      rw [inv_mul_le_iff₀ h0]; linarith
    have b3 := b1.trans (mul_le_mul_of_nonneg_right b2 (by positivity))
    have b4 := h3 z z' hi hi'
    have e : mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z =
        (mn (B n) (A n) z' (Z n ω) - mdet (B n) (A n) z') +
          ((mn (B n) (A n) z (Z n ω) - mn (B n) (A n) z' (Z n ω)) -
            (mdet (B n) (A n) z - mdet (B n) (A n) z')) := by ring
    calc ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖
        ≤ ‖mn (B n) (A n) z' (Z n ω) - mdet (B n) (A n) z'‖ +
          ‖(mn (B n) (A n) z (Z n ω) - mn (B n) (A n) z' (Z n ω)) -
            (mdet (B n) (A n) z - mdet (B n) (A n) z')‖ := by
          conv_lhs => rw [e]
          exact norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add b3 b4))

/-- `mn_all_of_law` for one domain `S n` for each `n`, as an event of high probability. -/
theorem mn_whp_of_law (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ K * n)
    (hmlip : ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)))
    {S : ℕ → Set ℂ} {R : ℝ}
    (hS : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S n, ‖z‖ ≤ R ∧ (n : ℝ)⁻¹ ≤ z.im)
    (hlaw : SDom μ (U := fun n => S n)
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹)) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ∀ z ∈ S n, ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖ ≤
      (n : ℝ) ^ δ * ((n : ℝ) * z.im)⁻¹} :=
  (mn_all_of_law (V := fun _ => Unit) hB hA hp hmlip (S := fun n _ => S n)
    (hS.mono fun _ h _ => h)
    (SDom.toSLab (ξ := fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (ζ := fun n z _ => ((n : ℝ) * z.im)⁻¹) hlaw)).whp (fun _ => ()) hδ

/-- A pointwise averaged law and the deterministic Lipschitz bound give
a simultaneous bound `|m_n - m| ≤ n^δ/(nη)` on the stated spectral box
with high probability, for each `δ > 0`. -/
theorem mn_all_box (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ K * n)
    (hmlip : ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)))
    {a b : ℕ → ℝ} {R h ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ᶠ n : ℕ in atTop, -R ≤ a n)
    (hb : ∀ᶠ n : ℕ in atTop, b n ≤ R)
    (hlaw : SDom μ (U := fun n => ({z | a n ≤ z.re ∧ z.re ≤ b n ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
        z.im ≤ h} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹)) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ∀ z : ℂ, a n ≤ z.re ∧ z.re ≤ b n ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
      z.im ≤ h → ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖ ≤
        (n : ℝ) ^ δ * ((n : ℝ) * z.im)⁻¹} := by
  refine mn_whp_of_law (R := R + h) hB hA hp hmlip ?_ hlaw hδ
  filter_upwards [ha, hb, eventually_one_le_natCast] with n h1 h2 hn z ⟨z1, z2, z3, z4⟩
  have hi := (inv_natCast_le_rpow hn hε).trans z3
  have hi0 : 0 ≤ z.im := le_trans (by positivity) hi
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_), hi⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rwa [abs_of_nonneg hi0]

/-- A pointwise averaged law and the deterministic Lipschitz bound give
a simultaneous bound on the stated domain with neighborhoods of the specified
real set removed. That set may be infinite or empty. -/
theorem mn_all_atoms (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ K * n)
    (hmlip : ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)))
    {τ τA : ℝ} (hτ : 0 < τ) (Atoms : ℕ → Set ℝ)
    (hlaw : SDom μ (U := fun n => ({z | 0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧
        z.im ≤ τ⁻¹ ∧ ∀ a ∈ Atoms n, τA ≤ |z.re - a|} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹)) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ∀ z : ℂ, (0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧
      z.im ≤ τ⁻¹ ∧ ∀ a ∈ Atoms n, τA ≤ |z.re - a|) →
        ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖ ≤ (n : ℝ) ^ δ * ((n : ℝ) * z.im)⁻¹} := by
  refine mn_whp_of_law (R := τ⁻¹ + τ⁻¹) hB hA hp hmlip ?_ hlaw hδ
  filter_upwards [eventually_one_le_natCast] with n hn z ⟨z0, z1, z2, z3, _⟩
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add z1 ?_),
    (inv_natCast_le_rpow hn hτ.le).trans z2⟩
  rwa [abs_of_pos z0]

/-! ### The bilinear forms of `G - M` -/

/-- **The anisotropic law for `G - M` on one event, uniformly in the vectors.** On sets `S n` with
`|z| ≤ R`, `Im z ≥ n⁻¹`, where `‖M‖, ‖R‖ ≤ K`, the pointwise law `G - M = O_≺(a_n + 1/(nη))`
gives, for all deterministic real `x`, `y`, one event on which
`|x·(G - M)(z) y| ≤ n^ε (a_n + 1/(nη)) |x||y|` for all `z ∈ S n`. The threshold in `n` does not
depend on `x`, `y`. -/
theorem GM_all (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖cx (A n)‖ ≤ K)
    (hp' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ K * p n)
    (hmlip : ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)))
    {S : ℕ → Set ℂ} {R : ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hS : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S n, ‖z‖ ≤ R ∧ (n : ℝ)⁻¹ ≤ z.im)
    (hM : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S n,
      ‖Mof (B n) z (phi (A n) (mdet (B n) (A n) z))‖ ≤ K ∧ ‖Rof (A n) (mdet (B n) (A n) z)‖ ≤ K)
    (hlaw : ODomMat μ (U := fun n => S n) (I := fun n => Fin (p n))
      (fun n z ω => Gres (B n) (A n) z (Z n ω) - Mof (B n) z (phi (A n) (mdet (B n) (A n) z)))
      (fun n z _ => a n + ((n : ℝ) * (z : ℂ).im)⁻¹)) :
    SDomAll μ (V := fun n => (Fin (p n) → ℝ) × (Fin (p n) → ℝ)) (fun n _ => S n)
      (fun n v z ω => ‖(fun i => (v.1 i : ℂ)) ⬝ᵥ ((Gres (B n) (A n) z (Z n ω) -
        Mof (B n) z (phi (A n) (mdet (B n) (A n) z))) *ᵥ fun i => (v.2 i : ℂ))‖)
      (fun n v z _ => (a n + ((n : ℝ) * z.im)⁻¹) *
        (√(∑ i, v.1 i ^ 2) * √(∑ i, v.2 i ^ 2))) := by
  have h := SDom.all_inv_height (μ := μ)
    (V := fun n => (Fin (p n) → ℝ) × (Fin (p n) → ℝ)) (S := fun n _ => S n)
    (ξ := fun n v z ω => ‖(fun i => (v.1 i : ℂ)) ⬝ᵥ ((Gres (B n) (A n) z (Z n ω) -
        Mof (B n) z (phi (A n) (mdet (B n) (A n) z))) *ᵥ fun i => (v.2 i : ℂ))‖)
    (s := fun n v => √(∑ i, v.1 i ^ 2) * √(∑ i, v.2 i ^ 2)) (a := a)
    (L := 1 + K ^ 2 * (R ^ 2 + K ^ 4 * Cm)) (R := R) (Ξ := fun _ => Set.univ)
    (fun _ _ => by positivity) ha ?_ ?_ ?_ ?_
  · refine h.mono_on ?_
    filter_upwards [hS, eventually_natCast_pos] with n h1 h0 v z hz ω
    have hi : 0 < z.im := lt_of_lt_of_le (by positivity) (h1 z hz).2
    refine ⟨le_rfl, le_of_eq ?_⟩
    rw [abs_of_pos hi]
  · filter_upwards [hS] with n h1 v z hz
    exact ⟨(h1 z hz).1, (h1 z hz).2.trans (le_abs_self _)⟩
  · intro D _
    refine Eventually.of_forall fun n => ?_
    rw [Set.compl_univ, measureReal_empty]; positivity
  · have h2 := SDom.comp (U' := SLab (V := fun n => (Fin (p n) → ℝ) × (Fin (p n) → ℝ))
      fun n _ => S n) hlaw fun n q => (⟨q.1.2, q.2⟩, q.1.1)
    refine h2.mono_right fun n q ω => ?_
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
    rw [mul_inv, mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← abs_inv]; exact le_abs_self _
  · filter_upwards [hS, hp', hmlip, hM, eventually_gt_atTop 0]
      with n h1 h2 h3 h4 hn v z hz z' hz' ω _
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hp0 : 0 < p n := by
      rcases Nat.eq_zero_or_pos (p n) with h | h
      · rw [h, Nat.cast_zero, mul_zero] at h2; linarith
      · exact h
    have : Nonempty (Fin (p n)) := ⟨⟨0, hp0⟩⟩
    have hi : 0 < z.im := lt_of_lt_of_le (by positivity) (h1 z hz).2
    have hi' : 0 < z'.im := lt_of_lt_of_le (by positivity) (h1 z' hz').2
    rw [abs_of_pos hi, abs_of_pos hi']
    have hd := norm_GM_sub_le (hB n) (hA n) hi hi' (mdet_spec (hB n) (hA n) hi).1
      (mdet_spec (hB n) (hA n) hi').1 (h1 z hz).1 (h1 z' hz').1 (hAK n) (h4 z hz).2 (h4 z' hz').2
      (h4 z hz).1 (h4 z' hz').1 (h3 z z' hi hi') (Z n ω)
    set X := Gres (B n) (A n) z (Z n ω) - Mof (B n) z (phi (A n) (mdet (B n) (A n) z))
    set X' := Gres (B n) (A n) z' (Z n ω) - Mof (B n) z' (phi (A n) (mdet (B n) (A n) z'))
    set x : Fin (p n) → ℂ := fun i => (v.1 i : ℂ) with hx
    set y : Fin (p n) → ℂ := fun i => (v.2 i : ℂ) with hy
    have en_cast : ∀ w : Fin (p n) → ℝ, en (fun i => (w i : ℂ)) = √(∑ i, w i ^ 2) := by
      intro w
      rw [← Real.sqrt_sq (en_nonneg _), en_sq]
      congr 1
      simp [vectorEnergy, Complex.norm_real, sq_abs]
    have e : x ⬝ᵥ (X *ᵥ y) = x ⬝ᵥ (X' *ᵥ y) + x ⬝ᵥ ((X - X') *ᵥ y) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
    have b1 : ‖x ⬝ᵥ ((X - X') *ᵥ y)‖ ≤ ‖X - X'‖ * (en x * en y) := by
      refine (norm_dotProduct_le_en _ _).trans ?_
      calc en x * en ((X - X') *ᵥ y) ≤ en x * (‖X - X'‖ * en y) :=
            mul_le_mul_of_nonneg_left (en_mulVec_le _ _) (en_nonneg _)
        _ = ‖X - X'‖ * (en x * en y) := by ring
    rw [hx, hy, en_cast, en_cast, ← hx, ← hy] at b1
    calc ‖x ⬝ᵥ (X *ᵥ y)‖ ≤ ‖x ⬝ᵥ (X' *ᵥ y)‖ + ‖x ⬝ᵥ ((X - X') *ᵥ y)‖ := by
          rw [e]; exact norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (b1.trans (mul_le_mul_of_nonneg_right hd (by positivity)))

/-- The simultaneous bilinear resolvent-error estimate on
`{|z| = r, Im z ≥ n^(-1 + τ)}`, with thresholds uniform over the test vectors. -/
theorem GM_all_arc (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖cx (A n)‖ ≤ K)
    (hp' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ K * p n)
    (hmlip : ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ Cm * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)))
    {r τ : ℝ} (hτ : 0 ≤ τ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hM : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = r ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im →
      ‖Mof (B n) z (phi (A n) (mdet (B n) (A n) z))‖ ≤ K ∧ ‖Rof (A n) (mdet (B n) (A n) z)‖ ≤ K)
    (hlaw : ODomMat μ (U := fun n => ({z | ‖z‖ = r ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im} : Set ℂ))
      (I := fun n => Fin (p n))
      (fun n z ω => Gres (B n) (A n) z (Z n ω) - Mof (B n) z (phi (A n) (mdet (B n) (A n) z)))
      (fun n z _ => a n + ((n : ℝ) * (z : ℂ).im)⁻¹)) :
    SDomAll μ (V := fun n => (Fin (p n) → ℝ) × (Fin (p n) → ℝ))
      (fun n _ => {z | ‖z‖ = r ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im})
      (fun n v z ω => ‖(fun i => (v.1 i : ℂ)) ⬝ᵥ ((Gres (B n) (A n) z (Z n ω) -
        Mof (B n) z (phi (A n) (mdet (B n) (A n) z))) *ᵥ fun i => (v.2 i : ℂ))‖)
      (fun n v z _ => (a n + ((n : ℝ) * z.im)⁻¹) *
        (√(∑ i, v.1 i ^ 2) * √(∑ i, v.2 i ^ 2))) := by
  refine GM_all (R := r) hB hA hAK hp' hmlip ha ?_ hM hlaw
  filter_upwards [eventually_one_le_natCast] with n hn z ⟨z1, z2⟩
  exact ⟨z1.le, (inv_natCast_le_rpow hn hτ).trans z2⟩

end Trace

end AnisotropicLocalLaws
