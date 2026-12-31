import AnisotropicLocalLaws.BoundedSupport.ResidualDeterministic
import AnisotropicLocalLaws.Fluctuation.Averaged

/-! # Scalar residual bounds through weighted trace estimates

`QAss.net_weight` transfers deterministic weighted trace bounds to random weights.
`QAss.residual_bounds` controls scalar residuals on an event bounding perturbed inverse norms.
`Model.residual_bounds` specializes the result to the deterministic equivalent and scalar function.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Stochastic domination rules -/

section Rules
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
variable {U : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ}

/-- Reindexing. -/
theorem SDom.comp {U' : ℕ → Type*} (h : SDom μ ξ ζ) (f : ∀ n, U' n → U n) :
    SDom μ (fun n v => ξ n (f n v)) (fun n v => ζ n (f n v)) :=
  fun ε hε D hD => (h ε hε D hD).mono fun _ hn _ => hn _

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- `ξ ≤ C ξ' + C ζ` for large `n` and `ξ' ≺ ζ` give `ξ ≺ ζ`. -/
theorem SDom.of_le_lin {ξ' : ∀ n, U n → Ω n → ℝ} (h : SDom μ ξ' ζ)
    (hζ : ∀ n u ω, 0 ≤ ζ n u ω) (C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ u ω, ξ n u ω ≤ C * ξ' n u ω + C * ζ n u ω) : SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h (ε / 2) (half_pos hε) D hD, hle, eventually_le_rpow (2 * C + 1) (half_pos hε),
    eventually_one_le_natCast] with n h1 h2 h3 hn u
  refine (measureReal_mono fun ω hω => ?_).trans (h1 u)
  have hω' : (n : ℝ) ^ ε * ζ n u ω < ξ n u ω := hω
  show (n : ℝ) ^ (ε / 2) * ζ n u ω < ξ' n u ω
  by_contra hc
  rw [not_lt] at hc
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn (by linarith)
  have hz := hζ n u ω
  have h5 : ξ n u ω ≤ C * ((n : ℝ) ^ (ε / 2) * ζ n u ω) + C * ζ n u ω :=
    (h2 u ω).trans (by gcongr)
  have h6 : C * ((n : ℝ) ^ (ε / 2) * ζ n u ω) + C * ζ n u ω ≤ (n : ℝ) ^ ε * ζ n u ω := by
    rw [e]
    have : C + C ≤ (n : ℝ) ^ (ε / 2) := by linarith
    have h7 : C * ((n : ℝ) ^ (ε / 2) * ζ n u ω) + C * ζ n u ω ≤
        (C + C) * ((n : ℝ) ^ (ε / 2) * ζ n u ω) := by
      have : C * ζ n u ω ≤ C * ((n : ℝ) ^ (ε / 2) * ζ n u ω) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz h4) hC
      linarith
    refine h7.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  linarith

/-- A nonnegative constant multiple. -/
theorem SDom.const_mul (h : SDom μ ξ ζ) (hζ : ∀ n u ω, 0 ≤ ζ n u ω) (C : ℝ) (hC : 0 ≤ C) :
    SDom μ (fun n u ω => C * ξ n u ω) ζ :=
  h.of_le_lin hζ C hC (Eventually.of_forall fun n u ω => by
    have := mul_nonneg hC (hζ n u ω); linarith)

/-- **The union bound over a net.** If `ξ(u, w) ≺ ζ(u)` uniformly over at most `n^C` labels
`w`, then `ξ(u, g(ω)) ≺ ζ(u)` for any random choice `g` of the label. -/
theorem SDom.select {W : ℕ → Type*} [∀ n, Finite (W n)] {ξ : ∀ n, U n → W n → Ω n → ℝ}
    (C : ℝ) (hW : ∀ᶠ n : ℕ in atTop, (Nat.card (W n) : ℝ) ≤ (n : ℝ) ^ C)
    (h : SDom μ (U := fun n => U n × W n) (fun n v ω => ξ n v.1 v.2 ω) (fun n v ω => ζ n v.1 ω))
    (g : ∀ n, U n → Ω n → W n) :
    SDom μ (fun n u ω => ξ n u (g n u ω) ω) ζ := by
  intro ε hε D hD
  filter_upwards [h ε hε (D + |C|) (by positivity), hW, eventually_one_le_natCast]
    with n h1 hc hn u
  have := Fintype.ofFinite (W n)
  rw [Nat.card_eq_fintype_card] at hc
  calc (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u (g n u ω) ω}
      ≤ (μ n).real (⋃ w ∈ (univ : Finset (W n)), {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u w ω}) :=
        measureReal_mono (fun ω hω => Set.mem_iUnion₂.mpr ⟨g n u ω, mem_univ _, hω⟩)
          (measure_ne_top _ _)
    _ ≤ ∑ w, (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u w ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _w : W n, (n : ℝ) ^ (-(D + |C|)) := sum_le_sum fun w _ => h1 (u, w)
    _ = (Fintype.card (W n) : ℝ) * (n : ℝ) ^ (-(D + |C|)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := card_mul_rpow_le hn hc

/-- **Off a small event.** If `ξ ≤ ξ₁` wherever `ξ₂ ≤ a`, with `ξ₁ ≺ ζ`, `ξ₂ ≺ ψ` and
`n^c ψ ≤ a`, then `ξ ≺ ζ`. -/
theorem SDom.of_le_off {ξ₁ ξ₂ ψ : ∀ n, U n → Ω n → ℝ} (h₁ : SDom μ ξ₁ ζ) (h₂ : SDom μ ξ₂ ψ)
    {a c : ℝ} (hc : 0 < c) (hψ : ∀ᶠ n : ℕ in atTop, ∀ u ω, (n : ℝ) ^ c * ψ n u ω ≤ a)
    (hle : ∀ n u ω, ξ₂ n u ω ≤ a → ξ n u ω ≤ ξ₁ n u ω) : SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h₁ ε hε (D + 1) (by linarith), h₂ c hc (D + 1) (by linarith), hψ,
    two_mul_rpow_le (D := D)] with n a1 a2 a3 a4 u
  refine le_trans ?_ ((add_le_add (a1 u) (a2 u)).trans a4)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  have hω' : (n : ℝ) ^ ε * ζ n u ω < ξ n u ω := hω
  by_cases hb : ξ₂ n u ω ≤ a
  · exact Or.inl (lt_of_lt_of_le hω' (hle n u ω hb))
  · rw [not_le] at hb
    exact Or.inr (lt_of_le_of_lt (a3 u ω) hb)

end Rules

/-! ### Block embeddings and normalized weights -/

theorem norm_ninv_fin (n : ℕ) : ‖ninv (Fin n)‖ = (n : ℝ)⁻¹ := by
  simp [ninv]

theorem emb1_sub {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (M M' : Matrix p p ℂ) :
    (emb1 (M - M') : Matrix (Idx p n) (Idx p n) ℂ) = emb1 M - emb1 M' := by
  ext (i | i | i) (j | j | j) <;> simp [emb1]

theorem emb2_sub {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (N N' : Matrix n n ℂ) :
    (emb2 (N - N') : Matrix (Idx p n) (Idx p n) ℂ) = emb2 N - emb2 N' := by
  ext (i | i | i) (j | j | j) <;> simp [emb2]

/-- Normalization of a deterministic weight to the unit ball. -/
noncomputable def wsc {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) : ℂ :=
  ((max 1 ‖F‖ : ℝ) : ℂ)⁻¹

theorem norm_wsc_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    ‖wsc F • F‖ ≤ 1 := by
  have h1 : (0 : ℝ) < max 1 ‖F‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [norm_smul, wsc, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1,
    inv_mul_le_iff₀ h1, mul_one]
  exact le_max_right _ _

/-- The weight `F/max(1, ‖F‖)` as a point of `MBall`. -/
noncomputable def mb {p : ℕ → ℕ} {n : ℕ} (F : Matrix (Ix p n) (Ix p n) ℂ) : MBall p n :=
  ⟨wsc F • F, norm_wsc_smul_le F⟩

/-- The pointwise step of the net argument at one size `n`. -/
theorem net_point_le {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Wr Ww U' : Matrix ι ι ℂ) {L Kc Cu : ℝ} (hL : 0 ≤ L) (hKc : 0 ≤ Kc) (hCu : 0 ≤ Cu)
    (hcard : (Fintype.card ι : ℝ) ≤ Kc * n) (hU : ‖U'‖ ≤ Cu * (n : ℝ) ^ 12)
    (hWb : ‖Ww‖ ≤ L) (hWd : ‖Wr - Ww‖ ≤ L / gsc n) :
    ‖ninv (Fin n) * Matrix.trace (Wr * U')‖ ≤
      (1 + L) * ‖ninv (Fin n) * Matrix.trace ((wsc Ww • Ww) * U')‖ + Kc * L * Cu * (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hgs := gsc_pos hn
  have e1 : ninv (Fin n) * Matrix.trace (Wr * U') =
      ninv (Fin n) * Matrix.trace (Ww * U') + ninv (Fin n) * Matrix.trace ((Wr - Ww) * U') := by
    rw [Matrix.sub_mul, Matrix.trace_sub]; ring
  have hmax : (0 : ℝ) < max 1 ‖Ww‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmc : ((max 1 ‖Ww‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmax.ne'
  have e2 : ninv (Fin n) * Matrix.trace (Ww * U') =
      ((max 1 ‖Ww‖ : ℝ) : ℂ) * (ninv (Fin n) * Matrix.trace ((wsc Ww • Ww) * U')) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, wsc]
    field_simp
  have b2 : ‖ninv (Fin n) * Matrix.trace (Ww * U')‖ ≤
      (1 + L) * ‖ninv (Fin n) * Matrix.trace ((wsc Ww • Ww) * U')‖ := by
    rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmax]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) (norm_nonneg _)
  have h3 : (n : ℝ) ^ 12 / gsc n ≤ (n : ℝ)⁻¹ := by
    rw [gsc, div_le_iff₀ (by positivity)]
    have : (n : ℝ)⁻¹ * (n : ℝ) ^ 30 = (n : ℝ) ^ 29 := by
      field_simp
    rw [this]
    exact pow_le_pow_right₀ hn1 (by norm_num)
  have b3 : ‖ninv (Fin n) * Matrix.trace ((Wr - Ww) * U')‖ ≤ Kc * L * Cu * (n : ℝ)⁻¹ := by
    rw [norm_mul, norm_ninv_fin]
    have h1 := norm_trace_le ((Wr - Ww) * U')
    have h2 : ‖(Wr - Ww) * U'‖ ≤ L / gsc n * (Cu * (n : ℝ) ^ 12) :=
      (norm_mul_le _ _).trans (mul_le_mul hWd hU (norm_nonneg _) (by positivity))
    calc (n : ℝ)⁻¹ * ‖Matrix.trace ((Wr - Ww) * U')‖
        ≤ (n : ℝ)⁻¹ * (Kc * n * (L / gsc n * (Cu * (n : ℝ) ^ 12))) := by
          gcongr
          exact h1.trans (mul_le_mul hcard h2 (norm_nonneg _) (by positivity))
      _ = Kc * L * Cu * ((n : ℝ) ^ 12 / gsc n) := by
          field_simp
      _ ≤ Kc * L * Cu * (n : ℝ)⁻¹ := by gcongr
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add b2 b3)

/-! ### Weights on a finite grid -/

section Net
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `‖Υ‖ ≤ (2K+1) n^{12}` for large `n`. -/
theorem QAss.norm_Ups (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : U n) (ω : Ω n),
      ‖Ups (B n) (A n) (z n u) (Z n ω)‖ ≤ (2 * K + 1) * (n : ℝ) ^ 12 := by
  have S := H.std
  have hK := S.one_le
  filter_upwards [H.norm_J, eventually_one_le_natCast] with n hJ hn u ω
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hJ' := hJ u (Z n ω) (H.ent.abs_le_one n ω)
  set J := Jmat (B n) (A n) (z n u) (Z n ω)
  have hZ := norm_le_card (Z n ω) (H.ent.abs_le_one n ω)
  rw [Fintype.card_fin, Fintype.card_fin] at hZ
  have hp := S.aspect n
  have h11 := norm_ninv_trace_blk11_le (n := Fin n) J
  have h22 := norm_ninv_trace_blk22_le (p := Fin (p n)) J
  rw [norm_ninv_fin, Fintype.card_fin] at h11 h22
  have hJ0 : 0 ≤ ‖J‖ := norm_nonneg _
  have e11 : (n : ℝ)⁻¹ * ((p n : ℝ) * ‖J‖) ≤ K * (n : ℝ) ^ 6 := by
    rw [← mul_assoc]
    have : (n : ℝ)⁻¹ * (p n : ℝ) ≤ K := by
      rw [inv_mul_le_iff₀ hn0]; linarith
    exact mul_le_mul this hJ' hJ0 (by linarith)
  have e22 : (n : ℝ)⁻¹ * ((n : ℝ) * ‖J‖) ≤ (n : ℝ) ^ 6 := by
    rw [← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]; exact hJ'
  have eZ : (n : ℝ) * (p n : ℝ) ≤ K * (n : ℝ) ^ 6 := by
    have h6 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn (by norm_num)
    nlinarith
  refine (norm_Ups_le (Z n ω)).trans ?_
  calc (‖(Z n ω).map Complex.ofReal‖ + (‖ninv (Fin n) * Matrix.trace (blk22 J)‖ +
        ‖ninv (Fin n) * Matrix.trace (blk11 J)‖)) * ‖J‖
      ≤ (K * (n : ℝ) ^ 6 + ((n : ℝ) ^ 6 + K * (n : ℝ) ^ 6)) * (n : ℝ) ^ 6 := by
        gcongr
        · exact hZ.trans eZ
        · exact h22.trans e22
        · exact h11.trans e11
    _ = (2 * K + 1) * (n : ℝ) ^ 12 := by ring

/-- `Φ_φ² ≥ 1/n`, from `χ ≥ n^{-1/2}`. -/
theorem QAss.inv_le_PhiT_sq (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {n : ℕ}
    (hn : (0 : ℝ) < n) (u : U n) : (n : ℝ)⁻¹ ≤ PhiT z im_m φ χ n u ^ 2 := by
  have hχ := H.ent.low n
  have hχ0 := H.ent.χ_nonneg n
  have hφ : 1 ≤ 1 + φ n u := by linarith [H.std.phi_nonneg n u]
  have hr : 0 ≤ rr z im_m φ n u := Real.sqrt_nonneg _
  have h1 : χ n ≤ PhiT z im_m φ χ n u := by
    unfold PhiT
    calc χ n ≤ 1 * (χ n + rr z im_m φ n u) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hφ) (by positivity)
  have e : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [← e]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) (hχ.trans h1) 2

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- **The net step**, for a general random weight. Let `s` be a random scalar of size at most
`n^8`, `Wr` a random weight and `W w` deterministic weights, such that on an event `ev`, every
`w` within `2 n^{-30}` of `s` has `‖W w‖ ≤ L` and `‖Wr - W w‖ ≤ L n^{-30}`. Then
`1(ev) |n⁻¹ Tr(Wr Υ)| ≺ Φ_φ²`. -/
theorem QAss.net_weight (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    (s : ∀ n, U n → Ω n → ℂ) (hs : ∀ᶠ n : ℕ in atTop, ∀ u ω, ‖s n u ω‖ ≤ (n : ℝ) ^ 8)
    (W : ∀ n, U n → ℂ → Matrix (Ix p n) (Ix p n) ℂ)
    (Wr : ∀ n, U n → Ω n → Matrix (Ix p n) (Ix p n) ℂ)
    (ev : ∀ n, U n → Ω n → Prop) [∀ n u ω, Decidable (ev n u ω)] (L : ℝ) (hL : 0 ≤ L)
    (hW : ∀ᶠ n : ℕ in atTop, ∀ u ω w, ev n u ω → ‖w - s n u ω‖ ≤ 2 / gsc n →
      ‖W n u w‖ ≤ L ∧ ‖Wr n u ω - W n u w‖ ≤ L / gsc n) :
    SDom μ (fun n u ω => if ev n u ω then
        ‖ninv (Fin n) * Matrix.trace (Wr n u ω * Ups (B n) (A n) (z n u) (Z n ω))‖ else 0)
      (fun n u _ => PhiT z im_m φ χ n u ^ 2) := by
  have S := H.std
  have hK := S.one_le
  have hΦ0 : ∀ n (u : U n) (_ : Ω n), 0 ≤ PhiT z im_m φ χ n u ^ 2 := fun _ _ _ => sq_nonneg _
  -- the averaged bound at the grid points, and the union bound
  have hav : SDom μ (U := fun n => U n × Grid n)
      (fun n v ω => ‖TupsT B A z Z n ((v.1, mb (p := p) (n := n) (W n v.1 (gpt n v.2))) : Wx U p n) ω‖)
      (fun n v _ => PhiT z im_m φ χ n v.1 ^ 2) :=
    (H.averaged_Ups).comp fun n (v : U n × Grid n) => ((v.1, mb (p := p) (n := n) (W n v.1 (gpt n v.2))) : Wx U p n)
  have hsel := SDom.select (ζ := fun n u _ => PhiT z im_m φ χ n u ^ 2)
    (ξ := fun n u (w : Grid n) ω =>
      ‖TupsT B A z Z n ((u, mb (p := p) (n := n) (W n u (gpt n w))) : Wx U p n) ω‖) (80 : ℝ)
    (by filter_upwards [eventually_ge_atTop 2] with n hn using card_grid_le hn) hav
    (fun n u ω => ground n (s n u ω))
  have hc0 : 0 ≤ (K + 2) * L * (2 * K + 1) := by positivity
  refine hsel.of_le_lin hΦ0 ((1 + L) + (K + 2) * L * (2 * K + 1)) (by positivity) ?_
  filter_upwards [hs, hW, H.norm_Ups, eventually_ge_atTop 2] with n hs' hW' hU hn2 u ω
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := H.inv_le_PhiT_sq hn0 u
  have hPh := hΦ0 n u ω
  set T := ‖TupsT B A z Z n ((u, mb (p := p) (n := n) (W n u (gpt n (ground n (s n u ω))))) : Wx U p n) ω‖
  have hTn : 0 ≤ T := norm_nonneg _
  split_ifs with hev
  swap
  · positivity
  obtain ⟨hWb, hWd⟩ := hW' u ω (gpt n (ground n (s n u ω))) hev (ground_spec hn (hs' u ω))
  have hcard : (Fintype.card (Ix p n) : ℝ) ≤ (K + 2) * n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith [S.aspect n]
  have h := net_point_le hn (Wr n u ω) (W n u (gpt n (ground n (s n u ω))))
    (Ups (B n) (A n) (z n u) (Z n ω)) hL (by linarith) (by linarith) hcard (hU u ω) hWb hWd
  have hT : ‖ninv (Fin n) * Matrix.trace ((wsc (W n u (gpt n (ground n (s n u ω)))) •
      W n u (gpt n (ground n (s n u ω)))) * Ups (B n) (A n) (z n u) (Z n ω))‖ = T := rfl
  rw [hT] at h
  have h2 : (K + 2) * L * (2 * K + 1) * (n : ℝ)⁻¹ ≤
      (K + 2) * L * (2 * K + 1) * PhiT z im_m φ χ n u ^ 2 := mul_le_mul_of_nonneg_left hP hc0
  have h3 : (1 + L) * T ≤ ((1 + L) + (K + 2) * L * (2 * K + 1)) * T :=
    mul_le_mul_of_nonneg_right (by linarith) hTn
  have h4 : (K + 2) * L * (2 * K + 1) * PhiT z im_m φ χ n u ^ 2 ≤
      ((1 + L) + (K + 2) * L * (2 * K + 1)) * PhiT z im_m φ χ n u ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hPh
  linarith

end Net

/-! ### Perturbed trace weights -/

section Weights
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `M~ = (B - (z - q_n))⁻¹`. -/
noncomputable def MtT (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (z : ∀ n, U n → ℂ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (u : U n)
    (ω : Ω n) : Matrix (Fin (p n)) (Fin (p n)) ℂ :=
  Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Z n ω))

/-- `R~ = (I + m_n A)⁻¹`. -/
noncomputable def RtT (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (z : ∀ n, U n → ℂ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (u : U n)
    (ω : Ω n) : Matrix (Fin n) (Fin n) ℂ :=
  Rof (A n) (mn (B n) (A n) (z n u) (Z n ω))

/-- `n⁻¹ Tr(M~ Υ_[11])`. -/
noncomputable def T1T (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (z : ∀ n, U n → ℂ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (u : U n)
    (ω : Ω n) : ℂ :=
  ninv (Fin n) * Matrix.trace (MtT B A z Z n u ω * blk11 (Ups (B n) (A n) (z n u) (Z n ω)))

/-- The normalized trace of `A*RtT` times the auxiliary diagonal block of the forcing. -/
noncomputable def T2T (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (z : ∀ n, U n → ℂ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (u : U n)
    (ω : Ω n) : ℂ :=
  ninv (Fin n) * Matrix.trace (cx (A n) * RtT B A z Z n u ω *
    blk22 (Ups (B n) (A n) (z n u) (Z n ω)))

/-- `|m_n|, |q_n| ≤ n^8` for large `n`. -/
theorem QAss.norm_mn_qn (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : U n) (ω : Ω n),
      ‖mn (B n) (A n) (z n u) (Z n ω)‖ ≤ (n : ℝ) ^ 8 ∧
        ‖qn (B n) (A n) (z n u) (Z n ω)‖ ≤ (n : ℝ) ^ 8 := by
  have S := H.std
  have hK := S.one_le
  filter_upwards [H.norm_J, eventually_le_rpow K (by norm_num : (0 : ℝ) < 2),
    eventually_one_le_natCast] with n hJ hKn hn u ω
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hJ' := hJ u (Z n ω) (H.ent.abs_le_one n ω)
  set J := Jmat (B n) (A n) (z n u) (Z n ω)
  have h11 := norm_ninv_trace_blk11_le (n := Fin n) J
  have h22 := norm_ninv_trace_blk22_le (p := Fin (p n)) J
  rw [norm_ninv_fin, Fintype.card_fin] at h11 h22
  have hKn' : K ≤ (n : ℝ) ^ 2 := by
    have : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 2
    rw [← this]; exact hKn
  have h68 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn (by norm_num)
  constructor
  · refine h11.trans ?_
    rw [← mul_assoc]
    have : (n : ℝ)⁻¹ * (p n : ℝ) ≤ K := by
      rw [inv_mul_le_iff₀ hn0]; linarith [S.aspect n]
    calc (n : ℝ)⁻¹ * (p n : ℝ) * ‖J‖ ≤ K * (n : ℝ) ^ 6 :=
          mul_le_mul this hJ' (norm_nonneg _) (by linarith)
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by gcongr
      _ = (n : ℝ) ^ 8 := by ring
  · rw [qn, norm_neg]
    refine h22.trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
    exact hJ'.trans h68

variable [∀ n, IsProbabilityMeasure (μ n)]
variable (hne : ∀ n, U n → Nonempty (Fin n) ∧ Nonempty (Fin (p n)))
include hne

/-- On `‖M~‖ ≤ K'`: `1(‖M~‖ ≤ K') |n⁻¹ Tr(M~ Υ_[11])| ≺ Φ_φ²`. -/
theorem QAss.T1_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {K' : ℝ} (hK' : 1 ≤ K') :
    SDom μ (fun n u ω => if ‖MtT B A z Z n u ω‖ ≤ K' then ‖T1T B A z Z n u ω‖ else 0)
      (fun n u _ => PhiT z im_m φ χ n u ^ 2) := by
  have S := H.std
  have hK := S.one_le
  have h := H.net_weight (fun n u ω => qn (B n) (A n) (z n u) (Z n ω))
    (by filter_upwards [H.norm_mn_qn] with n h u ω using (h u ω).2)
    (fun n u w => emb1 (Mof (B n) (z n u) w)) (fun n u ω => emb1 (MtT B A z Z n u ω))
    (fun n u ω => ‖MtT B A z Z n u ω‖ ≤ K') (4 * K' ^ 2 + 2 * K') (by positivity) ?_
  · refine (h.mono_left fun n u ω => ?_)
    split_ifs
    · rw [T1T, ← trace_emb1_mul]
    · exact le_rfl
  filter_upwards [eventually_le_rpow (8 * K') (by norm_num : (0 : ℝ) < 30),
    eventually_one_le_natCast] with n hgn hn u ω w hev hw
  have hn' : 1 ≤ n := by exact_mod_cast hn
  have hgs := gsc_pos hn'
  have hgn' : 8 * K' ≤ gsc n := by
    have : (n : ℝ) ^ (30 : ℝ) = gsc n := by unfold gsc; exact_mod_cast Real.rpow_natCast (n : ℝ) 30
    rw [← this]; exact hgn
  have := (hne n u).1
  have := (hne n u).2
  have hX := (tilde_inverses (S.symm_B n) (S.symm_A n) (S.im_z n u) (Z n ω)).2.1
  set q := qn (B n) (A n) (z n u) (Z n ω)
  have hE : ‖(w - q) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖ ≤ 1 / (2 * K') := by
    rw [norm_smul]
    calc ‖w - q‖ * ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖ ≤ 2 / gsc n * 1 :=
          mul_le_mul hw matrix_identity_norm_le_one (norm_nonneg _) (by positivity)
      _ ≤ 1 / (2 * K') := by
          rw [mul_one, div_le_div_iff₀ hgs (by positivity)]; linarith
  have hP := inv_perturb hX (by linarith : (0 : ℝ) < K') hev hE
  have e : cx (B n) + (q - z n u) • 1 + (w - q) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ) =
      cx (B n) + (w - z n u) • 1 := by
    rw [add_assoc, ← add_smul]; congr 2; ring
  rw [e] at hP
  obtain ⟨-, hN, hD⟩ := hP
  have hMw : Mof (B n) (z n u) w = (cx (B n) + (w - z n u) • 1)⁻¹ := rfl
  have hMt : MtT B A z Z n u ω = (cx (B n) + (q - z n u) • 1)⁻¹ := rfl
  constructor
  · refine (norm_emb1_le _).trans ?_
    rw [hMw]; nlinarith [hN, sq_nonneg K']
  · rw [← emb1_sub]
    refine (norm_emb1_le _).trans ?_
    rw [hMt, hMw, norm_sub_rev]
    refine hD.trans ?_
    rw [norm_smul]
    have h1 : ‖w - q‖ * ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖ ≤ 2 / gsc n :=
      (mul_le_mul hw matrix_identity_norm_le_one (norm_nonneg _) (by positivity)).trans
        (by rw [mul_one])
    calc 2 * K' ^ 2 * (‖w - q‖ * ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖)
        ≤ 2 * K' ^ 2 * (2 / gsc n) := by gcongr
      _ ≤ (4 * K' ^ 2 + 2 * K') / gsc n := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hgs]; nlinarith

/-- On the event bounding the auxiliary inverse norm, the second weighted trace
residual is dominated by the square of the control profile. -/
theorem QAss.T2_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {K' : ℝ} (hK' : 1 ≤ K') :
    SDom μ (fun n u ω => if ‖RtT B A z Z n u ω‖ ≤ K' then ‖T2T B A z Z n u ω‖ else 0)
      (fun n u _ => PhiT z im_m φ χ n u ^ 2) := by
  have S := H.std
  have hK := S.one_le
  have h := H.net_weight (fun n u ω => mn (B n) (A n) (z n u) (Z n ω))
    (by filter_upwards [H.norm_mn_qn] with n h u ω using (h u ω).1)
    (fun n u w => emb2 (cx (A n) * Rof (A n) w)) (fun n u ω => emb2 (cx (A n) * RtT B A z Z n u ω))
    (fun n u ω => ‖RtT B A z Z n u ω‖ ≤ K') (4 * K ^ 2 * K' ^ 2 + 2 * K * K') (by positivity) ?_
  · refine (h.mono_left fun n u ω => ?_)
    split_ifs
    · rw [T2T, ← trace_emb2_mul]
    · exact le_rfl
  filter_upwards [eventually_le_rpow (8 * K * K') (by norm_num : (0 : ℝ) < 30),
    eventually_one_le_natCast] with n hgn hn u ω w hev hw
  have hn' : 1 ≤ n := by exact_mod_cast hn
  have hgs := gsc_pos hn'
  have hgn' : 8 * K * K' ≤ gsc n := by
    have : (n : ℝ) ^ (30 : ℝ) = gsc n := by unfold gsc; exact_mod_cast Real.rpow_natCast (n : ℝ) 30
    rw [← this]; exact hgn
  have := (hne n u).1
  have := (hne n u).2
  have hX := (tilde_inverses (S.symm_B n) (S.symm_A n) (S.im_z n u) (Z n ω)).1
  set m := mn (B n) (A n) (z n u) (Z n ω)
  have hA := S.norm_A n
  have hE : ‖(w - m) • cx (A n)‖ ≤ 1 / (2 * K') := by
    rw [norm_smul]
    calc ‖w - m‖ * ‖cx (A n)‖ ≤ 2 / gsc n * K :=
          mul_le_mul hw hA (norm_nonneg _) (by positivity)
      _ ≤ 1 / (2 * K') := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hgs (by positivity)]; nlinarith
  have hP := inv_perturb hX (by linarith : (0 : ℝ) < K') hev hE
  have e : 1 + m • cx (A n) + (w - m) • cx (A n) = 1 + w • cx (A n) := by
    rw [add_assoc, ← add_smul]; congr 2; ring
  rw [e] at hP
  obtain ⟨-, hN, hD⟩ := hP
  have hRw : Rof (A n) w = (1 + w • cx (A n))⁻¹ := rfl
  have hRt : RtT B A z Z n u ω = (1 + m • cx (A n))⁻¹ := rfl
  constructor
  · refine (norm_emb2_le _).trans ((norm_mul_le _ _).trans ?_)
    rw [hRw]
    calc ‖cx (A n)‖ * ‖(1 + w • cx (A n))⁻¹‖ ≤ K * (2 * K') :=
          mul_le_mul hA hN (norm_nonneg _) (by linarith)
      _ ≤ 4 * K ^ 2 * K' ^ 2 + 2 * K * K' := by nlinarith [mul_pos (by linarith : (0:ℝ) < K) (by linarith : (0:ℝ) < K')]
  · rw [← emb2_sub, ← Matrix.mul_sub]
    refine (norm_emb2_le _).trans ((norm_mul_le _ _).trans ?_)
    rw [hRt, hRw, norm_sub_rev]
    have h1 : ‖(w - m) • cx (A n)‖ ≤ 2 * K / gsc n := by
      rw [norm_smul]
      calc ‖w - m‖ * ‖cx (A n)‖ ≤ 2 / gsc n * K :=
            mul_le_mul hw hA (norm_nonneg _) (by positivity)
        _ = 2 * K / gsc n := by ring
    calc ‖cx (A n)‖ * ‖(1 + w • cx (A n))⁻¹ - (1 + m • cx (A n))⁻¹‖
        ≤ K * (2 * K' ^ 2 * (2 * K / gsc n)) :=
          mul_le_mul hA (hD.trans (by gcongr)) (norm_nonneg _) (by linarith)
      _ = 4 * K ^ 2 * K' ^ 2 / gsc n := by ring
      _ ≤ (4 * K ^ 2 * K' ^ 2 + 2 * K * K') / gsc n := by
          gcongr; nlinarith [mul_pos (by linarith : (0:ℝ) < K) (by linarith : (0:ℝ) < K')]

/-- On the event bounding both perturbed inverse norms, the scalar equation residual
and the auxiliary scalar residual are dominated by the square of a polynomially small profile. -/
theorem QAss.residual_bounds (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {K' : ℝ}
    (hK' : 1 ≤ K') {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ᶠ n : ℕ in atTop, ∀ u, PhiT z im_m φ χ n u ≤ (n : ℝ) ^ (-c)) :
    SDom μ (fun n u ω => if ‖MtT B A z Z n u ω‖ ≤ K' ∧ ‖RtT B A z Z n u ω‖ ≤ K' then
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖
        else 0)
      (fun n u _ => PhiT z im_m φ χ n u ^ 2) := by
  have S := H.std
  have hK := S.one_le
  have hK0 : (0 : ℝ) < K' := by linarith
  have hΦ0 : ∀ n (u : U n) (_ : Ω n), 0 ≤ PhiT z im_m φ χ n u ^ 2 := fun _ _ _ => sq_nonneg _
  have h1 := H.T1_dom hne hK'
  have h2 := H.T2_dom hne hK'
  have h12 := SDom.of_const_mul 2 hΦ0 ((h1.add h2).mono_right fun n u ω => le_of_eq (by ring))
  have hC : (0 : ℝ) ≤ 1 + 2 * K * K' ^ 2 := by positivity
  refine SDom.of_le_off (h12.const_mul hΦ0 (1 + 2 * K * K' ^ 2) hC) h2 (a := 1 / (2 * K')) hc
    ?_ ?_
  · filter_upwards [hΦ, eventually_le_rpow (2 * K') hc, eventually_natCast_pos]
      with n hΦn hKn hn0 u ω
    have hP0 : 0 ≤ PhiT z im_m φ χ n u := by
      unfold PhiT
      have := H.ent.χ_nonneg n
      have := S.phi_nonneg n u
      have : 0 ≤ rr z im_m φ n u := Real.sqrt_nonneg _
      positivity
    have hr := Real.rpow_pos_of_pos hn0 (-c)
    have hq : PhiT z im_m φ χ n u ^ 2 ≤ (n : ℝ) ^ (-c) * (n : ℝ) ^ (-c) := by
      rw [sq]; exact mul_le_mul (hΦn u) (hΦn u) hP0 hr.le
    have e : (n : ℝ) ^ c * ((n : ℝ) ^ (-c) * (n : ℝ) ^ (-c)) = (n : ℝ) ^ (-c) := by
      rw [← mul_assoc, ← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero, one_mul]
    have h3 : (n : ℝ) ^ (-c) ≤ 1 / (2 * K') := by
      rw [Real.rpow_neg hn0.le, one_div]
      exact inv_anti₀ (by positivity) hKn
    calc (n : ℝ) ^ c * PhiT z im_m φ χ n u ^ 2
        ≤ (n : ℝ) ^ c * ((n : ℝ) ^ (-c) * (n : ℝ) ^ (-c)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ 1 / (2 * K') := by rw [e]; exact h3
  · intro n u ω hb
    have hT1 : 0 ≤ (if ‖MtT B A z Z n u ω‖ ≤ K' then ‖T1T B A z Z n u ω‖ else 0) := by
      split_ifs <;> simp
    have hT2 : 0 ≤ (if ‖RtT B A z Z n u ω‖ ≤ K' then ‖T2T B A z Z n u ω‖ else 0) := by
      split_ifs <;> simp
    show (if ‖MtT B A z Z n u ω‖ ≤ K' ∧ ‖RtT B A z Z n u ω‖ ≤ K' then _ else 0) ≤
      (1 + 2 * K * K' ^ 2) * ((if ‖MtT B A z Z n u ω‖ ≤ K' then ‖T1T B A z Z n u ω‖ else 0) +
        (if ‖RtT B A z Z n u ω‖ ≤ K' then ‖T2T B A z Z n u ω‖ else 0))
    by_cases hev : ‖MtT B A z Z n u ω‖ ≤ K' ∧ ‖RtT B A z Z n u ω‖ ≤ K'
    swap
    · simp only [hev, ite_false]; positivity
    simp only [hev, ite_true]
    have hb' : ‖T2T B A z Z n u ω‖ ≤ 1 / (2 * K') := by
      have := hb; simp only [hev.2, ite_true] at this; exact this
    have := (hne n u).1
    have := (hne n u).2
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := Fin.pos_iff_nonempty.mpr (hne n u).1
      exact_mod_cast this
    obtain ⟨-, hU2, -, -, -⟩ :=
      tilde_inverses (S.symm_B n) (S.symm_A n) (S.im_z n u) (Z n ω)
    have hq := perturbed_dyson_ii_q (S.symm_B n) (S.symm_A n) (S.im_z n u) (Z n ω)
    have hres := perturbed_dyson_ii (S.symm_B n) (S.symm_A n) (S.im_z n u) (Z n ω)
    set m := mn (B n) (A n) (z n u) (Z n ω)
    set q := qn (B n) (A n) (z n u) (Z n ω)
    have hqT : phi (A n) m - q = T2T B A z Z n u ω := hq
    -- `‖M^‖ ≤ 2K'`
    have hE : ‖(phi (A n) m - q) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖ ≤ 1 / (2 * K') := by
      rw [norm_smul, hqT]
      exact (mul_le_of_le_one_right (norm_nonneg _) matrix_identity_norm_le_one).trans hb'
    have hP := inv_perturb hU2 hK0 hev.1 hE
    have e : cx (B n) + (q - z n u) • 1 + (phi (A n) m - q) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ) =
        cx (B n) + (phi (A n) m - z n u) • 1 := by
      rw [add_assoc, ← add_smul]; congr 2; ring
    rw [e] at hP
    have hMh : ‖Mof (B n) (z n u) (phi (A n) m)‖ ≤ 2 * K' := hP.2.1
    -- the trace `n⁻¹ Tr(M~ M^)`
    have ht : ‖ninv (Fin n) * Matrix.trace (Mof (B n) (z n u) q * Mof (B n) (z n u) (phi (A n) m))‖ ≤
        2 * K * K' ^ 2 := by
      rw [norm_mul, norm_ninv_fin]
      have h4 := norm_trace_le (Mof (B n) (z n u) q * Mof (B n) (z n u) (phi (A n) m))
      rw [Fintype.card_fin] at h4
      have h5 : ‖Mof (B n) (z n u) q * Mof (B n) (z n u) (phi (A n) m)‖ ≤ K' * (2 * K') :=
        (norm_mul_le _ _).trans (mul_le_mul hev.1 hMh (norm_nonneg _) hK0.le)
      have hp := S.aspect n
      calc (n : ℝ)⁻¹ * ‖Matrix.trace (Mof (B n) (z n u) q * Mof (B n) (z n u) (phi (A n) m))‖
          ≤ (n : ℝ)⁻¹ * ((K * n) * (K' * (2 * K'))) := by
            gcongr
            exact h4.trans (mul_le_mul hp h5 (norm_nonneg _) (by positivity))
        _ = 2 * K * K' ^ 2 := by field_simp
    have hT1e : ninv (Fin n) * Matrix.trace (Mof (B n) (z n u) q *
        blk11 (Ups (B n) (A n) (z n u) (Z n ω))) = T1T B A z Z n u ω := rfl
    have hT2e : ninv (Fin n) * Matrix.trace (cx (A n) * Rof (A n) m *
        blk22 (Ups (B n) (A n) (z n u) (Z n ω))) = T2T B A z Z n u ω := rfl
    rw [hT1e, hT2e] at hres
    rw [hres, hqT]
    have hT2n := norm_nonneg (T2T B A z Z n u ω)
    have hT1n := norm_nonneg (T1T B A z Z n u ω)
    calc ‖T2T B A z Z n u ω * (ninv (Fin n) * Matrix.trace (Mof (B n) (z n u) q *
            Mof (B n) (z n u) (phi (A n) m))) - T1T B A z Z n u ω‖ + ‖T2T B A z Z n u ω‖
        ≤ ‖T2T B A z Z n u ω‖ * (2 * K * K' ^ 2) + ‖T1T B A z Z n u ω‖ +
            ‖T2T B A z Z n u ω‖ := by
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          gcongr
      _ ≤ (1 + 2 * K * K' ^ 2) * (‖T1T B A z Z n u ω‖ + ‖T2T B A z Z n u ω‖) := by
          have : 0 ≤ 2 * K * K' ^ 2 := by positivity
          nlinarith

end Weights

/-! ### Polynomial smallness of the control profile -/

/-- Height, imaginary-part, entry, and initial error bounds imply the stated
polynomial estimate for the improved control profile. -/
theorem Phi_le_of_domain {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ)
    (χ : ℕ → ℝ) {τ cχ δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, 0 ≤ im_m n u ∧ im_m n u ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-cχ))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ φ n u ∧ φ n u ≤ (n : ℝ) ^ δ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ u,
      PhiT z im_m φ χ n u ≤ (n : ℝ) ^ (-(min cχ (τ / 2) - 4 * δ₀)) := by
  set M := min cχ (τ / 2)
  set c0 := 8 * (1 + √(Cm + 1))
  filter_upwards [hη, hχ, hφ, eventually_le_rpow c0 (half_pos hδ₀), eventually_one_le_natCast]
    with n hηn hχn hφn hc0 hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hd : (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := Real.one_le_rpow hn hδ₀.le
  obtain ⟨hφ0, hφ1⟩ := hφn u
  obtain ⟨hm0, hm1⟩ := hm n u
  have hηp : 0 < (n : ℝ) ^ (-1 + τ) := Real.rpow_pos_of_pos hn0 _
  have hη' := hηn u
  have hzp : 0 < (z n u).im := lt_of_lt_of_le hηp hη'
  -- `(1+φ)³ ≤ 8 n^{3δ₀}`
  have hA : (1 + φ n u) ^ 3 ≤ 8 * (n : ℝ) ^ (3 * δ₀) := by
    have h1 : 1 + φ n u ≤ 2 * (n : ℝ) ^ δ₀ := by linarith
    have e : (n : ℝ) ^ (3 * δ₀) = ((n : ℝ) ^ δ₀) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
    calc (1 + φ n u) ^ 3 ≤ (2 * (n : ℝ) ^ δ₀) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
      _ = 8 * (n : ℝ) ^ (3 * δ₀) := by rw [e]; ring
  -- `ϱ² ≤ (C+1) n^{δ₀-τ}`
  have hR2 : rho2 z im_m φ n u ≤ (Cm + 1) * (n : ℝ) ^ (δ₀ - τ) := by
    unfold rho2 nrho
    have h1 : im_m n u + φ n u ≤ (Cm + 1) * (n : ℝ) ^ δ₀ := by nlinarith
    have e : (n : ℝ) ^ (δ₀ - τ) = (n : ℝ)⁻¹ * (n : ℝ) ^ δ₀ / (n : ℝ) ^ (-1 + τ) := by
      rw [Real.rpow_sub hn0, Real.rpow_add hn0, Real.rpow_neg_one]
      field_simp
    rw [e]
    calc (n : ℝ)⁻¹ * ((im_m n u + φ n u) / (z n u).im)
        ≤ (n : ℝ)⁻¹ * ((Cm + 1) * (n : ℝ) ^ δ₀ / (n : ℝ) ^ (-1 + τ)) := by
          gcongr
      _ = (Cm + 1) * ((n : ℝ)⁻¹ * (n : ℝ) ^ δ₀ / (n : ℝ) ^ (-1 + τ)) := by ring
  -- `ϱ ≤ √(C+1) n^{δ₀/2 - M}`
  have hR : rr z im_m φ n u ≤ √(Cm + 1) * (n : ℝ) ^ (δ₀ / 2 - M) := by
    unfold rr
    have e : √((n : ℝ) ^ (δ₀ - τ)) = (n : ℝ) ^ ((δ₀ - τ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; ring_nf
    calc √(rho2 z im_m φ n u) ≤ √((Cm + 1) * (n : ℝ) ^ (δ₀ - τ)) := Real.sqrt_le_sqrt hR2
      _ = √(Cm + 1) * (n : ℝ) ^ ((δ₀ - τ) / 2) := by
          rw [Real.sqrt_mul (by linarith), e]
      _ ≤ √(Cm + 1) * (n : ℝ) ^ (δ₀ / 2 - M) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by
            have : M ≤ τ / 2 := min_le_right _ _
            linarith)) (Real.sqrt_nonneg _)
  -- `χ ≤ n^{δ₀/2 - M}`
  have hX : χ n ≤ (n : ℝ) ^ (δ₀ / 2 - M) :=
    hχn.2.trans (Real.rpow_le_rpow_of_exponent_le hn (by
      have : M ≤ cχ := min_le_left _ _
      linarith))
  have hS : χ n + rr z im_m φ n u ≤ (1 + √(Cm + 1)) * (n : ℝ) ^ (δ₀ / 2 - M) := by
    linarith
  have hB0 : 0 ≤ χ n + rr z im_m φ n u := by
    have : 0 ≤ rr z im_m φ n u := Real.sqrt_nonneg _
    linarith [hχn.1]
  have e1 : (n : ℝ) ^ (3 * δ₀) * (n : ℝ) ^ (δ₀ / 2 - M) =
      (n : ℝ) ^ (-(M - 4 * δ₀)) * (n : ℝ) ^ (-(δ₀ / 2)) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; ring_nf
  have hc1 : c0 * (n : ℝ) ^ (-(δ₀ / 2)) ≤ 1 := by
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn0 _)]
    exact hc0
  have hpos : 0 ≤ (n : ℝ) ^ (-(M - 4 * δ₀)) := (Real.rpow_pos_of_pos hn0 _).le
  unfold PhiT
  calc (1 + φ n u) ^ 3 * (χ n + rr z im_m φ n u)
      ≤ (8 * (n : ℝ) ^ (3 * δ₀)) * ((1 + √(Cm + 1)) * (n : ℝ) ^ (δ₀ / 2 - M)) :=
        mul_le_mul hA hS hB0 (by positivity)
    _ = c0 * ((n : ℝ) ^ (3 * δ₀) * (n : ℝ) ^ (δ₀ / 2 - M)) := by ring
    _ = (n : ℝ) ^ (-(M - 4 * δ₀)) * (c0 * (n : ℝ) ^ (-(δ₀ / 2))) := by rw [e1]; ring
    _ ≤ (n : ℝ) ^ (-(M - 4 * δ₀)) * 1 := mul_le_mul_of_nonneg_left hc1 hpos
    _ = (n : ℝ) ^ (-(M - 4 * δ₀)) := mul_one _

/-! ### Residual bounds for the deterministic equivalent -/

section ModelForm
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- Under the model, bounded entry, and height assumptions, the scalar equation
and auxiliary scalar residuals are dominated by the squared control profile
on the event bounding both perturbed inverse norms. -/
theorem Model.residual_bounds (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀) {K' : ℝ} (hK' : 1 ≤ K') :
    SDom μ (fun n u ω => if ‖MtT B A z Z n u ω‖ ≤ K' ∧ ‖RtT B A z Z n u ω‖ ≤ K' then
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖
        else 0)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2) := by
  have S := H.standing (μ := μ)
  have Q : QAss μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * K ^ 11) χ C4 cχ (4 * K) :=
    { std := S, ent := E, one_le_KL := by linarith [H.one_le], norm_L0 := H.norm_L0
      rho_le := hρ, small := hs, eta := hη1 }
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨E.χ_nonneg n, h⟩
  have hφ' : ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ φ n u ∧ φ n u ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [hφ] with n h u using ⟨H.phi_nonneg n u, h u⟩
  have hΦ := Phi_le_of_domain z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ hδ₀ hCm hη
    (fun n u => ⟨(S.im_m_pos n u).le, hm n u⟩) hχ' hφ'
  exact Q.residual_bounds (fun n u => H.nonempty u) hK' (by linarith) hΦ

end ModelForm

end AnisotropicLocalLaws
