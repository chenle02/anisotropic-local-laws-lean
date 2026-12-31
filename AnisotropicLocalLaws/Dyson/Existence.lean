import AnisotropicLocalLaws.Dyson.Denominators
import AnisotropicLocalLaws.Stieltjes.HerglotzRepresentation

/-! # Existence and Stieltjes representation of the scalar Dyson solution

`sDyson` is constructed as the limit of iterates of the scalar Dyson map.
`sDyson_spec` gives its equation, positivity, and norm bounds on the upper half-plane.
`sDyson_differentiableOn` proves holomorphy, and tail estimates control its imaginary part.
`globalDysonExistence` gives a compactly supported probability measure via Herglotz representation.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace AnisotropicLocalLaws.DysonExistence

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.EdgeKernel AnisotropicLocalLaws.Denominators
open AnisotropicLocalLaws.EdgeBranch (pC)

section Map

variable {κ ι : Type*} [Fintype κ] [Fintype ι] (N : ℝ) (v : ι → ℝ) (d : κ → ℝ)

/-- The scalar Dyson map `F_z(s) = P_B(z - q_A(s))`. -/
def Fz (z s : ℂ) : ℂ := pC N v (z - cQA N d s)

/-- The iterates `s_0 = i`, `s_{n+1} = F_z(s_n)`. -/
def iter (z : ℂ) : ℕ → ℂ
  | 0 => Complex.I
  | n + 1 => Fz N v d z (iter z n)

/-- `α̃(w) = N⁻¹ ∑ 1/|v_j - w|²`. -/
def alphaT (w : ℂ) : ℝ := N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2

/-- `β̃(s) = N⁻¹ ∑ d_i²/|1 + d_i s|²`. -/
def betaT (s : ℂ) : ℝ := N⁻¹ * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2

/-- The bound `Q_c = N⁻¹ ∑ (2|d_i| + 4 c d_i²)` for `|q_A|` on the horodisk. -/
def qBound (c : ℝ) : ℝ := N⁻¹ * ∑ i, (2 * |d i| + 4 * c * d i ^ 2)

variable {N v d}

/-- The iterates are the scalar Dyson map applied. -/
theorem iter_succ (z : ℂ) (n : ℕ) : iter N v d z (n + 1) = Fz N v d z (iter N v d z n) := rfl

/-- The iterates start at `s_0 = i`. -/
theorem iter_zero (z : ℂ) : iter N v d z 0 = Complex.I := rfl

omit [Fintype ι] in
/-- `Im(z - q_A(s)) = Im z + β̃(s) Im s`. -/
theorem w_im {z s : ℂ} (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) :
    (z - cQA N d s).im = z.im + betaT N d s * s.im := by
  rw [Complex.sub_im, im_cQA N d hp, betaT]; ring

/-- `Im F_z(s) = α̃(w)(Im z + β̃(s) Im s)`. -/
theorem Fz_im {z s : ℂ} (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) :
    (Fz N v d z s).im = alphaT N v (z - cQA N d s) * (z.im + betaT N d s * s.im) := by
  rw [Fz, im_pC, w_im hp, alphaT]

omit [Fintype κ] in
/-- `α̃ ≥ 0`. -/
theorem alphaT_nonneg (hN : 0 < N) (w : ℂ) : 0 ≤ alphaT N v w := by
  unfold alphaT; positivity

omit [Fintype ι] in
/-- `β̃ ≥ 0`. -/
theorem betaT_nonneg (hN : 0 < N) (s : ℂ) : 0 ≤ betaT N d s := by
  unfold betaT; positivity

omit [Fintype κ] [Fintype ι] in
/-- `|v_j - w| ≥ Im w`. -/
theorem im_le_norm_sub (j : ι) (w : ℂ) : w.im ≤ ‖(v j : ℂ) - w‖ := by
  have := Complex.abs_im_le_norm ((v j : ℂ) - w)
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
  exact (le_abs_self _).trans this

omit [Fintype κ] in
/-- `α̃(w) ≥ N⁻¹/|v_j - w|²` for one `j`. -/
theorem alphaT_ge (hN : 0 < N) (j : ι) (w : ℂ) :
    N⁻¹ * (1 / ‖(v j : ℂ) - w‖ ^ 2) ≤ alphaT N v w := by
  unfold alphaT
  gcongr
  exact Finset.single_le_sum (f := fun j => 1 / ‖(v j : ℂ) - w‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ j)

omit [Fintype κ] in
/-- `α̃(w) ≤ (p/N)/ρ²` when every `|v_j - w| ≥ ρ > 0`. -/
theorem alphaT_le (hN : 0 < N) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ j, ρ ≤ ‖(v j : ℂ) - w‖) :
    alphaT N v w ≤ (Fintype.card ι : ℝ) / N / ρ ^ 2 := by
  unfold alphaT
  have : ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2 ≤ ∑ _j : ι, 1 / ρ ^ 2 :=
    Finset.sum_le_sum fun j _ => by gcongr; exact h j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  calc N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2 ≤ N⁻¹ * ((Fintype.card ι : ℝ) * (1 / ρ ^ 2)) := by
        gcongr
    _ = _ := by field_simp

omit [Fintype κ] in
/-- `|P_B(w)| ≤ |N|⁻¹ ∑ 1/|v_j - w|`. -/
theorem norm_pC_le_sum (w : ℂ) : ‖pC N v w‖ ≤ |N|⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖ := by
  unfold pC
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_inv, one_div]

omit [Fintype κ] in
/-- `|P_B(w)| ≤ (p/N)/Im w`. -/
theorem norm_pC_le (hN : 0 < N) {w : ℂ} (hw : 0 < w.im) :
    ‖pC N v w‖ ≤ (Fintype.card ι : ℝ) / N / w.im := by
  refine (norm_pC_le_sum w).trans ?_
  rw [abs_of_pos hN]
  have : ∑ j, 1 / ‖(v j : ℂ) - w‖ ≤ ∑ _j : ι, 1 / w.im :=
    Finset.sum_le_sum fun j _ => by gcongr; exact im_le_norm_sub j w
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  calc N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖ ≤ N⁻¹ * ((Fintype.card ι : ℝ) * (1 / w.im)) := by gcongr
    _ = _ := by field_simp

omit [Fintype κ] in
/-- Cauchy-Schwarz: `|P_B(w)|² ≤ (p/N) α̃(w)`. -/
theorem norm_pC_sq_le (hN : 0 < N) (w : ℂ) :
    ‖pC N v w‖ ^ 2 ≤ (Fintype.card ι : ℝ) / N * alphaT N v w := by
  have h1 := norm_pC_le_sum (N := N) (v := v) w
  rw [abs_of_pos hN] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
    (fun j => 1 / ‖(v j : ℂ) - w‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  have e : ∀ j, (1 / ‖(v j : ℂ) - w‖) ^ 2 = 1 / ‖(v j : ℂ) - w‖ ^ 2 := fun j => by ring
  simp only [e] at h2
  have h0 : 0 ≤ ∑ j, 1 / ‖(v j : ℂ) - w‖ := by positivity
  calc ‖pC N v w‖ ^ 2 ≤ (N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = N⁻¹ ^ 2 * (∑ j, 1 / ‖(v j : ℂ) - w‖) ^ 2 := by ring
    _ ≤ N⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2) := by gcongr
    _ = _ := by unfold alphaT; field_simp

end Map

/-! ### The horodisk: `F_z` maps `ℂ⁺` into `{|u|² ≤ c Im u}` -/

section Horo

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-- The scalar Dyson map preserves the upper half-plane when z lies there. -/
theorem Fz_im_pos [Nonempty ι] (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (hs : 0 < s.im) :
    0 < (Fz N v d z s).im := by
  obtain ⟨hp, hq⟩ := denominators_of_im hN v d hz hs
  rw [Fz_im hp]
  set j := Classical.arbitrary ι
  have ha := alphaT_ge (v := v) hN j (z - cQA N d s)
  have h1 : 0 < N⁻¹ * (1 / ‖(v j : ℂ) - (z - cQA N d s)‖ ^ 2) := by
    have := norm_pos_iff.mpr (hq j)
    positivity
  have hb := betaT_nonneg (d := d) hN s
  have : 0 < z.im + betaT N d s * s.im := by positivity
  exact mul_pos (lt_of_lt_of_le h1 ha) this

/-- **The horodisk bound**: `|F_z(s)|² η ≤ (p/N) Im F_z(s)` for `Im z ≥ η > 0`. -/
theorem Fz_horo (hN : 0 < N) {z s : ℂ} {η : ℝ} (hη : 0 < η) (hz : η ≤ z.im)
    (hs : 0 < s.im) :
    ‖Fz N v d z s‖ ^ 2 * η ≤ (Fintype.card ι : ℝ) / N * (Fz N v d z s).im := by
  obtain ⟨hp, -⟩ := denominators_of_im hN v d (lt_of_lt_of_le hη hz) hs
  have h1 := norm_pC_sq_le (v := v) hN (z - cQA N d s)
  rw [Fz_im hp]
  have ha := alphaT_nonneg (v := v) hN (z - cQA N d s)
  have hb := betaT_nonneg (d := d) hN s
  have hp0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / N := by positivity
  have h2 : alphaT N v (z - cQA N d s) * η
      ≤ alphaT N v (z - cQA N d s) * (z.im + betaT N d s * s.im) := by
    gcongr; nlinarith
  calc ‖Fz N v d z s‖ ^ 2 * η ≤ (Fintype.card ι : ℝ) / N * alphaT N v (z - cQA N d s) * η :=
        by gcongr; exact h1
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- **One term of `q_A` on the horodisk**: `|a/(1 + a u)| ≤ 2|a| + 4 c a²` when
`Im u > 0` and `|u|² ≤ c Im u`. -/
theorem term_le {u : ℂ} (hu : 0 < u.im) {c : ℝ} (hc : 0 ≤ c) (h : ‖u‖ ^ 2 ≤ c * u.im)
    (a : ℝ) : ‖(a : ℂ) / (1 + (a : ℂ) * u)‖ ≤ 2 * |a| + 4 * c * a ^ 2 := by
  have hca : 0 ≤ 4 * c * a ^ 2 := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  by_cases h1 : |a| * ‖u‖ ≤ 1 / 2
  · have h2 : 1 / 2 ≤ ‖1 + (a : ℂ) * u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((a : ℂ) * u))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs] at this
      linarith
    calc |a| / ‖1 + (a : ℂ) * u‖ ≤ |a| / (1 / 2) := by gcongr
      _ = 2 * |a| := by ring
      _ ≤ _ := by linarith
  · replace h1 := not_le.mp h1
    have ha : 0 < |a| := by
      by_contra h0
      have : |a| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg a)
      rw [this, zero_mul] at h1; linarith
    have h2 : |a| * u.im ≤ ‖1 + (a : ℂ) * u‖ := by
      have := Complex.abs_im_le_norm (1 + (a : ℂ) * u)
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul] at this
      rwa [abs_mul, abs_of_pos hu] at this
    have h3 : 1 ≤ 4 * c * a ^ 2 * u.im := by
      have e : (|a| * ‖u‖) ^ 2 = a ^ 2 * ‖u‖ ^ 2 := by rw [mul_pow, sq_abs]
      have h4 : 1 / 4 < a ^ 2 * ‖u‖ ^ 2 := by
        rw [← e]; nlinarith
      nlinarith [sq_nonneg a]
    have hpos : 0 < |a| * u.im := mul_pos ha hu
    calc |a| / ‖1 + (a : ℂ) * u‖ ≤ |a| / (|a| * u.im) := by gcongr
      _ = 1 / u.im := by field_simp
      _ ≤ 4 * c * a ^ 2 := by rw [div_le_iff₀ hu]; linarith
      _ ≤ _ := by linarith [abs_nonneg a]

omit [Fintype ι] in
/-- `|q_A(u)| ≤ Q_c` on the horodisk `|u|² ≤ c Im u`. -/
theorem cQA_le (hN : 0 < N) {u : ℂ} (hu : 0 < u.im) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖u‖ ^ 2 ≤ c * u.im) : ‖cQA N d u‖ ≤ qBound N d c := by
  unfold cQA qBound
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  gcongr
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => term_le hu hc h (d i))

omit [Fintype ι] in
/-- `Q_c ≥ 0`. -/
theorem qBound_nonneg (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ qBound N d c := by
  unfold qBound; positivity

omit [Fintype ι] in
/-- `β̃(s) Im s = -Im q_A(s) ≤ |q_A(s)|`. -/
theorem betaT_mul_le {s : ℂ} (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) :
    betaT N d s * s.im ≤ ‖cQA N d s‖ := by
  have := im_cQA N d hp
  have h2 := Complex.abs_im_le_norm (cQA N d s)
  rw [this, abs_neg] at h2
  unfold betaT
  exact (le_abs_self _).trans h2

end Horo

/-! ### Uniform bounds on the iterates and the contraction -/

section Contraction

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The aspect ratio `y = p/N`. -/
def yA (N : ℝ) (_v : ι → ℝ) : ℝ := (Fintype.card ι : ℝ) / N

/-- The horodisk constant `c = y/η₁ + 1`. -/
def cH (N : ℝ) (v : ι → ℝ) (η₁ : ℝ) : ℝ := yA N v / η₁ + 1

/-- The norm bound `B = max 1 (y/η₁)`. -/
def cB (N : ℝ) (v : ι → ℝ) (η₁ : ℝ) : ℝ := max 1 (yA N v / η₁)

/-- The bound `Q = Q_c` for `|q_A|` along the iterates. -/
def cQ (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (η₁ : ℝ) : ℝ := qBound N d (cH N v η₁)

/-- `V = ∑ |v_j|`. -/
def sizeV (v : ι → ℝ) : ℝ := ∑ j, |v j|

/-- The lower bound `L = η₁/(N (V + Z + Q)²)` for `Im s_n`, `n ≥ 1`. -/
def cL (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (η₁ Z : ℝ) : ℝ :=
  η₁ / (N * (sizeV v + Z + cQ N v d η₁) ^ 2)

/-- The contraction ratio `r = Q/(η₁ + Q) < 1`. -/
def cR (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (η₁ : ℝ) : ℝ := cQ N v d η₁ / (η₁ + cQ N v d η₁)

/-- The geometric constant `C = B √((B + 1)²/L)`. -/
def cC (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (η₁ Z : ℝ) : ℝ :=
  cB N v η₁ * Real.sqrt ((cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z)

variable {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

omit [Fintype κ] in
/-- `y ≥ 0`. -/
theorem yA_nonneg (hN : 0 < N) : 0 ≤ yA N v := by unfold yA; positivity

omit [Fintype κ] in
/-- `c ≥ 1`. -/
theorem one_le_cH (hN : 0 < N) {η₁ : ℝ} (hη₁ : 0 < η₁) : 1 ≤ cH N v η₁ := by
  have := yA_nonneg (v := v) hN
  unfold cH; have : 0 ≤ yA N v / η₁ := by positivity
  linarith

/-- `Q ≥ 0`. -/
theorem cQ_nonneg (hN : 0 < N) {η₁ : ℝ} (hη₁ : 0 < η₁) : 0 ≤ cQ N v d η₁ :=
  qBound_nonneg hN (le_trans zero_le_one (one_le_cH hN hη₁))

/-- `0 ≤ r < 1`. -/
theorem cR_lt_one (hN : 0 < N) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    0 ≤ cR N v d η₁ ∧ cR N v d η₁ < 1 := by
  have := cQ_nonneg (v := v) (d := d) hN hη₁
  unfold cR
  exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

omit [Fintype κ] in
/-- `|v_j| ≤ V`. -/
theorem abs_v_le (j : ι) : |v j| ≤ sizeV v :=
  Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-- **Uniform bounds on the iterates** on `Im z ≥ η₁`, `‖z‖ ≤ Z`: `Im s_n > 0`,
`|s_n|² ≤ c Im s_n`, `|s_n| ≤ B`, and `Im s_{n+1} ≥ L`. -/
theorem iter_bounds [Nonempty ι] (hN : 0 < N) (z : ℂ) {η₁ Z : ℝ} (hη₁ : 0 < η₁)
    (hz : η₁ ≤ z.im) (hZ : ‖z‖ ≤ Z) (n : ℕ) :
    (0 < (iter N v d z n).im ∧ ‖iter N v d z n‖ ^ 2 ≤ cH N v η₁ * (iter N v d z n).im ∧
      ‖iter N v d z n‖ ≤ cB N v η₁) ∧ cL N v d η₁ Z ≤ (iter N v d z (n + 1)).im := by
  have hz0 : 0 < z.im := lt_of_lt_of_le hη₁ hz
  have hy := yA_nonneg (v := v) hN
  have hc1 := one_le_cH (v := v) hN hη₁
  have base : ∀ k, 0 < (iter N v d z k).im ∧
      ‖iter N v d z k‖ ^ 2 ≤ cH N v η₁ * (iter N v d z k).im ∧ ‖iter N v d z k‖ ≤ cB N v η₁ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [iter_zero], by simp [iter_zero]; linarith, by simp [iter_zero, cB]⟩
    | succ k ih =>
      rw [iter_succ]
      set s := iter N v d z k
      have hpos := Fz_im_pos (v := v) (d := d) hN hz0 ih.1
      have hh := Fz_horo (v := v) (d := d) hN hη₁ hz ih.1
      obtain ⟨hp, -⟩ := denominators_of_im hN v d hz0 ih.1
      refine ⟨hpos, ?_, ?_⟩
      · have e : (Fintype.card ι : ℝ) / N = yA N v := rfl
        rw [e] at hh
        have h1 : ‖Fz N v d z s‖ ^ 2 ≤ yA N v / η₁ * (Fz N v d z s).im := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hη₁]; linarith
        unfold cH; nlinarith
      · have hw : η₁ ≤ (z - cQA N d s).im := by
          rw [w_im hp]
          have := betaT_nonneg (d := d) hN s
          nlinarith [ih.1]
        have := norm_pC_le (v := v) hN (lt_of_lt_of_le hη₁ hw)
        refine this.trans ?_
        refine le_trans ?_ (le_max_right _ _)
        exact div_le_div_of_nonneg_left (by positivity) hη₁ hw
  refine ⟨base n, ?_⟩
  obtain ⟨h0, hh, -⟩ := base n
  set s := iter N v d z n
  rw [iter_succ]
  obtain ⟨hp, hq⟩ := denominators_of_im hN v d hz0 h0
  have hQ := cQA_le (d := d) hN h0 (le_trans zero_le_one hc1) hh
  set j := Classical.arbitrary ι
  set w := z - cQA N d s
  have hT : ‖(v j : ℂ) - w‖ ≤ sizeV v + Z + cQ N v d η₁ := by
    have e : (v j : ℂ) - w = (v j : ℂ) - z + cQA N d s := by
      rw [show w = z - cQA N d s from rfl]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_sub_le (v j : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := abs_v_le (v := v) j
    have : cQ N v d η₁ = qBound N d (cH N v η₁) := rfl
    linarith
  have hpos : 0 < ‖(v j : ℂ) - w‖ := norm_pos_iff.mpr (hq j)
  have ha := alphaT_ge (v := v) hN j w
  have hb := betaT_nonneg (d := d) hN s
  rw [Fz_im hp]
  have hα0 := alphaT_nonneg (v := v) hN w
  have hstep : alphaT N v w * η₁ ≤ alphaT N v w * (z.im + betaT N d s * s.im) := by
    gcongr; nlinarith
  refine le_trans ?_ hstep
  calc cL N v d η₁ Z = N⁻¹ * (1 / (sizeV v + Z + cQ N v d η₁) ^ 2) * η₁ := by
        unfold cL; field_simp
    _ ≤ N⁻¹ * (1 / ‖(v j : ℂ) - w‖ ^ 2) * η₁ := by gcongr
    _ ≤ alphaT N v w * η₁ := by gcongr

/-- `L > 0`. -/
theorem cL_pos (hN : 0 < N) {η₁ Z : ℝ} (hη₁ : 0 < η₁) (hZ : 0 < Z) : 0 < cL N v d η₁ Z := by
  have h1 : 0 ≤ sizeV v := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h2 := cQ_nonneg (v := v) (d := d) hN hη₁
  have : 0 < sizeV v + Z + cQ N v d η₁ := by linarith
  unfold cL; positivity

end Contraction

/-! ### The contraction step -/

section Step

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-- The `A`-block kernel `L(s, s') = N⁻¹ ∑ d_i²/((1 + d_i s)(1 + d_i s'))`. -/
def lKer (N : ℝ) (d : κ → ℝ) (s s2 : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ i, (d i : ℂ) ^ 2 / ((1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s2))

omit [Fintype ι] in
/-- `w(s) - w(s') = (s - s') L(s, s')`. -/
theorem w_sub (z : ℂ) {s s2 : ℂ} (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0)
    (hp2 : ∀ i, 1 + (d i : ℂ) * s2 ≠ 0) :
    (z - cQA N d s) - (z - cQA N d s2) = (s - s2) * lKer N d s s2 := by
  unfold cQA lKer
  rw [show z - (N : ℂ)⁻¹ * ∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)
      - (z - (N : ℂ)⁻¹ * ∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s2))
      = (N : ℂ)⁻¹ * ∑ i, ((d i : ℂ) / (1 + (d i : ℂ) * s2) - (d i : ℂ) / (1 + (d i : ℂ) * s))
      by rw [Finset.sum_sub_distrib]; ring]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hp i
  have h2 := hp2 i
  field_simp
  ring

omit [Fintype κ] in
/-- Cauchy-Schwarz for the `B`-block kernel: `|K|² ≤ α̃(w) α̃(w')`. -/
theorem pKernel_sq_le (hN : 0 < N) (w w2 : ℂ) :
    ‖pKernel N v w w2‖ ^ 2 ≤ alphaT N v w * alphaT N v w2 := by
  unfold pKernel
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have h1 : ‖∑ j, (((v j : ℂ) - w) * ((v j : ℂ) - w2))⁻¹‖
      ≤ ∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w2‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_inv, norm_mul]; field_simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => 1 / ‖(v j : ℂ) - w‖) (fun j => 1 / ‖(v j : ℂ) - w2‖)
  have e1 : ∀ j, (1 / ‖(v j : ℂ) - w‖) ^ 2 = 1 / ‖(v j : ℂ) - w‖ ^ 2 := fun j => by ring
  have e2 : ∀ j, (1 / ‖(v j : ℂ) - w2‖) ^ 2 = 1 / ‖(v j : ℂ) - w2‖ ^ 2 := fun j => by ring
  simp only [e1, e2] at h2
  calc (N⁻¹ * ‖∑ j, (((v j : ℂ) - w) * ((v j : ℂ) - w2))⁻¹‖) ^ 2
      ≤ (N⁻¹ * ∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w2‖)) ^ 2 := by
        gcongr
    _ = N⁻¹ ^ 2 * (∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w2‖)) ^ 2 := by ring
    _ ≤ N⁻¹ ^ 2 * ((∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2) * ∑ j, 1 / ‖(v j : ℂ) - w2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by unfold alphaT; ring

omit [Fintype ι] in
/-- Cauchy-Schwarz for the `A`-block kernel: `|L|² ≤ β̃(s) β̃(s')`. -/
theorem lKer_sq_le (hN : 0 < N) (s s2 : ℂ) :
    ‖lKer N d s s2‖ ^ 2 ≤ betaT N d s * betaT N d s2 := by
  unfold lKer
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have h1 : ‖∑ i, (d i : ℂ) ^ 2 / ((1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s2))‖
      ≤ ∑ i, (|d i| / ‖1 + (d i : ℂ) * s‖) * (|d i| / ‖1 + (d i : ℂ) * s2‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |d i| / ‖1 + (d i : ℂ) * s‖) (fun i => |d i| / ‖1 + (d i : ℂ) * s2‖)
  have e1 : ∀ i, (|d i| / ‖1 + (d i : ℂ) * s‖) ^ 2 = d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 :=
    fun i => by rw [div_pow, sq_abs]
  have e2 : ∀ i, (|d i| / ‖1 + (d i : ℂ) * s2‖) ^ 2 = d i ^ 2 / ‖1 + (d i : ℂ) * s2‖ ^ 2 :=
    fun i => by rw [div_pow, sq_abs]
  simp only [e1, e2] at h2
  calc (N⁻¹ * ‖∑ i, (d i : ℂ) ^ 2 / ((1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s2))‖) ^ 2
      ≤ (N⁻¹ * ∑ i, (|d i| / ‖1 + (d i : ℂ) * s‖) * (|d i| / ‖1 + (d i : ℂ) * s2‖)) ^ 2 := by
        gcongr
    _ = N⁻¹ ^ 2 * (∑ i, (|d i| / ‖1 + (d i : ℂ) * s‖)
          * (|d i| / ‖1 + (d i : ℂ) * s2‖)) ^ 2 := by ring
    _ ≤ N⁻¹ ^ 2 * ((∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2)
          * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by unfold betaT; ring

/-- `α̃(w) Y ≤ r Im F` for `Y = β̃(s) Im s ≤ X`, `Im z ≥ η₁`. -/
theorem alpha_Y_le (hN : 0 < N) {z s : ℂ} {η₁ X : ℝ} (hη₁ : 0 < η₁) (hz : η₁ ≤ z.im)
    (hs : 0 < s.im) (hX : betaT N d s * s.im ≤ X) :
    alphaT N v (z - cQA N d s) * (betaT N d s * s.im) ≤ X / (η₁ + X) * (Fz N v d z s).im := by
  obtain ⟨hp, -⟩ := denominators_of_im hN v d (lt_of_lt_of_le hη₁ hz) hs
  rw [Fz_im hp]
  set Y := betaT N d s * s.im
  set a := alphaT N v (z - cQA N d s)
  have hY : 0 ≤ Y := mul_nonneg (betaT_nonneg hN s) hs.le
  have ha : 0 ≤ a := alphaT_nonneg hN _
  have r1 := AnisotropicLocalLaws.GlobalSolution.ratio_le Y z.im η₁ X hY hX hη₁ hz
  have hp0 : 0 < z.im + Y := by linarith
  have e : a * Y = Y / (z.im + Y) * (a * (z.im + Y)) := by field_simp
  rw [e]
  have : 0 ≤ a * (z.im + Y) := by positivity
  calc Y / (z.im + Y) * (a * (z.im + Y)) ≤ X / (η₁ + X) * (a * (z.im + Y)) := by gcongr
    _ = _ := by ring

/-- **The contraction step**: in `|s - s'|²/(Im s Im s')`, the scalar Dyson map contracts
by `(X/(η₁ + X))²` when `β̃ Im s, β̃ Im s' ≤ X` and `Im z ≥ η₁`. -/
theorem step (hN : 0 < N) {z s s2 : ℂ} {η₁ X δ : ℝ} (hη₁ : 0 < η₁) (hz : η₁ ≤ z.im)
    (hs : 0 < s.im) (hs2 : 0 < s2.im) (hX : betaT N d s * s.im ≤ X)
    (hX2 : betaT N d s2 * s2.im ≤ X) (hδ0 : 0 ≤ δ)
    (hδ : ‖s - s2‖ ^ 2 ≤ δ * (s.im * s2.im)) :
    ‖Fz N v d z s - Fz N v d z s2‖ ^ 2
      ≤ δ * (X / (η₁ + X)) ^ 2 * ((Fz N v d z s).im * (Fz N v d z s2).im) := by
  have hz0 : 0 < z.im := lt_of_lt_of_le hη₁ hz
  obtain ⟨hp, hq⟩ := denominators_of_im hN v d hz0 hs
  obtain ⟨hp2, hq2⟩ := denominators_of_im hN v d hz0 hs2
  set w := z - cQA N d s
  set w2 := z - cQA N d s2
  have hdiff : Fz N v d z s - Fz N v d z s2 = (s - s2) * lKer N d s s2 * pKernel N v w w2 := by
    unfold Fz
    rw [pC_sub hq hq2, w_sub z hp hp2]
  have hK := pKernel_sq_le (v := v) hN w w2
  have hL := lKer_sq_le (d := d) hN s s2
  have ha := alphaT_nonneg (v := v) hN w
  have ha2 := alphaT_nonneg (v := v) hN w2
  have hb := betaT_nonneg (d := d) hN s
  have hb2 := betaT_nonneg (d := d) hN s2
  have r1 := alpha_Y_le (v := v) hN hη₁ hz hs hX
  have r2 := alpha_Y_le (v := v) hN hη₁ hz hs2 hX2
  have hY : 0 ≤ alphaT N v w * (betaT N d s * s.im) := by positivity
  have hY2 : 0 ≤ alphaT N v w2 * (betaT N d s2 * s2.im) := by positivity
  rw [hdiff, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖s - s2‖ ^ 2 * ‖lKer N d s s2‖ ^ 2 * ‖pKernel N v w w2‖ ^ 2
      ≤ δ * (s.im * s2.im) * (betaT N d s * betaT N d s2) * (alphaT N v w * alphaT N v w2) := by
        gcongr
    _ = δ * ((alphaT N v w * (betaT N d s * s.im))
          * (alphaT N v w2 * (betaT N d s2 * s2.im))) := by ring
    _ ≤ δ * ((X / (η₁ + X) * (Fz N v d z s).im) * (X / (η₁ + X) * (Fz N v d z s2).im)) := by
        gcongr
        exact hY.trans r1
    _ = _ := by ring

end Step

/-! ### Global existence and holomorphy -/

section Existence

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

variable (N v d) in
/-- The global solution: the limit of the iterates. -/
def sDyson (z : ℂ) : ℂ := limUnder atTop (iter N v d z)

/-- `|F_z(s)| ≤ y/Im z`. -/
theorem norm_Fz_le (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (hs : 0 < s.im) :
    ‖Fz N v d z s‖ ≤ yA N v / z.im := by
  obtain ⟨hp, -⟩ := denominators_of_im hN v d hz hs
  have hw : z.im ≤ (z - cQA N d s).im := by
    rw [w_im hp]
    have := betaT_nonneg (d := d) hN s
    nlinarith
  refine (norm_pC_le (v := v) hN (lt_of_lt_of_le hz hw)).trans ?_
  change yA N v / (z - cQA N d s).im ≤ yA N v / z.im
  exact div_le_div_of_nonneg_left (yA_nonneg hN) hz hw

/-- **The iterated contraction**: `|s_{n+1} - s_n|² ≤ δ₀ r^{2n} Im s_{n+1} Im s_n`. -/
theorem iter_step_sq [Nonempty ι] (hN : 0 < N) (z : ℂ) {η₁ Z : ℝ} (hη₁ : 0 < η₁)
    (hz : η₁ ≤ z.im) (hZ : ‖z‖ ≤ Z) (n : ℕ) :
    ‖iter N v d z (n + 1) - iter N v d z n‖ ^ 2
      ≤ (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * (cR N v d η₁ ^ 2) ^ n
        * ((iter N v d z (n + 1)).im * (iter N v d z n).im) := by
  have hz0 : 0 < z.im := lt_of_lt_of_le hη₁ hz
  have hZ0 : 0 < Z := lt_of_lt_of_le hz0 ((Complex.im_le_norm z).trans hZ)
  have hL := cL_pos (v := v) (d := d) hN hη₁ hZ0
  have hc1 := one_le_cH (v := v) hN hη₁
  have bnd := fun k => iter_bounds (v := v) (d := d) hN z hη₁ hz hZ k
  have hB1 : 1 ≤ cB N v η₁ := le_max_left _ _
  have hX : ∀ k, betaT N d (iter N v d z k) * (iter N v d z k).im ≤ cQ N v d η₁ := by
    intro k
    obtain ⟨h0, hh, -⟩ := (bnd k).1
    obtain ⟨hp, -⟩ := denominators_of_im hN v d hz0 h0
    exact (betaT_mul_le hp).trans (cQA_le hN h0 (by linarith) hh)
  induction n with
  | zero =>
    have h1 := (bnd 0).2
    have h0 : iter N v d z 0 = Complex.I := rfl
    have hn : ‖iter N v d z 1 - iter N v d z 0‖ ≤ cB N v η₁ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [h0, Complex.norm_I]
      have h2 := (bnd 1).1.2.2
      linarith
    rw [h0, Complex.I_im, pow_zero, mul_one, mul_one]
    rw [h0] at hn
    have hsq : ‖iter N v d z 1 - Complex.I‖ ^ 2 ≤ (cB N v η₁ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    have e : (cB N v η₁ + 1) ^ 2 = (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * cL N v d η₁ Z := by
      field_simp
    calc ‖iter N v d z 1 - Complex.I‖ ^ 2 ≤ (cB N v η₁ + 1) ^ 2 := hsq
      _ = (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * cL N v d η₁ Z := e
      _ ≤ (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * (iter N v d z 1).im := by
          gcongr
  | succ k ih =>
    have hst := step (v := v) (d := d) hN
      (δ := (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * (cR N v d η₁ ^ 2) ^ k) hη₁ hz
      (bnd (k + 1)).1.1 (bnd k).1.1 (hX (k + 1)) (hX k) (by positivity) ih
    rw [pow_succ]
    have e : cQ N v d η₁ / (η₁ + cQ N v d η₁) = cR N v d η₁ := rfl
    rw [e] at hst
    rw [← iter_succ, ← iter_succ] at hst
    calc _ ≤ _ := hst
      _ = _ := by ring

/-- **Geometric convergence**: `dist(s_n, s_{n+1}) ≤ C rⁿ`. -/
theorem iter_dist [Nonempty ι] (hN : 0 < N) (z : ℂ) {η₁ Z : ℝ} (hη₁ : 0 < η₁)
    (hz : η₁ ≤ z.im) (hZ : ‖z‖ ≤ Z) (n : ℕ) :
    dist (iter N v d z n) (iter N v d z (n + 1)) ≤ cC N v d η₁ Z * cR N v d η₁ ^ n := by
  have hz0 : 0 < z.im := lt_of_lt_of_le hη₁ hz
  have hZ0 : 0 < Z := lt_of_lt_of_le hz0 ((Complex.im_le_norm z).trans hZ)
  have hL := cL_pos (v := v) (d := d) hN hη₁ hZ0
  have hB1 : 1 ≤ cB N v η₁ := le_max_left _ _
  have hr0 := (cR_lt_one (v := v) (d := d) hN hη₁).1
  have hδ0 : 0 ≤ (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z := by positivity
  have hC0 : 0 ≤ cC N v d η₁ Z * cR N v d η₁ ^ n := by unfold cC; positivity
  rw [dist_eq_norm, norm_sub_rev]
  have hsq := iter_step_sq (v := v) (d := d) hN z hη₁ hz hZ n
  have bnd := fun k => iter_bounds (v := v) (d := d) hN z hη₁ hz hZ k
  have h1 : (iter N v d z (n + 1)).im ≤ cB N v η₁ :=
    (Complex.im_le_norm _).trans (bnd (n + 1)).1.2.2
  have h2 : (iter N v d z n).im ≤ cB N v η₁ := (Complex.im_le_norm _).trans (bnd n).1.2.2
  have h20 := (bnd n).1.1.le
  have hprod : (iter N v d z (n + 1)).im * (iter N v d z n).im ≤ cB N v η₁ ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 h20 (by linarith)
  have hsq2 : ‖iter N v d z (n + 1) - iter N v d z n‖ ^ 2
      ≤ (cC N v d η₁ Z * cR N v d η₁ ^ n) ^ 2 := by
    refine hsq.trans ?_
    calc (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * (cR N v d η₁ ^ 2) ^ n
          * ((iter N v d z (n + 1)).im * (iter N v d z n).im)
        ≤ (cB N v η₁ + 1) ^ 2 / cL N v d η₁ Z * (cR N v d η₁ ^ 2) ^ n * cB N v η₁ ^ 2 := by
          gcongr
      _ = (cC N v d η₁ Z * cR N v d η₁ ^ n) ^ 2 := by
          unfold cC; rw [mul_pow, mul_pow, Real.sq_sqrt hδ0]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hC0 two_ne_zero).mp hsq2

/-- The iterates converge to `sDyson z` for `Im z > 0`. -/
theorem iter_tendsto [Nonempty ι] (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n => iter N v d z n) atTop (𝓝 (sDyson N v d z)) :=
  (cauchySeq_of_le_geometric (cR N v d z.im) (cC N v d z.im ‖z‖)
    (cR_lt_one hN hz).2 (iter_dist hN z hz le_rfl le_rfl)).tendsto_limUnder

omit [Fintype ι] in
/-- `q_A` is holomorphic where its denominators do not vanish. -/
theorem cQA_differentiableAt {s : ℂ} (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) :
    DifferentiableAt ℂ (cQA N d) s := by
  unfold cQA
  fun_prop (disch := exact hp _)

omit [Fintype κ] in
/-- `P_B` is holomorphic off the spectrum of `B`. -/
theorem pC_differentiableAt {w : ℂ} (hq : ∀ j, (v j : ℂ) - w ≠ 0) :
    DifferentiableAt ℂ (pC N v) w := by
  unfold pC
  fun_prop (disch := exact hq _)

/-- `F_z` is continuous at `s` with `Im s > 0`. -/
theorem Fz_continuousAt (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (hs : 0 < s.im) :
    ContinuousAt (Fz N v d z) s := by
  obtain ⟨hp, hq⟩ := denominators_of_im hN v d hz hs
  have h1 : ContinuousAt (fun s => z - cQA N d s) s :=
    continuousAt_const.sub (cQA_differentiableAt hp).continuousAt
  exact ContinuousAt.comp (f := fun s => z - cQA N d s)
    (pC_differentiableAt hq).continuousAt h1

/-- **Global existence**: for every `z ∈ ℂ⁺`, `sDyson z` is a solution of the scalar
Dyson system with `Im s > 0`, `|s| ≤ y/Im z` and `|s|² ≤ (y/Im z + 1) Im s`. -/
theorem sDyson_spec [Nonempty ι] (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    0 < (sDyson N v d z).im ∧ IsDysonSol N v d z (sDyson N v d z) ∧
      ‖sDyson N v d z‖ ≤ yA N v / z.im ∧
      ‖sDyson N v d z‖ ^ 2 ≤ cH N v z.im * (sDyson N v d z).im := by
  set s := sDyson N v d z
  have ht := iter_tendsto (v := v) (d := d) hN hz
  have ht1 : Tendsto (fun n => iter N v d z (n + 1)) atTop (𝓝 s) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hZ0 : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.im_le_norm z)
  have hL := cL_pos (v := v) (d := d) hN hz hZ0
  have bnd := fun n => iter_bounds (v := v) (d := d) hN z hz le_rfl le_rfl n
  have him : 0 < s.im := by
    have hta : Tendsto (fun n => (iter N v d z (n + 1)).im) atTop (𝓝 s.im) :=
      Complex.continuous_im.continuousAt.tendsto.comp ht1
    exact lt_of_lt_of_le hL (ge_of_tendsto' hta fun n => (bnd n).2)
  have hfix : Fz N v d z s = s := by
    have h1 : Tendsto (fun n => Fz N v d z (iter N v d z n)) atTop (𝓝 (Fz N v d z s)) :=
      (Fz_continuousAt hN hz him).tendsto.comp ht
    exact tendsto_nhds_unique h1 ht1
  obtain ⟨hp, hq⟩ := denominators_of_im hN v d hz him
  refine ⟨him, ⟨hp, hq, hfix.symm⟩, ?_, ?_⟩
  · rw [← hfix]; exact norm_Fz_le hN hz him
  · have hta : Tendsto (fun n => ‖iter N v d z n‖ ^ 2 - cH N v z.im * (iter N v d z n).im)
        atTop (𝓝 (‖s‖ ^ 2 - cH N v z.im * s.im)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto.comp ht).sub
        ((Complex.continuous_im.continuousAt.tendsto.comp ht).const_mul _)
    have := le_of_tendsto' hta fun n => sub_nonpos.mpr (bnd n).1.2.1
    linarith

/-- Each iterate is holomorphic on the upper half-plane. -/
theorem iter_differentiableOn [Nonempty ι] (hN : 0 < N) (n : ℕ) :
    DifferentiableOn ℂ (fun z => iter N v d z n) AnisotropicLocalLaws.GlobalSolution.upper := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    intro z hz
    have hz0 : 0 < z.im := hz
    have h0 := (iter_bounds (v := v) (d := d) hN z hz0 le_rfl le_rfl n).1.1
    obtain ⟨hp, hq⟩ := denominators_of_im hN v d hz0 h0
    have hin : DifferentiableWithinAt ℂ (fun z => z - cQA N d (iter N v d z n))
        AnisotropicLocalLaws.GlobalSolution.upper z :=
      differentiableWithinAt_id.sub (DifferentiableAt.comp_differentiableWithinAt
        (g := cQA N d) (f := fun z => iter N v d z n) z (cQA_differentiableAt hp) (ih z hz))
    exact DifferentiableAt.comp_differentiableWithinAt (g := pC N v)
      (f := fun z => z - cQA N d (iter N v d z n)) z (pC_differentiableAt hq) hin

/-- The iterates converge uniformly on compact subsets of `ℂ⁺`. -/
theorem iter_tendstoUniformlyOn [Nonempty ι] (hN : 0 < N) (K : Set ℂ)
    (hKU : K ⊆ AnisotropicLocalLaws.GlobalSolution.upper) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z => iter N v d z n) (sDyson N v d) atTop K := by
  rcases K.eq_empty_or_nonempty with he | hne
  · rw [he]; exact tendstoUniformlyOn_empty
  obtain ⟨z₁, hz₁K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨z₂, -, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  set η₁ := z₁.im
  set Z := ‖z₂‖
  have hη₁ : 0 < η₁ := hKU hz₁K
  obtain ⟨hr0, hr1⟩ := cR_lt_one (v := v) (d := d) hN hη₁
  have hbound : ∀ z ∈ K, ∀ n, dist (iter N v d z n) (sDyson N v d z)
      ≤ cC N v d η₁ Z * cR N v d η₁ ^ n / (1 - cR N v d η₁) := by
    intro z hz n
    exact dist_le_of_le_geometric_of_tendsto (cR N v d η₁) (cC N v d η₁ Z) hr1
      (iter_dist hN z hη₁ (hmin hz) (hmax hz)) (iter_tendsto hN (hKU hz)) n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => cC N v d η₁ Z * cR N v d η₁ ^ n / (1 - cR N v d η₁))
      atTop (𝓝 (cC N v d η₁ Z * 0 / (1 - cR N v d η₁))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul _).div_const _
  rw [mul_zero, zero_div] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact lt_of_le_of_lt (hbound z hz n) hn

/-- **Holomorphy**: the global solution is holomorphic on `ℂ⁺`. -/
theorem sDyson_differentiableOn [Nonempty ι] (hN : 0 < N) :
    DifferentiableOn ℂ (sDyson N v d) AnisotropicLocalLaws.GlobalSolution.upper := by
  have hloc : TendstoLocallyUniformlyOn (fun n z => iter N v d z n) (sDyson N v d) atTop
      AnisotropicLocalLaws.GlobalSolution.upper :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact AnisotropicLocalLaws.GlobalSolution.isOpen_upper).2
      fun K hKU hK => iter_tendstoUniformlyOn hN K hKU hK
  exact hloc.differentiableOn (Eventually.of_forall fun n => iter_differentiableOn hN n)
    AnisotropicLocalLaws.GlobalSolution.isOpen_upper

end Existence

/-! ### Smallness away from the spectrum -/

section Tail

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-- `D = ∑ |d_i|`. -/
def sizeD (d : κ → ℝ) : ℝ := ∑ i, |d i|

/-- The tail radius for `s`: `ε = 1/(2(D + 1))`, so that `|d_i| ε ≤ 1/2`. -/
def eps (d : κ → ℝ) : ℝ := 1 / (2 * (sizeD d + 1))

/-- `E = N⁻¹ ∑ d_i²`. -/
def sizeE (N : ℝ) (d : κ → ℝ) : ℝ := N⁻¹ * ∑ i, d i ^ 2

/-- The distance `ρ = y/ε + 8 E y + 1` of `w` from the spectrum of `B` in the tail. -/
def rho (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) : ℝ := yA N v / eps d + 8 * sizeE N d * yA N v + 1

/-- The tail radius `R₀ = V + 2 N⁻¹ ∑ |d_i| + ρ`. -/
def rTail (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) : ℝ :=
  sizeV v + 2 * (N⁻¹ * sizeD d) + rho N v d

omit [Fintype ι] in
/-- `ε > 0`. -/
theorem eps_pos : 0 < eps d := by
  have : 0 ≤ sizeD d := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold eps; positivity

omit [Fintype ι] in
/-- `|d_i| ε ≤ 1/2`. -/
theorem abs_d_mul_eps (i : κ) : |d i| * eps d ≤ 1 / 2 := by
  have h1 : |d i| ≤ sizeD d :=
    Finset.single_le_sum (f := fun i => |d i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h0 : 0 ≤ |d i| := abs_nonneg _
  unfold eps
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

omit [Fintype ι] in
/-- `|u| ≤ ε` gives `|1 + d_i u| ≥ 1/2`. -/
theorem half_le_of_small {u : ℂ} (hu : ‖u‖ ≤ eps d) (i : κ) :
    1 / 2 ≤ ‖1 + (d i : ℂ) * u‖ := by
  have := norm_sub_norm_le (1 : ℂ) (-((d i : ℂ) * u))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs] at this
  have h2 : |d i| * ‖u‖ ≤ |d i| * eps d := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  linarith [abs_d_mul_eps (d := d) i]

omit [Fintype ι] in
/-- `|q_A(s)| ≤ 2 N⁻¹ ∑ |d_i|` when every `|1 + d_i s| ≥ 1/2`. -/
theorem cQA_le_tail (hN : 0 < N) {s : ℂ} (h : ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * s‖) :
    ‖cQA N d s‖ ≤ 2 * (N⁻¹ * sizeD d) := by
  unfold cQA sizeD
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hN0 : 0 ≤ N⁻¹ := inv_nonneg.2 hN.le
  calc N⁻¹ * ‖∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)‖
      ≤ N⁻¹ * ∑ i, ‖(d i : ℂ) / (1 + (d i : ℂ) * s)‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ N⁻¹ * ∑ i, 2 * |d i| := by
        gcongr with i
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < ‖1 + (d i : ℂ) * s‖ := by linarith [h i]
        rw [div_le_iff₀ hpos]
        nlinarith [h i, abs_nonneg (d i)]
    _ = 2 * (N⁻¹ * ∑ i, |d i|) := by rw [← Finset.mul_sum]; ring

omit [Fintype ι] in
/-- `β̃(s) ≤ 4E` when every `|1 + d_i s| ≥ 1/2`. -/
theorem betaT_le_tail (hN : 0 < N) {s : ℂ} (h : ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * s‖) :
    betaT N d s ≤ 4 * sizeE N d := by
  unfold betaT sizeE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (1 / 2) ^ 2 ≤ ‖1 + (d i : ℂ) * s‖ ^ 2 := pow_le_pow_left₀ (by norm_num) (h i) 2
  have h2 : d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 ≤ d i ^ 2 / (1 / 2) ^ 2 := by gcongr
  have : N⁻¹ * (d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2) ≤ N⁻¹ * (d i ^ 2 / (1 / 2) ^ 2) := by gcongr
  have e4 : N⁻¹ * (d i ^ 2 / (1 / 2) ^ 2) = 4 * (N⁻¹ * d i ^ 2) := by ring
  linarith

/-- `ρ ≥ 1`, `ε ρ ≥ y` and `4 E y ≤ ρ²/2`. -/
theorem rho_facts (hN : 0 < N) :
    1 ≤ rho N v d ∧ yA N v ≤ eps d * rho N v d ∧ 4 * sizeE N d * yA N v ≤ rho N v d ^ 2 / 2 := by
  have hy := yA_nonneg (v := v) hN
  have he := eps_pos (d := d)
  have hE : 0 ≤ sizeE N d := by unfold sizeE; positivity
  have h8 : 0 ≤ 8 * sizeE N d * yA N v := by positivity
  have hq : 0 ≤ yA N v / eps d := by positivity
  have h1 : 1 ≤ rho N v d := by unfold rho; linarith
  refine ⟨h1, ?_, ?_⟩
  · have hle : yA N v / eps d ≤ rho N v d := by unfold rho; linarith
    calc yA N v = eps d * (yA N v / eps d) := by field_simp [he.ne']
      _ ≤ eps d * rho N v d := by gcongr
  · have hle : 8 * sizeE N d * yA N v ≤ rho N v d := by unfold rho; linarith
    have hsq : rho N v d ≤ rho N v d ^ 2 := by nlinarith
    linarith

/-- In the tail, `w` stays at distance `ρ` from the spectrum of `B`. -/
theorem dist_tail {z q : ℂ} (hre : rTail N v d ≤ |z.re|) (hq : ‖q‖ ≤ 2 * (N⁻¹ * sizeD d))
    (j : ι) : rho N v d ≤ ‖(v j : ℂ) - (z - q)‖ := by
  have e : (v j : ℂ) - (z - q) = ((v j : ℂ) - z) + q := by ring
  rw [e]
  have h1 := norm_sub_norm_le ((v j : ℂ) - z) (-q)
  rw [norm_neg, sub_neg_eq_add] at h1
  have h2 : |z.re| - |v j| ≤ ‖(v j : ℂ) - z‖ := by
    have := Complex.abs_re_le_norm ((v j : ℂ) - z)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    have := abs_sub_abs_le_abs_sub z.re (v j)
    rw [abs_sub_comm] at this
    linarith
  have h3 := abs_v_le (v := v) j
  unfold rTail at hre
  linarith

/-- **One tail step**: for `|Re z| ≥ R₀` and `|1 + d_i s| ≥ 1/2`, the image `F_z(s)` has
`|F_z(s)| ≤ ε` (so again `|1 + d_i F_z(s)| ≥ 1/2`) and `Im F_z(s) > 0`. -/
theorem tail_step [Nonempty ι] (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im)
    (hre : rTail N v d ≤ |z.re|) (hs : 0 < s.im) (h : ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * s‖) :
    ‖Fz N v d z s‖ ≤ eps d ∧ 0 < (Fz N v d z s).im := by
  refine ⟨?_, Fz_im_pos hN hz hs⟩
  obtain ⟨h1, h2, -⟩ := rho_facts (v := v) (d := d) hN
  have hρ : 0 < rho N v d := by linarith
  have hd := dist_tail (v := v) hre (cQA_le_tail hN h)
  refine (norm_pC_le_sum _).trans ?_
  rw [abs_of_pos hN]
  have : ∑ j, 1 / ‖(v j : ℂ) - (z - cQA N d s)‖ ≤ ∑ _j : ι, 1 / rho N v d :=
    Finset.sum_le_sum fun j _ => by gcongr; exact hd j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have he := eps_pos (d := d)
  calc N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - (z - cQA N d s)‖
      ≤ N⁻¹ * ((Fintype.card ι : ℝ) * (1 / rho N v d)) := by gcongr
    _ = yA N v / rho N v d := by unfold yA; field_simp
    _ ≤ eps d := by rw [div_le_iff₀ hρ]; exact h2

/-- In the tail the iterates keep `Im > 0`, `|1 + d_i s_n| ≥ 1/2`, and `|s_{n+1}| ≤ ε`. -/
theorem tail_iter [Nonempty ι] (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (hre : rTail N v d ≤ |z.re|) (n : ℕ) :
    (0 < (iter N v d z n).im ∧ ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * iter N v d z n‖) ∧
      ‖iter N v d z (n + 1)‖ ≤ eps d := by
  have base : ∀ k, 0 < (iter N v d z k).im ∧ ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * iter N v d z k‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [iter_zero], fun i => ?_⟩
      have h0 := Complex.abs_re_le_norm (1 + (d i : ℂ) * iter N v d z 0)
      have hre : (1 + (d i : ℂ) * iter N v d z 0).re = 1 := by simp [iter_zero]
      rw [hre, abs_one] at h0
      linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := tail_step hN hz hre ih.1 ih.2
      rw [iter_succ]
      exact ⟨h2, half_le_of_small h1⟩
  exact ⟨base n, (tail_step hN hz hre (base n).1 (base n).2).1⟩

/-- **Smallness away from the spectrum**: `|s(z)| ≤ ε` for `|Re z| ≥ R₀`. -/
theorem sDyson_small [Nonempty ι] (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (hre : rTail N v d ≤ |z.re|) : ‖sDyson N v d z‖ ≤ eps d := by
  have ht1 : Tendsto (fun n => iter N v d z (n + 1)) atTop (𝓝 (sDyson N v d z)) :=
    (iter_tendsto hN hz).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp ht1) fun n =>
    (tail_iter hN hz hre n).2

/-- **Vanishing boundary values in the tail**: `Im s(z) ≤ 2 y/ρ² · Im z` for
`|Re z| ≥ R₀`. -/
theorem sDyson_im_small [Nonempty ι] (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (hre : rTail N v d ≤ |z.re|) :
    (sDyson N v d z).im ≤ 2 * yA N v / rho N v d ^ 2 * z.im := by
  obtain ⟨him, ⟨hp, -, hfix⟩, -, -⟩ := sDyson_spec (v := v) (d := d) hN hz
  set s := sDyson N v d z
  have hsm := sDyson_small (v := v) (d := d) hN hz hre
  have hh : ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * s‖ := half_le_of_small hsm
  obtain ⟨h1, -, h3⟩ := rho_facts (v := v) (d := d) hN
  have hρ : 0 < rho N v d := by linarith
  have hd := dist_tail (v := v) hre (cQA_le_tail hN hh)
  have ha := alphaT_le (v := v) hN hρ hd
  have ha0 := alphaT_nonneg (v := v) hN (z - cQA N d s)
  have hb := betaT_le_tail hN hh
  have hb0 := betaT_nonneg (d := d) hN s
  have hy := yA_nonneg (v := v) hN
  have e : s.im = alphaT N v (z - cQA N d s) * (z.im + betaT N d s * s.im) := by
    conv_lhs => rw [hfix]
    exact Fz_im hp
  set A := yA N v / rho N v d ^ 2
  have hA : alphaT N v (z - cQA N d s) ≤ A := ha
  have hAb : alphaT N v (z - cQA N d s) * betaT N d s ≤ 1 / 2 := by
    have hA0 : 0 ≤ A := by positivity
    calc alphaT N v (z - cQA N d s) * betaT N d s ≤ A * (4 * sizeE N d) :=
          mul_le_mul hA hb hb0 hA0
      _ = 4 * sizeE N d * yA N v / rho N v d ^ 2 := by ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : s.im ≤ A * z.im + 1 / 2 * s.im := by
    rw [e]
    have : alphaT N v (z - cQA N d s) * z.im ≤ A * z.im := by gcongr
    nlinarith
  have : 2 * yA N v / rho N v d ^ 2 * z.im = 2 * (A * z.im) := by ring
  rw [this]; linarith

end Tail

/-! ### The Stieltjes representation -/

section Representation

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-- The two definitions of the Stieltjes transform agree. -/
theorem stieltjes_eq (μ : Measure ℝ) (z : ℂ) :
    AnisotropicLocalLaws.KernelBounds.stieltjes μ z = Density.stieltjes μ z := rfl

/-- `y = p/N > 0`. -/
theorem yA_pos (hN : 0 < N) : 0 < yA N v := by
  unfold yA; have := Fintype.card_pos (α := ι); positivity

/-- The normalized transform `F = s / y`. -/
def normF (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (z : ℂ) : ℂ := (yA N v : ℂ)⁻¹ * sDyson N v d z

/-- `‖F(z)‖ ≤ 1/Im z`. -/
theorem normF_le (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : ‖normF N v d z‖ ≤ 1 / z.im := by
  have hy := yA_pos (v := v) hN
  have hs := (sDyson_spec (v := v) (d := d) hN hz).2.2.1
  unfold normF
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  calc (yA N v)⁻¹ * ‖sDyson N v d z‖ ≤ (yA N v)⁻¹ * (yA N v / z.im) := by gcongr
    _ = 1 / z.im := by field_simp

/-- `Im F > 0`. -/
theorem normF_im_pos (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < (normF N v d z).im := by
  have hy := yA_pos (v := v) hN
  have hs := (sDyson_spec (v := v) (d := d) hN hz).1
  unfold normF
  rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.2 hy) hs

/-- `iy · s(iy) → -y`. -/
theorem tendsto_iy_sDyson (hN : 0 < N) :
    Tendsto (fun y : ℝ => ((y : ℂ) * Complex.I) * sDyson N v d ((y : ℂ) * Complex.I)) atTop
      (𝓝 (-(yA N v : ℂ))) := by
  set S := fun y : ℝ => sDyson N v d ((y : ℂ) * Complex.I)
  set q := fun y : ℝ => cQA N d (S y)
  have him : ∀ y : ℝ, 0 < y → 0 < ((y : ℂ) * Complex.I).im := fun y hy => by simp [hy]
  -- eventually `|s| ≤ ε`, hence `q` is bounded
  have hS0 : Tendsto (fun y : ℝ => ‖S y‖) atTop (𝓝 0) := by
    have hb : ∀ y : ℝ, 0 < y → ‖S y‖ ≤ yA N v / y := fun y hy => by
      have := (sDyson_spec (v := v) (d := d) hN (him y hy)).2.2.1
      simpa using this
    have hlim : Tendsto (fun y : ℝ => yA N v / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy using hb y hy
  have hsmall : ∀ᶠ y : ℝ in atTop, ‖S y‖ ≤ eps d :=
    hS0.eventually (ge_mem_nhds (eps_pos (d := d)))
  have hqb : ∀ᶠ y : ℝ in atTop, ‖q y‖ ≤ 2 * (N⁻¹ * sizeD d) := by
    filter_upwards [hsmall] with y hy
    exact cQA_le_tail hN (half_le_of_small hy)
  -- each term: `iy/(v_j - iy + q) = ((v_j + q)/(iy) - 1)⁻¹`
  have hterm : ∀ j, Tendsto (fun y : ℝ => (((v j : ℂ) + q y) / ((y : ℂ) * Complex.I) - 1)⁻¹)
      atTop (𝓝 (-1)) := by
    intro j
    have h0 : Tendsto (fun y : ℝ => ((v j : ℂ) + q y) / ((y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun y : ℝ => (|v j| + 2 * (N⁻¹ * sizeD d)) / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
      filter_upwards [hqb, eventually_gt_atTop (0 : ℝ)] with y hq hy
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have := (h0.sub_const 1).inv₀ (by norm_num)
    simpa using this
  have hsum : Tendsto (fun y : ℝ => ∑ j, (((v j : ℂ) + q y) / ((y : ℂ) * Complex.I) - 1)⁻¹)
      atTop (𝓝 (∑ _j : ι, (-1 : ℂ))) :=
    tendsto_finsetSum _ fun j _ => hterm j
  have hlimit : Tendsto (fun y : ℝ => (N : ℂ)⁻¹ *
      ∑ j, (((v j : ℂ) + q y) / ((y : ℂ) * Complex.I) - 1)⁻¹) atTop
      (𝓝 ((N : ℂ)⁻¹ * ∑ _j : ι, (-1 : ℂ))) := hsum.const_mul _
  have hval : (N : ℂ)⁻¹ * ∑ _j : ι, (-1 : ℂ) = -(yA N v : ℂ) := by
    simp [yA, Finset.sum_const, Finset.card_univ]; ring
  rw [hval] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  obtain ⟨-, ⟨-, hq0, heq⟩, -, -⟩ := sDyson_spec (v := v) (d := d) hN (him y hy)
  have hy0 : ((y : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hsy : S y = pC N v ((y : ℂ) * Complex.I - q y) := heq
  have hterm1 : ∀ j, (((v j : ℂ) + q y) / ((y : ℂ) * Complex.I) - 1)⁻¹
      = ((y : ℂ) * Complex.I) * ((v j : ℂ) - ((y : ℂ) * Complex.I - q y))⁻¹ := by
    intro j
    have hj : (v j : ℂ) - ((y : ℂ) * Complex.I - q y) ≠ 0 := hq0 j
    have hden : (v j : ℂ) + q y - (y : ℂ) * Complex.I ≠ 0 := by
      intro h0; apply hj; linear_combination h0
    rw [div_sub_one hy0, inv_div]
    field_simp
    ring
  show (N : ℂ)⁻¹ * ∑ j, (((v j : ℂ) + q y) / ((y : ℂ) * Complex.I) - 1)⁻¹
    = ((y : ℂ) * Complex.I) * S y
  rw [hsy, pC]
  simp only [hterm1]
  rw [← Finset.mul_sum]
  ring

/-- For real spectral data and positive N, the scalar Dyson system has a solution
represented by a compactly supported probability measure after normalization. -/
theorem globalDysonExistence (hN : 0 < N) : GlobalDysonExistence N v d := by
  have hy := yA_pos (v := v) hN
  obtain ⟨μ, hfin, -, hS⟩ := AnisotropicLocalLaws.HerglotzRepresentation.herglotzBorel (normF N v d) 1
    (by
      unfold normF
      exact (sDyson_differentiableOn (v := v) (d := d) hN).const_mul _)
    (fun z hz => (normF_im_pos hN hz).le) (fun z hz => normF_le hN hz)
  haveI := hfin
  have hsrep : ∀ z : ℂ, 0 < z.im →
      sDyson N v d z = (yA N v : ℂ) * Density.stieltjes μ z := by
    intro z hz
    rw [← hS z hz]
    unfold normF
    have : (yA N v : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    field_simp
  have hprob : IsProbabilityMeasure μ := by
    have h1 := tendsto_iy_sDyson (v := v) (d := d) hN
    have h2 := (AnisotropicLocalLaws.GlobalSolution.tendsto_iy_stieltjes μ).const_mul (yA N v : ℂ)
    have h3 : Tendsto (fun y : ℝ => ((y : ℂ) * Complex.I) * sDyson N v d ((y : ℂ) * Complex.I))
        atTop (𝓝 ((yA N v : ℂ) * -(μ.real univ : ℂ))) := by
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy0
      rw [hsrep _ (by simp [hy0])]
      ring
    have heq := tendsto_nhds_unique h1 h3
    have hr : μ.real univ = 1 := by
      have := congrArg Complex.re heq
      simp at this
      have hy0 : yA N v ≠ 0 := hy.ne'
      field_simp at this
      nlinarith [this]
    constructor
    rw [measureReal_def] at hr
    exact (ENNReal.toReal_eq_one_iff (μ univ)).mp hr
  refine ⟨sDyson N v d, μ, rTail N v d, hprob, ?_, fun z hz => ?_⟩
  · refine AnisotropicLocalLaws.GlobalSolution.support_of_im_small μ (rTail N v d)
      (2 / rho N v d ^ 2) fun x η hη hx => ?_
    have hz : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := by simp [hη]
    have hre : rTail N v d ≤ |((x : ℂ) + (η : ℂ) * Complex.I).re| := by simpa using hx
    have hsim := sDyson_im_small (v := v) (d := d) hN hz hre
    have hpos := (sDyson_spec (v := v) (d := d) hN hz).1
    have hrep := hsrep _ hz
    have him : (sDyson N v d ((x : ℂ) + (η : ℂ) * Complex.I)).im
        = yA N v * (Density.stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im := by
      rw [hrep, Complex.im_ofReal_mul]
    rw [him] at hsim hpos
    have hzim : ((x : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
    rw [hzim] at hsim
    constructor
    · exact (pos_of_mul_pos_right hpos hy.le).le
    · have : yA N v * (Density.stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I)).im
          ≤ yA N v * (2 / rho N v d ^ 2 * η) := by
        calc _ ≤ 2 * yA N v / rho N v d ^ 2 * η := hsim
          _ = yA N v * (2 / rho N v d ^ 2 * η) := by ring
      exact le_of_mul_le_mul_left this hy
  · obtain ⟨-, ⟨-, -, heq⟩, -, -⟩ := sDyson_spec (v := v) (d := d) hN hz
    refine ⟨heq, ?_⟩
    rw [stieltjes_eq, hsrep z hz]
    simp [yA]

end Representation

end AnisotropicLocalLaws.DysonExistence
