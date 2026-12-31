import AnisotropicLocalLaws.Fluctuation.AveragedLine
import AnisotropicLocalLaws.Fluctuation.QuadraticBoundModel

/-! # Site estimates for averaged fluctuations

`dAT` and `dYT` define norms of entry derivatives of the coefficient and averaged fluctuation.
`sumA_T` bounds the sum of coefficient derivatives.
`parity_T` gives a sharper bound for the sum of second coefficient derivatives.
The other estimates control mixed derivative sums using Ward energies and quadratic fluctuations.
-/

open MeasureTheory Filter Finset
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
  (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ)

/-- `|∂^r (n⁻¹ y)|` at the current value of the entry. -/
noncomputable def dAT (n : ℕ) (w : Wx U p n) (s : Sx p n) (r : ℕ) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv r (aT B A z Z n w s ω) (Z n ω s.1 s.2)‖

/-- `|∂^l 𝒯|` at the current value of the entry. -/
noncomputable def dYT (n : ℕ) (w : Wx U p n) (s : Sx p n) (l : ℕ) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv l (yT B A z Z n w s ω) (Z n ω s.1 s.2)‖

/-- `|y_{μi}|`. -/
noncomputable def yabs (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) : ℝ :=
  ‖ycoef (B n) (A n) (z n w.1) w.2.1 (Z n ω) s.1 s.2‖

/-- `|Q_{iμ}| + |Q_{μi}|`. -/
noncomputable def qabs (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) : ℝ :=
  ‖Qmat (B n) (A n) (z n w.1) w.2.1 (Z n ω) (lab1 s.2) (lab2 s.1)‖ +
    ‖Qmat (B n) (A n) (z n w.1) w.2.1 (Z n ω) (lab2 s.1) (lab1 s.2)‖

/-- `∑_{μ,i} (|(JF)_{iμ}|² + |(JF)_{μi}|²)`. -/
noncomputable def hsT (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℝ :=
  ∑ s : Sx p n, (‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1)‖ ^ 2 +
    ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2)‖ ^ 2)

/-- `∑_{μ,i} (|(JF)_{iμ}| + |(JF)_{μi}|)`. -/
noncomputable def mixS (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℝ :=
  ∑ s : Sx p n, (‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1)‖ +
    ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2)‖)

end Defs

/-- The unit matrix in the ball. -/
def oneB (n : ℕ) : MBall p n := ⟨1, norm_one_le⟩

/-- `2 √(K (K+2))`. -/
noncomputable def cMix (K : ℝ) : ℝ := 2 * √(K * (K + 2))

/-- `ϱ = √(ϱ²)`. -/
noncomputable def rr (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  √(rho2 z im_m φ n u)

/-! ### Pointwise facts -/

theorem dAT_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (s : Sx p n)
    (r : ℕ) (ω : Ω n) : dAT B A Z z n w s r ω ≤ (n : ℝ)⁻¹ *
      (‖iteratedDeriv r (jl (B n) (A n) (z n w.1) (Z n ω) s.1 s.2 (Pi.single (lab1 s.2) 1)
          (w.2.1 *ᵥ Pi.single (lab2 s.1) 1)) (Z n ω s.1 s.2)‖ +
        ‖iteratedDeriv r (jl (B n) (A n) (z n w.1) (Z n ω) s.1 s.2 (Pi.single (lab2 s.1) 1)
          (w.2.1 *ᵥ Pi.single (lab1 s.2) 1)) (Z n ω s.1 s.2)‖) := by
  have h := a_deriv_le (F := w.2.1) (S.symm_B n) (S.symm_A n) (S.im_z n w.1) (Z n ω) s.1 s.2 r
    (Z n ω s.1 s.2)
  rw [Fintype.card_fin] at h
  exact h

theorem dYT_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (s : Sx p n)
    (l : ℕ) (ω : Ω n) : dYT B A Z z n w s (l + 1) ω ≤ (n : ℝ)⁻¹ *
      (‖iteratedDeriv l (jl (B n) (A n) (z n w.1) (Z n ω) s.1 s.2 (Pi.single (lab1 s.2) 1)
          (w.2.1 *ᵥ Pi.single (lab2 s.1) 1)) (Z n ω s.1 s.2)‖ +
        ‖iteratedDeriv l (jl (B n) (A n) (z n w.1) (Z n ω) s.1 s.2 (Pi.single (lab2 s.1) 1)
          (w.2.1 *ᵥ Pi.single (lab1 s.2) 1)) (Z n ω s.1 s.2)‖) +
      ‖iteratedDeriv l (ql (B n) (A n) (z n w.1) w.2.1 (Z n ω) s.1 s.2 (Pi.single (lab1 s.2) 1)
          (Pi.single (lab2 s.1) 1)) (Z n ω s.1 s.2)‖ +
      ‖iteratedDeriv l (ql (B n) (A n) (z n w.1) w.2.1 (Z n ω) s.1 s.2 (Pi.single (lab2 s.1) 1)
          (Pi.single (lab1 s.2) 1)) (Z n ω s.1 s.2)‖ := by
  have h := T_deriv_le (F := w.2.1) (S.symm_B n) (S.symm_A n) (S.im_z n w.1) (Z n ω) s.1 s.2 l
    (Z n ω s.1 s.2)
  rw [Fintype.card_fin] at h
  exact h

omit [∀ n, MeasurableSpace (Ω n)] in
theorem dAT_zero (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) :
    dAT B A Z z n w s 0 ω = (n : ℝ)⁻¹ * yabs B A Z z n w s ω := by
  rw [dAT, iteratedDeriv_zero, aT, HAT, replaceRealEntry_original, norm_mul, ninv_norm,
    Fintype.card_fin]
  rfl

theorem dYT_one (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (s : Sx p n)
    (ω : Ω n) : dYT B A Z z n w s 1 ω ≤ (n : ℝ)⁻¹ * yabs B A Z z n w s ω + qabs B A Z z n w s ω := by
  have h := T_line_deriv (F := w.2.1) (S.symm_B n) (S.symm_A n) (S.im_z n w.1) (Z n ω) s.1 s.2
  rw [dYT, iteratedDeriv_one]
  change ‖deriv (fun t => Tcal (B n) (A n) (z n w.1) w.2.1 (replaceRealEntry (Z n ω) s.1 s.2 t))
    (Z n ω s.1 s.2)‖ ≤ _
  rw [h]
  simp only [ql, replaceRealEntry_original, ← entry_form]
  refine (norm_add_le _ _).trans ?_
  rw [qabs, yabs, norm_neg, ← add_assoc]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl
  · rw [norm_mul, ninv_norm, Fintype.card_fin]
  · rw [norm_neg]

omit [∀ n, MeasurableSpace (Ω n)] in
theorem yabs_le (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) :
    yabs B A Z z n w s ω ≤
      ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1)‖ +
        ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2)‖ := by
  rw [yabs, ycoef_eq]
  exact norm_add_le _ _

omit [∀ n, MeasurableSpace (Ω n)] in
theorem sum_yabs_le (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    ∑ s, yabs B A Z z n w s ω ≤ mixS B A Z z n w ω :=
  sum_le_sum fun s _ => yabs_le n w s ω

omit [∀ n, MeasurableSpace (Ω n)] in
theorem sum_yabs_sq_le (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    ∑ s, yabs B A Z z n w s ω ^ 2 ≤ 2 * hsT B A Z z n w ω := by
  rw [hsT, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h := yabs_le (B := B) (A := A) (Z := Z) (z := z) n w s ω
  have h0 : 0 ≤ yabs B A Z z n w s ω := norm_nonneg _
  have h1 := norm_nonneg ((Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1))
  have h2 := norm_nonneg ((Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2))
  calc yabs B A Z z n w s ω ^ 2 ≤ (‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1)‖ +
        ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2)‖) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1)‖ -
        ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2)‖)]

/-! ### The eight entries for the parity bound -/

/-- The pairs of unit vectors giving `J_{ab}`, `a, b ∈ {i, μ}`. -/
def pairsJ {n : ℕ} (s : Sx p n) : Fin 4 → Ball p n × Ball p n :=
  ![(Standing.eB (lab1 s.2), Standing.eB (lab1 s.2)), (Standing.eB (lab1 s.2), Standing.eB (lab2 s.1)),
    (Standing.eB (lab2 s.1), Standing.eB (lab1 s.2)), (Standing.eB (lab2 s.1), Standing.eB (lab2 s.1))]

/-- Pairs of vectors in the unit ball representing the entries of `J F`
between the two site indices. -/
def pairsF {n : ℕ} (F : MBall p n) (s : Sx p n) : Fin 4 → Ball p n × Ball p n :=
  ![(Standing.eB (lab1 s.2), Standing.mB F (Standing.eB (lab1 s.2))),
    (Standing.eB (lab1 s.2), Standing.mB F (Standing.eB (lab2 s.1))),
    (Standing.eB (lab2 s.1), Standing.mB F (Standing.eB (lab1 s.2))),
    (Standing.eB (lab2 s.1), Standing.mB F (Standing.eB (lab2 s.1)))]

theorem ent8_eq {n : ℕ} (J : Matrix (Ix p n) (Ix p n) ℂ) (F : MBall p n) (s : Sx p n) :
    ent8 J F.1 s.1 s.2 = ∑ k : Fin 4, ‖(pairsJ s k).1.1 ⬝ᵥ (J *ᵥ (pairsJ s k).2.1)‖ +
      ∑ k : Fin 4, ‖(pairsF F s k).1.1 ⬝ᵥ (J *ᵥ (pairsF F s k).2.1)‖ := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [pairsJ, pairsF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Standing.eB, Standing.mB,
    Matrix.mulVec_mulVec, ← entry_form, ent8]
  ring

/-! ### Counting -/

theorem card_ix (S : Standing μ p B A Z z PiD im_m φ K) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Ix p n) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (K + 2))] with n hn
  have h2 : K + 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have h3 := S.aspect n
  have e : (Fintype.card (Ix p n) : ℝ) = p n + (n + n) := by simp [Fintype.card_sum]
  have e2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by norm_cast
  rw [e, e2]
  nlinarith

theorem card_ix_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) :
    (Fintype.card (Ix p n) : ℝ) ≤ (K + 2) * n := by
  have e : (Fintype.card (Ix p n) : ℝ) = p n + (n + n) := by simp [Fintype.card_sum]
  rw [e]
  have := S.aspect n
  linarith

theorem card_sx_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) :
    (Fintype.card (Sx p n) : ℝ) ≤ K * (n : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  nlinarith [S.aspect n, Nat.cast_nonneg (α := ℝ) n]

theorem sqrt_mix (S : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (hn : (0 : ℝ) < n) (u : U n) :
    √((K * (n : ℝ) ^ 2 * 2) * (2 * ((K + 2) * n) * nrho z im_m φ n u)) =
      cMix K * (n : ℝ) ^ 2 * rr z im_m φ n u := by
  have hK := S.one_le
  rw [nrho_eq S hn u]
  have e : (K * (n : ℝ) ^ 2 * 2) * (2 * ((K + 2) * n) * (n * √(rho2 z im_m φ n u) ^ 2)) =
      (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n u) ^ 2 := by
    unfold cMix rr
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ K * (K + 2))]
    ring
  rw [e, Real.sqrt_sq]
  unfold cMix rr
  positivity

/-- The sum over `c` of `|(JF)_{ac}|²`, with the second Ward term. -/
noncomputable def wardA (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (n : ℕ) (w : Wx U p n) (a : Ix p n) (ω : Ω n) : ℝ :=
  ∑ c : Ix p n, (‖((Pi.single a 1 : Ix p n → ℂ) ᵥ*
      ((1 : Matrix (Ix p n) (Ix p n) ℂ) * Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1)) c‖ ^ 2 +
    ‖(((1 : Matrix (Ix p n) (Ix p n) ℂ) * Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) *ᵥ
      Pi.single a 1) c‖ ^ 2)

omit [∀ n, MeasurableSpace (Ω n)] in
theorem hsT_le (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    hsT B A Z z n w ω ≤ 2 * ∑ a : Ix p n, wardA B A Z z n w a ω := by
  refine (sum_sites_le (fun a c => ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) a c‖ ^ 2)
    fun _ _ => sq_nonneg _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) zero_le_two)
  refine sum_le_sum fun c _ => ?_
  rw [vecMul_single_entry, one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem mixS_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    mixS B A Z z n w ω ≤ √((K * (n : ℝ) ^ 2 * 2) * hsT B A Z z n w ω) := by
  refine (sum_le_sqrt_card _ (E := 2 * hsT B A Z z n w ω) ?_ (card_sx_le S n)).trans
    (le_of_eq (by ring_nf))
  rw [hsT, mul_sum]
  refine sum_le_sum fun s _ => ?_
  nlinarith [sq_nonneg (‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab1 s.2) (lab2 s.1)‖ -
    ‖(Jmat (B n) (A n) (z n w.1) (Z n ω) * w.2.1) (lab2 s.1) (lab1 s.2)‖)]

/-! ### Uniform bounds at the sites -/

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem jdom (S : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := fun n => Wx U p n × Sx p n) (fun n u ω =>
      ‖iteratedDeriv r (jl (B n) (A n) (z n u.1.1) (Z n ω) u.2.1 u.2.2 (Pi.single (lab1 u.2.2) 1)
          (u.1.2.1 *ᵥ Pi.single (lab2 u.2.1) 1)) (Z n ω u.2.1 u.2.2)‖ +
        ‖iteratedDeriv r (jl (B n) (A n) (z n u.1.1) (Z n ω) u.2.1 u.2.2 (Pi.single (lab2 u.2.1) 1)
          (u.1.2.1 *ᵥ Pi.single (lab1 u.2.2) 1)) (Z n ω u.2.1 u.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1) ^ (r + 1) + (1 + φ n u.1.1) ^ (r + 1)) :=
  ((S.derivative_one r).comap (V := fun n => Wx U p n × Sx p n) fun _ u =>
      (u.1.1, (Standing.eB (lab1 u.2.2), Standing.mB u.1.2 (Standing.eB (lab2 u.2.1))), u.2)).add
    ((S.derivative_one r).comap (V := fun n => Wx U p n × Sx p n) fun _ u =>
      (u.1.1, (Standing.eB (lab2 u.2.1), Standing.mB u.1.2 (Standing.eB (lab1 u.2.2))), u.2))

theorem qdom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (l : ℕ) :
    SDom μ (U := fun n => Wx U p n × Sx p n) (fun n u ω =>
      ‖iteratedDeriv l (ql (B n) (A n) (z n u.1.1) u.1.2.1 (Z n ω) u.2.1 u.2.2
          (Pi.single (lab1 u.2.2) 1) (Pi.single (lab2 u.2.1) 1)) (Z n ω u.2.1 u.2.2)‖ +
        ‖iteratedDeriv l (ql (B n) (A n) (z n u.1.1) u.1.2.1 (Z n ω) u.2.1 u.2.2
          (Pi.single (lab2 u.2.1) 1) (Pi.single (lab1 u.2.2) 1)) (Z n ω u.2.1 u.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1) ^ (l + 1) * rho2 z im_m φ n u.1.1 +
        (1 + φ n u.1.1) ^ (l + 1) * rho2 z im_m φ n u.1.1) :=
  ((Q_bounds_i H.std H.one_le_KL H.norm_L0 H.rho_le l).comap
      (V := fun n => Wx U p n × Sx p n) fun _ u =>
        ((u.1.1, (Standing.eB (lab1 u.2.2), Standing.eB (lab2 u.2.1)), u.2), u.1.2)).add
    ((Q_bounds_i H.std H.one_le_KL H.norm_L0 H.rho_le l).comap
      (V := fun n => Wx U p n × Sx p n) fun _ u =>
        ((u.1.1, (Standing.eB (lab2 u.2.1), Standing.eB (lab1 u.2.2)), u.2), u.1.2))

/-- `|∂^r a| ≺ 2 n⁻¹ (1+φ)^{r+1}`. -/
theorem dA_unif (S : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := fun n => Wx U p n × Sx p n) (fun n u ω => dAT B A Z z n u.1 u.2 r ω)
      (fun n u _ => (n : ℝ)⁻¹ * (2 * (1 + φ n u.1.1) ^ (r + 1))) := by
  refine (((jdom S r).det_mul (fun n _ => (n : ℝ)⁻¹)
    fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)).mono_left
      (ξ' := fun n (u : Wx U p n × Sx p n) ω => dAT B A Z z n u.1 u.2 r ω)
      fun n u ω => dAT_le S n u.1 u.2 r ω).mono_right fun n u ω => le_of_eq (by ring)

/-- `|∂^l 𝒯| ≺ (1+φ)^{l-1} β`, `β = (2K+2)(1+φ) ϱ²`. -/
theorem dY_unif (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (l : ℕ) (hl : 1 ≤ l) :
    SDom μ (U := fun n => Wx U p n × Sx p n) (fun n u ω => dYT B A Z z n u.1 u.2 l ω)
      (fun n u _ => (1 + φ n u.1.1) ^ (l - 1) *
        ((2 * K + 2) * (1 + φ n u.1.1) * rho2 z im_m φ n u.1.1)) := by
  have S := H.std
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  refine ((((jdom S l').det_mul (fun n _ => (n : ℝ)⁻¹)
    fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)).add (qdom H l')).mono_left
      (ξ' := fun n (u : Wx U p n × Sx p n) ω => dYT B A Z z n u.1 u.2 (l' + 1) ω) fun n u ω => ?_).mono_right
      fun n u ω => ?_
  · have := dYT_le S n u.1 u.2 l' ω
    linarith
  have hK := S.one_le
  have hφ : 0 ≤ 1 + φ n u.1.1 := by linarith [S.phi_nonneg n u.1.1]
  have hr := S.rho2_nonneg n u.1.1
  have hn : (n : ℝ)⁻¹ ≤ K * rho2 z im_m φ n u.1.1 := by
    have := ninv_le_rho S n u.1.1
    rwa [Real.sq_sqrt hr] at this
  have hp : 0 ≤ (1 + φ n u.1.1) ^ (l' + 1) := pow_nonneg hφ _
  simp only [Nat.add_sub_cancel]
  calc (n : ℝ)⁻¹ * ((1 + φ n u.1.1) ^ (l' + 1) + (1 + φ n u.1.1) ^ (l' + 1)) +
        ((1 + φ n u.1.1) ^ (l' + 1) * rho2 z im_m φ n u.1.1 +
          (1 + φ n u.1.1) ^ (l' + 1) * rho2 z im_m φ n u.1.1) =
        (1 + φ n u.1.1) ^ (l' + 1) * (2 * (n : ℝ)⁻¹ + 2 * rho2 z im_m φ n u.1.1) := by ring
    _ ≤ (1 + φ n u.1.1) ^ (l' + 1) * (2 * (K * rho2 z im_m φ n u.1.1) +
          2 * rho2 z im_m φ n u.1.1) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- The sum of the two off-diagonal quadratic-fluctuation norms
is stochastically dominated by `2 XiQ`. -/
theorem qabs_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := fun n => Wx U p n × Sx p n) (fun n u ω => qabs B A Z z n u.1 u.2 ω)
      (fun n u _ => XiQ z im_m φ χ n u.1.1 + XiQ z im_m φ χ n u.1.1) := by
  refine (((Q_bounds_ii H).comap (V := fun n => Wx U p n × Sx p n) fun _ u =>
      (u.1.1, (Standing.eB (lab1 u.2.2), Standing.eB (lab2 u.2.1)), u.1.2)).add
    ((Q_bounds_ii H).comap (V := fun n => Wx U p n × Sx p n) fun _ u =>
      (u.1.1, (Standing.eB (lab2 u.2.1), Standing.eB (lab1 u.2.2)), u.1.2))).mono_left
    (ξ' := fun n (u : Wx U p n × Sx p n) ω => qabs B A Z z n u.1 u.2 ω) fun n u ω => le_of_eq ?_
  simp only [qabs, Qxy, Standing.eB, ← entry_form]

/-! ### Ward sums -/

/-- `∑_{μ,i} (|(JF)_{iμ}|² + |(JF)_{μi}|²) ≺ 2 (K+2) n · n ϱ²`. -/
theorem hs_dom (S : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := Wx U p) (fun n w ω => hsT B A Z z n w ω)
      (fun n w _ => 2 * ((K + 2) * n) * nrho z im_m φ n w.1) := by
  have W : SDom μ (U := fun n => Wx U p n × Ix p n) (fun n u ω => wardA B A Z z n u.1 u.2 ω)
      (fun n u _ => nrho z im_m φ n u.1.1) :=
    S.ward_type.comap (V := fun n => Wx U p n × Ix p n) fun n u =>
      (u.1.1, (oneB n, u.1.2), Standing.eB u.2)
  have W2 := SDom.sum (V := Ix p) (ξ := fun n w a ω => wardA B A Z z n w a ω)
    (ζ := fun n w _ _ => nrho z im_m φ n w.1) 2 (card_ix S) W
  refine ((W2.det_mul (fun _ _ => 2) fun _ _ => by norm_num).mono_left
    (ξ' := fun n w ω => hsT B A Z z n w ω) fun n w ω => hsT_le n w ω).mono_right fun n w ω => ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have := card_ix_le S n
  have := (S.nrho_pos n w.1).le
  nlinarith

/-- `∑_{μ,i} (|(JF)_{iμ}| + |(JF)_{μi}|) ≺ c n² ϱ`. -/
theorem mix_dom (S : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := Wx U p) (fun n w ω => mixS B A Z z n w ω)
      (fun n w _ => cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) := by
  have hK := S.one_le
  have h1 := ((hs_dom S).det_mul (fun n _ => K * (n : ℝ) ^ 2 * 2) fun n _ => by positivity).sqrt
    fun n w ω => mul_nonneg (by positivity) (sum_nonneg fun s _ => by positivity)
  refine (h1.mono_left (ξ' := fun n w ω => mixS B A Z z n w ω) fun n w ω => mixS_le S n w ω).mono_right_ev ?_
  filter_upwards [eventually_natCast_pos] with n hn w ω
  exact le_of_eq (sqrt_mix S hn w.1)

/-! ### Coefficient and mixed derivative sums -/

/-- `∑ |∂^r a| ≺ (1+φ)^r α`, `α = 2K (1+φ) n`. -/
theorem sumA_T (S : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, dAT B A Z z n w s r ω)
      (fun n w _ => (1 + φ n w.1) ^ r * (2 * K * (1 + φ n w.1) * n)) := by
  have hK := S.one_le
  refine (SDom.sum (V := Sx p) (ξ := fun n w s ω => dAT B A Z z n w s r ω)
    (ζ := fun n w _ _ => (n : ℝ)⁻¹ * (2 * (1 + φ n w.1) ^ (r + 1))) 3 (card_sites S)
    (dA_unif S r)).mono_right_ev ?_
  filter_upwards [eventually_natCast_pos] with n hn w ω
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hφ : 0 ≤ 1 + φ n w.1 := by linarith [S.phi_nonneg n w.1]
  have hp : 0 ≤ (n : ℝ)⁻¹ * (2 * (1 + φ n w.1) ^ (r + 1)) := by positivity
  calc _ ≤ K * (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * (2 * (1 + φ n w.1) ^ (r + 1))) :=
        mul_le_mul_of_nonneg_right (card_sx_le S n) hp
    _ = _ := by field_simp; ring

/-- `∑ (|Q_{iμ}| + |Q_{μi}|) ≺ K n² · 2Ξ`. -/
theorem sum_qabs (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, qabs B A Z z n w s ω)
      (fun n w _ => K * (n : ℝ) ^ 2 * (XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1)) := by
  have S := H.std
  have hX := H.Xi_nonneg
  refine (SDom.sum (V := Sx p) (ξ := fun n w s ω => qabs B A Z z n w s ω)
    (ζ := fun n w _ _ => XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1) 3 (card_sites S)
    (qabs_dom H)).mono_right fun n w ω => ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_sx_le S n) (add_nonneg (hX n w.1) (hX n w.1))

theorem sum_yabs (S : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, yabs B A Z z n w s ω)
      (fun n w _ => cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) :=
  (mix_dom S).mono_left (ξ' := fun n w ω => ∑ s, yabs B A Z z n w s ω)
    fun n w ω => sum_yabs_le n w ω

/-- `γ₀`: `∑ |a| |∂𝒯| ≺ n⁻² · 2 · 2(K+2) n · nϱ² + n⁻¹ · 2Ξ · c n² ϱ`. -/
theorem g0_T (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, dAT B A Z z n w s 0 ω * dYT B A Z z n w s 1 ω)
      (fun n w _ => (n : ℝ)⁻¹ ^ 2 * 2 * (2 * ((K + 2) * n) * nrho z im_m φ n w.1) +
        (n : ℝ)⁻¹ * ((XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1) *
          (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1))) := by
  have S := H.std
  have hX := H.Xi_nonneg
  have hw := SDom.weighted_sum (V := Wx U p) (St := Sx p) (g := fun n w s ω => qabs B A Z z n w s ω)
    (w := fun n w s ω => yabs B A Z z n w s ω)
    (d := fun n w => XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1)
    (R := fun n w => cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) 3 (card_sites S)
    (fun _ _ _ _ => norm_nonneg _) (fun n w => add_nonneg (hX n w.1) (hX n w.1)) (qabs_dom H)
    (sum_yabs S)
  have h1 := ((hs_dom S).det_mul (fun n _ => (n : ℝ)⁻¹ ^ 2 * 2) fun n _ => by positivity).add
    (hw.det_mul (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  refine h1.mono_left (ξ' := fun n w ω => ∑ s, dAT B A Z z n w s 0 ω * dYT B A Z z n w s 1 ω)
    fun n w ω => ?_
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc _ ≤ ∑ s, (n : ℝ)⁻¹ * yabs B A Z z n w s ω *
        ((n : ℝ)⁻¹ * yabs B A Z z n w s ω + qabs B A Z z n w s ω) := by
        refine sum_le_sum fun s _ => ?_
        rw [dAT_zero]
        exact mul_le_mul_of_nonneg_left (dYT_one S n w s ω) (mul_nonneg hn (norm_nonneg _))
    _ = (n : ℝ)⁻¹ ^ 2 * ∑ s, yabs B A Z z n w s ω ^ 2 +
          (n : ℝ)⁻¹ * ∑ s, qabs B A Z z n w s ω * yabs B A Z z n w s ω := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => by ring
    _ ≤ _ := by
        have h2 := sum_yabs_sq_le (B := B) (A := A) (Z := Z) (z := z) n w ω
        have h3 : 0 ≤ (n : ℝ)⁻¹ ^ 2 := by positivity
        have h4 := mul_le_mul_of_nonneg_left h2 h3
        linarith

/-- `γ₁`: `∑ |∂a| |∂𝒯| ≺ 2 n⁻¹ (1+φ)² (n⁻¹ c n² ϱ + K n² · 2Ξ)`. -/
theorem g1_T (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, dAT B A Z z n w s 1 ω * dYT B A Z z n w s 1 ω)
      (fun n w _ => (n : ℝ)⁻¹ * (2 * (1 + φ n w.1) ^ (1 + 1)) *
        ((n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) +
          K * (n : ℝ) ^ 2 * (XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1))) := by
  have S := H.std
  have hy := (sum_yabs S).det_mul (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  have hsum : SDom μ (U := Wx U p) (fun n w ω => ∑ s, dYT B A Z z n w s 1 ω)
      (fun n w _ => (n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) +
        K * (n : ℝ) ^ 2 * (XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1)) := by
    refine (hy.add (sum_qabs H)).mono_left (ξ' := fun n w ω => ∑ s, dYT B A Z z n w s 1 ω)
      fun n w ω => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun s _ => dYT_one S n w s ω
  exact SDom.weighted_sum (V := Wx U p) (St := Sx p)
    (g := fun n w s ω => dAT B A Z z n w s 1 ω) (w := fun n w s ω => dYT B A Z z n w s 1 ω)
    (d := fun n w => (n : ℝ)⁻¹ * (2 * (1 + φ n w.1) ^ (1 + 1)))
    (R := fun n w => (n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) +
        K * (n : ℝ) ^ 2 * (XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1))
    3 (card_sites S) (fun _ _ _ _ => norm_nonneg _) (fun n w => by
      have := S.phi_nonneg n w.1; positivity) (dA_unif S 1) hsum

/-- `γ₂`: `∑ |a| |∂²𝒯| ≺ (1+φ) β · n⁻¹ c n² ϱ`. -/
theorem g2_T (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, dAT B A Z z n w s 0 ω * dYT B A Z z n w s 2 ω)
      (fun n w _ => (1 + φ n w.1) ^ (2 - 1) * ((2 * K + 2) * (1 + φ n w.1) * rho2 z im_m φ n w.1) *
        ((n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1))) := by
  have S := H.std
  have hK := S.one_le
  have hy : SDom μ (U := Wx U p) (fun n w ω => ∑ s, dAT B A Z z n w s 0 ω)
      (fun n w _ => (n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1)) := by
    refine ((sum_yabs S).det_mul (fun n _ => (n : ℝ)⁻¹)
      fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)).mono_left
      (ξ' := fun n w ω => ∑ s, dAT B A Z z n w s 0 ω) fun n w ω => le_of_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => dAT_zero n w s ω
  have hw := SDom.weighted_sum (V := Wx U p) (St := Sx p)
    (g := fun n w s ω => dYT B A Z z n w s 2 ω) (w := fun n w s ω => dAT B A Z z n w s 0 ω)
    (d := fun n w => (1 + φ n w.1) ^ (2 - 1) * ((2 * K + 2) * (1 + φ n w.1) * rho2 z im_m φ n w.1))
    (R := fun n w => (n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1))
    3 (card_sites S) (fun _ _ _ _ => norm_nonneg _) (fun n w => by
      have := S.phi_nonneg n w.1; have := S.rho2_nonneg n w.1; positivity)
    (dY_unif H 2 (by norm_num)) hy
  refine hw.mono_left (ξ' := fun n w ω => ∑ s, dAT B A Z z n w s 0 ω * dYT B A Z z n w s 2 ω)
    fun n w ω => le_of_eq ?_
  exact sum_congr rfl fun s _ => mul_comm _ _

/-! ### The parity bound -/

/-- `ent8 ≺ 2 (1+φ)`. -/
theorem ent8_dom (S : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => Wx U p n × Sx p n) (fun n u ω =>
      ent8 (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.1.2.1 u.2.1 u.2.2)
      (fun n u _ => (1 + φ n u.1.1) + (1 + φ n u.1.1)) := by
  have hφ : ∀ n (u : Wx U p n × Sx p n), 0 ≤ 1 + φ n u.1.1 := fun n u => by
    linarith [S.phi_nonneg n u.1.1]
  have h1 := SDom.fin_sum (κ := Fin 4) (U := fun n => Wx U p n × Sx p n)
    (ξ := fun n u k ω => ‖(pairsJ u.2 k).1.1 ⬝ᵥ (Jmat (B n) (A n) (z n u.1.1) (Z n ω) *ᵥ
      (pairsJ u.2 k).2.1)‖) (ζ := fun n u _ => 1 + φ n u.1.1) (fun n u _ => hφ n u)
    (S.entry_bound.comap (V := fun n => (Wx U p n × Sx p n) × Fin 4) fun n u =>
      (u.1.1.1, pairsJ u.1.2 u.2))
  have h2 := SDom.fin_sum (κ := Fin 4) (U := fun n => Wx U p n × Sx p n)
    (ξ := fun n u k ω => ‖(pairsF u.1.2 u.2 k).1.1 ⬝ᵥ (Jmat (B n) (A n) (z n u.1.1) (Z n ω) *ᵥ
      (pairsF u.1.2 u.2 k).2.1)‖) (ζ := fun n u _ => 1 + φ n u.1.1) (fun n u _ => hφ n u)
    (S.entry_bound.comap (V := fun n => (Wx U p n × Sx p n) × Fin 4) fun n u =>
      (u.1.1.1, pairsF u.1.1.2 u.1.2 u.2))
  refine (h1.add h2).mono_left (ξ' := fun n (u : Wx U p n × Sx p n) ω =>
    ent8 (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.1.2.1 u.2.1 u.2.2) fun n u ω => le_of_eq ?_
  exact ent8_eq _ _ _

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem dAT_two_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (s : Sx p n)
    (ω : Ω n) : dAT B A Z z n w s 2 ω ≤ (n : ℝ)⁻¹ *
      (16 * (ent8 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2 ^ 2 *
        mix4 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2)) := by
  have hB := S.symm_B n
  have hA := S.symm_A n
  have hz := S.im_z n w.1
  have h1 := jl_contDiff hB hA hz (Z n ω) s.1 s.2 (Pi.single (lab1 s.2) 1)
    (w.2.1 *ᵥ Pi.single (lab2 s.1) 1)
  have h2 := jl_contDiff hB hA hz (Z n ω) s.1 s.2 (Pi.single (lab2 s.1) 1)
    (w.2.1 *ᵥ Pi.single (lab1 s.2) 1)
  have hs : ∀ k : ℕ, ContDiff ℝ k (fun t => ycoef (B n) (A n) (z n w.1) w.2.1
      (replaceRealEntry (Z n ω) s.1 s.2 t) s.1 s.2) :=
    fun k => by rw [ycoef_line]; exact (h1 k).add (h2 k)
  have e : dAT B A Z z n w s 2 ω = (n : ℝ)⁻¹ *
      ‖iteratedDeriv 2 (fun t => ycoef (B n) (A n) (z n w.1) w.2.1
        (replaceRealEntry (Z n ω) s.1 s.2 t) s.1 s.2) (Z n ω s.1 s.2)‖ := by
    change ‖iteratedDeriv 2 (fun t => ninv (Fin n) * ycoef (B n) (A n) (z n w.1) w.2.1
      (replaceRealEntry (Z n ω) s.1 s.2 t) s.1 s.2) (Z n ω s.1 s.2)‖ = _
    rw [congrFun (iteratedDeriv_cmul hs (ninv (Fin n)) 2), norm_mul, ninv_norm, Fintype.card_fin]
  rw [e]
  exact mul_le_mul_of_nonneg_left (y_two_le (F := w.2.1) hB hA hz (Z n ω) s.1 s.2)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

omit [∀ n, MeasurableSpace (Ω n)] in
theorem sum_mix4 (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    ∑ s : Sx p n, mix4 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2 =
      mixS B A Z z n (w.1, oneB n) ω + mixS B A Z z n w ω := by
  simp only [mixS, oneB, mix4, mul_one, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- **The parity bound**: `∑ |∂² a| ≺ n⁻¹ · 16 · 4(1+φ)² · 2 c n² ϱ`. -/
theorem parity_T (S : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := Wx U p) (fun n w ω => ∑ s, dAT B A Z z n w s 2 ω)
      (fun n w _ => (n : ℝ)⁻¹ * ((16 * ((1 + φ n w.1) + (1 + φ n w.1)) ^ 2) *
        (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1 + cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1))) := by
  have hK := S.one_le
  have hφ : ∀ n (w : Wx U p n), 0 ≤ 1 + φ n w.1 := fun n w => by linarith [S.phi_nonneg n w.1]
  have he2 := ((ent8_dom S).pow (fun n u ω => by unfold ent8; positivity)
    (fun n u _ => by have := hφ n u.1; positivity) 2).det_mul (fun _ _ => (16 : ℝ))
    fun _ _ => by norm_num
  have hm : SDom μ (U := Wx U p) (fun n w ω =>
      ∑ s : Sx p n, mix4 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2)
      (fun n w _ => cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1 +
        cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) :=
    (((mix_dom S).comap (V := Wx U p) fun n w => (w.1, oneB n)).add (mix_dom S)).mono_left
      (ξ' := fun n (w : Wx U p n) ω => ∑ s : Sx p n, mix4 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2)
      fun n w ω => le_of_eq (sum_mix4 n w ω)
  have hw := SDom.weighted_sum (V := Wx U p) (St := Sx p)
    (g := fun n w s ω => 16 * ent8 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2 ^ 2)
    (w := fun n w s ω => mix4 (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1 s.1 s.2)
    (d := fun n w => 16 * ((1 + φ n w.1) + (1 + φ n w.1)) ^ 2)
    (R := fun n w => cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1 +
        cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1)
    3 (card_sites S) (fun n w s ω => by unfold mix4; positivity) (fun n w => by positivity) he2 hm
  refine (hw.det_mul (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)).mono_left
    (ξ' := fun n w ω => ∑ s, dAT B A Z z n w s 2 ω) fun n w ω => ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => (dAT_two_le S n w s ω).trans (le_of_eq ?_)
  ring

end Stoch

end AnisotropicLocalLaws
