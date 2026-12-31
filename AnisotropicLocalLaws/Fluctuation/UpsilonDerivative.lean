import AnisotropicLocalLaws.Fluctuation.AnisotropicFunctions

/-! # Entry derivatives of the bilinear forms of `Υ°`

`U_form_eq` expands the bilinear form of `Υ°` into resolvent and block-trace terms.
`iteratedDeriv_clm_J` differentiates any bounded linear image of the resolvent.
`U_deriv_le` bounds the fluctuation derivatives by derivatives of these products.
`QAss.Upsilon_derivative` gives the stochastic scale `(1 + φ)^(r + 2)` at every fixed order.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### One matrix size -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- The bilinear form of `Υ°` is `x y - x L₀ J y` plus
the normalized sum of two block-trace terms and two double-resolvent terms. -/
theorem U_form_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ)
    (x y : Idx p n → ℂ) :
    x ⬝ᵥ (Upso B A z M *ᵥ y) =
      x ⬝ᵥ y - x ⬝ᵥ ((L0 B A z * Jmat B A z M) *ᵥ y) +
        ninv n * (Matrix.trace (P2 * Jmat B A z M) * x ⬝ᵥ ((P1 * Jmat B A z M) *ᵥ y) +
          Matrix.trace (P1 * Jmat B A z M) * x ⬝ᵥ ((P2 * Jmat B A z M) *ᵥ y) +
          x ⬝ᵥ ((P1 * Jmat B A z M * P2 * Jmat B A z M) *ᵥ y) +
          x ⬝ᵥ ((P2 * Jmat B A z M * P1 * Jmat B A z M) *ᵥ y)) := by
  rw [Upso_J_only hB hA hz, Gam_eq_proj, J_symm hB hA hz]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mul,
    Matrix.add_mul, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- The derivatives of a bounded linear image of `J` along the entry `(μ, i)`. -/
theorem iteratedDeriv_clm_J {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n) (i : p)
    (T : Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] E) (k : ℕ) :
    iteratedDeriv k (fun t => T (Jmat B A z (replaceRealEntry M μ i t))) (M μ i) =
      T (((-1 : ℝ) ^ k * (k.factorial : ℝ)) • (Jmat B A z M * (Dmat μ i * Jmat B A z M) ^ k)) := by
  have hg := J_contDiff hB hA hz M μ i
  have hd : ∀ k t, DifferentiableAt ℝ (iteratedDeriv k
      (fun t => Jmat B A z (replaceRealEntry M μ i t))) t := fun k t =>
    ((hg (k + 1)).differentiable_iteratedDeriv' k) t
  rw [congrFun (iteratedDeriv_continuousLinear_apply T _ hd k) (M μ i), J_iteratedDeriv hB hA hz]

/-- `t ↦ x ⬝ (F₁ J(t) F₂) y` as a bounded linear image of `J`. -/
noncomputable def formCLM (F₁ F₂ : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) :
    Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] ℂ :=
  (matrixBilinearCLM x y).comp (((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ)).flip F₂).comp
    (ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) F₁))

theorem formCLM_apply (F₁ F₂ M : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) :
    formCLM F₁ F₂ x y M = x ⬝ᵥ ((F₁ * M * F₂) *ᵥ y) := by
  simp [formCLM, matrixBilinearCLM_apply]

/-- `Tr(G J)` through entries: `|∂^j Tr(G J)| ≤ ∑_c |∂^j (e_c ⬝ G J e_c)|`. -/
theorem trace_deriv_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n)
    (i : p) (G : Matrix (Idx p n) (Idx p n) ℂ) (j : ℕ) :
    ‖iteratedDeriv j (fun t => Matrix.trace (G * Jmat B A z (replaceRealEntry M μ i t))) (M μ i)‖ ≤
      ∑ c : Idx p n, ‖iteratedDeriv j (fun t => (Pi.single c 1 : Idx p n → ℂ) ⬝ᵥ
        ((G * Jmat B A z (replaceRealEntry M μ i t) * 1) *ᵥ Pi.single c 1)) (M μ i)‖ := by
  have h1 := iteratedDeriv_clm_J hB hA hz M μ i (trCLM G) j
  simp only [trCLM_apply] at h1
  rw [h1]
  have h2 : ∀ c : Idx p n, iteratedDeriv j (fun t => (Pi.single c 1 : Idx p n → ℂ) ⬝ᵥ
      ((G * Jmat B A z (replaceRealEntry M μ i t) * 1) *ᵥ Pi.single c 1)) (M μ i) =
        (G * (((-1 : ℝ) ^ j * (j.factorial : ℝ)) • (Jmat B A z M * (Dmat μ i * Jmat B A z M) ^ j)))
          c c := by
    intro c
    have h := iteratedDeriv_clm_J hB hA hz M μ i (formCLM G 1 (Pi.single c 1) (Pi.single c 1)) j
    simp only [formCLM_apply] at h
    rw [h, mul_one, ← entry_form]
  simp only [h2]
  rw [Matrix.trace]
  exact norm_sum_le _ _

theorem form_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n)
    (i : p) (T : Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] ℂ) (k : ℕ) :
    ContDiff ℝ k (fun t => T (Jmat B A z (replaceRealEntry M μ i t))) :=
  T.contDiff.comp (J_contDiff hB hA hz M μ i k)

theorem form2_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n)
    (i : p) (F₁ F₂ : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (k : ℕ) :
    ContDiff ℝ k (fun t => x ⬝ᵥ ((F₁ * Jmat B A z (replaceRealEntry M μ i t) * F₂ *
      Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)) := by
  have hJ := J_contDiff hB hA hz M μ i k
  exact (matrixBilinearCLM x y).contDiff.comp (((contDiff_const.mul hJ).mul contDiff_const).mul hJ)

/-- The norm of each entry derivative of the bilinear form of `Υ°`
is bounded by the displayed linear, block-trace, and double-resolvent derivatives. -/
theorem U_deriv_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n)
    (i : p) (x y : Idx p n → ℂ) (l : ℕ) :
    ‖iteratedDeriv l (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry M μ i t) *ᵥ y)) (M μ i)‖ ≤
      ‖x ⬝ᵥ y‖ + ‖iteratedDeriv l (fun t => x ⬝ᵥ ((L0 B A z *
          Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)) (M μ i)‖ +
        ‖ninv n‖ * ((∑ j ∈ range (l + 1), (l.choose j : ℝ) *
            (‖iteratedDeriv j (fun t => Matrix.trace (P2 * Jmat B A z (replaceRealEntry M μ i t)))
              (M μ i)‖ * ‖iteratedDeriv (l - j) (fun t => x ⬝ᵥ ((P1 *
                Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)) (M μ i)‖)) +
          (∑ j ∈ range (l + 1), (l.choose j : ℝ) *
            (‖iteratedDeriv j (fun t => Matrix.trace (P1 * Jmat B A z (replaceRealEntry M μ i t)))
              (M μ i)‖ * ‖iteratedDeriv (l - j) (fun t => x ⬝ᵥ ((P2 *
                Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)) (M μ i)‖)) +
          ‖iteratedDeriv l (fun t => x ⬝ᵥ ((P1 * Jmat B A z (replaceRealEntry M μ i t) * P2 *
            Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)) (M μ i)‖ +
          ‖iteratedDeriv l (fun t => x ⬝ᵥ ((P2 * Jmat B A z (replaceRealEntry M μ i t) * P1 *
            Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)) (M μ i)‖) := by
  set t₀ := M μ i
  -- the pieces and their smoothness
  set f1 : ℝ → ℂ := fun t => x ⬝ᵥ ((L0 B A z * Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)
  set f2 : ℝ → ℂ := fun t => Matrix.trace (P2 * Jmat B A z (replaceRealEntry M μ i t))
  set g2 : ℝ → ℂ := fun t => x ⬝ᵥ ((P1 * Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)
  set f3 : ℝ → ℂ := fun t => Matrix.trace (P1 * Jmat B A z (replaceRealEntry M μ i t))
  set g3 : ℝ → ℂ := fun t => x ⬝ᵥ ((P2 * Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)
  set f4 : ℝ → ℂ := fun t => x ⬝ᵥ ((P1 * Jmat B A z (replaceRealEntry M μ i t) * P2 *
    Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)
  set f5 : ℝ → ℂ := fun t => x ⬝ᵥ ((P2 * Jmat B A z (replaceRealEntry M μ i t) * P1 *
    Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y)
  have c1 : ∀ k : ℕ, ContDiff ℝ k f1 := fun k => by
    have := form_contDiff hB hA hz M μ i (formCLM (L0 B A z) 1 x y) k
    simpa only [formCLM_apply, mul_one] using this
  have c2 : ∀ k : ℕ, ContDiff ℝ k f2 := fun k => by
    have := form_contDiff hB hA hz M μ i (trCLM P2) k
    simpa only [trCLM_apply] using this
  have d2 : ∀ k : ℕ, ContDiff ℝ k g2 := fun k => by
    have := form_contDiff hB hA hz M μ i (formCLM P1 1 x y) k
    simpa only [formCLM_apply, mul_one] using this
  have c3 : ∀ k : ℕ, ContDiff ℝ k f3 := fun k => by
    have := form_contDiff hB hA hz M μ i (trCLM P1) k
    simpa only [trCLM_apply] using this
  have d3 : ∀ k : ℕ, ContDiff ℝ k g3 := fun k => by
    have := form_contDiff hB hA hz M μ i (formCLM P2 1 x y) k
    simpa only [formCLM_apply, mul_one] using this
  have c4 : ∀ k : ℕ, ContDiff ℝ k f4 := fun k => form2_contDiff hB hA hz M μ i P1 P2 x y k
  have c5 : ∀ k : ℕ, ContDiff ℝ k f5 := fun k => form2_contDiff hB hA hz M μ i P2 P1 x y k
  have hF : ∀ k : ℕ, ContDiff ℝ k (fun t => f2 t * g2 t + f3 t * g3 t + f4 t + f5 t) := fun k =>
    ((((c2 k).mul (d2 k)).add ((c3 k).mul (d3 k))).add (c4 k)).add (c5 k)
  have e : (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry M μ i t) *ᵥ y)) = fun t =>
      (x ⬝ᵥ y - f1 t) + ninv n * (f2 t * g2 t + f3 t * g3 t + f4 t + f5 t) := by
    funext t
    rw [U_form_eq hB hA hz]
  rw [e, iteratedDeriv_fun_add ((contDiff_const.sub (c1 l)).contDiffAt)
      ((contDiff_const.mul (hF l)).contDiffAt),
    iteratedDeriv_fun_sub contDiff_const.contDiffAt (c1 l).contDiffAt, iteratedDeriv_const,
    congrFun (iteratedDeriv_cmul hF (ninv n) l) t₀]
  have hC : ‖(if l = 0 then x ⬝ᵥ y else 0)‖ ≤ ‖x ⬝ᵥ y‖ := by
    split_ifs <;> simp
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hC le_rfl)) ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [iteratedDeriv_fun_add (((((c2 l).mul (d2 l)).add ((c3 l).mul (d3 l))).add (c4 l)).contDiffAt)
      (c5 l).contDiffAt,
    iteratedDeriv_fun_add ((((c2 l).mul (d2 l)).add ((c3 l).mul (d3 l))).contDiffAt)
      (c4 l).contDiffAt,
    iteratedDeriv_fun_add (((c2 l).mul (d2 l)).contDiffAt) (((c3 l).mul (d3 l)).contDiffAt)]
  have l2 := leib_two l (c2 l) (d2 l) t₀ (P := fun j => ‖iteratedDeriv j f2 t₀‖)
    (Q := fun j => ‖iteratedDeriv j g2 t₀‖) (fun _ => le_rfl) (fun _ => le_rfl)
  have l3 := leib_two l (c3 l) (d3 l) t₀ (P := fun j => ‖iteratedDeriv j f3 t₀‖)
    (Q := fun j => ‖iteratedDeriv j g3 t₀‖) (fun _ => le_rfl) (fun _ => le_rfl)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add l2 l3)) le_rfl)) le_rfl)

end Det

/-! ### The random matrix -/

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The pair (index, site). -/
abbrev Vu (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := Ux U p n × Sx p n

/-- `KL⁻¹ L₀` as an element of the unit ball of matrices. -/
noncomputable def L0B (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (n : ℕ) (u : U n) : MBall p n :=
  ⟨((KL : ℂ)⁻¹) • L0 (B n) (A n) (z n u), by
    have h1 := H.one_le_KL
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc KL⁻¹ * ‖L0 (B n) (A n) (z n u)‖ ≤ KL⁻¹ * KL :=
          mul_le_mul_of_nonneg_left (H.norm_L0 n u) (inv_nonneg.mpr (by linarith))
      _ = 1 := inv_mul_cancel₀ (by linarith)⟩

/-- The first-block projection as an element of the unit ball of matrices. -/
def P1B (n : ℕ) : MBall p n := ⟨P1, norm_P1_le⟩
def P2B (n : ℕ) : MBall p n := ⟨P2, norm_P2_le⟩

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- Entry derivatives of order `r` of a bilinear resolvent form with
deterministic unit-ball matrix factors have stochastic scale `(1 + φ)^(r + 1)`. -/
theorem QAss.dform (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ)
    (F₁ F₂ : ∀ n, U n → MBall p n) (xx yy : ∀ n, Vu U p n → Ball p n) :
    SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (fun t => (xx n u).1 ⬝ᵥ
      (((F₁ n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) *
        (F₂ n u.1.1).1) *ᵥ (yy n u).1)) (Z n ω u.2.1 u.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1) ^ (r + 1)) :=
  H.std.derivative_bound_i r |>.comap fun n (u : Vu U p n) => ((u.1.1, (xx n u, yy n u), u.2),
    (F₁ n u.1.1, F₂ n u.1.1))

/-- Entry derivatives of order `r` of a bilinear product with two resolvents
and deterministic unit-ball factors have stochastic scale `(1 + φ)^r nrho`. -/
theorem QAss.dform2 (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ)
    (F₁ F₂ F₃ : ∀ n, U n → MBall p n) (xx yy : ∀ n, Vu U p n → Ball p n) :
    SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (fun t => (xx n u).1 ⬝ᵥ
      (((F₁ n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) *
        (F₂ n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) *
        (F₃ n u.1.1).1) *ᵥ (yy n u).1)) (Z n ω u.2.1 u.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1) ^ r * nrho z im_m φ n u.1.1) :=
  H.std.derivative_bound_ii r |>.comap fun n (u : Vu U p n) => ((u.1.1, (xx n u, yy n u), u.2),
    (F₁ n u.1.1, F₂ n u.1.1, F₃ n u.1.1))

/-- `n⁻¹ |∂^j Tr(P J)| ≺ (K+2)(1+φ)^{j+1}`. -/
theorem QAss.dtrace (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (j : ℕ) (G : ∀ n, U n → MBall p n) :
    SDom μ (U := Vu U p) (fun n u ω => ‖ninv (Fin n)‖ * ‖iteratedDeriv j (fun t => Matrix.trace
      ((G n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)))
        (Z n ω u.2.1 u.2.2)‖) (fun n u _ => (K + 2) * (1 + φ n u.1.1) ^ (j + 1)) := by
  have S := H.std
  have hφ : ∀ n (u : U n), 0 ≤ 1 + φ n u := fun n u => by linarith [S.phi_nonneg n u]
  -- the entries `e_c ⬝ G J e_c`, uniformly in `c`
  have h1 : SDom μ (U := fun n => Vu U p n × Ix p n) (fun n u ω => ‖iteratedDeriv j (fun t =>
      (Pi.single u.2 1 : Ix p n → ℂ) ⬝ᵥ (((G n u.1.1.1).1 * Jmat (B n) (A n) (z n u.1.1.1)
        (replaceRealEntry (Z n ω) u.1.2.1 u.1.2.2 t) * 1) *ᵥ Pi.single u.2 1)) (Z n ω u.1.2.1 u.1.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1.1) ^ (j + 1)) :=
    H.std.derivative_bound_i j |>.comap fun n (u : Vu U p n × Ix p n) =>
      ((u.1.1.1, (Standing.eB u.2, Standing.eB u.2), u.1.2), (G n u.1.1.1, oneB n))
  have h2 := SDom.sum (ξ := fun n (u : Vu U p n) (c : Ix p n) ω => ‖iteratedDeriv j (fun t =>
      (Pi.single c 1 : Ix p n → ℂ) ⬝ᵥ (((G n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) * 1) *ᵥ Pi.single c 1)) (Z n ω u.2.1 u.2.2)‖)
    (ζ := fun n u _ _ => (1 + φ n u.1.1) ^ (j + 1)) 2 (card_ix S) h1
  have h3 := h2.det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _)
  refine (h3.mono_left fun n u ω => mul_le_mul_of_nonneg_left
    (trace_deriv_le (S.symm_B n) (S.symm_A n) (S.im_z n u.1.1) (Z n ω) u.2.1 u.2.2 _ j)
    (norm_nonneg _)).mono_right fun n u ω => ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [ninv_norm, Fintype.card_fin, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hφ n u.1.1) _)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp only [Nat.cast_zero, inv_zero, zero_mul]; linarith [S.one_le]
  · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hn]
    linarith [card_ix_le S n]

/-- For each fixed `r`, entry derivatives of the bilinear form of `Υ°` have scale
`(1 + φ)^(r + 2)`, uniformly in spectral labels,
unit-ball vectors, and the differentiated site. -/
theorem QAss.Upsilon_derivative (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ) :
    SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (yU B A z Z n u.1 u.2 ω)
      (Z n ω u.2.1 u.2.2)‖) (fun n u _ => (1 + φ n u.1.1) ^ (r + 2)) := by
  have S := H.std
  have hK := S.one_le
  have hKL := H.one_le_KL
  have hφ : ∀ n (u : U n), 0 ≤ 1 + φ n u := fun n u => by linarith [S.phi_nonneg n u]
  have hφ1 : ∀ n (u : U n), 1 ≤ 1 + φ n u := fun n u => by linarith [S.phi_nonneg n u]
  set Φ : ∀ n, Vu U p n → Ω n → ℝ := fun n u _ => (1 + φ n u.1.1) ^ (r + 2)
  have hΦ : ∀ n u ω, 0 ≤ Φ n u ω := fun n u _ => pow_nonneg (hφ n u.1.1) _
  have mono : ∀ n (u : Vu U p n) {a : ℕ}, a ≤ r + 2 → (1 + φ n u.1.1) ^ a ≤ (1 + φ n u.1.1) ^ (r + 2) :=
    fun n u a ha => pow_le_pow_right₀ (hφ1 n u.1.1) ha
  -- the constant
  have t0 : SDom μ (U := Vu U p) (fun n u _ => ‖u.1.2.1.1 ⬝ᵥ u.1.2.2.1‖) Φ :=
    SDom.of_le hΦ fun n u ω => by
      have h := norm_dotProduct_le_energy u.1.2.1.1 u.1.2.2.1
      have h1 := u.1.2.1.2
      have h2 := u.1.2.2.2
      have : (1 : ℝ) ≤ Φ n u ω := one_le_pow₀ (hφ1 n u.1.1)
      linarith
  -- the term `L₀ J`
  have t1 : SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (fun t => u.1.2.1.1 ⬝ᵥ
      ((L0 (B n) (A n) (z n u.1.1) * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)) *ᵥ u.1.2.2.1)) (Z n ω u.2.1 u.2.2)‖) Φ := by
    have h := (H.dform r (L0B H) (fun n (_ : U n) => oneB n) (fun n (u : Vu U p n) => u.1.2.1)
      (fun n (u : Vu U p n) => u.1.2.2)).det_mul (fun _ _ => KL) (fun _ _ => by linarith)
    refine SDom.of_const_mul KL hΦ ((h.mono_left fun n u ω => le_of_eq ?_).mono_right
      fun n u ω => mul_le_mul_of_nonneg_left (mono n u (by omega)) (by linarith))
    have hc : ∀ k : ℕ, ContDiff ℝ k (fun t => u.1.2.1.1 ⬝ᵥ (((L0B H n u.1.1).1 *
        Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) * (oneB n).1) *ᵥ
          u.1.2.2.1)) := fun k => by
      have := form_contDiff (S.symm_B n) (S.symm_A n) (S.im_z n u.1.1) (Z n ω) u.2.1 u.2.2
        (formCLM (L0B H n u.1.1).1 (oneB n).1 u.1.2.1.1 u.1.2.2.1) k
      simpa only [formCLM_apply] using this
    have e : (fun t => u.1.2.1.1 ⬝ᵥ ((L0 (B n) (A n) (z n u.1.1) * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)) *ᵥ u.1.2.2.1)) = fun t => (KL : ℂ) *
          (u.1.2.1.1 ⬝ᵥ (((L0B H n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1)
            (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) * (oneB n).1) *ᵥ u.1.2.2.1)) := by
      funext t
      simp only [L0B, oneB, mul_one, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, ← mul_assoc]
      rw [mul_inv_cancel₀ (by exact_mod_cast (by linarith : (0 : ℝ) < KL).ne'), one_mul]
    rw [e, congrFun (iteratedDeriv_cmul hc (KL : ℂ) r), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  -- the trace terms
  have tr : ∀ (G₁ G₂ : ∀ n, U n → MBall p n), SDom μ (U := Vu U p) (fun n u ω => ‖ninv (Fin n)‖ *
      ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (‖iteratedDeriv j (fun t => Matrix.trace
        ((G₁ n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)))
          (Z n ω u.2.1 u.2.2)‖ * ‖iteratedDeriv (r - j) (fun t => u.1.2.1.1 ⬝ᵥ (((G₂ n u.1.1).1 *
            Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)) *ᵥ u.1.2.2.1))
              (Z n ω u.2.1 u.2.2)‖)) Φ := by
    intro G₁ G₂
    have hs : ∀ j ∈ range (r + 1), SDom μ (U := Vu U p) (fun n u ω => (r.choose j : ℝ) *
        ((‖ninv (Fin n)‖ * ‖iteratedDeriv j (fun t => Matrix.trace ((G₁ n u.1.1).1 *
          Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)))
            (Z n ω u.2.1 u.2.2)‖) * ‖iteratedDeriv (r - j) (fun t => u.1.2.1.1 ⬝ᵥ
              (((G₂ n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1)
                (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)) *ᵥ u.1.2.2.1)) (Z n ω u.2.1 u.2.2)‖)) Φ := by
      intro j hj
      have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hb := H.dform (r - j) G₂ (fun n (_ : U n) => oneB n) (fun n (u : Vu U p n) => u.1.2.1) (fun n (u : Vu U p n) => u.1.2.2)
      have hb' : SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv (r - j) (fun t => u.1.2.1.1 ⬝ᵥ
          (((G₂ n u.1.1).1 * Jmat (B n) (A n) (z n u.1.1)
            (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)) *ᵥ u.1.2.2.1)) (Z n ω u.2.1 u.2.2)‖)
          (fun n u _ => (1 + φ n u.1.1) ^ (r - j + 1)) :=
        hb.mono_left fun n u ω => le_of_eq (by simp only [oneB, mul_one])
      have hm := (SDom.mul (fun _ _ _ => norm_nonneg _)
        (fun n (u : Vu U p n) _ => mul_nonneg (by linarith) (pow_nonneg (hφ n u.1.1) _))
        (H.dtrace j G₁) hb').det_mul
        (fun _ _ => (r.choose j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      refine SDom.of_const_mul ((r.choose j : ℝ) * (K + 2)) hΦ (hm.mono_right fun n u ω => ?_)
      have e : (1 + φ n u.1.1) ^ (j + 1) * (1 + φ n u.1.1) ^ (r - j + 1) =
          (1 + φ n u.1.1) ^ (r + 2) := by rw [← pow_add]; congr 1; omega
      calc (r.choose j : ℝ) * ((K + 2) * (1 + φ n u.1.1) ^ (j + 1) * (1 + φ n u.1.1) ^ (r - j + 1))
          = (r.choose j : ℝ) * (K + 2) * Φ n u ω := by rw [mul_assoc (K + 2), e]; ring
        _ ≤ _ := le_rfl
    refine (SDom.finset_sum (range (r + 1)) hΦ hs).mono_left fun n u ω => le_of_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  -- the products of two `J`
  have t4 : ∀ (G₁ G₂ : ∀ n, U n → MBall p n), SDom μ (U := Vu U p) (fun n u ω =>
      ‖ninv (Fin n)‖ * ‖iteratedDeriv r (fun t => u.1.2.1.1 ⬝ᵥ (((G₁ n u.1.1).1 *
        Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t) * (G₂ n u.1.1).1 *
        Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.2.1 u.2.2 t)) *ᵥ u.1.2.2.1))
          (Z n ω u.2.1 u.2.2)‖) Φ := by
    intro G₁ G₂
    have h := (H.dform2 r G₁ G₂ (fun n (_ : U n) => oneB n) (fun n (u : Vu U p n) => u.1.2.1)
      (fun n (u : Vu U p n) => u.1.2.2)).det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _)
    refine (h.mono_left fun n u ω => le_of_eq (by simp only [oneB, mul_one])).mono_right_ev ?_
    filter_upwards [H.rho_le, eventually_natCast_pos] with n hρ hn u ω
    rw [ninv_norm, Fintype.card_fin, nrho_eq S hn, Real.sq_sqrt (S.rho2_nonneg n u.1.1)]
    calc (n : ℝ)⁻¹ * ((1 + φ n u.1.1) ^ r * (n * rho2 z im_m φ n u.1.1))
        = (1 + φ n u.1.1) ^ r * rho2 z im_m φ n u.1.1 := by field_simp
      _ ≤ (1 + φ n u.1.1) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (hρ u.1.1) (pow_nonneg (hφ n u.1.1) _)
      _ ≤ _ := by rw [mul_one]; exact mono n u (by omega)
  -- assembly
  have hall := ((t0.add t1).add ((((tr (fun n (_ : U n) => P2B n) (fun n (_ : U n) => P1B n)).add
    (tr (fun n (_ : U n) => P1B n) (fun n (_ : U n) => P2B n))).add (t4 (fun n (_ : U n) => P1B n) (fun n (_ : U n) => P2B n))).add
      (t4 (fun n (_ : U n) => P2B n) (fun n (_ : U n) => P1B n))))
  refine SDom.of_const_mul 6 hΦ ((hall.mono_right fun n u ω => ?_).mono_left fun n u ω => ?_)
  · linarith [hΦ n u ω]
  · refine (U_deriv_le (S.symm_B n) (S.symm_A n) (S.im_z n u.1.1) (Z n ω) u.2.1 u.2.2
      u.1.2.1.1 u.1.2.2.1 r).trans (le_of_eq ?_)
    simp only [P1B, P2B]
    ring

end Fam

end AnisotropicLocalLaws
