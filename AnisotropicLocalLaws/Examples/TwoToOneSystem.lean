import AnisotropicLocalLaws.Component.BulkExample
import AnisotropicLocalLaws.LocalLaw.FullSpectrum

/-! # The scalar system at column-to-row ratio two

`twoToOneS` defines the square-root branch for identity population and zero deformation.
`twoToOne_mdet` gives the deterministic transform in closed form in the upper half-plane.
`twoToOne_quad` proves its quadratic equation.
`twoToOne_regBulk` establishes bulk regularity on the interval between the two edges.
-/

open Filter Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-! ### The two edges -/

/-- The lower edge `(√2 - 1)² = 3 - 2√2`. -/
noncomputable def twoToOneL : ℝ := 3 - 2 * √2

/-- The upper edge `(√2 + 1)² = 3 + 2√2`. -/
noncomputable def twoToOneU : ℝ := 3 + 2 * √2

/-- `7/5 < √2 < 3/2`. -/
theorem twoToOne_sqrt_two : 7 / 5 < √2 ∧ √2 < 3 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem twoToOne_five_lt : 5 < twoToOneU - twoToOneL := by rw [twoToOneL, twoToOneU]; linarith [twoToOne_sqrt_two.1]

/-- `(x - l)(x - u) = (x - 3)² - 8`. -/
theorem twoToOne_disc (x : ℝ) : (x - twoToOneL) * (x - twoToOneU) = (x - 3) ^ 2 - 8 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [twoToOneL, twoToOneU]; linear_combination -4 * h

/-! ### The square root -/

/-- `S(z) = i (z - l)^{1/2} (u - z)^{1/2}`, principal branches. -/
noncomputable def twoToOneS (z : ℂ) : ℂ :=
  Complex.I * ((z - twoToOneL) ^ (1 / 2 : ℂ) * (twoToOneU - z) ^ (1 / 2 : ℂ))

/-- `h(z) = (1 + z + S(z))/2`. -/
noncomputable def twoToOneH (z : ℂ) : ℂ := (1 + z + twoToOneS z) / 2

theorem twoToOne_cpow_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

/-- The principal root of a nonreal number has positive real part. -/
theorem twoToOne_root {w : ℂ} (hw : w.im ≠ 0) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ 2 * ((w ^ (1 / 2 : ℂ)).re * (w ^ (1 / 2 : ℂ)).im) = w.im := by
  have h2 : 2 * ((w ^ (1 / 2 : ℂ)).re * (w ^ (1 / 2 : ℂ)).im) = w.im := by
    have h := congrArg Complex.im (twoToOne_cpow_sq w)
    rw [sq, Complex.mul_im] at h
    linarith
  refine ⟨lt_of_le_of_ne ?_ fun h0 => hw ?_, h2⟩
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_re]
    refine mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [Complex.neg_pi_lt_arg w]
    · linarith [Complex.arg_le_pi w]
  · rw [← h2, ← h0]; ring

theorem twoToOneS_sq (z : ℂ) : twoToOneS z ^ 2 = (z - 3) ^ 2 - 8 := by
  have h : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [twoToOneS, mul_pow, mul_pow, twoToOne_cpow_sq, twoToOne_cpow_sq, Complex.I_sq, twoToOneL, twoToOneU]
  push_cast
  linear_combination -4 * h

theorem twoToOneS_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (twoToOneS z).im := by
  have i1 : (z - twoToOneL).im = z.im := by simp
  have i2 : (twoToOneU - z).im = -z.im := by simp
  obtain ⟨a1, a2⟩ := twoToOne_root (w := z - twoToOneL) (by rw [i1]; exact hz.ne')
  obtain ⟨b1, b2⟩ := twoToOne_root (w := twoToOneU - z) (by rw [i2]; exact neg_ne_zero.mpr hz.ne')
  rw [twoToOneS, Complex.I_mul_im, Complex.mul_re]
  generalize (z - twoToOneL) ^ (1 / 2 : ℂ) = a at *
  generalize (twoToOneU - z) ^ (1 / 2 : ℂ) = b at *
  have a3 : 0 < a.im := pos_of_mul_pos_right (by linarith : 0 < a.re * a.im) a1.le
  have b3 : b.im < 0 := by
    by_contra hc
    have := mul_nonneg b1.le (not_lt.mp hc)
    linarith
  nlinarith [mul_pos a1 b1, mul_pos a3 (neg_pos.mpr b3)]

theorem twoToOneH_im {z : ℂ} : (twoToOneH z).im = (z.im + (twoToOneS z).im) / 2 := by
  rw [twoToOneH, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  simp

theorem twoToOneH_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (twoToOneH z).im := by
  rw [twoToOneH_im]; linarith [twoToOneS_im_pos hz]

/-- `h² - (1 + z) h + 2 z = 0`. -/
theorem twoToOneH_quad (z : ℂ) : twoToOneH z ^ 2 - (1 + z) * twoToOneH z + 2 * z = 0 := by
  rw [twoToOneH]; linear_combination (1 / 4 : ℂ) * twoToOneS_sq z

/-! ### The solution of the scalar system -/

section Model
variable {n : ℕ}

theorem twoToOne_trace_Mof (hn : 1 ≤ n) (z q : ℂ) :
    ninv (Fin n) * Matrix.trace (Mof (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) z q) =
      2 * (q - z)⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : Mof (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) z q = (q - z)⁻¹ • 1 := by
    rw [Mof, ← inv_smul_one_id]
    congr 1
    ext i j
    simp
  rw [h, Matrix.trace_smul, Matrix.trace_one, ninv, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp

theorem twoToOne_facts {z : ℂ} (hz : 0 < z.im) :
    twoToOneH z ≠ 0 ∧ twoToOneH z - 2 ≠ 0 ∧ (1 + -2 / twoToOneH z)⁻¹ = z - twoToOneH z := by
  have hi := twoToOneH_im_pos hz
  have h0 : twoToOneH z ≠ 0 := fun h => by rw [h] at hi; simp at hi
  have h2 : twoToOneH z - 2 ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; exact hi.ne' this
  refine ⟨h0, h2, ?_⟩
  have e : 1 + -2 / twoToOneH z = (twoToOneH z - 2) / twoToOneH z := by field_simp; ring
  rw [e, inv_div, div_eq_iff h2]
  linear_combination twoToOneH_quad z

/-- **The closed form**: `m(z) = -2/h(z)` on the upper half plane, for every `n ≥ 1`. -/
theorem twoToOne_mdet (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) z =
      -2 / twoToOneH z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h0, -, h3⟩ := twoToOne_facts hz
  refine (existsUnique_solvesDyson (by simp) (by simp) hz).unique (mdet_spec (by simp) (by simp) hz)
    ⟨?_, ?_⟩
  · have e : (-2 / twoToOneH z).im = 2 * (twoToOneH z).im / Complex.normSq (twoToOneH z) := by
      rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, Complex.im_ofReal_mul,
        Complex.inv_im]
      ring
    rw [e]
    exact div_pos (by linarith [twoToOneH_im_pos hz]) (Complex.normSq_pos.mpr h0)
  · rw [twoToOne_trace_Mof hn, phi_id, h3, show z - twoToOneH z - z = -twoToOneH z by ring]
    field_simp

/-- `h(z) = z - φ(m(z))`. -/
theorem twoToOne_h (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    z - phi (1 : Matrix (Fin n) (Fin n) ℝ)
      (mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) z) =
      twoToOneH z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [twoToOne_mdet hn hz, phi_id, (twoToOne_facts hz).2.2, sub_sub_cancel]

/-- **The scalar system is `z m² + (z + 1) m + 2 = 0`.** -/
theorem twoToOne_quad (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    z * mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) z ^ 2 +
      (z + 1) * mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) z +
        2 = 0 := by
  have h0 := (twoToOne_facts hz).1
  rw [twoToOne_mdet hn hz]
  field_simp
  linear_combination 2 * twoToOneH_quad z

/-! ### The bulk -/

/-- **`RegBulk` for `p = 2n`, `A = I`, `B = 0`**, component `(l, u)`, every `τ ≤ 5`, constants
`c_{τ,τ'} = τ'/2` that do not depend on `n`. -/
theorem twoToOne_regBulk (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 5) :
    RegBulk (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
      twoToOneL twoToOneU τ (fun t => t / 2) := by
  refine ⟨by linarith [twoToOne_five_lt], fun τ' h => by positivity, fun τ' h E hE => ?_⟩
  obtain ⟨h1, h2⟩ := hE
  have hl : 0 < E - twoToOneL := by linarith
  have hu : 0 < twoToOneU - E := by linarith
  have cl : (E : ℂ) - twoToOneL = ((E - twoToOneL : ℝ) : ℂ) := by push_cast; ring
  have cu : (twoToOneU : ℂ) - E = ((twoToOneU - E : ℝ) : ℂ) := by push_cast; ring
  refine ⟨twoToOneH E, ?_, ?_⟩
  · have hmk : Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_mk (f := fun _ => E) continuous_const continuous_id).tendsto 0)
    have hcont : ContinuousAt twoToOneH (E : ℂ) := by
      have c1 : ContinuousAt (fun z : ℂ => (z - twoToOneL) ^ (1 / 2 : ℂ)) (E : ℂ) :=
        (continuousAt_id.sub continuousAt_const).cpow continuousAt_const
          (by change (E : ℂ) - twoToOneL ∈ _; rw [cl]; exact Complex.ofReal_mem_slitPlane.mpr hl)
      have c2 : ContinuousAt (fun z : ℂ => (twoToOneU - z) ^ (1 / 2 : ℂ)) (E : ℂ) :=
        (continuousAt_const.sub continuousAt_id).cpow continuousAt_const
          (by change (twoToOneU : ℂ) - E ∈ _; rw [cu]; exact Complex.ofReal_mem_slitPlane.mpr hu)
      exact ((continuousAt_const.add continuousAt_id).add
        (continuousAt_const.mul (c1.mul c2))).div_const 2
    refine (hcont.tendsto.comp hmk).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (twoToOne_h hn (z := ⟨E, η⟩) hη).symm
  · have root : ∀ {x : ℝ}, 0 < x → ((x : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := fun hx => by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; norm_num
    have e : (twoToOneH E).im = √(E - twoToOneL) * √(twoToOneU - E) / 2 := by
      rw [twoToOneH_im, twoToOneS, cl, cu, root hl, root hu, ← Complex.ofReal_mul, Complex.I_mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
    rw [e]
    have a1 : √τ' ≤ √(E - twoToOneL) := Real.sqrt_le_sqrt (by linarith)
    have a2 : √τ' ≤ √(twoToOneU - E) := Real.sqrt_le_sqrt (by linarith)
    have a3 := mul_le_mul a1 a2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt h.le] at a3
    change τ' / 2 ≤ _
    linarith

end Model

end AnisotropicLocalLaws
