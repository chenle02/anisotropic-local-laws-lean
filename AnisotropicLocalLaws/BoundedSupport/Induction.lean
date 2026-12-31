import AnisotropicLocalLaws.BoundedSupport.LargeHeight

/-! # Continuity and induction over spectral height levels

`Model.monotone_step` transfers a resolvent bound from larger to smaller height.
`Model.continuity` propagates a weak averaged law down finite vertical grids.
`Model.local_law_slabs` proves anisotropic and averaged local laws on every height level.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- Polarization for plain vectors: if `|w_j* M w_j| ≤ D` for `w_j = x̄ + iʲ y`, `j < 4`, then
`|x · M y| ≤ D`. -/
theorem dot_le_of_polar {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (x y : ι → ℂ) (D : ℝ)
    (h : ∀ j : Fin 4, ‖star (star x + Complex.I ^ (j : ℕ) • y) ⬝ᵥ
      (M *ᵥ (star x + Complex.I ^ (j : ℕ) • y))‖ ≤ D) :
    ‖x ⬝ᵥ (M *ᵥ y)‖ ≤ D := by
  have := bilinear_of_polarization_bounds M (WithLp.toLp 2 (star x)) (WithLp.toLp 2 y) D
    (fun j => by
      have hj := h j
      simpa [quadratic] using hj)
  simpa using this


theorem energy_add_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    vectorEnergy (a + b) ≤ 2 * vectorEnergy a + 2 * vectorEnergy b := by
  unfold vectorEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := norm_add_le (a i) (b i)
  have : ‖(a + b) i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

/-- The vectors of the polarization: `w_j = x̄ + iʲ y` has energy at most `4`. -/
theorem energy_polar_le {ι : Type*} [Fintype ι] {x y : ι → ℂ} (hx : vectorEnergy x ≤ 1)
    (hy : vectorEnergy y ≤ 1) (j : ℕ) :
    vectorEnergy (star x + Complex.I ^ j • y) ≤ 2 ^ 2 := by
  refine (energy_add_le _ _).trans ?_
  rw [Standing.energy_star, vectorEnergy_smul, norm_pow, Complex.norm_I, one_pow, one_pow, one_mul]
  linarith

section Monotone
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U U' : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {z' : ∀ n, U' n → ℂ} {φ : ∀ n, U n → ℝ} {φ' : ∀ n, U' n → ℝ} {K : ℝ}

theorem Jmat_eq_pencil {q m : ℕ} (B : Matrix (Fin q) (Fin q) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (w : ℂ) (X : Matrix (Fin m) (Fin q) ℝ) :
    Jmat B A w X = (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) ((w.re : ℂ) + Complex.I * w.im))⁻¹ := by
  rw [Jmat]; congr 2; rw [mul_comm]; exact (Complex.re_add_im w).symm

/-- A top resolvent error bound at most one transfers to a bound of size `Ln` at lower
points on the same vertical line when their height ratio is at most `Ln`. -/
theorem Model.monotone_step (H : Model μ p B A Z z φ K) (Ht : Model μ p B A Z z' φ' K)
    (top : ∀ n, U n → U' n) (Ln : ℕ → ℝ) (hL1 : ∀ n, 1 ≤ Ln n)
    (hre : ∀ n u, (z' n (top n u)).re = (z n u).re)
    (hle : ∀ n u, (z n u).im ≤ (z' n (top n u)).im)
    (hL : ∀ n u, (z' n (top n u)).im ≤ Ln n * (z n u).im)
    (hφ1 : ∀ᶠ n : ℕ in atTop, ∀ u, φ' n u ≤ 1) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n _ _ => Ln n) := by
  have St := Ht.standing (μ := μ)
  have Sb := H.standing (μ := μ)
  set KP : ℝ := 40 * K ^ 11
  have hKP : 0 < KP := by have := H.one_le; positivity
  -- the four top forms
  set w : ∀ n, Ux U p n → Fin 4 → (Ix p n → ℂ) := fun n v j =>
    star v.2.1.1 + Complex.I ^ (j : ℕ) • v.2.2.1
  set ξ : ∀ n, Ux U p n → Fin 4 → Ω n → ℝ := fun n v j ω =>
    ‖(toBall 2 (star (w n v j))).1 ⬝ᵥ ((Jmat (B n) (A n) (z' n (top n v.1)) (Z n ω) -
      PiM B A z' n (top n v.1)) *ᵥ (toBall 2 (w n v j)).1)‖
  have hξ : SDom μ (U := fun n => Ux U p n × Fin 4) (fun n v => ξ n v.1 v.2)
      (fun _ _ _ => 1) := by
    have h := St.close_complex.comp (U' := fun n => Ux U p n × Fin 4)
      (fun n v => (top n v.1.1, toBall 2 (star (w n v.1 v.2)), toBall 2 (w n v.1 v.2)))
    exact h.mono_right_ev (by filter_upwards [hφ1] with n h' v _ using h' _)
  have hSum := SDom.fin_sum (ζ := fun _ _ _ => (1 : ℝ)) (fun _ _ _ => zero_le_one) hξ
  -- per `ω`: `|x · (J - Π) y| ≤ L_n (4 Σ_j ξ_j + 5 K_Π)`
  have hpt : ∀ n (v : Ux U p n) ω,
      ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖ ≤
        Ln n * (4 * ∑ j, ξ n v j ω + 5 * KP) := by
    intro n v ω
    have hn1 := hL1 n
    set Jt := Jmat (B n) (A n) (z' n (top n v.1)) (Z n ω)
    set Pt := PiM B A z' n (top n v.1)
    have hPt : ‖Pt‖ ≤ KP := St.norm_Pi n (top n v.1)
    have hξ0 : ∀ j, 0 ≤ ξ n v j ω := fun j => norm_nonneg _
    have hD : ∀ j : Fin 4, ‖star (w n v j) ⬝ᵥ
        (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ w n v j)‖ ≤ Ln n * (4 * ∑ j, ξ n v j ω + 4 * KP) := by
      intro j
      have hwE : vectorEnergy (w n v j) ≤ 2 ^ 2 := energy_polar_le v.2.1.2 v.2.2.2 j
      have e1 := toBall_eq (by norm_num : (0 : ℝ) < 2) hwE
      have hsE : vectorEnergy (star (w n v j)) ≤ 2 ^ 2 := by rw [Standing.energy_star]; exact hwE
      have e2 := toBall_eq (by norm_num : (0 : ℝ) < 2) hsE
      -- height: `|w* J(η) w| ≤ (η_t/η) |w* J(η_t) w|`
      have hz := H.im_z n v.1
      have hh := real_originalPencil_quadratic_height (B n) (A n) (Z n ω) (H.symm_B n) (H.symm_A n)
        (w n v j) (z n v.1).re (z n v.1).im (z' n (top n v.1)).im hz (hle n v.1)
      rw [← Jmat_eq_pencil] at hh
      have hJt : (originalPencil ((B n).map Complex.ofReal) ((A n).map Complex.ofReal)
          ((Z n ω).map Complex.ofReal) (((z n v.1).re : ℂ) + Complex.I * (z' n (top n v.1)).im))⁻¹
          = Jt := by
        rw [show Jt = _ from Jmat_eq_pencil (B n) (A n) (z' n (top n v.1)) (Z n ω), hre n v.1]
      rw [hJt] at hh
      have hR : (z' n (top n v.1)).im / (z n v.1).im ≤ Ln n := by
        rw [div_le_iff₀ hz]; exact hL n v.1
      -- the top form: `|w* J_t w| ≤ 4 ξ_j + 4 K_Π`
      set b1 := (toBall 2 (star (w n v j))).1
      set b2 := (toBall 2 (w n v j)).1
      have hform : star (w n v j) ⬝ᵥ (Jt *ᵥ w n v j) =
          4 * (b1 ⬝ᵥ ((Jt - Pt) *ᵥ b2)) + 4 * (b1 ⬝ᵥ (Pt *ᵥ b2)) := by
        rw [← e2, ← e1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Matrix.sub_mulVec, dotProduct_sub]
        push_cast; ring
      have hf := norm_form_le (toBall 2 (star (w n v j))).2 (toBall 2 (w n v j)).2 Pt
      change ‖b1 ⬝ᵥ (Pt *ᵥ b2)‖ ≤ 1 * ‖Pt‖ at hf
      have htop : ‖star (w n v j) ⬝ᵥ (Jt *ᵥ w n v j)‖ ≤ 4 * ξ n v j ω + 4 * KP := by
        rw [hform]
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
        · rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
      have hsum : ξ n v j ω ≤ ∑ j, ξ n v j ω :=
        Finset.single_le_sum (fun j _ => hξ0 j) (mem_univ j)
      calc ‖star (w n v j) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ w n v j)‖
          ≤ (z' n (top n v.1)).im / (z n v.1).im * ‖star (w n v j) ⬝ᵥ (Jt *ᵥ w n v j)‖ := hh
        _ ≤ Ln n * (4 * ∑ j, ξ n v j ω + 4 * KP) := by
            calc _ ≤ Ln n * ‖star (w n v j) ⬝ᵥ (Jt *ᵥ w n v j)‖ :=
                  mul_le_mul_of_nonneg_right hR (norm_nonneg _)
              _ ≤ Ln n * (4 * ∑ j, ξ n v j ω + 4 * KP) := by
                  refine mul_le_mul_of_nonneg_left (htop.trans ?_) (by linarith)
                  linarith
    have hJ := dot_le_of_polar _ v.2.1.1 v.2.2.1 _ hD
    have hPb : ‖v.2.1.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)‖ ≤ KP := by
      have hf := norm_form_le v.2.1.2 v.2.2.2 (PiM B A z n v.1)
      change ‖v.2.1.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)‖ ≤ 1 * ‖PiM B A z n v.1‖ at hf
      linarith [Sb.norm_Pi n v.1]
    have e : v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1) =
        v.2.1.1 ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.2.1) -
          v.2.1.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1) := by
      rw [JmP, Matrix.sub_mulVec, dotProduct_sub]
    rw [e]
    have hS0 : 0 ≤ ∑ j, ξ n v j ω := Finset.sum_nonneg fun j _ => hξ0 j
    calc _ ≤ ‖v.2.1.1 ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.2.1)‖ +
          ‖v.2.1.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)‖ := norm_sub_le _ _
      _ ≤ Ln n * (4 * ∑ j, ξ n v j ω + 4 * KP) + KP := add_le_add hJ hPb
      _ ≤ Ln n * (4 * ∑ j, ξ n v j ω + 5 * KP) := by nlinarith
  have hfin := ((hSum.const_mul (fun _ _ _ => zero_le_one) 4 (by norm_num)).add
    (SDom.refl (μ := μ) (U := Ux U p) (ζ := fun _ _ _ => 5 * KP) fun _ _ _ => by positivity)).det_mul
    (fun n _ => Ln n) (fun n _ => by linarith [hL1 n])
  refine odom_of_ball (ζ := fun n _ => Ln n) (SDom.of_const_mul (1 + 5 * KP)
    (fun n _ _ => by linarith [hL1 n]) ((hfin.mono_left fun n v ω => ?_).mono_right fun n v ω => ?_))
  · exact hpt n v ω
  · have := hL1 n; nlinarith

end Monotone


/-! ### Lipschitz continuity of the normalized trace -/

section Lip
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- The resolvent identity: `G(z) - G(z') = (z - z') G(z) G(z')`. -/
theorem Gres_sub (hB : Bᵀ = B) (hA : Aᵀ = A) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (Z : Matrix n p ℝ) :
    Gres B A z Z - Gres B A z' Z = (z - z') • (Gres B A z Z * Gres B A z' Z) := by
  have hH : (cx B + (cx Z)ᵀ * cx A * cx Z).IsHermitian :=
    physical_quadratic_isHermitian _ _ _ (real_symmetric_matrix_hermitian B hB)
      (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose Z)
  set P := physicalShift (cx B) (cx A) (cx Z) z
  set P' := physicalShift (cx B) (cx A) (cx Z) z'
  have hU : IsUnit P := hermitian_upper_shift_isUnit _ z hH hz
  have hU' : IsUnit P' := hermitian_upper_shift_isUnit _ z' hH hz'
  have h1 : Gres B A z Z * P = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have h2 : P' * Gres B A z' Z = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU')
  have hd : P' - P = (z - z') • (1 : Matrix p p ℂ) := by
    simp only [P, P', physicalShift]; rw [sub_sub_sub_cancel_left, ← sub_smul]
  calc Gres B A z Z - Gres B A z' Z
      = Gres B A z Z * P' * Gres B A z' Z - Gres B A z Z * P * Gres B A z' Z := by
        rw [mul_assoc, h2, mul_one, h1, one_mul]
    _ = Gres B A z Z * (P' - P) * Gres B A z' Z := by
        rw [mul_sub, sub_mul]
    _ = (z - z') • (Gres B A z Z * Gres B A z' Z) := by
        rw [hd, Matrix.mul_smul, mul_one, Matrix.smul_mul]

/-- **The Lipschitz bound for `m_n`:** `|m_n(z) - m_n(z')| ≤ (p/n)|z - z'|/(η η')`. -/
theorem mn_lip (hB : Bᵀ = B) (hA : Aᵀ = A) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (Z : Matrix n p ℝ) :
    ‖mn B A z Z - mn B A z' Z‖ ≤
      (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹))) := by
  rw [mn, mn, blk11_J hB hA hz, blk11_J hB hA hz', ← mul_sub, ← Matrix.trace_sub,
    Gres_sub hB hA hz hz' Z, norm_mul, ninv, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_trace_le _).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (norm_Gres_le hB hA hz Z)
    (norm_Gres_le hB hA hz' Z) (norm_nonneg _) (by positivity))) (norm_nonneg _)

end Lip

/-! ### Induction on a finite vertical grid -/

/-- **The continuity argument down a finite grid, for one `ω`.** On a finite set `S` ordered by
the height `h`, a point is good if it is a top point, or if its predecessor (a strictly higher
point of `S`) and all strictly higher points are good and the step `hstep` applies. Then every
point of `S` is good. -/
theorem chain_good {α : Type*} (S : Finset α) (h : α → ℝ) (T good : α → Prop) (pred : α → α)
    (hpred : ∀ w ∈ S, ¬ T w → pred w ∈ S ∧ h w < h (pred w))
    (hT : ∀ w ∈ S, T w → good w)
    (hstep : ∀ w ∈ S, ¬ T w → good (pred w) → (∀ w' ∈ S, h w < h w' → good w') → good w) :
    ∀ w ∈ S, good w := by
  classical
  suffices H : ∀ k : ℕ, ∀ w ∈ S, (S.filter fun w' => h w < h w').card ≤ k → good w by
    intro w hw; exact H _ w hw le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw hk
    by_cases ht : T w
    · exact hT w hw ht
    · obtain ⟨hp, hlt⟩ := hpred w hw ht
      have : pred w ∈ S.filter fun w' => h w < h w' := Finset.mem_filter.mpr ⟨hp, hlt⟩
      have := Finset.card_pos.mpr ⟨_, this⟩
      omega
  | succ k ih =>
    intro w hw hk
    by_cases ht : T w
    · exact hT w hw ht
    · have hhigh : ∀ w' ∈ S, h w < h w' → good w' := by
        intro w' hw' hlt
        refine ih w' hw' ?_
        have hsub : (S.filter fun x => h w' < h x) ⊂ (S.filter fun x => h w < h x) := by
          refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.mpr ⟨w', ?_, ?_⟩
          · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hlt hx.2⟩
          · exact Finset.mem_filter.mpr ⟨hw', hlt⟩
          · simp
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hp, hlt⟩ := hpred w hw ht
      exact hstep w hw ht (hhigh _ hp hlt) hhigh


/-- `C n^a ≤ n^b` when `C ≤ n^{b - a}`. -/
theorem const_mul_rpow_le {n C a b : ℝ} (hn : 0 < n) (h : C ≤ n ^ (b - a)) :
    C * n ^ a ≤ n ^ b := by
  calc C * n ^ a ≤ n ^ (b - a) * n ^ a := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le _)
    _ = n ^ b := by rw [← Real.rpow_add hn]; congr 1; ring

theorem sqrt_rpow_mul_sq {n e Φ : ℝ} (hn : 0 < n) (hΦ : 0 ≤ Φ) :
    √(n ^ e * Φ ^ 2) = n ^ (e / 2) * Φ := by
  rw [Real.sqrt_mul (Real.rpow_nonneg hn.le _), Real.sqrt_sq hΦ, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hn.le]
  ring_nf

/-! ### Perturbed inverse bounds at one grid point -/

/-- `C₀ δ/(g + √δ) ≤ C₀ √δ`. -/
theorem stab_le_sqrt {C₀ δ g : ℝ} (hC : 0 ≤ C₀) (hδ : 0 ≤ δ) (hg : 0 ≤ g) :
    C₀ * δ / (g + √δ) ≤ C₀ * √δ := by
  rcases hδ.lt_or_eq with h | h
  · have hs : 0 < √δ := Real.sqrt_pos.mpr h
    rw [div_le_iff₀ (by linarith)]
    have : δ = √δ * √δ := (Real.mul_self_sqrt hδ).symm
    nlinarith [mul_nonneg hC (mul_nonneg hs.le hg)]
  · subst h; simp

section Point
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- Small averaged error and a conditional auxiliary residual bound imply that both
perturbed inverse norms are at most `2*K` at the given grid point. -/
theorem Model.point_step (H : Model μ p B A Z z φ K) {n : ℕ} (w : U n) (ω : Ω n) {b t : ℝ}
    (hb : 2 * b ≤ 1 / (2 * K ^ 2))
    (hΛ : ‖mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w)‖ ≤ 2 * b)
    (hT2 : ‖RtT B A z Z n w ω‖ ≤ 2 * K → ‖T2T B A z Z n w ω‖ ≤ t)
    (ht : t + 2 * K ^ 4 * (2 * b) ≤ 1 / (2 * K)) :
    ‖MtT B A z Z n w ω‖ ≤ 2 * K ∧ ‖RtT B A z Z n w ω‖ ≤ 2 * K := by
  have hK : 0 < K := by linarith [H.one_le]
  have hmK : ‖mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w)‖ * K ≤ 1 / (2 * K) := by
    calc _ ≤ 2 * b * K := mul_le_mul_of_nonneg_right hΛ hK.le
      _ ≤ 1 / (2 * K ^ 2) * K := mul_le_mul_of_nonneg_right hb hK.le
      _ = 1 / (2 * K) := by field_simp
  have hR := H.RtT_le w ω hmK
  have hq := hT2 hR
  obtain ⟨i1, i2⟩ := H.nonempty w
  have e : phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) - qn (B n) (A n) (z n w) (Z n ω) =
      T2T B A z Z n w ω :=
    perturbed_dyson_ii_q (H.symm_B n) (H.symm_A n) (H.im_z n w) (Z n ω)
  have hl := H.phi_lip w hmK
  have hQ : ‖qn (B n) (A n) (z n w) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n w))‖ ≤ 1 / (2 * K) := by
    have : qn (B n) (A n) (z n w) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n w)) =
        -(phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) - qn (B n) (A n) (z n w) (Z n ω)) +
          (phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) - phi (A n) (mdet (B n) (A n) (z n w))) := by
      ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, e]
    have : 2 * K ^ 4 * ‖mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w)‖ ≤
        2 * K ^ 4 * (2 * b) := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  exact ⟨H.MtT_le w ω hQ, hR⟩

end Point


/-! ### Continuity of the weak averaged law -/

section Continuity
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- Under the stated stability, residual, monotonicity, and predecessor assumptions,
a weak averaged bound at the top of each finite grid extends down the grid.
It follows the vertical continuity argument of Wang and Qin (2026), Lemma 4.8. -/
theorem Model.continuity {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm) (hτ1 : τ ≤ 1)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    {L : ∀ n, U n → Finset (U n)} {g : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g C0)
    (hC0 : 0 ≤ C0) (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n u, cm * (z n u).im ≤ (mdet (B n) (A n) (z n u)).im)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      (mdet (B n) (A n) (z n w')).im / (z n w').im ≤ (mdet (B n) (A n) (z n w)).im / (z n w).im ∧
        φ n w' ≤ φ n w)
    (top : ∀ n, U n → Bool) (pred : ∀ n, U n → U n)
    (hu : ∀ n u, u ∈ L n u) (hLsub : ∀ n u w, w ∈ L n u → L n w ⊆ L n u)
    (hLhigh : ∀ n w w', w' ∈ L n w → w' = w ∨ (z n w).im < (z n w').im)
    (hpred : ∀ n u w, w ∈ L n u → top n w = false →
      pred n w ∈ L n u ∧ (z n w).im < (z n (pred n w)).im ∧
        ‖z n w - z n (pred n w)‖ ≤ (n : ℝ) ^ (-5 : ℝ))
    {Cm' : ℝ} (hCm' : 0 ≤ Cm')
    (hmlip : ∀ n w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      Cm' * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹)))
    (hTop : SDom μ (fun n w ω => if top n w then
        ‖mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w)‖ else 0)
      (fun n _ _ => (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀)))) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n _ _ => (n : ℝ) ^ (-((min c (τ / 2) - 4 * δ₀) / 2))) := by
  set im_m : ∀ n, U n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  set Λ : ∀ n, U n → Ω n → ℝ := fun n u ω =>
    ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖
  set Dl : ∀ n, U n → Ω n → ℝ := fun n w ω =>
    ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖
  have S := H.standing (μ := μ)
  have hK1 : 1 ≤ K := H.one_le
  have hK : 0 < K := by linarith
  set c₂ := min c (τ / 2) - 4 * δ₀ with hc₂d
  have hc₂ : 0 < c₂ := by linarith
  have hc₂1 : c₂ ≤ 1 / 2 := by
    have := min_le_right c (τ / 2); linarith
  have Q : QAss μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      im_m φ (40 * K ^ 11) χ C4 cχ (4 * K) :=
    { std := S, ent := E, one_le_KL := by linarith, norm_L0 := H.norm_L0
      rho_le := hρ, small := hs, eta := hη1 }
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨E.χ_nonneg n, h⟩
  have hφ' : ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ φ n u ∧ φ n u ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [hφ] with n h u using ⟨H.phi_nonneg n u, h u⟩
  have hΦs := Phi_le_of_domain z im_m φ χ hδ₀ hCm hη
    (fun n u => ⟨(S.im_m_pos n u).le, hm n u⟩) hχ' hφ'
  have hR := Q.residual_bounds (fun n u => H.nonempty u) (K' := 2 * K) (by linarith) hc₂ hΦs
  have hT2 := Q.T2_dom (fun n u => H.nonempty u) (K' := 2 * K) (by linarith)
  have hAdm := adm_PhiT z im_m φ χ hcm hc₂ him H.im_z H.phi_nonneg E.χ_nonneg hmono hΦs
  obtain ⟨ε₀, hε₀, hA⟩ := hAdm
  set ε' := min (c₂ / 4) ε₀
  have hε' : 0 < ε' := lt_min (by positivity) hε₀
  have hε'c : ε' ≤ c₂ / 4 := min_le_left _ _
  have hΦ0 : ∀ n u, 0 ≤ PhiT z im_m φ χ n u :=
    fun n u => PhiT_nonneg z im_m φ χ n u (H.phi_nonneg n u) (E.χ_nonneg n)
  intro ε hε D hD
  set D' := D + |Cl| + 2
  filter_upwards [hS, hL, hA ε' hε' (min_le_right _ _), hΦs, hR ε' hε' D' (by positivity),
    hT2 ε' hε' D' (by positivity), hTop (c₂ / 2) (half_pos hc₂) D' (by positivity),
    eventually_le_rpow (4 * K ^ 2) (half_pos hc₂),
    eventually_le_rpow (2 * K * (1 + 4 * K ^ 4)) (half_pos hc₂),
    eventually_le_rpow C0 (by linarith : (0 : ℝ) < c₂ / 2 - ε' / 2),
    eventually_le_rpow (K + Cm') (by linarith : (0 : ℝ) < 3 - c₂ / 2),
    eventually_le_rpow 3 (by norm_num : (0 : ℝ) < 2), hη1, eventually_one_le_natCast]
    with n hSn hLn hAn hΦn hRn hT2n hTopn hN1 hN2 hN3 hN4 hN5 hη1n hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  set b : ℝ := (n : ℝ) ^ (-(c₂ / 2))
  have hb0 : 0 < b := Real.rpow_pos_of_pos hn0 _
  set δv : U n → ℝ := fun w => (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2
  -- the three bad events at a point of `L n u`
  set bad : U n → Set (Ω n) := fun w =>
    {ω | (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2 <
        (if ‖MtT B A z Z n w ω‖ ≤ 2 * K ∧ ‖RtT B A z Z n w ω‖ ≤ 2 * K then
          ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖ +
            ‖phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) - qn (B n) (A n) (z n w) (Z n ω)‖
          else 0)} ∪
      {ω | (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2 <
        (if ‖RtT B A z Z n w ω‖ ≤ 2 * K then ‖T2T B A z Z n w ω‖ else 0)} ∪
      {ω | (n : ℝ) ^ (c₂ / 2) * (n : ℝ) ^ (-c₂) < (if top n w then Λ n w ω else 0)}
  -- numeric facts
  have e1 : (n : ℝ) ^ (c₂ / 2) * (n : ℝ) ^ (-c₂) = b := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hN1' : 2 * b ≤ 1 / (2 * K ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := const_mul_rpow_le (a := -(c₂ / 2)) (b := 0) hn0 (C := 4 * K ^ 2) (by
      simpa using hN1)
    rw [Real.rpow_zero] at this; nlinarith
  have hΦc : ∀ w, PhiT z im_m φ χ n w ≤ (n : ℝ) ^ (-c₂) := hΦn
  have ht : ∀ w, (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2 + 2 * K ^ 4 * (2 * b) ≤ 1 / (2 * K) := by
    intro w
    have h1 : PhiT z im_m φ χ n w ^ 2 ≤ ((n : ℝ) ^ (-c₂)) ^ 2 :=
      pow_le_pow_left₀ (hΦ0 n w) (hΦc w) 2
    have h2 : (n : ℝ) ^ ε' * ((n : ℝ) ^ (-c₂)) ^ 2 ≤ b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)
    have h3 : (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2 ≤ b :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have h4 : (1 + 4 * K ^ 4) * b ≤ 1 / (2 * K) := by
      rw [le_div_iff₀ (by positivity)]
      have := const_mul_rpow_le (a := -(c₂ / 2)) (b := 0) hn0 (C := 2 * K * (1 + 4 * K ^ 4))
        (by simpa using hN2)
      rw [Real.rpow_zero] at this; nlinarith
    nlinarith
  have hstabb : ∀ w, C0 * √(δv w) ≤ b := by
    intro w
    show C0 * √((n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2) ≤ b
    rw [sqrt_rpow_mul_sq hn0 (hΦ0 n w)]
    calc C0 * ((n : ℝ) ^ (ε' / 2) * PhiT z im_m φ χ n w)
        ≤ C0 * ((n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (-c₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΦc w) (by positivity)) hC0
      _ = C0 * (n : ℝ) ^ (ε' / 2 - c₂) := by rw [← Real.rpow_add hn0]; ring_nf
      _ ≤ b := const_mul_rpow_le hn0 (by
          have : -(c₂ / 2) - (ε' / 2 - c₂) = c₂ / 2 - ε' / 2 := by ring
          rw [this]; exact hN3)
  have hlip : ∀ w ∈ L n u, top n w = false → ∀ ω,
      Λ n w ω ≤ Λ n (pred n w) ω + b := by
    intro w hwL hw ω
    obtain ⟨-, -, hdz⟩ := hpred n u w hwL hw
    have hzw := H.im_z n w
    have hzp := H.im_z n (pred n w)
    have hiw : (z n w).im⁻¹ ≤ n := by
      rw [inv_le_comm₀ hzw hn0]; exact hη1n w
    have hip : (z n (pred n w)).im⁻¹ ≤ n := by
      rw [inv_le_comm₀ hzp hn0]; exact hη1n (pred n w)
    have hprod : ‖z n w - z n (pred n w)‖ * ((z n w).im⁻¹ * (z n (pred n w)).im⁻¹) ≤
        (n : ℝ) ^ (-3 : ℝ) := by
      have e : (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-5 : ℝ) * ((n : ℝ) * n) := by
        rw [show (n : ℝ) * n = (n : ℝ) ^ (2 : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
          ← Real.rpow_add hn0]; norm_num
      rw [e]
      exact mul_le_mul hdz (mul_le_mul hiw hip (by positivity) (by positivity)) (by positivity)
        (by positivity)
    obtain ⟨i1, i2⟩ := H.nonempty w
    have hl1 := mn_lip (H.symm_B n) (H.symm_A n) hzw hzp (Z n ω)
    rw [Fintype.card_fin, Fintype.card_fin] at hl1
    have hpn : (n : ℝ)⁻¹ * (p n : ℝ) ≤ K := by
      rw [inv_mul_le_iff₀ hn0]; linarith [H.aspect n]
    have hl1' : ‖mn (B n) (A n) (z n w) (Z n ω) - mn (B n) (A n) (z n (pred n w)) (Z n ω)‖ ≤
        K * (n : ℝ) ^ (-3 : ℝ) := by
      refine hl1.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hpn hprod (by positivity) hK.le
    have hl2 : ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n (pred n w))‖ ≤
        Cm' * (n : ℝ) ^ (-3 : ℝ) :=
      (hmlip n w (pred n w)).trans (mul_le_mul_of_nonneg_left hprod hCm')
    have hN4' : (K + Cm') * (n : ℝ) ^ (-3 : ℝ) ≤ b := const_mul_rpow_le hn0 (by
      have : -(c₂ / 2) - (-3) = 3 - c₂ / 2 := by ring
      rw [this]; exact hN4)
    have e : mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w) =
        (mn (B n) (A n) (z n w) (Z n ω) - mn (B n) (A n) (z n (pred n w)) (Z n ω)) +
          (mn (B n) (A n) (z n (pred n w)) (Z n ω) - mdet (B n) (A n) (z n (pred n w))) +
          (mdet (B n) (A n) (z n (pred n w)) - mdet (B n) (A n) (z n w)) := by ring
    show ‖mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w)‖ ≤
      ‖mn (B n) (A n) (z n (pred n w)) (Z n ω) - mdet (B n) (A n) (z n (pred n w))‖ + b
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_sub_rev (mdet (B n) (A n) (z n (pred n w))) (mdet (B n) (A n) (z n w))]
    nlinarith
  -- on the complement of the bad events, `Λ(u) ≤ b`
  have hgood : ∀ ω, ω ∉ (⋃ w ∈ L n u, bad w) → Λ n u ω ≤ b := by
    intro ω hω
    simp only [Set.mem_iUnion, not_exists] at hω
    have hpt : ∀ w ∈ L n u, Λ n w ω ≤ 2 * b → Dl n w ω ≤ δv w := by
      intro w hw hΛ
      have hnot := hω w hw
      simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      obtain ⟨⟨h1, h2⟩, -⟩ := hnot
      have hT2w : ‖RtT B A z Z n w ω‖ ≤ 2 * K →
          ‖T2T B A z Z n w ω‖ ≤ (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2 := fun hr => by
        simpa [hr] using h2
      have hev := H.point_step w ω hN1' hΛ hT2w (ht w)
      simp only [hev, and_self, ite_true] at h1
      show ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖ ≤
        (n : ℝ) ^ ε' * PhiT z im_m φ χ n w ^ 2
      linarith [norm_nonneg (phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) -
        qn (B n) (A n) (z n w) (Z n ω))]
    refine (chain_good (L n u) (fun w => (z n w).im) (fun w => top n w = true)
      (fun w => Λ n w ω ≤ b ∧ Dl n w ω ≤ δv w) (pred n) ?_ ?_ ?_ u (hu n u)).1
    · intro w hw ht'
      have := hpred n u w hw (by simpa using ht')
      exact ⟨this.1, this.2.1⟩
    · intro w hw ht'
      have hnot := hω w hw
      simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      obtain ⟨-, h3⟩ := hnot
      simp only [ht', ite_true, e1] at h3
      exact ⟨h3, hpt w hw (by linarith)⟩
    · intro w hw ht' hgp hhigh
      have hΛ2 : Λ n w ω ≤ 2 * b :=
        (hlip w hw (by simpa using ht') ω).trans (by linarith [hgp.1])
      have hD := hpt w hw hΛ2
      have hst := hSn δv hAn w ω (fun w' hw' => by
        rcases hLhigh n w w' hw' with rfl | hlt
        · exact hD
        · exact (hhigh w' (hLsub n u w hw hw') hlt).2)
      have hδ0 : 0 ≤ δv w := by positivity
      exact ⟨(hst.trans (stab_le_sqrt hC0 hδ0 (hg n w))).trans (hstabb w), hD⟩
  -- the union bound
  have hbad : ∀ w, (μ n).real (bad w) ≤ 3 * (n : ℝ) ^ (-D') := by
    intro w
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
    have := hRn w; have := hT2n w; have := hTopn w
    linarith
  have hnb : b ≤ (n : ℝ) ^ ε * b := le_mul_of_one_le_left hb0.le (Real.one_le_rpow hn hε.le)
  calc (μ n).real {ω | (n : ℝ) ^ ε * b < Λ n u ω}
      ≤ (μ n).real (⋃ w ∈ L n u, bad w) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        by_contra hc
        have h1 := hgood ω hc
        have h2 : (n : ℝ) ^ ε * b < Λ n u ω := hω
        linarith
    _ ≤ ∑ w ∈ L n u, (μ n).real (bad w) := measureReal_biUnion_finset_le (L n u) bad
    _ ≤ ∑ _w ∈ L n u, 3 * (n : ℝ) ^ (-D') := Finset.sum_le_sum fun w _ => hbad w
    _ = ((L n u).card : ℝ) * (3 * (n : ℝ) ^ (-D')) := by simp
    _ ≤ (n : ℝ) ^ (-D) := by
        have hc := hLn u
        have hcl : ((L n u).card : ℝ) ≤ (n : ℝ) ^ |Cl| :=
          hc.trans (Real.rpow_le_rpow_of_exponent_le hn (le_abs_self Cl))
        have h3 : (3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := hN5
        have e : (n : ℝ) ^ |Cl| * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-D')) = (n : ℝ) ^ (-D) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
        calc ((L n u).card : ℝ) * (3 * (n : ℝ) ^ (-D'))
            ≤ (n : ℝ) ^ |Cl| * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-D')) :=
              mul_le_mul hcl (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
                (by positivity)
          _ = (n : ℝ) ^ (-D) := e

end Continuity


/-! ### Anisotropic error on a height level -/

section Slab
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- A projected product of the deterministic equivalent and the resolvent has
stochastic size at most `1 + φ` between vectors in the Euclidean unit ball. -/
theorem Model.j_term_gen (H : Model μ p B A Z z φ K) (P : ∀ n, Matrix (Ix p n) (Ix p n) ℂ)
    (hP : ∀ n, ‖P n‖ ≤ 1) :
    SDom μ (fun n (v : Ux U p n) ω => ‖v.2.1.1 ⬝ᵥ
        ((PiM B A z n v.1 * P n * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun n v _ => 1 + φ n v.1) := by
  have S := H.standing (μ := μ)
  set KP : ℝ := 40 * K ^ 11
  have hKP : 0 < KP := by have := H.one_le; positivity
  have hc := S.close_complex.comp (U' := Ux U p)
    (fun n v => (v.1, toBall KP (v.2.1.1 ᵥ* (PiM B A z n v.1 * P n)), v.2.2))
  have hc2 := hc.det_mul (fun _ _ => KP) (fun _ _ => hKP.le)
  have hd : SDom μ (U := Ux U p) (fun _ _ _ => KP * KP) (fun _ _ _ => KP * KP) :=
    SDom.refl fun _ _ _ => by positivity
  have hsum := hc2.add hd
  refine SDom.of_const_mul (KP + KP * KP) (fun n v _ => by linarith [H.phi_nonneg n v.1]) ?_
  refine (hsum.mono_left fun n v ω => ?_).mono_right fun n v _ => ?_
  · have hPP : ‖PiM B A z n v.1 * P n‖ ≤ KP :=
      (norm_mul_le _ _).trans (by
        have := S.norm_Pi n v.1; have := hP n; have := norm_nonneg (P n)
        nlinarith [norm_nonneg (PiM B A z n v.1)])
    have hw := energy_vecMul_ball (PiM B A z n v.1 * P n) hKP.le hPP v.2.1.2
    have e := toBall_eq hKP hw
    set b := toBall KP (v.2.1.1 ᵥ* (PiM B A z n v.1 * P n))
    set J := Jmat (B n) (A n) (z n v.1) (Z n ω)
    have hb : vectorEnergy b.1 ≤ 1 := b.2
    have e1 : v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P n * J) *ᵥ v.2.2.1) =
        (KP : ℂ) * (b.1 ⬝ᵥ ((J - PiM B A z n v.1) *ᵥ v.2.2.1)) +
          (KP : ℂ) * (b.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← e, smul_dotProduct, smul_eq_mul,
        ← mul_add, ← dotProduct_add, ← Matrix.add_mulVec, sub_add_cancel]
    have hf := norm_form_le hb v.2.2.2 (PiM B A z n v.1)
    change ‖b.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)‖ ≤ 1 * ‖PiM B A z n v.1‖ at hf
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hKP.le]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hKP.le]
      refine mul_le_mul_of_nonneg_left (hf.trans ?_) hKP.le
      rw [one_mul]; exact S.norm_Pi n v.1
  · have := H.phi_nonneg n v.1
    nlinarith

/-- A weak averaged bound and polynomial control parameter give an anisotropic
error of size `n^(-δ₀)` under the stated exponent inequalities. -/
theorem Model.slab_close {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ6 : 6 * δ₀ < min c (τ / 2) - 4 * δ₀) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hΛ : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n _ _ => (n : ℝ) ^ (-((min c (τ / 2) - 4 * δ₀) / 2)))) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n _ _ => (n : ℝ) ^ (-δ₀)) := by
  set im_m : ∀ n, U n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  have S := H.standing (μ := μ)
  have hK1 : 1 ≤ K := H.one_le
  have hK : 0 < K := by linarith
  set c₂ := min c (τ / 2) - 4 * δ₀ with hc₂d
  have hc₂ : 0 < c₂ := by linarith
  have Q : QAss μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      im_m φ (40 * K ^ 11) χ C4 cχ (4 * K) :=
    { std := S, ent := E, one_le_KL := by linarith, norm_L0 := H.norm_L0
      rho_le := hρ, small := hs, eta := hη1 }
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨E.χ_nonneg n, h⟩
  have hφ' : ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ φ n u ∧ φ n u ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [hφ] with n h u using ⟨H.phi_nonneg n u, h u⟩
  have hΦs := Phi_le_of_domain z im_m φ χ hδ₀ (by linarith [hm]) hη
    (fun n u => ⟨(S.im_m_pos n u).le, hm n u⟩) hχ' hφ'
  have hΦ0 : ∀ n u, 0 ≤ PhiT z im_m φ χ n u :=
    fun n u => PhiT_nonneg z im_m φ χ n u (H.phi_nonneg n u) (E.χ_nonneg n)
  set a : ℝ := 1 / (2 * K ^ 2)
  have ha : 0 < a := by positivity
  have hψ : ∀ᶠ n : ℕ in atTop, ∀ (u : U n) (_ : Ω n),
      (n : ℝ) ^ (c₂ / 4) * (n : ℝ) ^ (-(c₂ / 2)) ≤ a := by
    filter_upwards [eventually_le_rpow a⁻¹ (by positivity : (0 : ℝ) < c₂ / 4),
      eventually_natCast_pos] with n hA h0 u _
    have e : (n : ℝ) ^ (c₂ / 4) * (n : ℝ) ^ (-(c₂ / 2)) = ((n : ℝ) ^ (c₂ / 4))⁻¹ := by
      rw [← Real.rpow_add h0, ← Real.rpow_neg h0.le]; congr 1; ring
    rw [e, inv_le_comm₀ (Real.rpow_pos_of_pos h0 _) ha]; exact hA
  have hsmallK : ∀ n u ω, ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ ≤ a →
      ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ * K ≤ 1 / (2 * K) := by
    intro n u ω h
    calc _ ≤ a * K := mul_le_mul_of_nonneg_right h hK.le
      _ = 1 / (2 * K) := by simp only [a]; field_simp
  -- `|φ(m_n) - q_n| ≺ Φ²`
  have hT2 := Q.T2_dom (fun n u => H.nonempty u) (K' := 2 * K) (by linarith)
  have hRq : SDom μ (fun n u ω =>
      ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖)
      (fun n u _ => PhiT z im_m φ χ n u ^ 2) := by
    refine SDom.of_le_off hT2 hΛ (by positivity : (0 : ℝ) < c₂ / 4) hψ fun n u ω hb => ?_
    have hR := H.RtT_le u ω (hsmallK n u ω hb)
    obtain ⟨i1, i2⟩ := H.nonempty u
    rw [perturbed_dyson_ii_q (H.symm_B n) (H.symm_A n) (H.im_z n u) (Z n ω)]
    simp only [hR, ite_true]; rfl
  -- `|q_n - q| ≺ n^{-c₂/2}`
  have hΦ2 : ∀ᶠ n : ℕ in atTop, ∀ (u : U n) (_ : Ω n),
      PhiT z im_m φ χ n u ^ 2 ≤ (n : ℝ) ^ (-(c₂ / 2)) := by
    filter_upwards [hΦs, eventually_one_le_natCast] with n h hn u _
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    calc PhiT z im_m φ χ n u ^ 2 ≤ ((n : ℝ) ^ (-c₂)) ^ 2 := pow_le_pow_left₀ (hΦ0 n u) (h u) 2
      _ = (n : ℝ) ^ (-(2 * c₂)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ (-(c₂ / 2)) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hQ1 : SDom μ (fun n u ω =>
      ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖ +
        2 * K ^ 4 * ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n _ _ => (1 + 2 * K ^ 4) * (n : ℝ) ^ (-(c₂ / 2))) := by
    refine ((hRq.mono_right_ev hΦ2).add (hΛ.const_mul (fun n _ _ => by positivity)
      (2 * K ^ 4) (by positivity))).mono_right ?_
    intro n u ω
    have h1 : 1 ≤ 2 * K ^ 4 := by nlinarith [pow_le_pow_left₀ zero_le_one hK1 4]
    have h2 : 0 ≤ (n : ℝ) ^ (-(c₂ / 2)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    nlinarith
  have hQd : SDom μ (fun n u ω =>
      ‖qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u))‖)
      (fun n _ _ => (1 + 2 * K ^ 4) * (n : ℝ) ^ (-(c₂ / 2))) :=
    SDom.of_le_off hQ1 hΛ (by positivity : (0 : ℝ) < c₂ / 4) hψ fun n u ω hb =>
      H.qn_le u ω hb
  -- The perturbed Dyson identity.
  set C1 : ℝ := 1 + 2 * K ^ 4
  have hC1 : 0 ≤ C1 := by positivity
  have hUps := H.ups_term E hρ hs hη1
  have hJ1 := H.j_term_gen (fun n => P1) (fun n => norm_P1_le)
  have hJ2 := H.j_term_gen (fun n => P2) (fun n => norm_P2_le)
  have hQπ : SDom μ (fun n (v : Ux U p n) ω =>
      ‖qn (B n) (A n) (z n v.1) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n v.1))‖)
      (fun n _ _ => C1 * (n : ℝ) ^ (-(c₂ / 2))) := hQd.comp (U' := Ux U p) (fun n v => v.1)
  have hΛπ : SDom μ (fun n (v : Ux U p n) ω =>
      ‖mn (B n) (A n) (z n v.1) (Z n ω) - mdet (B n) (A n) (z n v.1)‖)
      (fun n _ _ => (n : ℝ) ^ (-(c₂ / 2))) := hΛ.comp (U' := Ux U p) (fun n v => v.1)
  have hsum := hQπ.add hΛπ
  have hJs := hJ1.add hJ2
  have hprod : SDom μ (fun n (v : Ux U p n) ω =>
      (‖qn (B n) (A n) (z n v.1) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n v.1))‖ +
        ‖mn (B n) (A n) (z n v.1) (Z n ω) - mdet (B n) (A n) (z n v.1)‖) *
      (‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖ +
        ‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖))
      (fun n v _ => (C1 * (n : ℝ) ^ (-(c₂ / 2)) + (n : ℝ) ^ (-(c₂ / 2))) *
        ((1 + φ n v.1) + (1 + φ n v.1))) := by
    refine SDom.mul ?_ ?_ hsum hJs
    · intro n v ω; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    · intro n v ω; positivity
  have htot := (hUps.add hprod).mono_left
    (ξ' := fun n (v : Ux U p n) ω => ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖)
    (fun n v ω => H.dyson_iii_le n v ω)
  set C' : ℝ := 1 + 4 * (C1 + 1)
  refine odom_of_ball (ζ := fun n _ => (n : ℝ) ^ (-δ₀))
    (SDom.of_const_mul C' (fun n _ _ => by positivity) (htot.mono_right_ev ?_))
  filter_upwards [hΦs, hφ, eventually_one_le_natCast] with n h1 h2 hn v _
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hφv := h2 v.1
  have hφ0 := H.phi_nonneg n v.1
  have hA : PhiT z im_m φ χ n v.1 ≤ (n : ℝ) ^ (-δ₀) :=
    (h1 v.1).trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have hB : (n : ℝ) ^ (-(c₂ / 2)) ≤ (n : ℝ) ^ (-δ₀) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hBC : (n : ℝ) ^ (-(c₂ / 2)) * (n : ℝ) ^ δ₀ ≤ (n : ℝ) ^ (-δ₀) := by
    rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hp : 0 ≤ (n : ℝ) ^ (-(c₂ / 2)) := (Real.rpow_pos_of_pos hn0 _).le
  have hq : 0 ≤ (n : ℝ) ^ (-δ₀) := (Real.rpow_pos_of_pos hn0 _).le
  have hφB : (n : ℝ) ^ (-(c₂ / 2)) * φ n v.1 ≤ (n : ℝ) ^ (-δ₀) :=
    (mul_le_mul_of_nonneg_left hφv hp).trans hBC
  show PhiT z im_m φ χ n v.1 + (C1 * (n : ℝ) ^ (-(c₂ / 2)) + (n : ℝ) ^ (-(c₂ / 2))) *
      ((1 + φ n v.1) + (1 + φ n v.1)) ≤ C' * (n : ℝ) ^ (-δ₀)
  have e : (C1 * (n : ℝ) ^ (-(c₂ / 2)) + (n : ℝ) ^ (-(c₂ / 2))) * ((1 + φ n v.1) + (1 + φ n v.1)) =
      2 * (C1 + 1) * ((n : ℝ) ^ (-(c₂ / 2)) + (n : ℝ) ^ (-(c₂ / 2)) * φ n v.1) := by ring
  rw [e]
  have : 2 * (C1 + 1) * ((n : ℝ) ^ (-(c₂ / 2)) + (n : ℝ) ^ (-(c₂ / 2)) * φ n v.1) ≤
      2 * (C1 + 1) * ((n : ℝ) ^ (-δ₀) + (n : ℝ) ^ (-δ₀)) :=
    mul_le_mul_of_nonneg_left (add_le_add hB hφB) (by positivity)
  nlinarith

end Slab


/-! ### Extension to the next height level -/

section Step
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U U' : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {z' : ∀ n, U' n → ℂ} {φ : ∀ n, U n → ℝ} {φ' : ∀ n, U' n → ℝ} {K : ℝ}

/-- `ϱ_φ² ≤ 1` for large `n` when `0 ≤ φ ≤ n^{δ₀}`, `η ≥ n^{-1+τ}`, `Im m ≤ C`, `δ₀ < τ`. -/
theorem rho2_le_one_of_pow (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) {τ δ₀ Cm : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hτδ : δ₀ < τ) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, im_m n u ≤ Cm) (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1 := by
  filter_upwards [hη, hφ, eventually_le_rpow (Cm + 1) (by linarith : (0 : ℝ) < τ - δ₀),
    eventually_one_le_natCast] with n hηn hφn hC hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hp : 0 < (n : ℝ) ^ (-1 + τ) := Real.rpow_pos_of_pos hn0 _
  have hzi : 0 < (z n u).im := lt_of_lt_of_le hp (hηn u)
  have hd : (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := Real.one_le_rpow hn hδ₀
  unfold rho2 nrho
  have h1 : im_m n u + φ n u ≤ (Cm + 1) * (n : ℝ) ^ δ₀ := by nlinarith [hm n u, hφn u]
  rcases le_or_gt (im_m n u + φ n u) 0 with h0 | h0
  · have : (im_m n u + φ n u) / (z n u).im ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hzi.le
    nlinarith [inv_nonneg.mpr hn0.le]
  have e : (n : ℝ)⁻¹ * ((n : ℝ) ^ δ₀ / (n : ℝ) ^ (-1 + τ)) = ((n : ℝ) ^ (τ - δ₀))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hn0, ← Real.rpow_add hn0, ← Real.rpow_neg hn0.le]
    congr 1; ring
  calc (n : ℝ)⁻¹ * ((im_m n u + φ n u) / (z n u).im)
      ≤ (n : ℝ)⁻¹ * ((Cm + 1) * (n : ℝ) ^ δ₀ / (n : ℝ) ^ (-1 + τ)) := by
        gcongr
        exact hηn u
    _ = (Cm + 1) * ((n : ℝ)⁻¹ * ((n : ℝ) ^ δ₀ / (n : ℝ) ^ (-1 + τ))) := by ring
    _ = (Cm + 1) / (n : ℝ) ^ (τ - δ₀) := by rw [e]; ring
    _ ≤ 1 := by rw [div_le_one (Real.rpow_pos_of_pos hn0 _)]; exact hC

/-- Local laws on the previous height domain extend to the next domain through
the stated height comparisons, finite-grid stability, and continuity assumptions. -/
theorem Model.local_law_step {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (H' : Model μ p B A Z z' φ' K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ6 : 6 * δ₀ < min c (τ / 2) - 4 * δ₀) (hCm : 0 ≤ Cm)
    (hτ1 : τ ≤ 1)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hsδ : ∀ᶠ n : ℕ in atTop, (1 + (n : ℝ) ^ δ₀) * χ n ≤ (n : ℝ) ^ (-cχ))
    -- the previous domain
    (tp : ∀ n, U n → U' n) (top : ∀ n, U n → Bool)
    (hre : ∀ n u, (z' n (tp n u)).re = (z n u).re)
    (hle : ∀ n u, (z n u).im ≤ (z' n (tp n u)).im)
    (hL : ∀ n u, (z' n (tp n u)).im ≤ (n : ℝ) ^ δ₀ * (z n u).im)
    (htopz : ∀ n u, top n u = true → z' n (tp n u) = z n u)
    (hJprev : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z' n u) (Z n ω) -
        Pimat (B n) (A n) (z' n u) (mdet (B n) (A n) (z' n u)))
      (fun n u _ => χ n + PsiT z' (fun n u => (mdet (B n) (A n) (z' n u)).im) n u))
    (hsmall' : ∀ᶠ n : ℕ in atTop, ∀ u,
      χ n + PsiT z' (fun n u => (mdet (B n) (A n) (z' n u)).im) n u ≤ 1)
    (hΛprev : SDom μ (fun n u ω => ‖mn (B n) (A n) (z' n u) (Z n ω) - mdet (B n) (A n) (z' n u)‖)
      (fun n _ _ => (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀))))
    -- `g`-stability and the segments on the new domain
    {L : ∀ n, U n → Finset (U n)} {g : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g C0)
    (hC0 : 0 ≤ C0) (hLc : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n u, cm * (z n u).im ≤ (mdet (B n) (A n) (z n u)).im)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      (mdet (B n) (A n) (z n w')).im / (z n w').im ≤ (mdet (B n) (A n) (z n w)).im / (z n w).im)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hmg : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cg * g n u)
    (pred : ∀ n, U n → U n)
    (hu : ∀ n u, u ∈ L n u) (hLsub : ∀ n u w, w ∈ L n u → L n w ⊆ L n u)
    (hLhigh : ∀ n w w', w' ∈ L n w → w' = w ∨ (z n w).im < (z n w').im)
    (hpred : ∀ n u w, w ∈ L n u → top n w = false →
      pred n w ∈ L n u ∧ (z n w).im < (z n (pred n w)).im ∧
        ‖z n w - z n (pred n w)‖ ≤ (n : ℝ) ^ (-5 : ℝ))
    {Cm' : ℝ} (hCm' : 0 ≤ Cm')
    (hmlip : ∀ n w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      Cm' * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹))) :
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
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  have hδ : 4 * δ₀ < min c (τ / 2) := by linarith
  have hδτ : δ₀ < τ := by have := min_le_right c (τ / 2); linarith
  have hχ0 : ∀ n, 0 ≤ χ n := E.χ_nonneg
  -- The height comparison gives an error of size `n^δ₀`.
  have Ht := H'.withPhi (fun n u => add_nonneg (hχ0 n) (PsiT_nonneg z' _ n u (H'.im_z n u))) hJprev
  set Ln : ℕ → ℝ := fun n => max 1 ((n : ℝ) ^ δ₀)
  have hJ0 := H.monotone_step Ht tp Ln (fun n => le_max_left _ _) hre hle
    (fun n u => (hL n u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (H.im_z n u).le)) hsmall'
  have hLn : ∀ᶠ n : ℕ in atTop, Ln n = (n : ℝ) ^ δ₀ := by
    filter_upwards [eventually_one_le_natCast] with n hn
    exact max_eq_right (Real.one_le_rpow hn hδ₀.le)
  have H0 := H.withPhi (φ' := fun n _ => Ln n) (fun n _ => by positivity) hJ0
  have hφ0 : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (fun n (_ : U n) => Ln n) n u ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [hLn] with n h u using h.le
  have hρ0 := rho2_le_one_of_pow z im_m (fun n _ => Ln n) hδ₀.le hδτ hCm hη hm hφ0
  have hs0 : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (1 + (fun n (_ : U n) => Ln n) n u) * χ n ≤
      (n : ℝ) ^ (-cχ) := by
    filter_upwards [hsδ, hLn] with n h1 h2 u
    simp only [h2]; exact h1
  have hmono0 : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      im_m n w' / (z n w').im ≤ im_m n w / (z n w).im ∧
        (fun n (_ : U n) => Ln n) n w' ≤ (fun n (_ : U n) => Ln n) n w :=
    fun n w w' hre' hle' => ⟨hmono n w w' hre' hle', le_rfl⟩
  -- `Λ ≺ n^{-c₂}` at the top labels
  have hTop : SDom μ (fun n w ω => if top n w then
      ‖mn (B n) (A n) (z n w) (Z n ω) - mdet (B n) (A n) (z n w)‖ else 0)
      (fun n _ _ => (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀))) := by
    have h := hΛprev.comp (U' := U) tp
    refine h.mono_left fun n w ω => ?_
    by_cases ht : top n w = true
    · simp only [ht, ite_true]; rw [htopz n w ht]
    · simp only [ht]; exact norm_nonneg _
  -- the continuity argument, then `J - Π = O_≺(n^{-δ₀})`
  have hΛ := H0.continuity E hρ0 hs0 hη1 hδ₀ hδ hCm hτ1 hη hm hχ hφ0 hS hC0 hLc hg hcm him
    hmono0 top pred hu hLsub hLhigh hpred hCm' hmlip hTop
  have hJδ := H0.slab_close E hρ0 hs0 hη1 hδ₀ hδ6 hCm hη hm hχ hφ0 hΛ
  -- Improve the error on the new domain.
  have H1 := H.withPhi (φ' := fun n _ => (n : ℝ) ^ (-δ₀))
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) hJδ
  have hs2 : ∀ᶠ n : ℕ in atTop, 2 * χ n ≤ (n : ℝ) ^ (-cχ) := by
    filter_upwards [hsδ, eventually_one_le_natCast] with n h hn
    have : (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := Real.one_le_rpow hn hδ₀.le
    nlinarith [hχ0 n]
  exact H1.local_law_strong E hδ₀ hs2 hη1 hδ₀ hδ hCm hη hm hχ hS hC0 hLc hg hcm him hmono hCg hmg

end Step


/-! ### Deterministic estimates for height induction -/

section Outer
variable {U : ℕ → Type*}

/-- `1/(nη) ≤ n^{-τ}` on `η ≥ n^{-1+τ}`. -/
theorem inv_neta_le {n τ η : ℝ} (hn : 0 < n) (hη : n ^ (-1 + τ) ≤ η) :
    (n * η)⁻¹ ≤ n ^ (-τ) := by
  have e : n * n ^ (-1 + τ) = n ^ τ := by
    rw [Real.rpow_add hn, Real.rpow_neg_one]; field_simp
  rw [Real.rpow_neg hn.le, ← e]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hη hn.le)

/-- **The previous level's averaged bound is `≤ n^{-c₂}`:** `χ²/(g + χ) + 1/(nη) ≤ n^{-c₂}` for
large `n`, with `c₂ = min(c, τ/2) - 4δ₀`. -/
theorem lam_bound_le (z : ∀ n, U n → ℂ) (χ : ℕ → ℝ) (g : ∀ n, U n → ℝ) {τ c δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hc₂ : 0 < min c (τ / 2) - 4 * δ₀) (hχ0 : ∀ n, 0 ≤ χ n)
    (hg : ∀ n u, 0 ≤ g n u)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) :
    ∀ᶠ n : ℕ in atTop, ∀ u, χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹ ≤
      (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀)) := by
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  set e := min c τ - (min c (τ / 2) - 4 * δ₀)
  have he : 0 < e := by
    have : min c (τ / 2) ≤ min c τ := min_le_min le_rfl (by linarith)
    simp only [e]; linarith
  filter_upwards [hχ, hη, eventually_le_rpow 2 he, eventually_one_le_natCast]
    with n h1 h2 h3 hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hA : χ n ^ 2 / (g n u + χ n) ≤ (n : ℝ) ^ (-min c τ) :=
    (sq_div_add_le (hg n u) (hχ0 n)).trans (h1.trans
      (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))))
  have hB : ((n : ℝ) * (z n u).im)⁻¹ ≤ (n : ℝ) ^ (-min c τ) :=
    (inv_neta_le hn0 (h2 u)).trans
      (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right _ _)))
  have e2 : (n : ℝ) ^ (-min c τ) * (n : ℝ) ^ e = (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀)) := by
    rw [← Real.rpow_add hn0]; congr 1; simp only [e]; ring
  have hp : 0 ≤ (n : ℝ) ^ (-min c τ) := (Real.rpow_pos_of_pos hn0 _).le
  calc χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹ ≤ (n : ℝ) ^ (-min c τ) * 2 := by
        linarith
    _ ≤ (n : ℝ) ^ (-min c τ) * (n : ℝ) ^ e := mul_le_mul_of_nonneg_left h3 hp
    _ = _ := e2

/-- **`χ + Ψ ≤ 1`** for large `n` on a domain with `η ≥ n^{-1+τ}`, `0 ≤ Im m ≤ C`, `χ ≤ n^{-c}`. -/
theorem chiPsi_le_one (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (χ : ℕ → ℝ) {τ c Cm : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, 0 ≤ im_m n u ∧ im_m n u ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) :
    ∀ᶠ n : ℕ in atTop, ∀ u, χ n + PsiT z im_m n u ≤ 1 := by
  filter_upwards [hχ, hη, eventually_le_rpow 3 hc, eventually_le_rpow (9 * Cm + 3) hτ,
    eventually_one_le_natCast] with n h1 h2 h3 h4 hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hp : 0 < (n : ℝ) ^ (-1 + τ) := Real.rpow_pos_of_pos hn0 _
  have hzi : 0 < (z n u).im := lt_of_lt_of_le hp (h2 u)
  have hτp : 0 < (n : ℝ) ^ τ := Real.rpow_pos_of_pos hn0 _
  have hnτ : (n : ℝ) ^ (-τ) = ((n : ℝ) ^ τ)⁻¹ := Real.rpow_neg hn0.le _
  -- `χ ≤ 1/3`
  have hA : χ n ≤ 1 / 3 := by
    refine h1.trans ?_
    rw [Real.rpow_neg hn0.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)
      (by norm_num)]
    linarith
  -- `1/(nη) ≤ n^{-τ} ≤ 1/3`
  have hB0 := inv_neta_le hn0 (h2 u)
  have hB : ((n : ℝ) * (z n u).im)⁻¹ ≤ 1 / 3 := by
    refine hB0.trans ?_
    rw [hnτ, inv_eq_one_div, div_le_div_iff₀ hτp (by norm_num)]
    linarith
  -- `√(Im m/(nη)) ≤ 1/3`
  have hC0 : (n : ℝ)⁻¹ * (im_m n u / (z n u).im) ≤ Cm * (n : ℝ) ^ (-τ) := by
    have : (n : ℝ)⁻¹ * (im_m n u / (z n u).im) = im_m n u * ((n : ℝ) * (z n u).im)⁻¹ := by
      field_simp
    rw [this]
    exact mul_le_mul (hm n u).2 hB0 (by positivity) hCm
  have hC1 : Cm * (n : ℝ) ^ (-τ) ≤ (1 / 3) ^ 2 := by
    rw [hnτ, ← div_eq_mul_inv, div_le_iff₀ hτp]; nlinarith
  have hC : √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) ≤ 1 / 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  unfold PsiT
  linarith

end Outer


section Slabs
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- Stability on each height level, vertical predecessor bounds, and the stated
control-parameter assumptions give the anisotropic and two averaged local laws
on every level, starting at height at least one. -/
theorem Model.local_law_slabs {χ : ℕ → ℝ} {C4 cχ : ℝ} {U : ℕ → ℕ → Type*}
    {z : ∀ k n, U k n → ℂ} {φ : ∀ k n, U k n → ℝ}
    (H : ∀ k, Model μ p B A Z (z k) (φ k) K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ6 : 6 * δ₀ < min c (τ / 2) - 4 * δ₀) (hCm : 0 ≤ Cm)
    (hτ1 : τ ≤ 1)
    (hη : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z k n u).im)
    (hη1 : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z k n u).im)
    (hm : ∀ k n u, (mdet (B n) (A n) (z k n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hsδ : ∀ᶠ n : ℕ in atTop, (1 + (n : ℝ) ^ δ₀) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη0 : ∀ n u, 1 ≤ (z 0 n u).im)
    (tp : ∀ k n, U (k + 1) n → U k n) (top : ∀ k n, U (k + 1) n → Bool)
    (hre : ∀ k n u, (z k n (tp k n u)).re = (z (k + 1) n u).re)
    (hle : ∀ k n u, (z (k + 1) n u).im ≤ (z k n (tp k n u)).im)
    (hL : ∀ k n u, (z k n (tp k n u)).im ≤ (n : ℝ) ^ δ₀ * (z (k + 1) n u).im)
    (htopz : ∀ k n u, top k n u = true → z k n (tp k n u) = z (k + 1) n u)
    {L : ∀ k n, U k n → Finset (U k n)} {g : ∀ k n, U k n → ℝ} {C0 Cl : ℝ}
    (hS : ∀ k, GStab (L k) (AdmS (z k))
      (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z k n w) (Z n ω)) (z k n w)‖) (g k) C0)
    (hC0 : 0 ≤ C0) (hLc : ∀ k, ∀ᶠ n : ℕ in atTop, ∀ u, ((L k n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ k n u, 0 ≤ g k n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ k n u, cm * (z k n u).im ≤ (mdet (B n) (A n) (z k n u)).im)
    (hmono : ∀ k n w w', (z k n w).re = (z k n w').re → (z k n w).im ≤ (z k n w').im →
      (mdet (B n) (A n) (z k n w')).im / (z k n w').im ≤
        (mdet (B n) (A n) (z k n w)).im / (z k n w).im)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hmg : ∀ k n u, (mdet (B n) (A n) (z k n u)).im ≤ Cg * g k n u)
    (pred : ∀ k n, U (k + 1) n → U (k + 1) n)
    (hu : ∀ k n u, u ∈ L (k + 1) n u)
    (hLsub : ∀ k n u w, w ∈ L (k + 1) n u → L (k + 1) n w ⊆ L (k + 1) n u)
    (hLhigh : ∀ k n w w', w' ∈ L (k + 1) n w → w' = w ∨ (z (k + 1) n w).im < (z (k + 1) n w').im)
    (hpred : ∀ k n u w, w ∈ L (k + 1) n u → top k n w = false →
      pred k n w ∈ L (k + 1) n u ∧ (z (k + 1) n w).im < (z (k + 1) n (pred k n w)).im ∧
        ‖z (k + 1) n w - z (k + 1) n (pred k n w)‖ ≤ (n : ℝ) ^ (-5 : ℝ))
    {Cm' : ℝ} (hCm' : 0 ≤ Cm')
    (hmlip : ∀ k n w w', ‖mdet (B n) (A n) (z k n w) - mdet (B n) (A n) (z k n w')‖ ≤
      Cm' * (‖z k n w - z k n w'‖ * ((z k n w).im⁻¹ * (z k n w').im⁻¹))) :
    ∀ k, SDom μ (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
        (fun n u _ =>
          PhiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im)
              (fun n u => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u)
              χ n u ^ 2 /
            (g k n u + PhiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im)
              (fun n u => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u)
              χ n u)) ∧
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z k n u) (Z n ω) - mdet (B n) (A n) (z k n u)‖)
        (fun n u _ => χ n ^ 2 / (g k n u + χ n) + ((n : ℝ) * (z k n u).im)⁻¹) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z k n u) (Z n ω) -
          Pimat (B n) (A n) (z k n u) (mdet (B n) (A n) (z k n u)))
        (fun n u _ => χ n + PsiT (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) n u) := by
  have hc₂ : 0 < min c (τ / 2) - 4 * δ₀ := by linarith
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  have hc : 0 < c := by have := min_le_left c (τ / 2); linarith
  have hδ : 4 * δ₀ < min c (τ / 2) := by linarith
  have hs2 : ∀ᶠ n : ℕ in atTop, 2 * χ n ≤ (n : ℝ) ^ (-cχ) := by
    filter_upwards [hsδ, eventually_one_le_natCast] with n h hn
    have : (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := Real.one_le_rpow hn hδ₀.le
    nlinarith [E.χ_nonneg n]
  intro k
  induction k with
  | zero =>
    exact (H 0).local_law_init E hη0 hs2 hδ₀ hδ hCm (hη 0) (hm 0) hχ (hS 0) hC0 (hLc 0)
      (hg 0) hcm (him 0) (hmono 0) hCg (hmg 0)
  | succ k ih =>
    obtain ⟨-, h2, h3⟩ := ih
    have S := (H k).standing (μ := μ)
    have hΛprev := h2.mono_right_ev (by
      filter_upwards [lam_bound_le (z k) χ (g k) hδ₀ hc₂ E.χ_nonneg (hg k) hχ (hη k)]
        with n h u _ using h u)
    have hsmall' := chiPsi_le_one (z k) (fun n u => (mdet (B n) (A n) (z k n u)).im) χ hτ hc
      hCm (hη k) (fun n u => ⟨(S.im_m_pos n u).le, hm k n u⟩) hχ
    exact (H (k + 1)).local_law_step (H k) E hδ₀ hδ6 hCm hτ1 (hη (k + 1)) (hη1 (k + 1))
      (hm (k + 1)) hχ hsδ (tp k) (top k) (hre k) (hle k) (hL k) (htopz k) h3 hsmall' hΛprev
      (hS (k + 1)) hC0 (hLc (k + 1)) (hg (k + 1)) hcm (him (k + 1)) (hmono (k + 1)) hCg
      (hmg (k + 1)) (pred k) (hu k) (hLsub k) (hLhigh k) (hpred k) hCm' (hmlip (k + 1))

end Slabs

end AnisotropicLocalLaws
