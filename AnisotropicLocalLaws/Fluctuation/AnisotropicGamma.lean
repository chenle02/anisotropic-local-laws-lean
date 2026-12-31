import AnisotropicLocalLaws.Fluctuation.KernelWard

/-! # Mixed site sums for anisotropic fluctuations

`QAss.sumA_U` bounds sums of coefficient derivatives using the resolvent energy scale.
`QAss.g0_U` and `QAss.g1_U` bound mixed sums with the first fluctuation derivative.
`QAss.siteBoundsU` collects these and the second-derivative estimate into the
site bounds for higher-cumulant estimates.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n]
variable {x Y k : Idx p n → ℂ} {E Ek M : ℝ}

theorem sum_lsum_lsum (hx : vectorEnergy x ≤ 1) (hY : vectorEnergy Y ≤ E)
    (hn : (Fintype.card n : ℝ) ≤ M) (hp : (Fintype.card p : ℝ) ≤ M) :
    ∑ μ : n, ∑ i : p, lsum x μ i * lsum Y μ i ≤ 4 * (M * √E) :=
  sumA_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) ((energy_parts x).1.trans hx) ((energy_parts x).2.trans hx)
    ((energy_parts Y).1.trans hY) ((energy_parts Y).2.trans hY) hn hp

theorem sum_sV_sV (hx : vectorEnergy x ≤ 1) (hY : vectorEnergy Y ≤ E) (hk : vectorEnergy k ≤ Ek) :
    ∑ μ : n, ∑ i : p, sV x Y μ i * sV k Y μ i ≤ 4 * (E * √Ek) :=
  sumB_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ((energy_parts x).1.trans hx) ((energy_parts x).2.trans hx)
    ((energy_parts Y).1.trans hY) ((energy_parts Y).2.trans hY)
    ((energy_parts k).1.trans hk) ((energy_parts k).2.trans hk)

theorem sum_lsum_sV (hx : vectorEnergy x ≤ 1) (hY : vectorEnergy Y ≤ E) (hk : vectorEnergy k ≤ Ek)
    (hn : (Fintype.card n : ℝ) ≤ M) (hp : (Fintype.card p : ℝ) ≤ M) :
    ∑ μ : n, ∑ i : p, lsum x μ i * sV k Y μ i ≤ 4 * (√M * √Ek * √E) :=
  sumC_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ((energy_parts x).1.trans hx) ((energy_parts x).2.trans hx)
    ((energy_parts Y).1.trans hY) ((energy_parts Y).2.trans hY)
    ((energy_parts k).1.trans hk) ((energy_parts k).2.trans hk) hn hp

theorem sum_sV_lsum (hx : vectorEnergy x ≤ 1) (hY : vectorEnergy Y ≤ E) (hk : vectorEnergy k ≤ Ek)
    (hn : (Fintype.card n : ℝ) ≤ M) (hp : (Fintype.card p : ℝ) ≤ M) :
    ∑ μ : n, ∑ i : p, sV x Y μ i * lsum k μ i ≤ 4 * (√M * √Ek * √E) :=
  sumD_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ((energy_parts x).1.trans hx) ((energy_parts x).2.trans hx)
    ((energy_parts Y).1.trans hY) ((energy_parts Y).2.trans hY)
    ((energy_parts k).1.trans hk) ((energy_parts k).2.trans hk) hn hp

end Det

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- A sum over pairs of entry indices equals the corresponding iterated block sum. -/
theorem sum_sites_eq {n : ℕ} (f : Fin n → Fin (p n) → ℝ) :
    ∑ s : Sx p n, f s.1 s.2 = ∑ μ : Fin n, ∑ i : Fin (p n), f μ i :=
  Fintype.sum_prod_type _

theorem QAss.sqrtEY (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => √(vectorEnergy (YU B A Z z n v ω)))
      (fun n v _ => √(nrho z im_m φ n v.1)) :=
  H.EY_dom.sqrt fun _ _ _ => vectorEnergy_nonneg _

theorem QAss.sqrtEK (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => √(vectorEnergy (KU B A Z z n v ω)))
      (fun n v _ => (1 + φ n v.1) * √(nrho z im_m φ n v.1)) := by
  refine (H.EK_dom.sqrt fun _ _ _ => vectorEnergy_nonneg _).mono_right fun n v ω => le_of_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [H.std.phi_nonneg n v.1])]

theorem QAss.beta_site (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Vu U p) (fun n u ω => beta2 (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.2.1 u.2.2)
      (fun n u _ => 1 + φ n u.1.1) :=
  H.beta2_dom.comap fun n (u : Vu U p n) => (u.1.1, u.2)

/-- `∑_s (|x_μ|+|x_i|)(|Y_μ|+|Y_i|) ≺ n √(nϱ²)`. -/
theorem QAss.sum_omega (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ∑ s : Sx p n, lsum v.2.1.1 s.1 s.2 *
      lsum (YU B A Z z n v ω) s.1 s.2) (fun n v _ => n * √(nrho z im_m φ n v.1)) := by
  have S := H.std
  have hK : 0 ≤ K := by linarith [S.one_le]
  refine SDom.of_const_mul (4 * K) (fun n v _ => by positivity)
    (((H.sqrtEY.det_mul (fun n _ => 4 * (K * n)) (fun n _ => by positivity)).mono_left
      fun n v ω => ?_).mono_right fun n v ω => le_of_eq (by ring))
  rw [sum_sites_eq (fun μ i => lsum v.2.1.1 μ i * lsum (YU B A Z z n v ω) μ i)]
  exact (sum_lsum_lsum (Y := YU B A Z z n v ω) v.2.1.2 le_rfl (card_n_le S n)
    (card_p_le S n)).trans (le_of_eq (by ring))

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `nϱ² ≤ n` for large `n`. -/
theorem QAss.nrho_le (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ u : U n, nrho z im_m φ n u ≤ n := by
  filter_upwards [H.rho_le, eventually_natCast_pos] with n hρ hn u
  rw [nrho_eq H.std hn, Real.sq_sqrt (H.std.rho2_nonneg n u)]
  exact mul_le_of_le_one_right hn.le (hρ u)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem rho2_mul_n (S : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (hn : (0 : ℝ) < n) (u : U n) :
    rho2 z im_m φ n u * n = nrho z im_m φ n u := by
  rw [nrho_eq S hn, Real.sq_sqrt (S.rho2_nonneg n u)]; ring

/-- `∑_s |∂^r w| ≺ (1+φ)^r α`. -/
theorem QAss.sumA_U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ) :
    SDom μ (U := Ux U p) (fun n v ω => ∑ s, dAU B A Z z n v s r ω)
      (fun n v _ => (1 + φ n v.1) ^ r * (n * √(nrho z im_m φ n v.1))) := by
  have S := H.std
  have hφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [S.phi_nonneg n u.1.1]
  have hb := ((H.beta_site.det_mul (fun _ _ => 2) (fun _ _ => zero_le_two)).pow
    (fun _ _ _ => mul_nonneg zero_le_two (beta2_nonneg _ _ _))
    (fun n u ω => mul_nonneg zero_le_two (hφ n u ω)) r).det_mul
      (fun _ _ => 2 * (r.factorial : ℝ)) (fun _ _ => by positivity)
  have h := SDom.weighted_sum (St := Sx p) (V := Ux U p) 3 (card_sites S)
    (g := fun n (v : Ux U p n) (s : Sx p n) ω => 2 * (r.factorial : ℝ) *
      (2 * beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2) ^ r)
    (w := fun n (v : Ux U p n) (s : Sx p n) ω => lsum v.2.1.1 s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2)
    (d := fun n (v : Ux U p n) => 2 * (r.factorial : ℝ) * (2 * (1 + φ n v.1)) ^ r)
    (fun _ _ _ _ => mul_nonneg (lsum_nonneg _ _ _) (lsum_nonneg _ _ _))
    (fun n (v : Ux U p n) => by have := S.phi_nonneg n v.1; positivity) hb H.sum_omega
  refine SDom.of_const_mul (2 * (r.factorial : ℝ) * 2 ^ r) (fun n v _ => by
      have := S.phi_nonneg n v.1; positivity)
    ((h.mono_left fun n v ω => sum_le_sum fun s _ => ?_).mono_right fun n v ω => le_of_eq ?_)
  · refine (dAU_le S n v s r ω).trans (le_of_eq ?_)
    ring
  · rw [mul_pow]; ring

/-- The sum of coefficient norms times first fluctuation-derivative norms
is dominated by `(1 + φ) nrho √nrho`. -/
theorem QAss.g0_U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ∑ s, dAU B A Z z n v s 0 ω * dYU B A Z z n v s 1 ω)
      (fun n v _ => (1 + φ n v.1) * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)) := by
  have S := H.std
  have hφ : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ 1 + φ n v.1 := fun n v _ => by
    linarith [S.phi_nonneg n v.1]
  have hr : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n v.1 := fun n v _ =>
    (S.nrho_pos n v.1).le
  have t1 := (SDom.mul (fun _ _ _ => Real.sqrt_nonneg _) hr H.EY_dom H.sqrtEK).det_mul
    (fun _ _ => 4) (fun _ _ => by norm_num)
  have hw : SDom μ (U := Ux U p) (fun n v ω => ∑ s : Sx p n, sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2)
      (fun n v _ => n * √(nrho z im_m φ n v.1)) :=
    H.sum_omega.mono_left fun n v ω => sum_le_sum fun s _ => sV_le_lsum _ _ _ _
  have t2 := SDom.weighted_sum (St := Sx p) (V := Ux U p) 3 (card_sites S)
    (g := fun n (v : Ux U p n) (s : Sx p n) ω =>
      Ebd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2)
    (w := fun n (v : Ux U p n) (s : Sx p n) ω => sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2)
    (d := fun n (v : Ux U p n) => (1 + φ n v.1) * rho2 z im_m φ n v.1)
    (fun _ _ _ _ => by unfold sV; positivity)
    (fun n (v : Ux U p n) => mul_nonneg (by linarith [S.phi_nonneg n v.1]) (S.rho2_nonneg n v.1))
    H.Ebd_dom hw
  refine SDom.of_const_mul 5 (fun n v ω => mul_nonneg (mul_nonneg (hφ n v ω) (hr n v ω))
    (Real.sqrt_nonneg _)) (((t1.add t2).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · have h1 : ∑ s : Sx p n, dAU B A Z z n v s 0 ω * dYU B A Z z n v s 1 ω ≤
        ∑ s : Sx p n, (sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 *
          sV (KU B A Z z n v ω) (YU B A Z z n v ω) s.1 s.2 +
          Ebd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2 *
            sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2) := by
      refine sum_le_sum fun s _ => ?_
      have a0 := dAU_zero (B := B) (A := A) (Z := Z) (z := z) n v s ω
      have y1 := dYU_one S n v s ω
      have : 0 ≤ dYU B A Z z n v s 1 ω := norm_nonneg _
      calc _ ≤ sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 * dYU B A Z z n v s 1 ω :=
            mul_le_mul_of_nonneg_right a0 this
        _ ≤ sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 * (sV (KU B A Z z n v ω) (YU B A Z z n v ω) s.1 s.2 +
              Ebd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2) :=
            mul_le_mul_of_nonneg_left y1 (by unfold sV; positivity)
        _ = _ := by ring
    refine h1.trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ le_rfl
    rw [sum_sites_eq (fun μ i => sV v.2.1.1 (YU B A Z z n v ω) μ i *
      sV (KU B A Z z n v ω) (YU B A Z z n v ω) μ i)]
    exact sum_sV_sV v.2.1.2 le_rfl le_rfl
  · filter_upwards [eventually_natCast_pos] with n hn v ω
    have e := rho2_mul_n S hn v.1
    have h1 := hφ n v ω
    have h2 := hr n v ω
    have h3 := Real.sqrt_nonneg (nrho z im_m φ n v.1)
    refine le_of_eq ?_
    calc 4 * (nrho z im_m φ n v.1 * ((1 + φ n v.1) * √(nrho z im_m φ n v.1))) +
          (1 + φ n v.1) * rho2 z im_m φ n v.1 * (n * √(nrho z im_m φ n v.1))
        = 4 * (nrho z im_m φ n v.1 * ((1 + φ n v.1) * √(nrho z im_m φ n v.1))) +
          (1 + φ n v.1) * (rho2 z im_m φ n v.1 * n) * √(nrho z im_m φ n v.1) := by ring
      _ = 4 * (nrho z im_m φ n v.1 * ((1 + φ n v.1) * √(nrho z im_m φ n v.1))) +
          (1 + φ n v.1) * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1) := by rw [e]
      _ = 5 * ((1 + φ n v.1) * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)) := by ring

/-- The sum of first coefficient-derivative norms times first
fluctuation-derivative norms is dominated by `(1 + φ)³ √n nrho`. -/
theorem QAss.g1_U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ∑ s, dAU B A Z z n v s 1 ω * dYU B A Z z n v s 1 ω)
      (fun n v _ => (1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1) := by
  have S := H.std
  have hK : 0 ≤ K := by linarith [S.one_le]
  have hφ : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ 1 + φ n v.1 := fun n v _ => by
    linarith [S.phi_nonneg n v.1]
  have hφu : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [S.phi_nonneg n u.1.1]
  have hr : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n v.1 := fun n v _ =>
    (S.nrho_pos n v.1).le
  -- the first term
  have g1 := (SDom.mul (fun _ _ _ => lsum_nonneg _ _ _) hφu H.beta_site H.lsum_Jy).det_mul
    (fun _ _ => 4) (fun _ _ => by norm_num)
  have w1 : SDom μ (U := Ux U p) (fun n v ω => ∑ s : Sx p n, lsum v.2.1.1 s.1 s.2 *
      sV (KU B A Z z n v ω) (YU B A Z z n v ω) s.1 s.2)
      (fun n v _ => 4 * √(K * n) * ((1 + φ n v.1) * √(nrho z im_m φ n v.1) *
        √(nrho z im_m φ n v.1))) := by
    refine ((SDom.mul (fun _ _ _ => Real.sqrt_nonneg _) (fun n v ω => mul_nonneg (hφ n v ω)
      (Real.sqrt_nonneg _)) H.sqrtEK H.sqrtEY).det_mul (fun n _ => 4 * √(K * n))
        (fun _ _ => by positivity)).mono_left fun n v ω => ?_
    rw [sum_sites_eq (fun μ i => lsum v.2.1.1 μ i * sV (KU B A Z z n v ω) (YU B A Z z n v ω) μ i)]
    refine (sum_lsum_sV v.2.1.2 le_rfl le_rfl (card_n_le S n) (card_p_le S n)).trans (le_of_eq ?_)
    ring
  have t1 := SDom.weighted_sum (St := Sx p) (V := Ux U p) 3 (card_sites S)
    (g := fun n (v : Ux U p n) (s : Sx p n) ω => 4 * (beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω))
      s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2))
    (w := fun n (v : Ux U p n) (s : Sx p n) ω => lsum v.2.1.1 s.1 s.2 *
      sV (KU B A Z z n v ω) (YU B A Z z n v ω) s.1 s.2)
    (d := fun n (v : Ux U p n) => 4 * ((1 + φ n v.1) * (1 + φ n v.1)))
    (fun _ _ _ _ => mul_nonneg (lsum_nonneg _ _ _) (by unfold sV; positivity))
    (fun n (v : Ux U p n) => by have := S.phi_nonneg n v.1; positivity) g1 w1
  -- the second term
  have g2 := (SDom.mul (fun _ _ _ => by unfold Ebd lsum nlab; positivity) hφu
    H.beta_site H.Ebd_dom).det_mul (fun _ _ => 4) (fun _ _ => by norm_num)
  have t2 := SDom.weighted_sum (St := Sx p) (V := Ux U p) 3 (card_sites S)
    (g := fun n (v : Ux U p n) (s : Sx p n) ω => 4 * (beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω))
      s.1 s.2 * Ebd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2))
    (w := fun n (v : Ux U p n) (s : Sx p n) ω => lsum v.2.1.1 s.1 s.2 *
      lsum (YU B A Z z n v ω) s.1 s.2)
    (d := fun n (v : Ux U p n) => 4 * ((1 + φ n v.1) * ((1 + φ n v.1) * rho2 z im_m φ n v.1)))
    (fun _ _ _ _ => mul_nonneg (lsum_nonneg _ _ _) (lsum_nonneg _ _ _))
    (fun n (v : Ux U p n) => by have := S.phi_nonneg n v.1; have := S.rho2_nonneg n v.1; positivity)
    g2 H.sum_omega
  refine SDom.of_const_mul (16 * √K + 4) (fun n v ω => mul_nonneg (mul_nonneg
    (pow_nonneg (hφ n v ω) 3) (Real.sqrt_nonneg _)) (hr n v ω))
    (((t1.add t2).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have a1 := dAU_le S n v s 1 ω
    have y1 := dYU_one S n v s ω
    have h0 : 0 ≤ dYU B A Z z n v s 1 ω := norm_nonneg _
    have hb := beta2_nonneg (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2
    have hl := lsum_nonneg v.2.1.1 s.1 s.2
    have hY := lsum_nonneg (YU B A Z z n v ω) s.1 s.2
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at a1
    calc _ ≤ 2 * (2 * beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2 *
          (lsum v.2.1.1 s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2)) * dYU B A Z z n v s 1 ω :=
          mul_le_mul_of_nonneg_right a1 h0
      _ ≤ 2 * (2 * beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2 *
          (lsum v.2.1.1 s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2)) *
            (sV (KU B A Z z n v ω) (YU B A Z z n v ω) s.1 s.2 +
              Ebd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2) :=
          mul_le_mul_of_nonneg_left y1 (by positivity)
      _ = _ := by ring
  · filter_upwards [eventually_natCast_pos, H.nrho_le] with n hn hnr v ω
    have e := rho2_mul_n S hn v.1
    have h1 := hφ n v ω
    have h2 := hr n v ω
    have hs : √(nrho z im_m φ n v.1) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (hnr v.1)
    have hss : √(nrho z im_m φ n v.1) * √(nrho z im_m φ n v.1) = nrho z im_m φ n v.1 :=
      Real.mul_self_sqrt h2
    have hKn : √(K * n) = √K * √(n : ℝ) := Real.sqrt_mul hK _
    have hφ1 : 1 ≤ 1 + φ n v.1 := by linarith [S.phi_nonneg n v.1]
    rw [hKn]
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have hsK := Real.sqrt_nonneg K
    have hsr := Real.sqrt_nonneg (nrho z im_m φ n v.1)
    calc 4 * ((1 + φ n v.1) * (1 + φ n v.1)) * (4 * (√K * √(n : ℝ)) * ((1 + φ n v.1) *
          √(nrho z im_m φ n v.1) * √(nrho z im_m φ n v.1))) +
        4 * ((1 + φ n v.1) * ((1 + φ n v.1) * rho2 z im_m φ n v.1)) * (n * √(nrho z im_m φ n v.1))
        = 16 * √K * ((1 + φ n v.1) ^ 3 * √(n : ℝ) * (√(nrho z im_m φ n v.1) *
            √(nrho z im_m φ n v.1))) +
          4 * ((1 + φ n v.1) ^ 2 * (rho2 z im_m φ n v.1 * n) * √(nrho z im_m φ n v.1)) := by ring
      _ = 16 * √K * ((1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1) +
          4 * ((1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)) := by rw [hss, e]
      _ ≤ 16 * √K * ((1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1) +
          4 * ((1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1) := by
        have k1 : (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1) ≤
            (1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1 := by
          calc (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)
              ≤ (1 + φ n v.1) ^ 3 * nrho z im_m φ n v.1 * √(n : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hφ1 (by norm_num)) h2)
                  hs hsr (by positivity)
            _ = _ := by ring
        linarith
      _ = _ := by ring

/-- The sum of coefficient norms times second fluctuation-derivative norms
is dominated by `(1 + φ)⁴ √n nrho`. -/
theorem QAss.g2_U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ∑ s, dAU B A Z z n v s 0 ω * dYU B A Z z n v s 2 ω)
      (fun n v _ => (1 + φ n v.1) ^ 4 * √(n : ℝ) * nrho z im_m φ n v.1) := by
  have S := H.std
  have hK : 0 ≤ K := by linarith [S.one_le]
  have hφ : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ 1 + φ n v.1 := fun n v _ => by
    linarith [S.phi_nonneg n v.1]
  have hφu : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [S.phi_nonneg n u.1.1]
  have hr : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n v.1 := fun n v _ =>
    (S.nrho_pos n v.1).le
  have g1 := (SDom.mul (fun _ _ _ => lsum_nonneg _ _ _) hφu H.nlab_J H.lsum_Jy).det_mul
    (fun _ _ => 4) (fun _ _ => by norm_num)
  have w1 : SDom μ (U := Ux U p) (fun n v ω => ∑ s : Sx p n,
      sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 * lsum (KU B A Z z n v ω) s.1 s.2)
      (fun n v _ => 4 * √(K * n) * ((1 + φ n v.1) * √(nrho z im_m φ n v.1) *
        √(nrho z im_m φ n v.1))) := by
    refine ((SDom.mul (fun _ _ _ => Real.sqrt_nonneg _) (fun n v ω => mul_nonneg (hφ n v ω)
      (Real.sqrt_nonneg _)) H.sqrtEK H.sqrtEY).det_mul (fun n _ => 4 * √(K * n))
        (fun _ _ => by positivity)).mono_left fun n v ω => ?_
    rw [sum_sites_eq (fun μ i => sV v.2.1.1 (YU B A Z z n v ω) μ i * lsum (KU B A Z z n v ω) μ i)]
    refine (sum_sV_lsum v.2.1.2 le_rfl le_rfl (card_n_le S n) (card_p_le S n)).trans (le_of_eq ?_)
    ring
  have t1 := SDom.weighted_sum (St := Sx p) (V := Ux U p) 3 (card_sites S)
    (g := fun n (v : Ux U p n) (s : Sx p n) ω => 4 * (nlab (Jmat (B n) (A n) (z n v.1) (Z n ω))
      s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2))
    (w := fun n (v : Ux U p n) (s : Sx p n) ω => sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 *
      lsum (KU B A Z z n v ω) s.1 s.2)
    (d := fun n (v : Ux U p n) => 4 * ((1 + φ n v.1) * (1 + φ n v.1)))
    (fun _ _ _ _ => mul_nonneg (by unfold sV; positivity) (lsum_nonneg _ _ _))
    (fun n (v : Ux U p n) => by have := S.phi_nonneg n v.1; positivity) g1 w1
  have hw : SDom μ (U := Ux U p) (fun n v ω => ∑ s : Sx p n, sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2)
      (fun n v _ => n * √(nrho z im_m φ n v.1)) :=
    H.sum_omega.mono_left fun n v ω => sum_le_sum fun s _ => sV_le_lsum _ _ _ _
  have t2 := SDom.weighted_sum (St := Sx p) (V := Ux U p) 3 (card_sites S)
    (g := fun n (v : Ux U p n) (s : Sx p n) ω =>
      Rbd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2)
    (w := fun n (v : Ux U p n) (s : Sx p n) ω => sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2)
    (d := fun n (v : Ux U p n) => (1 + φ n v.1) ^ 2 * rho2 z im_m φ n v.1)
    (fun _ _ _ _ => by unfold sV; positivity)
    (fun n (v : Ux U p n) => by have := S.phi_nonneg n v.1; have := S.rho2_nonneg n v.1; positivity)
    H.Rbd_dom hw
  refine SDom.of_const_mul (16 * √K + 1) (fun n v ω => mul_nonneg (mul_nonneg
    (pow_nonneg (hφ n v ω) 4) (Real.sqrt_nonneg _)) (hr n v ω))
    (((t1.add t2).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have a0 := dAU_zero (B := B) (A := A) (Z := Z) (z := z) n v s ω
    have y2 := dYU_two S n v s ω
    have h0 : 0 ≤ dYU B A Z z n v s 2 ω := norm_nonneg _
    have hs : 0 ≤ sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 := by unfold sV; positivity
    calc _ ≤ sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 * dYU B A Z z n v s 2 ω :=
          mul_le_mul_of_nonneg_right a0 h0
      _ ≤ sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 * (2 * (lsum (KU B A Z z n v ω) s.1 s.2 *
          (2 * (nlab (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2 *
            lsum (YU B A Z z n v ω) s.1 s.2))) +
          Rbd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2) :=
          mul_le_mul_of_nonneg_left y2 hs
      _ = _ := by ring
  · filter_upwards [eventually_natCast_pos, H.nrho_le] with n hn hnr v ω
    have e := rho2_mul_n S hn v.1
    have h1 := hφ n v ω
    have h2 := hr n v ω
    have hs : √(nrho z im_m φ n v.1) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (hnr v.1)
    have hss : √(nrho z im_m φ n v.1) * √(nrho z im_m φ n v.1) = nrho z im_m φ n v.1 :=
      Real.mul_self_sqrt h2
    have hKn : √(K * n) = √K * √(n : ℝ) := Real.sqrt_mul hK _
    have hφ1 : 1 ≤ 1 + φ n v.1 := by linarith [S.phi_nonneg n v.1]
    rw [hKn]
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have hsK := Real.sqrt_nonneg K
    have hsr := Real.sqrt_nonneg (nrho z im_m φ n v.1)
    have k1 : (1 + φ n v.1) ^ 3 ≤ (1 + φ n v.1) ^ 4 := pow_le_pow_right₀ hφ1 (by norm_num)
    have k2 : (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1) ≤
        (1 + φ n v.1) ^ 4 * √(n : ℝ) * nrho z im_m φ n v.1 := by
      calc (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)
          ≤ (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 * √(n : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hφ1 (by norm_num)) h2)
              hs hsr (by positivity)
        _ = _ := by ring
    calc 4 * ((1 + φ n v.1) * (1 + φ n v.1)) * (4 * (√K * √(n : ℝ)) * ((1 + φ n v.1) *
          √(nrho z im_m φ n v.1) * √(nrho z im_m φ n v.1))) +
        (1 + φ n v.1) ^ 2 * rho2 z im_m φ n v.1 * (n * √(nrho z im_m φ n v.1))
        = 16 * √K * ((1 + φ n v.1) ^ 3 * √(n : ℝ) * (√(nrho z im_m φ n v.1) *
            √(nrho z im_m φ n v.1))) +
          (1 + φ n v.1) ^ 2 * (rho2 z im_m φ n v.1 * n) * √(nrho z im_m φ n v.1) := by ring
      _ = 16 * √K * ((1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1) +
          (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1) := by rw [hss, e]
      _ ≤ 16 * √K * ((1 + φ n v.1) ^ 4 * √(n : ℝ) * nrho z im_m φ n v.1) +
          (1 + φ n v.1) ^ 4 * √(n : ℝ) * nrho z im_m φ n v.1 := by
        have k3 : (1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1 ≤
            (1 + φ n v.1) ^ 4 * √(n : ℝ) * nrho z im_m φ n v.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hsn) h2
        nlinarith [mul_le_mul_of_nonneg_left k3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hsK)]
      _ = _ := by ring

/-- The anisotropic coefficient and fluctuation derivatives satisfy
the site bounds with the displayed comparison scales. -/
theorem QAss.siteBoundsU (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SiteBounds μ (dAU B A Z z) (dYU B A Z z) (fun n (v : Ux U p n) => φ n v.1)
      (fun n v => n * √(nrho z im_m φ n v.1)) (fun n v => (1 + φ n v.1) ^ 3)
      (fun n v => (1 + φ n v.1) * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1))
      (fun n v => (1 + φ n v.1) ^ 3 * √(n : ℝ) * nrho z im_m φ n v.1)
      (fun n v => (1 + φ n v.1) ^ 4 * √(n : ℝ) * nrho z im_m φ n v.1) where
  φ_nonneg n v := H.std.phi_nonneg n v.1
  α_nonneg n v := by positivity
  β_nonneg n v := pow_nonneg (by linarith [H.std.phi_nonneg n v.1]) 3
  sumA r := H.sumA_U r
  supY l hl := (H.Upsilon_derivative l).mono_right fun n u ω => le_of_eq (by
    rw [← pow_add]; congr 1; omega)
  g0 := H.g0_U
  g1 := H.g1_U
  g2 := H.g2_U

end Fam

end AnisotropicLocalLaws
