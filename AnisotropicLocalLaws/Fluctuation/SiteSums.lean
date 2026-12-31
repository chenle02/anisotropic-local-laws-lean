import AnisotropicLocalLaws.Fluctuation.LinearBound

/-! # Deterministic site sums and derivative bounds

`sigV` collects outer-coordinate factors retained by derivatives of a resolvent product.
`sum_sigV` and `sum_sV_nuV` bound site sums through vector energies and block dimensions.
`s_deriv_bound` controls all entry derivatives of the coefficient `x J F D J y`.
The remaining word estimates retain its outer-vector factors.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Sums over `μ` and `i` -/

section Sums
variable {α β : Type*} [Fintype α] [Fintype β]

theorem sum_le_sqrt_card (g : α → ℝ) {E M : ℝ} (hE : ∑ a, g a ^ 2 ≤ E)
    (hM : (Fintype.card α : ℝ) ≤ M) : ∑ a, g a ≤ √(M * E) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := g)
  rw [Finset.card_univ] at h
  refine h.trans (mul_le_mul hM hE (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
  exact (Nat.cast_nonneg _).trans hM

theorem sum_mul_le_energy (f h : α → ℝ) {E : ℝ} (hf : ∑ a, f a ^ 2 ≤ E) (hh : ∑ a, h a ^ 2 ≤ E) :
    ∑ a, f a * h a ≤ E := by
  have h1 : ∑ a, f a * h a ≤ ∑ a, (f a ^ 2 + h a ^ 2) / 2 :=
    Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (f a - h a)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h1
  linarith

/-- Three Ward factors carrying both labels. -/
theorem three_factor (f h : α → ℝ) (g : β → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hh0 : ∀ a, 0 ≤ h a)
    (hg0 : ∀ b, 0 ≤ g b) {E M : ℝ} (hf : ∑ a, f a ^ 2 ≤ E) (hh : ∑ a, h a ^ 2 ≤ E)
    (hg : ∑ b, g b ^ 2 ≤ E) (hM : (Fintype.card β : ℝ) ≤ M) :
    ∑ a, ∑ b, f a * g b * h a ≤ E * √(M * E) := by
  have e : ∑ a, ∑ b, f a * g b * h a = (∑ a, f a * h a) * ∑ b, g b := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  exact mul_le_mul (sum_mul_le_energy f h hf hh) (sum_le_sqrt_card g hg hM)
    (Finset.sum_nonneg fun b _ => hg0 b)
    ((Finset.sum_nonneg fun a _ => mul_nonneg (hf0 a) (hh0 a)).trans (sum_mul_le_energy f h hf hh))

end Sums

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `|(J x)_μ| + |(J x)_i| + |(J y)_μ| + |(J y)_i|`; this is `ν_{μi}`. -/
noncomputable def nuV (X Y : Idx p n → ℂ) (μ : n) (i : p) : ℝ :=
  ‖X (lab2 μ)‖ + ‖X (lab1 i)‖ + (‖Y (lab2 μ)‖ + ‖Y (lab1 i)‖)

/-- `|(JF)_{xμ} J_{iy}| + |(JF)_{xi} J_{μy}|`, a bound for `|s_{μi}|`. -/
noncomputable def sV (XF Y : Idx p n → ℂ) (μ : n) (i : p) : ℝ :=
  ‖XF (lab2 μ)‖ * ‖Y (lab1 i)‖ + ‖XF (lab1 i)‖ * ‖Y (lab2 μ)‖

/-- The sum of the products of the two-site norms of `XF` with `Y`
and of `X` with `Y`. -/
noncomputable def sigV (XF X Y : Idx p n → ℂ) (μ : n) (i : p) : ℝ :=
  (‖XF (lab2 μ)‖ + ‖XF (lab1 i)‖ + (‖X (lab2 μ)‖ + ‖X (lab1 i)‖)) *
    (‖Y (lab2 μ)‖ + ‖Y (lab1 i)‖)

omit [DecidableEq p] [DecidableEq n] in
theorem energy_parts (v : Idx p n → ℂ) :
    ∑ μ : n, ‖v (lab2 μ)‖ ^ 2 ≤ vectorEnergy v ∧ ∑ i : p, ‖v (lab1 i)‖ ^ 2 ≤ vectorEnergy v := by
  have h : vectorEnergy v = ∑ i : p, ‖v (lab1 i)‖ ^ 2 + (∑ μ : n, ‖v (lab2 μ)‖ ^ 2 +
      ∑ μ : n, ‖v (Sum.inr (Sum.inr μ))‖ ^ 2) := by
    simp [vectorEnergy, Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ i : p, ‖v (lab1 i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ μ : n, ‖v (lab2 μ)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ μ : n, ‖v (Sum.inr (Sum.inr μ))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith

variable {XF X Y : Idx p n → ℂ} {E M : ℝ}

omit [DecidableEq p] [DecidableEq n] in
/-- `∑ σ ≤ 6 M E`. -/
theorem sum_sigV (hF : vectorEnergy XF ≤ E) (hX : vectorEnergy X ≤ E) (hY : vectorEnergy Y ≤ E)
    (hn : (Fintype.card n : ℝ) ≤ M) (hp : (Fintype.card p : ℝ) ≤ M) :
    ∑ μ : n, ∑ i : p, sigV XF X Y μ i ≤ 6 * (M * E) := by
  have hE : 0 ≤ E := (vectorEnergy_nonneg _).trans hF
  have hpt : ∀ (μ : n) (i : p), sigV XF X Y μ i ≤
      (2 * ‖XF (lab2 μ)‖ ^ 2 + 2 * ‖X (lab2 μ)‖ ^ 2 + ‖Y (lab2 μ)‖ ^ 2) +
      (2 * ‖XF (lab1 i)‖ ^ 2 + 2 * ‖X (lab1 i)‖ ^ 2 + ‖Y (lab1 i)‖ ^ 2) := by
    intro μ i
    unfold sigV
    generalize ‖XF (lab2 μ)‖ = a
    generalize ‖XF (lab1 i)‖ = b
    generalize ‖X (lab2 μ)‖ = c
    generalize ‖X (lab1 i)‖ = d
    generalize ‖Y (lab2 μ)‖ = e
    generalize ‖Y (lab1 i)‖ = f
    nlinarith [sq_nonneg (a + b + c + d - (e + f)), sq_nonneg (a - b), sq_nonneg (a - c),
      sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d), sq_nonneg (e - f)]
  refine (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun i _ => hpt μ i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  obtain ⟨f1, f2⟩ := energy_parts XF
  obtain ⟨x1, x2⟩ := energy_parts X
  obtain ⟨y1, y2⟩ := energy_parts Y
  have half : ∀ {c a : ℝ}, 0 ≤ c → c ≤ M → a ≤ E → c * a ≤ M * E := fun hc hcM ha =>
    (mul_le_mul_of_nonneg_left ha hc).trans (mul_le_mul_of_nonneg_right hcM hE)
  have hp0 : (0 : ℝ) ≤ Fintype.card p := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  -- the two halves of each energy add up to one energy
  have both : ∀ v : Idx p n → ℂ, vectorEnergy v ≤ E →
      (Fintype.card p : ℝ) * ∑ μ : n, ‖v (lab2 μ)‖ ^ 2 +
        (Fintype.card n : ℝ) * ∑ i : p, ‖v (lab1 i)‖ ^ 2 ≤ M * E := by
    intro v hv
    have hs : ∑ μ : n, ‖v (lab2 μ)‖ ^ 2 + ∑ i : p, ‖v (lab1 i)‖ ^ 2 ≤ E := by
      refine le_trans ?_ hv
      have h3 : 0 ≤ ∑ μ : n, ‖v (Sum.inr (Sum.inr μ))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h : vectorEnergy v = ∑ i : p, ‖v (lab1 i)‖ ^ 2 + (∑ μ : n, ‖v (lab2 μ)‖ ^ 2 +
          ∑ μ : n, ‖v (Sum.inr (Sum.inr μ))‖ ^ 2) := by
        simp [vectorEnergy, Fintype.sum_sum_type]
      linarith
    have h1 : 0 ≤ ∑ μ : n, ‖v (lab2 μ)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : p, ‖v (lab1 i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM0 : 0 ≤ M := hn0.trans hn
    calc _ ≤ M * ∑ μ : n, ‖v (lab2 μ)‖ ^ 2 + M * ∑ i : p, ‖v (lab1 i)‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hp h1) (mul_le_mul_of_nonneg_right hn h2)
      _ = M * (∑ μ : n, ‖v (lab2 μ)‖ ^ 2 + ∑ i : p, ‖v (lab1 i)‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hM0
  have b1 := both XF hF
  have b2 := both X hX
  have b3 := both Y hY
  have hME : 0 ≤ M * E := mul_nonneg (hn0.trans hn) hE
  nlinarith

omit [DecidableEq p] [DecidableEq n] in
/-- Under the stated energy and dimension bounds, the site sum of `sV * nuV`
is at most `8 E √(M E)`. -/
theorem sum_sV_nuV (hF : vectorEnergy XF ≤ E) (hX : vectorEnergy X ≤ E) (hY : vectorEnergy Y ≤ E)
    (hn : (Fintype.card n : ℝ) ≤ M) (hp : (Fintype.card p : ℝ) ≤ M) :
    ∑ μ : n, ∑ i : p, sV XF Y μ i * nuV X Y μ i ≤ 8 * (E * √(M * E)) := by
  obtain ⟨f1, f2⟩ := energy_parts XF
  obtain ⟨x1, x2⟩ := energy_parts X
  obtain ⟨y1, y2⟩ := energy_parts Y
  have f1 := f1.trans hF
  have f2 := f2.trans hF
  have x1 := x1.trans hX
  have x2 := x2.trans hX
  have y1 := y1.trans hY
  have y2 := y2.trans hY
  -- the factor with a repeated label is `μ` in the first four sums and `i` in the last four
  have a1 := three_factor (fun μ : n => ‖XF (lab2 μ)‖) (fun μ => ‖X (lab2 μ)‖)
    (fun i : p => ‖Y (lab1 i)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) f1 x1 y2 hp
  have a2 := three_factor (fun μ : n => ‖XF (lab2 μ)‖) (fun μ => ‖Y (lab2 μ)‖)
    (fun i : p => ‖Y (lab1 i)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) f1 y1 y2 hp
  have a3 := three_factor (fun μ : n => ‖Y (lab2 μ)‖) (fun μ => ‖X (lab2 μ)‖)
    (fun i : p => ‖XF (lab1 i)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) y1 x1 f2 hp
  have a4 := three_factor (fun μ : n => ‖Y (lab2 μ)‖) (fun μ => ‖Y (lab2 μ)‖)
    (fun i : p => ‖XF (lab1 i)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) y1 y1 f2 hp
  have a5 := three_factor (fun i : p => ‖Y (lab1 i)‖) (fun i => ‖X (lab1 i)‖)
    (fun μ : n => ‖XF (lab2 μ)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) y2 x2 f1 hn
  have a6 := three_factor (fun i : p => ‖Y (lab1 i)‖) (fun i => ‖Y (lab1 i)‖)
    (fun μ : n => ‖XF (lab2 μ)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) y2 y2 f1 hn
  have a7 := three_factor (fun i : p => ‖XF (lab1 i)‖) (fun i => ‖X (lab1 i)‖)
    (fun μ : n => ‖Y (lab2 μ)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) f2 x2 y1 hn
  have a8 := three_factor (fun i : p => ‖XF (lab1 i)‖) (fun i => ‖Y (lab1 i)‖)
    (fun μ : n => ‖Y (lab2 μ)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) f2 y2 y1 hn
  rw [Finset.sum_comm] at a5 a6 a7 a8
  have e : ∑ μ : n, ∑ i : p, sV XF Y μ i * nuV X Y μ i =
      (∑ μ : n, ∑ i : p, ‖XF (lab2 μ)‖ * ‖Y (lab1 i)‖ * ‖X (lab2 μ)‖) +
      (∑ μ : n, ∑ i : p, ‖XF (lab2 μ)‖ * ‖Y (lab1 i)‖ * ‖Y (lab2 μ)‖) +
      (∑ μ : n, ∑ i : p, ‖Y (lab2 μ)‖ * ‖XF (lab1 i)‖ * ‖X (lab2 μ)‖) +
      (∑ μ : n, ∑ i : p, ‖Y (lab2 μ)‖ * ‖XF (lab1 i)‖ * ‖Y (lab2 μ)‖) +
      (∑ μ : n, ∑ i : p, ‖Y (lab1 i)‖ * ‖XF (lab2 μ)‖ * ‖X (lab1 i)‖) +
      (∑ μ : n, ∑ i : p, ‖Y (lab1 i)‖ * ‖XF (lab2 μ)‖ * ‖Y (lab1 i)‖) +
      (∑ μ : n, ∑ i : p, ‖XF (lab1 i)‖ * ‖Y (lab2 μ)‖ * ‖X (lab1 i)‖) +
      (∑ μ : n, ∑ i : p, ‖XF (lab1 i)‖ * ‖Y (lab2 μ)‖ * ‖Y (lab1 i)‖) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => ?_
    unfold sV nuV
    ring
  rw [e]
  linarith

omit [DecidableEq p] [DecidableEq n] in
/-- `∑ |s|² ≤ 4 E²`. -/
theorem sum_sV_sq (hF : vectorEnergy XF ≤ E) (hY : vectorEnergy Y ≤ E) :
    ∑ μ : n, ∑ i : p, sV XF Y μ i ^ 2 ≤ 4 * E ^ 2 := by
  have hE : 0 ≤ E := (vectorEnergy_nonneg _).trans hF
  obtain ⟨f1, f2⟩ := energy_parts XF
  obtain ⟨y1, y2⟩ := energy_parts Y
  have hpt : ∀ (μ : n) (i : p), sV XF Y μ i ^ 2 ≤
      2 * (‖XF (lab2 μ)‖ ^ 2 * ‖Y (lab1 i)‖ ^ 2) + 2 * (‖Y (lab2 μ)‖ ^ 2 * ‖XF (lab1 i)‖ ^ 2) := by
    intro μ i
    unfold sV
    nlinarith [sq_nonneg (‖XF (lab2 μ)‖ * ‖Y (lab1 i)‖ - ‖XF (lab1 i)‖ * ‖Y (lab2 μ)‖)]
  refine (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun i _ => hpt μ i).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have h1 := mul_le_mul (f1.trans hF) (y2.trans hY) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE
  have h2 := mul_le_mul (y1.trans hY) (f2.trans hF) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE
  nlinarith

/-! ### Derivatives of `s` that keep the outer factors -/

variable {J F : Matrix (Idx p n) (Idx p n) ℂ} {x y : Idx p n → ℂ} {μ : n} {i : p} {b : ℝ}

/-- `(x J (DJ)^k F)_c` for `c ∈ {μ, i}`. -/
theorem word_left (hJ : Jᵀ = J)
    (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ Lab x y μ i c)‖ ≤ b)
    (hbF : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ (F *ᵥ Lab x y μ i c))‖ ≤ b) (k : ℕ) (c : Fin 4)
    (hc : c = 2 ∨ c = 3) :
    ‖x ⬝ᵥ ((J * (Dmat μ i * J) ^ k) *ᵥ (F *ᵥ Lab x y μ i c))‖ ≤ (2 * b) ^ k *
      (‖(x ᵥ* (J * F)) (lab2 μ)‖ + ‖(x ᵥ* (J * F)) (lab1 i)‖ +
        (‖(J *ᵥ x) (lab2 μ)‖ + ‖(J *ᵥ x) (lab1 i)‖)) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have n1 := norm_nonneg ((x ᵥ* (J * F)) (lab2 μ))
  have n2 := norm_nonneg ((x ᵥ* (J * F)) (lab1 i))
  have n3 := norm_nonneg ((J *ᵥ x) (lab2 μ))
  have n4 := norm_nonneg ((J *ᵥ x) (lab1 i))
  have hx : x ᵥ* J = J *ᵥ x := by rw [← Matrix.mulVec_transpose, hJ]
  rcases k with _ | k
  · rw [pow_zero, mul_one, pow_zero, one_mul, Matrix.mulVec_mulVec]
    rcases hc with rfl | rfl
    · have : x ⬝ᵥ ((J * F) *ᵥ Lab x y μ i 2) = (x ᵥ* (J * F)) (lab1 i) := by
        rw [entry_right]; rfl
      rw [this]; linarith
    · have : x ⬝ᵥ ((J * F) *ᵥ Lab x y μ i 3) = (x ᵥ* (J * F)) (lab2 μ) := by
        rw [entry_right]; rfl
      rw [this]; linarith
  · have e : J * (Dmat μ i * J) ^ (k + 1) = J * Dmat μ i * (J * (Dmat μ i * J) ^ k) := by
      rw [pow_succ']; simp only [mul_assoc]
    rw [e, form_D, hx, entry_left _ (F *ᵥ _), entry_left _ (F *ᵥ _)]
    have h2 := word_bound hb (F *ᵥ Lab x y μ i c) (fun a => hbF a c) k 2
    have h3 := word_bound hb (F *ᵥ Lab x y μ i c) (fun a => hbF a c) k 3
    have hP : 0 ≤ (2 * b) ^ k * b := by positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ ‖(J *ᵥ x) (lab2 μ)‖ * ((2 * b) ^ k * b) + ‖(J *ᵥ x) (lab1 i)‖ * ((2 * b) ^ k * b) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 n3) (mul_le_mul_of_nonneg_left h3 n4)
      _ ≤ (2 * ((2 * b) ^ k * b)) * (‖(x ᵥ* (J * F)) (lab2 μ)‖ + ‖(x ᵥ* (J * F)) (lab1 i)‖ +
            (‖(J *ᵥ x) (lab2 μ)‖ + ‖(J *ᵥ x) (lab1 i)‖)) := by nlinarith
      _ = _ := by rw [pow_succ]; ring

/-- `(J (DJ)^l y)_c` for `c ∈ {μ, i}`. -/
theorem word_right (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ Lab x y μ i c)‖ ≤ b) (l : ℕ) (c : Fin 4)
    (hc : c = 2 ∨ c = 3) :
    ‖Lab x y μ i c ⬝ᵥ ((J * (Dmat μ i * J) ^ l) *ᵥ y)‖ ≤
      (2 * b) ^ l * (‖(J *ᵥ y) (lab2 μ)‖ + ‖(J *ᵥ y) (lab1 i)‖) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have n1 := norm_nonneg ((J *ᵥ y) (lab2 μ))
  have n2 := norm_nonneg ((J *ᵥ y) (lab1 i))
  rcases l with _ | l
  · rw [pow_zero, mul_one, pow_zero, one_mul]
    rcases hc with rfl | rfl
    · have : Lab x y μ i 2 ⬝ᵥ (J *ᵥ y) = (J *ᵥ y) (lab1 i) := (entry_left J y (lab1 i)).symm
      rw [this]; linarith
    · have : Lab x y μ i 3 ⬝ᵥ (J *ᵥ y) = (J *ᵥ y) (lab2 μ) := (entry_left J y (lab2 μ)).symm
      rw [this]; linarith
  · have e : J * (Dmat μ i * J) ^ (l + 1) = J * (Dmat μ i * J) ^ l * Dmat μ i * J := by
      rw [pow_succ]; simp only [mul_assoc]
    rw [e, form_D, entry_right, entry_right]
    have h2 := word_bound hb (Lab x y μ i 2) (fun a => hb a 2) l c
    have h3 := word_bound hb (Lab x y μ i 3) (fun a => hb a 3) l c
    have hP : 0 ≤ (2 * b) ^ l * b := by positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ ((2 * b) ^ l * b) * ‖(J *ᵥ y) (lab1 i)‖ + ((2 * b) ^ l * b) * ‖(J *ᵥ y) (lab2 μ)‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h3 n2) (mul_le_mul_of_nonneg_right h2 n1)
      _ ≤ (2 * ((2 * b) ^ l * b)) * (‖(J *ᵥ y) (lab2 μ)‖ + ‖(J *ᵥ y) (lab1 i)‖) := by nlinarith
      _ = _ := by rw [pow_succ]; ring

/-- A two-sided word with `F D` in the middle keeps the outer factors. -/
theorem word_two_keep (hJ : Jᵀ = J)
    (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ Lab x y μ i c)‖ ≤ b)
    (hbF : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ (F *ᵥ Lab x y μ i c))‖ ≤ b) (k l : ℕ) :
    ‖x ⬝ᵥ (((J * (Dmat μ i * J) ^ k) * (F * Dmat μ i) * (J * (Dmat μ i * J) ^ l)) *ᵥ y)‖ ≤
      2 * ((2 * b) ^ (k + l) * sigV (x ᵥ* (J * F)) (J *ᵥ x) (J *ᵥ y) μ i) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have e : J * (Dmat μ i * J) ^ k * (F * Dmat μ i) * (J * (Dmat μ i * J) ^ l) =
      (J * (Dmat μ i * J) ^ k * F) * Dmat μ i * (J * (Dmat μ i * J) ^ l) := by
    simp only [mul_assoc]
  rw [e, form_D, entry_right, entry_right, entry_left _ y, entry_left _ y]
  have l2 := word_left hJ hb hbF k 2 (Or.inl rfl)
  have l3 := word_left hJ hb hbF k 3 (Or.inr rfl)
  rw [Matrix.mulVec_mulVec] at l2 l3
  have r2 := word_right hb l 2 (Or.inl rfl)
  have r3 := word_right hb l 3 (Or.inr rfl)
  unfold sigV
  set τx := ‖(x ᵥ* (J * F)) (lab2 μ)‖ + ‖(x ᵥ* (J * F)) (lab1 i)‖ +
    (‖(J *ᵥ x) (lab2 μ)‖ + ‖(J *ᵥ x) (lab1 i)‖)
  set τy := ‖(J *ᵥ y) (lab2 μ)‖ + ‖(J *ᵥ y) (lab1 i)‖
  have hτx : 0 ≤ τx := by positivity
  have hτy : 0 ≤ τy := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ ((2 * b) ^ k * τx) * ((2 * b) ^ l * τy) + ((2 * b) ^ k * τx) * ((2 * b) ^ l * τy) :=
        add_le_add (mul_le_mul l3 r2 (norm_nonneg _) (by positivity))
          (mul_le_mul l2 r3 (norm_nonneg _) (by positivity))
    _ = _ := by rw [pow_add]; ring

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- The derivatives of `u ⬝ J G J v`, from a bound on the words. -/
theorem form_two_deriv (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (u v : Idx p n → ℂ) (μ : n) (i : p) (G : Matrix (Idx p n) (Idx p n) ℂ) (r : ℕ) {W : ℝ}
    (hW : ∀ k ≤ r, ‖u ⬝ᵥ ((Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k * G *
      (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ (r - k))) *ᵥ v)‖ ≤ W) :
    ‖iteratedDeriv r (fun t => u ⬝ᵥ ((Jmat B A z (replaceRealEntry Z μ i t) * G *
      Jmat B A z (replaceRealEntry Z μ i t)) *ᵥ v)) (Z μ i)‖ ≤ (r + 1) * r.factorial * W := by
  have hg := J_contDiff hB hA hz Z μ i
  have hgG : ∀ k : ℕ, ContDiff ℝ k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G) :=
    fun k => (hg k).mul contDiff_const
  have hG : ∀ k : ℕ, iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G)
      (Z μ i) = ((-1 : ℝ) ^ k * (k.factorial : ℝ)) •
        (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k * G) := by
    intro k
    have hd : ∀ k t, DifferentiableAt ℝ (iteratedDeriv k
        (fun t => Jmat B A z (replaceRealEntry Z μ i t))) t := fun k t =>
      ((hg (k + 1)).differentiable_iteratedDeriv' k) t
    have h := congrFun (iteratedDeriv_continuousLinear_apply
      ((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ)).flip G) _ hd k) (Z μ i)
    refine h.trans ?_
    change iteratedDeriv k _ (Z μ i) * G = _
    rw [J_iteratedDeriv hB hA hz, Matrix.smul_mul]
  rw [form_iteratedDeriv (fun k => (hgG k).mul (hg k)),
    iteratedDeriv_fun_mul (hgG r).contDiffAt (hg r).contDiffAt, Matrix.sum_mulVec, dotProduct_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (r + 1), ‖u ⬝ᵥ
      (((r.choose k : Matrix (Idx p n) (Idx p n) ℂ) *
        iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G) (Z μ i) *
        iteratedDeriv (r - k) (fun t => Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i)) *ᵥ
          v)‖ ≤ r.factorial * W := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : ((r.choose k : Matrix (Idx p n) (Idx p n) ℂ) *
        iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G) (Z μ i) *
        iteratedDeriv (r - k) (fun t => Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i)) =
        ((r.choose k : ℝ) * (((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
          ((-1 : ℝ) ^ (r - k) * ((r - k).factorial : ℝ)))) •
        (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k * G *
          (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ (r - k))) := by
      have hc : (r.choose k : Matrix (Idx p n) (Idx p n) ℂ) = (r.choose k : ℝ) • 1 := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      rw [hG, J_iteratedDeriv hB hA hz, hc]
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
      congr 1
      ring
    rw [e, form_real_smul, norm_smul, norm_mul, norm_mul, norm_sign_factorial, norm_sign_factorial,
      Real.norm_natCast]
    have hf : (r.choose k : ℝ) * ((k.factorial : ℝ) * ((r - k).factorial : ℝ)) = r.factorial := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    rw [hf]
    exact mul_le_mul_of_nonneg_left (hW k hkr) (by positivity)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- The derivative of order `r` of `x J F D J y` has norm at most
`2 (r + 1) r! (2b)^r σ` under the stated bilinear entry bounds. -/
theorem s_deriv_bound (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i c)‖ ≤ b)
    (hbF : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ (F *ᵥ Lab x y μ i c))‖ ≤ b) (r : ℕ) :
    ‖iteratedDeriv r (fun t => x ⬝ᵥ ((Jmat B A z (replaceRealEntry Z μ i t) * (F * Dmat μ i) *
      Jmat B A z (replaceRealEntry Z μ i t)) *ᵥ y)) (Z μ i)‖ ≤
      (r + 1) * r.factorial * (2 * ((2 * b) ^ r *
        sigV (x ᵥ* (Jmat B A z Z * F)) (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i)) :=
  form_two_deriv hB hA hz Z x y μ i (F * Dmat μ i) r fun k hk => by
    have h := word_two_keep (J_symm hB hA hz Z) hb hbF k (r - k)
    rwa [Nat.add_sub_cancel' hk] at h

/-- `|s_{μi}| ≤ |(JF)_{xμ}J_{iy}| + |(JF)_{xi}J_{μy}|`. -/
theorem s_le_sV (J F : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    ‖x ⬝ᵥ ((J * (F * Dmat μ i) * J) *ᵥ y)‖ ≤ sV (x ᵥ* (J * F)) (J *ᵥ y) μ i := by
  rw [← mul_assoc J F, form_D]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact le_rfl

end Det

end AnisotropicLocalLaws
