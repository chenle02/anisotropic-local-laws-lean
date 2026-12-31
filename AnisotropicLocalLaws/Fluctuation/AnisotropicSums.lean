import AnisotropicLocalLaws.Fluctuation.StochasticSizes

/-! # Blockwise energy bounds for anisotropic site sums

`sumA_abs` bounds the sum of two site-coordinate sums by dimension and energy.
`sumB_abs` bounds the product of two cross-site pairings by the two random energies.
`sumC_abs` and `sumD_abs` bound mixed sums by square roots of dimensions and energies.
These inequalities allow different energy bounds for the deterministic and random vectors.
-/

open Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

section Abstract
variable {α β : Type*} [Fintype α] [Fintype β]

theorem cs2 {ι : Type*} [Fintype ι] (f g : ι → ℝ) {E F : ℝ} (hE : ∑ a, f a ^ 2 ≤ E)
    (hF : ∑ a, g a ^ 2 ≤ F) : ∑ a, f a * g a ≤ √E * √F :=
  (Real.sum_mul_le_sqrt_mul_sqrt _ f g).trans (mul_le_mul (Real.sqrt_le_sqrt hE)
    (Real.sqrt_le_sqrt hF) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem sum_sqrt_card {ι : Type*} [Fintype ι] (g : ι → ℝ) {E M : ℝ} (hE : ∑ a, g a ^ 2 ≤ E)
    (hM : (Fintype.card ι : ℝ) ≤ M) : ∑ a, g a ≤ √M * √E := by
  have h := cs2 (fun _ => (1 : ℝ)) g (E := M) (F := E) (by simpa using hM) hE
  simpa using h

theorem sum_four (F1 F2 F3 F4 : α → ℝ) (G1 G2 G3 G4 : β → ℝ) :
    ∑ μ, ∑ i, (F1 μ * G1 i + F2 μ * G2 i + F3 μ * G3 i + F4 μ * G4 i) =
      (∑ μ, F1 μ) * (∑ i, G1 i) + (∑ μ, F2 μ) * (∑ i, G2 i) + (∑ μ, F3 μ) * (∑ i, G3 i) +
        (∑ μ, F4 μ) * (∑ i, G4 i) := by
  simp only [Finset.sum_mul_sum, sum_add_distrib]

theorem sum_sq_eq {ι : Type*} [Fintype ι] (f : ι → ℝ) : ∑ a, f a * f a = ∑ a, f a ^ 2 :=
  sum_congr rfl fun _ _ => (sq _).symm

theorem sum_one_le {ι : Type*} [Fintype ι] {M : ℝ} (hM : (Fintype.card ι : ℝ) ≤ M) :
    ∑ _a : ι, (1 : ℝ) ≤ M := by simpa using hM

variable {a c k : α → ℝ} {b d l : β → ℝ} {E Ek M : ℝ}

/-- `∑ (|x_μ|+|x_i|)(|Y_μ|+|Y_i|) ≤ 4 M √E`. -/
theorem sumA_abs (ha : ∀ μ, 0 ≤ a μ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ μ, 0 ≤ c μ) (hd : ∀ i, 0 ≤ d i)
    (ea : ∑ μ, a μ ^ 2 ≤ 1) (eb : ∑ i, b i ^ 2 ≤ 1) (ec : ∑ μ, c μ ^ 2 ≤ E)
    (ed : ∑ i, d i ^ 2 ≤ E) (hα : (Fintype.card α : ℝ) ≤ M) (hβ : (Fintype.card β : ℝ) ≤ M) :
    ∑ μ, ∑ i, (a μ + b i) * (c μ + d i) ≤ 4 * (M * √E) := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hα
  have hE : 0 ≤ E := (sum_nonneg fun μ _ => sq_nonneg (c μ)).trans ec
  have e : ∑ μ, ∑ i, (a μ + b i) * (c μ + d i) = ∑ μ, ∑ i, ((a μ * c μ) * (1 : ℝ) +
      a μ * d i + c μ * b i + (1 : ℝ) * (b i * d i)) :=
    sum_congr rfl fun μ _ => sum_congr rfl fun i _ => by ring
  rw [e, sum_four]
  have s0 : 0 ≤ ∑ μ, a μ * c μ := sum_nonneg fun μ _ => mul_nonneg (ha μ) (hc μ)
  have s1 := cs2 a c ea ec
  have s2 := cs2 b d eb ed
  have s3 := sum_sqrt_card a ea hα
  have s4 := sum_sqrt_card d ed hβ
  have s5 := sum_sqrt_card c ec hα
  have s6 := sum_sqrt_card b eb hβ
  have o1 := sum_one_le (ι := β) hβ
  have o2 := sum_one_le (ι := α) hα
  have hMM : √M * √M = M := Real.mul_self_sqrt hM
  rw [Real.sqrt_one] at s1 s2 s3 s6
  have p1 : (∑ μ, a μ * c μ) * ∑ _i : β, (1 : ℝ) ≤ √E * M :=
    mul_le_mul (by linarith) o1 (by positivity) (by positivity)
  have p2 : (∑ μ, a μ) * ∑ i, d i ≤ √M * (√M * √E) :=
    mul_le_mul (by linarith) s4 (sum_nonneg fun i _ => hd i) (by positivity)
  have p3 : (∑ μ, c μ) * ∑ i, b i ≤ √M * √E * √M :=
    mul_le_mul s5 (by linarith) (sum_nonneg fun i _ => hb i) (by positivity)
  have p4 : (∑ _μ : α, (1 : ℝ)) * ∑ i, b i * d i ≤ M * √E :=
    mul_le_mul o2 (by linarith) (sum_nonneg fun i _ => mul_nonneg (hb i) (hd i)) hM
  have q2 : √M * (√M * √E) = M * √E := by rw [← mul_assoc, hMM]
  have q3 : √M * √E * √M = M * √E := by rw [mul_comm (√M) (√E), mul_assoc, hMM, mul_comm]
  nlinarith

/-- `γ₀`: `∑ (|x_μ||Y_i|+|x_i||Y_μ|)(|k_μ||Y_i|+|k_i||Y_μ|) ≤ 4 E √E_K`. -/
theorem sumB_abs (ha : ∀ μ, 0 ≤ a μ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ μ, 0 ≤ c μ) (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ μ, 0 ≤ k μ) (hl : ∀ i, 0 ≤ l i)
    (ea : ∑ μ, a μ ^ 2 ≤ 1) (eb : ∑ i, b i ^ 2 ≤ 1) (ec : ∑ μ, c μ ^ 2 ≤ E)
    (ed : ∑ i, d i ^ 2 ≤ E) (ek : ∑ μ, k μ ^ 2 ≤ Ek) (el : ∑ i, l i ^ 2 ≤ Ek) :
    ∑ μ, ∑ i, (a μ * d i + b i * c μ) * (k μ * d i + l i * c μ) ≤ 4 * (E * √Ek) := by
  have hE : 0 ≤ E := (sum_nonneg fun μ _ => sq_nonneg (c μ)).trans ec
  have e : ∑ μ, ∑ i, (a μ * d i + b i * c μ) * (k μ * d i + l i * c μ) =
      ∑ μ, ∑ i, ((a μ * k μ) * (d i * d i) + (a μ * c μ) * (d i * l i) +
        (c μ * k μ) * (b i * d i) + (c μ * c μ) * (b i * l i)) :=
    sum_congr rfl fun μ _ => sum_congr rfl fun i _ => by ring
  rw [e, sum_four, sum_sq_eq d, sum_sq_eq c]
  have s1 := cs2 a k ea ek
  have s2 := cs2 a c ea ec
  have s3 := cs2 d l ed el
  have s4 := cs2 c k ec ek
  have s5 := cs2 b d eb ed
  have s6 := cs2 b l eb el
  rw [Real.sqrt_one, one_mul] at s1 s2 s5 s6
  have hEE : √E * √E = E := Real.mul_self_sqrt hE
  have n1 : 0 ≤ ∑ μ, a μ * k μ := sum_nonneg fun μ _ => mul_nonneg (ha μ) (hk μ)
  have n2 : 0 ≤ ∑ μ, a μ * c μ := sum_nonneg fun μ _ => mul_nonneg (ha μ) (hc μ)
  have n3 : 0 ≤ ∑ μ, c μ * k μ := sum_nonneg fun μ _ => mul_nonneg (hc μ) (hk μ)
  have n4 : 0 ≤ ∑ μ, c μ ^ 2 := sum_nonneg fun μ _ => sq_nonneg _
  have p1 : (∑ μ, a μ * k μ) * ∑ i, d i ^ 2 ≤ √Ek * E :=
    mul_le_mul s1 ed (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have p2 : (∑ μ, a μ * c μ) * ∑ i, d i * l i ≤ √E * (√E * √Ek) :=
    mul_le_mul s2 s3 (sum_nonneg fun i _ => mul_nonneg (hd i) (hl i)) (by positivity)
  have p3 : (∑ μ, c μ * k μ) * ∑ i, b i * d i ≤ √E * √Ek * √E :=
    mul_le_mul s4 s5 (sum_nonneg fun i _ => mul_nonneg (hb i) (hd i)) (by positivity)
  have p4 : (∑ μ, c μ ^ 2) * ∑ i, b i * l i ≤ E * √Ek :=
    mul_le_mul ec s6 (sum_nonneg fun i _ => mul_nonneg (hb i) (hl i)) hE
  have q2 : √E * (√E * √Ek) = E * √Ek := by rw [← mul_assoc, hEE]
  have q3 : √E * √Ek * √E = E * √Ek := by rw [mul_comm (√E) (√Ek), mul_assoc, hEE, mul_comm]
  nlinarith

/-- `γ₁`: `∑ (|x_μ|+|x_i|)(|k_μ||Y_i|+|k_i||Y_μ|) ≤ 4 √M √E_K √E`. -/
theorem sumC_abs (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, 0 ≤ l i)
    (ea : ∑ μ, a μ ^ 2 ≤ 1) (eb : ∑ i, b i ^ 2 ≤ 1) (ec : ∑ μ, c μ ^ 2 ≤ E)
    (ed : ∑ i, d i ^ 2 ≤ E) (ek : ∑ μ, k μ ^ 2 ≤ Ek) (el : ∑ i, l i ^ 2 ≤ Ek)
    (hα : (Fintype.card α : ℝ) ≤ M) (hβ : (Fintype.card β : ℝ) ≤ M) :
    ∑ μ, ∑ i, (a μ + b i) * (k μ * d i + l i * c μ) ≤ 4 * (√M * √Ek * √E) := by
  have e : ∑ μ, ∑ i, (a μ + b i) * (k μ * d i + l i * c μ) =
      ∑ μ, ∑ i, ((a μ * k μ) * d i + (a μ * c μ) * l i + k μ * (b i * d i) + c μ * (b i * l i)) :=
    sum_congr rfl fun μ _ => sum_congr rfl fun i _ => by ring
  rw [e, sum_four]
  have s1 := cs2 a k ea ek
  have s2 := cs2 a c ea ec
  have s3 := cs2 b d eb ed
  have s4 := cs2 b l eb el
  have t1 := sum_sqrt_card d ed hβ
  have t2 := sum_sqrt_card l el hβ
  have t3 := sum_sqrt_card k ek hα
  have t4 := sum_sqrt_card c ec hα
  rw [Real.sqrt_one, one_mul] at s1 s2 s3 s4
  have p1 : (∑ μ, a μ * k μ) * ∑ i, d i ≤ √Ek * (√M * √E) :=
    mul_le_mul s1 t1 (sum_nonneg fun i _ => hd i) (by positivity)
  have p2 : (∑ μ, a μ * c μ) * ∑ i, l i ≤ √E * (√M * √Ek) :=
    mul_le_mul s2 t2 (sum_nonneg fun i _ => hl i) (by positivity)
  have p3 : (∑ μ, k μ) * ∑ i, b i * d i ≤ √M * √Ek * √E :=
    mul_le_mul t3 s3 (sum_nonneg fun i _ => mul_nonneg (hb i) (hd i)) (by positivity)
  have p4 : (∑ μ, c μ) * ∑ i, b i * l i ≤ √M * √E * √Ek :=
    mul_le_mul t4 s4 (sum_nonneg fun i _ => mul_nonneg (hb i) (hl i)) (by positivity)
  nlinarith

/-- `γ₂`: `∑ (|x_μ||Y_i|+|x_i||Y_μ|)(|k_μ|+|k_i|) ≤ 4 √M √E_K √E`. -/
theorem sumD_abs (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, 0 ≤ l i)
    (ea : ∑ μ, a μ ^ 2 ≤ 1) (eb : ∑ i, b i ^ 2 ≤ 1) (ec : ∑ μ, c μ ^ 2 ≤ E)
    (ed : ∑ i, d i ^ 2 ≤ E) (ek : ∑ μ, k μ ^ 2 ≤ Ek) (el : ∑ i, l i ^ 2 ≤ Ek)
    (hα : (Fintype.card α : ℝ) ≤ M) (hβ : (Fintype.card β : ℝ) ≤ M) :
    ∑ μ, ∑ i, (a μ * d i + b i * c μ) * (k μ + l i) ≤ 4 * (√M * √Ek * √E) := by
  have e : ∑ μ, ∑ i, (a μ * d i + b i * c μ) * (k μ + l i) =
      ∑ μ, ∑ i, ((a μ * k μ) * d i + a μ * (d i * l i) + (c μ * k μ) * b i + c μ * (b i * l i)) :=
    sum_congr rfl fun μ _ => sum_congr rfl fun i _ => by ring
  rw [e, sum_four]
  have s1 := cs2 a k ea ek
  have s2 := cs2 d l ed el
  have s3 := cs2 c k ec ek
  have s4 := cs2 b l eb el
  have t1 := sum_sqrt_card d ed hβ
  have t2 := sum_sqrt_card a ea hα
  have t3 := sum_sqrt_card b eb hβ
  have t4 := sum_sqrt_card c ec hα
  rw [Real.sqrt_one, one_mul] at s1 s4
  rw [Real.sqrt_one, mul_one] at t2 t3
  have p1 : (∑ μ, a μ * k μ) * ∑ i, d i ≤ √Ek * (√M * √E) :=
    mul_le_mul s1 t1 (sum_nonneg fun i _ => hd i) (by positivity)
  have p2 : (∑ μ, a μ) * ∑ i, d i * l i ≤ √M * (√E * √Ek) :=
    mul_le_mul t2 s2 (sum_nonneg fun i _ => mul_nonneg (hd i) (hl i)) (by positivity)
  have p3 : (∑ μ, c μ * k μ) * ∑ i, b i ≤ √E * √Ek * √M :=
    mul_le_mul s3 t3 (sum_nonneg fun i _ => hb i) (by positivity)
  have p4 : (∑ μ, c μ) * ∑ i, b i * l i ≤ √M * √E * √Ek :=
    mul_le_mul t4 s4 (sum_nonneg fun i _ => mul_nonneg (hb i) (hl i)) (by positivity)
  nlinarith

end Abstract

end AnisotropicLocalLaws
