import AnisotropicLocalLaws.Fluctuation.AnisotropicCounting

/-! # Block sums for first-order fluctuations

`S2` and `S1` define bilinear sums over the two blocks.
`sum_dpair_dpair` separates a sum over matrix-entry sites into products of block sums.
`first_order_le` bounds the resulting first-order expression using these products.
The remaining identities express block sums and conjugates through matrix operations.
-/

open Finset
open scoped Matrix BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- Sums over one block. -/
def S2 (f g : Idx p n → ℂ) : ℂ := ∑ μ : n, f (lab2 μ) * g (lab2 μ)
def S1 (f g : Idx p n → ℂ) : ℂ := ∑ i : p, f (lab1 i) * g (lab1 i)

omit [DecidableEq p] in
theorem dot_P2 (u v : Idx p n → ℂ) :
    u ⬝ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ v) = ∑ μ : n, u (lab2 μ) * v (lab2 μ) := by
  simp [P2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

omit [DecidableEq n] in
theorem dot_P1 (u v : Idx p n → ℂ) :
    u ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ v) = ∑ i : p, u (lab1 i) * v (lab1 i) := by
  simp [P1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

omit [DecidableEq p] in
theorem S2_eq (f g : Idx p n → ℂ) : S2 f g = g ⬝ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ f) := by
  rw [dot_P2, S2]; exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
theorem S1_eq (f g : Idx p n → ℂ) : S1 f g = g ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ f) := by
  rw [dot_P1, S1]; exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq p] in
theorem mulVec_P2 (G : Matrix (Idx p n) (Idx p n) ℂ) (x : Idx p n → ℂ) (a : Idx p n) :
    (G *ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x)) a = ∑ μ : n, G a (lab2 μ) * x (lab2 μ) :=
  dot_P2 (fun b => G a b) x

omit [DecidableEq n] in
theorem mulVec_P1 (G : Matrix (Idx p n) (Idx p n) ℂ) (x : Idx p n → ℂ) (a : Idx p n) :
    (G *ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x)) a = ∑ i : p, G a (lab1 i) * x (lab1 i) :=
  dot_P1 (fun b => G a b) x

omit [DecidableEq p] [DecidableEq n] in
/-- Two forms `u ⬝ D w` summed over the sites. -/
theorem sum_dpair_dpair (x Y u w : Idx p n → ℂ) :
    ∑ μ : n, ∑ i : p, dpair x Y μ i * dpair u w μ i =
      S2 x u * S1 Y w + S2 x w * S1 Y u + S2 Y w * S1 x u + S2 Y u * S1 x w := by
  simp only [S2, S1, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun i _ => ?_
  unfold dpair
  ring

/-- A form `x ⬝ D Y` against `Tr(G D)`, for symmetric `G`. -/
theorem sum_dpair_G (x Y : Idx p n → ℂ) (G : Matrix (Idx p n) (Idx p n) ℂ) (hG : Gᵀ = G) :
    ∑ μ : n, ∑ i : p, dpair x Y μ i * (G (lab1 i) (lab2 μ) + G (lab2 μ) (lab1 i)) =
      2 * (S1 Y (G *ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x)) +
        S2 Y (G *ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x))) := by
  have hs : ∀ (μ : n) (i : p), G (lab2 μ) (lab1 i) = G (lab1 i) (lab2 μ) := fun μ i => by
    rw [← Matrix.transpose_apply G (lab1 i) (lab2 μ), hG]
  simp only [S1, S2, mulVec_P2, mulVec_P1, mul_sum]
  rw [sum_comm (f := fun (i : p) (μ : n) => Y (lab1 i) * (G (lab1 i) (lab2 μ) * x (lab2 μ)))]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun i _ => ?_
  unfold dpair
  rw [hs μ i]
  ring

omit [DecidableEq p] [DecidableEq n] in
theorem norm_S1_le (f g : Idx p n → ℂ) : ‖S1 f g‖ ≤ √(vectorEnergy f) * √(vectorEnergy g) := by
  unfold S1
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact cs2 _ _ (energy_parts f).2 (energy_parts g).2

omit [DecidableEq p] [DecidableEq n] in
theorem norm_S2_le (f g : Idx p n → ℂ) : ‖S2 f g‖ ≤ √(vectorEnergy f) * √(vectorEnergy g) := by
  unfold S2
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact cs2 _ _ (energy_parts f).1 (energy_parts g).1

/-- **The deterministic bound of the first-order term.** -/
theorem first_order_le (x Y k Y' a₁ c₂ a₂ c₁ : Idx p n → ℂ) (G₁ G₂ : Matrix (Idx p n) (Idx p n) ℂ)
    (hG₁ : G₁ᵀ = G₁) (hG₂ : G₂ᵀ = G₂) (e α₁ α₂ : ℂ) :
    ‖∑ μ : n, ∑ i : p, dpair x Y μ i * (dpair k Y' μ i - e *
      ((G₂ (lab1 i) (lab2 μ) + G₂ (lab2 μ) (lab1 i)) * α₁ +
        (G₁ (lab1 i) (lab2 μ) + G₁ (lab2 μ) (lab1 i)) * α₂ +
        dpair a₁ c₂ μ i + dpair a₂ c₁ μ i))‖ ≤
      (‖S2 x k‖ * ‖S1 Y Y'‖ + ‖S2 x Y'‖ * ‖S1 Y k‖ + ‖S2 Y Y'‖ * ‖S1 x k‖ +
        ‖S2 Y k‖ * ‖S1 x Y'‖) +
      ‖e‖ * (2 * ‖α₁‖ * (‖S1 Y (G₂ *ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x))‖ +
          ‖S2 Y (G₂ *ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x))‖) +
        2 * ‖α₂‖ * (‖S1 Y (G₁ *ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x))‖ +
          ‖S2 Y (G₁ *ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ x))‖) +
        (‖S2 x a₁‖ * ‖S1 Y c₂‖ + ‖S2 x c₂‖ * ‖S1 Y a₁‖ + ‖S2 Y c₂‖ * ‖S1 x a₁‖ +
          ‖S2 Y a₁‖ * ‖S1 x c₂‖) +
        (‖S2 x a₂‖ * ‖S1 Y c₁‖ + ‖S2 x c₁‖ * ‖S1 Y a₂‖ + ‖S2 Y c₁‖ * ‖S1 x a₂‖ +
          ‖S2 Y a₂‖ * ‖S1 x c₁‖)) := by
  have e1 : ∑ μ : n, ∑ i : p, dpair x Y μ i * (dpair k Y' μ i - e *
      ((G₂ (lab1 i) (lab2 μ) + G₂ (lab2 μ) (lab1 i)) * α₁ +
        (G₁ (lab1 i) (lab2 μ) + G₁ (lab2 μ) (lab1 i)) * α₂ +
        dpair a₁ c₂ μ i + dpair a₂ c₁ μ i)) =
      (∑ μ : n, ∑ i : p, dpair x Y μ i * dpair k Y' μ i) - e *
        (α₁ * ∑ μ : n, ∑ i : p, dpair x Y μ i * (G₂ (lab1 i) (lab2 μ) + G₂ (lab2 μ) (lab1 i)) +
          α₂ * ∑ μ : n, ∑ i : p, dpair x Y μ i * (G₁ (lab1 i) (lab2 μ) + G₁ (lab2 μ) (lab1 i)) +
          ∑ μ : n, ∑ i : p, dpair x Y μ i * dpair a₁ c₂ μ i +
          ∑ μ : n, ∑ i : p, dpair x Y μ i * dpair a₂ c₁ μ i) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun μ _ => sum_congr rfl fun i _ => ?_
    ring
  rw [e1, sum_dpair_dpair, sum_dpair_G x Y G₂ hG₂, sum_dpair_G x Y G₁ hG₁, sum_dpair_dpair,
    sum_dpair_dpair]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> rw [norm_mul]
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have q1 : ∀ (α : ℂ) (u v : ℂ), ‖α * (2 * (u + v))‖ ≤ 2 * ‖α‖ * (‖u‖ + ‖v‖) := fun α u v => by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
      nlinarith [norm_add_le u v, norm_nonneg α]
    have q2 : ∀ (a b c d : ℂ), ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) le_rfl)) le_rfl)
    refine (q2 _ _ _ _).trans (add_le_add (add_le_add (add_le_add (q1 _ _ _) (q1 _ _ _))
      ((q2 _ _ _ _).trans (le_of_eq ?_))) ((q2 _ _ _ _).trans (le_of_eq ?_)))
    · simp only [norm_mul]
    · simp only [norm_mul]

/-! ### The bound through entries and energies -/

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
theorem S2_star (f g : Idx p n → ℂ) : S2 f (star g) = star (S2 (star f) g) := by
  simp only [S2, star_sum, star_mul', Pi.star_apply, star_star]

omit [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem S1_star (f g : Idx p n → ℂ) : S1 f (star g) = star (S1 (star f) g) := by
  simp only [S1, star_sum, star_mul', Pi.star_apply, star_star]

omit [DecidableEq p] in
theorem S2_row (xs x : Idx p n → ℂ) (M : Matrix (Idx p n) (Idx p n) ℂ) :
    S2 xs (x ᵥ* M) = x ⬝ᵥ (M *ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ xs)) := by
  rw [S2_eq]; exact (Matrix.dotProduct_mulVec _ _ _).symm

omit [DecidableEq n] in
theorem S1_row (xs x : Idx p n → ℂ) (M : Matrix (Idx p n) (Idx p n) ℂ) :
    S1 xs (x ᵥ* M) = x ⬝ᵥ (M *ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ xs)) := by
  rw [S1_eq]; exact (Matrix.dotProduct_mulVec _ _ _).symm

omit [DecidableEq p] in
theorem S2_col (xs u : Idx p n → ℂ) : S2 xs u = xs ⬝ᵥ ((P2 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ u) := by
  rw [dot_P2]; rfl

omit [DecidableEq n] in
theorem S1_col (xs u : Idx p n → ℂ) : S1 xs u = xs ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ u) := by
  rw [dot_P1]; rfl

omit [DecidableEq p] [DecidableEq n] in
theorem energy_star' (v : Idx p n → ℂ) : vectorEnergy (star v) = vectorEnergy v := by
  simp [vectorEnergy]

omit [DecidableEq p] [DecidableEq n] in
theorem map_conj_mulVec (M : Matrix (Idx p n) (Idx p n) ℂ) (v : Idx p n → ℂ) :
    M.map (starRingEnd ℂ) *ᵥ v = star (M *ᵥ star v) := by
  ext a
  simp [Matrix.mulVec, dotProduct, mul_comm]

variable (J K : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (e : ℂ)

/-- The summand of the first-order term: `∂Υ°` through `xK`, `Jy` and `𝓔`. -/
noncomputable def foTerm (μ : n) (i : p) : ℂ :=
  dpair (x ᵥ* K) (J *ᵥ y) μ i - e *
    (((J * P2 * J : Matrix (Idx p n) (Idx p n) ℂ) (lab1 i) (lab2 μ) +
        (J * P2 * J : Matrix (Idx p n) (Idx p n) ℂ) (lab2 μ) (lab1 i)) * (x ⬝ᵥ ((P1 * J) *ᵥ y)) +
      ((J * P1 * J : Matrix (Idx p n) (Idx p n) ℂ) (lab1 i) (lab2 μ) +
        (J * P1 * J : Matrix (Idx p n) (Idx p n) ℂ) (lab2 μ) (lab1 i)) * (x ⬝ᵥ ((P2 * J) *ᵥ y)) +
      dpair (x ᵥ* (P1 * J)) ((J * P2 * J) *ᵥ y) μ i + dpair (x ᵥ* (P2 * J)) ((J * P1 * J) *ᵥ y) μ i)

omit [DecidableEq p] [DecidableEq n] in
theorem symm_JPJ (hJ : Jᵀ = J) (P : Matrix (Idx p n) (Idx p n) ℂ) (hP : Pᵀ = P) :
    (J * P * J)ᵀ = J * P * J := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ, hP, Matrix.mul_assoc]

omit [Fintype p] [Fintype n] [DecidableEq n] in
theorem P1_symm : (P1 : Matrix (Idx p n) (Idx p n) ℂ)ᵀ = P1 := by
  simp [P1, Matrix.fromBlocks_transpose]

omit [Fintype p] [Fintype n] [DecidableEq p] in
theorem P2_symm : (P2 : Matrix (Idx p n) (Idx p n) ℂ)ᵀ = P2 := by
  simp [P2, Matrix.fromBlocks_transpose]

omit [Fintype p] [Fintype n] [DecidableEq n] in
theorem P1_map_conj : (P1 : Matrix (Idx p n) (Idx p n) ℂ).map (starRingEnd ℂ) = P1 := by
  simp only [P1, Matrix.fromBlocks_map, Matrix.map_one _ (map_zero (starRingEnd ℂ))
    (map_one (starRingEnd ℂ)), Matrix.map_zero _ (map_zero (starRingEnd ℂ))]

omit [Fintype p] [Fintype n] [DecidableEq p] in
theorem P2_map_conj : (P2 : Matrix (Idx p n) (Idx p n) ℂ).map (starRingEnd ℂ) = P2 := by
  simp only [P2, Matrix.fromBlocks_map, Matrix.map_one _ (map_zero (starRingEnd ℂ))
    (map_one (starRingEnd ℂ)), Matrix.map_zero _ (map_zero (starRingEnd ℂ))]

omit [DecidableEq p] [DecidableEq n] in
theorem JPJ_map_conj (P : Matrix (Idx p n) (Idx p n) ℂ) (hP : P.map (starRingEnd ℂ) = P) :
    (J * P * J).map (starRingEnd ℂ) =
      J.map (starRingEnd ℂ) * P * J.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, Matrix.map_mul, hP]

/-- The complex conjugate of the summand. -/
theorem foTerm_conj (μ : n) (i : p) : starRingEnd ℂ (foTerm J K x y e μ i) =
    dpair (star (x ᵥ* K)) (star (J *ᵥ y)) μ i - starRingEnd ℂ e *
      (((J.map (starRingEnd ℂ) * P2 * J.map (starRingEnd ℂ) : Matrix (Idx p n) (Idx p n) ℂ)
            (lab1 i) (lab2 μ) +
          (J.map (starRingEnd ℂ) * P2 * J.map (starRingEnd ℂ) : Matrix (Idx p n) (Idx p n) ℂ)
            (lab2 μ) (lab1 i)) * starRingEnd ℂ (x ⬝ᵥ ((P1 * J) *ᵥ y)) +
        ((J.map (starRingEnd ℂ) * P1 * J.map (starRingEnd ℂ) : Matrix (Idx p n) (Idx p n) ℂ)
            (lab1 i) (lab2 μ) +
          (J.map (starRingEnd ℂ) * P1 * J.map (starRingEnd ℂ) : Matrix (Idx p n) (Idx p n) ℂ)
            (lab2 μ) (lab1 i)) * starRingEnd ℂ (x ⬝ᵥ ((P2 * J) *ᵥ y)) +
        dpair (star (x ᵥ* (P1 * J))) (star ((J * P2 * J) *ᵥ y)) μ i +
        dpair (star (x ᵥ* (P2 * J))) (star ((J * P1 * J) *ᵥ y)) μ i) := by
  rw [← JPJ_map_conj J P2 P2_map_conj, ← JPJ_map_conj J P1 P1_map_conj]
  simp only [foTerm, dpair, map_sub, map_mul, map_add, Matrix.map_apply, Pi.star_apply]
  rfl

end Det

end AnisotropicLocalLaws
