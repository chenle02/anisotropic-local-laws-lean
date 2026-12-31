import AnisotropicLocalLaws.BoundedSupport.SelfImprovingDomain

/-! # Resolvent products, fluctuation estimates, and residuals

`product_bounds` bounds products of one, two, or three resolvents with deterministic factors.
`Model.side_conditions` derives the scale bounds from support, height, and comparison bounds.
`stochastic_estimate` gives weak operator and averaged fluctuation estimates on a domain.
`residual_bounds` controls the scalar residuals on events with bounded auxiliary resolvents.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-! ### Words with outer matrices -/

section Words
variable {ι : Type*} [Fintype ι]

/-- `x · (F M G) y = (Fᵀ x) · M (G y)`. -/
theorem dot_outer (F G M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    x ⬝ᵥ ((F * M * G) *ᵥ y) = (Fᵀ *ᵥ x) ⬝ᵥ (M *ᵥ (G *ᵥ y)) := by
  calc x ⬝ᵥ ((F * M * G) *ᵥ y) = x ⬝ᵥ (F *ᵥ (M *ᵥ (G *ᵥ y))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (Fᵀ *ᵥ x) ⬝ᵥ (M *ᵥ (G *ᵥ y)) := by
        rw [Matrix.mulVec_transpose]; exact Matrix.dotProduct_mulVec _ _ _

theorem dot_two (F₁ F₂ F₃ J₁ J₂ : Matrix ι ι ℂ) (x y : ι → ℂ) :
    x ⬝ᵥ ((F₁ * J₁ * F₂ * J₂ * F₃) *ᵥ y) = (F₁ᵀ *ᵥ x) ⬝ᵥ ((J₁ * F₂ * J₂) *ᵥ (F₃ *ᵥ y)) := by
  have e : F₁ * J₁ * F₂ * J₂ * F₃ = F₁ * (J₁ * F₂ * J₂) * F₃ := by simp only [Matrix.mul_assoc]
  rw [e, dot_outer]

theorem dot_three (F₁ F₂ F₃ F₄ J₁ J₂ J₃ : Matrix ι ι ℂ) (x y : ι → ℂ) :
    x ⬝ᵥ ((F₁ * J₁ * F₂ * J₂ * F₃ * J₃ * F₄) *ᵥ y) =
      (F₁ᵀ *ᵥ x) ⬝ᵥ ((J₁ * F₂ * J₂ * F₃ * J₃) *ᵥ (F₄ *ᵥ y)) := by
  have e : F₁ * J₁ * F₂ * J₂ * F₃ * J₃ * F₄ = F₁ * (J₁ * F₂ * J₂ * F₃ * J₃) * F₄ := by
    simp only [Matrix.mul_assoc]
  rw [e, dot_outer]

end Words

/-! ### The parameters of the product bounds -/

/-- A spectral label, a choice of resolvent or its conjugate, two
deterministic unit-ball vectors, and two deterministic unit-ball matrix factors. -/
structure PBOne (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) where
  /-- the label of the spectral parameter -/
  u : U n
  /-- `J₁ = J` or `J̄` -/
  c : Bool
  /-- the vector `x` -/
  x : Ball p n
  /-- the vector `y` -/
  y : Ball p n
  /-- the matrix `F₁` -/
  F₁ : MBall p n
  /-- the matrix `F₂` -/
  F₂ : MBall p n

/-- A spectral label, two choices of resolvent or conjugate, two
deterministic unit-ball vectors, and three deterministic unit-ball matrix factors. -/
structure PBTwo (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) where
  /-- the label of the spectral parameter -/
  u : U n
  /-- `J₁ = J` or `J̄` -/
  c₁ : Bool
  /-- `J₂ = J` or `J̄` -/
  c₂ : Bool
  /-- the vector `x` -/
  x : Ball p n
  /-- the vector `y` -/
  y : Ball p n
  /-- the matrix `F₁` -/
  F₁ : MBall p n
  /-- the matrix `F₂` -/
  F₂ : MBall p n
  /-- the matrix `F₃` -/
  F₃ : MBall p n

/-- A spectral label, three choices of resolvent or conjugate, two
deterministic unit-ball vectors, and four deterministic unit-ball matrix factors. -/
structure PBThree (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) where
  /-- the label of the spectral parameter -/
  u : U n
  /-- `J₁ = J` or `J̄` -/
  c₁ : Bool
  /-- `J₂ = J` or `J̄` -/
  c₂ : Bool
  /-- `J₃ = J` or `J̄` -/
  c₃ : Bool
  /-- the vector `x` -/
  x : Ball p n
  /-- the vector `y` -/
  y : Ball p n
  /-- the matrix `F₁` -/
  F₁ : MBall p n
  /-- the matrix `F₂` -/
  F₂ : MBall p n
  /-- the matrix `F₃` -/
  F₃ : MBall p n
  /-- the matrix `F₄` -/
  F₄ : MBall p n

section StandingF
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ}

/-- Under the standing model bounds, a bilinear resolvent product with
two deterministic matrix factors has scale `1 + φ`, uniformly over
unit-ball factors and vectors and the choice of resolvent or conjugate. -/
theorem Standing.product_one_F (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := PBOne U p)
      (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 * Jc v.c (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₂.1) *ᵥ
        v.y.1)‖)
      (fun n v _ => 1 + φ n v.u) :=
  (H.entry_bound_conj.comap (V := PBOne U p) fun _ v =>
    (v.u, v.c, mB (tB v.F₁) v.x, mB v.F₂ v.y)).mono_left
    fun _ _ _ => le_of_eq (congrArg norm (dot_outer _ _ _ _ _))

/-- Under the standing model bounds, a product of two resolvents or
conjugates with three deterministic matrix factors has bilinear scale `nrho`,
uniformly over unit-ball factors and vectors. -/
theorem Standing.product_two_F (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := PBTwo U p)
      (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 * Jc v.c₁ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₂.1 *
        Jc v.c₂ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₃.1) *ᵥ v.y.1)‖)
      (fun n v _ => nrho z im_m φ n v.u) :=
  (H.product_two.comap (V := PBTwo U p) fun _ v =>
    (v.u, (v.c₁, v.c₂), mB (tB v.F₁) v.x, mB v.F₃ v.y, v.F₂)).mono_left
    fun _ _ _ => le_of_eq (congrArg norm (dot_two _ _ _ _ _ _ _))

/-- Under the standing model bounds, a product of three resolvents or
conjugates with four deterministic matrix factors has bilinear scale
`(1 + φ) n nrho`, uniformly over unit-ball factors and vectors. -/
theorem Standing.product_three_F (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := PBThree U p)
      (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 * Jc v.c₁ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₂.1 *
        Jc v.c₂ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₃.1 *
        Jc v.c₃ (Jmat (B n) (A n) (z n v.u) (Z n ω)) * v.F₄.1) *ᵥ v.y.1)‖)
      (fun n v _ => (1 + φ n v.u) * ((n : ℝ) * nrho z im_m φ n v.u)) :=
  (H.product_three.comap (V := PBThree U p) fun _ v =>
    (v.u, (v.c₁, v.c₂, v.c₃), (mB (tB v.F₁) v.x, mB v.F₄ v.y), (v.F₂, v.F₃))).mono_left
    fun _ _ _ => le_of_eq (congrArg norm (dot_three _ _ _ _ _ _ _ _ _))

end StandingF

/-! ### The stochastic estimate and the residual bounds under `Model` -/

section ModelForm
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The model on the points of a domain gives the model at any family of points `z n u` of the
domain, with any control parameter `φ ≥ 0` such that `J - Π = O_≺(φ)` at these points. -/
theorem Model.at_points {N : ℕ} {S : ℕ → Set ℂ} {φ₀ : ∀ n, DomLab N S n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ₀ K)
    (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    Model μ p B A Z z φ K := by
  have H1 : Model μ p B A Z z (fun n u => φ₀ n ⟨z n u, hz n u⟩) K :=
    H.comap fun n u => (⟨z n u, hz n u⟩ : DomLab N S n)
  exact H1.withPhi hφ0 hJ

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Under the model assumptions, eventual bounds `η ≥ n^(-1 + τ)`,
`χ ≤ n^(-c)`, and `φ ≤ n^δ₀` with `0 < δ₀ < τ` imply eventual
`rho2 ≤ 1`, `(1 + φ)χ ≤ n^(-(c - 2δ₀))`, and `η ≥ 1/n`. -/
theorem Model.side_conditions (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀) :
    (∀ᶠ n : ℕ in atTop, ∀ u,
        rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1) ∧
      (∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-(c - 2 * δ₀))) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im := by
  refine ⟨rho2_le_one_of_pow z _ φ hδ₀.le hδτ (le_max_right (K ^ 2) 0) hη
    (fun n u => (Complex.im_le_norm _).trans ((H.hmY_sq n u).trans (le_max_left _ _))) hφ, ?_, ?_⟩
  · filter_upwards [hχ, hφ, eventually_le_rpow 2 hδ₀, eventually_one_le_natCast]
      with n h1 h2 h3 hn u
    have h0 : (0 : ℝ) < n := by linarith
    have hχ0 := E.χ_nonneg n
    have hφ0 := H.phi_nonneg n u
    have hcp : 0 < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos h0 _
    have h4 : 2 * (n : ℝ) ^ δ₀ ≤ (n : ℝ) ^ δ₀ * (n : ℝ) ^ δ₀ :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    calc (1 + φ n u) * χ n ≤ (1 + φ n u) * (n : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ ((n : ℝ) ^ δ₀ * (n : ℝ) ^ δ₀) * (n : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_right (by linarith [h2 u]) hcp.le
      _ = (n : ℝ) ^ (-(c - 2 * δ₀)) := by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
  · filter_upwards [hη, eventually_one_le_natCast] with n h hn u
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans (h u)

/-- For a model with truncated entries, the stated eventual height, support,
and comparison bounds with `0 < δ₀ < min(τ, c)/10` give weak operator
fluctuation scale `PhiT` and normalized tested trace scale `PhiT²`. -/
theorem Model.stochastic_estimate (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ c / 10)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀) :
    ODomMat μ (fun n u ω => Ups (B n) (A n) (z n u) (Z n ω))
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u) ∧
      SDom μ (fun n (w : Wx U p n) ω =>
          ‖ninv (Fin n) * Matrix.trace (w.2.1 * Ups (B n) (A n) (z n w.1) (Z n ω))‖)
        (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n w.1 ^ 2) := by
  have h1 := min_le_left τ c
  have h2 := min_le_right τ c
  obtain ⟨hρ, hs, hη1⟩ := H.side_conditions E hδ₀ (by linarith) hη hχ hφ
  have E' : Entries μ p Z χ C4 (c - 2 * δ₀) := E.withExp (by linarith)
  exact ⟨odom_of_ball (H.aniso_Ups E' hρ hs hη1), H.averaged_Ups E' hρ hs hη1⟩

/-- Under the stated eventual height, support, and comparison bounds,
the sum of the two scalar residual norms restricted to events with
`‖Mof‖ + ‖Rof‖ ≤ K₁` is stochastically dominated by `PhiT²`. -/
theorem Model.residual_event (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    {τ c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ c / 10)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (Ξ : ∀ n, U n → Set (Ω n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Z n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Z n ω))‖ ≤ K₁) :
    SDom μ (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2) := by
  classical
  have h1 := min_le_left τ c
  have h2 := min_le_right τ c
  obtain ⟨hρ, hs, hη1⟩ := H.side_conditions E hδ₀ (by linarith) hη hχ hφ
  have E' : Entries μ p Z χ C4 (c - 2 * δ₀) := E.withExp (by linarith)
  have hδ' : 4 * δ₀ < min c (τ / 2) := lt_min (by linarith) (by linarith)
  have r := H.residual_bounds E' hρ hs hη1 hδ₀ hδ' (le_max_right (K ^ 2) 0) hη
    (fun n u => (Complex.im_le_norm _).trans ((H.hmY_sq n u).trans (le_max_left _ _))) hχ hφ
    (K' := max K₁ 1) (le_max_right _ _)
  refine r.mono_left fun n u ω => ?_
  rw [Set.indicator_apply]
  by_cases hω : ω ∈ Ξ n u
  · have h := hΞ n u ω hω
    have hc : ‖MtT B A z Z n u ω‖ ≤ max K₁ 1 ∧ ‖RtT B A z Z n u ω‖ ≤ max K₁ 1 :=
      ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (h.trans (le_max_left _ _)),
        (le_add_of_nonneg_left (norm_nonneg _)).trans (h.trans (le_max_left _ _))⟩
    exact le_of_eq ((ite_eq_left hω).trans (ite_eq_left hc).symm)
  · rw [ite_eq_right hω]
    split_ifs
    · positivity
    · exact le_rfl

end ModelForm

/-! ### Estimates on a spectral domain -/

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {g : ℕ → ℂ → ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χt : ℕ → ℝ} {C4t ct : ℝ} {U : ℕ → Type*}

/-- For a model sequence and a domain satisfying the stated bounds,
truncated entries and a comparison `J - Π = O_≺(φ)` give bilinear scales
`1 + φ`, `nrho`, and `(1 + φ) n nrho` for products of one, two, and three resolvents. -/
theorem product_bounds (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    SDom μ' (U := PBOne U p)
        (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 *
          Standing.Jc v.c (Jmat (B n) (A n) (z n v.u) (Zt n ω)) * v.F₂.1) *ᵥ v.y.1)‖)
        (fun n v _ => 1 + φ n v.u) ∧
      SDom μ' (U := PBTwo U p)
        (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 *
          Standing.Jc v.c₁ (Jmat (B n) (A n) (z n v.u) (Zt n ω)) * v.F₂.1 *
          Standing.Jc v.c₂ (Jmat (B n) (A n) (z n v.u) (Zt n ω)) * v.F₃.1) *ᵥ v.y.1)‖)
        (fun n v _ => nrho z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.u) ∧
      SDom μ' (U := PBThree U p)
        (fun n v ω => ‖v.x.1 ⬝ᵥ ((v.F₁.1 *
          Standing.Jc v.c₁ (Jmat (B n) (A n) (z n v.u) (Zt n ω)) * v.F₂.1 *
          Standing.Jc v.c₂ (Jmat (B n) (A n) (z n v.u) (Zt n ω)) * v.F₃.1 *
          Standing.Jc v.c₃ (Jmat (B n) (A n) (z n v.u) (Zt n ω)) * v.F₄.1) *ᵥ v.y.1)‖)
        (fun n v _ => (1 + φ n v.u) *
          ((n : ℝ) * nrho z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.u)) := by
  obtain ⟨-, -, K, M0⟩ := hS.model H E hχ
  have St := (M0.at_points hz hφ0 hJ).standing
  exact ⟨St.product_one_F, St.product_two_F, St.product_three_F⟩

/-- For truncated entries on the stated domain, a resolvent comparison
with eventual `φ ≤ n^δ₀` and `0 < δ₀ < min(τ, ct)/10` gives weak operator
fluctuation scale `PhiT` and normalized tested trace scale `PhiT²`. -/
theorem stochastic_estimate (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ ct / 10)
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    ODomMat μ' (fun n u ω => Ups (B n) (A n) (z n u) (Zt n ω))
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n u) ∧
      SDom μ' (fun n (w : Wx U p n) ω =>
          ‖ninv (Fin n) * Matrix.trace (w.2.1 * Ups (B n) (A n) (z n w.1) (Zt n ω))‖)
        (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n w.1 ^ 2) := by
  obtain ⟨-, V, K, M0⟩ := hS.model H E hχ
  exact (M0.at_points hz hφ0 hJ).stochastic_estimate E hδ₀ hδ
    (Eventually.of_forall fun n u => V.low n _ (hz n u).2) hχ hφ

/-- For truncated entries on the stated domain and the specified comparison
bounds, the scalar residual norms restricted to events with bounded
auxiliary resolvents are stochastically dominated by `PhiT²`. -/
theorem residual_bounds (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ ct / 10)
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    (Ξ : ∀ n, U n → Set (Ω' n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Zt n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Zt n ω))‖ ≤ K₁) :
    SDom μ' (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Zt n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Zt n ω)) - qn (B n) (A n) (z n u) (Zt n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n u ^ 2) := by
  obtain ⟨-, V, K, M0⟩ := hS.model H E hχ
  exact (M0.at_points hz hφ0 hJ).residual_event E hδ₀ hδ
    (Eventually.of_forall fun n u => V.low n _ (hz n u).2) hχ hφ Ξ hΞ

end ModelSection

end AnisotropicLocalLaws
