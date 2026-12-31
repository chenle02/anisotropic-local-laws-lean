import AnisotropicLocalLaws.Eigenvalues.AtomRigidity
import AnisotropicLocalLaws.Eigenvalues.AuxiliaryModel
import AnisotropicLocalLaws.Eigenvalues.FixedDistance
import AnisotropicLocalLaws.Truncation.Transfer

/-! # Spectral exclusion and compressed covariance bounds

`CompInput` specifies a comparison estimate on exterior domains for truncated entries.
`fixed_distance_uniform` gives uniform exclusion at fixed distance from the support.
`lamMin_of_distEvent` transfers spectral exclusion to a compressed covariance lower bound.
`compressed_covariance` gives this bound uniformly in the model and projection data.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### Exclusion at fixed distance -/

/-- The bound of `‖Z̃‖` that is used: `2√(1 + τ₀⁻¹) + 1`. -/
noncomputable def covCZ (τ₀ : ℝ) : ℝ := 2 * √(1 + τ₀⁻¹) + 1

theorem covCZ_nonneg (τ₀ : ℝ) : 0 ≤ covCZ τ₀ := by unfold covCZ; positivity

/-- Every eigenvalue of `ZᵀAZ + B` lies at distance less than τ' from the deterministic support. -/
def distEvent (τ' : ℝ) (n : ℕ) (M : RowModel.{u} n) : Set M.Ω :=
  {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
    Metric.infDist x (detLaw M.B M.A).support < τ'}

/-- Along every sequence satisfying the standing assumptions, the truncated averaged
resolvent error obeys the comparison bound on the exterior domain with weight one. -/
def CompInput (τ₀ C4 cχ : ℝ) (r : ℝ → ℝ → ℕ) (τ τ' Cm ε₀ : ℝ) : Prop :=
  ∀ s : ∀ n, RowModel.{u} n, (∀ n, ModelAt (s n) τ₀ C4 cχ r) →
    ODom (fun n => (s n).μ) (U := fun n => outEps (detLaw (s n).B (s n).A) τ τ' (τ / 16) n)
      (fun n u ω => mn (s n).B (s n).A u.1
          (truncZ (fun n => (s n).μ) (fun n => (s n).Z) (fun n => (s n).χ) ε₀ n ω) -
        mdet (s n).B (s n).A u.1)
      (fun n u _ => compErr (U := fun n => outEps (detLaw (s n).B (s n).A) τ τ' (τ / 16) n)
        (fun _ u => u.1) (fun n u => (mdet (s n).B (s n).A u.1).im) (fun _ _ => 1) Cm n u)

section Fixed
variable {τ₀ C4 cχ τ τ' Cm ε₀ : ℝ} {r : ℝ → ℝ → ℕ}

theorem ModelAt.c1At {n : ℕ} {M : RowModel.{u} n} (H : ModelAt M τ₀ C4 cχ r) :
    IidEntries M.μ n M.p M.Z C4 :=
  ⟨fun a b => ⟨H.meas a b, H.int4 a b, H.mean a b, H.var a b, H.fourth a b⟩, H.indep, H.ident⟩

theorem model_c4Supp (hc : 0 < cχ) {s : ∀ n, RowModel.{u} n}
    (H : ∀ n, ModelAt (s n) τ₀ C4 cχ r) :
    EntryTailControl (fun n => (s n).μ) (fun n => (s n).p) (fun n => (s n).Z) (fun n => (s n).χ) cχ :=
  ⟨hc, fun n => (H n).chi_low, fun n => (H n).chi_high,
    sDom_iff_exists_at.mpr ⟨r, fun n => (H n).supp⟩⟩

/-- CompInput and the deterministic domain bounds give spectral exclusion at fixed distance
with high probability along a sequence satisfying ModelAt. -/
theorem fixed_distance_model (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h' : 0 < τ') (h1' : τ' ≤ 1) (hCm : 0 ≤ Cm) (hε : 0 < ε₀) (hε2 : ε₀ < cχ / 2)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 ≤ τ⁻¹) (hcomp : CompInput.{u} τ₀ C4 cχ r τ τ' Cm ε₀)
    (s : ∀ n, RowModel.{u} n) (H : ∀ n, ModelAt (s n) τ₀ C4 cχ r) :
    WHP (fun n => (s n).μ) (fun n => distEvent τ' n (s n)) := by
  have hC1 := fun n => (H n).c1At
  have hS := model_c4Supp hc H
  have hp := fun n => (H n).aspect
  refine fixed_distance (μ := fun n => (s n).μ) (p := fun n => (s n).p)
    (F := fun n => detLaw (s n).B (s n).A) (fun n => (s n).Z)
    (truncZ (fun n => (s n).μ) (fun n => (s n).Z) (fun n => (s n).χ) ε₀) h0 h01 hτ hτ1 h' h1' hCm
    (covCZ_nonneg τ₀) hτC (fun n => (H n).symm_B) (fun n => (H n).symm_A) (fun n => (H n).norm_A)
    (fun n => (H n).norm_B) hp (fun _ => inferInstance) (fun n hn z hz => ?_)
    (trunc_close hC1 hS hε hε2 hp)
    (trunc_norm hC1 hS hε hε2 (inv_nonneg.mpr h0.le) (by unfold covCZ; linarith) hp) (hcomp s H)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpp : 0 < (s n).p := by exact_mod_cast (mul_pos h0 hn').trans_le (H n).aspect_low
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (s n).p) := ⟨⟨0, hpp⟩⟩
  have h := mdet_eq_detLaw (H n).symm_B (H n).symm_A hz
  rwa [Fintype.card_fin, Fintype.card_fin] at h

/-- CompInput gives a common size threshold for spectral exclusion at fixed distance
over models satisfying the same standing parameters. -/
theorem fixed_distance_uniform (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hC4 : 1 ≤ C4) (hc : 0 < cχ)
    (hc2 : cχ ≤ 1 / 2) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h' : 0 < τ') (h1' : τ' ≤ 1) (hCm : 0 ≤ Cm) (hε : 0 < ε₀) (hε2 : ε₀ < cχ / 2)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 ≤ τ⁻¹) (hcomp : CompInput.{u} τ₀ C4 cχ r τ τ' Cm ε₀) :
    UWHP.{u} (fun _ M => ModelAt M τ₀ C4 cχ r) (distEvent τ') :=
  model_uwhp h0 h01 hC4 hc hc2 r
    (fixed_distance_model h0 h01 hc hτ hτ1 h' h1' hCm hε hε2 hτC hcomp)

end Fixed

/-! ### Compression lower bounds -/

/-- If every eigenvalue of `ZPZᵀ + L(I - UUᵀ)` is within λ of a nonempty set
contained in `[2λ, ∞)`, then all eigenvalues of `UᵀZPZᵀU` are at least λ. -/
theorem lamMin_of_distEvent {n p κ : Type*} [Fintype n] [Fintype p] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] {Z : Matrix n p ℝ} {P : Matrix p p ℝ} {U : Matrix n κ ℝ} {L lam : ℝ}
    {S : Set ℝ} (hU : Uᵀ * U = 1) (hPs : Pᵀ = P) (hS : S.Nonempty) (hS2 : S ⊆ Set.Ici (2 * lam))
    (h : ∀ x ∈ spectrum ℝ (Z * P * Zᵀ + auxB U L), Metric.infDist x S < lam) :
    ∀ x ∈ spectrum ℝ (Uᵀ * Z * P * Zᵀ * U), lam ≤ x := by
  have h1 : ∀ x ∈ spectrum ℝ (Z * P * Zᵀ + auxB U L), lam ≤ x := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hS).mp (h x hx)
    have h2 : 2 * lam ≤ y := hS2 hy
    rw [Real.dist_eq] at hxy
    linarith [neg_abs_le (x - y)]
  have hs1 : (Z * P * Zᵀ + auxB U L)ᵀ = Z * P * Zᵀ + auxB U L := by
    rw [Matrix.transpose_add, auxB_symm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPs, Matrix.mul_assoc]
  have hs2 : (Uᵀ * Z * P * Zᵀ * U)ᵀ = Uᵀ * Z * P * Zᵀ * U := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPs, Matrix.mul_assoc]
  refine (lamMin_iff hs2 lam).mpr fun w => ?_
  have h3 := (lamMin_iff hs1 lam).mp h1 (U *ᵥ w)
  have h4 : auxB U L *ᵥ (U *ᵥ w) = 0 := by
    have : auxB U L * U = 0 := by
      rw [auxB, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU,
        Matrix.mul_one, sub_self, smul_zero]
    rw [Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
  rw [isom_dot hU, Matrix.add_mulVec, h4, add_zero, mulVec_dot] at h3
  refine h3.trans (le_of_eq ?_)
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Auxiliary exterior comparison and the entry, aspect ratio and tail assumptions give
`λ_min(UᵀZPZᵀU) ≥ covLam τ₀ θ₀` with high probability when U has orthonormal columns
and `rank P - number of columns of U ≥ θ₀n`. One threshold serves all admissible data. -/
theorem compressed_covariance {τ₀ C4 cχ τ θ₀ Cm ε₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hθ : 0 < θ₀) (hθ1 : θ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hCm : 0 ≤ Cm) (hε : 0 < ε₀) (hε2 : ε₀ < cχ / 4)
    (hτC : (τ₀ / 2)⁻¹ + (τ₀ / 2)⁻¹ * (covCZ (τ₀ / 2) + 1) ^ 2 ≤ τ⁻¹)
    (hcomp : CompInput.{u} (τ₀ / 2) C4 (cχ / 2) (covThr τ₀ r) τ (covLam τ₀ θ₀) Cm ε₀)
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelZ M τ₀ C4 cχ r →
      ∀ (m : ℕ) (U : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin M.p) (Fin M.p) ℝ), 1 ≤ m →
        Uᵀ * U = 1 → Pᵀ = P → P * P = P → θ₀ * n ≤ (P.rank : ℝ) - m →
        M.μ.real {ω | ∀ x ∈ spectrum ℝ (Uᵀ * M.Z ω * P * (M.Z ω)ᵀ * U), covLam τ₀ θ₀ ≤ x}ᶜ ≤
          (n : ℝ) ^ (-D) := by
  have hl : 0 < covLam τ₀ θ₀ := by unfold covLam; positivity
  have hl1 : covLam τ₀ θ₀ ≤ 1 := by
    have h1 : θ₀ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
    unfold covLam
    nlinarith [mul_le_mul h01 h1 (sq_nonneg _) zero_le_one]
  have hF := fixed_distance_model (by linarith : 0 < τ₀ / 2) (by linarith) (by linarith : 0 < cχ / 2)
    hτ hτ1 hl hl1 hCm hε (by linarith) hτC hcomp
  filter_upwards [transposed_uniform h0 h01 (by linarith : 0 < τ₀ / 2) (by linarith) hC4
    (by linarith : 0 < cχ / 2) (by linarith) (covThr τ₀ r) hF hD,
    eventually_le_rpow (√τ₀⁻¹ * τ₀⁻¹ ^ (cχ / 2)) (by linarith : 0 < cχ / 2), eventually_ge_atTop 1]
    with n hn hbig hn1 M H m U P hm hU hPs hP hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp1 : 1 ≤ M.p := by exact_mod_cast (mul_pos h0 hn').trans_le H.aspect_low
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Matrix.rank_zero, Nat.cast_zero] at hk
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_pos hθ hn']
  have hDr := transposed_modelAt h0 h01 hc hn1 H hbig hU hPs hP hP0
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr fun ω hω => ?_))
    (hn M _ _ H.aspect_low hDr)
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsup := aux_support (U := U) (P := P) h0 h01 hθ (by simpa using H.aspect) hU hPs hP
    (by simpa using hk)
  refine lamMin_of_distEvent (L := auxL τ₀) hU hPs
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)) hsup fun x hx => hω x ?_
  have e := transposed_hmat (U := U) (P := P) hn1 hp1 (auxL τ₀) ω
  exact e ▸ hx

end AnisotropicLocalLaws
