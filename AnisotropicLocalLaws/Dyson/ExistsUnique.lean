import AnisotropicLocalLaws.Dyson.Existence
import AnisotropicLocalLaws.LinearAlgebra.ScalarNetSpectrum
import AnisotropicLocalLaws.Resolvent.PerturbedDyson

/-! # Existence and uniqueness of the matrix scalar Dyson solution

`solvesDyson_iff` relates the matrix trace equation to its eigenvalue form.
`existsUnique_solvesDyson` proves uniqueness and existence for real symmetric A and B
at every upper half-plane parameter.
`mdet` selects this solution, and `Pi_MDE_all` gives its matrix Dyson identity.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq n] in
theorem ninv_eq_ofReal : ninv n = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by simp [ninv]

/-- `1 + d u ≠ 0` for real `d` and `0 < im u`. -/
theorem one_add_real_mul_ne {u : ℂ} (hu : 0 < u.im) (d : ℝ) : 1 + (d : ℂ) * u ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp at hi hr
  rcases hi with h0 | h0
  · simp [h0] at hr
  · exact hu.ne' h0

theorem phi_eq_cQA {A : Matrix n n ℝ} (hA : (cx A).IsHermitian) {u : ℂ} (hu : 0 < u.im) :
    phi A u = EdgeCoefficients.cQA (Fintype.card n : ℝ) hA.eigenvalues u := by
  have h := ScalarNetSpectrum.scalarF2_eq_eigen hA (t := u)
    (fun i => by rw [mul_comm]; exact one_add_real_mul_ne hu _)
  have h1 : phi A u = -ScalarNet.scalarF2 (cx A) u := by
    rw [ScalarNet.scalarF2, neg_neg, phi, ninv_eq_ofReal]; rfl
  rw [h1, h, neg_neg, EdgeCoefficients.cQA]
  push_cast
  simp only [mul_comm u]

omit [DecidableEq n] in
theorem trace_Mof_eq_pC {B : Matrix p p ℝ} (hB : (cx B).IsHermitian) {z q : ℂ}
    (h : 0 < (z - q).im) :
    ninv n * Matrix.trace (Mof B z q) =
      EdgeBranch.pC (Fintype.card n : ℝ) hB.eigenvalues (z - q) := by
  have h1 := ScalarNetSpectrum.scalarF1_eq_eigen (n := n) hB (z := z) (t2 := -q)
    (by rwa [← sub_eq_add_neg])
  have h2 : ninv n * Matrix.trace (Mof B z q) =
      ScalarNet.scalarF1 (n := n) (cx B) z (-q) := by
    rw [ScalarNet.scalarF1, ninv_eq_ofReal, Mof]
    congr 4
    rw [sub_smul, neg_smul]; abel
  rw [h2, h1, EdgeBranch.pC, ← sub_eq_add_neg]
  push_cast
  rfl

/-- The matrix form and the eigenvalue form of the scalar system agree. -/
theorem solvesDyson_iff {B : Matrix p p ℝ} {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A)
    {z m : ℂ} (hz : 0 < z.im) (hm : 0 < m.im) :
    SolvesDyson B A z m ↔
      Denominators.IsDysonSol (Fintype.card n : ℝ)
        (show (cx B).IsHermitian from real_symmetric_matrix_hermitian B hB).eigenvalues
        (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues z m := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hw := im_sub_phi_pos hA hz hm
  have e1 := phi_eq_cQA hAh hm
  have e2 := trace_Mof_eq_pC (n := n) hBh hw
  rw [e1] at e2 hw
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun i => one_add_real_mul_ne hm _, fun j h0 => ?_, ?_⟩
    · have := congrArg Complex.im h0
      rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
      linarith
    · rw [e1, e2] at h
      exact h
  · rintro ⟨-, -, h⟩
    refine ⟨hm, ?_⟩
    rw [e1, e2]
    exact h

/-- **The scalar system has exactly one solution in the upper half plane.** -/
theorem existsUnique_solvesDyson [Nonempty p] [Nonempty n] {B : Matrix p p ℝ}
    {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) {z : ℂ} (hz : 0 < z.im) :
    ∃! m, SolvesDyson B A z m := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  obtain ⟨him, hsol, -, -⟩ := DysonExistence.sDyson_spec
    (v := hBh.eigenvalues) (d := hAh.eigenvalues) hN hz
  refine ⟨_, (solvesDyson_iff hB hA hz him).mpr hsol, fun m' h' => ?_⟩
  exact Denominators.dyson_unique hN hz
    ((solvesDyson_iff hB hA hz h'.1).mp h') hsol h'.1 him

/-- `m(z)`: the solution of the scalar system (`0` where there is none). -/
noncomputable def mdet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ :=
  open Classical in if h : ∃ m, SolvesDyson B A z m then h.choose else 0

variable [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem mdet_spec (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    SolvesDyson B A z (mdet B A z) := by
  have h : ∃ m, SolvesDyson B A z m := (existsUnique_solvesDyson hB hA hz).exists
  rw [mdet, dite_eq_left h]
  exact h.choose_spec

/-- The deterministic equivalent formed from m satisfies the matrix Dyson identity. -/
theorem Pi_MDE_all (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    let Pz := Pimat B A z (mdet B A z)
    Gamo Pz = 0 ∧ Gam Pz = Gamd Pz ∧ Gam Pz = diag3 (-phi A (mdet B A z)) (mdet B A z) ∧
      IsUnit (L0 B A z - Gam Pz) ∧ Pz = (L0 B A z - Gam Pz)⁻¹ :=
  Pi_MDE hB hA hz (mdet_spec hB hA hz)

/-- The scalar residual, inverse identity, and resolvent difference identity hold
for m and every real matrix Z at an upper half-plane parameter. -/
theorem perturbed_dyson_all (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    let m := mdet B A z
    let Pz := Pimat B A z m
    let J := Jmat B A z Z
    let Υ := Ups B A z Z
    let mₙ := mn B A z Z
    let qₙ := qn B A z Z
    J = Pitilde B A z Z - Pitilde B A z Z * Υ ∧
      Resid B A mₙ z =
        ninv n * Matrix.trace (cx A * Rof A mₙ * blk22 Υ) *
            (ninv n * Matrix.trace (Mof B z qₙ * Mof B z (phi A mₙ))) -
          ninv n * Matrix.trace (Mof B z qₙ * blk11 Υ) ∧
      phi A mₙ - qₙ = ninv n * Matrix.trace (cx A * Rof A mₙ * blk22 Υ) ∧
      J - Pz = -(Pz * Υ) + (phi A m - qₙ) • (Pz * P1 * J) + (mₙ - m) • (Pz * P2 * J) :=
  ⟨perturbed_dyson_i hB hA hz Z, perturbed_dyson_ii hB hA hz Z, perturbed_dyson_ii_q hB hA hz Z,
    perturbed_dyson_iii hB hA hz Z (mdet_spec hB hA hz)⟩

end AnisotropicLocalLaws
