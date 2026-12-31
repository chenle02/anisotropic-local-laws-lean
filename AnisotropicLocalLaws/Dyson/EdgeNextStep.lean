import AnisotropicLocalLaws.Dyson.EdgeRoot

/-! # Vertical mesh increments near an edge

`edgeStep_next_bounds` controls the location and distance of the next vertical mesh point.
`edgeStep_radius_from_next` uses an error estimate there and Stieltjes continuity
to place the current value within a fixed perturbation radius.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The next vertical mesh point stays in the domain, has larger imaginary part,
and satisfies bounds on its distance and on the product of inverse heights. -/
theorem edgeStep_next_bounds {τ : ℝ} {S : ℕ → Set ℂ} {N : ℕ} {z : ℂ}
    (D : SegDomAt τ S N) (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹)
    (hz : z ∈ S N) (hz1 : z.im < 1) : nextPt N z ∈ S N ∧
      z.im < (nextPt N z).im ∧ ‖z - nextPt N z‖ ≤ mesh N ∧
      ‖z - nextPt N z‖ * (z.im⁻¹ * (nextPt N z).im⁻¹) ≤ (N : ℝ) ^ (-3 : ℝ) := by
  have hp := D.im_pos hN hz
  obtain ⟨h1, h2⟩ := nextIm_spec (mesh_pos hN) hp.le
  have hm : nextPt N z ∈ S N := D.vert z hz _ h1.le (by linarith)
  have hp' := D.im_pos hN hm
  have hd : ‖z - nextPt N z‖ ≤ mesh N := by
    rw [norm_sub_of_re_eq (z := z) (w := nextPt N z) rfl, abs_sub_comm]
    change |nextIm (mesh N) z.im - z.im| ≤ mesh N
    rw [abs_of_pos (sub_pos.mpr h1)]
    linarith
  refine ⟨hm, h1, hd, ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : z.im⁻¹ ≤ (N : ℝ) := inv_le_of_inv_le₀ hn (D.im_inv z hz)
  have hi' : (nextPt N z).im⁻¹ ≤ (N : ℝ) := inv_le_of_inv_le₀ hn (D.im_inv _ hm)
  calc _ ≤ mesh N * ((N : ℝ) * N) := by
        exact mul_le_mul hd (mul_le_mul hi hi' (inv_nonneg.mpr hp'.le) hn.le)
          (mul_nonneg (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hp'.le)) (mesh_pos hN).le
    _ = (N : ℝ) ^ (-3 : ℝ) := by
      have e : (N : ℝ) * N = (N : ℝ) ^ (2 : ℝ) := by norm_cast; ring
      rw [e, mesh, ← Real.rpow_add hn]
      norm_num

/-- A stability estimate at the next mesh point and small Stieltjes increments
bound the current error by the prescribed perturbation radius. -/
theorem edgeStep_radius_from_next {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] [Nonempty p] [Nonempty n]
    {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ : ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    {S : ℕ → Set ℂ} {N : ℕ} (D : SegDomAt τ S N) (hN : 1 ≤ N)
    (hNtop : 1 + mesh N ≤ τ⁻¹) {u : ℂ → ℂ}
    (hu : IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u)
    {δ : ℂ → ℝ} (hδ : AdmOn (S N) N δ) {z : ℂ} (hz : z ∈ S N) (hz1 : z.im < 1)
    {g : ℂ → ℝ} (hg : 0 ≤ g (nextPt N z)) {C lam : ℝ} (hC : 0 ≤ C)
    (hlog : C * √((Real.log N)⁻¹) ≤ lam / 2)
    (hgap : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ lam / 2)
    (hnext : ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤
      C * δ (nextPt N z) / (g (nextPt N z) + √(δ (nextPt N z)))) :
    ‖u z - mdet B A z‖ ≤ lam := by
  have hzim := D.im_pos hN hz
  obtain ⟨hw, hdown, _, hnstep⟩ := edgeStep_next_bounds D hN hNtop hz hz1
  have hwp := D.im_pos hN hw
  have hδw : 0 < δ (nextPt N z) :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).trans_le (hδ.1 _ hw).1
  have hs : 0 < √(δ (nextPt N z)) := Real.sqrt_pos.mpr hδw
  have hprev : ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤ lam / 2 := by
    calc _ ≤ C * δ (nextPt N z) / (g (nextPt N z) + √(δ (nextPt N z))) := hnext
      _ ≤ C * √(δ (nextPt N z)) := by
        rw [div_le_iff₀ (by positivity)]
        have hsq := Real.sq_sqrt hδw.le
        nlinarith [mul_nonneg hC (mul_nonneg hg hs.le)]
      _ ≤ C * √((Real.log N)⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hδ.1 _ hw).2) hC
      _ ≤ lam / 2 := hlog
  have hy0 : 0 ≤ (Fintype.card p : ℝ) / Fintype.card n := by positivity
  have k1 := hu.lip_vert hy0 (show z.re = (nextPt N z).re from rfl) hzim hdown.le
  have k2 := mdet_lip hB hA hzim hwp
  have k3 : (Fintype.card p : ℝ) / Fintype.card n *
      (‖z - nextPt N z‖ * (z.im⁻¹ * (nextPt N z).im⁻¹)) ≤
      τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) :=
    mul_le_mul hy2 hnstep (by positivity) (inv_nonneg.mpr h0.le)
  have e : u z - mdet B A z = (u (nextPt N z) - mdet B A (nextPt N z)) +
      (u z - u (nextPt N z)) - (mdet B A z - mdet B A (nextPt N z)) := by ring
  rw [e]
  have t1 := norm_sub_le ((u (nextPt N z) - mdet B A (nextPt N z)) +
    (u z - u (nextPt N z))) (mdet B A z - mdet B A (nextPt N z))
  have t2 := norm_add_le (u (nextPt N z) - mdet B A (nextPt N z)) (u z - u (nextPt N z))
  linarith

end AnisotropicLocalLaws
