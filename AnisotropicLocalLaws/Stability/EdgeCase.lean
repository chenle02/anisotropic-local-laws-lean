import AnisotropicLocalLaws.BoundedSupport.EdgeLaw
import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic
import AnisotropicLocalLaws.Stability.EdgeGrid

/-! # Stability near a regular edge

`EdgeSizeOK` collects explicit size conditions, and `exists_n0_edge` makes them eventual.
`edge_descent` proves a square-root stability estimate along a vertical sequence.
`stability_edge` gives a common stability constant and size threshold for regular edges
under fixed matrix norm and aspect ratio bounds.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The constants -/

/-- The lower constant of `|Q| ≥ c √(κ + Im w)`. -/
noncomputable def stabCS (τ₀ τ : ℝ) : ℝ := √(1 / (2 * edgeKc τ₀ τ))

/-- A constant Γ for the quadratic estimate of the edge coordinates. -/
noncomputable def stabGam (τ₀ τ : ℝ) : ℝ := max (max (edgeGam τ₀ τ) (1 / 4)) (6 / edgeCD τ₀ τ)

/-- A comparison constant in `|v - m| ≤ c|P - Q| + δ`. -/
noncomputable def stabC8 (τ₀ τ : ℝ) : ℝ := max (8 * τ₀⁻¹ / τ ^ 2) 1

/-- A comparison constant in `|P - Q| ≤ c|v - m|`. -/
noncomputable def stabC3 (τ₀ τ : ℝ) : ℝ := max (3 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2)) 1

/-- A perturbation radius around m for the edge estimates. -/
noncomputable def stabLam (τ₀ τ : ℝ) : ℝ := min (edgeLam τ₀ τ) 1

/-- The lower bound of `|Q(w_{j₁})|`. -/
noncomputable def stabCQ (τ₀ τ : ℝ) : ℝ := min (stabCS τ₀ τ * √(edgeTau τ₀ τ / 32)) 1

/-- The upper bound `√(1 + τ⁻¹)` of `g = √(κ + η)` on the domain. -/
noncomputable def stabBg (τ : ℝ) : ℝ := √(1 + τ⁻¹)

/-- The edge stability constant, depending only on τ₀ and τ. -/
noncomputable def edgeC0 (τ₀ τ : ℝ) : ℝ :=
  max 1 ((stabC8 τ₀ τ * stabGam τ₀ τ * ((stabCS τ₀ τ)⁻¹ + 1) +
      stabC8 τ₀ τ * (2 + √5) * √(stabGam τ₀ τ) * (2 * (stabCS τ₀ τ)⁻¹ * √(stabGam τ₀ τ) + 1) +
      2 * (stabBg τ + 1)) + 2 / edgeCD τ₀ τ * (stabBg τ + 1))

/-- A threshold for the logarithmic residual bound in the edge estimates. -/
noncomputable def stabEps (τ₀ τ : ℝ) : ℝ :=
  min (min (descEps τ₀ (2 * τ⁻¹) (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ)) 1)
    (min (min (edgeCD τ₀ τ * stabLam τ₀ τ / 4) (τ₀ / (4 * edgeL τ₀ τ)))
      (min (edgeCD τ₀ τ * stabCQ τ₀ τ / (16 * stabC3 τ₀ τ))
        (stabCQ τ₀ τ ^ 2 / (4 * stabGam τ₀ τ))))

/-- A threshold for the grid increment `2τ₀⁻¹N⁻³` in the edge estimates. -/
noncomputable def stabEll (τ₀ τ : ℝ) : ℝ :=
  min (descLam τ₀ (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ)) (stabLam τ₀ τ) / 2

/-- Bounds on size, mesh, logarithmic error and coordinate increments for edge stability. -/
structure EdgeSizeOK (τ₀ τ : ℝ) (N : ℕ) : Prop where
  one_le : 1 ≤ N
  top : 1 + mesh N ≤ τ⁻¹
  log : (Real.log N)⁻¹ ≤ stabEps τ₀ τ
  gap : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ stabEll τ₀ τ
  mesh_le : mesh N ≤ edgeTau τ₀ τ / 32
  move : 2 * (edgeLawEps τ₀ τ τ₀⁻¹ N + edgeLawEps τ₀ τ τ₀⁻¹ N) ≤
    min (stabCS τ₀ τ) 1 * √((N : ℝ) ^ (-1 : ℝ))
  small : stabC8 τ₀ τ * ((2 + √5) * √(stabGam τ₀ τ * (Real.log N)⁻¹)) + (Real.log N)⁻¹ ≤
    stabLam τ₀ τ / 2

section Const
variable {τ₀ τ : ℝ}

theorem one_le_edgeCM (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) : 1 ≤ edgeCM τ₀ τ := by
  have h2 : (2 : ℝ) ≤ 2 / τ := by rw [le_div_iff₀ hτ]; linarith
  have h3 := edgeL_pos h0 hτ
  have h4 : 2 / τ + 2 * edgeL τ₀ τ ≤ edgeCM τ₀ τ := le_max_left _ _
  linarith

theorem stabCS_pos (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < stabCS τ₀ τ := by
  have := edgeKc_pos h0 hτ
  unfold stabCS
  positivity

theorem stabLam_pos (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < stabLam τ₀ τ :=
  lt_min (edgeLam_pos h0 hτ) one_pos

theorem stabGam_ge (τ₀ τ : ℝ) : 1 / 4 ≤ stabGam τ₀ τ :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem stabCQ_pos (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < stabCQ τ₀ τ :=
  lt_min (mul_pos (stabCS_pos h0 hτ) (Real.sqrt_pos.mpr (by
    have := edgeTau_pos h0 hτ
    positivity))) one_pos

theorem stabEps_pos (h0 : 0 < τ₀) (hτ : 0 < τ) (hτ1 : τ ≤ 1) : 0 < stabEps τ₀ τ := by
  have hCM := one_le_edgeCM hτ hτ1 h0
  have hϑ : 0 < (edgeCM τ₀ τ)⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hCM)
  have hϑ1 : (edgeCM τ₀ τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCM
  have hcD := edgeCD_pos h0 hτ
  have hL := edgeL_pos h0 hτ
  have hlam := stabLam_pos h0 hτ
  have hcQ := stabCQ_pos h0 hτ
  have hΓ : 0 < stabGam τ₀ τ := lt_of_lt_of_le (by norm_num) (stabGam_ge τ₀ τ)
  have hc3 : 0 < stabC3 τ₀ τ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hτi : 0 ≤ 2 * τ⁻¹ := by positivity
  unfold stabEps
  exact lt_min (lt_min (descEps_pos h0 hτi hϑ hϑ1 hcD) one_pos)
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))

theorem stabEll_pos (h0 : 0 < τ₀) (hτ : 0 < τ) (hτ1 : τ ≤ 1) : 0 < stabEll τ₀ τ := by
  have hCM := one_le_edgeCM hτ hτ1 h0
  have hϑ : 0 < (edgeCM τ₀ τ)⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hCM)
  have hϑ1 : (edgeCM τ₀ τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCM
  unfold stabEll
  exact half_pos (lt_min (descLam_pos h0 hϑ hϑ1 (edgeCD_pos h0 hτ)) (stabLam_pos h0 hτ))

/-- The conditions on the size hold for all large `N`. -/
theorem exists_n0_edge (h0 : 0 < τ₀) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ n0 : ℕ, ∀ N : ℕ, n0 ≤ N → EdgeSizeOK τ₀ τ N := by
  have hT := edgeTau_pos h0 hτ
  obtain ⟨n0, hn0⟩ := exists_n0_stab (2 * τ₀⁻¹) hτ hτ1 (stabEps_pos h0 hτ hτ1.le)
    (stabEll_pos h0 hτ hτ1.le)
  obtain ⟨N1, hG, -, hmesh⟩ := exists_gridOK hτ hτ1 0 (by positivity : (0 : ℝ) < edgeTau τ₀ τ / 32)
  obtain ⟨n2, hn2⟩ := eventually_atTop.mp
    ((edgeLawEps_small h0 hτ (inv_pos.mpr h0).le (lt_min (stabCS_pos h0 hτ) one_pos)).and
      (edge_log_small (stabC8 τ₀ τ) (stabGam τ₀ τ) (half_pos (stabLam_pos h0 hτ))))
  refine ⟨max (max n0 N1) n2, fun N hN => ?_⟩
  have h1 := hn0 N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have h2 : N1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have h3 := hn2 N ((le_max_right _ _).trans hN)
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, (mesh_anti hG.1 h2).trans hmesh, h3.1, h3.2⟩

end Const

/-! ### Descent along a vertical sequence -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

/-- For a Stieltjes transform of mass p/n, small nondecreasing residual errors along
a descending vertical sequence near a regular edge give
`|u(w_J) - m(w_J)| ≤ edgeC0 τ₀ τ * δ_J/(√(|Re w_J - e| + Im w_J) + √δ_J)`
under the size, separation and grid hypotheses. -/
theorem edge_descent (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ'0 : 0 < τ')
    (hτ' : τ' ≤ edgeTau τ₀ τ) {u : ℂ → ℂ}
    (hu : IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u) {N : ℕ}
    (hS : EdgeSizeOK τ₀ τ N) (w : ℕ → ℂ) (δ : ℕ → ℝ) (J j1 : ℕ) (hj1J : j1 ≤ J)
    (hwE : ∀ j, w j ∈ ThetaEdge τ τ' e) (hwN : ∀ j, (N : ℝ) ^ (-1 : ℝ) ≤ (w j).im)
    (hre : ∀ j < J, (w (j + 1)).re = (w j).re) (hdown : ∀ j < J, (w (j + 1)).im ≤ (w j).im)
    (hdist : ∀ j < J, ‖w (j + 1) - w j‖ ≤ mesh N) (htop : 1 ≤ (w 0).im)
    (hfar : ∀ j ≤ j1, edgeTau τ₀ τ / 32 ≤ |(w j).re - e| ∨ edgeTau τ₀ τ / 32 ≤ (w j).im)
    (hnear : j1 < J → ∀ j, j1 ≤ j → j ≤ J →
      |(w j).re - e| < edgeTau τ₀ τ / 32 ∧ (w j).im < 2 * (edgeTau τ₀ τ / 32))
    (hj1im : |(w j1).re - e| < edgeTau τ₀ τ / 32 → edgeTau τ₀ τ / 32 ≤ (w j1).im)
    (hΔ : ∀ j, ‖Resid B A (u (w j)) (w j)‖ ≤ δ j) (hδpos : ∀ j, 0 < δ j)
    (hδlog : ∀ j, δ j ≤ (Real.log N)⁻¹) (hδmono : ∀ j < J, δ j ≤ δ (j + 1)) :
    ‖u (w J) - mdet B A (w J)‖ ≤
      edgeC0 τ₀ τ * δ J / (√(|(w J).re - e| + (w J).im) + √(δ J)) := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have h0 := H.tau0_pos
  have h01 := H.tau0_le
  have hτ := H.tau_pos
  have hτ1 := H.tau_le
  have hB := H.symm_B
  have hA := H.symm_A
  have hnA : ‖cx A‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_A
  have hnB : ‖cx B‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_B
  have hy1 := H.aspect_low
  have hy2 := H.aspect_up
  have hy0 : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := h0.trans_le hy1
  obtain ⟨ψ, hψ⟩ := H.exists_chart
  obtain ⟨F, hF⟩ := exists_specMeasure hB hA
  have hN := hS.one_le
  have hT := edgeTau_pos h0 hτ
  have hTτ := edgeTau_le h0 hτ hτ1
  have hcD := edgeCD_pos h0 hτ
  have hτ0i : 0 < τ₀⁻¹ := inv_pos.mpr h0
  -- the constants
  have hcS := stabCS_pos h0 hτ
  have hΓ1 : edgeGam τ₀ τ ≤ stabGam τ₀ τ := (le_max_left _ _).trans (le_max_left _ _)
  have hΓ2 := stabGam_ge τ₀ τ
  have hΓ3 : 6 / edgeCD τ₀ τ ≤ stabGam τ₀ τ := le_max_right _ _
  have hΓ0 : 0 < stabGam τ₀ τ := by linarith
  have hc8a : 8 * τ₀⁻¹ / τ ^ 2 ≤ stabC8 τ₀ τ := le_max_left _ _
  have hc8b : 1 ≤ stabC8 τ₀ τ := le_max_right _ _
  have hc3a : 3 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2) ≤ stabC3 τ₀ τ := le_max_left _ _
  have hc3b : 1 ≤ stabC3 τ₀ τ := le_max_right _ _
  have hlamA : stabLam τ₀ τ ≤ edgeLam τ₀ τ := min_le_left _ _
  have hlamB : stabLam τ₀ τ ≤ 1 := min_le_right _ _
  have hcQ := stabCQ_pos h0 hτ
  have hcQa : stabCQ τ₀ τ ≤ stabCS τ₀ τ * √(edgeTau τ₀ τ / 32) := min_le_left _ _
  have hcQb : stabCQ τ₀ τ ≤ 1 := min_le_right _ _
  have hCM1 := one_le_edgeCM hτ hτ1 h0
  have hϑ : 0 < (edgeCM τ₀ τ)⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hCM1)
  have hϑ1 : (edgeCM τ₀ τ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCM1
  -- the smallness of `(log N)⁻¹`
  have hε := hS.log
  unfold stabEps at hε
  have hεa : (Real.log N)⁻¹ ≤ descEps τ₀ (2 * τ⁻¹) (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ) :=
    hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : (Real.log N)⁻¹ ≤ 1 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε5 : (Real.log N)⁻¹ ≤ edgeCD τ₀ τ * stabLam τ₀ τ / 4 :=
    hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεδ : (Real.log N)⁻¹ ≤ τ₀ / (4 * edgeL τ₀ τ) :=
    hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε7 : (Real.log N)⁻¹ ≤ edgeCD τ₀ τ * stabCQ τ₀ τ / (16 * stabC3 τ₀ τ) :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε8 : (Real.log N)⁻¹ ≤ stabCQ τ₀ τ ^ 2 / (4 * stabGam τ₀ τ) :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hgap := hS.gap
  unfold stabEll at hgap
  have hgap1 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤
      descLam τ₀ (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ) / 2 := by
    have := min_le_left (descLam τ₀ (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ)) (stabLam τ₀ τ)
    linarith
  have hgap2 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ stabLam τ₀ τ / 2 := by
    have := min_le_right (descLam τ₀ (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ)) (stabLam τ₀ τ)
    linarith
  -- the points
  have hwim : ∀ j, 0 < (w j).im := fun j => (hwE j).2.2.1
  have hgapN : ∀ j < J,
      ‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹) ≤ (N : ℝ) ^ (-3 : ℝ) :=
    fun j hj => mesh_heights_le hN (hwN (j + 1)) (hwN j) (hdist j hj)
  have hustep : ∀ j < J, ‖u (w (j + 1)) - u (w j)‖ ≤ τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) := by
    intro j hj
    have a1 := hwim (j + 1)
    have a2 := hwim j
    exact (hu.lip_vert hy0.le (hre j hj) a1 (hdown j hj)).trans
      (mul_le_mul hy2 (hgapN j hj) (by positivity) hτ0i.le)
  have hmstep : ∀ j < J,
      ‖mdet B A (w (j + 1)) - mdet B A (w j)‖ ≤ τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) := by
    intro j hj
    have a1 := hwim (j + 1)
    have a2 := hwim j
    exact (mdet_lip hB hA a1 a2).trans (mul_le_mul hy2 (hgapN j hj) (by positivity) hτ0i.le)
  have hlip : ∀ j < J, ‖u (w (j + 1)) - mdet B A (w (j + 1))‖ ≤
      ‖u (w j) - mdet B A (w j)‖ + 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) := by
    intro j hj
    have k1 := hustep j hj
    have k2 := hmstep j hj
    have e1 : u (w (j + 1)) - mdet B A (w (j + 1)) = (u (w j) - mdet B A (w j)) +
        (u (w (j + 1)) - u (w j)) - (mdet B A (w (j + 1)) - mdet B A (w j)) := by ring
    have t1 := norm_sub_le ((u (w j) - mdet B A (w j)) + (u (w (j + 1)) - u (w j)))
      (mdet B A (w (j + 1)) - mdet B A (w j))
    have t2 := norm_add_le (u (w j) - mdet B A (w j)) (u (w (j + 1)) - u (w j))
    rw [e1]
    linarith
  have hnorm0 : ‖w 0‖ ≤ 2 * τ⁻¹ := by
    have h := Complex.norm_le_abs_re_add_abs_im (w 0)
    rw [abs_of_pos (hwim 0)] at h
    linarith [(hwE 0).1, (hwE 0).2.2.2]
  -- descent to the transition index
  have hst := descent_core hB hA h0 h01 hnA hnB hy1 hy2 hu w δ j1
    (fun j _ => hwim j) (fun j hj => hre j (hj.trans_le hj1J))
    (fun j hj => hdown j (hj.trans_le hj1J)) htop hnorm0
    (fun j hj => hgapN j (hj.trans_le hj1J)) hϑ hϑ1
    (fun j _ => by
      rw [inv_inv]
      exact ((regular_edge_bounds H hF).2.1 τ' hτ'0 hτ' _ (hwE j)).1) hcD
    (fun j hj => H.D_far hτ' (hwE j) (hfar j hj)) (fun j _ => hΔ j)
    (fun j _ => (hδlog j).trans hεa) hgap1
  -- near the edge
  have hnear8 : ∀ j, |(w j).re - e| < edgeTau τ₀ τ / 32 ∧ (w j).im < 2 * (edgeTau τ₀ τ / 32) →
      ‖w j - e‖ < edgeTau τ₀ τ / 8 := fun j h => norm_sub_lt_eighth (hwim j) h.1 h.2
  have hQsz : ∀ j, |(w j).re - e| < edgeTau τ₀ τ / 32 ∧ (w j).im < 2 * (edgeTau τ₀ τ / 32) →
      stabCS τ₀ τ * √(|(w j).re - e| + (w j).im) ≤ ‖ψ (w j - phi A (mdet B A (w j)))‖ :=
    fun j h => (H.Q_size hψ (hwim j) ((hnear8 j h).trans (by linarith))).2.2.1
  have hEQ : ∀ j, j1 ≤ j → j ≤ J → ‖u (w j) - mdet B A (w j)‖ ≤ stabLam τ₀ τ →
      ‖edgeP ψ B A e (edgeTau τ₀ τ / 32) (w j) (u (w j)) -
          edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ *
        ‖edgeP ψ B A e (edgeTau τ₀ τ / 32) (w j) (u (w j)) +
          edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ ≤ stabGam τ₀ τ * δ j ∧
      ‖u (w j) - mdet B A (w j)‖ ≤ stabC8 τ₀ τ *
        ‖edgeP ψ B A e (edgeTau τ₀ τ / 32) (w j) (u (w j)) -
          edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ + δ j ∧
      ‖edgeP ψ B A e (edgeTau τ₀ τ / 32) (w j) (u (w j)) -
          edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ ≤
        stabC3 τ₀ τ * ‖u (w j) - mdet B A (w j)‖ := by
    intro j hj1 hjJ hΛ
    have hδ0 := (hδpos j).le
    by_cases h : |(w j).re - e| < edgeTau τ₀ τ / 32 ∧ (w j).im < 2 * (edgeTau τ₀ τ / 32)
    · rw [edgeP_near h, edgeQ_near h]
      obtain ⟨q1, q2, q3⟩ := H.edge_quadratic hψ (hwim j) (hnear8 j h)
        (hu.im_pos hy0 (hwim j)) (hΛ.trans hlamA) (hΔ j) ((hδlog j).trans hεδ)
      refine ⟨q1.trans (mul_le_mul_of_nonneg_right hΓ1 hδ0), q2.trans ?_, q3.trans ?_⟩
      · have := mul_le_mul_of_nonneg_right hc8a
          (norm_nonneg (ψ (w j - phi A (u (w j))) - ψ (w j - phi A (mdet B A (w j)))))
        linarith
      · exact mul_le_mul_of_nonneg_right hc3a (norm_nonneg _)
    · rw [edgeP_far h, edgeQ_far h]
      have hjle : j ≤ j1 := by
        by_contra hc'
        exact h (hnear (by omega) j hj1 hjJ)
      obtain ⟨f1, f2⟩ := far_edge_facts (hΛ.trans hlamB) (hst j hjle)
      refine ⟨f1.trans (mul_le_mul_of_nonneg_right hΓ3 hδ0), ?_, ?_⟩
      · rw [f2]
        have := mul_le_mul_of_nonneg_right hc8b (norm_nonneg (u (w j) - mdet B A (w j)))
        linarith
      · rw [f2]
        have := mul_le_mul_of_nonneg_right hc3b (norm_nonneg (u (w j) - mdet B A (w j)))
        linarith
  have hPmove : ∀ j, j1 ≤ j → j < J → ‖u (w j) - mdet B A (w j)‖ ≤ stabLam τ₀ τ →
      ‖u (w (j + 1)) - mdet B A (w (j + 1))‖ ≤ stabLam τ₀ τ →
      ‖edgeP ψ B A e (edgeTau τ₀ τ / 32) (w (j + 1)) (u (w (j + 1))) -
        edgeP ψ B A e (edgeTau τ₀ τ / 32) (w j) (u (w j))‖ ≤ edgeLawEps τ₀ τ τ₀⁻¹ N := by
    intro j hj1 hjJ hΛ hΛ'
    have n1 := hnear (by omega) j hj1 hjJ.le
    have n2 := hnear (by omega) (j + 1) (by omega) hjJ
    rw [edgeP_near n1, edgeP_near n2]
    refine (H.P_move hψ (hwim j) (hnear8 j n1) (hΛ.trans hlamA) (hwim (j + 1))
      (hnear8 (j + 1) n2) (hΛ'.trans hlamA)).trans ?_
    have k1 := hdist j hjJ
    have k2 := mul_le_mul_of_nonneg_left (hustep j hjJ) (edgeCphi_pos h0 hτ).le
    unfold edgeLawEps
    linarith
  have hQmove : ∀ j, j1 ≤ j → j < J →
      ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w (j + 1)) -
          edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ ≤ edgeLawEps τ₀ τ τ₀⁻¹ N ∧
        ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w (j + 1))‖ ≤
          ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ := by
    intro j hj1 hjJ
    have n1 := hnear (by omega) j hj1 hjJ.le
    have n2 := hnear (by omega) (j + 1) (by omega) hjJ
    rw [edgeQ_near n1, edgeQ_near n2]
    have hl := (edgeLam_pos h0 hτ).le
    constructor
    · refine (H.P_move hψ (v := mdet B A (w j)) (v' := mdet B A (w (j + 1))) (hwim j)
        (hnear8 j n1) (by simpa using hl) (hwim (j + 1)) (hnear8 (j + 1) n2)
        (by simpa using hl)).trans ?_
      have k1 := hdist j hjJ
      have k2 := mul_le_mul_of_nonneg_left (hmstep j hjJ) (edgeCphi_pos h0 hτ).le
      unfold edgeLawEps
      linarith
    · exact H.Q_mono hψ (hwim j) ((hnear8 j n1).trans (by linarith)) (hwim (j + 1))
        (norm_sub_le_of_below (hre j hjJ) (hwim (j + 1)) (hdown j hjJ))
  have hmove := hS.move
  have hsq1 : √((N : ℝ) ^ (-1 : ℝ)) ≤ 1 :=
    Real.sqrt_le_one.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num))
  have hmv1 : 2 * (edgeLawEps τ₀ τ τ₀⁻¹ N + edgeLawEps τ₀ τ τ₀⁻¹ N) ≤ 1 := by
    refine hmove.trans ?_
    calc min (stabCS τ₀ τ) 1 * √((N : ℝ) ^ (-1 : ℝ)) ≤ 1 * 1 :=
          mul_le_mul (min_le_right _ _) hsq1 (Real.sqrt_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hmvS : ∀ x : ℝ, (N : ℝ) ^ (-1 : ℝ) ≤ x →
      2 * (edgeLawEps τ₀ τ τ₀⁻¹ N + edgeLawEps τ₀ τ τ₀⁻¹ N) ≤ stabCS τ₀ τ * √x := fun x hx =>
    hmove.trans (mul_le_mul (min_le_left _ _) (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) hcS.le)
  have hQpos : ∀ j, j1 ≤ j → j ≤ J →
      0 < ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ ∧
        2 * (edgeLawEps τ₀ τ τ₀⁻¹ N + edgeLawEps τ₀ τ τ₀⁻¹ N) ≤
          ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)‖ := by
    intro j _ _
    by_cases h : |(w j).re - e| < edgeTau τ₀ τ / 32 ∧ (w j).im < 2 * (edgeTau τ₀ τ / 32)
    · rw [edgeQ_near h]
      have h1 := hQsz j h
      have h2 : stabCS τ₀ τ * √((w j).im) ≤ stabCS τ₀ τ * √(|(w j).re - e| + (w j).im) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith [abs_nonneg ((w j).re - e)])) hcS.le
      have h3 : 0 < stabCS τ₀ τ * √((w j).im) := mul_pos hcS (Real.sqrt_pos.mpr (hwim j))
      exact ⟨by linarith, (hmvS _ (hwN j)).trans (h2.trans h1)⟩
    · rw [edgeQ_far h, norm_one]
      exact ⟨one_pos, hmv1⟩
  have hQ1 : stabCQ τ₀ τ ≤ ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j1)‖ := by
    by_cases h : |(w j1).re - e| < edgeTau τ₀ τ / 32 ∧ (w j1).im < 2 * (edgeTau τ₀ τ / 32)
    · rw [edgeQ_near h]
      have h1 := hQsz j1 h
      have h2 : √(edgeTau τ₀ τ / 32) ≤ √(|(w j1).re - e| + (w j1).im) :=
        Real.sqrt_le_sqrt (by linarith [hj1im h.1, abs_nonneg ((w j1).re - e)])
      exact hcQa.trans ((mul_le_mul_of_nonneg_left h2 hcS.le).trans h1)
    · rw [edgeQ_far h, norm_one]
      exact hcQb
  have hsmall : ∀ j, j1 ≤ j → j ≤ J →
      stabC8 τ₀ τ * ((2 + √5) * √(stabGam τ₀ τ * δ j)) + δ j ≤ stabLam τ₀ τ / 2 := by
    intro j _ _
    have h1 : √(stabGam τ₀ τ * δ j) ≤ √(stabGam τ₀ τ * (Real.log N)⁻¹) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hδlog j) hΓ0.le)
    have h2 : stabC8 τ₀ τ * ((2 + √5) * √(stabGam τ₀ τ * δ j)) ≤
        stabC8 τ₀ τ * ((2 + √5) * √(stabGam τ₀ τ * (Real.log N)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
        (zero_le_one.trans hc8b)
    linarith [hδlog j, hS.small]
  have hgB : √(|(w J).re - e| + (w J).im) ≤ stabBg τ := by
    unfold stabBg
    exact Real.sqrt_le_sqrt (by linarith [(hwE J).2.1, (hwE J).2.2.2])
  have hgQ : j1 < J → √(|(w J).re - e| + (w J).im) ≤
      (stabCS τ₀ τ)⁻¹ * ‖edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w J)‖ := by
    intro hlt
    have h := hnear hlt J hj1J le_rfl
    rw [edgeQ_near h, inv_mul_eq_div, le_div_iff₀ hcS, mul_comm]
    exact hQsz J h
  have hfin := edge_tail (fun j => u (w j)) (fun j => mdet B A (w j))
    (fun j => edgeP ψ B A e (edgeTau τ₀ τ / 32) (w j) (u (w j)))
    (fun j => edgeQ ψ B A e (edgeTau τ₀ τ / 32) (w j)) δ j1 J
    (cD := edgeCD τ₀ τ) (lam2 := stabLam τ₀ τ) (ℓ := 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ))
    (Γ := stabGam τ₀ τ) (c8 := stabC8 τ₀ τ) (c3 := stabC3 τ₀ τ) (cQ := stabCQ τ₀ τ)
    (cg := (stabCS τ₀ τ)⁻¹) (Bg := stabBg τ) (g := √(|(w J).re - e| + (w J).im))
    (εP := edgeLawEps τ₀ τ τ₀⁻¹ N) (εQ := edgeLawEps τ₀ τ τ₀⁻¹ N) (ε := (Real.log N)⁻¹)
    hcD hΓ2 (zero_le_one.trans hc8b) (one_pos.trans_le hc3b) hcQ (inv_nonneg.mpr hcS.le)
    hj1J hst hlip hgap2 hδpos hδlog hε1 hε5 hε7 hε8 hEQ hPmove hQmove
    (fun j _ hj => hδmono j hj) hQpos hQ1 hsmall (Real.sqrt_nonneg _) hgB hgQ
  refine hfin.trans ?_
  have hC : (stabC8 τ₀ τ * stabGam τ₀ τ * ((stabCS τ₀ τ)⁻¹ + 1) +
      stabC8 τ₀ τ * (2 + √5) * √(stabGam τ₀ τ) * (2 * (stabCS τ₀ τ)⁻¹ * √(stabGam τ₀ τ) + 1) +
      2 * (stabBg τ + 1)) + 2 / edgeCD τ₀ τ * (stabBg τ + 1) ≤ edgeC0 τ₀ τ := le_max_right _ _
  have hg1 := Real.sqrt_pos.mpr (hδpos J)
  have hg2 := Real.sqrt_nonneg (|(w J).re - e| + (w J).im)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (hδpos J).le) (by linarith)

/-- Near a regular edge, the size conditions EdgeSizeOK give stability with weight
`√(|Re z - e| + Im z)` and constant `edgeC0 τ₀ τ` on a vertical domain. -/
theorem gStableAt_edge (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ'0 : 0 < τ')
    (hτ' : τ' ≤ edgeTau τ₀ τ) {S : ℕ → Set ℂ} {N : ℕ} (hS : EdgeSizeOK τ₀ τ N)
    (D : SegDomAt τ S N) (hsub : ∀ w ∈ S N, |w.re - e| ≤ τ') :
    GStableAt B A τ S N (fun z => √(|z.re - e| + z.im)) (edgeC0 τ₀ τ) := by
  intro u hu δ hδ z hz hres
  have hN := hS.one_le
  have hτ := H.tau_pos
  have hzim := D.im_pos hN hz
  have hT := edgeTau_pos H.tau0_pos hτ
  have hT1 : edgeTau τ₀ τ ≤ 1 := (edgeTau_le H.tau0_pos hτ H.tau_le).trans H.tau_le
  have hmem := fun j => segPt_mem D hN hz j
  have key := edge_descent H hτ'0 hτ' hu hS (segPt τ N z) (fun j => δ (segPt τ N z j))
    (segJ τ N z) (segJ1 τ N e (edgeTau τ₀ τ / 32) z) segJ1_le
    (fun j => ⟨D.re_le _ (hmem j), hsub _ (hmem j), D.im_pos hN (hmem j), D.high _ (hmem j)⟩)
    (fun j => by rw [Real.rpow_neg_one]; exact D.im_inv _ (hmem j))
    (fun j _ => rfl) (fun j hj => (segPt_step hN hτ.le hzim.le hj).1.le)
    (fun j hj => segPt_dist hN hτ.le hzim.le hj) (segPt_top hN hS.top hzim.le)
    (fun j hj => segJ1_far hN hτ.le hS.top hzim.le (by linarith) hj)
    (fun hlt j hj hjJ => segJ1_near hN hτ.le hzim.le hS.mesh_le hlt hj hjJ)
    (fun hκ => segJ1_im hN hS.top hzim.le (by linarith) hκ)
    (fun j => (hres _ (segPt_mem_seg D hN hz j)).2.2)
    (fun j => (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).trans_le (hδ.1 _ (hmem j)).1)
    (fun j => (hδ.1 _ (hmem j)).2) (fun j hj => hδ.grid_mono D hN hτ.le hz hj)
  simpa only [segPt_last] using key

end Det

/-- Fixed edge regularity, matrix norm and aspect ratio parameters give a common
stability constant and size threshold on sufficiently narrow edge domains. -/
theorem stability_edge {τ τ₀ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ → τ₀ * n ≤ p → (p : ℝ) ≤ τ₀⁻¹ * n →
        ∀ e he τ' : ℝ, IsRegularEdge B A τ e he → 0 < τ' → τ' ≤ edgeTau τ₀ τ →
        ∀ S : ℕ → Set ℂ, SegDomAt τ S n → (∀ w ∈ S n, |w.re - e| ≤ τ') →
          GStableAt B A τ S n (fun z => √(|z.re - e| + z.im)) C0 := by
  obtain ⟨n0, hn0⟩ := exists_n0_edge h0 hτ hτ1
  refine ⟨edgeC0 τ₀ τ, le_max_left _ _, n0, ?_⟩
  intro n hn p B A hB hA hnA hnB hp1 hp2 e he τ' hR hτ'0 hτ' S D hsub
  have hS := hn0 n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hS.one_le
  have hy1 : τ₀ ≤ (Fintype.card (Fin p) : ℝ) / Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ hnpos]; exact hp1
  have hy2 : (Fintype.card (Fin p) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
    rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hnpos]; exact hp2
  have HE : EdgeData B A τ₀ τ e he :=
    ⟨hB, hA, h0, h01, hτ, hτ1.le, by rw [← norm_cx]; exact hnA, by rw [← norm_cx]; exact hnB,
      hy1, hy2, hR⟩
  exact gStableAt_edge HE hτ'0 hτ' hS D hsub

end AnisotropicLocalLaws
