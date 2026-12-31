import AnisotropicLocalLaws.Stability.Segments

/-! # Transferring local laws from height levels to spectral domains

`SDom.of_lift` and `ODomMat.of_lift` transfer domination through matching indices.
`DomLaw` collects the anisotropic and two averaged local-law estimates on a domain.
`law_of_levels` transfers those estimates from all height levels to the domain.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Transfer
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- If for large `n` every label `u` has a label `v` of the second family with the same `ξ` and
`ζ`, then `≺` passes from the second family to the first. -/
theorem SDom.of_lift {U U' : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ} {ξ' ζ' : ∀ n, U' n → Ω n → ℝ}
    (h : SDom μ ξ' ζ')
    (hl : ∀ᶠ n : ℕ in atTop, ∀ u : U n, ∃ v : U' n, ξ' n v = ξ n u ∧ ζ' n v = ζ n u) :
    SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD, hl] with n h1 h2 u
  obtain ⟨v, e1, e2⟩ := h2 u
  have := h1 v
  rwa [e1, e2] at this

theorem ODomMat.of_lift {U U' I : ℕ → Type*} [∀ n, Fintype (I n)]
    {X : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ} {X' : ∀ n, U' n → Ω n → Matrix (I n) (I n) ℂ}
    {ζ : ∀ n, U n → Ω n → ℝ} {ζ' : ∀ n, U' n → Ω n → ℝ} (h : ODomMat μ X' ζ')
    (hl : ∀ᶠ n : ℕ in atTop, ∀ u : U n, ∃ v : U' n, X' n v = X n u ∧ ζ' n v = ζ n u) :
    ODomMat μ X ζ := by
  refine SDom.of_lift h (hl.mono fun n hn u => ?_)
  obtain ⟨v, e1, e2⟩ := hn u.1
  exact ⟨(v, u.2), by simp only [e1], by simp only [e2]⟩

variable {U U' : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The model on a family of labels gives the model on any reindexed family. -/
theorem Model.comap (H : Model μ p B A Z z φ K) (f : ∀ n, U' n → U n) :
    Model μ p B A Z (fun n u => z n (f n u)) (fun n u => φ n (f n u)) K where
  one_le := H.one_le
  pos n u := H.pos n (f n u)
  symm_B := H.symm_B
  symm_A := H.symm_A
  aspect := H.aspect
  aspect_low := H.aspect_low
  norm_A := H.norm_A
  norm_B := H.norm_B
  im_z n u := H.im_z n (f n u)
  norm_z n u := H.norm_z n (f n u)
  phi_nonneg n u := H.phi_nonneg n (f n u)
  norm_M n u := H.norm_M n (f n u)
  norm_R n u := H.norm_R n (f n u)
  norm_Z := H.norm_Z
  close := by
    have h := H.close
    unfold ODomMat at *
    exact h.comp (fun n (v : U' n × (Ix p n → ℝ) × (Ix p n → ℝ)) => (f n v.1, v.2))

/-- The exponent `c_χ` of `Entries` may be replaced by any positive number. -/
theorem Entries.withExp {χ : ℕ → ℝ} {C4 cχ : ℝ} (E : Entries μ p Z χ C4 cχ) {c' : ℝ}
    (h : 0 < c') : Entries μ p Z χ C4 c' :=
  { E with c_pos := h }

end Transfer

/-- A positive height exponent can be chosen so that the level spacing and entry
bound satisfy the stated smallness inequalities for sufficiently large sizes. -/
theorem slab_exponent {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c) {χ : ℕ → ℝ}
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ 6 * δ₀ < min c (τ / 2) - 4 * δ₀ ∧
      ∀ᶠ n : ℕ in atTop, (1 + (n : ℝ) ^ δ₀) * χ n ≤ (n : ℝ) ^ (-δ₀) := by
  have hm : 0 < min c (τ / 2) := lt_min hc (by positivity)
  have hmc := min_le_left c (τ / 2)
  refine ⟨min c (τ / 2) / 11, by positivity, by linarith, ?_⟩
  set δ := min c (τ / 2) / 11 with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hχ, eventually_le_rpow 2 (by linarith : (0 : ℝ) < c - 2 * δ),
    eventually_one_le_natCast] with n h1 h2 hn
  have h0 : (0 : ℝ) < n := by linarith
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn hδ0.le
  have hcp : 0 < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos h0 _
  calc (1 + (n : ℝ) ^ δ) * χ n ≤ (1 + (n : ℝ) ^ δ) * (n : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ (2 * (n : ℝ) ^ δ) * (n : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right (by linarith) hcp.le
    _ ≤ ((n : ℝ) ^ (c - 2 * δ) * (n : ℝ) ^ δ) * (n : ℝ) ^ (-c) := by gcongr
    _ = (n : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring

/-- Every point of the domain is a label of the level `k = ⌈1/δ₀⌉`, for `n ≥ M`. -/
theorem exists_lev_top {τ : ℝ} (hτ : 0 ≤ τ) {S : ℕ → Set ℂ} (V : VertDom τ S) {δ₀ : ℝ}
    (hδ : 0 < δ₀) {N M : ℕ} (hM : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ u : DomLab N S n, ∃ v : Lev M S δ₀ ⌈1 / δ₀⌉₊ n, v.1 = u.1 := by
  filter_upwards [eventually_ge_atTop M] with n hn u
  refine exists_lev hδ.le hM hn ?_
  rw [slabGe_top hτ V hδ.le (hM.trans hn)]
  · exact u.2.2
  · have := Nat.le_ceil (1 / δ₀)
    rwa [div_le_iff₀ hδ] at this

section Laws
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}

/-- Anisotropic error of size `χ + PsiT` and two averaged error bounds on the spectral
domain, one using the improved profile and one using the explicit stability scale. -/
def DomLaw (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (g : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
    SDom μ (fun n (u : DomLab N S n) ω =>
          ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
        (fun n u _ =>
          PhiT (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im)
              (fun n u => χ n + PsiT (fun n (u : DomLab N S n) => u.1)
                (fun n u => (mdet (B n) (A n) u.1).im) n u) χ n u ^ 2 /
            (g n u.1 + PhiT (fun n (u : DomLab N S n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im)
              (fun n u => χ n + PsiT (fun n (u : DomLab N S n) => u.1)
                (fun n u => (mdet (B n) (A n) u.1).im) n u) χ n u)) ∧
      SDom μ (fun n (u : DomLab N S n) ω =>
          ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
        (fun n u _ => χ n ^ 2 / (g n u.1 + χ n) + ((n : ℝ) * u.1.im)⁻¹) ∧
      ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
          Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
        (fun n u _ => χ n + PsiT (fun n (u : DomLab N S n) => u.1)
          (fun n u => (mdet (B n) (A n) u.1).im) n u)

/-- **From the slabs to the domain**: the three conclusions of `Model.local_law_slabs` on every
level `𝒮^{≥k}` give them on `𝒮`. The function `g` is given on `ℂ`. -/
theorem law_of_levels {χ : ℕ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {S : ℕ → Set ℂ} (V : VertDom τ S) {δ₀ : ℝ}
    (hδ : 0 < δ₀) {N M : ℕ} (hM : 1 ≤ M) (g : ℕ → ℂ → ℝ)
    (h : ∀ k, SDom μ (fun n (u : Lev M S δ₀ k n) ω =>
          ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
        (fun n u _ =>
          PhiT (fun n (u : Lev M S δ₀ k n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im)
              (fun n u => χ n + PsiT (fun n (u : Lev M S δ₀ k n) => u.1)
                (fun n u => (mdet (B n) (A n) u.1).im) n u) χ n u ^ 2 /
            (g n u.1 + PhiT (fun n (u : Lev M S δ₀ k n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im)
              (fun n u => χ n + PsiT (fun n (u : Lev M S δ₀ k n) => u.1)
                (fun n u => (mdet (B n) (A n) u.1).im) n u) χ n u)) ∧
      SDom μ (fun n (u : Lev M S δ₀ k n) ω =>
          ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
        (fun n u _ => χ n ^ 2 / (g n u.1 + χ n) + ((n : ℝ) * u.1.im)⁻¹) ∧
      ODomMat μ (fun n (u : Lev M S δ₀ k n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
          Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
        (fun n u _ => χ n + PsiT (fun n (u : Lev M S δ₀ k n) => u.1)
          (fun n u => (mdet (B n) (A n) u.1).im) n u)) :
    DomLaw μ p B A Z χ g N S := by
  obtain ⟨h1, h2, h3⟩ := h ⌈1 / δ₀⌉₊
  have hl := exists_lev_top hτ V hδ (N := N) hM
  refine ⟨SDom.of_lift h1 (hl.mono fun n hn u => ?_), SDom.of_lift h2 (hl.mono fun n hn u => ?_),
    ODomMat.of_lift h3 (hl.mono fun n hn u => ?_)⟩
  all_goals
    obtain ⟨v, hv⟩ := hn u
    refine ⟨v, ?_, ?_⟩ <;> simp only [PhiT, PsiT, rr, rho2, nrho, hv]

end Laws

end AnisotropicLocalLaws
