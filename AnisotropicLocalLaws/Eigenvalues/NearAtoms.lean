import AnisotropicLocalLaws.Eigenvalues.AtomInput

/-! # Uniform atom isolation and multiplicities

`norm_Z_uniform` gives a sample norm bound with a common threshold over the model class.
`rigGap` defines an atom isolation radius, and `rigEvent` specifies isolation and multiplicity
formulas at all atoms. `rigidity_atoms` bounds the failure probability of this event
under deterministic atom data and auxiliary comparison assumptions.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- Under fixed standing parameters, a common size threshold gives
`‖Z‖ ≤ covCZ τ₀ + 1` with high probability for every admissible model. -/
theorem norm_Z_uniform {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) :
    UWHP.{u} (fun _ M => ModelAt M τ₀ C4 cχ r) (fun _ M => {ω | ‖cx (M.Z ω)‖ ≤ covCZ τ₀ + 1}) := by
  refine model_uwhp h0 h01 hC4 hc hc2 r fun s H => ?_
  have hC1 := fun n => (H n).c1At
  have hS := model_c4Supp hc H
  have hp := fun n => (H n).aspect
  have h1 := trunc_close hC1 hS (by linarith : 0 < cχ / 4) (by linarith) hp
  have h2 := trunc_norm (K := covCZ τ₀) hC1 hS (by linarith : 0 < cχ / 4) (by linarith)
    (inv_nonneg.mpr h0.le) (by unfold covCZ; linarith) hp
  intro D hD
  filter_upwards [(h1.inter h2) D hD, eventually_ge_atTop 1] with n hn hn1
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨a1, a2⟩
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have a3 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by norm_num)
  set Zt := truncZ (fun n => (s n).μ) (fun n => (s n).Z) (fun n => (s n).χ) (cχ / 4) n ω
  have e : cx ((s n).Z ω) = cx Zt + cx ((s n).Z ω - Zt) := by ext i j; simp
  have a1' : ‖cx ((s n).Z ω - Zt)‖ ≤ (n : ℝ) ^ (-2 : ℝ) := a1
  have a2' : ‖cx Zt‖ ≤ covCZ τ₀ := a2
  change ‖cx ((s n).Z ω)‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add a2' (a1'.trans a3))

/-- The normalized rank excess parameter `τ₀³ τs²`. -/
noncomputable def rigTheta (τ₀ τs : ℝ) : ℝ := τ₀ ^ 3 * τs ^ 2

/-- The atom isolation radius `min{τs/2, τ₀τsλ₀/(2(1 + C₁²))}`, where
`λ₀ = covLam τ₀ (rigTheta τ₀ τs)` and `C₁ = covCZ τ₀ + 1`. -/
noncomputable def rigGap (τ₀ τs : ℝ) : ℝ :=
  atomGapConst τ₀ τs (covLam τ₀ (rigTheta τ₀ τs)) (covCZ τ₀ + 1)

theorem rigGap_pos {τ₀ τs : ℝ} (h0 : 0 < τ₀) (hs : 0 < τs) : 0 < rigGap τ₀ τs :=
  atomGapConst_pos _ h0 hs (by unfold covLam rigTheta; positivity)

/-- Simultaneously at all specified atoms γ, H has no other spectral point within c,
and `dim ker(H - γI) = kerDim B γ - rank A = pF({γ})`. -/
def rigEvent (c : ℝ) {n : ℕ} (M : RowModel.{u} n) (atoms : Finset ℝ) : Set M.Ω :=
  {ω | ∀ γ ∈ atoms, spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) ∩ Ioo (γ - c) (γ + c) = {γ} ∧
    (kerDim ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) γ : ℝ) = kerDim M.B γ - M.A.rank ∧
    (kerDim ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) γ : ℝ) = M.p * (detLaw M.B M.A).real {γ}}

/-- Auxiliary comparison and deterministic atom data give a common size threshold for
simultaneous atom isolation and multiplicity formulas over all admissible models. -/
theorem rigidity_atoms {τ₀ C4 cχ τ τs Cm ε₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hs : 0 < τs) (hs1 : τs ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hCm : 0 ≤ Cm) (hε : 0 < ε₀) (hε2 : ε₀ < cχ / 4)
    (hτC : (τ₀ / 2)⁻¹ + (τ₀ / 2)⁻¹ * (covCZ (τ₀ / 2) + 1) ^ 2 ≤ τ⁻¹)
    (hcomp : CompInput.{u} (τ₀ / 2) C4 (cχ / 2) (covThr τ₀ r) τ (covLam τ₀ (rigTheta τ₀ τs)) Cm ε₀)
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (H : ModelAt M τ₀ C4 cχ r) (atoms : Finset ℝ)
      (ι : Type v) (l u : ι → ℝ), AtomInput H.symm_A M.B τs atoms l u →
      M.μ.real (rigEvent (rigGap τ₀ τs) M atoms)ᶜ ≤ (n : ℝ) ^ (-D) := by
  have hθ : 0 < rigTheta τ₀ τs := by unfold rigTheta; positivity
  have hθ1 : rigTheta τ₀ τs ≤ 1 := by
    unfold rigTheta
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0.le h01)).trans
      (pow_le_one₀ hs.le hs1)
  filter_upwards [compressed_covariance h0 h01 hC4 hc hc2 hθ hθ1 hτ hτ1 hCm hε hε2 hτC hcomp
      (by linarith : 0 < D + 2), norm_Z_uniform (r := r) h0 h01 hC4 hc hc2 (D + 2) (by linarith),
    eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (τ₀⁻¹ + 1)]
    with n h1 h2 hn1 hbig M H atoms ι l u HI
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp' : (0 : ℝ) < M.p := (mul_pos h0 hn').trans_le H.aspect_low
  have hp1 : 0 < M.p := by exact_mod_cast hp'
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nonempty (Fin M.p) := ⟨⟨0, hp1⟩⟩
  have hy : (Fintype.card (Fin M.p) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
    rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hn']; exact H.aspect
  have hgap := fun γ (hγ : γ ∈ atoms) =>
    HI.gaps hs h0 H.norm_A (h0.trans_le (H.norm_A_low hn1)) hy hγ
  choose P hP using fun γ => KerProj.exists_of_symm H.symm_B γ
  obtain ⟨U, Ar, hf⟩ := exists_rankFactor H.symm_A
  set lam := covLam τ₀ (rigTheta τ₀ τs) with hlam
  have hl : 0 < lam := by rw [hlam]; unfold covLam; positivity
  set G : ℝ → Set M.Ω := fun γ =>
    {ω | ∀ x ∈ spectrum ℝ (Uᵀ * M.Z ω * P γ * (M.Z ω)ᵀ * U), lam ≤ x} with hG
  have hGb : ∀ γ ∈ atoms, M.μ.real (G γ)ᶜ ≤ (n : ℝ) ^ (-(D + 2)) := fun γ hγ => by
    obtain ⟨-, -, g3, g4⟩ := hgap γ hγ
    refine h1 M H.toZ M.A.rank U (P γ) g4 hf.isom (hP γ).symm (hP γ).idem ?_
    rw [kerProj_rank (hP γ)]
    simpa [rigTheta] using g3
  have hsub : (rigEvent (rigGap τ₀ τs) M atoms)ᶜ ⊆
      (⋃ γ ∈ atoms, (G γ)ᶜ) ∪ {ω | ‖cx (M.Z ω)‖ ≤ covCZ τ₀ + 1}ᶜ := by
    intro ω hω
    by_contra hcon
    rw [mem_union, not_or, mem_iUnion₂, notMem_compl_iff] at hcon
    obtain ⟨c1, c2⟩ := hcon
    refine hω fun γ hγ => ?_
    have c3 : ω ∈ G γ := by
      by_contra h
      exact c1 ⟨γ, hγ, h⟩
    obtain ⟨g1, g2, -, -⟩ := hgap γ hγ
    have h5 := atom_rigidity (Z := M.Z ω) (τs := τs) H.symm_B H.symm_A (hP γ) hf h0 h01 hs
      Fintype.card_pos Fintype.card_pos rfl hy g1 g2 (HI.supp.atom_pos γ hγ) (HI.atom_multiplicity hγ).2 hl
      ⟨c3, c2⟩
    rw [Fintype.card_fin] at h5
    exact h5
  have hcard : (atoms.card : ℝ) ≤ τ₀⁻¹ * n := by
    have := HI.card_le
    rw [Fintype.card_fin] at this
    exact this.trans H.aspect
  have hq : 0 ≤ (n : ℝ) ^ (-(D + 2)) := Real.rpow_nonneg hn'.le _
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  calc M.μ.real (rigEvent (rigGap τ₀ τs) M atoms)ᶜ
      ≤ ∑ γ ∈ atoms, M.μ.real (G γ)ᶜ + M.μ.real {ω | ‖cx (M.Z ω)‖ ≤ covCZ τ₀ + 1}ᶜ :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_biUnion_finset_le _ _) le_rfl))
    _ ≤ atoms.card * (n : ℝ) ^ (-(D + 2)) + (n : ℝ) ^ (-(D + 2)) := by
        refine add_le_add ?_ (h2 M H)
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hGb
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(D + 2)) := by
        rw [← add_one_mul]
        refine mul_le_mul_of_nonneg_right ?_ hq
        nlinarith
    _ = (n : ℝ) ^ (-D) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn']; congr 1; push_cast; ring

end AnisotropicLocalLaws
