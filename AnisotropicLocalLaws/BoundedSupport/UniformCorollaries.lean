import AnisotropicLocalLaws.BoundedSupport.UniformLaw

/-! # Uniform probability bounds and control-parameter scales

`TruncAvgAt.mono` enlarges an averaged error scale and preserves its probability bound.
`truncated_edge_uniform` gives uniform local laws and control-parameter bounds near edges.
`truncated_bulk_uniform` gives the corresponding result on regular bulk intervals.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Enlarging the averaged error scale preserves its probability bound. -/
theorem TruncAvgAt.mono {n : ℕ} {M : RowModel.{u} n} {ε D b b' : ℝ} {z : ℂ}
    (h : TruncAvgAt M ε D z b) (hb : b ≤ b') : TruncAvgAt M ε D z b' := by
  exact (measureReal_mono fun _ hω => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hω).trans h

/-- Almost surely equal random matrices have the same anisotropic and averaged tail bounds. -/
theorem TruncLawsAt.of_version {n : ℕ} {M : RowModel.{u} n} {ε D : ℝ} {z : ℂ}
    {Z' : M.Ω → Matrix (Fin n) (Fin M.p) ℝ} (hZ : Z' =ᵐ[M.μ] M.Z)
    (h : TruncLawsAt {M with Z := Z'} ε D z) : TruncLawsAt M ε D z := by
  constructor
  · intro x y
    refine (le_of_eq (measureReal_congr (eventuallyEqSet_iff.mpr ?_))).trans (h.1 x y)
    filter_upwards [hZ] with ω hω
    simp only [PsiM, hω]
  · refine (le_of_eq (measureReal_congr (eventuallyEqSet_iff.mpr ?_))).trans h.2
    filter_upwards [hZ] with ω hω
    simp only [PsiAvM, hω]

/-- Sequencewise anisotropic and averaged domination give the corresponding
finite-size tail bounds uniformly over spectral points at sufficiently large sizes. -/
theorem trunc_laws_at {s : ∀ n, RowModel.{u} n} {N : ℕ} {S : ℕ → Set ℂ}
    (h1 : ODomMat (fun n => (s n).μ) (fun n (u : DomLab N S n) ω =>
        Jmat (s n).B (s n).A u.1 ((s n).Z ω) - Pimat (s n).B (s n).A u.1 (mdet (s n).B (s n).A u.1))
      (fun n u _ => (s n).χ + PsiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (s n).B (s n).A u.1).im) n u))
    (h2 : SDom (fun n => (s n).μ) (fun n (u : DomLab N S n) ω =>
        ‖mn (s n).B (s n).A u.1 ((s n).Z ω) - mdet (s n).B (s n).A u.1‖)
      (fun n u _ => PsiAv (fun n (u : DomLab N S n) => u.1)
        (fun n u => infDist u.1.re (detEdges (s n).B (s n).A)) (fun n => (s n).χ) n u))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, N ≤ n → ∀ z ∈ S n, TruncLawsAt (s n) ε D z := by
  filter_upwards [h1 ε hε D hD, h2 ε hε D hD] with n a1 a2 hn z hz
  exact ⟨fun x y => a1 (⟨z, hn, hz⟩, x, y), a2 ⟨z, hn, hz⟩⟩

/-- Two-sided edge control-parameter bounds using the support-dependent scale `edgeX`. -/
def EdgePsiAt {n : ℕ} (M : RowModel.{u} n) (τ₀ τ e : ℝ) (z : ℂ) : Prop :=
  √(edgeClo τ₀ τ) * √(edgeX (detLaw M.B M.A) e z / ((n : ℝ) * z.im)) +
      ((n : ℝ) * z.im)⁻¹ ≤ PsiM M z ∧
    PsiM M z ≤ √(edgeCup τ₀ τ) * √(edgeX (detLaw M.B M.A) e z / ((n : ℝ) * z.im)) +
      ((n : ℝ) * z.im)⁻¹

/-- Two-sided bulk control-parameter bounds with fixed regularity lower bound `c₀`. -/
def BulkPsiAt {n : ℕ} (M : RowModel.{u} n) (τ₀ τ τ' c₀ : ℝ) (z : ℂ) : Prop :=
  bulkPsiLo τ₀ τ τ' c₀ * (√((n : ℝ) * z.im))⁻¹ ≤ PsiM M z ∧
    PsiM M z ≤ bulkPsiUp τ₀ τ' c₀ * (√((n : ℝ) * z.im))⁻¹

/-- Two-sided exterior control-parameter bounds with constants fixed by the parameters. -/
def ExteriorPsiAt {n : ℕ} (M : RowModel.{u} n) (τ₀ τ τ' : ℝ) (z : ℂ) : Prop :=
  extPsiLo τ₀ τ * ((√(n : ℝ))⁻¹ + ((n : ℝ) * z.im)⁻¹) ≤ PsiM M z ∧
    PsiM M z ≤ extPsiUp τ₀ τ' * ((√(n : ℝ))⁻¹ + ((n : ℝ) * z.im)⁻¹)

/-- At positive sizes, the finite-size class gives the upper and lower aspect ratio bounds. -/
theorem TruncAt.aspect_ratio {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ}
    (H : TruncAt M τ₀ C4 cχ) (hn : 1 ≤ n) :
    τ₀ ≤ (Fintype.card (Fin M.p) : ℝ) / Fintype.card (Fin n) ∧
      (Fintype.card (Fin M.p) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ hn0, div_le_iff₀ hn0]
  exact ⟨H.aspect_low, H.aspect⟩

/-- The finite-size deterministic bounds and edge regularity supply the edge data. -/
theorem TruncAt.edgeData {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ τ e he : ℝ}
    (H : TruncAt M τ₀ C4 cχ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR : IsRegularEdge M.B M.A τ e he) :
    EdgeData M.B M.A τ₀ τ e he :=
  ⟨H.symm_B, H.symm_A, h0, h01, hτ, hτ1, by rw [← norm_cx]; exact H.norm_A,
    by rw [← norm_cx]; exact H.norm_B, (H.aspect_ratio hn).1, (H.aspect_ratio hn).2, hR⟩

/-- Uniform anisotropic and averaged tail bounds near all regular support endpoints,
together with two-sided bounds for the edge control parameter. -/
theorem truncated_edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (e he : ℝ), IsRegularEdge M.B M.A τ e he → e ∈ detEdges M.B M.A →
        ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At e,
          TruncLawsAt M ε D z ∧ EdgePsiAt M τ₀ τ e z := by
  filter_upwards [trunc_bddLaw_strip_uniform (C4 := C4) (τA := τA) h0 h01 hc hτ le_rfl
    hτ1 hτ' hε hD, eventually_ge_atTop 1] with n hn hn1 M hM e he hR heE At z hz
  have hz' : z ∈ edgeStrip τ τ τA τ' (fun _ => At) (fun _ => e) n := by
    rw [edgeStrip_self]; exact hz
  have L := hn M hM e At (fun _ => ⟨he, hR⟩) z hz'
  have hχ : 0 ≤ M.χ := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hM.low
  have hk : infDist z.re (detEdges M.B M.A) ≤ |z.re - e| := by
    rw [← Real.dist_eq]; exact infDist_le_dist_of_mem heE
  refine ⟨⟨L.2.2, L.2.1.mono ?_⟩, ?_⟩
  · have hscale := sq_div_le_of_le (χ := M.χ) (g := √(|z.re - e| + z.im))
      (g' := √(infDist z.re (detEdges M.B M.A) + z.im)) hχ
      (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith))
    exact add_le_add hscale le_rfl
  · have E := hM.edgeData h0 h01.le hτ hτ1.le hn1 hR
    have hzE : z ∈ ThetaEdge τ τ' e := ⟨hz.1.2.1, hz.2, hz.1.1, hz.1.2.2.2.1⟩
    obtain ⟨h1, h2⟩ := E.im_two_sided hτ' hzE
    exact Psi_two_sided (fun _ (_ : Unit) => z) (fun _ _ => (mdet M.B M.A z).im) ()
      (by exact_mod_cast hn1) hz.1.1 (edgeClo_pos h0 hτ).le (edgeCup_pos hτ).le h1 h2

/-- Uniform anisotropic and averaged exterior tail bounds and two-sided control-parameter
bounds for the finite-size bounded support class. -/
theorem truncated_exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At,
        TruncLawsAt M ε D z ∧ ExteriorPsiAt M τ₀ τ τ' z := by
  have key := trunc_select (C4 := C4) h0 h01.le hc (X := Set ℝ) ∅
    (G := fun _ _ _ => True)
    (P := fun _ M At => ∀ z ∈ ThetaExtM M τ τA τ' At,
      TruncLawsAt M ε D z ∧ ExteriorPsiAt M τ₀ τ τ' z)
    (fun _ => trivial) fun s x hs _ => by
      have H := TruncAt.detSeq h0 h01 hs
      have T := TruncAt.truncAS hc hs
      obtain ⟨L1, L2, -, -, hsize⟩ := truncated_exterior_as (τA := τA) (Atoms := x)
        H.c23Seq hτ hτ1 h' h1' T.entriesAS T.up_ev
      filter_upwards [trunc_laws_at L1 L2 hε hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact ⟨hn hn1 z hz, hsize n ⟨z, hn1, hz⟩⟩
  filter_upwards [key] with n hn M hM At
  exact hn M At hM trivial

/-- Uniform anisotropic and averaged tail bounds and two-sided control-parameter
bounds on regular bulk intervals with the fixed positive lower bound. -/
theorem truncated_bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (l r : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l r τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l r,
          TruncLawsAt M ε D z ∧ BulkPsiAt M τ₀ τ τ' c₀ z := by
  have key := trunc_select (C4 := C4) h0 h01.le hc (X := (ℝ × ℝ) × Set ℝ) ((0, 0), ∅)
    (G := fun n M w => (ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2))
    (P := fun n M w => ∀ z ∈ ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2,
      TruncLawsAt M ε D z ∧ BulkPsiAt M τ₀ τ τ' c₀ z)
    (fun _ => by
      rintro ⟨z, hz⟩
      have h1 : (0 : ℝ) + τ' ≤ z.re := hz.2.1
      have h2 : z.re ≤ 0 - τ' := hz.2.2
      linarith)
    fun s x hs hG => by
      have H := (TruncAt.detSeq h0 h01 hs).modelSeq
      have T := TruncAt.truncAS hc hs
      obtain ⟨L1, L2, -, -, hsize⟩ := truncated_bulk_const (τA := τA)
        (Atoms := fun n => (x n).2) H hτ hτ1 h' h1' le_rfl hc₀
        (fun n _ => hG n) T.entriesAS.entries_clip T.up_ev
      let t : ∀ n, RowModel.{u} n := fun n => {s n with Z := (clipZ (fun n => (s n).χ)
        (fun n => (s n).Z) n)}
      have a := trunc_laws_at (s := t) L1 L2 hε hD
      filter_upwards [a, eventually_ge_atTop 1] with n hn hn1 z hz
      exact ⟨TruncLawsAt.of_version (T.entriesAS.clip_ae_eq n) (hn hn1 z hz),
        hsize n ⟨z, hn1, hz⟩⟩
  filter_upwards [key] with n hn M hM l r c hR hcl At
  exact hn M ((l, r), At) hM (fun _ => ⟨c, hR, hcl⟩)

end AnisotropicLocalLaws
