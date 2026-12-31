import AnisotropicLocalLaws.Edge.EdgeMass
import AnisotropicLocalLaws.Eigenvalues.NearAtoms
import AnisotropicLocalLaws.LocalLaw.AveragedAllEdges

/-! # Uniform atom rigidity from comparison

`GreenAux` specifies resolvent comparison for auxiliary model sequences.
`compInput_of_green` obtains a comparison error bound for truncated entries.
`SuppInput` collects deterministic support and atom formulas.
`rigidity_atoms_uniform` gives a common probability threshold for atom rigidity
under comparison, support and regularity assumptions.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-! ### Comparison on auxiliary domains -/

/-- Resolvent comparison on exterior domains without an atom exclusion set,
for every model sequence satisfying the standing assumptions with fixed parameters. -/
def GreenAux (t τ' ε : ℝ) : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (C4 cχ : ℝ), ModelSeq μ p B A Z χ t C4 cχ →
    GreenExt.{u} p B A (fun _ => ∅) τ' 1 ε

/-- A sequence of models of the class `ModelAt` satisfies `ModelSeq`. -/
theorem modelSeq_of_modelAt {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hC4 : 0 < C4) (hc : 0 < cχ) {s : ∀ n, RowModel.{u} n} (H : ∀ n, ModelAt (s n) τ₀ C4 cχ r) :
    ModelSeq (fun n => (s n).μ) (fun n => (s n).p) (fun n => (s n).B) (fun n => (s n).A)
      (fun n => (s n).Z) (fun n => (s n).χ) τ₀ C4 cχ :=
  ⟨h0, h01, hC4, fun n => (H n).symm_B, fun n => (H n).symm_A, fun n => (H n).c1At,
    fun n => (H n).norm_A_low, fun n => (H n).norm_A, fun n => (H n).norm_B,
    fun n => (H n).aspect_low, fun n => (H n).aspect, model_c4Supp hc H⟩

/-- Exterior resolvent comparison for auxiliary sequences gives CompInput for truncated
entries, with comparison constant `max 1 (2√(16C4))`. -/
theorem compInput_of_green {t C4 cχ τ τ' ε₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < t) (h01 : t < 1)
    (hC4 : 0 < C4) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h' : 0 < τ') (h1' : τ' < 1)
    (hε : 0 < ε₀) (hε2 : ε₀ < cχ / 2) (G : GreenAux.{u} t τ' (τ / 16)) :
    CompInput.{u} t C4 cχ r τ τ' (max 1 (2 * √(16 * C4))) ε₀ := by
  intro s Hs
  have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
  have key := comparison_general_ext (τA := 1) (Atoms := fun _ => ∅) H
    (SuppEv.of_trunc H.c1 H.c4 hC4.le hε hε2) (by linarith : 0 < τ / 16) (by linarith) h' h1'
    (G _ _ _ _ _ _ _ _ _ H)
  have hi : τ⁻¹ ≤ (τ / 16)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  intro ε hε D hD
  filter_upwards [key ε hε D hD] with n hn w
  obtain ⟨z, hz⟩ := w
  refine hn ⟨z, hz.1, ⟨outEps_im_pos hz, hz.2.1.trans hi, hz.2.2.2.1, hz.2.2.2.2.trans hi,
    fun a ha => absurd ha (Set.notMem_empty a)⟩, fun x hx => ?_⟩
  rw [← Real.dist_eq]
  exact hz.2.2.1.trans (Metric.infDist_le_dist_of_mem hx)

/-- The exterior domain parameter with inverse `t⁻¹ + t⁻¹(CZ + 1)²`, where `t = τ₀/2`. -/
noncomputable def covTau (τ₀ : ℝ) : ℝ :=
  ((τ₀ / 2)⁻¹ + (τ₀ / 2)⁻¹ * (covCZ (τ₀ / 2) + 1) ^ 2)⁻¹

theorem covTau_mem {τ₀ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) : 0 < covTau τ₀ ∧ covTau τ₀ ≤ 1 := by
  have h1 : 1 ≤ (τ₀ / 2)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have h2 : 0 ≤ (τ₀ / 2)⁻¹ * (covCZ (τ₀ / 2) + 1) ^ 2 := by positivity
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- Exterior resolvent comparison for the auxiliary models at separation
`covLam τ₀ (rigTheta τ₀ τs)`, using model constant τ₀/2. -/
def GreenCompressed (τ₀ τs : ℝ) : Prop :=
  GreenAux.{u} (τ₀ / 2) (covLam τ₀ (rigTheta τ₀ τs)) (covTau τ₀ / 16)

theorem rigLam_mem {τ₀ τs : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hs : 0 < τs) (hs1 : τs ≤ 1) :
    0 < covLam τ₀ (rigTheta τ₀ τs) ∧ covLam τ₀ (rigTheta τ₀ τs) < 1 := by
  have hθ : 0 < rigTheta τ₀ τs := by unfold rigTheta; positivity
  have hθ1 : rigTheta τ₀ τs ≤ 1 := by
    unfold rigTheta
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0.le h01)).trans
      (pow_le_one₀ hs.le hs1)
  have h1 : rigTheta τ₀ τs ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  have h2 : τ₀ * rigTheta τ₀ τs ^ 2 ≤ 1 := (mul_le_of_le_one_right h0.le h1).trans h01
  have h3 : 0 < τ₀ * rigTheta τ₀ τs ^ 2 := by positivity
  unfold covLam
  constructor <;> linarith

/-! ### Support and atom assumptions -/

section Supp
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- Support decomposition and scalar denominator bounds, the atom mass formula,
and an integral representation of the scalar correction by a finite measure
carried by the interval components with a specified mass bound. -/
structure SuppInput {A : Matrix n n ℝ} (hA : Aᵀ = A) (B : Matrix p p ℝ) (atoms : Finset ℝ) {ι : Type*}
    (l u : ι → ℝ) : Prop where
  supp : ModelSupp hA B atoms l u
  R1 : ∀ E : ℝ, (detLaw B A).real {E} =
    (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0
  rep : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ t ∂ν, ∃ k, t ∈ Icc (l k) (u k)) ∧
    ν.real univ ≤ (Fintype.card p : ℝ) / Fintype.card n / Fintype.card n *
      ∑ i, eigList hA i ^ 2 ∧
    ∀ x, OffSupp atoms l u x → phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) =
        (Fintype.card n : ℝ)⁻¹ * A.trace - stj ν x

/-- Regular edge data at every component endpoint adds atom separation to SuppInput,
giving AtomInput at scale `edgeTau τ₀ τ`. -/
theorem SuppInput.atomInput {A : Matrix n n ℝ} {hA : Aᵀ = A} {B : Matrix p p ℝ} {τ₀ τ : ℝ} {atoms : Finset ℝ}
    {ι : Type*} {l u : ι → ℝ} (H : SuppInput hA B atoms l u)
    (hE : ∀ e : Bool × ι, ∃ he, EdgeData B A τ₀ τ (endPt l u e) he) :
    AtomInput hA B (edgeTau τ₀ τ) atoms l u := by
  have key : ∀ e : Bool × ι, ∀ g ∈ atoms, edgeTau τ₀ τ < |endPt l u e - g| := fun e g hg => by
    obtain ⟨he, h⟩ := hE e
    by_contra hcon
    have h1 := h.no_atom (x := g) (by rw [abs_sub_comm]; exact not_lt.mp hcon)
    exact absurd h1 (H.supp.atom_pos g hg).ne'
  exact ⟨H.supp, fun k g hg => ⟨key (false, k) g hg, key (true, k) g hg⟩, H.R1, H.rep⟩

end Supp

/-- One model of the class with a regular edge gives `EdgeData`. -/
theorem ModelAt.edgeData {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ τ e he : ℝ} {r : ℝ → ℝ → ℕ}
    (H : ModelAt M τ₀ C4 cχ r) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hR : IsRegularEdge M.B M.A τ e he) : EdgeData M.B M.A τ₀ τ e he := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨H.symm_B, H.symm_A, h0, h01, hτ, hτ1, by rw [← norm_cx]; exact H.norm_A,
    by rw [← norm_cx]; exact H.norm_B, ?_, ?_, hR⟩
  · rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ hn0]; exact H.aspect_low
  · rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hn0]; exact H.aspect

/-! ### Uniform atom rigidity -/

/-- The atom isolation radius `rigGap τ₀ (edgeTau τ₀ τ)`. -/
noncomputable def rigCA (τ₀ τ : ℝ) : ℝ := rigGap τ₀ (edgeTau τ₀ τ)

theorem rigCA_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < rigCA τ₀ τ :=
  rigGap_pos h0 (edgeTau_pos h0 hτ)

/-- Under auxiliary resolvent comparison, a common size threshold bounds the failure
probability of simultaneous atom isolation and multiplicity formulas for all models
with the same standing parameters, support assumptions and regular endpoints. -/
theorem rigidity_atoms_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (G : GreenCompressed.{u} τ₀ (edgeTau τ₀ τ)) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (H : ModelAt M τ₀ C4 cχ r) (atoms : Finset ℝ)
      (ι : Type v) (l u : ι → ℝ), SuppInput H.symm_A M.B atoms l u →
      (∀ e : Bool × ι, ∃ he, IsRegularEdge M.B M.A τ (endPt l u e) he) →
      M.μ.real (rigEvent (rigCA τ₀ τ) M atoms)ᶜ ≤ (n : ℝ) ^ (-D) := by
  have hs := edgeTau_pos h0 hτ
  have hs1 := (edgeTau_le h0 hτ hτ1).trans hτ1
  obtain ⟨t0, t1⟩ := covTau_mem h0 h01
  obtain ⟨m0, m1⟩ := rigLam_mem h0 h01 hs hs1
  have hcomp : CompInput.{u} (τ₀ / 2) C4 (cχ / 2) (covThr τ₀ r) (covTau τ₀)
      (covLam τ₀ (rigTheta τ₀ (edgeTau τ₀ τ))) (max 1 (2 * √(16 * C4))) (cχ / 8) :=
    compInput_of_green (by linarith) (by linarith) (by linarith) (by linarith) t0 t1 m0 m1
      (by linarith) (by linarith) G
  filter_upwards [rigidity_atoms.{u, v} h0 h01 hC4 hc hc2 hs hs1 t0 t1
    (zero_le_one.trans (le_max_left _ _)) (by linarith) (by linarith)
    (by rw [covTau, inv_inv]) hcomp hD, eventually_ge_atTop 1] with n hn hn1 M H atoms ι l u hS hR
  exact hn M H atoms ι l u (hS.atomInput fun e => by
    obtain ⟨he, h⟩ := hR e
    exact ⟨he, H.edgeData h0 h01 hτ hτ1 hn1 h⟩)

section Seq
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The standing tail assumptions force the support decay exponent to be at most one half. -/
theorem EntryTailControl.c_le (H : EntryTailControl μ p Z χ cχ) : cχ ≤ 1 / 2 := by
  have h := (H.low 2).trans (H.high 2)
  have h2 := (Real.rpow_le_rpow_left_iff (x := ((2 : ℕ) : ℝ)) (by norm_num)).mp h
  linarith

/-- A model sequence satisfies ModelAt at every size with fourth moment constant
`max C4 1` and a suitable tail threshold function. -/
theorem ModelSeq.exists_modelAt (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) :
    ∃ r : ℝ → ℝ → ℕ, ∀ n, ModelAt (RowModel.mk (n := n) (Ω n) (μ n) (p n) (B n) (A n) (Z n) (χ n))
      τ₀ (max C4 1) cχ r := by
  obtain ⟨r, hr⟩ := sDom_iff_exists_at.mp H.c4.supp
  refine ⟨r, fun n => ⟨H.symm_B n, H.symm_A n, fun a b => ((H.c1 n).entry a b).meas,
    fun a b => ((H.c1 n).entry a b).int4, fun a b => ((H.c1 n).entry a b).mean,
    fun a b => ((H.c1 n).entry a b).var, fun a b => ((H.c1 n).entry a b).fourth.trans ?_,
    (H.c1 n).indep, (H.c1 n).ident, H.norm_A_low n, H.norm_A n, H.norm_B n, H.aspect_low n,
    H.aspect n, H.c4.low n, H.c4.high n, hr n⟩⟩
  exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

end Seq

end AnisotropicLocalLaws
