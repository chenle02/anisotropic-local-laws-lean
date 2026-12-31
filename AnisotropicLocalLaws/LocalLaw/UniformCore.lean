import AnisotropicLocalLaws.Dyson.SupportConsistency
import AnisotropicLocalLaws.LocalLaw.FullSpectrum
import AnisotropicLocalLaws.LocalLaw.Main

/-! # Probability bounds at one size and uniform model selection

`BothLaws` combines the anisotropic and averaged probability bounds at one point.
`ULaws` expresses these estimates uniformly over models and spectral domains.
`uLaws_iff` gives their common-threshold formulation.
`model_select_data` turns eventual sequencewise statements into uniform bounds
for models with additional admissible data.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-! ### The two estimates for one model -/

/-- The control scale `Ψ(z) = √(Im m(z)/(nη)) + 1/(nη)` for a model at one size. -/
noncomputable def PsiM {n : ℕ} (M : RowModel.{u} n) (z : ℂ) : ℝ :=
  √((n : ℝ)⁻¹ * ((mdet M.B M.A z).im / z.im)) + ((n : ℝ) * z.im)⁻¹

/-- The probability that the bilinear error on real vectors exceeds
`n^ε (χ + Ψ(z)) ‖x‖ ‖y‖` is at most n⁻ᴰ. -/
def AnisoBound {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ)
    (x y : Idx (Fin M.p) (Fin n) → ℝ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + PsiM M z) * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (Jmat M.B M.A z (M.Z ω) -
        Pimat M.B M.A z (mdet M.B M.A z)).mulVec (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D)

/-- The probability that the averaged error exceeds `n^ε/(nη)` is at most n⁻ᴰ. -/
def AvgBound {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * ((n : ℝ) * z.im)⁻¹ <
      ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤ (n : ℝ) ^ (-D)

/-- Both estimates at the point `z`: the anisotropic one for all real vectors, and the averaged
one. -/
def BothLaws {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) : Prop :=
  (∀ x y, AnisoBound M ε D z x y) ∧ AvgBound M ε D z

/-! ### The spectral domains at one size -/

/-- The exterior domain for one model and a specified excluded atom set. -/
def ThetaExtM {n : ℕ} (M : RowModel.{u} n) (τ τA τ' : ℝ) (At : Set ℝ) : Set ℂ :=
  ThetaOutN τ τA τ' (fun _ => At) (fun _ => (detLaw M.B M.A).support) n

/-- The edge domain at size n around x, with a specified excluded atom set. -/
def ThetaEdgeM (n : ℕ) (τ τA τ' : ℝ) (At : Set ℝ) (x : ℝ) : Set ℂ :=
  ThetaEdgeN τ τA τ' (fun _ => At) (fun _ => x) n

/-- The bulk domain at size n for `(l, r)`, with a specified excluded atom set. -/
def ThetaBulkM (n : ℕ) (τ τA τ' : ℝ) (At : Set ℝ) (l r : ℝ) : Set ℂ :=
  ThetaBulkN τ τA τ' (fun _ => At) (fun _ => l) (fun _ => r) n

/-- The full spectral domain for one model with its deterministic atoms excluded. -/
def ThetaAllM {n : ℕ} (M : RowModel.{u} n) (τ τA : ℝ) : Set ℂ :=
  ThetaAll τ τA (fun _ => (detAtoms M.B M.A : Set ℝ)) n

/-! ### The form `USDom` -/

/-- **The labels of a family of spectral domains**: a datum `dat` with the property `G` (an edge,
an interval, a set of atoms) and a point `pt` of its domain `S dat`. -/
structure SpecLab {X : Type v} (G : X → Prop) (S : X → Set ℂ) : Type v where
  /-- The datum that selects the domain. -/
  dat : X
  /-- The spectral parameter. -/
  pt : ℂ
  adm : G dat
  mem : pt ∈ S dat

/-- Uniform stochastic domination of the bilinear error at scale χ + Ψ and the
averaged error at scale `1/(nη)`, over admissible models, data, points, and real vectors. -/
def ULaws (Adm : ∀ n, RowModel.{u} n → Prop) {X : Type v} (G : ∀ n, RowModel.{u} n → X → Prop)
    (S : ∀ n, RowModel.{u} n → X → Set ℂ) : Prop :=
  USDom Adm (U := fun n M => SpecLab (G n M) (S n M) × (Idx (Fin M.p) (Fin n) → ℝ) ×
        (Idx (Fin M.p) (Fin n) → ℝ))
      (fun _ M u ω => ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (Jmat M.B M.A u.1.pt (M.Z ω) -
        Pimat M.B M.A u.1.pt (mdet M.B M.A u.1.pt)).mulVec (fun a => (u.2.2 a : ℂ))‖)
      (fun _ M u _ => (M.χ + PsiM M u.1.pt) * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2))) ∧
    USDom Adm (U := fun n M => SpecLab (G n M) (S n M))
      (fun _ M u ω => ‖mn M.B M.A u.pt (M.Z ω) - mdet M.B M.A u.pt‖)
      (fun n _ u _ => ((n : ℝ) * u.pt.im)⁻¹)

/-- `ULaws` is the statement with one threshold: for all `ε, D > 0` there is `n₀` such that for
all `n ≥ n₀`, all models of the class, all admissible data and all points of the domain both
bounds hold. -/
theorem uLaws_iff {Adm : ∀ n, RowModel.{u} n → Prop} {X : Type v}
    {G : ∀ n, RowModel.{u} n → X → Prop} {S : ∀ n, RowModel.{u} n → X → Set ℂ} :
    ULaws Adm G S ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop,
      ∀ M : RowModel.{u} n, Adm n M → ∀ x, G n M x → ∀ z ∈ S n M x, BothLaws M ε D z := by
  constructor
  · rintro ⟨h1, h2⟩ ε hε D hD
    filter_upwards [h1 ε hε D hD, h2 ε hε D hD] with n a1 a2 M hM x hx z hz
    exact ⟨fun v w => a1 M hM (⟨x, z, hx, hz⟩, v, w), a2 M hM ⟨x, z, hx, hz⟩⟩
  · intro h
    refine ⟨fun ε hε D hD => ?_, fun ε hε D hD => ?_⟩
    · filter_upwards [h ε hε D hD] with n hn M hM u
      exact (hn M hM u.1.dat u.1.adm u.1.pt u.1.mem).1 u.2.1 u.2.2
    · filter_upwards [h ε hε D hD] with n hn M hM u
      exact (hn M hM u.dat u.adm u.pt u.mem).2

/-! ### Sequences of models and their members -/

/-- From the two estimates for a sequence of models, on the points of `S n` for `n ≥ N`, to the
estimates for its members: for all large `n`. -/
theorem bothLaws_of_seq {s : ∀ n, RowModel.{u} n} {N : ℕ} {S : ℕ → Set ℂ}
    (h1 : ODomMat (fun n => (s n).μ) (fun n (u : DomLab N S n) ω =>
        Jmat (s n).B (s n).A u.1 ((s n).Z ω) - Pimat (s n).B (s n).A u.1 (mdet (s n).B (s n).A u.1))
      (fun n u _ => (s n).χ + PsiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (s n).B (s n).A u.1).im) n u))
    (h2 : SDom (fun n => (s n).μ) (fun n (u : DomLab N S n) ω =>
        ‖mn (s n).B (s n).A u.1 ((s n).Z ω) - mdet (s n).B (s n).A u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹)) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, N ≤ n → ∀ z ∈ S n, BothLaws (s n) ε D z := by
  filter_upwards [h1 ε hε D hD, h2 ε hε D hD] with n a1 a2 hn z hz
  exact ⟨fun x y => a1 (⟨z, hn, hz⟩, x, y), a2 ⟨z, hn, hz⟩⟩

/-! ### The constants of the class -/

section Class
variable {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}

/-- At positive size, the variance and fourth moment assumptions imply `C4 ≥ 1`. -/
theorem ModelAt.one_le_C4_of_size (H : ModelAt M τ₀ C4 cχ r) (h0 : 0 < τ₀) (hn : 1 ≤ n) :
    1 ≤ C4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < M.p := (mul_pos h0 hn').trans_le H.aspect_low
  have hp1 : 0 < M.p := by exact_mod_cast hp'
  exact (H.c1At.entry ⟨0, hn⟩ ⟨0, hp1⟩).one_le hn

/-- At size n ≥ 2, the lower and upper bounds on χ imply `cχ ≤ 1/2`. -/
theorem ModelAt.c_le_of_size (H : ModelAt M τ₀ C4 cχ r) (hn : 2 ≤ n) : cχ ≤ 1 / 2 := by
  have h := H.chi_low.trans H.chi_high
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h2 := (Real.rpow_le_rpow_left_iff hn').mp h
  linarith

/-- One model of the class with regular edges gives `RegularModel`, for the actual atoms and
components of `F`. -/
theorem ModelAt.regularModel_det {τ : ℝ} (H : ModelAt M τ₀ C4 cχ r) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hR : ∀ e : Bool × Fin (detN M.B M.A), ∃ he,
      IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) :
    RegularModel M.B M.A τ₀ τ (detAtoms M.B M.A) (detL M.B M.A) (detR M.B M.A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact regularModel_detLaw H.symm_B H.symm_A h0 h01 hτ hτ1 H.norm_A H.norm_B
    (by rw [le_div_iff₀ hn0]; exact H.aspect_low) (by rw [div_le_iff₀ hn0]; exact H.aspect) hR

end Class

/-- If P holds eventually for every sequence of models and data satisfying G, and
the sign model satisfies G with a fixed datum at every size, then P holds uniformly
for all such models and data at sufficiently large sizes. -/
theorem model_select_data {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hc : 0 < cχ) {X : Type v} (x₀ : X) {G P : ∀ n, RowModel.{u} n → X → Prop}
    (fill : ∀ n, G n (radModel n) x₀)
    (h : ∀ (s : ∀ n, RowModel.{u} n) (x : ℕ → X), (∀ n, ModelAt (s n) τ₀ C4 cχ r) →
      (∀ n, G n (s n) (x n)) → ∀ᶠ n : ℕ in atTop, P n (s n) (x n)) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (x : X), ModelAt M τ₀ C4 cχ r → G n M x →
      P n M x := by
  by_cases hC : 1 ≤ C4 ∧ cχ ≤ 1 / 2
  · have key := eventually_forall_of_selection (C := fun n => RowModel.{u} n × X)
      (Adm := fun n c => ModelAt c.1 τ₀ C4 cχ r ∧ G n c.1 c.2) (P := fun n c => P n c.1 c.2)
      (fun n => ⟨(radModel n, x₀), radModel_modelAt h0 h01 hC.1 hc hC.2 r n, fill n⟩)
      (fun s hs => h (fun n => (s n).1) (fun n => (s n).2) (fun n => (hs n).1) fun n => (hs n).2)
    filter_upwards [key] with n hn M x hM hG
    exact hn (M, x) ⟨hM, hG⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn M x hM _
    exact absurd ⟨hM.one_le_C4_of_size h0 (by omega), hM.c_le_of_size hn⟩ hC

end AnisotropicLocalLaws
