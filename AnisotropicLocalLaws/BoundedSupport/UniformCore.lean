import AnisotropicLocalLaws.BoundedSupport.AlmostSureSupport
import AnisotropicLocalLaws.LocalLaw.UniformCore

/-! # Finite-size bounded support hypotheses and local-law statements

`TruncAt` collects finite-size deterministic and almost sure bounded entry assumptions.
`BddLawsAt` states an anisotropic and two averaged tail bounds at one spectral point.
`trunc_domLaw_at` obtains these statements from a sequencewise domain local law.
-/

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Finite-size symmetry, norm and aspect ratio bounds, independent entry moments,
and almost sure support bounds, with identically distributed or interpolated entry laws. -/
structure TruncAt {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) : Prop where
  symm_B : M.Bᵀ = M.B
  symm_A : M.Aᵀ = M.A
  norm_A_low : 1 ≤ n → τ₀ ≤ ‖cx M.A‖
  norm_A : ‖cx M.A‖ ≤ τ₀⁻¹
  norm_B : ‖cx M.B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ * n ≤ M.p
  aspect : (M.p : ℝ) ≤ τ₀⁻¹ * n
  C4_nonneg : 0 ≤ C4
  entry : ∀ a b, NormalizedEntry M.μ (fun ω => M.Z ω a b) n C4
  indep : iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ
  bdd : ∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ
  low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ
  up : M.χ ≤ (n : ℝ) ^ (-cχ)
  shape : (∀ q q' : Fin n × Fin M.p,
      IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ) ∨
    ∃ (Z₁ Z₂ : M.Ω → Matrix (Fin n) (Fin M.p) ℝ) (i₀ : Fin n) (j₀ : Fin M.p),
      IidAS M.μ n M.p Z₁ M.χ C4 ∧ IidAS M.μ n M.p Z₂ M.χ C4 ∧
        ∀ ω, M.Z ω = interpM (Z₁ ω) (Z₂ ω) i₀ j₀

/-- A sequence of finite-size bounded support models gives the deterministic sequence bounds. -/
theorem TruncAt.detSeq {τ₀ C4 cχ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    {s : ∀ n, RowModel.{u} n} (hs : ∀ n, TruncAt (s n) τ₀ C4 cχ) :
    DetSeq (fun n => (s n).p) (fun n => (s n).B) (fun n => (s n).A) τ₀ :=
  ⟨h0, h01, fun n => (hs n).symm_B, fun n => (hs n).symm_A,
    fun n => (hs n).norm_A_low, fun n => (hs n).norm_A, fun n => (hs n).norm_B,
    fun n => (hs n).aspect_low, fun n => (hs n).aspect⟩

/-- Every selection from the finite-size class satisfies the sequencewise almost sure
bounded entry assumptions. -/
theorem TruncAt.truncAS {τ₀ C4 cχ : ℝ} (hc : 0 < cχ) {s : ∀ n, RowModel.{u} n}
    (hs : ∀ n, TruncAt (s n) τ₀ C4 cχ) :
    TruncAS (fun n => (s n).μ) (fun n => (s n).p) (fun n => (s n).Z)
      (fun n => (s n).χ) C4 cχ :=
  ⟨(hs 0).C4_nonneg, hc, fun n a b => ((hs n).entry a b).meas,
    fun n => (hs n).indep, fun n a b => ((hs n).entry a b).mean,
    fun n a b => ((hs n).entry a b).var, fun n a b => ((hs n).entry a b).fourth,
    fun n => (hs n).bdd, fun n => (hs n).low, fun n => (hs n).up,
    fun n => (hs n).shape⟩

/-- At positive size, the entry variance and fourth moment bounds force `C4 ≥ 1`. -/
theorem TruncAt.one_le_C4 {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ}
    (H : TruncAt M τ₀ C4 cχ) (h0 : 0 < τ₀) (hn : 1 ≤ n) : 1 ≤ C4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < M.p := (mul_pos h0 hn').trans_le H.aspect_low
  have hp : 0 < M.p := by exact_mod_cast hp'
  exact (H.entry ⟨0, hn⟩ ⟨0, hp⟩).one_le hn

/-- The upper and lower entry support scales force `cχ ≤ 1/2` at sizes at least two. -/
theorem TruncAt.c_le {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ}
    (H : TruncAt M τ₀ C4 cχ) (hn : 2 ≤ n) : cχ ≤ 1 / 2 := by
  have h := (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < n by exact_mod_cast hn)).mp
    (H.low.trans H.up)
  linarith

/-- The improved scalar profile at initial scale `χ + PsiM` for one model and point. -/
noncomputable def PhiM {n : ℕ} (M : RowModel.{u} n) (z : ℂ) : ℝ :=
  PhiT (fun _ (_ : Unit) => z) (fun _ _ => (mdet M.B M.A z).im)
    (fun _ _ => M.χ + PsiM M z) (fun _ => M.χ) n ()

/-- An averaged resolvent error tail bound at one size and spectral point. -/
def TruncAvgAt {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) (b : ℝ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * b < ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤
    (n : ℝ) ^ (-D)

/-- The anisotropic and two averaged local-law tail bounds at one size and point. -/
def BddLawsAt {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) (g : ℝ) : Prop :=
  TruncAvgAt M ε D z (PhiM M z ^ 2 / (g + PhiM M z)) ∧
    TruncAvgAt M ε D z (M.χ ^ 2 / (g + M.χ) + ((n : ℝ) * z.im)⁻¹) ∧
    ∀ x y, AnisoBound M ε D z x y

/-- The averaged error scale using distance to the actual deterministic support endpoints. -/
noncomputable def PsiAvM {n : ℕ} (M : RowModel.{u} n) (z : ℂ) : ℝ :=
  M.χ ^ 2 / (√(infDist z.re (detEdges M.B M.A) + z.im) + M.χ) +
    ((n : ℝ) * z.im)⁻¹

/-- The anisotropic and common averaged local-law tail bounds for one model and point. -/
def TruncLawsAt {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) : Prop :=
  (∀ x y, AnisoBound M ε D z x y) ∧ TruncAvgAt M ε D z (PsiAvM M z)

/-- A sequencewise domain local law supplies all three finite-size tail bounds
for sufficiently large sizes, uniformly over the spectral points. -/
theorem trunc_domLaw_at {s : ∀ n, RowModel.{u} n} {N : ℕ} {S : ℕ → Set ℂ}
    {g : ℕ → ℂ → ℝ}
    (L : DomLaw (fun n => (s n).μ) (fun n => (s n).p) (fun n => (s n).B)
      (fun n => (s n).A) (fun n => (s n).Z) (fun n => (s n).χ) g N S)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, N ≤ n → ∀ z ∈ S n, BddLawsAt (s n) ε D z (g n z) := by
  filter_upwards [L.1 ε hε D hD, L.2.1 ε hε D hD, L.2.2 ε hε D hD]
    with n h1 h2 h3 hn z hz
  exact ⟨h1 ⟨z, hn, hz⟩, h2 ⟨z, hn, hz⟩, fun x y => h3 (⟨z, hn, hz⟩, x, y)⟩

end AnisotropicLocalLaws
