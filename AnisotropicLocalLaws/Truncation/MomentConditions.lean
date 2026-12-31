import AnisotropicLocalLaws.Truncation.Entries
import AnisotropicLocalLaws.Truncation.Transfer

/-! # Entry tail control from moments

`entry_tail_le` applies Markov's inequality to a normalized entry moment.
`EntryTailControl.of_moments` gives the Wang–Qin moment criterion: uniformly bounded moments
of every order and an upper aspect ratio bound imply entry tail control at scale n⁻¹ᐟ².
`sign_example` verifies the moment and tail assumptions for independent normalized signs.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

theorem maxE_le {n p : ℕ} {M : Matrix (Fin n) (Fin p) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a b, |M a b| ≤ t) : maxE M ≤ t :=
  Real.iSup_le (fun q => h q.1 q.2) ht

section Mom
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}

/-- `P(|z| > n^ε n^{-1/2}) ≤ C n^{-εk}` if `E|√n z|^k ≤ C` (Markov). -/
theorem entry_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {n k : ℕ} {C ε : ℝ} (hn : 1 ≤ n) (hi : Integrable (fun ω => |√n * ξ ω| ^ k) P)
    (h : ∫ ω, |√n * ξ ω| ^ k ∂P ≤ C) :
    P.real {ω | (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |ξ ω|} ≤ C * (n : ℝ) ^ (-(ε * k)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => pow_nonneg (abs_nonneg (√n * ξ ω)) k) hi ((n : ℝ) ^ (ε * k))
  have hr : 0 < (n : ℝ) ^ (ε * k) := Real.rpow_pos_of_pos hn0 _
  have hsub : P.real {ω | (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |ξ ω|} ≤
      P.real {ω | (n : ℝ) ^ (ε * k) ≤ |√n * ξ ω| ^ k} := by
    refine measureReal_mono fun ω hω => ?_
    have hω' : (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |ξ ω| := hω
    show (n : ℝ) ^ (ε * k) ≤ |√n * ξ ω| ^ k
    rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) ?_ k
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have e : (n : ℝ) ^ ε = √n * ((n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hn0]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left hω'.le (Real.sqrt_nonneg _)
  rw [Real.rpow_neg hn0.le (ε * k), ← div_eq_mul_inv, le_div_iff₀ hr]
  nlinarith

/-- Uniform bounds on every moment of √n times each entry and an upper aspect ratio
bound imply entry tail control at scale n⁻¹ᐟ² with exponent 1/2. -/
theorem EntryTailControl.of_moments {K : ℝ} (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n) (C : ℕ → ℝ)
    (hi : ∀ (k n : ℕ) a b, Integrable (fun ω => |√n * Z n ω a b| ^ k) (μ n))
    (h : ∀ (k n : ℕ) a b, ∫ ω, |√n * Z n ω a b| ^ k ∂(μ n) ≤ C k) :
    EntryTailControl μ p Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2) := by
  refine ⟨by norm_num, fun _ => le_rfl, fun _ => le_rfl, fun ε hε D hD => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((D + 3) / ε)
  rw [div_le_iff₀ hε] at hk
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (|K| * |C k|)] with n hn hC _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht : 0 ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  set r := (n : ℝ) ^ (-(ε * k))
  have hr0 : 0 ≤ r := Real.rpow_nonneg hn0.le _
  have hr : r ≤ (n : ℝ) ^ (-(D + 3)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hcard : (n : ℝ) * p n ≤ |K| * (n * n) := by
    have := (hp n).trans (mul_le_mul_of_nonneg_right (le_abs_self K) hn0.le)
    nlinarith
  calc (μ n).real {ω | (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) < maxE (Z n ω)}
      ≤ (μ n).real (⋃ q ∈ (univ : Finset (Fin n × Fin (p n))),
          {ω | (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |Z n ω q.1 q.2|}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        by_contra hc
        simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at hc
        exact absurd (maxE_le ht fun a b => hc (a, b) (mem_univ _)) (not_le.mpr hω)
    _ ≤ ∑ q : Fin n × Fin (p n),
          (μ n).real {ω | (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 2 : ℝ)) < |Z n ω q.1 q.2|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q : Fin n × Fin (p n), |C k| * r := sum_le_sum fun q _ =>
        (entry_tail_le hn (hi k n q.1 q.2) (h k n q.1 q.2)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) hr0)
    _ = (n * p n) * (|C k| * r) := by simp
    _ ≤ (|K| * (n * n)) * (|C k| * r) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (abs_nonneg _) hr0)
    _ = (|K| * |C k|) * (n * n * r) := by ring
    _ ≤ n * (n * n * r) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ n * (n * n * (n : ℝ) ^ (-(D + 3))) := by gcongr
    _ = (n : ℝ) ^ (-D) := by
        have e : (n : ℝ) ^ (-D) = (n : ℝ) ^ (-(D + 3)) * (n : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        rw [e, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

end Mom

/-- Independent normalized signs satisfy both the entry moment and tail assumptions. -/
theorem sign_example (p : ℕ → ℕ) :
    let Z : ∀ n, (Sx p n → Bool) → Matrix (Fin n) (Fin (p n)) ℝ := fun n b =>
      Matrix.of fun i j => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (b (i, j))
    (∀ n, IidEntries (Measure.pi fun _ : Sx p n => WalkShapeCount.coin) n (p n) (Z n) 1) ∧
      EntryTailControl (fun n => Measure.pi fun _ : Sx p n => WalkShapeCount.coin) p Z
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2) := by
  intro Z
  have hmp : ∀ n (q : Sx p n), MeasurePreserving (fun b : Sx p n → Bool => b q)
      (Measure.pi fun _ : Sx p n => WalkShapeCount.coin) WalkShapeCount.coin := fun n q =>
    measurePreserving_eval (fun _ : Sx p n => WalkShapeCount.coin) q
  have hent : ∀ n a b, NormalizedEntry (Measure.pi fun _ : Sx p n => WalkShapeCount.coin)
      (fun ω => Z n ω a b) n 1 := fun n a b =>
    (signE_C1 (Nat.one_le_iff_ne_zero.mpr (by have := a.2; omega)) le_rfl).comp_mp (hmp n (a, b))
  refine ⟨fun n => ⟨hent n, ?_, fun q q' => ⟨(hent n q.1 q.2).meas.aemeasurable,
    (hent n q'.1 q'.2).meas.aemeasurable, ?_⟩⟩, by norm_num, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  · exact iIndepFun_pi (X := fun _ : Sx p n => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)))
      fun _ => (measurable_from_top (f := signE _)).aemeasurable
  · have hs : ∀ r : Sx p n, Measure.map (fun ω => Z n ω r.1 r.2)
        (Measure.pi fun _ : Sx p n => WalkShapeCount.coin) =
          WalkShapeCount.coin.map (signE ((n : ℝ) ^ (-(1 / 2) : ℝ))) := fun r => by
      have h := Measure.map_map (μ := Measure.pi fun _ : Sx p n => WalkShapeCount.coin)
        (measurable_from_top (f := signE ((n : ℝ) ^ (-(1 / 2) : ℝ)))) (hmp n r).measurable
      rw [(hmp n r).map_eq] at h
      exact h.symm
    rw [hs, hs]
  · refine SDom.of_le (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) fun n _ ω => ?_
    have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2) : ℝ)
    refine maxE_le h0 fun a b => ?_
    simp only [Z, Matrix.of_apply, signE]
    split_ifs
    · exact (abs_of_nonneg h0).le
    · rw [abs_neg]; exact (abs_of_nonneg h0).le

end AnisotropicLocalLaws
