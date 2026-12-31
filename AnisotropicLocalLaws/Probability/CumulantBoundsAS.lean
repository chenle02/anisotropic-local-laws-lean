import AnisotropicLocalLaws.Fluctuation.AlmostSureEntries
import AnisotropicLocalLaws.Probability.CumulantBounds

/-! # Cumulant bounds under almost sure truncation

`EntriesAS.entry_ae_eq` identifies entries with their clipped versions almost surely.
`EntriesAS.kappa_eq_cumulant` identifies the complex and real cumulants.
`EntriesAS.kappa_bound_three` and `EntriesAS.kappa_bound_four` give bounds
in terms of the variance scale, fourth-moment constant, and truncation size.
-/

open MeasureTheory ProbabilityTheory

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Each entry agrees almost surely with its clipped version. -/
theorem EntriesAS.entry_ae_eq (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) : (fun ω => Z n ω a b) =ᵐ[μ n] fun ω => clipZ χ Z n ω a b :=
  (E.clip_ae_eq n).mono fun ω h => by
    change Z n ω a b = clipZ χ Z n ω a b
    rw [h]

/-- Under the almost sure entry bound, the complex cumulant equals
the complex embedding of the real cumulant at every order. -/
theorem EntriesAS.kappa_eq_cumulant (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) (k : ℕ) :
    kappa k (fun ω => Z n ω a b) (μ n) =
      ((CumulantRecursion.cumulant k (fun ω => Z n ω a b) (μ n) : ℝ) : ℂ) :=
  kappa_eq_cumulant_ae (E.meas n a b).aestronglyMeasurable ((E.bdd n).mono fun _ h => h a b) k

/-- Under the almost sure entry bound, the third cumulant has norm at most
`Ccum C4 3 * n^(-3/2)`. -/
theorem EntriesAS.kappa_bound_three (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) :
    ‖kappa 3 (fun ω => Z n ω a b) (μ n)‖ ≤ Ccum C4 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [kappa_congr (E.entry_ae_eq n a b)]
  exact E.entries_clip.kappa_bound_three n a b

/-- Under the almost sure entry bound, the cumulant of order `k ≥ 4` has norm
at most `Ccum C4 k * n⁻² * χ^(k - 4)`. -/
theorem EntriesAS.kappa_bound_four (E : EntriesAS μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) (k : ℕ) (hk : 4 ≤ k) :
    ‖kappa k (fun ω => Z n ω a b) (μ n)‖ ≤
      Ccum C4 k * ((n : ℝ) ^ (-(2 : ℝ)) * χ n ^ (k - 4)) := by
  rw [kappa_congr (E.entry_ae_eq n a b)]
  exact E.entries_clip.kappa_bound_four n a b k hk

end AnisotropicLocalLaws
