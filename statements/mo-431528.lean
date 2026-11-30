import Mathlib

namespace OMA.S_mo_431528

open scoped Interval

/-- MathOverflow 431528 asks for the Fourier integral with positive odd denominator power
and nonreal complex parameter. The formula uses the Gauss hypergeometric function at
`q ^ 2 = exp (-2 * |t₀.im|)`, which lies inside its disk of convergence. -/
theorem main :
    ∀ (k : ℤ) (t₀ : ℂ) (m : ℕ), Odd m → t₀.im ≠ 0 →
      let q := Real.exp (-|t₀.im|)
      let R := Real.exp (max 0 (-t₀.im))
      let d := k.natAbs
      let a : ℂ := ↑((m : ℝ) / 2)
      (∫ t : ℝ in 0..(2 * Real.pi),
        Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) /
          (↑‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (t₀ * Complex.I)‖ : ℂ) ^ m) =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (t₀.re : ℂ) * Complex.I) /
          (R : ℂ) ^ m * (q : ℂ) ^ d *
          ((ascPochhammer ℂ d).eval a / (d.factorial : ℂ)) *
          ₂F₁ a (a + d) (d + 1 : ℂ) ((q : ℂ) ^ 2) := by
  sorry

end OMA.S_mo_431528
