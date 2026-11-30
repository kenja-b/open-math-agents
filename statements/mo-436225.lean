import Mathlib

namespace OMA.S_mo_436225

/-- MathOverflow 436225 (Derivation of positively graded domain).
For a quasi-homogeneous polynomial `f`, every minimal generating set of
`Der_k(k[X₁,…,Xₙ]/(f))` contains the Euler derivation; the question asks whether the
same holds for every positively graded domain.

Translation: `R` is a domain and a `k`-algebra with an `ℕ`-grading `𝒜` (a `GradedAlgebra`)
that is positive in the sense `R₀ = k` (every element of `𝒜 0` is a scalar).
`Der_k(R)` is `Derivation k R R` as an `R`-module. A minimal generating set `S` spans it over
`R`, and no proper subset of `S` does. The Euler derivation is the (unique) derivation `E`
with `E a = n • a` for each `a ∈ 𝒜 n`; it is described by this property. The claim is that
`E ∈ S` for every minimal generating set `S`. -/
def IsMinimalGeneratingSet (R : Type) [CommRing R] {k : Type} [Field k] [Algebra k R]
    (S : Set (Derivation k R R)) : Prop :=
  Submodule.span R S = ⊤ ∧ ∀ T : Set (Derivation k R R), T ⊂ S → Submodule.span R T ≠ ⊤

theorem main :
    ∀ (k : Type) [Field k] (R : Type) [CommRing R] [IsDomain R] [Algebra k R]
      (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜],
      (∀ r ∈ 𝒜 0, r ∈ Set.range (algebraMap k R)) →
      ∀ S : Set (Derivation k R R), IsMinimalGeneratingSet R S →
      ∀ E : Derivation k R R, (∀ (n : ℕ), ∀ a ∈ 𝒜 n, E a = n • a) → E ∈ S := by
  sorry

end OMA.S_mo_436225
