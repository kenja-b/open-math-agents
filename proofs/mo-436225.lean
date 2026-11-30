import OMAStatements.S_mo_436225

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436225.main) := by
  intro h
  let D0 : Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ) := pderiv 0
  have hD0 : D0 (X 0) = 1 := by simp [D0, pderiv_X]
  have hE : ∀ (n : ℕ), ∀ a ∈ homogeneousSubmodule (Fin 1) ℚ n,
      ((X 0 : MvPolynomial (Fin 1) ℚ) • D0) a = n • a := by
    intro n a ha
    rw [mem_homogeneousSubmodule] at ha
    conv_lhs => rw [a.as_sum]
    conv_rhs => rw [a.as_sum]
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hdeg : m 0 = n := by
      have h5 := ha (mem_support_iff.mp hm)
      rw [← h5]
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    have := X_mul_pderiv_monomial (i := (0 : Fin 1)) (m := m) (r := coeff m a)
    simp only [Derivation.smul_apply, smul_eq_mul]
    show X 0 * pderiv 0 _ = _
    rw [this, hdeg]
  haveI : GradedAlgebra (homogeneousSubmodule (Fin 1) ℚ) := MvPolynomial.gradedAlgebra
  have key := h ℚ (MvPolynomial (Fin 1) ℚ) (homogeneousSubmodule (Fin 1) ℚ)
    (by
      intro r hr
      rw [homogeneousSubmodule_zero] at hr
      simpa using hr)
    {D0} ⟨?_, ?_⟩ ((X 0 : MvPolynomial (Fin 1) ℚ) • D0) hE
  · have h2 := congrArg (fun D : Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ) => D (X 0))
      (Set.mem_singleton_iff.mp key)
    simp [hD0] at h2
    have h4 := congrArg (MvPolynomial.totalDegree) h2
    simp at h4
  · rw [eq_top_iff]
    intro D _
    have : D = (D (X 0)) • D0 := by
      apply derivation_ext
      intro i
      fin_cases i
      simp [hD0]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro T hT
    have : T = ∅ := by
      rcases Set.ssubset_singleton_iff.mp hT with h
      exact h
    subst this
    intro htop
    simp only [Submodule.span_empty] at htop
    have : D0 ∈ (⊥ : Submodule (MvPolynomial (Fin 1) ℚ) (Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ))) := by rw [htop]; trivial
    rw [Submodule.mem_bot] at this
    have h3 := congrArg (fun D : Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ) => D (X 0)) this
    simp [hD0] at h3
