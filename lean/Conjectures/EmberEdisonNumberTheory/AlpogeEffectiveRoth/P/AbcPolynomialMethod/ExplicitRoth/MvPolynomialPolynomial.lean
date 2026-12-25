import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open MvPolynomial

def mvPolynomialPolynomial_10 (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem homogenizeEqF {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvPolynomialPolynomial_10 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem addEqD {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem coeffEqSupport_9 (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (mvPolynomialPolynomial_10 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [mvPolynomialPolynomial_10, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem coeffIdentity_72 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (mvPolynomialPolynomial_10 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (mvPolynomialPolynomial_10 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenizeEqF hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem natDegreeLeD_4 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (mvPolynomialPolynomial_10 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeffEqSupport_9]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := addEqD hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem fEqG_10 {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : mvPolynomialPolynomial_10 R F = mvPolynomialPolynomial_10 R G) : F = G := by
  rw [← homogenizeEqF hF, ← homogenizeEqF hG, h]

theorem evalEqCoeff_4 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeInProof
    have h := addEqD hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply hNeInProof
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem mvPolynomialIdentity_89 {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    mvPolynomialPolynomial_10 S (MvPolynomial.map φ F) = (mvPolynomialPolynomial_10 R F).map φ := by
  have h : (mvPolynomialPolynomial_10 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (mvPolynomialPolynomial_10 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPolynomialPolynomial_10]
    · intro i
      fin_cases i <;> simp [mvPolynomialPolynomial_10]
  exact RingHom.congr_fun h F

theorem squarefreeInProof_2 {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (mvPolynomialPolynomial_10 K F) := by
  have hF' := homogenizeEqF hF
  have rEqZero : mvPolynomialPolynomial_10 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact rEqZero (by simpa using hgh)
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    exact rEqZero (by simpa using hgh)
  have hdegImpl : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := natDegreeLeD_4 hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) listHeightLog,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have hprodImpl : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, hprodImpl⟩).map (mvPolynomialPolynomial_10 K)
  rwa [show mvPolynomialPolynomial_10 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end ExplicitBounds.RothTheorem
