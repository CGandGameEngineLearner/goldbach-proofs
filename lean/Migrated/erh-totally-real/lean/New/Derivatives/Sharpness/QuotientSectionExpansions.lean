import New.Derivatives.Sharpness.PhysicalIndicatorJetMatrix

/-!
# Formal expansions of quotient sections along a tower of infinitesimal points

Evaluate a section in the same frame at each finite neighbourhood. Regularity
makes the evaluations compatible. The resulting power series has, to every
order, exactly the coefficients of the section on that finite scheme.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion

variable {σ k : Type} [CommRing k]

/-- Coordinates of the finite neighbourhood in its monomial basis. -/
def jetRingCoeffs (d : ℕ) : JetRing σ k d →ₗ[k] JetSpace σ d k :=
  LinearMap.pi fun a : JetIdx σ d ↦ IntegralSectionJets.coeff a.1 a.2

theorem jetRingCoeffs_bijective [Fintype σ] (d : ℕ) :
    Function.Bijective (jetRingCoeffs (σ := σ) (k := k) d) := by
  classical
  refine ⟨(LinearMap.ker_eq_bot.mp ?_), ?_⟩
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).2
    intro a ha
    exact congrFun hx ⟨a, by omega⟩
  · intro v
    refine ⟨Ideal.Quotient.mk _ (∑ a : JetIdx σ d, MvPolynomial.monomial a.1 (v a)), ?_⟩
    ext b
    change (∑ a : JetIdx σ d, MvPolynomial.monomial a.1 (v a)).coeff b.1 = v b
    simp [MvPolynomial.coeff_monomial, ← Subtype.ext_iff]

private theorem coeff_factorPowSucc {n : ℕ} (v : JetRing σ k (n + 1))
    (a : σ →₀ ℕ) (ha : a.degree ≤ n) :
    IntegralSectionJets.coeff a ha
        (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ k) (n + 1) v) =
      IntegralSectionJets.coeff a (ha.trans (Nat.le_succ n)) v := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  rfl

variable {Q : Over (Spec (CommRingCat.of k))} {ι : Type}
  (N : LineBundle Q.left ι) (i : ι)
  (t : (n : ℕ) → Over.mk (specMap (algebraMap k (JetRing σ k n))) ⟶ Q)
  (ht : ∀ n, LandsIn (t n).left (N.opens i))
  (step : ∀ n, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ k) (n+1)) ≫
      (t (n+1)).left = (t n).left)

/-- Read the coefficient of each monomial at its first retained order. -/
def sectionExpansion : N.H0 k →ₗ[k] MvPowerSeries σ k where
  toFun s a := IntegralSectionJets.coeff a le_rfl (sectionOnJet N i (t a.degree) s)
  map_add' s s' := by
    funext a
    exact map_add ((IntegralSectionJets.coeff a le_rfl).comp (sectionOnJet N i (t a.degree))) s s'
  map_smul' r s := by
    funext a
    exact map_smul ((IntegralSectionJets.coeff a le_rfl).comp (sectionOnJet N i (t a.degree))) r s

include ht step in
theorem jetTrunc_sectionExpansion (d : ℕ) (s : N.H0 k) :
    jetTrunc d (sectionExpansion N i t s) =
      jetRingCoeffs d (sectionOnJet N i (t d) s) := by
  funext a
  rcases a with ⟨a, ha⟩
  change IntegralSectionJets.coeff a le_rfl (sectionOnJet N i (t a.degree) s) =
    IntegralSectionJets.coeff a ha (sectionOnJet N i (t d) s)
  induction d, ha using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih, ← coeff_factorPowSucc _ a hn]
    congr 1
    have reg := s.prop.1.1 i (CommRingCat.ofHom (Ideal.Quotient.factorPowSucc
      (MvPolynomial.idealOfVars σ k) (n + 1))) (t (n+1)).left (ht _)
    change s.val i _ (t n).left = _
    rw [← step n]
    exact reg

include ht step in
/-- Surjectivity of the finite-scheme evaluation in a frame follows from
surjectivity of the truncated formal expansions in that same frame. -/
theorem sectionOnJet_surjective_of_expansion [Fintype σ] (d : ℕ)
    (full : (LinearMap.range (sectionExpansion N i t)).map (jetTrunc d) = ⊤) :
    Function.Surjective (sectionOnJet N i (t d)) := by
  intro v
  have hv : jetRingCoeffs d v ∈ (LinearMap.range (sectionExpansion N i t)).map (jetTrunc d) := by
    rw [full]
    trivial
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hv
  exact ⟨s, (jetRingCoeffs_bijective d).1
    ((jetTrunc_sectionExpansion N i t ht step d s).symm.trans hs)⟩

end New.LevelPrimeJetImage

end
