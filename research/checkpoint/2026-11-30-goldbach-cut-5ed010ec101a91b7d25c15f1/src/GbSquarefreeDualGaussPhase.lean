import GbSexticBandKernel

namespace GoldbachSquarefreeDualGaussPhase

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.DisjointSexticGauss
open OAI.CompletedGauss hiding O
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.ConcreteTraceCRT
open OAI.FiniteGaussPhase hiding O
open OAI.GaussGeneratorTransport hiding O
open OAI.QuadraticGaussRay (fixedGValue)
open OAI.ActualEisensteinCoordinates (residue)
open GoldbachSexticBandKernel (gaussAmplitude)
open UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable section
local notation "J[" a "]" => (Ideal.span ({a} : Set O))

/-- In the actual crossed Poisson band, a squarefree column's cubic source
coefficient times its raw sextic transform equals Möbius times a fixed ray value. -/
theorem squarefree_source_dual_phase (A : Ideal O) (hA : Supported A) (hsq : Squarefree A) :
    squarefreeGaussCoefficient A * gaussAmplitude false A =
      (moebius A : ℂ) * fixedGValue (residue (primaryGenerator A)) := by
  let p (P : PrimeIndex A) := primaryPrime P.val
  let a := primaryRadical A
  have hmem (P : PrimeIndex A) : P.val ∈ normalizedFactors A :=
    Multiset.mem_toFinset.mp P.property
  have hp0 (P : PrimeIndex A) : p P ≠ 0 := primaryPrime_ne_zero P.val (hA.2 _ (hmem P)).1
  have hp (P : PrimeIndex A) : J[p P] = P.val := (primaryPrime_spec P.val (hp0 P)).2.2.1
  let (P : PrimeIndex A) : J[p P].IsMaximal := (hp P).symm ▸ inferInstanceAs (P.val.IsMaximal)
  have hcop : Pairwise (Function.onFun IsCoprime (fun P => J[p P])) := by
    intro P Q hne
    change IsCoprime J[p P] J[p Q]
    rw [hp P, hp Q]
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact (Ideal.isMaximal_def.mp (inferInstance : P.val.IsMaximal)).sup_eq_top_of_ne
      (Ideal.isMaximal_def.mp (inferInstance : Q.val.IsMaximal)) (fun h => hne (Subtype.ext h))
  have hg (P : PrimeIndex A) : lambda ∉ J[p P] := by
    rw [hp P]
    exact (hA.2 _ (hmem P)).1
  have hc (P : PrimeIndex A) : ringChar (O ⧸ J[p P]) ≠ 2 := by
    rw [hp P]
    exact (hA.2 _ (hmem P)).2
  have hprimary (P : PrimeIndex A) : lambda ^ 2 ∣ p P - 1 := (primaryPrime_spec _ (hp0 P)).2.2.2
  have ha : J[a] = ∏ P, J[p P] := span_finset_prod Finset.univ p
  have hprod : (∏ P : PrimeIndex A, P.val) = A := by
    calc
      _ = ∏ P ∈ (normalizedFactors A).toFinset, P :=
        Finset.prod_coe_sort _ (fun P => P)
      _ = (normalizedFactors A).dedup.prod := by simp [Finset.prod, Multiset.toFinset]
      _ = A := by
        rw [Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hA.1).mp hsq),
          Ideal.prod_normalizedFactors_eq_self hA.1]
  have hspan : J[a] = A := ha.trans (by simp only [hp, hprod])
  have hgen : primaryGenerator A = a := by
    rw [← hspan, primaryGenerator_span a (primaryRadical_ne_zero A hA) (primaryRadical_primary A hA)]
  have hrow (x : O ⧸ J[a]) : principalSexticRow (fun P => J[p P]) hcop hg (fun _ => 1) a ha x =
      radicalCharacter a A hA (primaryRadical_span A hA).symm x := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [principalSexticRow_mk, radicalCharacter_mk,
      finiteSexticRow_eq_idealRowHom_pow _ hg (fun _ => 1) (fun _ => one_ne_zero)]
    simp only [pow_one, hp, hprod]
  have hgauss : idealRadicalGauss A hA = canonicalProductGauss p hp0 hcop hg (fun _ => 1) := by
    rw [← principalNormalizedGauss_eq_product p hp0 hcop hg (fun _ => 1)]
    unfold idealRadicalGauss normalizedRowGauss principalNormalizedGauss gaussSum
    apply congrArg (fun s : ℂ => s / (‖eisEmbedding a‖ : ℂ))
    exact Finset.sum_congr rfl (fun x _ => congrArg (fun y : ℂ => y * _) (hrow x).symm)
  have hsf : SixthPowerFree A := by
    intro D hD
    exact hsq D (by simpa only [pow_two] using (pow_dvd_pow D (by decide : 2 ≤ 6)).trans hD)
  have hcoeff : squarefreeGaussCoefficient A = canonicalProductCoefficient p hp0 hcop hg := by
    exact (congrArg squarefreeGaussCoefficient hspan).symm.trans
      (squarefreeGaussCoefficient_eq_canonicalProductCoefficient p hp0 hcop hg hprimary)
  rw [gaussAmplitude, ite_eq_left hsf, supportedRadicalGauss, dite_eq_left hA]
  simp only [Bool.false_eq_true, ite_false, mul_one]
  rw [hgauss, hcoeff, hgen, canonicalProductCoefficient]
  rw [mul_assoc, mul_comm (canonicalProductGauss p hp0 hcop hg (fun _ => 2)),
    canonicalProductGauss_one_two_eq_moebius p hp0 hcop hg hc hprimary]
  change star (angularFactor a) * ((moebius J[a] : ℂ) * angularFactor a *
    canonicalProductG p hp0 hcop hg) = _
  rw [hspan]
  rw [show star (angularFactor a) * ((moebius A : ℂ) * angularFactor a *
      canonicalProductG p hp0 hcop hg) =
      (angularFactor a * star (angularFactor a)) * ((moebius A : ℂ) * canonicalProductG p hp0 hcop hg) by ring,
    angularFactor_mul_star a (primaryRadical_ne_zero A hA), one_mul,
    QuadraticGaussRay.canonicalProductG_eq_fixedGValue p hp0 hcop hg hc hprimary]
  rfl

theorem squarefree_source_dual_phase_right (A : Ideal O) (hA : Supported A) (hsq : Squarefree A) :
    squarefreeGaussCoefficient A * gaussAmplitude true A =
      ((moebius A : ℂ) * fixedGValue (residue (primaryGenerator A))) * star (idealRowHom (-1) A) := by
  have ha : gaussAmplitude true A = gaussAmplitude false A * star (idealRowHom (-1) A) := by
    by_cases hf : SixthPowerFree A <;> simp [gaussAmplitude, hf]
  rw [ha, ← mul_assoc, squarefree_source_dual_phase A hA hsq]

#print axioms squarefree_source_dual_phase
#print axioms squarefree_source_dual_phase_right

end
end GoldbachSquarefreeDualGaussPhase
