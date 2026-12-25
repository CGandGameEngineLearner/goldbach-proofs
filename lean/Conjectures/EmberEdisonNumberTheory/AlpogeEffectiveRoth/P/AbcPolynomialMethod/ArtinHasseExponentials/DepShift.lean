module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Shift

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : FamImpl K A (elimInr dep → ℕ)} {D : ℕ} {n : elimInr dep → ℕ → A}

variable (p c) in
structure SubalgebraCarrier (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ) (n : elimInr dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.comapSubmodule (shift p D)).G (DepCondition p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : charPIsLocalRing p c D n = ∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem ptsLeEval [DecidableEq ι] (T : idealMvPowerSeries A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ mapDomainEqDegree p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => mapDomainEqDegree p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem FamElimInrDepNilData.existsSubalgebraCarrier (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) : ∃ M ν, SubalgebraCarrier p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := ptsLeEval (p := p) (charPIsLocalRing p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.nilInProof hc).appIdentity_2 hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.comapSubmoduleBound_7 _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem SubalgebraCarrier.genIdentity_17 (g : SubalgebraCarrier p c F D n M ν) (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.comapSubmodule (shift p D)).G (AffineHeightCondition p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := depMemSingle hc (valueEqZero_53 K) depConditionDep mapAddAddLeAdd (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.comapSubmodule _).mono (fun _ => DepConditionDegreeCondition.finsuppSingle_18) ?_
  simpa using sub_mem (h.coeffMemComapSubmodule hc β hl) h1

theorem SubalgebraCarrier.lead (g : SubalgebraCarrier p c F D n M ν) (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (a : ProjectiveVarietiesCondition dep) :
    ∏ β : elimInr dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.comapSubmodule (shift p D)).G (AffineHeightCondition p a) := by
  have hle : ∀ a s : ProjectiveVarietiesCondition dep, AffineHeightCondition p a s → subInProof_13 p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.comapSubmodule (shift p D)).G (subInProof_13 p (Finsupp.single β 1)) := fun β =>
    (F.comapSubmodule _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.addMemComapSubmodule β 0)
  have := (F.comapSubmodule (shift p D)).natDegreeEqCoeff depInProof_63 hle addIdentityAddLtAddOfLtOfLe Finset.univ
    (fun β _ => (F.comapSubmodule _).comapLinearMap depInProof_63 (hn β) (a β))
    fun β _ => (F.comapSubmodule _).powMembership_9 depInProof_63 hle addIdentityAddLtAddOfLtOfLe (hn β) (g.genIdentity_17 h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem depEqRange {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : elimInr dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨inrGt_3 a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem SubalgebraCarrier.valuationIdentity_4 (g : SubalgebraCarrier p c F D n M ν) (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (z : ι → ℤ) :
    ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : elimInr dep, ∏ k ∈ Finset.range (β.1.2 + 1), rangeCoeff_3 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := castPosOutLt (p := p)
  have hupImpl : ∀ w w' : elimInr dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => rangeCoeff_3 c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : elimInr dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [depEqRange fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (wittVector_2 p A z) (charPIsLocalRing p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => depIdentity_16 (valueEqZero_53 K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prodGtTrue _ fun l _ => F.prodGtTrue _ fun i _ =>
      wittVectorMemN hc.zero (F.powGtTrue (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prodMemSub hupImpl _ fun l _ => F.prodMemSub hupImpl _ fun i hi => ?_
    refine wittVectorMemN_2 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.powGtTrue (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hupImpl _ _ (hs.logBound_12 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.depEqElimInr hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hupImpl w w' hw) h4 h3

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
