module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepShift

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def evalEqZero_3 {t : ProjectiveVarietiesCondition dep →₀ E} (ht : SubmoduleFinrankBoundCondition p K t) (f : A →ₐ[K] E) : FamImpl K A (ι → ℕ) where
  G S := (iteratedPreimage p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [depEqZero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mulMemIteratedPreimage h hx hy

theorem iteratedPreimageIff {t : ProjectiveVarietiesCondition dep →₀ E} (ht : SubmoduleFinrankBoundCondition p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (evalEqZero_3 ht f).G S ↔ f x ∈ iteratedPreimage p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E} {f : A →ₐ[K] E}

theorem rangeIdentity (hc : WittVectorRangeCoeffToZModData p c) (ht : SubmoduleFinrankBoundCondition p K t)
    (hCutEqMin : ∀ I (β : elimInr dep), p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) (hf : Function.Injective f)
    {T : idealMvPowerSeries A (elimInrDep dep)} (hT : DepConstantCoeffDepData p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (hvalImpl : ∀ y : Pt p (elimInr dep) K, f (ev A (elimInrDep dep) (Pt.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, FamElimInrDepNilData p (evalEqZero_3 ht f) D n ∧ (∀ β : elimInr dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : elimInr dep → ℤ, val t (wittVector_2 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : elimInr dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.appIdentity_2 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCutEqMin I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : submoduleInProof_113 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iteratedPreimageIff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : iteratedPreimage p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCutEqMin I β hI
    rw [map_zero]
    exact hb ((iteratedPreimageIff ht).1 hx)
  · rw [← hvalImpl, Pt.wittVectorIdentity_4, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => depIdentity_16 (valueEqZero_53 K) z β i _

omit [CharP K p] in
theorem submoduleSpanLeMem_2 {ht : SubmoduleFinrankBoundCondition p K t} {S : ProjectiveVarietiesCondition dep → Prop} {x : A}
    (hx : x ∈ ((evalEqZero_3 ht f).comapSubmodule (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, submoduleInProof_196 p K D t s := by
  refine (Submodule.span_le.2 ?_ : iteratedPreimage p K t _ ≤ _) ((iteratedPreimageIff ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => submoduleInProof_196 p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem liftGt_3 (hc : WittVectorRangeCoeffToZModData p c) {ht : SubmoduleFinrankBoundCondition p K t} {n : elimInr dep → ℕ → A} (h : FamElimInrDepNilData p (evalEqZero_3 ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : SubalgebraCarrier p c (evalEqZero_3 ht f) D n M' ν) {M : ℕ} (hM : ∀ β : elimInr dep, D + β.1.2 + 1 ≤ M)
    (hvalImpl : ∀ z : elimInr dep → ℤ, val t (wittVector_2 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (depInProof_23 p dep c K) (f.comp (aeval fun β : elimInr dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  integralIdentityMem β := by
    refine (iteratedPreimageIff ht).1 ((evalEqZero_3 ht f).mono ?_ (h.addMemComapSubmodule β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact submoduleSpanLeMem_2 (g.lead h hc a)
  point z := by
    have hR : AddCommMonoidData fun u w : elimInr dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, rangeWittVector p c D n β (z β.1.1)), (iteratedPreimageIff ht).1 ?_, ?_⟩
    · have := (evalEqZero_3 ht f).prodMemDep_2 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => rangeWittVector p c D n β (z β.1.1)) fun β _ => (evalEqZero_3 ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.powDistinct_3 hc β _)
      rwa [Finset.univ_sum_single fun β : elimInr dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : elimInr dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (depInProof_23 p dep c K z) =
          ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [depInProof_23, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, rangeCoeffIdentity, wittVector_2, map_intCast, RingHom.coe_coe, aeval_X]
      rw [hvalImpl, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.rangeIdentity_47 hc β (z β.1.1) (hM β)]
      exact (iteratedPreimageIff ht).1 (g.valuationIdentity_4 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.coeffEqRange_5 hc β
    refine ⟨f (rangeWittVector p c D n β ((p : ℤ) ^ β.1.2)), (iteratedPreimageIff ht).1 (h.powDistinct_3 hc β _), q, hq, ?_⟩
    rw [hvalImpl, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.rangeIdentity_47 hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => wittVectorEqOne_2 hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
