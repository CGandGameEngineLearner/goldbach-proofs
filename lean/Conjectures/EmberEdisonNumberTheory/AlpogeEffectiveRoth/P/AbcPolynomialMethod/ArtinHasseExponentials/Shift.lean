module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.InrGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.AffineHeightCondition

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure FamElimInrDepNilData (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ) (n : elimInr dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : elimInr dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem valueEqZero_53 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : FamImpl K A (elimInr dep → ℕ)} {D : ℕ} {n : elimInr dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.comapLinearMap (h : FamElimInrDepNilData p F D n) (β : elimInr dep) (i s : ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.comapLinearMap aIdentity_44 (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.zModEqZero (h : FamElimInrDepNilData p F D n) (β : elimInr dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.comapLinearMap β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def rangeWittVector (D : ℕ) (n : elimInr dep → ℕ → A) (β : elimInr dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, rangeCoeff_3 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.powDistinct_3 (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) (z : ℤ) :
    rangeWittVector p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AddCommMonoidData fun (m : ℕ) (w : elimInr dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (rangeLePow_5 D β.1.2), hw.2⟩) (F.prodMemDep_2 hR _ fun i _ => ?_)
  refine wittVectorMemN hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.comapLinearMap β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem FamElimInrDepNilData.rangeIdentity_47 (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * rangeWittVector p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.zModEqZero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, oneIdentity_47 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, rangeWittVector, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact mulEqOne_36 hc (valueEqZero_53 K) (h.nil β i) _

omit [Fintype ι] in
theorem FamElimInrDepNilData.coeffEqRange_5 (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      rangeCoeff_3 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using iccLePow (S := K) hc.zero (powNeZero_4 (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, wittVectorEqRange K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [wittVectorEqRange K hc.zero (Nat.lt_succ_self _), h.zModEqZero β (by omega)]
      exact iccLePow hc.zero (powNeZero_4 _)

variable (p) in
def shift (D : ℕ) : ProjectiveVarietiesCondition dep →+ (elimInr dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def mvPolynomialLeCard : Finset (Σ _ : elimInr dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem liftIff_2 {a : Σ _ : elimInr dep, ℕ} : a ∈ mvPolynomialLeCard dep ↔ a.2 ≤ a.1.1.2 := by
  simp [mvPolynomialLeCard]

variable (p c) in
def charPIsLocalRing (D : ℕ) (n : elimInr dep → ℕ → A) : idealMvPowerSeries A dep :=
  ∏ a ∈ mvPolynomialLeCard dep, cardEqAlgebraMap p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.addMemComapSubmodule (h : FamElimInrDepNilData p F D n) (β : elimInr dep) (e : ℕ) :
    n β (D + e) ∈ (F.comapSubmodule (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.addMemComapSubmodule_2 (h : FamElimInrDepNilData p F D n) (β : elimInr dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.comapSubmodule (shift p D)).G (DepCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.comapSubmodule _).mono (fun _ hs => hs ▸ depConditionSingle β hk) (h.addMemComapSubmodule β _)

omit [Fintype ι] [CharP K p] in
theorem FamElimInrDepNilData.nil' (h : FamElimInrDepNilData p F D n) (β : elimInr dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem FamElimInrDepNilData.nilInProof (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) : DepConstantCoeffDepData p (charPIsLocalRing p c D n) :=
  prodMembership_3 _ fun a _ => depInProof_39 hc (valueEqZero_53 K) _ _ (h.nil' a.1 _)

theorem FamElimInrDepNilData.comapSubmoduleBound_7 (h : FamElimInrDepNilData p F D n) (u : ι → ℕ) :
    submoduleInProof_113 p K (charPIsLocalRing p c D n) u ≤ (F.comapSubmodule (shift p D)).G (DepCondition p u) := by
  have hg : (F.comapSubmodule (shift p D)).IsLocalRingIdealCondition (fun I => DepCondition p (mapDomainEqDegree p I)) (charPIsLocalRing p c D n) :=
    FamImpl.IsLocalRingIdealCondition.inlMemInr (depGt_3 depConditionDep) _
      fun a ha => depInProof_45 (valueEqZero_53 K) depConditionDep (h.addMemComapSubmodule_2 a.1 (liftIff_2.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem FamElimInrDepNilData.depEqElimInr (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (z : ι → ℤ) :
    ev A dep (wittVector_2 p A z) (charPIsLocalRing p c D n) =
      ∏ β : elimInr dep, ∏ k ∈ Finset.range (β.1.2 + 1), rangeCoeff_3 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [charPIsLocalRing, map_prod, mvPolynomialLeCard, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [depIdentity_16 (valueEqZero_53 K), outPrimeEq hc.zero β.2 _ (h.nil β _), e]

theorem FamElimInrDepNilData.coeffMemComapSubmodule (h : FamElimInrDepNilData p F D n) (hc : WittVectorRangeCoeffToZModData p c) (β : elimInr dep) (hl : 0 < dep β.1.1) :
    (charPIsLocalRing p c D n).coeff (Finsupp.single (inrGt_3 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.comapSubmodule (shift p D)).G (DepConditionDegreeCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := depMemSingle hc (valueEqZero_53 K) depConditionDep mapAddAddLeAdd (mvPolynomialLeCard dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.addMemComapSubmodule_2 a.1 (liftIff_2.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : elimInr dep, ℕ) ∈ mvPolynomialLeCard dep := liftIff_2.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨hNeInProof, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := liftIff_2.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, heImpl⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have hSubmoduleIdentity_15 : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => hNeInProof (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, hSubmoduleIdentity_15])
  refine (F.comapSubmodule _).mono ?_ (h.addMemComapSubmodule γ _)
  rintro s rfl
  refine ⟨by rw [← heImpl, ← he]; exact depConditionSingle γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
