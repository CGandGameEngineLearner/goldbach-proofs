import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.Slice

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Arithmetic.AbcPolynomialMethod.IsOrderedAddMonoidPartialOrderTheory
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure SubalgebraEndIdemSupportIdentityData aevalEqZero_3)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries finsuppWeight valuationLtOne_2)

noncomputable section
namespace Arithmetic.AbcPolynomialMethod

section DepSubalgebraEndDegreeDepData
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : PrimeDepElimInrDepData p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem finsuppIdentity_38 {V : Type} [AddCommGroup V] (wt : elimInr dep → V) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem arithmeticIdentity_13 {V : Type} [AddCommGroup V] (wt : elimInr dep → V)
    (S : Finset (elimInr dep)) (t : elimInr dep → ℕ) :
    arithmeticInProof_118 (fun β => -wt β) S t = -arithmeticInProof_118 wt S t := by
  simp [arithmeticInProof_118]

omit [Fact p.Prime] [Fintype ι] in
private theorem finsuppEqToLex (a : ProjectiveVarietiesCondition dep) (l : ι) :
    Finsupp.weight (lexInProof p) a l = finsuppWeight p (valuationLtOne_2 {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, lexInProof, finsuppWeight, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem lexEqDep (t : elimInr dep → ℕ) (l : ι) :
    arithmeticInProof_118 (lexInProof p) ∅ t l = ∑ β ∈ aevalEqZero_3 dep {l}, elimInrDep_5 p t β := by
  simp only [arithmeticInProof_118, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, lexInProof, aevalEqZero_3,
    Finset.sum_filter, elimInrDep_5, valuationLtOne_2]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem finsuppEqLex {β : elimInr dep} {s : ProjectiveVarietiesCondition dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (lexInProof p) s = lexInProof p β := by
  funext l
  rw [finsuppEqToLex]
  have hb := (Z.hSupportMembership β s hs).2
  simp only [finsuppWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [lexInProof, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.hSupportMembership β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem lexNonneg_2 (β : elimInr dep) : 0 ≤ lexInProof p β := fun l =>
  div_nonneg (by unfold valuationLtOne_2; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem finsuppNonneg_5 (a : ProjectiveVarietiesCondition dep) : 0 ≤ Finsupp.weight (lexInProof p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (lexNonneg_2 β) _

omit [Fact p.Prime] in
private theorem lexNonneg (S : Finset (elimInr dep)) (t : elimInr dep → ℕ) :
    0 ≤ arithmeticInProof_118 (lexInProof p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (lexNonneg_2 β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem finsuppWeightBound (a : ProjectiveVarietiesCondition dep) (l : ι) : finsuppWeight p (valuationLtOne_2 {l}) a ≤ finsuppWeight p 1 a := by
  simp only [finsuppWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold valuationLtOne_2; split_ifs <;> simp

private theorem finsuppWeightEqDep (a : ProjectiveVarietiesCondition dep) (t : elimInr dep → ℕ)
    (hNeInProof : (depInProof_55 Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    finsuppWeight p (valuationLtOne_2 {l}) a = ∑ β ∈ aevalEqZero_3 dep {l}, elimInrDep_5 p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (depInProof_55 Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra hallImpl
    exact hNeInProof (mulEqZero_39 Z.G fun t' => not_not.1 fun h' => hallImpl ⟨t', h'⟩)
  have h₁ := univDep_2 Z h (lexInProof p)
    (fun β s hs => (finsuppEqLex Z hs).ge) a t t' ht'
  have h₂ := univDep_2 Z h (fun β => -lexInProof p β)
    (fun β s hs => by rw [finsuppIdentity_38, finsuppEqLex Z hs]) a t t' ht'
  rw [univEqZero_6, add_zero, add_zero] at h₁ h₂
  rw [arithmeticIdentity_13, finsuppIdentity_38, neg_le_neg_iff] at h₂
  rw [← finsuppEqToLex, ← lexEqDep]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem depIdentity_89 (β : elimInr dep) (a : ProjectiveVarietiesCondition dep) (ha : finsuppWeight p 1 a ≤ h) :
    (depInProof_55 Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (depInProof_55 Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (depMembership_25 β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ depNodup
  have hSortEqMvPolynomial : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ depGt_5
  have hToListEqSublist := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at hToListEqSublist
  have hdisj := List.disjoint_of_nodup_append hToListEqSublist.2
  have hl₂ : l₂.Nodup := hToListEqSublist.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at hSortEqMvPolynomial
  have hDep : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => hSortEqMvPolynomial.2.2 j hj β (by simp)
  set T := arithmeticInProof_178 p h β
  set F := rangeMvPolynomial Z h
  have hcomm : Commute (prodGt_6 Z F l₁) (subalgebraEnd_8 Z (Z.ϱ (MvPolynomial.X β))) :=
    commuteProdGt Z _ _ l₁ fun j hj =>
      commuteSubalgebraEnd Z h (fun e => hToListEqSublist.1.1 (e ▸ hj)) (hDep j hj)
  have hmainImpl : depInProof_55 Z h * subalgebraEnd_8 Z (Z.ϱ (MvPolynomial.X β)) =
      mvPolynomialInProof_350 Z β * depInProof_55 Z h - prodGt_6 Z F l₂ *
        ((mvPolynomialInProof_350 Z β - subalgebraEnd_8 Z (subalgebraEnd_5 Z β)) ^ (T + 1) *
          (subalgebraEnd_8 Z (slice Z β T) * prodGt_6 Z F l₁)) := by
    have hprodImpl : depInProof_55 Z h = prodGt_6 Z F l₂ * F β * prodGt_6 Z F l₁ := by
      rw [depInProof_55, hL, prodGtIdentity_2]; rfl
    rw [hprodImpl, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (prodGt_6 Z F l₂), subalgebraEndEqMvPolynomial,
      mul_sub, sub_mul, ← mul_assoc (prodGt_6 Z F l₂) (mvPolynomialInProof_350 Z β),
      ← (commuteMvPolynomial_2 Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (prodGt_6 Z F l₂ * ((mvPolynomialInProof_350 Z β - subalgebraEnd_8 Z (subalgebraEnd_5 Z β)) ^ (T + 1) *
      (subalgebraEnd_8 Z (slice Z β T) * prodGt_6 Z F l₁))).coeff a = 0 := by
    refine xEqZero_30 Z.G fun t t' => not_not.1 fun hNeInProof => ?_
    set S' := insert β l₁.toFinset
    have hToFinset : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => hDep γ (by simpa using hγ)
    have hd := fun s hs => insertNotMem Z hToFinset (β := β) (s := s) hs
    have hA := (mvPolynomialInProof_394 Z (lexInProof p) β S').intermediateFieldGt
      (subalgebraEnd_9 Z (lexInProof p) hd fun s hs => (finsuppEqLex Z hs).ge)
    have hG := addNonnegGt (G := Z.G) (finsuppNonneg_5 (p := p))
      (lexNonneg (p := p) S') (subalgebraEnd_8 Z (slice Z β T) * prodGt_6 Z F l₁)
    have hL₂ := toFinsetBound Z (lexInProof p) F
      (fun γ _ hγ hS => insertInProof_2 Z h _ (fun s hs => (finsuppEqLex Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hToListEqSublist.1.2 hγ, hdisj (by simpa using hmem) hγ])
      hSortEqMvPolynomial.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSortEqMvPolynomial.2.1.1 b hb, hSortEqMvPolynomial.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' hNeInProof
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := depMembership_25 γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, univEqZero_6] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, finsuppEqToLex, lexInProof] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have hvalImpl : ((T + 1) • (valuationLtOne_2 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, arithmeticInProof_178, valuationLtOne_2, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hvalImpl] at hl
    have := (finsuppWeightBound a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) hmainImpl
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [subalgebraEndEqAddMonoidAlgebra, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, mvPolynomialInProof_350]
  split_ifs with hFinsuppDistinct
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [hFinsuppDistinct] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hFinsuppDistinct)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem addLeFinsupp {β : elimInr dep} {s : ProjectiveVarietiesCondition dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : elimInr dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : finsuppWeight p 1 s ≤
      Finsupp.weight (fun _ : elimInr dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [finsuppWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (ordStrictBound Z hs hγ))
  rw [(Z.hSupportMembership β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem elimInrEqSum_2 (t : elimInr dep → ℕ) :
    arithmeticInProof_118 (fun _ : elimInr dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [arithmeticInProof_118]

private theorem elimInrGtUniv :
    CoeffFinsuppCondition Z.G (fun _ : elimInr dep => (1 : ℝ)) (arithmeticInProof_118 (fun _ => (1 : ℝ)) ∅)
      (arithmeticInProof_118 (fun _ => (1 : ℝ)) Finset.univ)
      (depInProof_55 Z h - prodGt_6 Z (rangeMvPolynomial_2 Z h) (detGtFromBlocks dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : elimInr dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (addLeFinsupp Z hs)
  have := toFinsetBound_2 Z (fun _ => (1 : ℝ)) (rangeMvPolynomial Z h) (rangeMvPolynomial_2 Z h)
    (fun β _ hβ hS => insertInProof_2 Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => insertInProof_3 Z h _ β hβ)
    (fun β _ hβ hS => insertInProof Z h _ zero_le_one
      (fun s hs => addLeFinsupp Z hs) hβ hS)
    (detGtFromBlocks dep) ∅ depNodup (by simp) depGt_5 (by simp)
  rwa [Finset.empty_union, depEqUniv] at this

omit [DecidableEq ι] in
private theorem depEqFinsupp_2 (u : elimInr dep → ℕ) :
    depInProof_12 (detGtFromBlocks dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [depInProof_12, ← List.sum_toFinset _ depNodup, depEqUniv,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem depEqSubalgebraEnd {a u : elimInr dep → ℕ} (hu : ∀ β, u β ≤ arithmeticInProof_178 p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (depInProof_55 Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then subalgebraEnd_4 Z (detGtFromBlocks dep) (fun β => arithmeticInProof_178 p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (depInProof_55 Z h - prodGt_6 Z (rangeMvPolynomial_2 Z h) (detGtFromBlocks dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine mulEqZero_39 Z.G fun t' => not_not.1 fun hNeInProof => ?_
    have key := elimInrGtUniv Z h _ u t' hNeInProof
    rw [univEqZero_6, add_zero, Finsupp.weight_eq_sum, elimInrEqSum_2] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (prodGt_6 Z (rangeMvPolynomial_2 Z h) (detGtFromBlocks dep)) (depInProof_55 Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← subalgebraEndEqAddMonoidAlgebra,
    prodGtEqAddMonoidAlgebra Z h u _ depNodup, ite_eq_left (fun β _ => hu β),
    subalgebraEndEqAddMonoidAlgebra, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, depEqFinsupp_2]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem kernelEqSub :
    Z.kernel h = Sub.subInProof_18 (subalgebraEnd_4 Z (detGtFromBlocks dep) (arithmeticInProof_178 p h)) ⊥ := by
  rw [subalgebraEndIdentity Z depPerm]; rfl

private theorem kernelInProof_2 : Z.G.IsLocalRingIdealCondition (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := existsSubalgebraEnd Z (detGtFromBlocks dep) (arithmeticInProof_178 p h)
  rw [kernelEqSub]
  exact Z.G.subInProof_79 (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem powPosCastPosLe {t : elimInr dep → ℕ} (ht : ∀ β, elimInrDep_5 p t β ≤ h) (β : elimInr dep) :
    t β ≤ arithmeticInProof_178 p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [elimInrDep_5, div_le_iff₀ hk] at this
  rw [arithmeticInProof_178]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem sLeDep_2 (F : Finset (elimInr dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ arithmeticInProof_178 p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.intermediateFieldGt ↑F →
    (∀ t ∈ F, S.subInProof_3 ((depInProof_55 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    rank S ≤ ∑ t ∈ F, rank (Z.kernel h ⊓ Z.G.intermediateFieldGt {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.emptyEqBot, le_bot_iff] at hS
    rw [hS, FiniteMassSubmoduleSystem.rank_bot, Finset.sum_empty]
  intro a s ha hminImpl ih prodMulDistribHprod S hS hkill
  set x := (depInProof_55 Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have hinsImpl : Z.G.degreeOfEqMinpoly ↑(insert a s) = Z.G.π a + Z.G.degreeOfEqMinpoly ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.unionEqAdd (by simpa using ha), Z.G.inlIdentitySumEqSingleEq]
  have hxs : x * Z.G.degreeOfEqMinpoly ↑s = 0 := by
    rw [sumIdentity_423, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [depEqSubalgebraEnd Z h (prodMulDistribHprod u (Finset.mem_insert_of_mem hu)) (hminImpl u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      subalgebraEnd_4 Z (detGtFromBlocks dep) (fun β => arithmeticInProof_178 p h β - a β) * Z.G.π a := by
    rw [depEqSubalgebraEnd Z h (prodMulDistribHprod a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : subalgebraEnd_4 Z (detGtFromBlocks dep) (arithmeticInProof_178 p h) = subalgebraEnd_4 Z (detGtFromBlocks dep) a *
      subalgebraEnd_4 Z (detGtFromBlocks dep) (fun β => arithmeticInProof_178 p h β - a β) := by
    rw [← subalgebraEndIdentity_2]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (prodMulDistribHprod a (Finset.mem_insert_self a s) β)]
  have hopImpl : subalgebraEnd_4 Z (detGtFromBlocks dep) (arithmeticInProof_178 p h) * Z.G.π a =
      subalgebraEnd_4 Z (detGtFromBlocks dep) a * (x * Z.G.degreeOfEqMinpoly ↑(insert a s)) := by
    rw [hinsImpl, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.degreeOfEqMinpoly ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (iffInterSelf Z.G).1 (hS hy)
  have hzeroImpl : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.subInProof_3 x).1 := ⟨y, hy, rfl⟩
    rw [hkill a (Finset.mem_insert_self a s), subIff_40] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, subIdentity_6 (Z.G.π a) S]
  refine add_le_add (strictMono_rank.monotone (le_inf ?_ ?_))
    (ih (fun t ht => prodMulDistribHprod t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [kernelEqSub, Sub.iffIffSub_2, subIff_40]
    funext i
    change (subalgebraEnd_4 Z (detGtFromBlocks dep) (arithmeticInProof_178 p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← mulIdentity_604, hopImpl, mulIdentity_604, mulIdentity_604, hfix y hy i, hzeroImpl y hy i, map_zero]
  · rw [SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, Z.G.inlIdentitySumEqSingleEq]
    exact (Sub.galoisConnectionSub _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [iffInterSelf]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (subIff_40.1 (Sub.iffIffSub_2.1 hyk)) i
    rw [hinsImpl] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.degreeOfEqMinpoly ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.galoisConnectionSub _).monotone_l inf_le_left).trans
      (hkill t (Finset.mem_insert_of_mem ht)).le)

private theorem kernelBound (H : Set (elimInr dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, elimInrDep_5 p t β ≤ h) (hS : S ≤ Z.G.intermediateFieldGt H)
    (hkill : ∀ t ∈ H, S.subInProof_3 ((depInProof_55 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    rank S ≤ rank (Z.G.intermediateFieldGt H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (arithmeticInProof_178 p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (elimInr dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (powPosCastPosLe h (hH t ht) β), ht⟩⟩
  have prodMulDistribHprod : ∀ t ∈ F, ∀ β, t β ≤ arithmeticInProof_178 p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS hkill ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (elimInr dep → ℕ))) = ↑F := by ext; simp
  calc rank S ≤ ∑ t ∈ F, rank (Z.kernel h ⊓ Z.G.intermediateFieldGt {t}) := sLeDep_2 Z h F prodMulDistribHprod S hS hkill
    _ = rank (Z.kernel h ⊓ Z.G.intermediateFieldGt ↑F) := by
      rw [← hU, (kernelInProof_2 Z h).sumIdentity_93 F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = rank (Z.G.intermediateFieldGt ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end DepSubalgebraEndDegreeDepData

theorem depCoeff_3 : PrimeDepCondition_32 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (depInProof_55 Z h).coeff
     degree := finsuppWeightEqDep Z h
     linear := depIdentity_89 Z h
     short := kernelBound Z h }⟩

end Arithmetic.AbcPolynomialMethod
