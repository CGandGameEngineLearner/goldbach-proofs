module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SubfieldSubmoduleCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.EraseOfNotMemSupportSpanSingletonSmulLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : subringInProof_5 p m} {s q : ZMod (p ^ (m + 1))}

theorem torEqY {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : subgroupSub (n.tor p D t) • y = y :=
  subgroupSubEqX fun a => MatrixZModCondition.stabInProof (h a) _

theorem torEqY_2 {n : MatrixZModCondition Ω} {y : Ω.F} (h : n.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : subgroupSub (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, torEqY h]

theorem torEqSubfield_3 (g : stableGLModPow p m) (n : MatrixZModCondition Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • subgroupSub (n.tor p D t)⁻¹ • y = subgroupSub ((X.subfieldInProof_8 g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.torEqSubfield, mul_smul]

theorem powBoundIdentity_8 {g : stableGLModPow p m} (h : SubringSubmoduleSubfieldCondition g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (y : Ω.F) :
    X.a g • subgroupSub ((X.powBoundInProof_16 k).tor p D t)⁻¹ • y = subgroupSub ((X.powBoundInProof_16 k).tor p D t)⁻¹ • X.a g • y := by
  rw [torEqSubfield_3, X.subfieldEqPowBound h]

theorem mulIdentity_844 {g g' : stableGLModPow p m} (h : SubringSubmoduleSubfieldCondition g k k) (h' : SubringSubmoduleSubfieldCondition g' k k) : SubringSubmoduleSubfieldCondition (g * g') k k := fun w => by
  rw [mulIdentity_18, h' w, h w]

abbrev starIdentity (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem starIdentity_31 (h : SubIffFamCondition a b c d) : SubringSubmoduleSubfieldCondition (subgroupZMod_16 q a b c d) (starIdentity a c) (starIdentity a c) :=
  mulIdentity_844 (submoduleInProof_133 (by simp [h.ac, h.ac.symm]) q)
    (submoduleInProof_133 (by simp [h.differentiableOnIdentity.symm, h.toAffinePoint, h.ad.symm, h.cd.symm]) q)

theorem subringConditionFinsupp_2 (h : a ≠ b) (hs : IsUnit s) : X.SubringCondition_6 (Finsupp.single a 1) (primrecGtUnpair_2 i a b s) := by
  obtain ⟨c, d, h⟩ := existsEraseOfNotMemSupport h
  have f₀ : X.SubringCondition_6 (starIdentity a c) (primrecGtUnpair_2 0 c d s) := .add
    (.subringCondition_2 (.inl (aevalIdentitySup _ _ _ _)) (finsuppSingle_15 (supLeLe_2 h.ac h.ad))) (X.subringConditionFinsupp_3 h.cd hs)
  have f₁ := f₀.map (starIdentity_31 (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (aevalIdentitySup _ _ _ _))
  have fg := (iffNIdentityInvMulCancel (g := subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (aevalIdentitySup 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((starIdentity a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [subgroupZModIdentity_2 h, e] at f₂

def aevalIff_5 (a c : ℕ) (N : subringInProof_5 p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.F := subgroupSub ((X.powBoundInProof_16 (starIdentity a c)).tor p D t)⁻¹ • X.ζ N

theorem aevalIffGt_2 (h : SubIffFamCondition a b c d) (hs : IsUnit s) (t : ι → (PrimeFieldClosure p)ˣ) :
    AtTopCondition p (fun D x => aevalIff_5 X a c (primrecGtUnpair_2 i a b s) D (t x)) fun D x => X.argInProof_4 i a b s D (t x) := by
  have k : (X.powBoundInProof_16 (Finsupp.single c 1)).DifferentiableOnIccCondition (X.ζ (primrecGtUnpair_2 i a b s)) :=
    X.powBoundInProof_24 (.inl (aevalIdentitySup _ _ _ _)) (finsuppSingle_15 (supLeLe_2 h.ac.symm h.toAffinePoint.symm))
  have := SubfieldActSubgroupZModModulesData.powBoundGt ((subringConditionFinsupp_2 X (i := i) h.differentiableOnIdentity hs).evalEqZero_3 ι) (AtTopOfForallCondition.zeroDivStab fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, torEqY k] at this
  simp only [map_inv (MatrixZModCondition.tor _ _ _)] at this
  exact this

theorem submoduleIdentity_173 (h : SubIffFamCondition a b c d) (t : (PrimeFieldClosure p)ˣ) :
    X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) • X.argInProof_4 i a b s D t = X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b s D t := by
  have g : SubringSubmoduleSubfieldCondition (submoduleInProof_42 c (basisVec d : VectorModPow p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using submoduleInProof_133 (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, SubfieldActSubgroupZModModulesData.argInProof_4, SubfieldActSubgroupZModModulesData.nlImpl, powBoundIdentity_8 X g, X.zModSubfieldEq _ (.inl (aevalIdentitySup _ _ _ _)),
    submoduleEqN _ (supLeLe_2 h.ac.symm h.toAffinePoint.symm)]

abbrev IsCMCondition (p : ℕ) [Fact p.Prime] : Type := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1}

theorem isCMConditionSubmodule_2 (h : SubIffFamCondition a b c d) : AtTopCondition p (ι := IsCMCondition p)
    (fun D x => X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) • aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 q a b c d) (primrecGtUnpair_2 0 c d (-1))) D x.1.1)
    fun D x => aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 q a b c d) (primrecGtUnpair_2 0 c d 1)) D x.1.2 := by
  have comm : submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d) = submoduleInProof_42 c (basisVec d) * submoduleInProof_42 a (basisVec b : VectorModPow p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [mulIdentity_106, submoduleEqErase, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.toAffinePoint.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : AtTopCondition p (ι := IsCMCondition p)
      (fun D x => X.a (submoduleInProof_42 c (basisVec d) * submoduleInProof_42 a (basisVec b)) • aevalIff_5 X c a (primrecGtUnpair_2 0 c d (-1)) D x.1.1)
      fun D x => aevalIff_5 X c a (primrecGtUnpair_2 0 c d 1) D x.1.2 := by
    refine ((aevalIffGt_2 X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [submoduleIdentity_173 X h.symm]
    exact (X.ofForallSubmoduleTor h.cd).trans (aevalIffGt_2 X h.symm isUnit_one _).symm
  have move : ∀ s D t, aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 q a b c d) (primrecGtUnpair_2 0 c d s)) D t =
      X.a (subgroupZMod_16 q a b c d) • aevalIff_5 X c a (primrecGtUnpair_2 0 c d s) D t := fun s D t => by
    rw [aevalIff_5, aevalIff_5, show starIdentity c a = starIdentity a c from add_comm _ _, powBoundIdentity_8 X (starIdentity_31 h),
      X.zModSubfieldEq _ (.inl (aevalIdentitySup _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, submoduleEqSubgroupZMod h]
  simp only [map_mul X.a (subgroupZMod_16 q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (subgroupZMod_16 q a b c d)

theorem aevalIffIdentity_9 (h : SubIffFamCondition a b c d) (hi : i ≤ m) (t : (PrimeFieldClosure p)ˣ) :
    aevalIff_5 X a c (valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s)) D t ⊞₂ X.ζ (natDegreeNeEval_2 1 c d) =
      aevalIff_5 X a c (primrecGtUnpair_2 i a b s) D t ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d) := by
  have fix : ∀ q, subgroupSub ((X.powBoundInProof_16 (starIdentity a c)).tor p D t)⁻¹ • X.ζ (natDegreeNeEval_2 q c d) = X.ζ (natDegreeNeEval_2 q c d) := fun q =>
    torEqY_2 (X.powBoundInProof_24 (.inl aevalIdentitySup_2) (finsuppSingleSupLe _)) D t
  have finSuccEquivGtScalarColumnImage : Disjoint (primrecGtUnpair_2 i a b s) (natDegreeNeEval_2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (isComplSubring h.cd).disjoint.symm.mono
      (le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm) (supLeLe_2 h.ad.symm h.valuationLePow.symm)) oneSmulSupLeSupLe
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), aevalIff_5, aevalIff_5, ← subgroupInProof_17.boxIdentity, ← subgroupInProof_17.boxIdentity, ← subgroupInProof_17.boxIdentity,
    ← X.aevalIdentityIdentity_11 (.inl (aevalIdentitySup _ _ _ _)) (.inl aevalIdentitySup_2) finSuccEquivGtScalarColumnImage,
    X.bGt.mod _ _ (.inl (iffNIdentityInvMulCancel.2 (aevalIdentitySup _ _ _ _))) (.inl aevalIdentitySup_2),
    X.bGt.mod (_ ⊔ _) _ (.inl ((aevalIdentitySup _ _ _ _).sup aevalIdentitySup_2)) (.inl aevalIdentitySup_2), subgroupZModIdentity_4 h, subgroupZModEqZMod h hi, disjointMonoLeftEq h,
    sup_assoc, sup_eq_right.2 oneSmulSupLeSupLe]

theorem submoduleIdentity_117 (h : SubIffFamCondition a b c d) : X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) • X.ζ (natDegreeNeEval_2 q c d) = X.ζ (natDegreeNeEval_2 q c d) := by
  rw [X.zModSubfieldEq _ (.inl aevalIdentitySup_2), mulIdentity_18, submoduleIdentity_64 h.cd, submoduleEqN _ (supLeSubmoduleSubfieldLe h.ac h.ad)]

theorem isCMConditionSubmodule (h : SubIffFamCondition a b c d) (hi : i ≤ m) : AtTopCondition p (ι := IsCMCondition p)
    (fun D x => X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b (-1) D x.1.1 ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d))
    fun D x => X.argInProof_4 i a b 1 D x.1.2 ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d) := by
  have r := (isCMConditionSubmodule_2 X (q := p ^ i) h).box (AtTopCondition.reflImpl fun _ _ => X.ζ (natDegreeNeEval_2 1 c d))
  conv at r => enter [2, D, x]; rw [← submoduleIdentity_117 X h, ← subgroupInProof_17.boxIdentity]
  simp only [aevalIffIdentity_9 X h hi, subgroupInProof_17.boxIdentity, submoduleIdentity_117 X h] at r
  have l := (aevalIffGt_2 X (i := i) h isUnit_one.neg fun x : IsCMCondition p => x.1.1).smul
    fun _ _ => X.a (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d))
  simp only [submoduleIdentity_173 X h] at l
  exact ((l.symm.box (.reflImpl _)).box (.reflImpl _)).trans
    (r.trans (((aevalIffGt_2 X h isUnit_one _).box (.reflImpl _)).box (.reflImpl _)))

def SubringSubfieldCondition_2 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : subringInProof_5 p m) (n : MatrixZModCondition Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.totalDegreeIffEval = X.ζ (hyp 1 a) ∧
    x = subgroupSub (n.tor p D t)⁻¹ • X.ζ B

theorem leInfInProof (h : SubIffFamCondition a b c d) (t : (PrimeFieldClosure p)ˣ) : SubringSubfieldCondition_2 X a c d (X.argInProof_4 i a b s D t) :=
  ⟨_, _, X.nlImpl a, D, t, ⟨aevalIdentity_141 _, le_inf (aevalIdentityBound (by simp [h.ac.symm])) (aevalIdentityBound (by simp [h.ad.symm]))⟩,
    ⟨aevalIdentitySup _ _ _ _, le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm) (supLeLe_2 h.ad.symm h.valuationLePow.symm)⟩,
    X.aevalIdentityIdentity_2 a, X.submoduleIdentityPowBoundEq a, rfl⟩

theorem submoduleInProof_409 (h : SubIffFamCondition a b c d) (t : (PrimeFieldClosure p)ˣ) : SubringSubfieldCondition_2 X a c d (X.a (submoduleInProof_42 a (basisVec b)) • X.argInProof_4 i a b s D t) := by
  refine ⟨valuationStrictBound (submoduleInProof_42 a (basisVec b)) (aevalIdentity_2 (basisVec a)), primrecGtUnpair_2 i a b (s + 1), X.subfieldInProof_8 (submoduleInProof_42 a (basisVec b)) (X.nlImpl a), D, t,
    ⟨iffNIdentityInvMulCancel.2 (aevalIdentity_141 _), ?_⟩,
    ⟨aevalIdentitySup _ _ _ _, le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm) (supLeLe_2 h.ad.symm h.valuationLePow.symm)⟩, ?_, ?_, ?_⟩
  · rw [aevalIdentityIdentity_3, submoduleEqErase]
    exact le_inf (aevalIdentityBound (by simp [h.ac.symm, h.toAffinePoint.symm]))
      (aevalIdentityBound (by simp [h.ad.symm, h.valuationLePow.symm]))
  · rw [← X.zModSubfieldEq _ (.inl (aevalIdentity_141 _)), ← X.aevalIdentityIdentity_2]; rfl
  · rw [← submoduleEqN (basisVec b) (le_refl (hyp 1 a)), ← X.zModSubfieldEq _ (.inr (filterUpwardsEventuallyNeAtTop _ _)), ← X.submoduleIdentityPowBoundEq]; rfl
  · rw [SubfieldActSubgroupZModModulesData.argInProof_4, torEqSubfield_3, X.zModSubfieldEq _ (.inl (aevalIdentitySup _ _ _ _)), ← submoduleEqAdd h.differentiableOnIdentity, one_smul]

variable {X} {x : Ω.F}

theorem subringInProof_263 : AtTopCondition_4 (hyp 1 c ⊓ hyp 1 d : subringInProof_5 p m) := (filterUpwardsEventuallyNeAtTop _ _).degreeOfLeN (filterUpwardsEventuallyNeAtTop _ _)

theorem SubringSubfieldCondition_2.comapBound (h : SubIffFamCondition a b c d) (hx : SubringSubfieldCondition_2 X a c d x) :
    (X.oneLtLog aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd)).DifferentiableOnIccCondition x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, totalDegreeIffEval, rfl⟩ := hx
  have le := fun {N} => X.bGt.toSubfieldSubringMassModulesData.comapBoundHA (N := N) aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd)
  refine MatrixZModCondition.CommuteIsHomogeneousCondition.comapBound (MatrixZModCondition.CommuteIsHomogeneousCondition.fderivIdentity (MatrixZModCondition.topStabIff ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact totalDegreeIffEval ▸ X.bGt.toSubfieldSubringMassModulesData.comapBoundHA_2 aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd) (.inr (filterUpwardsEventuallyNeAtTop _ _))
      (.inl (supLeSubmoduleSubfieldLe h.ac h.ad))

theorem SubringSubfieldCondition_2.over (h : SubIffFamCondition a b c d) (hx : SubringSubfieldCondition_2 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | FinrankIdentityCondition 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, totalDegreeIffEval, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : subringInProof_5 p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .mvPolynomialIdentity (.fderivIdentity (.instMulIdentityCard ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact totalDegreeIffEval ▸ .zeta (.inr ⟨filterUpwardsEventuallyNeAtTop _ _, subgroupZModIff.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem subringBGt (h : SubIffFamCondition a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, SubringSubfieldCondition_2 X a c d (x D l))
    (hy : ∀ D l, SubringSubfieldCondition_2 X a c d (y D l))
    (r : AtTopCondition p (fun D l => x D l ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d))
      fun D l => y D l ⊞₂ X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (natDegreeNeEval_2 1 c d)) : AtTopCondition p x y := by
  let n := X.oneLtLog aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd)
  have z : n.DifferentiableOnIccCondition (X.ζ (natDegreeNeEval_2 (p ^ (m + 1 - i)) c d)) :=
    X.bGt.toSubfieldSubringMassModulesData.comapBoundHA aevalIdentitySup_2 subringInProof_263 (isComplSubring h.cd) (.inl aevalIdentitySup_2) (.inl oneSmulSupLeSupLe)
  obtain ⟨e, he⟩ := AtTopCondition.equivEqZero n.topInProof (fun D l => n.topInProof.stepInProof ((hx D l).comapBound h) z)
    (fun D l => n.topInProof.stepInProof ((hy D l).comapBound h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine SubfieldActSubgroupZModModulesData.inductionOnEmpty 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact zModEqFinrankIdentity (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem subringBGtSubmodule (hi : i ≤ m) (h : a ≠ b) : X.SubfieldSubmoduleCondition i a b := by
  obtain ⟨c, d, h⟩ := existsEraseOfNotMemSupport h
  exact subringBGt h hi (fun _ _ => submoduleInProof_409 X h _) (fun _ _ => leInfInProof X h _) (isCMConditionSubmodule X h hi)

end ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
