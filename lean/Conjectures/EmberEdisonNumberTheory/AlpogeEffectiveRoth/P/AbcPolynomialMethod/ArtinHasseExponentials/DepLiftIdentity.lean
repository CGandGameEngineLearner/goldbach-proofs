import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.LiftIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.FinsuppWeightIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule2

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure subringInProof aevalIdentity_3 SubalgebraEndIdemSupportIdentityData SubalgebraEndRepCellData MatrixMvPolynomialMatrixZeroLocus IdealIndRenameBindData idealSpan fIff)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RestrictSupportUnivSpanRightTheory (emptyEqZero mulIdentity_224 mulEqZero_13
  fEqZero_5 hneSupportLe submoduleSubalgebraEnd commuteInProof_9 finsuppWeightIdentity)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries wittVector_2 finsuppWeight affineHeightImpl valuationLtOne_2 Lift iteratedPreimage submoduleInProof_196 mapDomainEqDegree val)

section AlgebraMapCardCondition
variable {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {B : Type}

private def arithmeticInProof_344 (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem powEqAdd_33 {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    arithmeticInProof_344 p D (d + p ^ D • s) = arithmeticInProof_344 p D d + s :=
  funext fun β => by
    simp only [arithmeticInProof_344, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem finsuppIdentity_126 (p : ℕ) (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (arithmeticInProof_344 p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.degreeOfEqMinpoly (arithmeticInProof_344 p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem sumIdentity_554 {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem finsuppIdentity_120 (p : ℕ) (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (arithmeticInProof_344 p D) G.π t = G.degreeOfEqMinpoly (arithmeticInProof_344 p D ⁻¹' {t}) := by
  rw [← finsuppIdentity_126]
  classical
  convert (sumIdentity_554 _ t).symm

private def finsuppMapDomain_5 (p : ℕ) (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)) (D : ℕ) : SubalgebraEndIdemSupportIdentityData N (B → ℕ) where
  π := Finsupp.mapDomain (arithmeticInProof_344 p D) G.π
  idem t := by rw [finsuppIdentity_120, G.mulEqInter, Set.inter_self]
  supportIdentity t t' h := by
    rw [finsuppIdentity_120, finsuppIdentity_120, G.mulEqInter, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      emptyEqZero]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem finsuppIdentityEq (p : ℕ) (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (finsuppMapDomain_5 p G D).π t = G.degreeOfEqMinpoly (arithmeticInProof_344 p D ⁻¹' {t}) :=
  finsuppIdentity_120 p G D t

private theorem subFinsuppIdentityEq (p : ℕ) (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (finsuppMapDomain_5 p G D).intermediateFieldGt H = G.intermediateFieldGt (arithmeticInProof_344 p D ⁻¹' H) := by
  change Sub.subInProof_3 ((finsuppMapDomain_5 p G D).degreeOfEqMinpoly H) ⊤ = Sub.subInProof_3 (G.degreeOfEqMinpoly _) ⊤
  rw [← finsuppIdentity_126]
  rfl

private theorem sBound_13 {ι : Type} {G : SubalgebraEndIdemSupportIdentityData N ι} {S : N.Sub Unit} (h : G.IsLocalRingIdealCondition S)
    (s : Set ι) : S.subInProof_3 (G.degreeOfEqMinpoly s) ≤ S := by
  classical
  unfold SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.subInProof_3 f ≤ S)
    (fun f g hf hg => (Sub.addBound_11 f g S).trans (sup_le hf hg))
    ((Sub.botIdentity S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.botIdentity S).trans_le bot_le

private theorem sBound_23 {p D : ℕ} {G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)} {S : N.Sub Unit} (h : G.IsLocalRingIdealCondition S) :
    (finsuppMapDomain_5 p G D).IsLocalRingIdealCondition S :=
  fun t => by rw [finsuppIdentityEq]; exact sBound_13 h _

private theorem mulEqAdd_176 {p : ℕ} (hp : 0 < p) {G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)} {D : ℕ} {f : N.toSubmoduleSystem.subalgebraEnd}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (finsuppMapDomain_5 p G D).π t = (finsuppMapDomain_5 p G D).π (t + s) * f := by
  rw [finsuppIdentityEq, finsuppIdentityEq]
  set A := arithmeticInProof_344 p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ arithmeticInProof_344 p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, powEqAdd_33 hp]
    exact add_left_inj s
  have split : G.degreeOfEqMinpoly A + G.degreeOfEqMinpoly Aᶜ = 1 := by
    rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne_2]
  calc f * G.degreeOfEqMinpoly A = G.degreeOfEqMinpoly (arithmeticInProof_344 p D ⁻¹' {t + s}) * f * G.degreeOfEqMinpoly A :=
        (mulIdentity_224 G h fun d hd => (mem d).2 hd).symm
    _ = G.degreeOfEqMinpoly (arithmeticInProof_344 p D ⁻¹' {t + s}) * f * (G.degreeOfEqMinpoly A + G.degreeOfEqMinpoly Aᶜ) := by
        rw [mul_add, mulEqZero_13 (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end AlgebraMapCardCondition

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem comapBound_11 (D : ℕ) (d : elimInr dep → ℕ) (β : elimInr dep) :
    elimInrDep_5 p (arithmeticInProof_344 p D d) β ≤ PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D d β ∧
      PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D d β ≤ elimInrDep_5 p (arithmeticInProof_344 p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have hk0Impl : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [PrimePowerModules.WittCellGeometry.comapInProof, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one hk0Impl).2 hk
  simp only [elimInrDep_5, arithmeticInProof_344]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo hk0Impl.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi hk0Impl.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem comapBoundAbsLe {D : ℕ} {d : elimInr dep → ℕ} {β : elimInr dep} {y r : ℝ}
    (h : |y - PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D d β| ≤ r) :
    |y - elimInrDep_5 p (arithmeticInProof_344 p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := comapBound_11 (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem comapBound_7 {D : ℕ} {d w : elimInr dep → ℕ} {β : elimInr dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D (d + w) β ≤
      PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D (d + w) β =
      PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [PrimePowerModules.WittCellGeometry.comapInProof, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurableSetBound (P : IdealIndRenameBindData) (a : elimInr dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : subringInProof (elimInr dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurableSubring).sub_const _).abs) measurable_const

variable {N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)}

omit [Finite ι] in
private theorem iteratedPreimageBound_4 {E : Type} [Ring E] [Algebra (intermediateFieldAlgebraicClosure p) E] {C : elimInr dep → ℕ}
    {t : ProjectiveVarietiesCondition C →₀ E} {Q Q' : (elimInr dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    iteratedPreimage p (intermediateFieldAlgebraicClosure p) t Q ≤ iteratedPreimage p (intermediateFieldAlgebraicClosure p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem mulEqPow_57 (a : SubalgebraEndRepCellData N (fIff dep)) {D : ℕ} {s : ProjectiveVarietiesCondition dep} {f : N.toSubmoduleSystem.subalgebraEnd}
    (h : f ∈ submoduleInProof_196 p (intermediateFieldAlgebraicClosure p) D a.T s) (d : elimInr dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show mapDomainEqDegree p I = p ^ D • (s : elimInr dep → ℕ) from funext hI]
    exact a.hMulEqAdd_2 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem addBound_496 (a : SubalgebraEndRepCellData N (fIff dep)) {Q : (elimInr dep → ℕ) → Prop}
    {f : N.toSubmoduleSystem.subalgebraEnd} (h : f ∈ iteratedPreimage p (intermediateFieldAlgebraicClosure p) a.T Q) (H : Set (elimInr dep → ℕ)) :
    (a.G.intermediateFieldGt H).subInProof_3 f ≤ a.G.intermediateFieldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := submoduleSubalgebraEnd _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact hneSupportLe _ (a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem fEqZero_45 (a : SubalgebraEndRepCellData N (fIff dep)) {Q : (elimInr dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toSubmoduleSystem.subalgebraEnd} (h : f ∈ iteratedPreimage p (intermediateFieldAlgebraicClosure p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (intermediateFieldAlgebraicClosure p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (intermediateFieldAlgebraicClosure p)).2
    (fEqZero_5 a.G fun d => by rw [a.hMulEqAdd_2, hQ d _ hI, zero_mul])

variable {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} {X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ} {P : IdealIndRenameBindData} {D : ℕ} {η : ℝ}

private theorem valueEqZero_1266 (g : ComapMoveIdealSpanDepData X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : ProjectiveVarietiesCondition (ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.elimInrDep (fIff dep))) (β : elimInr dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine fEqZero_5 g.a.G fun d => ?_
  have zero : g.a.G.π (d + mapDomainEqDegree p I) = 0 := by
    by_contra hNeInProof
    have top := g.L.top _ hNeInProof β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + mapDomainEqDegree p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [PrimePowerModules.WittCellGeometry.comapInProof, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.hMulEqAdd_2, zero, zero_mul]

private theorem fEqZero_50 (g : ComapMoveIdealSpanDepData X P D η)
    (hp : Fintype.card (elimInr dep) * (P.R + P.Δ + 2) < p) {f : g.N.toSubmoduleSystem.subalgebraEnd}
    (h : f ∈ iteratedPreimage p (intermediateFieldAlgebraicClosure p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine fEqZero_45 g.a (fun d w hw => ?_) h
  by_contra hNeInProof
  have up : ∑ β, PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D (d + w) β ≤
      Fintype.card (elimInr dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D (d + w) β ≤ ∑ _β : elimInr dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ hNeInProof β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, PrimePowerModules.WittCellGeometry.comapInProof p (fIff dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def liftMonoInProof (g : ComapMoveIdealSpanDepData X P D η) :
    LiftSubMonoDepData X P η (finsuppMapDomain_5 p g.a.G D) (elimInrDep_5 p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  hLiftIdentity := g.L.hLiftIdentity
  length := g.L.length
  submoduleIdentity S h := sBound_23 (g.L.submoduleIdentity S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(comapBound_11 (p := p) D d β).1]
  le_lift t := by
    rw [subFinsuppIdentityEq]
    refine g.a.G.coordLeWithZero fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.cellBound
      (P.measurableSetSubring_2.inter (measurableSetBound P _ _))
      (P.measurableSetSubring_2.inter (measurableSetBound P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : arithmeticInProof_344 p D d = t := hd
    rw [← e]
    linarith [comapBoundAbsLe (p := p) (hy β)]
  lift_le E hE := by
    rw [subFinsuppIdentityEq]
    refine (g.L.lift_le E hE).trans (g.a.G.sBoundSubLe fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [comapBoundAbsLe (p := p) (hy β)]

private theorem idealSpanLeLift_2 (g : ComapMoveIdealSpanDepData X P D η) (z : elimInr dep → ℤ) (T : Finset (elimInr dep))
    {J : g.N.toSubmoduleSystem.subalgebraEnd}
    (hJImpl : J ∈ iteratedPreimage p (intermediateFieldAlgebraicClosure p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : elimInr dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - elimInrDep_5 p t β)) :
    ((finsuppMapDomain_5 p g.a.G D).intermediateFieldGt {t}).subInProof_3 (idealSpan g.a.T (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) * J) ≤
      g.L.lift (X.Y z (aevalIdentity_3 T) 0 c) := by
  rw [subFinsuppIdentityEq, Sub.mulIdentity_15]
  refine ((Sub.galoisConnectionSub _).monotone_l (addBound_496 g.a hJImpl _)).trans
    (g.a.G.sBound_3 fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : arithmeticInProof_344 p D d = t := hd
  have h₁ := comapBound_7 (p := p) (d := d) (hw β hβ)
  have h₂ := (comapBound_11 (p := p) D d β).2
  rw [← e]
  linarith

private theorem finsuppEqInl {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem supportEqPow_2 {β : elimInr dep} {s : ProjectiveVarietiesCondition dep}
    (hdegImpl : ∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) (Finsupp.single β 1))
    (affineHeightFinsupp : affineHeightImpl p (Finsupp.single β 1) < affineHeightImpl p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ finsuppWeight p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : elimInr dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ valuationLtOne_2 {l} l' := fun l l' => by
    simp only [valuationLtOne_2]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (valuationLtOne_2 {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      valuationLtOne_2 {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := hdegImpl l
    rwa [finsuppWeight, finsuppWeight, single, finsuppEqInl] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [affineHeightImpl, affineHeightImpl, single, finsuppEqInl] at affineHeightFinsupp
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have towerImpl : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra hNeInProof
    have h := deg γ.1.1
    have zero : valuationLtOne_2 {γ.1.1} β.1.1 = 0 := by simp [valuationLtOne_2, Ne.symm hNeInProof]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (valuationLtOne_2 {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (valuationLtOne_2 {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [valuationLtOne_2, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨towerImpl γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : elimInr dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (valuationLtOne_2 {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : valuationLtOne_2 {β.1.1} γ'.1.1 = 1 := by simp [valuationLtOne_2, towerImpl γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : valuationLtOne_2 {β.1.1} β.1.1 = 1 := by simp [valuationLtOne_2]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have factorialBound : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have hAevalNeZero_6 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, hAevalNeZero_6, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [finsuppWeightIdentity hdegImpl 1, finsuppWeight, single]
    simp

omit [Finite ι] in
private theorem mvPolynomialEqSum_9 [Fintype ι] {E : Type} [Ring E] [Algebra (intermediateFieldAlgebraicClosure p) E]
    {T : ProjectiveVarietiesCondition (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.elimInrDep dep) →₀ E} {e : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep}
    {ϱ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₐ[intermediateFieldAlgebraicClosure p] E} {ν : elimInr dep → E} (hl : Lift p (intermediateFieldAlgebraicClosure p) D T e ϱ ν) (β : elimInr dep) :
    ∃ r : ProjectiveVarietiesCondition dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ submoduleInProof_196 p (intermediateFieldAlgebraicClosure p) D T s ∧ (s ∈ r.support →
        (∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) (Finsupp.single β 1)) ∧
          affineHeightImpl p (Finsupp.single β 1) < affineHeightImpl p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : ProjectiveVarietiesCondition dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' hNeInProof _ => by simp [Ne.symm hNeInProof],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra hNeInProof
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (intermediateFieldAlgebraicClosure p)).1 (SetLike.le_def.1 (iSup_le fun h => (hNeInProof h).elim) (hr s)))

omit [Finite ι] in
private theorem aevalIdentityEqSingle (β : elimInr dep) : aevalIdentity_3 {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [aevalIdentity_3, h]

end Action

theorem depLiftIdentity : PrimeDepCondition_33 := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.liftIdentity_5 p dep (intermediateFieldAlgebraicClosure p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : elimInr dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (elimInr dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toSubmoduleSystem.subalgebraEnd D g.a.T g.a.rep fun I β hI =>
    valueEqZero_1266 g (cut β) I β hI
  choose r hr using mvPolynomialEqSum_9 hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := finsuppMapDomain_5 p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            atTopAlgebraMap := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact mulEqAdd_176 hp0 (mulEqPow_57 g.a (hlift.integralIdentityMem β)) t
            hMulEqAdd := fun β s t => mulEqAdd_176 hp0 (mulEqPow_57 g.a ((hr β).2 s).1) t
            hSupportMembership := fun β s hs => supportEqPow_2 (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commuteInProof_9 g.a.rep (hlift.integralIdentityMem β) (hlift.integralIdentityMem β'),
                commuteInProof_9 g.a.rep (hlift.integralIdentityMem β) ((hr β').2 s').1,
                commuteInProof_9 g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := liftMonoInProof g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, hJImpl, hErrBound⟩ := hlift.point z
    rw [sub_eq_zero.1 (fEqZero_50 g hp hErrBound)]
    exact idealSpanLeLift_2 g _ T (iteratedPreimageBound_4 (fun w hw β _ => hw β) hJImpl) t c hc
  · obtain ⟨J, hJImpl, f, rEqZero, hf⟩ := hlift.top β
    refine ⟨f, rEqZero, fun t c hc => ?_⟩
    rw [← hf, ← aevalIdentityEqSingle β]
    refine idealSpanLeLift_2 g _ {β} (iteratedPreimageBound_4 (fun w hw β' hβ' => ?_) hJImpl) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end Arithmetic.AbcPolynomialMethod
