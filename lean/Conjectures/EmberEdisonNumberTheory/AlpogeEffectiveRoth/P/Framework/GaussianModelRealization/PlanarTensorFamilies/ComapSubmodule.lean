module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ScalarColumnImage2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace mvPolynomialMatrix
section
set_option linter.unusedSectionVars false
theorem valueNonneg_30 (e : mvPolynomialMatrix A) : 0 ≤ e.idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
theorem normBoundInProof_6 (e : mvPolynomialMatrix A) (l) : ‖e.d l‖ ≤ e.idealMembership :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem maxIdentity_4 (e : mvPolynomialMatrix A) (e' : mvPolynomialMatrix B) : (e.mul e').idealMembership = max e.idealMembership e'.idealMembership := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.valueNonneg_30)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.normBoundInProof_6 l), le_max_of_le_right (e'.normBoundInProof_6 l)]
  · exact Real.iSup_le (fun l => (e.mul e').normBoundInProof_6 (.inl l)) (valueNonneg_30 _)
  · exact Real.iSup_le (fun l => (e.mul e').normBoundInProof_6 (.inr l)) (valueNonneg_30 _)
theorem productSubmodulesLeSum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, mvPolynomialMatrix (A p)) : (productSubmodules e).idealMembership ≤ ∑ p, (e p).idealMembership := by
  have h0 (p) : 0 ≤ (e p).idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem evalIffEqMul_3 (e : mvPolynomialMatrix A) {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).idealMembership = t * e.idealMembership :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem iSupCongrEuclideanSpaceEq (e : mvPolynomialMatrix A) : e.matrixGeneralLinearGroup.idealMembership = e.idealMembership :=
  iSup_congr fun l => show ‖recInProof_2 (e.d l)‖ = ‖e.d l‖ by simp [recInProof_2, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem ZXCondition.reflImpl (e : mvPolynomialMatrix A) : e.ZXCondition e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem ZXCondition.trans {e e' e'' : mvPolynomialMatrix A} (h : e.ZXCondition e') (h' : e'.ZXCondition e'') : e.ZXCondition e'' := Relation.ReflTransGen.trans h h'
theorem ZXCondition.locComapSubmodule {e e' : mvPolynomialMatrix A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.supportLeUniv z ≤ e'.supportLeUniv fun l => r l (z (h l))) : e.ZXCondition e' :=
  (Loc.locInProof_10 _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prodMemSubmonoid _ fun l _ => ProdCoeSortCondition.zModIff (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).evalDistinct hn
theorem ZXCondition.comapSubmodule {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') (f : B → A) : (e.comapSubmodule f).ZXCondition (e'.comapSubmodule f) :=
  h.lift (mvPolynomialMatrix.comapSubmodule · f) fun _ _ ho hl => ⟨ho, hl.comapSubmodule f⟩
theorem ZXCondition.up {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).ZXCondition (e'.up c') :=
  (h.lift (mvPolynomialMatrix.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.reflImpl e').up hc).evalDistinct (CramerGeneratesSolutionsGlobalData.reflImpl e'))
theorem ZXCondition.mul {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.ZXCondition e') (h' : f.ZXCondition f') : (e.mul f).ZXCondition (e'.mul f') :=
  (h.lift (mvPolynomialMatrix.mul · f) fun _ _ ho hl => ⟨ho.mul (CramerGeneratesSolutionsGlobalData.reflImpl f), hl.mul (Loc.reflImpl f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(CramerGeneratesSolutionsGlobalData.reflImpl e').mul ho, (Loc.reflImpl e').mul hl⟩)
theorem ZXCondition.matrixGeneralLinearGroup {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') : e.matrixGeneralLinearGroup.ZXCondition e'.matrixGeneralLinearGroup :=
  h.lift mvPolynomialMatrix.matrixGeneralLinearGroup fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg recInProof_2 h).trans valueEqZero_258)
    fun ⟨l', h⟩ => ⟨l', congrArg recInProof_2 h⟩, hl.matrixGeneralLinearGroup⟩
theorem ZXCondition.evalIff {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).ZXCondition (e'.evalIff t) :=
  h.lift (mvPolynomialMatrix.evalIff · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.evalIff ht⟩

private theorem mulOneHp (e : mvPolynomialMatrix A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.supportLeUniv x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = aevalIdentity_3 (φ x = ω)) : e.MvPolynomialLenData := by
  have hp (ω : A) (z) : (subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := (aevalIdentityIdentity_5 1).trans (mul_one _)
  have hp' (z) : (subInProof_9 A).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.locInProof_10 (e' := subInProof_9 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (submonoidMembership 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).evalDistinct fun l => Or.inl (hd l)
  · exact (Loc.locInProof_10 (e := subInProof_9 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (submonoidMembership 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).evalDistinct fun _ => Or.inl rfl

theorem inlInr_58 : ((subInProof_9 A).mul (subInProof_9 B)).MvPolynomialLenData := by
  refine mulOneHp _ (by rintro (l | l) <;> rfl) (fun x => (inlIdentity_4 ..).trans (by simp [supportLeUniv, subInProof_9]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (aevalIdentityIdentity_5 1) (aevalIdentityIdentity_5 1)).trans ?_
  rw [mul_one, mul_one, ← aevalIdentityIdentity_4]
  exact congrArg aevalIdentity_3 (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem productSubmodulesGt_2 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (productSubmodules fun p => subInProof_9 (A p)).MvPolynomialLenData := by
  refine mulOneHp _ (fun _ => rfl) (fun x => (productSubmodulesEqSum ..).trans (by simp [supportLeUniv, subInProof_9]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (aevalIdentityIdentity_5 1).trans (mul_one _)).trans ((aevalIdentityIdentity_16 _).symm.trans ?_)
  exact congrArg aevalIdentity_3 (propext funext_iff.symm)
theorem addZeroSumConstZero : (subInProof_9 A).matrixGeneralLinearGroup.MvPolynomialLenData :=
  mulOneHp _ (fun _ => valueEqZero_258) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (aevalIdentityIdentity_5 1).trans (mul_one _)
theorem evalIff_14 (t : ℝ) : ((subInProof_9 A).evalIff t).MvPolynomialLenData :=
  mulOneHp _ (fun _ => smul_zero t) (fun _ => (evalIffEqMul_5 ..).trans (by simp [supportLeUniv, subInProof_9]))
    (Equiv.funUnique Unit A) fun _ _ => (aevalIdentityIdentity_5 1).trans (mul_one _)
end
end mvPolynomialMatrix

theorem matrixInProof_132 {s : ℝ} {t t' u u' : mvPolynomialMatrix A} (h : t.ZXCondition t') (h' : u.ZXCondition u') : (evalEqZero s t u).ZXCondition (evalEqZero s t' u') :=
  (zXCondition_4 h h' _).up _
theorem matrixComapSubmodule {s : ℝ} {b b' : κ → mvPolynomialMatrix A} {a a' : ι → mvPolynomialMatrix A} (h : ∀ k, (b k).ZXCondition (b' k))
    (h' : ∀ i, (a i).ZXCondition (a' i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ZXCondition (adjoinIdentity s b' a' m) :=
  (zXCondition_4 (mvPolynomialMatrix.relationReflTransGen h) (mvPolynomialMatrix.relationReflTransGen h') _).up _
theorem comapSubmoduleIdentity_15 (e : B ≃ A) (s G : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s (fun k => (b k).comapSubmodule e) (fun i => (a i).comapSubmodule e) m).ex F G = (adjoinIdentity s b a m).ex F G := by
  classical
  refine congrArg (kroneckerMapTraceEnd.ex F G) (congrArg₂ kroneckerMapTraceEnd.up ?_ (by rw [Fintype.card_congr e]))
  refine comapSubmoduleIdentity_10 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem adjoinIdentityIdentity (s G : ℝ) (t u : mvPolynomialMatrix A) :
    (adjoinIdentity s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (evalEqZero s t u).ex F G := by
  refine kroneckerMapTraceEnd.notNotIteTrueEq F G ?_ ?_
  · convert adjoinIdentityMatrix_2 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert zXConditionAdjoinIdentity (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem oneIdentity_13 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (kroneckerMapTraceEnd.mvPolynomialIdentity A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (kroneckerMapTraceEnd.mvPolynomialIdentity A y).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (integralIdentityIdentity_2 s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A) k).supportLeUniv z = 0 :=
    (inlIdentity_5 ..).trans (by simp [mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.subInProof_9])
  have h0 : (kroneckerMapTraceEnd.mvPolynomialIdentity A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.Vleft y = s := by
    rw [vleftIdentity_2 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), vleftEqDist]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [evalEqZero, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.notNotIteTrueEq F G (b := kroneckerMapTraceEnd.mvPolynomialIdentity A y), kroneckerMapTraceEnd.ex, ite_eq_right h0, kroneckerMapTraceEnd.zModEqVleft, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem evalIffIdentity_3 (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) : (adjoinIdentity (t * s) (fun k => (b k).evalIff t) (fun i => (a i).evalIff t) m).ex F (t * G) =
      (adjoinIdentity s b a m).ex F G := by
  refine Eq.trans (congrArg (kroneckerMapTraceEnd.ex F (t * G)) ?_) (kroneckerMapTraceEnd.evalIffIdentity_4 F hF (adjoinIdentity s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (adjoinIdentity s b a m).leftInvSourceEq y w c = (adjoinIdentity s b a m).leftInvSourceEq y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : EuclideanPlane) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem exactsFlatGt (a : ι → mvPolynomialMatrix A) : (mvPolynomialMatrix.detEqFromCols a).matrixGeneralLinearGroup = mvPolynomialMatrix.detEqFromCols fun i => (a i).matrixGeneralLinearGroup := by
  simp only [mvPolynomialMatrix.matrixGeneralLinearGroup, mvPolynomialMatrix.detEqFromCols]
  congr 1
  funext o
  cases o
  exacts [mvPolynomialMatrix.valueEqZero_258, rfl]
theorem transposeIdentity {F F' : Flat} (h : ExpMulCondition F F') (s G : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F' G =
      (adjoinIdentity s (fun i => (a i).matrixGeneralLinearGroup) (fun k => (b k).matrixGeneralLinearGroup) m.transpose).ex F G := by
  classical
  rw [adjoinIdentity, adjoinIdentity, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.reflTransGenEq h, finCasesAddCommEq, addZeroFinCasesGt, neg_neg, exactsFlatGt, exactsFlatGt]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem sumBound_51 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).idealMembership ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (adjoinIdentity s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G :=
  adjoinIdentityLeSum F b a hs m hR (fun k l => ((b k).normBoundInProof_6 l).trans (hb k))
    (fun i l => ((a i).normBoundInProof_6 l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem existsDataAtToNNReal (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ))
    (hu : TendstoIdealMembershipCondition (𝒰 : Filter S) u) (ht : TendstoIdealMembershipCondition (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : CardMonoCondition C R, TagMatrixCondition_3 F 𝒰 s u t r ∧ r.LocSubmoduleCondition_2 := by
  refine RpowSumBoolTheory.existsTagMatrix hs hu ht (fun b a m => (ultralimit 𝒰 fun σ => (RpowSumBoolTheory.dataAt s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := RpowSumBoolTheory.dataAtLeB hs hu ht hb b a m
  have h := tendstoTendstoGt 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => kroneckerMapTraceEnd.valueNonneg_16 ..)]

theorem TagMatrixCondition_3.ackMembership {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R}
    (h : TagMatrixCondition_3 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (evalEqZero s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.ackMembership ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [adjoinIdentityIdentity, expIdentity_42]

theorem TagMatrixCondition_3.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t t' : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
    {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : TagMatrixCondition_3 F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact kroneckerMapTraceEnd.notNotIteTrueEq F s (matrixComapSubmodule (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (matrixComapSubmodule (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.tagInProof {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem TagMatrixCondition_3.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R}
    (h : TagMatrixCondition_3 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    TagMatrixCondition_3 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.tagInProof f) (Tag.tagInProof g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem TagMatrixCondition_3.matrixGeneralLinearGroup {F F' : Flat} (hm : ExpMulCondition F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
    {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) :
    TagMatrixCondition_3 F' 𝒰 s (fun k σ => (t k σ).matrixGeneralLinearGroup) (fun c σ => (u c σ).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup := by
  intro ι κ _ _ b a m
  rw [PreorderMatrixColTagData.tagIdentity]
  refine (h (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose).congr fun σ => ?_
  rw [transposeIdentity hm]
  simp only [TagTransposeTransposeTheory.tagEq_3, mvPolynomialMatrix.eIdentity_4, Function.comp, Tag.existsCharZeroIsAlgClosed, mul_neg, neg_neg]

end ArithmeticProofFramework.FlatRealization
