module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialEqAeval
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def elimBlank (a : ι → mvPolynomialMatrix A) : PostCarrier_2 where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  hBlankEqZero _ := rfl

@[reducible] def aevalIdentity_17 (a : ι → mvPolynomialMatrix A) (v : Matrix ρ ι ℚ) : subringInProof_5 (elimBlank a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * kroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).finsuppStrictBound

def cardOrderEmbOfFin (ρ A : Type) [Fintype A] (c : ℝ) : ρ → mvPolynomialMatrix A := fun _ => (mvPolynomialMatrix.subInProof_9 A).up c

open Classical in
def recInProof_11 (c : ℝ) (k : ρ × A) : ∀ l, (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem injectiveRec (c : ℝ) : Function.Injective (recInProof_11 (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, recInProof_11 c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem recEqOne (c : ℝ) (k : ρ × A) : (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T k (recInProof_11 c k) = 1 := by
  refine (ite_eq_left rfl).trans ((arithmeticActionIdentity_21 (X := fun r => (cardOrderEmbOfFin ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem jIdentity_5 {c : ℝ} {k : ρ × A} {z} (h : (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T k z ≠ 0) : z = recInProof_11 c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := iteNeRightIffExistsNeZeroOfSumNeNe h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → mvPolynomialMatrix A) (v : Matrix ρ ι ℚ)

def adjoinIdentity_16 (i : ι) (k : ρ × A) (x : ∀ l, (elimBlank a).X l) : ∀ l, (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).X l :=
  Sum.rec (recInProof_11 c k) (Option.rec i x)

theorem adjoinIdentityEqInl_2 (i k x) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).T (adjoinIdentity_16 s c a v i k x) = (aevalIdentity_17 a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (injectiveRec c (jIdentity_5 h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (recEqOne c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem zEqAdjoinIdentity (z) (h : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).T z ≠ 0) : ∃ i k x, z = adjoinIdentity_16 s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := jIdentity_5 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem adjoinIdentityEqElimBlank (i k x) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).supportLeUniv (adjoinIdentity_16 s c a v i k x) =
    c + ((a i).finsuppStrictBound + ∑ l, (elimBlank a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (mvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).wt l (recInProof_11 c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (recInProof_11 c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases recInProof_11 c k (some p) <;> rfl
  have h2 : ∑ l, (mvPolynomialMatrix.detEqFromCols a).wt l (Option.rec (motive := (mvPolynomialMatrix.detEqFromCols a).X) i x l) =
      (a i).finsuppStrictBound + ∑ l, (elimBlank a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem adjoinIdentityEqExp_2 (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (aevalIdentity_17 a v).ex F s s G := by
  let b := ((aevalIdentity_17 a v).recZMod s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.ZXCondition (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v) ∧ (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).ZXCondition b := by
    refine pushInj (fun x => adjoinIdentity_16 s c a v (x .o) (x .t) fun l => x (.hidImpl l)) ?_ (fun x x' e => ?_)
      (fun x => (adjoinIdentityEqInl_2 s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (recInProof_11 c) this) l
      exacts [e .o rfl, e (.hidImpl p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, injectiveRec c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := zEqAdjoinIdentity s c a v z hz
      exact ⟨weierstrassCurveSubmodule.recInProof_4 i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
      refine Eq.trans ?_ (adjoinIdentityEqElimBlank s c a v i k x).symm
      have := (aevalIdentity_17 a v).recZModEqSum s s i () k x
      simp only [kroneckerMapTraceEnd.supportLeUniv, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.sumLeCard F hG) (key.1.sumLeCard F hG)).trans (kroneckerMapTraceEnd.expIdentity_8 F _ _)

@[reducible] def subringElimBlank : subringInProof_5 (elimBlank a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (aevalIdentity_17 a v).T (subringInProof_5.submoduleMembership_2 (elimBlank a) (ρ × A)).T
  w := Sum.elim (aevalIdentity_17 a v).w fun _ => 0

theorem subringSubmoduleMembership : (subringInProof_5.submoduleMembership_2 (elimBlank a) (ρ × A)).MeasureSubgroupEquivCondition (subringElimBlank a v) :=
  .iteMulIteNeRightIff .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem inlEqAevalIdentity : (subringElimBlank a v).intermediateFieldGt .inl = aevalIdentity_17 a v := rfl

def elimInProof_60 (ρ : Type) (a : ι → mvPolynomialMatrix A) : ι ⊕ ρ → mvPolynomialMatrix A := Sum.elim a (cardOrderEmbOfFin ρ A 0)

open Classical in
def elimBlankElim (o : ι ⊕ ρ × A) (x : ∀ l, (elimBlank a).X l) : ∀ l, (elimBlank (elimInProof_60 ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem elimInl_12 (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    kroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) i T x =
      kroneckerMapTraceEnd.recInProof (X := fun j => (elimInProof_60 ρ a j).X) (.inl i) T (elimBlankElim a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (arithmeticActionIdentity_21 h1 hy).trans (arithmeticActionIdentity_21 (X := fun j => (elimInProof_60 ρ a j).X) (i := .inl i) (x := y)
      (z := elimBlankElim a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := iteNeRightIffExistsNeZeroOfSumNeNe h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := iteNeRightIffExistsNeZeroOfSumNeNe h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem elimInr_55 (k : ρ × A) (ω : A) (x) :
    kroneckerMapTraceEnd.recInProof (X := fun j => (elimInProof_60 ρ a j).X) (.inr k.1) ((mvPolynomialMatrix.subInProof_9 A).T ω) (elimBlankElim a (.inr k) x) =
      if k.2 = ω ∧ x = (elimBlank a).blank then 1 else 0 := by
  by_cases hx : x = (elimBlank a).blank
  · refine (arithmeticActionIdentity_21 (X := fun j => (elimInProof_60 ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (iteNeRightIffExistsNeZeroOfSumNeNe h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem elimBlankIdentity (o : ι ⊕ ρ × A) (x) :
    ∑ l, (elimBlank (elimInProof_60 ρ a)).wt l (elimBlankElim a o x l) = ∑ l, (elimBlank a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (elimBlankElim a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases elimBlankElim a o x ⟨.inr r, l⟩ <;> rfl

theorem recZModZXCondition [DecidableEq ρ] (h : ℝ) :
    ((subringElimBlank a v).recZMod h s).ZXCondition ((aevalIdentity_17 (elimInProof_60 ρ a) (Matrix.fromCols v 1)).recZMod h s) := by
  classical
  refine keyProdIteZero (fun x => weierstrassCurveSubmodule.recInProof_4 (Sum.map id Prod.fst (x .o)) () (x .t) (elimBlankElim a (x .o) fun l => x (.hidImpl l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.hidImpl ⟨i, l⟩) rfl,
      congrArg (fun o => elimBlankElim a o (fun l => x₁ (.hidImpl l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (elimInl_12 a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (elimInr_55 a k' k.2 x).symm)
      change (subringInProof_5.submoduleMembership_2 (elimBlank a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
    refine (subringInProof_5.recZModEqSum _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (subringInProof_5.recZModEqSum _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (elimBlankIdentity a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
