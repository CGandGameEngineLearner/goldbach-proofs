import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteDependencyTree
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem


/-! # Mitchell 闭点的原依赖树公式

在标准实参行上读取原标签的功能性矩阵。合成式量化各层的生成值，
保留种子坐标，并用同一原选择图验证每个替代实参列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原标签的可读部分。标准坐标覆盖整条实参行，矩阵可以只使用其中
一部分坐标，也可以使用由原基点补齐的坐标。 -/
structure Js_gap_dependency_rule_d (ω source X R arity label : M.Domain)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  width : Nat
  arityNum : Num_d width arity
  coord : Fin width → M.Domain
  coordNum : ∀ j, Num_d j.val (coord j)
  support : Nat
  input : Fin support → Option (Fin width)
  readCoord : Fin support → M.Domain
  readOmega : ∀ j, M.mem (readCoord j) ω
  readSlot : ∀ j, match input j with
    | some i => readCoord j = coord i
    | none => ¬ M.mem (readCoord j) arity
  output : M.Domain
  code : M.Domain
  labelCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label code output
  fresh : ∀ j, readCoord j ≠ output
  formula : Formula 1 (support + 1)
  closed : formula.FreeClosed
  compiled : ∃ len F root, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code len F root ∧
    Scompile_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω len F root (Fin.cases output readCoord) formula
  functional : ∀ (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) support)
    (y z : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain),
    Formula.satisfies (η.push y) formula → Formula.satisfies (η.push z) formula → y = z

namespace Js_gap_dependency_rule_d

variable {V} {ω source X R arity label : M.Domain} {model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
variable (rule : Js_gap_dependency_rule_d V ω source X R arity label model)

/-- 替代实参仍组成同元数的完整函数图，以真实标签在原 `K` 上查询。 -/
def row_d (K : M.Domain) (b : Fin rule.width → M.Domain) (y : M.Domain) : Prop :=
  ∃ args key, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X ∧
    (∀ j, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (rule.coord j) (b j) args) ∧
    (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label args ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key y K

private theoremₛ coord_mem (j : Fin rule.width) : M.mem (rule.coord j) arity :=
  (num_members_l (ZFC.models_zf_l V).1 rule.arityNum).mpr ⟨j, rule.coordNum j⟩

private theoremₛ coord_cover {i : M.Domain} (hi : M.mem i arity) :
    ∃ j, i = rule.coord j := by
  obtain_dep ⟨j, hj⟩ := (num_members_l (ZFC.models_zf_l V).1 rule.arityNum).mp hi
  exact ⟨j, num_unique_l (ZFC.models_zf_l V).1 hj (rule.coordNum j)⟩

private theoremₛ coord_injective : Function.Injective rule.coord := by
  intro i j eq
  exact Fin.ext (num_injective_l (ZF.modelsKP (ZFC.models_zf_l V)) (rule.coordNum i) (eq.symm ▸ rule.coordNum j))

private noncomputable def witnessAt {n : Nat} (y p : Fin n) (b : Fin rule.width → Fin n) :
    Formula 1 n :=
  rule.formula.rename (Fin.cases y (fun j => (rule.input j).elim p b))

private noncomputable def choiceAt {n : Nat} (y p : Fin n) (b : Fin rule.width → Fin n) :
    Formula 1 n :=
  .disj (rule.witnessAt y p b)
    (.conj (.neg (.existsE (rule.witnessAt 0 p.succ (fun j => (b j).succ))))
      (Formula.extensionalEq (.bound y) (.bound p)))

private theoremₛ choiceAt_closed {n : Nat} (y p : Fin n) (b : Fin rule.width → Fin n) :
    (rule.choiceAt y p b).FreeClosed := by
  refine ⟨(Definitional.Formula.freeClosed_rename _ _).mpr rule.closed,
    (Definitional.Formula.freeClosed_rename _ _).mpr rule.closed, ?_⟩
  exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩

private theoremₛ witness_read
    {point : M.Domain} (pointX : M.mem point X) (outputω : M.mem rule.output ω)
    (hω : M.IsOmega ω)
    {args : M.Domain} (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X)
    (b : Fin rule.width → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain)
    (rows : ∀ j, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (rule.coord j) (b j).val args)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) rule.support)
    (coords : ∀ j, η.bound j = (rule.input j).elim ⟨point, pointX⟩ b)
    (y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
    Formula.satisfies (η.push y) rule.formula ↔
      Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point rule.code rule.output args y.val := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨f, fill, hf⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) argsFn pointX
  obtain_dep ⟨g, update, hg⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hf outputω y.property
  obtain_dep ⟨len, F, root, program, compiled⟩ := rule.compiled
  have argRow (j : Fin rule.support) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (rule.readCoord j) (η.bound j).val f := by
    rw [coords j]
    apply (fill.2 _ _).mpr
    refine ⟨rule.readOmega j, ?_⟩
    cases hit : rule.input j with
    | none =>
      have slot : ¬ M.mem (rule.readCoord j) arity := by
        simpa only [hit] using rule.readSlot j
      exact Or.inr ⟨slot, rfl⟩
    | some i =>
      have slot : rule.readCoord j = rule.coord i := by
        simpa only [hit] using rule.readSlot j
      exact Or.inl ⟨slot.symm ▸ rule.coord_mem i, slot.symm ▸ rows i⟩
  have valuation (j : Fin (rule.support + 1)) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (Fin.cases rule.output rule.readCoord j) ((η.push y).bound j).val g :=
    Fin.cases ((update.2 rule.output y.val).mpr (Or.inl ⟨rfl, rfl⟩))
      (fun i => (update.2 (rule.readCoord i) (η.bound i).val).mpr
        (Or.inr ⟨rule.fresh i, argRow i⟩)) j
  have arityω := num_mem_l (ZFC.models_zf_l V).1 hω rule.arityNum
  exact ((ssk_wit_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 arityω argsFn fill update).trans
    ((satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model program hE).trans
      (compiled X R model.2.1 E hE g ((hE g).mpr hg) (η.push y) valuation))).symm

private theoremₛ choiceAt_read
    {point C S T D K : M.Domain} (hω : M.IsOmega ω)
    (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1)) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (labelT : M.mem label T)
    {n : Nat} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) n) (y p : Fin n) (b : Fin rule.width → Fin n)
    (pointAt : (ρ.bound p).val = point) :
    Formula.satisfies ρ (rule.choiceAt y p b) ↔
      rule.row_d K (fun j => (ρ.bound (b j)).val) (ρ.bound y).val := by
  let values : Fin rule.width → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain := fun j => ρ.bound (b j)
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) rule.support :=
    ⟨fun j => (rule.input j).elim (ρ.bound p) values, ρ.free⟩
  have pointEq : ρ.bound p = (⟨point, skolem.point⟩ : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) := Subtype.ext pointAt
  have coords (j : Fin rule.support) :
      η.bound j = (rule.input j).elim ⟨point, skolem.point⟩ values := by
    change (rule.input j).elim (ρ.bound p) values = _
    rw [pointEq]
  obtain_dep ⟨_, _, i, iω, labelCode⟩ := (skolem.labels label).mp labelT
  have outputω : M.mem rule.output ω := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective rule.labelCode labelCode).2.symm ▸ iω
  have arityω := num_mem_l (ZFC.models_zf_l V).1 hω rule.arityNum
  have atom : Formula.satisfies ρ (rule.witnessAt y p b) ↔
      Formula.satisfies (η.push (ρ.bound y)) rule.formula := by
    unfold witnessAt
    apply (Formula.satisfies_rename ..).trans
    apply Formula.closed_env_l _ rule.closed
    apply funext
    refine Fin.cases rfl (fun j => ?_)
    change ρ.bound ((rule.input j).elim p b) = (rule.input j).elim (ρ.bound p) values
    cases rule.input j <;> rfl
  have other (z : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
      Formula.satisfies (ρ.push z) (rule.witnessAt 0 p.succ (fun j => (b j).succ)) ↔
        Formula.satisfies (η.push z) rule.formula := by
    unfold witnessAt
    apply (Formula.satisfies_rename ..).trans
    apply Formula.closed_env_l _ rule.closed
    apply funext
    refine Fin.cases rfl (fun j => ?_)
    change (ρ.push z).bound ((rule.input j).elim p.succ (fun k => (b k).succ)) =
      (rule.input j).elim (ρ.bound p) values
    cases rule.input j <;> rfl
  have read {args : M.Domain} (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X)
      (rows : ∀ j, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (rule.coord j) (values j).val args) (z : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :=
    rule.witness_read skolem.point outputω hω argsFn values rows η coords z
  have choice {args : M.Domain} (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X)
      (rows : ∀ j, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (rule.coord j) (values j).val args) :
      Formula.satisfies ρ (rule.choiceAt y p b) ↔
        Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point rule.code rule.output args (ρ.bound y).val ∨
          (¬ ∃ z, M.mem z X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point rule.code rule.output args z) ∧
            (ρ.bound y).val = point := by
    unfold choiceAt
    rw [Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_exists_iff, atom, read argsFn rows,
      Formula.satisfies_extensionalEq_iff_eq ext]
    refine or_congr Iff.rfl (and_congr (not_congr ?_) ?_)
    · exact ⟨fun ⟨z, hz⟩ => ⟨z.val, z.property,
        (read argsFn rows z).mp ((other z).mp hz)⟩,
        fun ⟨z, hz, hz'⟩ => ⟨⟨z, hz⟩, (other ⟨z, hz⟩).mpr ((read argsFn rows ⟨z, hz⟩).mpr hz')⟩⟩
    · change ρ.bound y = ρ.bound p ↔ (ρ.bound y).val = point
      rw [pointEq]
      exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  constructor
  · intro sat
    obtainₛ E, hE := ⟪arity ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    obtain_dep ⟨args, argsE, rows⟩ := senv_params_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hE model.2.1 rule.coord
      (fun j => (values j).val) rule.coord_injective rule.coord_mem (fun j => (values j).property)
    have argsFn := (hE args).mp argsE
    obtain_dep ⟨key, keyCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total label args
    have keyD := (skolem.domain key).mpr
      ⟨label, labelT, args, (skolem.params args).mpr ⟨arity, arityω, argsFn⟩, keyCode⟩
    obtain_dep ⟨z, zX, row⟩ := skolem.graph.2.2 key keyD
    have eq : z = (ρ.bound y).val := by
      rcases skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rule.labelCode keyCode row with hz | ⟨absent, eq⟩
      · rcases (choice argsFn rows).mp sat with hy | ⟨no, _⟩
        · exact congrArg Subtype.val (rule.functional η ⟨z, zX⟩ (ρ.bound y)
            ((read argsFn rows ⟨z, zX⟩).mpr hz) ((read argsFn rows (ρ.bound y)).mpr hy))
        · exact (no ⟨z, zX, hz⟩).elim
      · rcases (choice argsFn rows).mp sat with hy | ⟨_, eq'⟩
        · exact (absent ⟨(ρ.bound y).val, (ρ.bound y).property, hy⟩).elim
        · exact eq.trans eq'.symm
    exact ⟨args, key, argsFn, rows, keyCode, eq ▸ row⟩
  · rintro ⟨args, key, argsFn, rows, keyCode, row⟩
    exact (choice argsFn rows).mpr (skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rule.labelCode keyCode row)

end Js_gap_dependency_rule_d

/-- 每个可达应用结点的原标签和标准实参支撑均可读。 -/
def Js_gap_dependency_tree_readable_d (V : M.Models ZFC)
    {ω source X R point T K seed trace : M.Domain} (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    {stage value : M.Domain}
    (tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value) : Prop :=
  match tree with
  | .seed _ _ _ => True
  | .app row _ _ children =>
    Nonempty (Js_gap_dependency_rule_d V ω source X R row.arity row.label model) ∧
      ∀ i x ix, Js_gap_dependency_tree_readable_d V model (children i x ix)
termination_by structural tree

/-- 同一组输入坐标上的原图表达式。每条实参行都有自己的递归表达式。 -/
inductive Js_gap_dependency_expr_d (V : M.Models ZFC) (ω source X R T K : M.Domain)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (d : Nat) : Type u where
  | leaf (slot : Fin d)
  | app {arity label : M.Domain}
    (rule : Js_gap_dependency_rule_d V ω source X R arity label model)
    (labelMem : M.mem label T)
    (children : Fin rule.width → Js_gap_dependency_expr_d V ω source X R T K model d)

namespace Js_gap_dependency_expr_d

variable {V} {ω source X R T K : M.Domain} {model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R} {d : Nat}

/-- 给定新的叶赋值，每个应用使用对应原标签和新实参行查询原图。 -/
def replays_d (expr : Js_gap_dependency_expr_d V ω source X R T K model d)
    (b : Fin d → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) : Prop :=
  match expr with
  | .leaf j => y = b j
  | .app rule _ children => ∃ v : Fin rule.width → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain,
    (∀ j, (children j).replays_d b (v j)) ∧ rule.row_d K (fun j => (v j).val) y.val
termination_by structural expr

private def attach {L : Structure.{u}} {k n : Nat} (ρ : Env L n) (v : Fin k → L.Domain) :
    Env L (k + n) :=
  ⟨Fin.addCases v ρ.bound, ρ.free⟩

private theoremₛ attach_bound_left {L : Structure.{u}} {k n : Nat}
    (ρ : Env L n) (v : Fin k → L.Domain) (i : Fin k) :
    (attach ρ v).bound (Fin.castAdd n i) = v i :=
  Fin.addCases_left (motive := fun _ : Fin (k + n) => L.Domain) (left := v) (right := ρ.bound) i

private theoremₛ attach_bound_right {L : Structure.{u}} {k n : Nat}
    (ρ : Env L n) (v : Fin k → L.Domain) (i : Fin n) :
    (attach ρ v).bound (Fin.natAdd k i) = ρ.bound i :=
  Fin.addCases_right (motive := fun _ : Fin (k + n) => L.Domain) (left := v) (right := ρ.bound) i

private def childOutput {k : Nat} (j : Fin k) : Fin (d + 2) → Fin (k + (d + 2)) :=
  Fin.cases (Fin.castAdd (d + 2) j) (fun i => Fin.natAdd k i.succ)

noncomputable def formula (expr : Js_gap_dependency_expr_d V ω source X R T K model d) :
    Formula 1 (d + 2) :=
  match expr with
  | .leaf j => Formula.extensionalEq .newest (.bound j.succ.succ)
  | .app rule _ children =>
    rb_exists_m (n := rule.width)
      (.conj (rb_conj_m (n := rule.width) (fun j => (children j).formula.rename (childOutput j)))
        (rule.choiceAt (Fin.natAdd rule.width 0) (Fin.natAdd rule.width 1)
          (Fin.castAdd (d + 2))))
termination_by structural expr

theoremₛ formula_closed
    (expr : Js_gap_dependency_expr_d V ω source X R T K model d) : expr.formula.FreeClosed := by
  induction expr with
  | leaf j =>
    rw [formula]
    exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩
  | app rule _ children ih =>
    rw [formula]
    apply (rb_exists_closed_l _).mpr
    refine ⟨(rb_conj_closed_l _).mpr (fun j => ?_), rule.choiceAt_closed _ _ _⟩
    exact (Definitional.Formula.freeClosed_rename _ _).mpr (ih j)

theoremₛ formula_read
    {point C S D : M.Domain} (hω : M.IsOmega ω)
    (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1)) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (expr : Js_gap_dependency_expr_d V ω source X R T K model d)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) d) (y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
    Formula.satisfies ((ρ.push ⟨point, skolem.point⟩).push y) expr.formula ↔
      expr.replays_d ρ.bound y := by
  induction expr generalizing y with
  | leaf j =>
    rw [formula, replays_d]
    exact Formula.satisfies_extensionalEq_iff_eq ext ..
  | app rule labelT children ih =>
    rw [replays_d]
    let η := (ρ.push ⟨point, skolem.point⟩).push y
    let extended (v : Fin rule.width → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) := attach η v
    have child (v : Fin rule.width → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (j : Fin rule.width) :
        Formula.satisfies (extended v) ((children j).formula.rename (childOutput j)) ↔
          (children j).replays_d ρ.bound (v j) := by
      apply (Formula.satisfies_rename ..).trans
      refine (Formula.closed_env_l _ (children j).formula_closed (funext ?_)).trans (ih j (v j))
      refine Fin.cases ?_ (fun i => ?_)
      · exact attach_bound_left η v j
      · exact attach_bound_right η v i.succ
    have selected (v : Fin rule.width → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
        Formula.satisfies (extended v)
          (rule.choiceAt (Fin.natAdd rule.width 0) (Fin.natAdd rule.width 1)
            (Fin.castAdd (d + 2))) ↔
          rule.row_d K (fun j => (v j).val) y.val := by
      have pointAt : (extended v).bound (Fin.natAdd rule.width (1 : Fin (d + 2))) =
          (⟨point, skolem.point⟩ : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) := attach_bound_right η v (1 : Fin (d + 2))
      have read := rule.choiceAt_read hω ext skolem labelT (extended v)
        (Fin.natAdd rule.width 0) (Fin.natAdd rule.width 1) (Fin.castAdd (d + 2))
        (congrArg Subtype.val pointAt)
      have outputAt : η.bound (0 : Fin (d + 2)) = y := rfl
      simpa only [extended, attach_bound_right, attach_bound_left, outputAt] using read
    change Formula.satisfies η (rb_exists_m (n := rule.width)
      (.conj (rb_conj_m (n := rule.width) (fun j => (children j).formula.rename (childOutput j)))
        (rule.choiceAt (Fin.natAdd rule.width 0) (Fin.natAdd rule.width 1) (Fin.castAdd (d + 2))))) ↔ _
    apply (rb_exists_sat_l ..).trans
    refine exists_congr (fun v => (Formula.satisfies_conj_iff ..).trans ?_)
    exact and_congr ((rb_conj_sat_l ..).trans (forall_congr' (child v))) (selected v)

/-- 同一表达式的任何重放由原图的闭性逐层送入包含新叶值的壳。 -/
theoremₛ replay_mem_closed_l
    {J : M.Domain} (hω : M.IsOmega ω) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (expr : Js_gap_dependency_expr_d V ω source X R T K model d)
    (b : Fin d → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (inJ : ∀ j, M.mem (b j).val J) (y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
    expr.replays_d b y → M.mem y.val J := by
  induction expr generalizing y with
  | leaf j =>
    intro equal
    have eq : y = b j := equal
    exact eq.symm ▸ inJ j
  | @app arity label rule labelT children ih =>
    rintro ⟨v, hv, args, key, argsFn, rows, keyCode, output⟩
    have intoJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity J := by
      refine ⟨argsFn.1, argsFn.2.1, ?_⟩
      intro i hi
      obtain_dep ⟨j, rfl⟩ := rule.coord_cover hi
      exact ⟨(v j).val, ih j (v j) (hv j), rows j⟩
    exact closed y.val ⟨arity, args, label, key, num_mem_l (ZFC.models_zf_l V).1 hω rule.arityNum,
      intoJ, labelT, keyCode, output⟩

end Js_gap_dependency_expr_d

/-- 从原树读取原实参支撑中的每个真实值，应用表达式保留这些实际原行。 -/
private theoremₛ js_gap_dependency_expr_of_tree_l
    {ω source X R point C S T D K seed trace stage value : M.Domain} {d : Nat}
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) d) :
    ∀ rootX : M.mem value X, Js_gap_dependency_tree_readable_d V model tree →
      (∀ a, Js_gap_dependency_leaf_d a tree → ∃ j, (ρ.bound j).val = a) →
      ∃ expr : Js_gap_dependency_expr_d V ω source X R T K model d,
        expr.replays_d ρ.bound ⟨value, rootX⟩ := by
  induction tree with
  | seed empty base hit =>
    intro _ _ leaves
    obtain_dep ⟨j, hj⟩ := leaves _ (.seed empty base hit)
    exact ⟨.leaf j, Subtype.ext hj.symm⟩
  | app row childStage earlier children ih =>
    intro _ readable leaves
    obtain ⟨⟨rule⟩, ready⟩ := readable
    have argsX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) row.args row.arity X := by
      obtain_dep ⟨tag, _, args, argsS, keyCode⟩ :=
        (skolem.domain row.key).mp (skolem.graph.input_mem_of_pairMember row.output)
      have same := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective row.pair keyCode).2
      subst args
      obtain_dep ⟨n, _, fn⟩ := (skolem.params row.args).mp argsS
      have arityEq := fn.2.1.eq (ZFC.models_zf_l V).1 row.argsFunction.2.1
      exact arityEq ▸ fn
    obtain_dep ⟨v, rows⟩ := Classical.axiomOfChoice (fun j =>
      argsX.2.2 (rule.coord j) (rule.coord_mem j))
    obtain_dep ⟨exprs, replays⟩ := Classical.axiomOfChoice (fun j =>
      ih (rule.coord j) (v j) (rows j).2 (rows j).1 (ready _ _ _)
        (fun a path => leaves a (.child (rule.coord j) (v j) (rows j).2 path)))
    exact ⟨.app rule row.labelMem exprs, (fun j => ⟨v j, (rows j).1⟩), replays,
      row.args, row.key, argsX, (fun j => (rows j).2), row.pair, row.output⟩

/-- 从标准实参的原树收集低叶和种子叶。列表允许同一叶值重复。 -/
private theoremₛ js_gap_dependency_finite_leaves_l
    {ω source X R point T K seed trace stage value ν A : M.Domain}
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) :
    Js_gap_dependency_tree_readable_d V model tree →
    ∃ low old : List M.Domain,
      (∀ a, a ∈ low → M.mem a ν) ∧ (∀ a, a ∈ old → M.mem a A) ∧
      ∀ a, Js_gap_dependency_leaf_d a tree → a ∈ low ∨ a ∈ old := by
  induction tree with
  | @seed stage value empty base hit =>
    intro _
    rcases (seedUnion value).mp hit with low | old
    · refine ⟨[value], [], ?_, by simp, ?_⟩
      · intro a ha
        simp only [List.mem_singleton] at ha
        exact ha.symm ▸ low
      · intro a path
        cases path
        exact Or.inl (by simp)
    · refine ⟨[], [value], by simp, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_singleton] at ha
        exact ha.symm ▸ old
      · intro a path
        cases path
        exact Or.inr (by simp)
  | app row childStage earlier children ih =>
    intro readable
    obtain ⟨⟨rule⟩, ready⟩ := readable
    obtain_dep ⟨v, rows⟩ := Classical.axiomOfChoice (fun j =>
      row.argsFunction.2.2 (rule.coord j) (rule.coord_mem j))
    have covered (j : Fin rule.width) := ih (rule.coord j) (v j) (rows j).2 (ready _ _ _)
    obtain_dep ⟨low, lowSpec⟩ := Classical.axiomOfChoice covered
    obtain_dep ⟨old, spec⟩ := Classical.axiomOfChoice lowSpec
    refine ⟨(List.ofFn low).flatten, (List.ofFn old).flatten, ?_, ?_, ?_⟩
    · intro a ha
      obtain_dep ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
      obtain_dep ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact (spec j).1 a ha
    · intro a ha
      obtain_dep ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
      obtain_dep ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact (spec j).2.1 a ha
    · intro a path
      cases path with
      | child i x ix path =>
        obtain_dep ⟨j, hcoord⟩ := rule.coord_cover (row.argsFunction.input_mem_of_pairMember ix)
        subst i
        have eq := row.argsFunction.1.2 (rule.coord j) x (v j) ix (rows j).2
        subst x
        rcases (spec j).2.2 a path with ha | ha
        · exact Or.inl (List.mem_flatten.mpr ⟨low j, List.mem_ofFn.mpr ⟨j, rfl⟩, ha⟩)
        · exact Or.inr (List.mem_flatten.mpr ⟨old j, List.mem_ofFn.mpr ⟨j, rfl⟩, ha⟩)

include V in
/-- 一个低序数界同时界住全体有限低叶，空列也有界。 -/
private theoremₛ js_gap_dependency_low_bound_l
    {ν : M.Domain} (hν : M.IsLimitOrdinal ν) {n : Nat}
    (b : Fin n → M.Domain) (bν : ∀ j, M.mem (b j) ν) :
    ∃ c, M.mem c ν ∧ ∀ j, M.mem (b j) c := by
  induction n with
  | zero =>
    obtain_dep ⟨c, hc⟩ := hν.2.1
    exact ⟨c, hc, fun j => j.elim0⟩
  | succ n ih =>
    obtain_dep ⟨c, hc, htail⟩ := ih (fun j => b j.succ) (fun j => bν j.succ)
    obtain_dep ⟨a, ha, hhead⟩ := hν.2.2 (b 0) (bν 0)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (hν.1.mem ha) (hν.1.mem hc) with eq | ac | ca
    · exact ⟨c, hc, Fin.cases (eq ▸ hhead) htail⟩
    · exact ⟨c, hc, Fin.cases ((hν.1.mem hc).transitive a ac (b 0) hhead) htail⟩
    · exact ⟨a, ha, Fin.cases hhead
        (fun j => (hν.1.mem ha).transitive c ca (b j.succ) (htail j))⟩

namespace Js_gap_dependency_expr_d

variable {V} {ω source X R T K : M.Domain} {model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R} {l d : Nat}

/-- 量词前段是结果和低叶，旧参数段是原基点、上下界及种子叶。 -/
noncomputable def boundedBody (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d)) :
    Formula 1 ((l + 1) + (d + 3)) :=
  let result := Fin.castAdd (d + 3) (0 : Fin (l + 1))
  let low (j : Fin l) := Fin.castAdd (d + 3) j.succ
  let point := Fin.natAdd (l + 1) (0 : Fin (d + 3))
  let lower := Fin.natAdd (l + 1) (1 : Fin (d + 3))
  let upper := Fin.natAdd (l + 1) (2 : Fin (d + 3))
  let old (j : Fin d) := Fin.natAdd (l + 1) j.succ.succ.succ
  .conj (rb_conj_m (n := l) (fun j => .mem (.bound (low j)) (.bound lower)))
    (.conj (.mem (.bound lower) (.bound result))
      (.conj (.mem (.bound result) (.bound upper))
        (expr.formula.rename (Fin.cases result (Fin.cases point (Fin.addCases low old))))))

private theoremₛ boundedBody_closed
    (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d)) :
    expr.boundedBody.FreeClosed := by
  refine ⟨(rb_conj_closed_l _).mpr (fun _ => ⟨rfl, rfl⟩), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  exact (Definitional.Formula.freeClosed_rename _ _).mpr expr.formula_closed

theoremₛ boundedBody_read
    {point C S D : M.Domain} (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (tr : M.TransitiveSet X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) d) (lower upper y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (e : Fin l → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
    Formula.satisfies
        (attach (((ρ.push upper).push lower).push ⟨point, skolem.point⟩) (Fin.cases y e))
        expr.boundedBody ↔
      (∀ j, M.mem (e j).val lower.val) ∧ M.mem lower.val y.val ∧ M.mem y.val upper.val ∧
        expr.replays_d (Fin.addCases e ρ.bound) y := by
  let base := ((ρ.push upper).push lower).push ⟨point, skolem.point⟩
  let values : Fin (l + 1) → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain := Fin.cases y e
  let η := attach base values
  let result := Fin.castAdd (d + 3) (0 : Fin (l + 1))
  let low (j : Fin l) := Fin.castAdd (d + 3) j.succ
  let pointSlot := Fin.natAdd (l + 1) (0 : Fin (d + 3))
  let lowerSlot := Fin.natAdd (l + 1) (1 : Fin (d + 3))
  let upperSlot := Fin.natAdd (l + 1) (2 : Fin (d + 3))
  let old (j : Fin d) := Fin.natAdd (l + 1) j.succ.succ.succ
  have resultAt : η.bound result = y := attach_bound_left base values 0
  have lowAt (j : Fin l) : η.bound (low j) = e j := attach_bound_left base values j.succ
  have pointAt : η.bound pointSlot = (⟨point, skolem.point⟩ : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :=
    attach_bound_right base values 0
  have lowerAt : η.bound lowerSlot = lower := attach_bound_right base values 1
  have upperAt : η.bound upperSlot = upper := attach_bound_right base values 2
  have oldAt (j : Fin d) : η.bound (old j) = ρ.bound j :=
    attach_bound_right base values j.succ.succ.succ
  have memRead (i j : Fin ((l + 1) + (d + 3))) :
      Formula.satisfies η (.mem (.bound i) (.bound j)) ↔ M.mem (η.bound i).val (η.bound j).val :=
    (Formula.satisfies_mem_iff ..).trans (smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model sourceModel.2 (η.bound i) (η.bound j))
  have lows (j : Fin l) :
      Formula.satisfies η (.mem (.bound (low j)) (.bound lowerSlot)) ↔ M.mem (e j).val lower.val := by
    rw [memRead, lowAt, lowerAt]
  have above : Formula.satisfies η (.mem (.bound lowerSlot) (.bound result)) ↔ M.mem lower.val y.val := by
    rw [memRead, lowerAt, resultAt]
  have below : Formula.satisfies η (.mem (.bound result) (.bound upperSlot)) ↔ M.mem y.val upper.val := by
    rw [memRead, resultAt, upperAt]
  have comp : Formula.satisfies η
      (expr.formula.rename (Fin.cases result (Fin.cases pointSlot (Fin.addCases low old)))) ↔
      expr.replays_d (Fin.addCases e ρ.bound) y := by
    apply (Formula.satisfies_rename ..).trans
    have ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) := smem_ext_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model sourceModel.2 tr (ZFC.models_zf_l V).1
    refine (Formula.closed_env_l _ expr.formula_closed (funext ?_)).trans
      (expr.formula_read hω ext skolem (attach ρ e) y)
    refine Fin.cases resultAt (Fin.cases pointAt ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · change η.bound (Fin.addCases low old (Fin.castAdd d j)) =
        (attach ρ e).bound (Fin.castAdd d j)
      simpa only [Fin.addCases_left, attach_bound_left] using lowAt j
    · change η.bound (Fin.addCases low old (Fin.natAdd l j)) =
        (attach ρ e).bound (Fin.natAdd l j)
      simpa only [Fin.addCases_right, attach_bound_right] using oldAt j
  change Formula.satisfies η
    (.conj (rb_conj_m (n := l) (fun j => .mem (.bound (low j)) (.bound lowerSlot)))
      (.conj (.mem (.bound lowerSlot) (.bound result))
        (.conj (.mem (.bound result) (.bound upperSlot))
          (expr.formula.rename (Fin.cases result (Fin.cases pointSlot (Fin.addCases low old))))))) ↔ _
  simp only [Formula.satisfies_conj_iff, rb_conj_sat_l, lows, above, below, comp]

/-- 同时量化各个低叶与根值，保留旧种子与两个界。 -/
noncomputable def boundedFormula (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d)) :
    Formula 1 (d + 3) :=
  rb_exists_m (n := l + 1) expr.boundedBody

theoremₛ boundedFormula_read
    {point C S D : M.Domain} (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (tr : M.TransitiveSet X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) d) (lower upper : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) :
    Formula.satisfies (((ρ.push upper).push lower).push ⟨point, skolem.point⟩) expr.boundedFormula ↔
      ∃ (e : Fin l → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain),
        (∀ j, M.mem (e j).val lower.val) ∧ M.mem lower.val y.val ∧ M.mem y.val upper.val ∧
          expr.replays_d (Fin.addCases e ρ.bound) y := by
  let base := ((ρ.push upper).push lower).push ⟨point, skolem.point⟩
  refine (rb_exists_sat_l base expr.boundedBody).trans ?_
  constructor
  · rintro ⟨v, sat⟩
    let e (j : Fin l) := v j.succ
    have eq : Fin.cases (v 0) e = v := funext (Fin.cases rfl (fun _ => rfl))
    change Formula.satisfies (attach base v) expr.boundedBody at sat
    have body : Formula.satisfies (attach base (Fin.cases (v 0) e)) expr.boundedBody := eq.symm ▸ sat
    exact ⟨e, v 0, (expr.boundedBody_read hω sourceModel tr skolem ρ lower upper (v 0) e).mp body⟩
  · rintro ⟨e, y, h⟩
    let v : Fin (l + 1) → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain := Fin.cases y e
    refine ⟨v, ?_⟩
    change Formula.satisfies (attach base v) expr.boundedBody
    exact (expr.boundedBody_read hω sourceModel tr skolem ρ lower upper y e).mpr h

/-- 用原图闭包产生实际初等子结构，在同一公式中取回全部低叶和根值。 -/
theoremₛ bounded_witness_of_closed_l
    {point C S D J : M.Domain} (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (tr : M.TransitiveSet X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (subX : M.MemberSubset J X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K J)
    (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) d) (lower upper y : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (e : Fin l → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain)
    (oldJ : ∀ j, M.mem (ρ.bound j).val J)
    (lowerJ : M.mem lower.val J) (upperJ : M.mem upper.val J)
    (low : ∀ j, M.mem (e j).val lower.val) (above : M.mem lower.val y.val) (below : M.mem y.val upper.val)
    (hit : expr.replays_d (Fin.addCases e ρ.bound) y) :
    ∃ (e' : Fin l → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain) (y' : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain),
      (∀ j, M.mem (e' j).val J ∧ M.mem (e' j).val lower.val) ∧ M.mem y'.val J ∧
        M.mem lower.val y'.val ∧ M.mem y'.val upper.val ∧
        expr.replays_d (Fin.addCases e' ρ.bound) y' := by
  have pJ := skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model closed
  obtain_dep ⟨target, R', sub, elem⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model skolem.codes
    subX pJ (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subX closed)
  let LJ := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') sub.target.2.1
  let ρJ : Env LJ d := ⟨fun j => ⟨(ρ.bound j).val, oldJ j⟩, fun _ => ⟨point, pJ⟩⟩
  let base := ((ρ.push upper).push lower).push ⟨point, skolem.point⟩
  let baseJ := ((ρJ.push ⟨upper.val, upperJ⟩).push ⟨lower.val, lowerJ⟩).push ⟨point, pJ⟩
  have agree (j : Fin (d + 3)) : (base.bound j).val = (baseJ.bound j).val :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) j
  let φ : Formula 1 ((l + 1) + (d + 3)) := expr.boundedBody
  let ψ : Formula 1 (d + 3) := expr.boundedFormula
  have closedBody : φ.FreeClosed := expr.boundedBody_closed
  have closedEx : ψ.FreeClosed := (rb_exists_closed_l _).mpr closedBody
  have initial : Formula.satisfies base ψ :=
    (expr.boundedFormula_read hω sourceModel tr skolem ρ lower upper).mpr ⟨e, y, low, above, below, hit⟩
  obtain_dep ⟨vJ, vSat⟩ := (rb_exists_sat_l baseJ φ).mp
    ((selem_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem ψ closedEx base baseJ agree).mp initial)
  let v (j : Fin (l + 1)) : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain := ⟨(vJ j).val, subX _ (vJ j).property⟩
  let e' (j : Fin l) := v j.succ
  let y' := v 0
  have same (i : Fin ((l + 1) + (d + 3))) :
      ((attach base (Fin.cases y' e')).bound i).val = ((attach baseJ vJ).bound i).val := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [attach, Fin.addCases_left]
      exact Fin.cases rfl (fun _ => rfl) j
    · simpa only [attach, Fin.addCases_right] using agree j
  have hBody := (selem_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem φ closedBody
    (attach base (Fin.cases y' e')) (attach baseJ vJ) same).mpr vSat
  obtain_dep ⟨low', above', below', replay⟩ :=
    (expr.boundedBody_read hω sourceModel tr skolem ρ lower upper y' e').mp hBody
  exact ⟨e', y', (fun j => ⟨(vJ j.succ).property, low' j⟩), (vJ 0).property, above', below', replay⟩

end Js_gap_dependency_expr_d

/-- 从实际树生产合成式的表达式和参数布局。原树的根值以原叶赋值读回。 -/
theoremₛ js_gap_dependency_replay_of_tree_l
    {ω source X R point C S T D K seed trace stage value ν A : M.Domain}
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value)
    (readable : Js_gap_dependency_tree_readable_d V model tree)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (valueX : M.mem value X) (νX : M.MemberSubset ν X) (AX : M.MemberSubset A X) :
    ∃ l d, ∃ (e : Fin l → (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1).Domain)
      (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1) d)
      (expr : Js_gap_dependency_expr_d V ω source X R T K model (l + d)),
      (∀ j, M.mem (e j).val ν) ∧ (∀ j, M.mem (ρ.bound j).val A) ∧
        expr.replays_d (Fin.addCases e ρ.bound) ⟨value, valueX⟩ := by
  obtain_dep ⟨low, old, lowSpec, oldSpec, cover⟩ :=
    js_gap_dependency_finite_leaves_l V model tree seedUnion readable
  let LX := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.2.1
  have lowν (j : Fin low.length) : M.mem (low.get j) ν :=
    lowSpec _ (List.mem_iff_get.mpr ⟨j, rfl⟩)
  have oldA (j : Fin old.length) : M.mem (old.get j) A :=
    oldSpec _ (List.mem_iff_get.mpr ⟨j, rfl⟩)
  let e (j : Fin low.length) : LX.Domain := ⟨low.get j, νX _ (lowν j)⟩
  let ρ : Env LX old.length := ⟨fun j => ⟨old.get j, AX _ (oldA j)⟩, fun _ => ⟨point, skolem.point⟩⟩
  let all : Env LX (low.length + old.length) := ⟨Fin.addCases e ρ.bound, ρ.free⟩
  have leaves (a : M.Domain) (path : Js_gap_dependency_leaf_d a tree) :
      ∃ j, (all.bound j).val = a := by
    rcases cover a path with h | h
    · obtain_dep ⟨j, hj⟩ := List.mem_iff_get.mp h
      exact ⟨Fin.castAdd old.length j, by simpa only [all, Fin.addCases_left] using hj⟩
    · obtain_dep ⟨j, hj⟩ := List.mem_iff_get.mp h
      exact ⟨Fin.natAdd low.length j, by simpa only [all, Fin.addCases_right] using hj⟩
  obtain_dep ⟨expr, hit⟩ :=
    js_gap_dependency_expr_of_tree_l V model skolem tree all valueX readable leaves
  exact ⟨low.length, old.length, e, ρ, expr, lowν, oldA, hit⟩

/-- Mitchell 闭点矛盾的多叶版本。旧壳中取得的低见证进入原厚壳交，
下一厚壳再按原标签重放全部应用结点。 -/
theoremₛ js_thick_gap_closure_point_contradiction_from_dependency_replay_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ source R point C S ν ν₁ A seed trace stage : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν) (νΩ : M.mem ν Ω)
    (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (tr : M.TransitiveSet X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K) (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage ν)
    (readable : Js_gap_dependency_tree_readable_d V sourceModel.1 tree) : False := by
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν hν₁.predecessor_mem
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨upper, _, hUpper⟩ := history.gaps.2.1 ν₁ ν₁Length
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have upperFirst := history.firstGaps ν₁ J upper hJ hUpper
  have νX : M.MemberSubset ν X := fun x hx => ΩX x (hΩ.transitive ν νΩ x hx)
  have AX : M.MemberSubset A X := fun x hx => nextHull.2.1 x (nextHull.1 x hx)
  obtain_dep ⟨l, d, e, ρ, expr, lowν, oldA, original⟩ :=
    js_gap_dependency_replay_of_tree_l V sourceModel.1 skolem tree readable seedUnion
      (ΩX ν νΩ) νX AX
  obtain_dep ⟨c, cν, allBelow⟩ := js_gap_dependency_low_bound_l V hν (fun j => (e j).val) lowν
  obtain_dep ⟨ξ, lower, ξν, hLower, cLower, _⟩ :=
    js_thick_gap_first_crossing_l V history hΩ hν νLength cν
  have ξν₁ := (history.lengthOrdinal.mem ν₁Length).transitive ν hν₁.predecessor_mem ξ ξν
  have ξLength := history.lengthOrdinal.transitive ν₁ ν₁Length ξ ξν₁
  obtain_dep ⟨Aξ, _, hAξ⟩ := history.seeds.2.1 ξ ξLength
  obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ ξLength
  have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
  have lowerFirst := history.firstGaps ξ Jξ lower hJξ hLower
  have AOld := decreasing ξ ν₁ Aξ A ξν₁ hAξ hA
  have JOld : M.MemberSubset J Jξ := nextHull.2.2.2 Jξ
    (fun x hx => oldHull.1 x (AOld x hx)) oldHull.2.2.1
  have upperJξ : M.mem upper Jξ := JOld upper upperFirst.2.1
  have oldParams (j : Fin d) : M.mem (ρ.bound j).val Jξ :=
    oldHull.1 _ (AOld _ (oldA j))
  have lowLower (j : Fin l) : M.mem (e j).val lower :=
    (hΩ.mem lowerFirst.1).transitive c cLower _ (allBelow j)
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper hν₁.predecessor_mem hbν hUpper
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with eq | less
    · exact eq.symm ▸ bνUpper
    · exact (hΩ.mem upperFirst.1).transitive bν bνUpper ν less
  let LX := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sourceModel.1.2.1
  let low : LX.Domain := ⟨lower, oldHull.2.1 lower lowerFirst.2.1⟩
  let up : LX.Domain := ⟨upper, oldHull.2.1 upper upperJξ⟩
  obtain_dep ⟨e', y, eProps, _, lowerY, yUpper, replay⟩ :=
    Js_gap_dependency_expr_d.bounded_witness_of_closed_l hω sourceModel tr skolem oldHull.2.1
      oldHull.2.2.1 expr ρ low up ⟨ν, ΩX ν νΩ⟩ e oldParams lowerFirst.2.1 upperJξ
      lowLower (closed ξ lower ξν hLower) νUpper original
  have lowNext (j : Fin l) : M.mem (e' j).val J := by
    have eQ := js_gap_old_hull_below_mem_def_l V hΩ history hJξ hLower
      (eProps j).1 (eProps j).2
    exact js_gap_def_mem_history_hull_l V δX thickSpec defSpec history hA hJ eQ
  let leaves (i : Fin (l + d)) : LX.Domain := Fin.addCases e' ρ.bound i
  have allNext (i : Fin (l + d)) : M.mem (leaves i).val J := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [leaves, Fin.addCases_left] using lowNext j
    · simpa only [leaves, Fin.addCases_right] using nextHull.1 (ρ.bound j).val (oldA j)
  have yJ := Js_gap_dependency_expr_d.replay_mem_closed_l hω nextHull.2.2.1 expr
    leaves allNext y replay
  have yQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hUpper yJ yUpper
  have yΩ := hΩ.transitive upper upperFirst.1 y.val yUpper
  have yb₀ := defBelowZeroGap y.val yΩ yQ
  have yLower : M.mem y.val lower := by
    have zeroOrdinal := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) zeroOrdinal (hν.1.mem ξν) with eq | less | greater
    · have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).1.2 ξ b₀ lower (eq ▸ zeroRow) hLower
      exact same ▸ yb₀
    · exact (hΩ.mem lowerFirst.1).transitive b₀
        (history.increasing zero ξ b₀ lower less zeroRow hLower) y.val yb₀
    · exact (zeroEmpty ξ greater).elim
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) lower ((hΩ.mem lowerFirst.1).transitive y.val yLower lower lowerY)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
