import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseBoundedSkolemCover
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax


/-! # 坍缩分支的固定原规则公式

同一个原标签的公式程序提供有限语法矩阵及其原坐标。把输出坐标更新为候选值，
其余坐标从实际输入列读取，缺项按原选择规则取基点。由所得源内公式产生有界像，
再用共同细壳及最大基数以下的共同迹读回实际值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def ruleExists (n : Nat) : (k : Nat) → Formula 1 (n + k) → Formula 1 n
  | 0, φ => φ
  | k + 1, φ => ruleExists n k (.existsE φ)

private def ruleAssignmentEnv {L : Structure.{u}} {n : Nat} (ρ : Env L n) :
    {k : Nat} → (Fin k → L.Domain) → Env L (n + k)
  | 0, _ => ρ
  | k + 1, f => (ruleAssignmentEnv ρ (fun j : Fin k => f j.succ)).push (f 0)

private def ruleAssignmentSlot {n : Nat} : (k : Nat) → Fin k → Fin (n + k)
  | 0, j => j.elim0
  | k + 1, j => fin_cases 0 (fun l => (ruleAssignmentSlot (n := n) k l).succ) j

private def ruleContextSlot {n : Nat} : (k : Nat) → Fin n → Fin (n + k)
  | 0, j => j
  | k + 1, j => (ruleContextSlot k j).succ

private theorem ruleAssignmentSlot_read {L : Structure.{u}} {n k : Nat}
    (ρ : Env L n) (f : Fin k → L.Domain) (j : Fin k) :
    (ruleAssignmentEnv ρ f).bound (ruleAssignmentSlot k j) = f j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    exact fin_cases rfl (fun l => ih (fun i => f i.succ) l) j

private theorem ruleContextSlot_read {L : Structure.{u}} {n k : Nat}
    (ρ : Env L n) (f : Fin k → L.Domain) (j : Fin n) :
    (ruleAssignmentEnv ρ f).bound (ruleContextSlot k j) = ρ.bound j := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (fun i => f i.succ)

private theorem ruleExists_closed {n k : Nat} (φ : Formula 1 (n + k)) (closed : φ.FreeClosed) :
    (ruleExists n k φ).FreeClosed := by
  induction k with
  | zero => exact closed
  | succ k ih => exact ih (.existsE φ) closed

private theorem ruleExists_read {L : Structure.{u}} {n k : Nat}
    (ρ : Env L n) (φ : Formula 1 (n + k)) :
    Formula.satisfies ρ (ruleExists n k φ) ↔
      ∃ f : Fin k → L.Domain, Formula.satisfies (ruleAssignmentEnv ρ f) φ := by
  induction k with
  | zero => exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    change Formula.satisfies ρ (ruleExists n k (.existsE φ)) ↔ _
    rw [ih (.existsE φ)]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨x, hx⟩ := (Formula.satisfies_exists_iff ..).mp hf
      refine ⟨fun j => fin_cases (p := fun _ => L.Domain) x f j, ?_⟩
      change Formula.satisfies ((ruleAssignmentEnv ρ fun j => fin_cases x f j.succ).push
        (fin_cases x f 0)) φ
      simpa only [fin_cases_succ, fin_cases_zero] using hx
    · rintro ⟨f, hf⟩
      exact ⟨fun j => f j.succ, (Formula.satisfies_exists_iff ..).mpr ⟨f 0, hf⟩⟩

private def ruleConjunction {n : Nat} : (k : Nat) → (Fin k → Formula 1 n) → Formula 1 n
  | 0, _ => .truth
  | k + 1, φ => .conj (φ 0) (ruleConjunction k (fun j => φ j.succ))

private theorem ruleConjunction_closed {n k : Nat} (φ : Fin k → Formula 1 n)
    (closed : ∀ j, (φ j).FreeClosed) : (ruleConjunction k φ).FreeClosed := by
  induction k with
  | zero => exact trivial
  | succ k ih => exact ⟨closed 0, ih (fun j => φ j.succ) (fun j => closed j.succ)⟩

private theorem ruleConjunction_read {L : Structure.{u}} {n k : Nat}
    (ρ : Env L n) (φ : Fin k → Formula 1 n) :
    Formula.satisfies ρ (ruleConjunction k φ) ↔ ∀ j, Formula.satisfies ρ (φ j) := by
  induction k with
  | zero => exact ⟨fun _ j => j.elim0, fun _ => (Formula.satisfies_truth_iff ..).mpr trivial⟩
  | succ k ih =>
    change Formula.satisfies ρ (.conj (φ 0) (ruleConjunction k (fun j => φ j.succ))) ↔ _
    rw [Formula.satisfies_conj_iff, ih (fun j => φ j.succ)]
    exact ⟨fun h => fin_cases h.1 h.2, fun h => ⟨h 0, fun j => h j.succ⟩⟩

private noncomputable def ruleParameterGuard {n : Nat}
    (i y s p : Term n) : Formula 1 n :=
  .disj (rd_entry0_m i y s)
    (.conj (.neg (.existsE (rd_entry0_m i.weaken .newest s.weaken)))
      (Formula.extensionalEq y p))

private theoremₛ ruleParameterGuard_read
    {X c R : M.Domain} (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    {n : Nat} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) n)
    (i y s p : Term n) :
    Formula.satisfies ρ (ruleParameterGuard i y s p) ↔
      Rd_entry_d (i.eval ρ).val (y.eval ρ).val (s.eval ρ).val ∨
      (¬ ∃ z, Rd_entry_d (i.eval ρ).val z (s.eval ρ).val) ∧ (y.eval ρ).val = (p.eval ρ).val := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  have entry {m : Nat} (η : Env L m) (a b f : Term m) :
      Formula.satisfies η (rd_entry0_m a b f) ↔
        Rd_entry_d (a.eval η).val (b.eval η).val (f.eval η).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr (rd_entry0_delta_l a b f) η).trans
        (rd_entry0_sat_l Z.1 ..)
  have eq : Formula.satisfies ρ (Formula.extensionalEq y p) ↔ (y.eval ρ).val = (p.eval ρ).val :=
    (Formula.satisfies_extensionalEq_iff_eq (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 tr Z.1) ..).trans
      ⟨congrArg Subtype.val, Subtype.ext⟩
  simp only [ruleParameterGuard, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_exists_iff, entry,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, eq]
  refine or_congr Iff.rfl (and_congr (not_congr ?_) Iff.rfl)
  exact ⟨fun ⟨z, hz⟩ => ⟨z.val, hz⟩, fun ⟨z, hz⟩ =>
    ⟨⟨z, (rd_entry_transitive_l tr (s.eval ρ).property hz).2⟩, hz⟩⟩

private noncomputable def ruleGuard {d : Nat}
    (isOutput : Fin d → Prop) (j : Fin d) : Formula 1 ((d + 1 + 2) + d) := by
  classical
  let y := Term.bound (ruleAssignmentSlot (n := d + 1 + 2) d j)
  let outer := ruleContextSlot (n := d + 1 + 2) d
  exact if isOutput j then Formula.extensionalEq y (.bound (outer 0))
    else ruleParameterGuard (.bound (outer j.succ.succ.succ)) y
      (.bound (outer 1)) (.bound (outer 2))

private theorem ruleGuard_closed {d : Nat} (isOutput : Fin d → Prop) (j : Fin d) :
    (ruleGuard isOutput j).FreeClosed := by
  classical
  by_cases h : isOutput j
  · simp -implicitDefEqProofs [ruleGuard, h]
  · simp -implicitDefEqProofs [ruleGuard, h, ruleParameterGuard, Definitional.Formula.FreeClosed,
      rd_entry0_m_freeClosed]

private noncomputable def ruleWitnessBody {d : Nat} (φ : Formula 1 d)
    (isOutput : Fin d → Prop) : Formula 1 (d + 1 + 2) :=
  ruleExists _ d (.conj (ruleConjunction d (ruleGuard isOutput))
    (φ.rename (ruleAssignmentSlot d)))

private theorem ruleWitnessBody_closed {d : Nat} {φ : Formula 1 d} (closed : φ.FreeClosed)
    (isOutput : Fin d → Prop) : (ruleWitnessBody φ isOutput).FreeClosed :=
  ruleExists_closed _ ⟨ruleConjunction_closed _ (ruleGuard_closed isOutput),
    (Definitional.Formula.freeClosed_rename _ _).mpr closed⟩

/-- 在指定原程序根的可达性和标准坐标界下执行原语法的局部解编译。 -/
private theoremₛ ruleDecompile
    {ω F n r b : M.Domain} (hw : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (hr : M.mem r n)
    (accessible : Acc M.mem r) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F b) (standard : Std_d b) :
    ∃ (d : Nat) (v : Fin d → M.Domain) (φ : Formula 1 d),
      (∀ i, Num_d i.val (v i)) ∧ φ.FreeClosed ∧
      ∀ X R E c f (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R), Rf_ext_d (kp_pair_l (ZF.modelsKP Z)) X R →
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X → M.mem f E →
        ∀ ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) d,
          (∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) (ρ.bound i).val f) →
          (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n r f ↔ Formula.satisfies ρ φ) := by
  classical
  obtain_dep ⟨d,hd⟩ := standard
  obtain_dep ⟨v,numeral⟩ := Classical.axiomOfChoice (fun i : Fin d => num_exists_l (ZF.modelsKP Z) i.val)
  have inj : Function.Injective v := fun i j eq => Fin.ext (num_injective_l (ZF.modelsKP Z) (numeral i) (eq.symm ▸ numeral j))
  have vw i := num_mem_l Z.1 hw (numeral i)
  have coord a (ha : M.mem a b) : ∃ i, v i = a := by
    obtain_dep ⟨i,hi⟩ := (num_members_l Z.1 hd).mp ha
    exact ⟨i,num_unique_l Z.1 (numeral i) hi⟩
  refine ⟨d,v,?_⟩
  have all (r : M.Domain) (accessible : Acc M.mem r) :
      M.mem r n → ∃ φ : Formula 1 d,
      φ.FreeClosed ∧ ∀ X R E c f (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R), Rf_ext_d (kp_pair_l (ZF.modelsKP Z)) X R →
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X → M.mem f E →
        ∀ ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) d,
          (∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) (ρ.bound i).val f) →
          (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n r f ↔ Formula.satisfies ρ φ) := by
    induction accessible with
    | intro r _ ih =>
      intro hr
      obtain_dep ⟨a,ra⟩ := (program.2.1.2.2 r).mp hr
      have below x (hx : M.mem x r) := program.2.1.1.transitive r hr x hx
      rcases program.2.2 r a ra with ⟨i,j,op,_,_⟩ | ⟨i,j,op,_,_⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
      · obtain ⟨i,rfl⟩ := coord i (bound.operands_l (kp_pair_l (ZF.modelsKP Z)) ra op).1
        obtain ⟨j,rfl⟩ := coord j (bound.operands_l (kp_pair_l (ZF.modelsKP Z)) ra op).2
        refine ⟨.mem (.bound i) (.bound j),⟨rfl,rfl⟩,fun X R E c f model ext space hf ρ p => ?_⟩
        obtain_dep ⟨H,eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z X R E F program.2.1.1
        balance [ssat_rel_l, (p i), (p j)]
      · obtain ⟨i,rfl⟩ := coord i (bound.operands_l (kp_pair_l (ZF.modelsKP Z)) ra op).1
        obtain ⟨j,rfl⟩ := coord j (bound.operands_l (kp_pair_l (ZF.modelsKP Z)) ra op).2
        refine ⟨Formula.extensionalEq (.bound i) (.bound j),fun k => Fin.cases rfl (fun j => Fin.cases rfl (fun z => z.elim0) j) k,
          fun X R E c f model ext space hf ρ p => ?_⟩
        obtain_dep ⟨H,eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z X R E F program.2.1.1
        have same : (ρ.bound i).val = (ρ.bound j).val ↔ ρ.bound i = ρ.bound j :=
          ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩
        exact (ssat_eq_l (kp_pair_l (ZF.modelsKP Z)) Z program eval ra op space hf (p i) (p j)).trans
          (same.trans (Formula.satisfies_extensionalEq_iff_eq (ext.native_l (kp_pair_l (ZF.modelsKP Z)) model.2.1) ρ (.bound i) (.bound j)).symm)
      · obtain_dep ⟨φ,hφ,read₀⟩ := ih i hi (below i hi)
        obtain_dep ⟨ψ,hψ,read₁⟩ := ih j hj (below j hj)
        refine ⟨.neg (.disj φ ψ),⟨hφ,hψ⟩,fun X R E c f model ext space hf ρ p => ?_⟩
        obtain_dep ⟨H,eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z X R E F program.2.1.1
        exact (ssat_nor_l (kp_pair_l (ZF.modelsKP Z)) Z program eval ra op hf).trans
          (not_congr (or_congr (read₀ X R E c f model ext space hf ρ p) (read₁ X R E c f model ext space hf ρ p)))
      · obtain ⟨i,rfl⟩ := coord i (bound.operands_l (kp_pair_l (ZF.modelsKP Z)) ra op).1
        obtain_dep ⟨φ,hφ,read⟩ := ih j hj (below j hj)
        let s (k : Fin d) : Term (d+1) := if k = i then .newest else .bound k.succ
        have hs k : (s k).freeSupport = [] := by simp [s, apply_ite]
        refine ⟨.existsE (φ.bind s),(Definitional.Formula.freeClosed_bind_iff_of_closed s hs φ).mpr hφ,
          fun X R E c f model ext space hf ρ p => ?_⟩
        obtain_dep ⟨H,eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z X R E F program.2.1.1
        have fn := (space f).mp hf
        have pull (x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1).Domain) (g : M.Domain)
            (upd : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f (v i) x.val g) :
            Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E F n j g ↔ Formula.satisfies (ρ.push x) (φ.bind s) := by
          rw [Formula.satisfies_bind]
          apply read X R E c g model ext space ((space g).mpr (upd.function_l (kp_pair_l (ZF.modelsKP Z)) fn (vw i) x.property))
          intro k
          by_cases eq : k = i
          · subst k
            simp only [Definitional.Env.substitute,s]
            exact (upd.2 (v i) x.val).mpr (Or.inl ⟨rfl,rfl⟩)
          · simp only [Definitional.Env.substitute,s,ite_eq_right eq]
            exact (upd.2 (v k) (ρ.bound k).val).mpr (Or.inr ⟨fun h => eq (inj h),p k⟩)
        rw [ssat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z program eval ra op hf,Formula.satisfies_exists_iff]
        refine ⟨fun ⟨x,g,hx,upd,truth⟩ => ⟨⟨x,hx⟩,(pull ⟨x,hx⟩ g upd).mp truth⟩,?_⟩
        rintro ⟨x,truth⟩
        obtain_dep ⟨g,upd,_⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z fn (vw i) x.property
        exact ⟨x.val,g,x.property,upd,(pull x g upd).mpr truth⟩
  obtain_dep ⟨φ, closed, read⟩ := all r accessible hr
  exact ⟨φ, numeral, closed, read⟩

/-- 参数从原程序实际坐标取得，基点和每个标准数码由同一个细壳承载。 -/
private theoremₛ ruleNumeral_mem
    {ω X c R N R' d a p : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R N R') (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (pN : M.mem p N) (aX : M.mem a X) {k : Nat} (ha : Num_d k a) :
    M.mem a N := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') sub.target.2.1
  let φ : UnarySchema 0 := { code := closedₛ num0_m k .newest }
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨p, sub.subset p pN⟩⟩
  let η : Env P 0 := ⟨Fin.elim0, fun _ => ⟨p, pN⟩⟩
  have read (x : L.Domain) : φ.denote ρ x ↔ Num_d k x.val :=
    (UnarySchema.read_open _ _ ρ x).trans
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr (num0_delta_l k ..) (ρ.push x)).trans
        (num0_sat_l Z.1 k ..))
  obtain_dep ⟨x, hx⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z hω sub elem φ ρ η (fun j => Fin.elim0 j)
    ⟨⟨a, aX⟩, (read _).mpr ha⟩
  have hxNum := (read ⟨x.val, sub.subset x.val x.property⟩).mp hx
  exact (num_unique_l Z.1 hxNum ha) ▸ x.property

private theoremₛ ruleWitnessBody_read
    {ω X c R p a i s x n P r : M.Domain} {d : Nat}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (pX : M.mem p X) (iω : M.mem i ω) (sX : M.mem s X) (xX : M.mem x X)
    (v : Fin d → M.Domain) (vn : ∀ j, M.mem (v j) ω) (vX : ∀ j, M.mem (v j) X)
    (φ : Formula 1 d) (closed : φ.FreeClosed)
    (decoded : ∀ E, M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X → ∀ g, M.mem g E →
      ∀ η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) d,
        (∀ j, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (η.bound j).val g) →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E P n r g ↔ Formula.satisfies η φ))
    (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    {l : M.Domain} (lω : M.mem l ω) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s l X) :
    Formula.satisfies
      (((⟨fin_cases ⟨p, pX⟩ (fun j => ⟨v j, vX j⟩), fun _ => ⟨p, pX⟩⟩ :
        Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) (d + 1)).push ⟨s, sX⟩).push ⟨x, xX⟩)
      (ruleWitnessBody φ (fun j => v j = i)) ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s x := by
  classical
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  let η : Env L (d + 1) := ⟨fin_cases ⟨p, pX⟩ (fun j => ⟨v j, vX j⟩), fun _ => ⟨p, pX⟩⟩
  let σ := (η.push ⟨s, sX⟩).push ⟨x, xX⟩
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨f, fill, fFn⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf pX
  obtain_dep ⟨g, upd, gFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z fFn iω xX
  let saved (b : Fin d → L.Domain) := ruleAssignmentEnv σ b
  have guard (b : Fin d → L.Domain) (j : Fin d) :
      Formula.satisfies (saved b) (ruleGuard (fun j => v j = i) j) ↔
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val g := by
    simp only [ruleGuard]
    by_cases eq : v j = i
    · rw [ite_eq_left eq]
      have readEq : Formula.satisfies (saved b)
          (Formula.extensionalEq (.bound (ruleAssignmentSlot d j)) (.bound (ruleContextSlot d 0))) ↔
          (b j).val = x := by
        rw [Formula.satisfies_extensionalEq_iff_eq (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 tr Z.1)]
        change (saved b).bound (ruleAssignmentSlot d j) =
          (saved b).bound (ruleContextSlot d 0) ↔ _
        rw [ruleAssignmentSlot_read, ruleContextSlot_read]
        change b j = (⟨x, xX⟩ : L.Domain) ↔ (b j).val = x
        exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      exact readEq.trans ((upd.2 (v j) (b j).val).trans
        ⟨fun h => h.elim And.right (fun h => (h.1 eq).elim),
          fun h => Or.inl ⟨eq, h⟩⟩).symm
    · rw [ite_eq_right eq]
      have entryOrDefault :
          Formula.satisfies (saved b)
            (ruleParameterGuard (.bound (ruleContextSlot d j.succ.succ.succ))
              (.bound (ruleAssignmentSlot d j)) (.bound (ruleContextSlot d 1))
              (.bound (ruleContextSlot d 2))) ↔
          Rd_entry_d (v j) (b j).val s ∨
            (¬ ∃ z, Rd_entry_d (v j) z s) ∧ (b j).val = p := by
        refine (ruleParameterGuard_read Z model tr (saved b) (.bound (ruleContextSlot d j.succ.succ.succ))
          (.bound (ruleAssignmentSlot d j)) (.bound (ruleContextSlot d 1))
          (.bound (ruleContextSlot d 2))).trans ?_
        simp only [Term.eval_bound, saved, ruleAssignmentSlot_read, ruleContextSlot_read]
        rfl
      have absent : (¬ ∃ z, Rd_entry_d (v j) z s) ↔ ¬ M.mem (v j) l :=
        not_congr ((sf.2.1 (v j)).symm)
      have fillRead : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val f ↔
          Rd_entry_d (v j) (b j).val s ∨ (¬ M.mem (v j) l) ∧ (b j).val = p := by
        refine (fill.2 _ _).trans ⟨?_, ?_⟩
        · rintro ⟨_, row | missing⟩
          · exact Or.inl row.2
          · exact Or.inr missing
        · rintro (row | missing)
          · exact ⟨vn j, Or.inl ⟨sf.input_mem_of_pairMember row, row⟩⟩
          · exact ⟨vn j, Or.inr missing⟩
      exact entryOrDefault.trans ((or_congr Iff.rfl (and_congr absent Iff.rfl)).trans
        (fillRead.symm.trans ((upd.2 _ _).trans
          ⟨fun h => h.elim (fun h => (eq h.1).elim) And.right,
            fun h => Or.inr ⟨eq, h⟩⟩).symm))
  have body (b : Fin d → L.Domain) :
      Formula.satisfies (saved b) (φ.rename (ruleAssignmentSlot d)) ↔
        Formula.satisfies (⟨b, fun _ => ⟨p, pX⟩⟩ : Env L d) φ :=
    (Formula.satisfies_rename ..).trans (Formula.closed_env_l φ closed
      (funext (ruleAssignmentSlot_read σ b)))
  have actual : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s x ↔ Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E P n r g :=
    (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 lω sf fill upd).trans (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model.1 program hE)
  change Formula.satisfies σ (ruleWitnessBody φ (fun j => v j = i)) ↔ _
  apply Iff.trans _ actual.symm
  apply (ruleExists_read σ _).trans
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨guards, truth⟩ := (Formula.satisfies_conj_iff ..).mp hb
    have entries j := (guard b j).mp ((ruleConjunction_read _ _).mp guards j)
    exact (decoded E hE g ((hE g).mpr gFn) ⟨b, fun _ => ⟨p, pX⟩⟩ entries).mpr
      ((body b).mp truth)
  · intro truth
    obtain_dep ⟨values, hv⟩ := Classical.axiomOfChoice (fun j => gFn.2.2 (v j) (vn j))
    let b : Fin d → L.Domain := fun j => ⟨values j, (hv j).1⟩
    have entries (j : Fin d) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val g := (hv j).2
    exact ⟨b, (Formula.satisfies_conj_iff ..).mpr
      ⟨(ruleConjunction_read _ _).mpr (fun j => (guard b j).mpr (entries j)),
        (body b).mpr
          ((decoded E hE g ((hE g).mpr gFn) ⟨b, fun _ => ⟨p, pX⟩⟩ entries).mp truth)⟩⟩

/-- 原公式的选择规则。无见证时使用原图定义所指定的同一个基点。 -/
private theoremₛ ruleBinaryFormula
    {ω X c R p C S T D K N d R' a i label l F r b : M.Domain}
    (hω : M.IsOmega ω) (ωX : M.mem ω X) (tr : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T D K)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R N R') (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d) (pN : M.mem p N)
    (labelT : M.mem label T) (labelCode : (kp_pair_l (ZF.modelsKP Z)).Codes label a i)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (accessible : Acc M.mem r)
    (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F b) (standard : Std_d b) :
    ∃ (m : Nat) (ψ : BinarySchema m)
      (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) m),
      (∀ j, M.mem (ρ.bound j).val N) ∧
      ∀ s x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
        (∃ k, M.mem k ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s.val k X) →
        (∀ y z, M.mem y X → M.mem z X →
          Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val z → y = z) →
        (Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val x.val → ψ.denote ρ s x) ∧
        (ψ.denote ρ s x ↔ ∃ q, (kp_pair_l (ZF.modelsKP Z)).Codes q label s.val ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q x.val K) := by
  classical
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  obtain_dep ⟨_, _, i₀, i₀ω, code⟩ := (skolem.labels label).mp labelT
  have iω : M.mem i ω := ((kp_pair_l (ZF.modelsKP Z)).injective labelCode code).2.symm ▸ i₀ω
  obtain_dep ⟨m, v, φ, numbers, closed, read⟩ :=
    ruleDecompile Z hω program.2.1 program.2.2 accessible bound standard
  have vn (j : Fin m) := num_mem_l Z.1 hω (numbers j)
  have vX (j : Fin m) := tr ω ωX (v j) (vn j)
  let ρ : Env L (m + 1) :=
    ⟨fin_cases ⟨p, skolem.point⟩ (fun j => ⟨v j, vX j⟩), fun _ => ⟨p, skolem.point⟩⟩
  have ρN (j : Fin (m + 1)) : M.mem (ρ.bound j).val N :=
    fin_cases pN (fun k => ruleNumeral_mem Z hω tr model sub elem pN (vX k) (numbers k)) j
  have decoded (E g : M.Domain) := read X R E c g model.1 (rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 tr model)
  let body := ruleWitnessBody φ (fun j => v j = i)
  have bodyClosed : body.FreeClosed := ruleWitnessBody_closed closed _
  let slot : Fin (m + 1 + 2) → Fin (m + 1 + 2 + 1) :=
    fin_cases 0 (fun j => j.succ.succ)
  let choice : Formula 1 (m + 1 + 2) :=
    .disj body (.conj (.neg (.existsE (body.rename slot))) (Formula.extensionalEq .newest (.bound 2)))
  have choiceClosed : choice.FreeClosed :=
    ⟨bodyClosed, ⟨(Definitional.Formula.freeClosed_rename slot body).mpr bodyClosed,
      (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩⟩⟩
  let ψ : BinarySchema (m + 1) := { code := closedₛ[choiceClosed] choice }
  refine ⟨m + 1, ψ, ρ, ρN, ?_⟩
  intro s x finite unique
  obtain_dep ⟨k, kω, sf⟩ := finite
  have witness (y : L.Domain) :
      Formula.satisfies ((ρ.push s).push y) body ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val y.val :=
    ruleWitnessBody_read Z hω model tr skolem.point iω s.property y.property v vn vX φ closed
      (fun E space g hg η entries => decoded E g space hg η entries) program kω sf
  have other (y : L.Domain) :
      Formula.satisfies (((ρ.push s).push x).push y) (body.rename slot) ↔
        Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val y.val :=
    (Formula.satisfies_rename ..).trans ((Formula.closed_env_l body bodyClosed
      (funext (fin_cases rfl (fun _ => rfl)))).trans (witness y))
  have readChoice : ψ.denote ρ s x ↔
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val x.val ∨
        (¬ ∃ y, M.mem y X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a i s.val y) ∧ x.val = p := by
    apply (BinarySchema.read_open choice choiceClosed ρ s x).trans
    change Formula.satisfies ((ρ.push s).push x)
      (.disj body (.conj (.neg (.existsE (body.rename slot))) (Formula.extensionalEq .newest (.bound 2)))) ↔ _
    rw [Formula.satisfies_disj_iff, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_exists_iff, witness x,
      Formula.satisfies_extensionalEq_iff_eq (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 tr Z.1)]
    refine or_congr Iff.rfl (and_congr (not_congr ?_) ?_)
    · exact ⟨fun ⟨y, h⟩ => ⟨y.val, y.property, (other y).mp h⟩,
        fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, (other ⟨y, hy⟩).mpr h⟩⟩
    · change x = (⟨p, skolem.point⟩ : L.Domain) ↔ x.val = p
      exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  refine ⟨fun h => readChoice.mpr (Or.inl h), readChoice.trans ?_⟩
  constructor
  · intro sat
    obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total label s.val
    have qD : M.mem q D := (skolem.domain q).mpr
      ⟨label, labelT, s.val, (skolem.params s.val).mpr ⟨k, kω, sf⟩, hq⟩
    obtain_dep ⟨y, yX, row⟩ := skolem.graph.2.2 q qD
    have same : y = x.val := by
      rcases skolem.value_l (kp_pair_l (ZF.modelsKP Z)) labelCode hq row with yes | ⟨absent, eq⟩
      · rcases sat with sat | ⟨no, _⟩
        · exact unique y x.val yX x.property yes sat
        · exact (no ⟨y, yX, yes⟩).elim
      · rcases sat with sat | ⟨_, eq'⟩
        · exact (absent ⟨x.val, x.property, sat⟩).elim
        · exact eq.trans eq'.symm
    exact ⟨q, hq, same ▸ row⟩
  · rintro ⟨q, hq, row⟩
    exact skolem.value_l (kp_pair_l (ZF.modelsKP Z)) labelCode hq row

/-- 有界原规则的精确值域及源内最大基数编号。原行由实际见证生产，
并沿最小原像和共同低迹读回同一个细壳。 -/
theoremₛ js_collapsing_canonical_rule_bounded_range_l
    {ω X T K Γ H Λ N c R p C S T₀ D₀ K₀ κ J γ θ A a
      label n params ξ formula output l F r b : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ u v, M.PairMember (kp_pair_l (ZF.modelsKP Z)) u v K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) u v K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K Γ H)
    (fine : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K Λ N) (ΛΓ : M.MemberSubset Λ Γ)
    (trace : ∀ i, M.mem i γ → M.mem i H → M.mem i N)
    (θN : M.mem θ N) (AN : M.mem A N) (Aseq : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ A)
    (aX : M.mem a X) (Aindex : Sc_index_d γ A a)
    (labelT : M.mem label T₀) (labelCode : (kp_pair_l (ZF.modelsKP Z)).Codes label formula output)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω formula l F r)
    (accessible : Acc M.mem r) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F b) (standard : Std_d b)
    (nω : M.mem n ω) (paramsBound : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) params n θ)
    (paramsH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) params n H)
    (ξX : M.mem ξ X) (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p formula output params ξ)
    (unique : ∀ s, M.mem s A → ∀ y z, M.mem y X → M.mem z X →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p formula output s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p formula output s z → y = z) :
    ∃ B e f μ, M.mem B N ∧ M.mem e X ∧ Sc_index_d γ B e ∧
      (∀ x, M.mem x B ↔ ∃ s u, M.mem s A ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u label s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) u x K₀) ∧
      M.mem ξ B ∧ M.mem f N ∧ M.mem f H ∧ Fn0_d γ B f ∧ Fn0_d γ X f ∧
      (∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f) ∧
      M.mem μ γ ∧ M.mem μ H ∧ M.mem μ N ∧ Rd_entry_d μ ξ f ∧
      (∀ i, Rd_entry_d i ξ f → μ = i ∨ M.mem μ i) ∧ M.mem ξ N := by
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ N := by
    rintro x ⟨k, s, t, q, kω, sf, tT, hq, edge⟩
    exact fine.2.2.1 x ⟨k, s, t, q, kω, sf, labels t tT, hq, rows q x edge⟩
  have pN := skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega model.1 reduct
  obtain_dep ⟨d, R', sub, elem⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega model.1 skolem.codes
    fine.2.1 pN (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) fine.2.1 reduct)
  obtain_dep ⟨m, ψ, ρ, ρN, native⟩ := ruleBinaryFormula Z src.omega src.omega_mem src.transitive
    model skolem sub elem pN labelT labelCode program accessible bound standard
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  have θX := src.transitive θ (fine.2.1 θ θN)
  have finite (s : M.Domain) (sA : M.mem s A) :
      ∃ k, M.mem k ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s k X := by
    obtain_dep ⟨k, kω, sf⟩ := (Aseq s).mp sA
    exact ⟨k, kω, sf.mono_target_l (kp_pair_l (ZF.modelsKP Z)) θX⟩
  have read (s x : L.Domain) (sA : M.mem s.val A) :
      ψ.denote ρ s x ↔ ∃ q, (kp_pair_l (ZF.modelsKP Z)).Codes q label s.val ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q x.val K₀ :=
    (native s x (finite s.val sA) (unique s.val sA)).2
  have paramsA := (Aseq params).mpr ⟨n, nω, paramsBound⟩
  let s : L.Domain := ⟨params, src.transitive A (fine.2.1 A AN) params paramsA⟩
  let x : L.Domain := ⟨ξ, ξX⟩
  have sat := (native s x (finite params paramsA) (unique params paramsA)).1 witness
  obtain_dep ⟨q₀, code₀, row⟩ := (read s x paramsA).mp sat
  exact js_collapsing_bounded_skolem_row_range_l Z src largest model skolem labels rows hull
    fine ΛΓ trace θN AN Aseq aX Aindex labelT nω paramsBound paramsH code₀ row ψ ρ ρN read

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
