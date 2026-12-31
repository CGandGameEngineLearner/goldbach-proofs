import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseBoundedSkolemCover
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFunctionalSkolemTermCode
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative


/-! # 坍缩分支的已编译原 Skolem 规则

以同一原标签的编译证书读回原规则。有限实参从实际输入图读取，
缺项取原基点。存在见证时由原公式的函数性确定原图选值，
无见证时使用原图规格的基点分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def compiledArgument {n : Nat} (i y s p : Term n) : Formula 1 n :=
  .disj (rd_entry0_m i y s)
    (.conj (.neg (.existsE (rd_entry0_m i.weaken .newest s.weaken)))
      (Formula.extensionalEq y p))

private theoremₛ compiledArgument_read
    {X c R : M.Domain} (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    {n : Nat} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) n)
    (i y s p : Term n) :
    Formula.satisfies ρ (compiledArgument i y s p) ↔
      Rd_entry_d (i.eval ρ).val (y.eval ρ).val (s.eval ρ).val ∨
      (¬ ∃ z, Rd_entry_d (i.eval ρ).val z (s.eval ρ).val) ∧
        (y.eval ρ).val = (p.eval ρ).val := by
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
  simp only [compiledArgument, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_exists_iff, entry,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest, eq]
  refine or_congr Iff.rfl (and_congr (not_congr ?_) Iff.rfl)
  exact ⟨fun ⟨z, hz⟩ => ⟨z.val, hz⟩, fun ⟨z, hz⟩ =>
    ⟨⟨z, (rd_entry_transitive_l tr (s.eval ρ).property hz).2⟩, hz⟩⟩

private def compiledMatrixSlots (k : Nat) : Fin (k + 1) → Fin (k + (k + 1 + 2)) :=
  Fin.cases ((0 : Fin (k + 1 + 2)).natAdd k) (Fin.castAdd (k + 1 + 2))

private noncomputable def compiledArgumentGuard {k : Nat} (j : Fin k) :
    Formula 1 (k + (k + 1 + 2)) :=
  compiledArgument (.bound (Fin.natAdd k j.succ.succ.succ))
    (.bound (Fin.castAdd (k + 1 + 2) j))
    (.bound (Fin.natAdd k (1 : Fin (k + 1 + 2))))
    (.bound (Fin.natAdd k (2 : Fin (k + 1 + 2))))

private noncomputable def compiledWitnessBody {k : Nat} (φ : Formula 1 (k + 1)) :
    Formula 1 (k + 1 + 2) :=
  rb_exists_m (n := k)
    (.conj (rb_conj_m (n := k) (fun j => compiledArgumentGuard j)) (φ.rename (compiledMatrixSlots k)))

private theorem compiledWitnessBody_closed {k : Nat} {φ : Formula 1 (k + 1)}
    (closed : φ.FreeClosed) : (compiledWitnessBody φ).FreeClosed := by
  unfold compiledWitnessBody
  apply (rb_exists_closed_l _).mpr
  refine ⟨(rb_conj_closed_l _).mpr (fun j => ?_), (Definitional.Formula.freeClosed_rename _ _).mpr closed⟩
  simp -implicitDefEqProofs [compiledArgumentGuard, compiledArgument, Definitional.Formula.FreeClosed,
    rd_entry0_m_freeClosed]

/-- 每个存在量化的原实参都由实际填充图唯一确定。 -/
private theoremₛ compiledWitnessBody_arguments
    {ω X c R p n f : M.Domain} {k : Nat}
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (φ : Formula 1 (k + 1)) (closed : φ.FreeClosed)
    (v : Fin k → M.Domain) (vω : ∀ j, M.mem (v j) ω)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) (k + 1))
    (ρPoint : (ρ.bound 0).val = p) (ρCoords : ∀ j, (ρ.bound j.succ).val = v j)
    (s x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain)
    (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s.val n X) (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω p n s.val f) :
    Formula.satisfies ((ρ.push s).push x) (compiledWitnessBody φ) ↔
      ∃ b : Fin k → (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
        (∀ j, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val f) ∧
        Formula.satisfies ((⟨b, ρ.free⟩ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) k).push x) φ := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  let σ := (ρ.push s).push x
  let extended (b : Fin k → L.Domain) : Env L (k + (k + 1 + 2)) :=
    ⟨Fin.addCases b σ.bound, σ.free⟩
  have guard (b : Fin k → L.Domain) (j : Fin k) :
      Formula.satisfies (extended b) (compiledArgumentGuard j) ↔
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val f := by
    unfold compiledArgumentGuard
    apply (compiledArgument_read Z model tr (extended b) _ _ _ _).trans
    simp only [extended, Term.eval_bound, Fin.addCases_left, Fin.addCases_right]
    change (Rd_entry_d (ρ.bound j.succ).val (b j).val s.val ∨
      (¬ ∃ z, Rd_entry_d (ρ.bound j.succ).val z s.val) ∧ (b j).val = (ρ.bound 0).val) ↔ _
    rw [ρCoords j, ρPoint]
    have absent : (¬ ∃ z, Rd_entry_d (v j) z s.val) ↔ ¬ M.mem (v j) n :=
      not_congr ((sf.2.1 (v j)).symm)
    refine (or_congr Iff.rfl (and_congr absent Iff.rfl)).trans ?_
    apply Iff.symm
    refine (fill.2 _ _).trans ⟨?_, ?_⟩
    · rintro ⟨_, row | missing⟩
      · exact Or.inl row.2
      · exact Or.inr missing
    · rintro (row | missing)
      · exact ⟨vω j, Or.inl ⟨sf.input_mem_of_pairMember row, row⟩⟩
      · exact ⟨vω j, Or.inr missing⟩
  have matrix (b : Fin k → L.Domain) :
      Formula.satisfies (extended b) (φ.rename (compiledMatrixSlots k)) ↔
        Formula.satisfies ((⟨b, ρ.free⟩ : Env L k).push x) φ := by
    apply (Formula.satisfies_rename ..).trans
    apply Formula.closed_env_l φ closed
    apply funext
    refine Fin.cases ?_ (fun j => ?_)
    · change Fin.addCases b σ.bound (Fin.natAdd k (0 : Fin (k + 1 + 2))) = x
      exact Fin.addCases_right _
    · change Fin.addCases b σ.bound (Fin.castAdd (k + 1 + 2) j) = b j
      exact Fin.addCases_left j
  unfold compiledWitnessBody
  apply (rb_exists_sat_l ..).trans
  refine exists_congr fun b => (Formula.satisfies_conj_iff ..).trans ?_
  exact and_congr ((rb_conj_sat_l ..).trans (forall_congr' (guard b))) (matrix b)

/-- 更新只替换输出坐标。同一填充赋值上的原公式函数性给出所有候选见证的唯一性。 -/
private theoremₛ compiledWitnessBody_read
    {ω X c R p a output l F r n : M.Domain} {k : Nat}
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (φ : Formula 1 (k + 1)) (closed : φ.FreeClosed)
    (v : Fin k → M.Domain) (vω : ∀ j, M.mem (v j) ω) (outputω : M.mem output ω)
    (fresh : ∀ j, v j ≠ output)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (compiled : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r (Fin.cases output v) φ)
    (functional : ∀ (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) k)
      (y z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain),
      Formula.satisfies (η.push y) φ → Formula.satisfies (η.push z) φ → y = z)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) (k + 1))
    (ρPoint : (ρ.bound 0).val = p) (ρCoords : ∀ j, (ρ.bound j.succ).val = v j)
    (pX : M.mem p X) (s : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain)
    (nω : M.mem n ω) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s.val n X) :
    (∀ x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
      Formula.satisfies ((ρ.push s).push x) (compiledWitnessBody φ) ↔
        Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val x.val) ∧
    (∀ y z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val y.val →
        Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val z.val → y = z) := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf pX
  have decode (x : L.Domain) (b : Fin k → L.Domain)
      (rows : ∀ j, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val f) :
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val x.val ↔
        Formula.satisfies ((⟨b, ρ.free⟩ : Env L k).push x) φ := by
    obtain_dep ⟨g, upd, gf⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ff outputω x.property
    let η := (⟨b, ρ.free⟩ : Env L k).push x
    have entries (j : Fin (k + 1)) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (Fin.cases output v j) (η.bound j).val g := by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact (upd.2 output x.val).mpr (Or.inl ⟨rfl, rfl⟩)
      · exact (upd.2 (v i) (b i).val).mpr (Or.inr ⟨fresh i, rows i⟩)
    exact (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 nω sf fill upd).trans
      ((satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 model.1 program space).trans
        (compiled X R model.1.2.1 E space g ((space g).mpr gf) η entries))
  obtain_dep ⟨values, hv⟩ := Classical.axiomOfChoice (fun j => ff.2.2 (v j) (vω j))
  let b : Fin k → L.Domain := fun j => ⟨values j, (hv j).1⟩
  have rows (j : Fin k) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v j) (b j).val f := (hv j).2
  refine ⟨?_, fun y z hy hz => functional ⟨b, ρ.free⟩ y z ((decode y b rows).mp hy) ((decode z b rows).mp hz)⟩
  intro x
  apply (compiledWitnessBody_arguments Z model tr φ closed v vω ρ ρPoint ρCoords s x sf fill).trans
  exact ⟨fun ⟨w, hw, sat⟩ => (decode x w hw).mpr sat, fun sat => ⟨b, rows, (decode x b rows).mp sat⟩⟩

/-- 原二元关系在每列上读取同一选择图的同一标签。 -/
theoremₛ js_collapsing_compiled_original_rule_formula_l
    {ω X c R p C S T D K N a output label l F r : M.Domain} {k : Nat}
    (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T D K)
    (inside : M.MemberSubset N X) (pN : M.mem p N)
    (labelT : M.mem label T) (labelCode : (kp_pair_l (ZF.modelsKP Z)).Codes label a output)
    (φ : Formula 1 (k + 1)) (closed : φ.FreeClosed)
    (v : Fin k → M.Domain) (vω : ∀ j, M.mem (v j) ω)
    (vN : ∀ j, M.mem (v j) N) (fresh : ∀ j, v j ≠ output)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (compiled : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r (Fin.cases output v) φ)
    (functional : ∀ (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) k)
      (y z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain),
      Formula.satisfies (η.push y) φ → Formula.satisfies (η.push z) φ → y = z) :
    ∃ (ψ : BinarySchema (k + 1))
      (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) (k + 1)),
      (∀ j, M.mem (ρ.bound j).val N) ∧
      ∀ s x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
        (∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s.val n X) →
        (Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val x.val → ψ.denote ρ s x) ∧
        (ψ.denote ρ s x ↔ ∃ q, (kp_pair_l (ZF.modelsKP Z)).Codes q label s.val ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q x.val K) := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  let ρ : Env L (k + 1) :=
    ⟨fin_cases ⟨p, skolem.point⟩ (fun j => ⟨v j, inside (v j) (vN j)⟩), fun _ => ⟨p, skolem.point⟩⟩
  have ρN (j : Fin (k + 1)) : M.mem (ρ.bound j).val N := fin_cases pN vN j
  obtain_dep ⟨_, _, i, iω, tag⟩ := (skolem.labels label).mp labelT
  have outputω : M.mem output ω := ((kp_pair_l (ZF.modelsKP Z)).injective labelCode tag).2.symm ▸ iω
  let body := compiledWitnessBody φ
  have bodyClosed : body.FreeClosed := compiledWitnessBody_closed closed
  let slot : Fin (k + 1 + 2) → Fin (k + 1 + 2 + 1) :=
    fin_cases 0 (fun j => j.succ.succ)
  let choice : Formula 1 (k + 1 + 2) :=
    .disj body (.conj (.neg (.existsE (body.rename slot))) (Formula.extensionalEq .newest (.bound 2)))
  have choiceClosed : choice.FreeClosed :=
    ⟨bodyClosed, ⟨(Definitional.Formula.freeClosed_rename slot body).mpr bodyClosed,
      (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩⟩⟩
  let ψ : BinarySchema (k + 1) := { code := closedₛ[choiceClosed] choice }
  refine ⟨ψ, ρ, ρN, ?_⟩
  intro s x finite
  obtain_dep ⟨n, nω, sf⟩ := finite
  obtain ⟨readWitness, unique⟩ :=
    compiledWitnessBody_read Z model tr φ closed v vω outputω fresh program compiled functional
      ρ rfl (fun _ => rfl) skolem.point s nω sf
  have witness (y : L.Domain) : Formula.satisfies ((ρ.push s).push y) body ↔
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val y.val := readWitness y
  have other (y : L.Domain) :
      Formula.satisfies (((ρ.push s).push x).push y) (body.rename slot) ↔
        Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val y.val :=
    (Formula.satisfies_rename ..).trans ((Formula.closed_env_l body bodyClosed
      (funext (fin_cases rfl (fun _ => rfl)))).trans (witness y))
  have readChoice : ψ.denote ρ s x ↔
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val x.val ∨
        (¬ ∃ y, M.mem y X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output s.val y) ∧ x.val = p := by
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
      ⟨label, labelT, s.val, (skolem.params s.val).mpr ⟨n, nω, sf⟩, hq⟩
    obtain_dep ⟨y, yX, row⟩ := skolem.graph.2.2 q qD
    have same : y = x.val := by
      rcases skolem.value_l (kp_pair_l (ZF.modelsKP Z)) labelCode hq row with yes | ⟨absent, eq⟩
      · rcases sat with sat | ⟨no, _⟩
        · exact congrArg Subtype.val (unique (⟨y, yX⟩ : L.Domain) x yes sat)
        · exact (no ⟨y, yX, yes⟩).elim
      · rcases sat with sat | ⟨_, eq'⟩
        · exact (absent ⟨x.val, x.property, sat⟩).elim
        · exact eq.trans eq'.symm
    exact ⟨q, hq, same ▸ row⟩
  · rintro ⟨q, hq, row⟩
    exact skolem.value_l (kp_pair_l (ZF.modelsKP Z)) labelCode hq row

/-- 原选值合法性来自原规则。取得实际行后，直接构造精确有限列像及其 `γ` 编号。 -/
theoremₛ js_collapsing_compiled_original_rule_bounded_range_l
    {ω X T K Γ H Λ N c R p C S T₀ D₀ K₀ κ J γ θ A eA
      label n params ξ a output l F r : M.Domain} {k : Nat}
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
    (eAX : M.mem eA X) (Aindex : Sc_index_d γ A eA)
    (labelT : M.mem label T₀) (labelCode : (kp_pair_l (ZF.modelsKP Z)).Codes label a output)
    (φ : Formula 1 (k + 1)) (closed : φ.FreeClosed)
    (v : Fin k → M.Domain) (vω : ∀ j, M.mem (v j) ω)
    (vN : ∀ j, M.mem (v j) N) (fresh : ∀ j, v j ≠ output)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (compiled : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r (Fin.cases output v) φ)
    (functional : ∀ (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) k)
      (y z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain),
      Formula.satisfies (η.push y) φ → Formula.satisfies (η.push z) φ → y = z)
    (nω : M.mem n ω) (paramsBound : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) params n θ)
    (paramsH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) params n H)
    (ξX : M.mem ξ X) (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X p a output params ξ) :
    ∃ q B e f μ, (kp_pair_l (ZF.modelsKP Z)).Codes q label params ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q ξ K₀ ∧
      M.mem B N ∧ M.mem e X ∧ Sc_index_d γ B e ∧
      (∀ x, M.mem x B ↔ ∃ s u, M.mem s A ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u label s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) u x K₀) ∧
      M.mem ξ B ∧ M.mem f N ∧ M.mem f H ∧ Fn0_d γ B f ∧ Fn0_d γ X f ∧
      (∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f) ∧
      M.mem μ γ ∧ M.mem μ H ∧ M.mem μ N ∧ Rd_entry_d μ ξ f ∧
      (∀ i, Rd_entry_d i ξ f → μ = i ∨ M.mem μ i) ∧ M.mem ξ N := by
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ N := by
    rintro x ⟨m, s, t, q, mω, sf, tT, hq, edge⟩
    exact fine.2.2.1 x ⟨m, s, t, q, mω, sf, labels t tT, hq, rows q x edge⟩
  have pN := skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega model.1 reduct
  obtain_dep ⟨ψ, ρ, ρN, native⟩ := js_collapsing_compiled_original_rule_formula_l Z
    src.transitive model skolem fine.2.1 pN labelT labelCode φ closed v vω vN fresh program compiled functional
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  have θX := src.transitive θ (fine.2.1 θ θN)
  have finite (s : M.Domain) (sA : M.mem s A) :
      ∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m X := by
    obtain_dep ⟨m, mω, sf⟩ := (Aseq s).mp sA
    exact ⟨m, mω, sf.mono_target_l (kp_pair_l (ZF.modelsKP Z)) θX⟩
  have read (s x : L.Domain) (sA : M.mem s.val A) :
      ψ.denote ρ s x ↔ ∃ q, (kp_pair_l (ZF.modelsKP Z)).Codes q label s.val ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q x.val K₀ :=
    (native s x (finite s.val sA)).2
  have paramsA := (Aseq params).mpr ⟨n, nω, paramsBound⟩
  let s : L.Domain := ⟨params, src.transitive A (fine.2.1 A AN) params paramsA⟩
  let x : L.Domain := ⟨ξ, ξX⟩
  have sat := (native s x (finite params paramsA)).1 witness
  obtain_dep ⟨q, hq, row⟩ := (read s x paramsA).mp sat
  obtain_dep ⟨B, e, f, μ, image⟩ := js_collapsing_bounded_skolem_row_range_l Z src largest
    model skolem labels rows hull fine ΛΓ trace θN AN Aseq eAX Aindex labelT nω paramsBound paramsH
    hq row ψ ρ ρN read
  exact ⟨q, B, e, f, μ, hq, row, image⟩

private theoremₛ compiledNumeral_mem
    {ω X c R N R' d a p : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R N R') (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (pN : M.mem p N) (aX : M.mem a X) {m : Nat} (ha : Num_d m a) :
    M.mem a N := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') sub.target.2.1
  let ψ : UnarySchema 0 := { code := closedₛ num0_m m .newest }
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨p, sub.subset p pN⟩⟩
  let η : Env P 0 := ⟨Fin.elim0, fun _ => ⟨p, pN⟩⟩
  have read (x : L.Domain) : ψ.denote ρ x ↔ Num_d m x.val :=
    (UnarySchema.read_open _ _ ρ x).trans
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr (num0_delta_l m ..) (ρ.push x)).trans
        (num0_sat_l Z.1 m ..))
  obtain_dep ⟨x, hx⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z hω sub elem ψ ρ η (fun j => Fin.elim0 j)
    ⟨⟨a, aX⟩, (read _).mpr ha⟩
  have hxNum := (read ⟨x.val, sub.subset x.val x.property⟩).mp hx
  exact (num_unique_l Z.1 hxNum ha) ▸ x.property

section FunctionalTerm

variable (V : M.Models ZFC)

/-- 已有函数性原项中无固定依赖坐标的一族。原公式的单实参函数性适用于
有界列空间中的每一列，实际指定输入的见证由原矩阵的总性和编译读法取得。 -/
theoremₛ js_collapsing_compiled_single_input_term_bounded_range_l
    {ω X T K Γ H Λ N c R p C S T₀ D₀ K₀ κ J γ θ A eA term d input : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ u v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) u v K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) u v K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (fine : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Λ N) (ΛΓ : M.MemberSubset Λ Γ)
    (trace : ∀ i, M.mem i γ → M.mem i H → M.mem i N)
    (θN : M.mem θ N) (AN : M.mem A N) (Aseq : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω θ A)
    (eAX : M.mem eA X) (Aindex : Sc_index_d γ A eA)
    (matrix : Js_gap_functional_term_matrix_d V ω c X R T₀ term d model.1)
    (arityZero : matrix.arity = 0) (inputX : M.mem input X)
    (paramsBound : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (matrix.graph input) matrix.length θ)
    (paramsH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (matrix.graph input) matrix.length H) :
    ∃ ξ q B e f μ, (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q term (matrix.graph input) ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q ξ K₀ ∧
      M.mem B N ∧ M.mem e X ∧ Sc_index_d γ B e ∧
      (∀ x, M.mem x B ↔ ∃ s u, M.mem s A ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes u term s ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) u x K₀) ∧
      M.mem ξ B ∧ M.mem f N ∧ M.mem f H ∧ Fn0_d γ B f ∧ Fn0_d γ X f ∧
      (∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f) ∧
      M.mem μ γ ∧ M.mem μ H ∧ M.mem μ N ∧ Rd_entry_d μ ξ f ∧
      (∀ i, Rd_entry_d i ξ f → μ = i ∨ M.mem μ i) ∧ M.mem ξ N := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ N := by
    rintro x ⟨m, s, t, q, mω, sf, tT, hq, row⟩
    exact fine.2.2.1 x ⟨m, s, t, q, mω, sf, labels t tT, hq, rows q x row⟩
  have pN := skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega model.1 reduct
  obtain_dep ⟨c', R', sub, elem⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega model.1 skolem.codes
    fine.2.1 pN (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) fine.2.1 reduct)
  have zeroNum : Num_d 0 matrix.zero := matrix.zeroEmpty
  have zeroω := num_mem_l (ZFC.models_zf_l V).1 src.omega zeroNum
  have zeroX := src.transitive ω src.omega_mem matrix.zero zeroω
  have zeroN := compiledNumeral_mem (ZFC.models_zf_l V) src.omega src.transitive model sub elem pN zeroX zeroNum
  let v : Fin (matrix.arity + 1) → M.Domain := Fin.cases matrix.zero matrix.shifted
  have vω (j : Fin (matrix.arity + 1)) : M.mem (v j) ω := by
    refine Fin.cases ?_ (fun i => (Fin.cast arityZero i).elim0) j
    exact zeroω
  have vN (j : Fin (matrix.arity + 1)) : M.mem (v j) N := by
    refine Fin.cases ?_ (fun i => (Fin.cast arityZero i).elim0) j
    exact zeroN
  have fresh (j : Fin (matrix.arity + 1)) : v j ≠ matrix.outputIndex := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact matrix.zeroFresh
    · exact matrix.paramFresh i
  have read (η : Env L (matrix.arity + 1)) (y : L.Domain) :
      Formula.satisfies (η.push y) matrix.formula ↔
        Formula.satisfies (js_gap_term_source_env V model.1 matrix.q matrix.hq
          (η.bound 0).val y.val (η.bound 0).property y.property) matrix.formula := by
    apply Formula.closed_env_l matrix.formula matrix.closed
    apply funext
    refine Fin.cases (Subtype.ext rfl) (fun j => ?_)
    refine Fin.cases (Subtype.ext rfl) (fun i => ?_) j
    exact (Fin.cast arityZero i).elim0
  have functional (η : Env L (matrix.arity + 1)) (y z : L.Domain)
      (hy : Formula.satisfies (η.push y) matrix.formula)
      (hz : Formula.satisfies (η.push z) matrix.formula) : y = z :=
    Subtype.ext (matrix.unique (η.bound 0).val y.val z.val (η.bound 0).property y.property z.property
      ((read η y).mp hy) ((read η z).mp hz))
  obtain_dep ⟨l, F, r, program, compiled⟩ := matrix.compiled
  obtain_dep ⟨ξ, ξX, sat⟩ := matrix.total input inputX
  have witness := (js_gap_functional_term_source_read_l V src.omega model.1 skolem matrix inputX ξX).mpr sat
  obtain_dep ⟨q, B, e, f, μ, result⟩ := js_collapsing_compiled_original_rule_bounded_range_l (ZFC.models_zf_l V)
    src largest model skolem labels rows hull fine ΛΓ trace θN AN Aseq eAX Aindex
    matrix.termMem matrix.label matrix.formula matrix.closed v vω vN fresh program compiled functional
    matrix.lengthω paramsBound paramsH ξX witness
  exact ⟨ξ, q, B, e, f, μ, result⟩

end FunctionalTerm

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
