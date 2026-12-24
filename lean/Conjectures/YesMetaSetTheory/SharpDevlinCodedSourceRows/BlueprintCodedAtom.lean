import YesMetaZFC.Model.SetTheory.EM.BlueprintAtoms

/-! # 原 EM 码在外延关系中的原子读回

保留原公式任务、共同有限支撑和代码 Δ。成员位读取集合编码的 R，
从而原候选无需先具有传递坍塌。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF)

section Source
variable {ω κ α B c X R C S T D K H J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
  (src : Smdl_d (kp_pair_l (ZF.modelsKP z)) c X R) (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.2.1))
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
  (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP z)) ω c X B B H J Δ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B B H)

include hw ord src ext weak BX HX cap bp ind in
private theoremₛ bl_coded_assigned_read_l (member : Bool) {s t : (Bp_term_m (kp_pair_l (ZF.modelsKP z)) ω B α T)}
    (e : (({x // M.mem x B} ⊕ {x // M.mem x α})) → M.Domain) (bc : ∀ a, e (.inl a) = a.val)
    (good : ∀ a, a ∈ s.ord_support ∨ a ∈ t.ord_support → M.mem (e (.inr a)) H)
    (inc : ∀ a b, (a ∈ s.ord_support ∨ a ∈ t.ord_support) → (b ∈ s.ord_support ∨ b ∈ t.ord_support) →
      M.mem a.val b.val → M.mem (e (.inr a)) (e (.inr b)))
    {x y} (sx : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP z)) s) x) (ty : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP z)) t) y)
    (b : List {a // M.mem a α}) (r : List {a // M.mem a B})
      (s₀ t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m (kp_pair_l (ZF.modelsKP z)) ω T))
      (order : b.Pairwise (fun x y => M.mem x.val y.val))
      (cover : ∀ x, x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support)
      (hs : wt_parameters_expand_l b r s₀ = s) (ht : wt_parameters_expand_l b r t₀ = t)
      {n p q L F h j : M.Domain} (v : Fin (b.length + r.length + 1) → M.Domain)
      (hN : Num_d b.length n) (rp : Wt_seq_d (kp_pair_l (ZF.modelsKP z)) (fun i => (r.get i).val) p)
      (hq : Sformula_d (kp_pair_l (ZF.modelsKP z)) ω q L F h) (hv : ∀ i, Num_d i.val (v i))
      (hc : Scompile_d (kp_pair_l (ZF.modelsKP z)) ω L F h v (bp_template_m (kp_pair_l (ZF.modelsKP z)) member s₀ t₀))
      (task : Mc_task_d (kp_pair_l (ZF.modelsKP z)) j q n p) (jJ : M.mem j J) :
      M.mem j Δ ↔ if member then M.PairMember (kp_pair_l (ZF.modelsKP z)) x y R else x = y := by
  let kp := ZF.modelsKP z
  let d := fun i : Fin b.length => e (.inr (b.get i))
  have hh i := good (b.get i) ((cover _).mp (List.get_mem b i))
  have lift i k (ik : i < k) : M.mem (d i) (d k) :=
    inc _ _ ((cover _).mp (List.get_mem b i)) ((cover _).mp (List.get_mem b k))
      ((List.pairwise_iff_getElem.mp order) i.val k.val i.isLt k.isLt ik)
  obtain_dep ⟨n',a,hn',sy,_,ai⟩ := wt_increasing_sequence_l (kp_pair_l (ZF.modelsKP z)) kp hw ord d (fun i => cap _ (hh i)) lift
  have eq := num_unique_l z.1 hN hn'
  subst n'
  obtain_dep ⟨m,hm⟩ := num_exists_l kp r.length
  have rB i := (r.get i).property
  have dX i := HX _ (hh i)
  have bf := bp.read_l (kp_pair_l (ZF.modelsKP z)) ind jJ task hq (num_mem_l z.1 hw hN) (num_mem_l z.1 hw hm)
    (fn0_of_function_l kp (rp.function_l (kp_pair_l (ZF.modelsKP z)) kp hm rB)) (fn0_of_function_l kp (sy.function_l (kp_pair_l (ZF.modelsKP z)) kp hN hh)) ai
  have truth := pr_compile_read_l (kp_pair_l (ZF.modelsKP z)) z hw src (bp_template_m (kp_pair_l (ZF.modelsKP z)) member s₀ t₀) v hq hv hc
    d (fun i => (r.get i).val) hN sy rp dX rB BX weak.point
  let ρ := pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.2.1 d (fun i => (r.get i).val) B dX
    (fun i => BX _ (rB i)) weak.point
  have coords : (fun i : Fin (b.length + r.length) =>
      (((.bound i.castSucc : Term (b.length + r.length + 1)).eval ρ)).val) = e ∘ wt_parameter_gen_l b r := by
    funext j
    change Pr_values_l d (fun i => (r.get i).val) B j.castSucc = _
    simp only [Pr_values_l,Fin.lastCases_castSucc]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left,wt_parameter_gen_l,Function.comp_apply,d]
    · simp only [Fin.addCases_right,wt_parameter_gen_l,Function.comp_apply,bc]
  have default : (.bound (Fin.last (b.length + r.length)) : Term (b.length + r.length + 1)).eval ρ =
      (⟨B,weak.point⟩ : (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.2.1).Domain) := by
    apply Subtype.ext
    change Pr_values_l d (fun i => (r.get i).val) B (Fin.last _) = _
    exact Fin.lastCases_last
  have val (t : (Bp_term_m (kp_pair_l (ZF.modelsKP z)) ω B α T)) (t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m (kp_pair_l (ZF.modelsKP z)) ω T))
      (eq : wt_parameters_expand_l b r t₀ = t) {x : M.Domain}
      (tx : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP z)) t) x) := by
    have tx' : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP z)) (wt_parameters_expand_l b r t₀)) x := eq.symm ▸ tx
    balance [Iff.mp, st_eval_rename_l, z.1, weak.graph.1]
  refine bf.trans (truth.trans ?_)
  cases member
  · exact st_term_eq_sat_l (kp_pair_l (ZF.modelsKP z)) z hw src ⟨B,weak.point⟩ weak ext s₀ t₀ ρ _ _ default
      (coords.symm ▸ val s s₀ hs sx) (coords.symm ▸ val t t₀ ht ty)
  · exact st_term_mem_sat_l (kp_pair_l (ZF.modelsKP z)) z hw src ⟨B,weak.point⟩ weak ext s₀ t₀ ρ _ _ default
      (coords.symm ▸ val s s₀ hs sx) (coords.symm ▸ val t t₀ ht ty)

include hw ord oa src ext weak BX HX cap family bp ind in
/-- 两项的原代码读回与实际等号或原关系边等价。 -/
theoremₛ bl_coded_assigned_l (member : Bool) (s t : (Bp_term_m (kp_pair_l (ZF.modelsKP z)) ω B α T))
    (e : (({x // M.mem x B} ⊕ {x // M.mem x α})) → M.Domain) (bc : ∀ a, e (.inl a) = a.val)
    (good : ∀ a, a ∈ s.ord_support ∨ a ∈ t.ord_support → M.mem (e (.inr a)) H)
    (inc : ∀ a b, (a ∈ s.ord_support ∨ a ∈ t.ord_support) → (b ∈ s.ord_support ∨ b ∈ t.ord_support) →
      M.mem a.val b.val → M.mem (e (.inr a)) (e (.inr b)))
    {x y} (sx : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP z)) s) x) (ty : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP z)) t) y) :
    Bp_atom_d (kp_pair_l (ZF.modelsKP z)) ω B α T Δ member s t ↔ if member then M.PairMember (kp_pair_l (ZF.modelsKP z)) x y R else x = y := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨b, r, s₀, t₀, order, cover, _, hs, ht, n, p, q, L, F, h, v, j, hN, rp, hq, hv, hc, task, hd⟩
    have indexed := ((bp j).mp hd).1
    exact (bl_coded_assigned_read_l z hw ord src ext weak BX HX cap bp ind member e bc good inc sx ty
      b r s₀ t₀ order cover hs ht v hN rp hq hv hc task indexed).mp hd
  · intro h
    obtain_dep ⟨b, r, order, cover, rs, s₀, t₀, hs, ht⟩ := wt_common_parameters_l z.1 oa s t
    obtain_dep ⟨n, hn⟩ := num_exists_l kp b.length
    obtain_dep ⟨m, hm⟩ := num_exists_l kp r.length
    obtain_dep ⟨p, rp⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP z)) kp (fun i => (r.get i).val)
    obtain_dep ⟨q, L, F, k, v, hq, hv, hc⟩ := source_compile_l (kp_pair_l (ZF.modelsKP z)) z hw (bp_template_m (kp_pair_l (ZF.modelsKP z)) member s₀ t₀)
      (bp_template_closed_l (kp_pair_l (ZF.modelsKP z)) member s₀ t₀)
    obtain_dep ⟨j, jJ, task, _⟩ := family.index_l z ((family.codes q).mpr ⟨L, F, k, hq⟩)
      (num_mem_l z.1 hw hn) ((family.params p).mpr ⟨m, num_mem_l z.1 hw hm,
        rp.function_l (kp_pair_l (ZF.modelsKP z)) kp hm (fun i => (r.get i).property)⟩)
    exact ⟨b, r, s₀, t₀, order, cover, rs, hs, ht, n, p, q, L, F, k, v, j, hn, rp, hq, hv, hc, task,
      (bl_coded_assigned_read_l z hw ord src ext weak BX HX cap bp ind member e bc good inc sx ty
        b r s₀ t₀ order cover hs ht v hn rp hq hv hc task jJ).mpr h⟩

end Source
end YesMetaZFC.SetTheory.Internal
