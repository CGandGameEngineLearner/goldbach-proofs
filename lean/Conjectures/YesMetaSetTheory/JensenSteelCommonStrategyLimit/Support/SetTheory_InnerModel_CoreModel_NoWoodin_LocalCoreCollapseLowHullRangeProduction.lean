import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullFullCapture


/-! # 坍缩 weasel 厚壳中的实际有限列满射

用原 weasel 的最大基数编号、原载体的有限列运算以及同一张 Skolem 图，
在较小厚壳中取得以最大基数为定义域的满射。原壳反射该满射的唯一最小原像，
再经最大基数以下的共同迹把它送回较小壳。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_collapsing_low_hull_elementary_l
    {ω X T K c R p C S T₀ D₀ K₀ H : M.Domain}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K)
    (inside : M.MemberSubset H X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K H) :
    ∃ d V, Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H V ∧ Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d := by
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact closed x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  exact selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z hω model.1 skolem.codes inside
    (skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z hω model.1 reduct) (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) inside reduct)

/-- 原最大基数的无参数定义沿原隶属初等子结构反射。 -/
private theoremₛ js_collapsing_low_hull_largest_cardinal_mem_l
    {ω κ J X R c H S d γ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H S) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d) :
    M.mem γ H := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1
  obtain_dep ⟨p, pH⟩ := sub.target.2.1
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨γ, largest.2.1⟩⟩
  let η : Env N 0 := ⟨Fin.elim0, fun _ => ⟨p, pH⟩⟩
  let φ : UnarySchema 0 := {
    code := closedₛ .conj (KP.ord0_m .newest)
      (.conj (Formula.forallMem .newest (.forallE (.neg (sh_bijection_m .newest (.bound 1) (.bound 2)))))
        (.forallE (.imp (KP.ord0_m .newest)
          (.existsE (sc_index_m (.bound 2) (.bound 1) .newest))))) }
  have ord {n} (env : Env L n) (a : Term n) :
      Formula.satisfies env (KP.ord0_m a) ↔ M.IsOrdinal (a.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (KP.ord0_delta_l a) env).trans (KP.ord0_sat_l (ZF.modelsKP Z) ..)
  have bij {n} (env : Env L n) (f a b : Term n) :
      Formula.satisfies env (sh_bijection_m f a b) ↔
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) (f.eval env).val (a.eval env).val (b.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (sh_bijection_delta_l f a b) env).trans
        (sh_bijection_sat_l (ZF.modelsKP Z) ..)
  have index {n} (env : Env L n) (b a f : Term n) :
      Formula.satisfies env (sc_index_m b a f) ↔ Sc_index_d (b.eval env).val (a.eval env).val (f.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (sc_index_delta_l b a f) env).trans
        (sc_index_sat_l (ZF.modelsKP Z) ..)
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 a b
  have read (b : L.Domain) : φ.denote ρ b ↔ Js_phalanx_largest_cardinal_d Z X b.val := by
    apply (UnarySchema.read_open _ _ ρ b).trans
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff, ord, bij, index,
      Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
      Term.eval_bound_two_push, mem]
    change (M.IsOrdinal b.val ∧
      (∀ a : L.Domain, M.mem a.val b.val → ∀ f : L.Domain,
        ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val a.val b.val) ∧
      (∀ a : L.Domain, M.IsOrdinal a.val → ∃ f : L.Domain, Sc_index_d b.val a.val f.val)) ↔ _
    constructor
    · rintro ⟨ordinal, noBijection, bounds⟩
      refine ⟨ordinal, b.property, ?_, ?_⟩
      · intro a f ab fX
        exact noBijection ⟨a, src.transitive b.val b.property a ab⟩ ab ⟨f, fX⟩
      · intro a aX oa
        obtain_dep ⟨f, hf⟩ := bounds ⟨a, aX⟩ oa
        exact ⟨f.val, f.property, hf⟩
    · intro largest'
      refine ⟨largest'.1, fun a ab f => largest'.2.2.1 a.val f.val ab f.property, ?_⟩
      intro a oa
      obtain_dep ⟨f, fX, hf⟩ := largest'.2.2.2 a.val a.property oa
      exact ⟨⟨f, fX⟩, hf⟩
  obtain_dep ⟨b, hb⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega sub elem φ ρ η (fun i => Fin.elim0 i)
    ⟨⟨γ, largest.2.1⟩, (read _).mpr largest⟩
  have other := (read ⟨b.val, sub.subset b.val b.property⟩).mp hb
  exact (largest.unique_l Z src other).symm ▸ b.property

/-- 用全初等性把有界原公式的见证送回实际壳，返回大模型所见的原真值。 -/
private theoremₛ js_collapsing_low_hull_delta_witness_l
    {ω X R c H S d : M.Domain} (hω : M.IsOmega ω)
    (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H S) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d) {n : Nat}
    (φ : Delta0UnarySchema n) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1) n)
    {x : M.Domain} (xX : M.mem x X)
    (truth : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) x) :
    ∃ y, M.mem y H ∧ φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) y := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have read (v : L.Domain) : φ.toUnarySchema.denote η v ↔
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
    apply (UnarySchema.denote_iff _ η v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr φ.delta0 (η.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨v, hv⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z hω sub elem φ.toUnarySchema η ρ (fun _ => rfl)
    ⟨⟨x, xX⟩, (read _).mpr truth⟩
  exact ⟨v.val, v.property, (read _).mp hv⟩

/-- 将原载体中一个非空集合的实际内部编号反向完成为满射。编号中缺失的
坐标取同一个默认值，已有坐标取编号唯一指定的值。 -/
private theoremₛ js_collapsing_low_hull_source_surjection_l
    {ω X c R γ B e defaultValue : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (γX : M.mem γ X) (BX : M.mem B X) (eX : M.mem e X)
    (defaultMem : M.mem defaultValue B) (index : Sc_index_d γ B e) :
    ∃ f, M.mem f X ∧ Fn0_d γ B f ∧
      ∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f := by
  let φ : BinarySchema 3 := {
    code := closedₛ .disj (rd_entry0_m .newest (.bound 1) (.bound 3))
      (.conj (.neg (Formula.existsMem (.bound 2)
        (rd_entry0_m .newest (.bound 2) (.bound 4))))
        (Formula.extensionalEq .newest (.bound 4))) }
  let ρ : Env M 3 :=
    ⟨Fin.cases B (Fin.cases e (fun _ => defaultValue)), fun _ => defaultValue⟩
  have read (i x : M.Domain) : φ.denote ρ i x ↔
      Rd_entry_d x i e ∨
        (¬ (∃ y, M.mem y B ∧ Rd_entry_d y i e)) ∧ x = defaultValue := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1, rd_entry0_sat_l Z.1]
    rfl
  have total (i : M.Domain) (_ : M.mem i γ) :
      ∃ x, M.mem x B ∧ φ.denote ρ i x := by
    classical
    by_cases h : ∃ x, M.mem x B ∧ Rd_entry_d x i e
    · obtain_dep ⟨x, xB, hxi⟩ := h
      exact ⟨x, xB, (read i x).mpr (Or.inl hxi)⟩
    · exact ⟨defaultValue, defaultMem, (read i defaultValue).mpr (Or.inr ⟨h, rfl⟩)⟩
  obtain_dep ⟨f, fX, fn, select⟩ := sc_uniform_source_l Z hω trX model theory φ
    (by
      simp only [schema_read, φ]
      exact .disj (rd_entry0_delta_l ..)
        (.conj (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.atom ..)))
    ρ (Fin.cases BX (Fin.cases eX (fun _ => trX B BX defaultValue defaultMem))) γX BX total
  refine ⟨f, fX, fn, ?_⟩
  intro x xB
  obtain_dep ⟨i, iγ, hxi⟩ := index.total x xB
  obtain_dep ⟨y, yB, hiy⟩ := fn.2.1 i iγ
  rcases (read i y).mp (select i y hiy) with hyi | ⟨absent, _⟩
  · exact ⟨i, iγ, index.injective y yB x xB i iγ hyi hxi ▸ hiy⟩
  · exact (absent ⟨x, xB, hxi⟩).elim

/-- 从较小壳中的原集合与原载体中的编号生产原文所用的实际满射行。
在较大壳中反射同一个满射的最小原像，经由共同低迹读回较小壳。 -/
theoremₛ js_collapsing_low_hull_range_of_index_l
    {ω X T K Γ H Λ H' c R p C S T₀ D₀ K₀ κ J γ B e ξ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ q v, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q v K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) q v K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K Γ H)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K Λ H') (ΛΓ : M.MemberSubset Λ Γ)
    (trace : ∀ i, M.mem i γ → M.mem i H → M.mem i H')
    (BH' : M.mem B H') (eX : M.mem e X) (index : Sc_index_d γ B e)
    (ξH : M.mem ξ H) (ξB : M.mem ξ B) :
    ∃ f μ, M.mem f H' ∧ M.mem f H ∧ Fn0_d γ B f ∧ Fn0_d γ X f ∧
      (∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f) ∧
      M.mem μ γ ∧ M.mem μ H ∧ M.mem μ H' ∧ Rd_entry_d μ ξ f ∧
      (∀ i, Rd_entry_d i ξ f → μ = i ∨ M.mem μ i) ∧ M.mem ξ H' := by
  have fineCoarse : M.MemberSubset H' H :=
    hull'.2.2.2 H (fun x hx => hull.1 x (ΛΓ x hx)) hull.2.2.1
  have BX := hull'.2.1 B BH'
  obtain_dep ⟨raw, rawX, rawFn, rawOnto⟩ :=
    js_collapsing_low_hull_source_surjection_l Z src.omega src.transitive model
      src.theory largest.2.1 BX eX ξB index
  obtain_dep ⟨d', R', sub', elem'⟩ :=
    js_collapsing_low_hull_elementary_l Z src.omega model skolem labels rows hull'.2.1 hull'.2.2.1
  have γH' := js_collapsing_low_hull_largest_cardinal_mem_l Z src model largest sub' elem'
  let enumφ : Delta0UnarySchema 2 := {
    code := closedₛ (.conj (fn0_m (.bound 1) (.bound 2) .newest)
      (Formula.forallMem (.bound 2)
        (Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)))))
    delta0 := deltaₛ .conj (fn0_delta_l ..)
      (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) }
  let ρ' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') sub'.target.2.1) 2 :=
    ⟨Fin.cases ⟨γ, γH'⟩ (fun _ => ⟨B, BH'⟩), fun _ => ⟨B, BH'⟩⟩
  have readEnum (f : M.Domain) :
      enumφ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ') f ↔
        Fn0_d γ B f ∧ ∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f := by
    apply (UnarySchema.read_open _ _ _ f).trans
    simp only [schema_eval, Formula.satisfies_conj_iff, fn0_sat_l Z.1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  obtain_dep ⟨f, fH', enumTruth⟩ := js_collapsing_low_hull_delta_witness_l Z src.omega
    src.transitive model sub' elem' enumφ ρ' rawX ((readEnum raw).mpr ⟨rawFn, rawOnto⟩)
  obtain ⟨fn, onto⟩ := (readEnum f).mp enumTruth
  have fH : M.mem f H := fineCoarse f fH'
  have γH : M.mem γ H := fineCoarse γ γH'
  obtain_dep ⟨first, firstγ, firstRow⟩ := onto ξ ξB
  obtainₛ preimages, readPreimages := ⟪i ∈ γ | rd_entry0_sat_l(i, ξ, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨μ, μPre, least⟩ := largest.1.least_eq_l Z.1
    (fun i hi => ((readPreimages i).mp hi).1)
    ⟨first, (readPreimages first).mpr ⟨firstγ, firstRow⟩⟩
  obtain ⟨μγ, μRow⟩ := (readPreimages μ).mp μPre
  have minimal (i : M.Domain) (edge : Rd_entry_d i ξ f) : μ = i ∨ M.mem μ i :=
    least i ((readPreimages i).mpr ⟨(fn.bound_l edge).1, edge⟩)
  have noEarlier (i : M.Domain) (iμ : M.mem i μ) (edge : Rd_entry_d i ξ f) : False := by
    rcases minimal i edge with eq | μi
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) μ (eq.symm ▸ iμ)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) μ ((largest.1.mem μγ).transitive i iμ μ μi)
  obtain_dep ⟨d, R₀, sub, elem⟩ :=
    js_collapsing_low_hull_elementary_l Z src.omega model skolem labels rows hull.2.1 hull.2.2.1
  let preφ : Delta0UnarySchema 3 := {
    code := closedₛ (.conj (.mem .newest (.bound 1))
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 3))
        (Formula.forallMem .newest (.neg (rd_entry0_m .newest (.bound 3) (.bound 4))))))
    delta0 := deltaₛ .conj (.mem _ _)
      (.conj (rd_entry0_delta_l ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))) }
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) sub.target.2.1) 3 :=
    ⟨Fin.cases ⟨γ, γH⟩ (Fin.cases ⟨ξ, ξH⟩ (fun _ => ⟨f, fH⟩)), fun _ => ⟨f, fH⟩⟩
  have readPre (x : M.Domain) :
      preφ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) x ↔
        M.mem x γ ∧ Rd_entry_d x ξ f ∧ ∀ i, M.mem i x → ¬ Rd_entry_d i ξ f := by
    apply (UnarySchema.read_open _ _ _ x).trans
    simp only [schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨i, iH, iTruth⟩ := js_collapsing_low_hull_delta_witness_l Z src.omega
    src.transitive model sub elem preφ ρ (src.transitive γ largest.2.1 μ μγ)
      ((readPre μ).mpr ⟨μγ, μRow, noEarlier⟩)
  obtain ⟨_, iRow, iLeast⟩ := (readPre i).mp iTruth
  have eq : μ = i := (minimal i iRow).elim id (fun μi => (iLeast μ μi μRow).elim)
  have μH : M.mem μ H := eq.symm ▸ iH
  have μH' : M.mem μ H' := trace μ μγ μH
  have ξH' := js_thick_hull_relation_mem_l Z src.omega src.transitive model
    skolem labels rows hull' fH' μH' (hull.2.1 ξ ξH) μRow
    (fun y z hy hz => (fn0_function_l (ZF.modelsKP Z) fn).1.2 μ y z hy hz)
  exact ⟨f, μ, fH', fH, fn, fn.mono_target_l (src.transitive B BX), onto,
    μγ, μH, μH', μRow, minimal, ξH'⟩

/-- 用同一实际源的完整初等性取出 `θ^{<ω}`。源内有限图闭包保证读回
包含背景模型中的全部内部有限列。 -/
private theoremₛ js_collapsing_low_hull_finite_space_l
    {ω X c R H R' d κ J θ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R H R') (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (θH : M.mem θ H) :
    ∃ B, M.mem B H ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ B := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') sub.target.2.1
  let ωφ : Delta0UnarySchema 0 := {
    code := closedₛ omega0_m .newest
    delta0 := deltaₛ omega0_delta_l .. }
  let emptyEnv : Env N 0 := ⟨Fin.elim0, fun _ => ⟨θ, θH⟩⟩
  have readOmega (x : M.Domain) :
      ωφ.toUnarySchema.denote (image_env_l (N := M) Subtype.val emptyEnv) x ↔ x = ω := by
    apply (UnarySchema.read_open _ _ _ x).trans
    exact (omega0_sat_l Z.1 ..).trans (omega0_iff_l (ZF.models_kpi_l Z) src.omega)
  obtain_dep ⟨w, wH, wTruth⟩ := js_collapsing_low_hull_delta_witness_l Z src.omega
    src.transitive model sub elem ωφ emptyEnv src.omega_mem ((readOmega ω).mpr rfl)
  have ωH : M.mem ω H := (readOmega w).mp wTruth ▸ wH
  have θX := sub.subset θ θH
  let φ : UnarySchema 2 := { code := closedₛ sc_fseq0_m (.bound 1) (.bound 2) .newest }
  let ρ : Env N 2 :=
    ⟨Fin.cases ⟨ω, ωH⟩ (fun _ => ⟨θ, θH⟩), fun _ => ⟨θ, θH⟩⟩
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 a b
  have fn {n : Nat} (env : Env L n) (a b f : Term n) :
      Formula.satisfies env (fn0_m a b f) ↔
        Fn0_d (a.eval env).val (b.eval env).val (f.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model src.transitive (fn0_delta_l a b f) env).trans
        (fn0_sat_l Z.1 ..)
  let algebra := src.algebra_l (ZF.modelsKP Z)
  have read (B : L.Domain) : φ.denote η B ↔ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ B.val := by
    apply (UnarySchema.read_open _ _ η B).trans
    simp only [sc_fseq0_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff, fn, mem,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    change (∀ f : L.Domain, M.mem f.val B.val ↔
      ∃ n : L.Domain, M.mem n.val ω ∧ Fn0_d n.val θ f.val) ↔ _
    constructor
    · intro spec f
      constructor
      · intro fB
        obtain_dep ⟨n, nω, code⟩ :=
          (spec ⟨f, src.transitive B.val B.property f fB⟩).mp fB
        exact ⟨n.val, nω, fn0_function_l (ZF.modelsKP Z) code⟩
      · rintro ⟨n, nω, fFn⟩
        have code := fn0_of_function_l (ZF.modelsKP Z) fFn
        have fX := sc_finite_function_l (ZF.modelsKP Z) src.omega src.transitive algebra.pair
          algebra.union src.omega_mem (src.transitive θ θX) nω code
        exact (spec ⟨f, fX⟩).mpr
          ⟨⟨n, src.transitive ω src.omega_mem n nω⟩, nω, code⟩
    · intro spec f
      exact (spec f.val).trans
        ⟨fun ⟨n, nω, code⟩ =>
          ⟨⟨n, src.transitive ω src.omega_mem n nω⟩, nω, fn0_of_function_l (ZF.modelsKP Z) code⟩,
         fun ⟨n, nω, code⟩ => ⟨n.val, nω, fn0_function_l (ZF.modelsKP Z) code⟩⟩
  obtain_dep ⟨B, BX, spec⟩ := (src.sequences_l (ZF.modelsKP Z)).1 θ θX
  obtain_dep ⟨D, truth⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega sub elem φ η ρ
    (fun _ => rfl) ⟨⟨B, BX⟩, (read _).mpr spec⟩
  exact ⟨D.val, D.property, (read _).mp truth⟩

/-- 以较小壳中的原序数为字母表。实际有限列空间和满射都是输出，
编号来自同一个最大基数的源内编号。 -/
theoremₛ js_collapsing_low_hull_finite_range_l
    {ω X T K Γ H Λ H' c R p C S T₀ D₀ K₀ κ J γ θ n ξ : M.Domain}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ q v, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q v K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) q v K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K Γ H)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K Λ H') (ΛΓ : M.MemberSubset Λ Γ)
    (trace : ∀ i, M.mem i γ → M.mem i H → M.mem i H')
    (θH' : M.mem θ H') (oθ : M.IsOrdinal θ) (nω : M.mem n ω)
    (ξH : M.mem ξ H) (ξFn : Fn0_d n θ ξ) :
    ∃ B f μ, M.mem B H' ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ B ∧ M.mem ξ B ∧
      M.mem f H' ∧ M.mem f H ∧ Fn0_d γ B f ∧ Fn0_d γ X f ∧
      (∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f) ∧
      M.mem μ γ ∧ M.mem μ H ∧ M.mem μ H' ∧ Rd_entry_d μ ξ f ∧
      (∀ i, Rd_entry_d i ξ f → μ = i ∨ M.mem μ i) ∧ M.mem ξ H' := by
  have ωBelow : M.MemberSubset ω γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (src.omega.isOrdinal (ZF.modelsKP Z)) largest.1 with eq | ωγ | γω
    · exact fun i hi => eq ▸ hi
    · exact largest.1.transitive ω ωγ
    · obtain_dep ⟨g, _, idx⟩ :=
        largest.2.2.2 ω src.omega_mem (src.omega.isOrdinal (ZF.modelsKP Z))
      exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega)
        γω (idx.bound_l (ZF.modelsKP Z))).elim
  obtain_dep ⟨d, R', sub, elem⟩ :=
    js_collapsing_low_hull_elementary_l Z src.omega model skolem labels rows hull'.2.1 hull'.2.2.1
  obtain_dep ⟨B, BH', BSpec⟩ :=
    js_collapsing_low_hull_finite_space_l Z src model sub elem θH'
  have θX := hull'.2.1 θ θH'
  obtain_dep ⟨g, gX, θIndex⟩ := largest.2.2.2 θ θX oθ
  obtain_dep ⟨e, eX, BIndex⟩ := (src.sequences_l (ZF.modelsKP Z)).2 θ B γ g θX (hull'.2.1 B BH')
    largest.2.1 gX BSpec ωBelow θIndex
  have ξB : M.mem ξ B := (BSpec ξ).mpr ⟨n, nω, fn0_function_l (ZF.modelsKP Z) ξFn⟩
  obtain_dep ⟨f, μ, fH', fH, fn, fnX, onto, μγ, μH, μH', edge, least, ξH'⟩ :=
    js_collapsing_low_hull_range_of_index_l Z src largest model skolem labels rows
      hull hull' ΛΓ trace BH' eX BIndex ξH ξB
  exact ⟨B, f, μ, BH', BSpec, ξB, fH', fH, fn, fnX, onto, μγ, μH, μH', edge, least, ξH'⟩

section ThickFilter

variable (V : M.Models ZFC)

/-- 对任意目标厚集产生有限序数列分支的 `indexCover`。共同细壳的强厚
种子给出字母表上界，有限列的值域有界性只使用原高度的正则性。 -/
theoremₛ js_collapsing_low_hull_finite_index_cover_l
    {ω Ω τ X allowed T D K U Γ H A c R p C S T₀ D₀ K₀ κ J γ n ξ : M.Domain}
    (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ q v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q v K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q v K)
    (spec : ∀ E, M.mem E U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed E)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (trace : ∀ i, M.mem i γ → M.mem i H → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U i)
    (AU : M.mem A U) (nω : M.mem n ω) (ξH : M.mem ξ H) (ξFn : Fn0_d n Ω ξ) :
    ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧ Fn0_d γ X f ∧
      ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f := by
  have ΩX : M.MemberSubset Ω X := fun i hi => ((height i).mp hi).1
  have ΓU : M.mem Γ U :=
    (spec Γ).mpr ⟨fun i hi => ΩX i (strong.1.1 i hi), Γ, strong, fun _ h => h⟩
  obtain_dep ⟨F, specF, filter, _, _⟩ :=
    js_thick_filter_exists_l V src.omega regularΩ regularτ ωΩ τΩ (fun _ h => h) ΩX top
  have eq := V.1.eq_of_same_members F U (fun E => (specF E).trans (spec E).symm)
  subst F
  obtain_dep ⟨E, EU, EΓ, EA⟩ := filter.2.2.2 Γ A ΓU AU
  obtain_dep ⟨_, Λ, Λstrong, ΛE⟩ := (spec E).mp EU
  have ΛX : M.MemberSubset Λ X := fun i hi => ΩX i (Λstrong.1.1 i hi)
  have ΛU : M.mem Λ U := (spec Λ).mpr ⟨ΛX, Λ, Λstrong, fun _ h => h⟩
  obtain_dep ⟨_, _, N, _, _, _, _, _, fine⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega (T := T) graph ΛX
  have ξFunction := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) ξFn
  obtainₛ Cξ, range := ⟪ranₛ(ξ)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via ξFunction
  have nΩ := regularΩ.isCardinal.1.transitive ω ωΩ n nω
  obtain_dep ⟨b, bΩ, bound⟩ :=
    (regularΩ.range_bounded_of_domain_mem (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) nΩ ξFunction range).exists_bound
  obtain_dep ⟨θ, θΛ, bθ⟩ := Λstrong.1.2.1 b bΩ
  have oθ := regularΩ.isCardinal.1.mem (Λstrong.1.1 θ θΛ)
  have ξBound : Fn0_d n θ ξ := ξFn.retarget_l (fun i x edge => by
    rcases bound x ((range x).mpr ⟨i, edge⟩) with same | xb
    · exact same.symm ▸ bθ
    · exact oθ.transitive b bθ x xb)
  obtain_dep ⟨_, f, μ, _, _, _, fN, _, _, fn, _, μγ, μH, _, edge, _, _⟩ :=
    js_collapsing_low_hull_finite_range_l (ZFC.models_zf_l V) src largest model skolem labels rows hull fine
      (fun i hi => EΓ i (ΛE i hi)) (fun i hi iH => (trace i hi iH).2 Λ ΛU N fine)
      (fine.1 θ θΛ) oθ nω ξH ξBound
  obtain_dep ⟨_, _, H', _, _, _, _, _, hull'⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega (T := T) graph ((spec A).mp AU).1
  have fineToTarget : M.MemberSubset N H' :=
    fine.2.2.2 H' (fun i hi => hull'.1 i (EA i (ΛE i hi))) hull'.2.2.1
  exact ⟨H', f, hull', fineToTarget f fN, fn, μ, μH, μγ, edge⟩

/-- 直接消费实际 `indexCover`，把原壳中的有限序数列读入同一个
`Def^W` 交。仅在最大基数以下输入共同低迹。 -/
theoremₛ js_collapsing_low_hull_finite_def_l
    {ω Ω τ X allowed T D K U Γ H c R p C S T₀ D₀ K₀ κ J γ n ξ : M.Domain}
    (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ q v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q v K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q v K)
    (spec : ∀ E, M.mem E U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed E)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (trace : ∀ i, M.mem i γ → M.mem i H → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U i)
    (nω : M.mem n ω) (ξH : M.mem ξ H) (ξFn : Fn0_d n Ω ξ) :
    Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U ξ := by
  have ξX : M.mem ξ X := hull.2.1 ξ ξH
  refine ⟨ξX, ?_⟩
  intro A AU H' hull'
  obtain_dep ⟨N, f, fine, fN, fn, μ, μH, μγ, edge⟩ :=
    js_collapsing_low_hull_finite_index_cover_l V regularΩ regularτ ωΩ τΩ height top
      src largest model graph skolem labels rows spec strong hull trace AU nω ξH ξFn
  have eq : N = H' := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 fine hull'
  have fH' : M.mem f H' := eq ▸ fN
  have μH' : M.mem μ H' := (trace μ μγ μH).2 A AU H' hull'
  exact js_thick_hull_relation_mem_l (ZFC.models_zf_l V) src.omega src.transitive model skolem labels rows hull'
    fH' μH' ξX edge (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fn).1.2 μ y z hy hz)

end ThickFilter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
