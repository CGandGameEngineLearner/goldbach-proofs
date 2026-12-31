import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullCofinalSeedEnumeration

/-!
# 坍缩 weasel 的内部可定义解码图驻留

本文把 Jensen–Steel 引理 4.31 的非序数分支拆成一个可复用的内部反射步骤：
若小型内部模型中的某个真正一元公式，用已经属于厚壳交的原参数单值地定义
一个对象，那么该对象属于每一个目标厚壳。这里的“单值”在小型内部模型中
陈述，反射也使用同一个原公式和同一组参数，不把对象已属于交作为输入。

随后给出实际解码图公式：它是原编码图的逆图，并且在原载体的每个元素上
全满。公式的关系部分使用 `kpair0_m`，边使用 `rd_entry0_m`；它只以原编码图
为参数，不把整个载体或目标厚壳当作公式参数。最后把生产出的 `dec ∈ Q`
接入第 101 轮的编码读回。

本文不构造覆盖整个目标载体的规范 Jensen 编码。下游仍以实际全局 `enc`、
`dec`、编码双射、解码双射和互逆关系为输入；新增证明只生产解码图的原参数
定义性到厚壳交的驻留。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

/-- 真正单值的内部一元公式所定义的对象属于原厚壳交。

`η` 是小型内部模型 `smdl_structure_l` 的环境，`paramMem` 只断言这组原参数
已经属于交。对任意目标厚壳，先由真实 Skolem 闭包取得内部初等子结构，再把
同一公式的存在见证反射进壳；初等性把反射见证的公式真值送回源模型，源模型
中的单值性因此识别该见证就是原对象。 -/
theoremₛ js_thick_def_mem_of_internal_unique_l
    {ω X T K U c R p C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    {n : Nat} (φ : UnarySchema n)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1) n)
    (paramMem : ∀ i, Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U (η.bound i).val)
    (x : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1).Domain)
    (truth : φ.denote η x)
    (unique : ∀ y, φ.denote η y → y = x) :
    Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x.val := by
  refine ⟨x.property, ?_⟩
  intro A AU H hull
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ H := by
    rintro y ⟨m, s, t, a, hm, hs, ht, ha, ay⟩
    exact hull.2.2.1 y ⟨m, s, t, a, hm, hs, labels t ht, ha, rows a y ay⟩
  obtain_dep ⟨d, S, sub, elem⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reduct)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1 reduct)
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := S) sub.target.2.1
  obtain_dep ⟨q, qH⟩ := sub.target.2.1
  let ρ : Env N n :=
    ⟨fun i => ⟨(η.bound i).val, (paramMem i).2 A AU H hull⟩, fun _ => ⟨q, qH⟩⟩
  have hρη : ∀ i, (η.bound i).val = (ρ.bound i).val := fun _ => rfl
  obtain_dep ⟨v, hv⟩ :=
    selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem φ η ρ hρη ⟨x, truth⟩
  have eq : (⟨v.val, sub.subset v.val v.property⟩ :
      (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1).Domain) = x := unique _ hv
  exact congrArg Subtype.val eq ▸ v.property

/-- 原编码图的实际逆图且全满的一元内部公式。

关系部分用输出自身中的有界 Kuratowski 见证；互逆部分和全满部分使用原
`rd_entry0_m`。唯一参数是原编码图，故无需把载体 `X` 或目标壳 `H` 放进参数环境。 -/
private noncomputable def js_thick_inverse_total_schema : UnarySchema 1 where
  code := closedₛ (.conj
    (Formula.forallMem .newest (.existsE (.existsE
      (kpair0_m (.bound 2) (.bound 1) .newest))))
    (.conj
      (.forallE (.forallE (.iff
        (rd_entry0_m (.bound 1) .newest (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 3)))))
      (.forallE (.existsE
        (rd_entry0_m .newest (.bound 1) (.bound 2))))))

/-- 在传递载体的小型内部模型中读取上述实际公式。 -/
private theoremₛ js_thick_inverse_total_read_l
    {c X R enc g : M.Domain}
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (trX : M.TransitiveSet X)
    (encX : M.mem enc X) (gX : M.mem g X) :
    let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1
    let η : Env L 1 := ⟨fun _ => ⟨enc, encX⟩, fun _ => ⟨enc, encX⟩⟩
    js_thick_inverse_total_schema.denote η ⟨g, gX⟩ ↔
      (∀ p : L.Domain, L.mem p ⟨g, gX⟩ →
        ∃ a b : L.Domain, KPair_d M p.val a.val b.val) ∧
      (∀ a b : L.Domain, Rd_entry_d a.val b.val g ↔ Rd_entry_d b.val a.val enc) ∧
      ∀ b : L.Domain, ∃ a : L.Domain, Rd_entry_d a.val b.val g := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1
  let η : Env L 1 := ⟨fun _ => ⟨enc, encX⟩, fun _ => ⟨enc, encX⟩⟩
  change js_thick_inverse_total_schema.denote η ⟨g, gX⟩ ↔
      (∀ p : L.Domain, L.mem p ⟨g, gX⟩ →
        ∃ a b : L.Domain, KPair_d M p.val a.val b.val) ∧
      (∀ a b : L.Domain, Rd_entry_d a.val b.val g ↔ Rd_entry_d b.val a.val enc) ∧
      ∀ b : L.Domain, ∃ a : L.Domain, Rd_entry_d a.val b.val g
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model.1 model.2 a b
  have entry {d : Nat} (env : Env L d) (a b f : Term d) :
      Formula.satisfies env (rd_entry0_m a b f) ↔
        Rd_entry_d (a.eval env).val (b.eval env).val (f.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model trX (rd_entry0_delta_l a b f) env).trans
        (rd_entry0_sat_l (ZFC.models_zf_l V).1 ..)
  have code {d : Nat} (env : Env L d) (p a b : Term d) :
      Formula.satisfies env (kpair0_m p a b) ↔
        KPair_d M (p.eval env).val (a.eval env).val (b.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model trX (kpair0_delta_l p a b) env).trans
        (kpair0_sat_l (ZFC.models_zf_l V).1 (image_env_l (N := M) Subtype.val env) p a b)
  apply (UnarySchema.read_open _ _ η ⟨g, gX⟩).trans
  simp only [schema_eval,
    Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff, code, entry, mem]
  simp only [Env.push, Definitional.Term.eval, Definitional.Term.newest, η, fin_cases]
  constructor
  · rintro ⟨relation, inverse, onto⟩
    exact ⟨fun point hp => relation point ((mem point ⟨g, gX⟩).mp hp), inverse, onto⟩
  · rintro ⟨relation, inverse, onto⟩
    exact ⟨fun point hp => relation point ((mem point ⟨g, gX⟩).mpr hp), inverse, onto⟩

/-- 若原编码图已属于交，则真正由逆图且全满公式定义的解码图也属于交。

`decX` 只记录解码图属于原载体；`decode` 与 `inverse` 是实际全局关系证书。
本定理不要求 `dec ∈ Q`，也不要求任何目标壳已经含有 `dec`。 -/
theoremₛ js_thick_collapsing_decoder_mem_def_l
    {ω Ω X T K U c R p C S T₀ D₀ K₀ κ J enc dec : M.Domain}
    (hω : M.IsOmega ω)
    (height : Ra_height_d Ω X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (encMem : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U enc)
    (decX : M.mem dec X)
    (decode : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) dec Ω X)
    (inverse : ∀ a α, Rd_entry_d a α enc ↔ Rd_entry_d α a dec) :
    Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U dec := by
  have ΩX : M.MemberSubset Ω X := fun a ha => ((height a).mp ha).1
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1
  let η : Env L 1 := ⟨fun _ => ⟨enc, encMem.1⟩, fun _ => ⟨enc, encMem.1⟩⟩
  have read := js_thick_inverse_total_read_l V model src.transitive encMem.1 decX
  have truth : js_thick_inverse_total_schema.denote η ⟨dec, decX⟩ := by
    apply read.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hpM : M.mem p.val dec :=
        (smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model.1 model.2 p ⟨dec, decX⟩).mp hp
      obtain_dep ⟨a, b, hcode⟩ := decode.1.1.1.1 p.val hpM
      have hpair : Rd_entry_d a b dec := ⟨p.val, hcode, hpM⟩
      have haΩ : M.mem a Ω := decode.1.1.input_mem_of_pairMember hpair
      have hbX : M.mem b X := decode.1.1.output_mem_of_pairMember hpair
      exact ⟨⟨a, ΩX a haΩ⟩, ⟨b, hbX⟩, hcode⟩
    · intro a b
      exact (inverse b.val a.val).symm
    · intro b
      obtain_dep ⟨a, haΩ, hab⟩ := decode.2 b.val b.property
      exact ⟨⟨a, ΩX a haΩ⟩, hab⟩
  have decSpec := read.mp truth
  have unique : ∀ y : L.Domain,
      js_thick_inverse_total_schema.denote η y → y = ⟨dec, decX⟩ := by
    intro y hy
    apply Subtype.ext
    have ySpec :=
      (js_thick_inverse_total_read_l V model src.transitive encMem.1 y.property).mp hy
    apply V.1.eq_of_same_members y.val dec
    intro p
    constructor
    · intro hp
      let point : L.Domain := ⟨p, src.transitive y.val y.property p hp⟩
      obtain_dep ⟨a, b, hcode⟩ := ySpec.1 point
        ((smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model.1 model.2 point y).mpr hp)
      have hyEntry : Rd_entry_d a.val b.val y.val := ⟨p, hcode, hp⟩
      have hEnc := (ySpec.2.1 a b).mp hyEntry
      have decEntry : Rd_entry_d a.val b.val dec := (decSpec.2.1 a b).mpr hEnc
      obtain_dep ⟨p', hp'Code, hp'⟩ := decEntry
      have same : p = p' := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique hcode hp'Code
      exact same.symm ▸ hp'
    · intro hp
      let point : L.Domain := ⟨p, src.transitive dec decX p hp⟩
      obtain_dep ⟨a, b, hcode⟩ := decSpec.1 point
        ((smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model.1 model.2 point ⟨dec, decX⟩).mpr hp)
      have decEntry : Rd_entry_d a.val b.val dec := ⟨p, hcode, hp⟩
      have hEnc := (decSpec.2.1 a b).mp decEntry
      have yEntry : Rd_entry_d a.val b.val y.val := (ySpec.2.1 a b).mpr hEnc
      obtain_dep ⟨p', hp'Code, hp'⟩ := yEntry
      have same : p = p' := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique hcode hp'Code
      exact same.symm ▸ hp'
  have paramMem : ∀ i : Fin 1,
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U (η.bound i).val :=
    Fin.cases encMem (fun i => Fin.elim0 i)
  exact js_thick_def_mem_of_internal_unique_l V hω model skolem labels rows
    js_thick_inverse_total_schema η paramMem ⟨dec, decX⟩ truth unique

/-- 第 101 轮编码读回的可定义解码图消费者。

与 `js_thick_collapsing_encoded_readback_l` 相比，本定理不再输入 `decQ`。
它只输入原编码图属于交、解码图属于原载体，以及实际编码／解码双射和互逆
关系；`decQ` 由上面的真实内部公式反射生产。 -/
theoremₛ js_thick_collapsing_encoded_readback_of_decoder_def_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H A H' enc dec ξ : M.Domain)
    (spec : ∀ B, M.mem B U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed B)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (AU : M.mem A U)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H')
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (ordinalTrace : ∀ a, M.mem a Ω → M.mem a H)
    (encMem : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U enc)
    (decX : M.mem dec X)
    (code : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) enc X Ω)
    (decode : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) dec Ω X)
    (inverse : ∀ a α, Rd_entry_d a α enc ↔ Rd_entry_d α a dec)
    (ξH : M.mem ξ H) :
    ∃ θ f μ α, M.mem θ A ∧ M.mem θ H' ∧ M.mem θ Ω ∧ M.IsOrdinal θ ∧
      M.mem α θ ∧ M.MemberSubset γ θ ∧
      M.mem f H' ∧ M.mem f H ∧ Fn0_d γ X f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f γ θ ∧
      M.mem μ H' ∧ M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ α f ∧
      M.mem α H' ∧ M.mem dec H' ∧ Rd_entry_d α ξ dec ∧ M.mem ξ H' := by
  have decQ : M.mem dec Q := (definition dec).mpr
    (js_thick_collapsing_decoder_mem_def_l V hω height src model skolem labels rows
      encMem decX decode inverse)
  exact js_thick_collapsing_encoded_readback_l V hω regularΩ regularτ ωΩ τΩ height top
    src largest model graph skolem labels rows U Q Γ H A H' enc dec ξ spec definition hull
    strong AU hull' trace ordinalTrace decQ code decode inverse ξH

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
