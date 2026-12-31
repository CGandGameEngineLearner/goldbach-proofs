import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseLowHullRangeProduction
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax


/-! # 坍缩 weasel 中固定 Skolem 行的有限列像

在共同细壳的有界有限列空间上，源内小定义域统一化取得固定原行的实际图。
精确值域沿原隶属结构的全初等性回到细壳，源内编号则由参数列的编号传给值域。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 把固定原二元公式编译到小定义域统一化所需的两个不同更新位置。 -/
private theoremₛ js_collapsing_uniform_native_row_l
    {ω X c R A γ a : M.Domain} (hω : M.IsOmega ω) (tr : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (collection : Sc_collection_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (AX : M.mem A X) (γX : M.mem γ X) (aX : M.mem a X)
    (index : Sc_index_d γ A a) {m : Nat} (φ : BinarySchema m)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) m)
    (total : ∀ s : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
      M.mem s.val A → ∃ x, φ.denote ρ s x) :
    ∃ F C, M.mem F X ∧ M.mem C X ∧ Fn0_d A C F ∧
      ∀ s x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
        Rd_entry_d s.val x.val F → φ.denote ρ s x := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨_, n, P, r, v, program, num, eval⟩ :=
    source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hω φ.code.erase φ.code.closed
  have inj : Function.Injective v := fun i j eq =>
    Fin.ext (num_injective_l (ZF.modelsKP Z) (num i) (eq.symm ▸ num j))
  have vn k := num_mem_l Z.1 hω (num k)
  have distinct : v 1 ≠ v 0 := fun eq => Fin.succ_ne_zero (0 : Fin (m + 1)) (inj eq)
  let point : L.Domain := ⟨A, AX⟩
  let η := (ρ.push point).push point
  obtain_dep ⟨g, gE, entry⟩ := senv_params_l (kp_pair_l (ZF.modelsKP Z)) Z space model.1.2.1 v
    (fun k => (η.bound k).val) inj vn (fun k => (η.bound k).property)
  have read (s x : L.Domain) :
      Sbin_d (kp_pair_l (ZF.modelsKP Z)) X R E P n r (v 1) (v 0) g s.val x.val ↔ φ.denote ρ s x := by
    obtain_dep ⟨h, u₀, hFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((space g).mp gE) (vn 1) s.property
    obtain_dep ⟨j, u₁, jFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hFn (vn 0) x.property
    apply (sbin_value_l (kp_pair_l (ZF.modelsKP Z)) Z.1 u₀ u₁).trans
    apply Iff.trans _ (BinarySchema.denote_iff φ ρ s x).symm
    apply eval X R model.1.2.1 E space j ((space j).mpr jFn) ((ρ.push s).push x)
    intro k
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun t => ?_) l) k
    · exact (u₁.2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact (u₁.2 _ _).mpr (Or.inr ⟨distinct, (u₀.2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact (u₁.2 _ _).mpr (Or.inr ⟨fun eq => Fin.succ_ne_zero _ (inj eq),
        (u₀.2 _ _).mpr (Or.inr ⟨fun eq => Fin.succ_ne_zero _ (Fin.succ_inj.mp (inj eq)),
          entry t.succ.succ⟩)⟩)
  have uniform := (sc_collection_mem_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) tr model).mp collection A AX
    ⟨γ, a, γX, aX, index⟩
  have totalCode : Scollect_d (kp_pair_l (ZF.modelsKP Z)) X R E P n r (v 1) (v 0) g A X := by
    intro s hs
    let s₀ : L.Domain := ⟨s, tr A AX s hs⟩
    obtain_dep ⟨x, hx⟩ := total s₀ hs
    exact ⟨x.val, x.property, (read s₀ x).mpr hx⟩
  obtain_dep ⟨F, C, FX, CX, fn, select⟩ := (sc_uniform_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 tr model AX).mp uniform
    E P n r (v 1) (v 0) g A space program.2.1 program.2.2 (vn 1) (vn 0) distinct gE AX
    (fun _ h => h) totalCode
  exact ⟨F, C, FX, CX, fn, fun s x edge => (read s x).mp (select s.val x.val edge)⟩

/-- 原公式的精确像由同一个源解释，因此初等性取得细壳中的同一集合。 -/
private theoremₛ js_collapsing_native_image_mem_l
    {ω X c R N S d A B : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d X R N S) (elem : Selem_d (kp_pair_l (ZF.modelsKP Z)) ω c d)
    (AN : M.mem A N) (BX : M.mem B X)
    {m : Nat} (φ : BinarySchema m)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1) m)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1) m)
    (agree : ∀ k, (ρ.bound k).val = (η.bound k).val)
    (spec : ∀ x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).Domain,
      M.mem x.val B ↔ ∃ s : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1).Domain,
        M.mem s.val A ∧ φ.denote ρ s x) :
    M.mem B N := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1
  let A₀ : L.Domain := ⟨A, sub.subset A AN⟩
  let A₁ : P.Domain := ⟨A, AN⟩
  let shift : Fin (m + 2) → Fin (m + 1 + 1 + 1 + 1) :=
    Fin.cases 1 (Fin.cases 0 (fun j => j.succ.succ.succ.succ))
  let body : Formula 1 (m + 1 + 1) :=
    .forallE (.iff (.mem .newest (.bound 1))
      (Formula.existsMem (.bound 2) (φ.code.erase.rename shift)))
  have closed : body.FreeClosed :=
    ⟨⟨rfl, rfl⟩, (Formula.existsMem_freeClosed _ _).mpr
      ⟨rfl, (Definitional.Formula.freeClosed_rename shift φ.code.erase).mpr φ.code.closed⟩⟩
  let ψ : UnarySchema (m + 1) := { code := closedₛ[closed] body }
  have mem (x y : L.Domain) : L.mem x y ↔ M.mem x.val y.val :=
    smem_member_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 x y
  have read (U x s : L.Domain) :
      Formula.satisfies ((((ρ.push A₀).push U).push x).push s) (φ.code.erase.rename shift) ↔
        φ.denote ρ s x := by
    apply (Formula.satisfies_rename ..).trans
    apply Iff.trans _ (BinarySchema.denote_iff φ ρ s x).symm
    exact Formula.closed_env_l φ.code.erase φ.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  have readImage (U : L.Domain) : ψ.denote (ρ.push A₀) U ↔
      ∀ x : L.Domain, M.mem x.val U.val ↔
        ∃ s : L.Domain, M.mem s.val A ∧ φ.denote ρ s x := by
    apply (UnarySchema.read_open body closed (ρ.push A₀) U).trans
    apply (Formula.satisfies_forall_iff ..).trans
    refine forall_congr' fun x => ?_
    apply (Formula.satisfies_iff_iff ..).trans
    refine iff_congr ((Formula.satisfies_mem_iff ..).trans (mem x U)) ?_
    apply (Formula.satisfies_existsMem_iff ..).trans
    exact exists_congr fun s => and_congr (mem s A₀) (read U x s)
  obtain_dep ⟨U, hU⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z hω sub elem ψ (ρ.push A₀) (η.push A₁)
    (Fin.cases rfl agree) ⟨⟨B, BX⟩, (readImage _).mpr spec⟩
  let U₀ : L.Domain := ⟨U.val, sub.subset U.val U.property⟩
  have eq : U.val = B := Z.1.eq_of_same_members U.val B (fun x => by
    constructor
    · intro hx
      let x₀ : L.Domain := ⟨x, tr U.val U₀.property x hx⟩
      exact (spec x₀).mpr (((readImage U₀).mp hU x₀).mp hx)
    · intro hx
      let x₀ : L.Domain := ⟨x, tr B BX x hx⟩
      exact ((readImage U₀).mp hU x₀).mpr ((spec x₀).mp hx))
  exact eq ▸ U.property

/-- 固定原 Skolem 行在 `θ^{<ω}` 上的精确像属于共同细壳，并有源内 `γ` 编号。
用该实际编号调用第 115 轮的回读定理处理原项值。 -/
theoremₛ js_collapsing_bounded_skolem_row_range_l
    {ω X T K Γ H Λ N c R p C S T₀ D₀ K₀ κ J γ θ A a
      label n params q ξ : M.Domain}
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
    (labelT : M.mem label T₀) (nω : M.mem n ω)
    (paramsBound : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) params n θ)
    (paramsH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) params n H)
    (code : (kp_pair_l (ZF.modelsKP Z)).Codes q label params) (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q ξ K₀)
    {m : Nat} (φ : BinarySchema m) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) m)
    (ρN : ∀ k, M.mem (ρ.bound k).val N)
    (read : ∀ s x : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain,
      M.mem s.val A → (φ.denote ρ s x ↔
        ∃ u, (kp_pair_l (ZF.modelsKP Z)).Codes u label s.val ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) u x.val K₀)) :
    ∃ B e f μ, M.mem B N ∧ M.mem e X ∧ Sc_index_d γ B e ∧
      (∀ x, M.mem x B ↔ ∃ s u, M.mem s A ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u label s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) u x K₀) ∧
      M.mem ξ B ∧ M.mem f N ∧ M.mem f H ∧ Fn0_d γ B f ∧ Fn0_d γ X f ∧
      (∀ x, M.mem x B → ∃ i, M.mem i γ ∧ Rd_entry_d i x f) ∧
      M.mem μ γ ∧ M.mem μ H ∧ M.mem μ N ∧ Rd_entry_d μ ξ f ∧
      (∀ i, Rd_entry_d i ξ f → μ = i ∨ M.mem μ i) ∧ M.mem ξ N := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  have AX : M.mem A X := fine.2.1 A AN
  have θX : M.MemberSubset θ X := src.transitive θ (fine.2.1 θ θN)
  have rowTotal (s : M.Domain) (hs : M.mem s A) :
      ∃ x, M.mem x X ∧ ∃ u, (kp_pair_l (ZF.modelsKP Z)).Codes u label s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) u x K₀ := by
    obtain_dep ⟨k, kω, sk⟩ := (Aseq s).mp hs
    have sS : M.mem s S := (skolem.params s).mpr ⟨k, kω, sk.mono_target_l (kp_pair_l (ZF.modelsKP Z)) θX⟩
    obtain_dep ⟨u, hu⟩ := (kp_pair_l (ZF.modelsKP Z)).total label s
    have uD : M.mem u D₀ := (skolem.domain u).mpr ⟨label, labelT, s, sS, hu⟩
    obtain_dep ⟨x, xX, hx⟩ := skolem.graph.2.2 u uD
    exact ⟨x, xX, u, hu, hx⟩
  have total (s : L.Domain) (hs : M.mem s.val A) : ∃ x, φ.denote ρ s x := by
    obtain_dep ⟨x, xX, u, hu, hx⟩ := rowTotal s.val hs
    exact ⟨⟨x, xX⟩, (read s ⟨x, xX⟩ hs).mpr ⟨u, hu, hx⟩⟩
  obtain_dep ⟨F, C', FX, CX, fn, select⟩ := js_collapsing_uniform_native_row_l Z src.omega
    src.transitive model src.collection AX largest.2.1 aX Aindex φ ρ total
  obtain_dep ⟨B, BX, bRange⟩ := sc_range_source_l Z src.omega src.transitive model src.theory FX
  have exactImage (x : L.Domain) : M.mem x.val B ↔
      ∃ s : L.Domain, M.mem s.val A ∧ φ.denote ρ s x := by
    constructor
    · intro hx
      obtain_dep ⟨s, hs⟩ := (bRange x.val).mp hx
      have sA := (fn.bound_l hs).1
      let s₀ : L.Domain := ⟨s, src.transitive A AX s sA⟩
      exact ⟨s₀, sA, select s₀ x hs⟩
    · rintro ⟨s, sA, sx⟩
      obtain_dep ⟨y, yC, sy⟩ := fn.2.1 s.val sA
      let y₀ : L.Domain := ⟨y, src.transitive C' CX y yC⟩
      obtain_dep ⟨u, hu, ux⟩ := (read s x sA).mp sx
      obtain_dep ⟨v, hv, vy⟩ := (read s y₀ sA).mp (select s y₀ sy)
      have same : v = u := (kp_pair_l (ZF.modelsKP Z)).unique hv hu
      have eq : y = x.val := skolem.graph.1.2 u y x.val (same ▸ vy) ux
      exact (bRange x.val).mpr ⟨s.val, eq ▸ sy⟩
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ N := by
    rintro x ⟨l, s, t, u, lω, sf, tT, hu, ux⟩
    exact fine.2.2.1 x ⟨l, s, t, u, lω, sf, labels t tT, hu, rows u x ux⟩
  obtain_dep ⟨d, R', sub, elem⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega model.1 skolem.codes
    fine.2.1 (skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega model.1 reduct)
    (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) fine.2.1 reduct)
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') sub.target.2.1) m :=
    ⟨fun k => ⟨(ρ.bound k).val, ρN k⟩, fun _ => ⟨A, AN⟩⟩
  have BN : M.mem B N := js_collapsing_native_image_mem_l Z src.omega src.transitive
    model sub elem AN BX φ ρ η (fun _ => rfl) exactImage
  have fnB : Fn0_d A B F := fn.retarget_l fun s x edge => (bRange x).mpr ⟨s, edge⟩
  have ontoB (x : M.Domain) (hx : M.mem x B) :
      ∃ s, M.mem s A ∧ Rd_entry_d s x F := by
    obtain_dep ⟨s, hs⟩ := (bRange x).mp hx
    exact ⟨s, (fn.bound_l hs).1, hs⟩
  obtain_dep ⟨e, eX, Bindex⟩ := sc_index_image_l Z src.omega src.transitive model src.theory
    AX BX FX largest.2.1 aX Aindex fnB ontoB
  have spec (x : M.Domain) : M.mem x B ↔
      ∃ s u, M.mem s A ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u label s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) u x K₀ := by
    constructor
    · intro hx
      let x₀ : L.Domain := ⟨x, src.transitive B BX x hx⟩
      obtain_dep ⟨s, sA, sx⟩ := (exactImage x₀).mp hx
      obtain_dep ⟨u, hu, ux⟩ := (read s x₀ sA).mp sx
      exact ⟨s.val, u, sA, hu, ux⟩
    · rintro ⟨s, u, sA, hu, ux⟩
      let x₀ : L.Domain := ⟨x, skolem.graph.output_mem_of_pairMember ux⟩
      let s₀ : L.Domain := ⟨s, src.transitive A AX s sA⟩
      exact (exactImage x₀).mpr ⟨s₀, sA, (read s₀ x₀ sA).mpr ⟨u, hu, ux⟩⟩
  have paramsA : M.mem params A := (Aseq params).mpr ⟨n, nω, paramsBound⟩
  have ξB : M.mem ξ B := (spec ξ).mpr ⟨params, q, paramsA, code, row⟩
  have ξH : M.mem ξ H := hull.2.2.1 ξ
    ⟨n, params, label, q, nω, paramsH, labels label labelT, code, rows q ξ row⟩
  obtain_dep ⟨f, μ, fN, fH, fB, fX, onto, μγ, μH, μN, edge, least, ξN⟩ :=
    js_collapsing_low_hull_range_of_index_l Z src largest model skolem labels rows
      hull fine ΛΓ trace BN eX Bindex ξH ξB
  exact ⟨B, e, f, μ, BN, eX, Bindex, spec, ξB, fN, fH, fB, fX, onto,
    μγ, μH, μN, edge, least, ξN⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
