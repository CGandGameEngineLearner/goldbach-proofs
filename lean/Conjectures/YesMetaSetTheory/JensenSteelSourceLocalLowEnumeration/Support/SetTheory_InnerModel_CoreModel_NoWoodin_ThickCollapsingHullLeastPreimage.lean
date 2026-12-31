import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullFullCapture

/-!
# 实际序数枚举的最小原像与厚壳捕获

在命名厚壳 `H` 中给定值、枚举函数和一个原像。先在序数 `γ` 上分离出全局
最小原像，再用有界 Δ₀ 公式和初等子结构反射证明该最小原像仍属于 `H`。
最后沿共同序数迹把最小原像送入目标厚壳，并用实际枚举函数捕获值。

本文不构造高于最大基数的公共规范枚举函数；该枚举函数及其函数形状是输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

/-- 实际序数枚举的最小原像留在原厚壳，并捕获目标厚壳中的值。

`A ⊆ Γ` 使目标壳 `H' = H(A)` 包含于 `H = H(Γ)`，从而实际枚举函数 `f` 也是
`H` 的参数。最小性公式只使用 `μ`、`ξ`、`f` 三个壳中参数，不把 `γ` 或 `H`
自身作为额外参数。共同迹仅用于把最小原像从 `H` 送到 `Def^W`，再送入 `H'`。
-/
theoremₛ js_thick_collapsing_actual_enumeration_least_preimage_capture_l
    {ω Ω X T K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (height : Ra_height_d Ω X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H A H' ξ f μ : M.Domain)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (AU : M.mem A U) (AΓ : M.MemberSubset A Γ)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H')
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (ξH : M.mem ξ H) (ξγ : M.mem ξ γ)
    (fH' : M.mem f H') (fFn : Fn0_d γ X f)
    (μH : M.mem μ H) (μγ : M.mem μ γ) (hμξ : Rd_entry_d μ ξ f) :
    ∃ μ', M.mem μ' H ∧ M.mem μ' γ ∧ Rd_entry_d μ' ξ f ∧
      (∀ ν, M.mem ν γ → Rd_entry_d ν ξ f → μ' = ν ∨ M.mem μ' ν) ∧
      M.mem ξ H' := by
  have HsubH' : M.MemberSubset H' H :=
    hull'.2.2.2 H (fun x hx => hull.1 x (AΓ x hx)) hull.2.2.1
  have fH : M.mem f H := HsubH' f fH'
  obtainₛ candidates, hCandidates := ⟪ν ∈ γ | rd_entry0_sat_l(ν, ξ, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have μc : M.mem μ candidates := (hCandidates μ).mpr ⟨μγ, hμξ⟩
  obtain_dep ⟨μ', μ'c, least⟩ :=
    largest.1.least_eq_l (ZFC.models_zf_l V).1 (fun ν hν => ((hCandidates ν).mp hν).1) ⟨μ, μc⟩
  obtain ⟨μ'γ, hμ'ξ⟩ := (hCandidates μ').mp μ'c
  have minimal : ∀ ν, M.mem ν γ → Rd_entry_d ν ξ f → μ' = ν ∨ M.mem μ' ν := by
    intro ν νγ hν
    exact least ν ((hCandidates ν).mpr ⟨νγ, hν⟩)
  have noEarlier : ∀ ν, M.mem ν μ' → ¬ Rd_entry_d ν ξ f := by
    intro ν νμ' hν
    have νγ : M.mem ν γ := largest.1.transitive μ' μ'γ ν νμ'
    rcases minimal ν νγ hν with eq | hμ'ν
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ' (eq.symm ▸ νμ')
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ'
        ((largest.1.mem μ'γ).transitive ν νμ' μ' hμ'ν)
  have leastFormula : (μ' = μ ∨ M.mem μ' μ) ∧ Rd_entry_d μ' ξ f ∧
      ∀ ν, M.mem ν μ' → ¬ Rd_entry_d ν ξ f :=
    ⟨minimal μ μγ hμξ, hμ'ξ, noEarlier⟩
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨d, S, sub, elem⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reduct)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1 reduct)
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := S) sub.target.2.1
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ (.conj
      (.disj (Formula.extensionalEq .newest (.bound 1)) (.mem .newest (.bound 1)))
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 3))
        (Formula.forallMem .newest
          (.neg (rd_entry0_m .newest (.bound 3) (.bound 4))))))
    delta0 := deltaₛ .conj (.disj (.atom _ _ _) (.mem ..))
      (.conj (rd_entry0_delta_l ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))) }
  let ρ : Env N 3 :=
    ⟨Fin.cases ⟨μ, μH⟩ (Fin.cases ⟨ξ, ξH⟩ (fun _ => ⟨f, fH⟩)),
      fun _ => ⟨f, fH⟩⟩
  have read (x : M.Domain) : φ.toUnarySchema.denote
      (image_env_l (N := M) Subtype.val ρ) x ↔
      (x = μ ∨ M.mem x μ) ∧ Rd_entry_d x ξ f ∧
        ∀ ν, M.mem ν x → ¬ Rd_entry_d ν ξ f := by
    apply (UnarySchema.read_open _ _ (image_env_l (N := M) Subtype.val ρ) x).trans
    simp only [schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq (ZFC.models_zf_l V).1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have readLift (v : L.Domain) : φ.toUnarySchema.denote η v ↔
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
    apply (UnarySchema.denote_iff _ η v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive φ.delta0 (η.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed
        (funext (Fin.cases rfl (fun _ => rfl))))
  have γX : M.MemberSubset γ X := src.transitive γ largest.2.1
  have μ'X : M.mem μ' X := γX μ' μ'γ
  obtain_dep ⟨v, hv⟩ :=
    selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem φ.toUnarySchema η ρ (fun _ => rfl)
      ⟨⟨μ', μ'X⟩, (readLift _).mpr ((read μ').mpr leastFormula)⟩
  have hvRead := (read v.val).mp ((readLift _).mp hv)
  have vγ : M.mem v.val γ := by
    rcases hvRead.1 with rfl | hvμ
    · exact μγ
    · exact largest.1.transitive μ μγ v.val hvμ
  have hvμ' : v.val = μ' := by
    rcases minimal v.val vγ hvRead.2.1 with h | h
    · exact h.symm
    · exact (hvRead.2.2 μ' h hμ'ξ).elim
  have μ'H : M.mem μ' H := hvμ' ▸ v.property
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have μ'Ω : M.mem μ' Ω := regularΩ.isCardinal.1.transitive γ γΩ μ' μ'γ
  have μ'Q : M.mem μ' Q := (trace μ' μ'Ω).mp μ'H
  have μ'H' : M.mem μ' H' := ((definition μ').mp μ'Q).2 A AU H' hull'
  have ξX : M.mem ξ X := src.transitive γ largest.2.1 ξ ξγ
  have ξH' : M.mem ξ H' :=
    js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
      fH' μ'H' ξX hμ'ξ
      (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fFn).1.2 μ' y z hy hz)
  exact ⟨μ', μ'H, μ'γ, hμ'ξ, minimal, ξH'⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
