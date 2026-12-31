import YesMetaZFC.Model.SetTheory.Source.Cantor
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullInternalEnumeration

/-! # 坍缩 weasel 的有界枚举
由最大基数给出的实际编号构造从 γ 到源内序数 θ 的双射。用目标厚壳中
的界 θ 得到该壳内的枚举，再沿共同序数迹搬运实际原像。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

/-- 目标厚壳中的共同上界可以高于最大基数。选择实际枚举，反射给定
序数的原像，并用共同序数迹把该原像送到目标壳。 -/
theoremₛ js_thick_collapsing_canonical_enumeration_l
    {ω Ω X T K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (height : Ra_height_d Ω X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H A H' θ ξ : M.Domain)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (AU : M.mem A U) (AΓ : M.MemberSubset A Γ)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H')
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (θH' : M.mem θ H') (oθ : M.IsOrdinal θ)
    (γθ : M.MemberSubset γ θ) (ξH : M.mem ξ H) (ξθ : M.mem ξ θ) :
    ∃ f μ, M.mem f H' ∧ M.mem f H ∧ Fn0_d γ X f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f γ θ ∧
      M.mem μ H' ∧ M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f ∧
      (∀ ν, M.mem ν γ → Rd_entry_d ν ξ f → μ = ν ∨ M.mem μ ν) ∧
      M.mem ξ H' := by
  have γX : M.MemberSubset γ X := src.transitive γ largest.2.1
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have HsubH' : M.MemberSubset H' H :=
    hull'.2.2.2 H (fun x hx => hull.1 x (AΓ x hx)) hull.2.2.1
  have reductH : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨dH, SH, subH, elemH⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reductH)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1 reductH)
  have γH : M.mem γ H := by
    let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) subH.source.2.1
    let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := SH) subH.target.2.1
    obtain_dep ⟨q, qH⟩ := subH.target.2.1
    let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨γ, largest.2.1⟩⟩
    let η : Env N 0 := ⟨Fin.elim0, fun _ => ⟨q, qH⟩⟩
    let φ : UnarySchema 0 := {
      code := closedₛ .conj (KP.ord0_m .newest)
        (.conj (Formula.forallMem .newest (.forallE (.neg (sh_bijection_m .newest (.bound 1) (.bound 2)))))
          (.forallE (.imp (KP.ord0_m .newest)
            (.existsE (sc_index_m (.bound 2) (.bound 1) .newest))))) }
    have ord {n} (env : Env L n) (a : Term n) :
        Formula.satisfies env (KP.ord0_m a) ↔ M.IsOrdinal (a.eval env).val := by
      simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
        (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (KP.ord0_delta_l a) env).trans (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
    have bij {n} (env : Env L n) (f a b : Term n) :
        Formula.satisfies env (sh_bijection_m f a b) ↔
          M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (f.eval env).val (a.eval env).val (b.eval env).val := by
      simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
        (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (sh_bijection_delta_l f a b) env).trans
          (sh_bijection_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
    have index {n} (env : Env L n) (b a f : Term n) :
        Formula.satisfies env (sc_index_m b a f) ↔ Sc_index_d (b.eval env).val (a.eval env).val (f.eval env).val := by
      simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
        (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive (sc_index_delta_l b a f) env).trans
          (sc_index_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..)
    have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
      smem_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model.1 model.2 a b
    have read (b : L.Domain) : φ.denote ρ b ↔ Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X b.val := by
      apply (UnarySchema.read_open _ _ ρ b).trans
      simp only [Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
        Formula.satisfies_neg_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff, ord, bij, index,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, mem]
      change (M.IsOrdinal b.val ∧
        (∀ a : L.Domain, M.mem a.val b.val → ∀ f : L.Domain,
          ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f.val a.val b.val) ∧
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
    obtain_dep ⟨b, hb⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) src.omega subH elemH φ ρ η (fun i => Fin.elim0 i)
      ⟨⟨γ, largest.2.1⟩, (read _).mpr largest⟩
    have other := (read ⟨b.val, subH.subset b.val b.property⟩).mp hb
    exact (largest.unique_l (ZFC.models_zf_l V) src other).symm ▸ b.property
  have γQ : M.mem γ Q := (trace γ γΩ).mp γH
  have γH' : M.mem γ H' := ((definition γ).mp γQ).2 A AU H' hull'
  have reductH' : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T₀ K₀ H' := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull'.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨dH', SH', subH', elemH'⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 skolem.codes hull'.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 reductH')
      (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull'.2.1 reductH')
  have reflect {H₀ S d : M.Domain}
      (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c d X R H₀ S) (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d)
      {n : Nat} (φ : Delta0UnarySchema n)
      (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := S) sub.target.2.1) n)
      {x : M.Domain} (xX : M.mem x X)
      (truth : φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) x) :
      ∃ y, M.mem y H₀ ∧
        φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) y := by
    let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) sub.source.2.1
    let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := S) sub.target.2.1
    let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
    let η := image_env_l lift ρ
    have read (v : L.Domain) : φ.toUnarySchema.denote η v ↔
        φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
      apply (UnarySchema.denote_iff _ η v).trans
      apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
      exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model src.transitive φ.delta0 (η.push v)).trans
        (Formula.closed_env_l _ φ.toUnarySchema.code.closed
          (funext (Fin.cases rfl (fun _ => rfl))))
    obtain_dep ⟨v, hv⟩ :=
      selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω sub elem φ.toUnarySchema η ρ (fun _ => rfl)
        ⟨⟨x, xX⟩, (read _).mpr truth⟩
    exact ⟨v.val, v.property, (read _).mp hv⟩
  have θX : M.mem θ X := hull'.2.1 θ θH'
  obtain_dep ⟨raw, rawX, idx⟩ := largest.2.2.2 θ θX oθ
  obtain_dep ⟨forward, forwardX, forwardInj⟩ :=
    Sc_index_d.restrict_l (ZFC.models_zf_l V) src.omega src.transitive model src.theory θX largest.2.1 rawX idx
  obtain_dep ⟨back, backX, backFn, backRows⟩ :=
    sc_identity_l (ZFC.models_zf_l V) src.omega src.transitive model src.theory largest.2.1
  have backInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) back γ θ := by
    refine ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (backFn.mono_target_l γθ), ?_⟩
    intro i j x hix hjx
    exact ((backRows i x).mp hix).2.trans ((backRows j x).mp hjx).2.symm
  obtain_dep ⟨base, baseX, baseBij⟩ :=
    sc_cantor_bernstein_l (ZFC.models_zf_l V) src.omega src.transitive model src.theory
      largest.2.1 θX backX forwardX backInj forwardInj
  let enumφ : Delta0UnarySchema 2 := {
    code := closedₛ (sh_bijection_m .newest (.bound 1) (.bound 2))
    delta0 := deltaₛ sh_bijection_delta_l .. }
  let ρH' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := SH') subH'.target.2.1) 2 :=
    ⟨Fin.cases ⟨γ, γH'⟩ (fun _ => ⟨θ, θH'⟩), fun _ => ⟨θ, θH'⟩⟩
  have readH' (g : M.Domain) : enumφ.toUnarySchema.denote
      (image_env_l (N := M) Subtype.val ρH') g ↔ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g γ θ := by
    apply (UnarySchema.read_open _ _ _ g).trans
    exact sh_bijection_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) ..
  obtain_dep ⟨f, fH', hf⟩ := reflect subH' elemH' enumφ ρH' baseX ((readH' base).mpr baseBij)
  have fBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f γ θ := (readH' f).mp hf
  have fH : M.mem f H := HsubH' f fH'
  obtain_dep ⟨μ₀, μ₀γ, hμ₀ξ⟩ := fBij.2 ξ ξθ
  obtainₛ candidates, hCandidates := ⟪ν ∈ γ | rd_entry0_sat_l(ν, ξ, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have μ₀c : M.mem μ₀ candidates := (hCandidates μ₀).mpr ⟨μ₀γ, hμ₀ξ⟩
  obtain_dep ⟨μ, μc, least⟩ :=
    largest.1.least_eq_l (ZFC.models_zf_l V).1 (fun ν hν => ((hCandidates ν).mp hν).1) ⟨μ₀, μ₀c⟩
  obtain ⟨μγ, hμξ⟩ := (hCandidates μ).mp μc
  have minimal : ∀ ν, M.mem ν γ → Rd_entry_d ν ξ f → μ = ν ∨ M.mem μ ν := by
    intro ν νγ hν
    exact least ν ((hCandidates ν).mpr ⟨νγ, hν⟩)
  have noEarlier : ∀ ν, M.mem ν μ → ¬ Rd_entry_d ν ξ f := by
    intro ν νμ hν
    have νγ : M.mem ν γ := largest.1.transitive μ μγ ν νμ
    rcases minimal ν νγ hν with eq | hμν
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ (eq.symm ▸ νμ)
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ
        ((largest.1.mem μγ).transitive ν νμ μ hμν)
  let preφ : Delta0UnarySchema 2 := {
    code := closedₛ (.conj (rd_entry0_m .newest (.bound 1) (.bound 2))
      (Formula.forallMem .newest
        (.neg (rd_entry0_m .newest (.bound 2) (.bound 3)))))
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..)
      (.forallMem _ (.neg (rd_entry0_delta_l ..))) }
  let ρμ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := SH) subH.target.2.1) 2 :=
    ⟨Fin.cases ⟨ξ, ξH⟩ (fun _ => ⟨f, fH⟩), fun _ => ⟨f, fH⟩⟩
  have readμ (x : M.Domain) : preφ.toUnarySchema.denote
      (image_env_l (N := M) Subtype.val ρμ) x ↔
        Rd_entry_d x ξ f ∧ ∀ ν, M.mem ν x → ¬ Rd_entry_d ν ξ f := by
    apply (UnarySchema.read_open _ _ _ x).trans
    simp only [schema_eval, Formula.satisfies_conj_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
  obtain_dep ⟨μH, hμH, μTruth⟩ := reflect subH elemH preφ ρμ (γX μ μγ)
    ((readμ μ).mpr ⟨hμξ, noEarlier⟩)
  have μRead := (readμ μH).mp μTruth
  have μHγ : M.mem μH γ := fBij.1.1.input_mem_of_pairMember μRead.1
  have μeq : μ = μH := by
    rcases minimal μH μHγ μRead.1 with h | h
    · exact h
    · exact (μRead.2 μ h hμξ).elim
  have μHmem : M.mem μ H := μeq.symm ▸ hμH
  have μΩ : M.mem μ Ω := regularΩ.isCardinal.1.transitive γ γΩ μ μγ
  have μQ : M.mem μ Q := (trace μ μΩ).mp μHmem
  have μH' : M.mem μ H' := ((definition μ).mp μQ).2 A AU H' hull'
  have fFn : Fn0_d γ θ f := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fBij.1.1
  have fFnX : Fn0_d γ X f := fFn.mono_target_l (src.transitive θ θX)
  have ξX : M.mem ξ X := src.transitive θ θX ξ ξθ
  have ξH' : M.mem ξ H' :=
    js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
      fH' μH' ξX hμξ (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fFn).1.2 μ y z hy hz)
  exact ⟨f, μ, fH', fH, fFnX, fBij, μH', μHmem, μγ, hμξ, minimal, ξH'⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
