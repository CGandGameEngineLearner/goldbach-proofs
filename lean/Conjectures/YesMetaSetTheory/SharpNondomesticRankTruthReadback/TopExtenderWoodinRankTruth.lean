import Conjectures.YesMetaSetTheory.SharpNondomesticWoodinCutReadback.TopExtenderWoodinRankSyntax
import Conjectures.YesMetaSetTheory.SharpNondomesticRankTruthReadback.TopExtenderWoodinTruthTrace

/-! # 原阶段真值表在实际临界秩段中的读回 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_truth_prefix_subset_l {H P i : M.Domain} (hp : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) P H i) :
    M.MemberSubset P H := by
  intro p hpP
  obtain_dep ⟨a, b, code⟩ := hp.1 p hpP
  obtain_dep ⟨q, same, hqH⟩ := ((hp.2 a b).mp ⟨p, code, hpP⟩).2
  exact (((kp_pair_l (ZF.modelsKP Z))).unique code same).symm ▸ hqH

section

variable {X α V : M.Domain} (tx : M.TransitiveSet X)
  (cut : Nd_rank_cut_d X α V) (lim : M.IsLimitOrdinal α)
  (nx : Nonempty {x : M.Domain // M.mem x X}) (nv : Nonempty {x : M.Domain // M.mem x V})
  (px : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
  (pv : ∀ a b, M.mem a V → M.mem b V → ∃ p, M.mem p V ∧ Pair_d M p a b)

include lim in
/-- 原阶段的每一个真值行是原赋值空间的子集。用一个较早秩层统一收集
这些行，再把同一张递归表及其限制图读入截段。 -/
theoremₛ nd_cut_truth_table_l (A R F n : (rt_model_l V nv).Domain) (E H : (rt_model_l X nx).Domain)
    (eV : M.mem E.val V) (run : Seval_d (rt_pair_l tx nx Z.1 px) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) A) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) R) E
      (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) F) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) n) H) :
    ∃ hV : M.mem H.val V, Seval_d (rt_pair_l (cut.hierarchy.transitive_l tx cut.member) nv Z.1 pv) A R ⟨E.val, eV⟩ F n ⟨H.val, hV⟩ := by
  have ambient := nd_rt_truth_table_l (ZF.modelsKP Z) tx nx px (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) A) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) R) E
    (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) F) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) n) H run
  obtain_dep ⟨B, G, hB, _, cert⟩ := cut.hierarchy
  obtain_dep ⟨β, hβ, P, hP, hβP, eP⟩ := ((cert E.val E.property).2.2.2).mp eV
  obtain_dep ⟨γ, hγ, hβγ⟩ := lim.2.2 β hβ
  obtain_dep ⟨W, hW, hγW⟩ := (cert V cut.member).2.1.2.1 γ hγ
  have wV := ((cert W (tx B hB W hW)).2.2.2).mpr ⟨γ, hγ, W, hW, hγW, fun _ h => h⟩
  have hHV : M.mem H.val V := cut.hierarchy.relation_mem_l tx cut.member lim n.property wV H.property
    (fun p hp => by
      obtain_dep ⟨i, Y, code⟩ := ambient.1.2.1.1 p hp
      have row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i Y H.val := ⟨p, code, hp⟩
      have hi := (ambient.1.2.2 i).mpr ⟨Y, row⟩
      have hYX := (rd_entry_transitive_l tx H.property row).2
      obtain_dep ⟨_, _, step⟩ := ambient.2 i hi Y row
      have yW := ((cert Y hYX).2.2.1 γ hγ W hW hγW).mpr
        ⟨β, hβγ, P, hP, hβP, fun f hf => eP f ((step f).mp hf).1⟩
      exact ⟨i, hi, Y, yW, code⟩)
  refine ⟨hHV, nd_rt_truth_table_copy_l (ZF.modelsKP Z) tx nx px (cut.hierarchy.transitive_l tx cut.member) nv pv (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) A) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) R) E
    (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) F) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) n) H run A.property R.property eV F.property n.property hHV ?_⟩
  intro P i restrict
  have graph := (rt_restriction_l Z.1 (KP.exists_pair (ZF.modelsKP Z)) tx nx px P H i).mp restrict
  exact cut.hierarchy.subset_mem_l tx cut.member hHV P.property (nd_truth_prefix_subset_l Z graph)

include lim in
/-- 同一程序、根行与赋值的真值双向读回。两向都使用原递归表的同一集合码。 -/
theoremₛ nd_cut_program_truth_l (A R F n r f : (rt_model_l V nv).Domain) (E : (rt_model_l X nx).Domain) (eV : M.mem E.val V) :
    Ssat_d (rt_pair_l tx nx Z.1 px) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) A) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) R) E (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) F) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) n) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) r) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) f) ↔
      Ssat_d (rt_pair_l (cut.hierarchy.transitive_l tx cut.member) nv Z.1 pv) A R ⟨E.val, eV⟩ F n r f := by
  have entryX := rt_entry_l tx nx Z.1
  have entryV := rt_entry_l (cut.hierarchy.transitive_l tx cut.member) nv Z.1
  constructor
  · rintro ⟨H, Y, run, edge, answer⟩
    obtain_dep ⟨hV, copied⟩ := nd_cut_truth_table_l Z tx cut lim nx nv px pv A R F n E H eV run
    have row := (entryX (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) r) Y H).mp edge
    let H' : (rt_model_l V nv).Domain := ⟨H.val, hV⟩
    let Y' : (rt_model_l V nv).Domain := ⟨Y.val, (rd_entry_transitive_l (cut.hierarchy.transitive_l tx cut.member) hV row).2⟩
    exact ⟨H', Y', copied, (entryV r Y' H').mpr row, answer⟩
  · rintro ⟨H, Y, run, edge, answer⟩
    have inside (x : (rt_model_l V nv).Domain) := tx V cut.member x.val x.property
    have copied := nd_rt_truth_table_copy_l (ZF.modelsKP Z) (cut.hierarchy.transitive_l tx cut.member) nv pv tx nx px A R ⟨E.val, eV⟩ F n H run
      (inside A) (inside R) E.property (inside F) (inside n) (inside H) (fun P _ _ => inside P)
    exact ⟨((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) H, ((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) Y, copied,
      (entryX (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) r) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) Y) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, tx V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) H)).mpr ((entryV r Y H).mp edge), answer⟩

end

section

variable {ω κ B X R α V : M.Domain} (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R)
  (cut : Nd_rank_cut_d X α V) (lim : M.IsLimitOrdinal α)
  (nx : Nonempty {x : M.Domain // M.mem x X}) (nv : Nonempty {x : M.Domain // M.mem x V})
  (pv : ∀ a b, M.mem a V → M.mem b V → ∃ p, M.mem p V ∧ Pair_d M p a b)

include lim in
/-- 用原函数空间及原公式全集覆盖全部内部查询。公式码、根行及赋值都以原对象进入截段。 -/
theoremₛ nd_cut_formula_truth_l (hω : M.mem ω V) (A R₀ : (rt_model_l V nv).Domain) (E C : (rt_model_l X nx).Domain)
    (space : (rt_model_l X nx).IsFunctionSpace (rt_pair_l src.transitive nx Z.1 (src.algebra_l (ZF.modelsKP Z)).pair) E ⟨ω, src.omega_mem⟩ (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) A))
    (codes : Scode_d (rt_pair_l src.transitive nx Z.1 (src.algebra_l (ZF.modelsKP Z)).pair) ⟨ω, src.omega_mem⟩ C) :
    ∃ (eV : M.mem E.val V) (cV : M.mem C.val V),
      (rt_model_l V nv).IsFunctionSpace (rt_pair_l (cut.hierarchy.transitive_l src.transitive cut.member) nv Z.1 pv) ⟨E.val, eV⟩ ⟨ω, hω⟩ A ∧ Scode_d (rt_pair_l (cut.hierarchy.transitive_l src.transitive cut.member) nv Z.1 pv) ⟨ω, hω⟩ ⟨C.val, cV⟩ ∧
      ∀ a : (rt_model_l V nv).Domain, (rt_model_l V nv).mem a ⟨C.val, cV⟩ ↔ ∃ n F r : (rt_model_l V nv).Domain, Sformula_d (rt_pair_l (cut.hierarchy.transitive_l src.transitive cut.member) nv Z.1 pv) ⟨ω, hω⟩ a n F r ∧
        ∀ f : (rt_model_l V nv).Domain,
          Ssat_d (rt_pair_l src.transitive nx Z.1 (src.algebra_l (ZF.modelsKP Z)).pair) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) A) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) R₀) E (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) F) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) n) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) r) (((fun x : (rt_model_l V nv).Domain => (⟨x.val, src.transitive V cut.member x.val x.property⟩ : (rt_model_l X nx).Domain))) f) ↔
            Ssat_d (rt_pair_l (cut.hierarchy.transitive_l src.transitive cut.member) nv Z.1 pv) A R₀ ⟨E.val, eV⟩ F n r f := by
  let px := (src.algebra_l (ZF.modelsKP Z)).pair
  obtain_dep ⟨eV, cutSpace⟩ := nd_cut_assignment_space_l Z src.transitive cut lim nx nv px pv ω hω A E space
  obtain_dep ⟨cV, cutCodes⟩ := nd_cut_formula_codes_l Z src cut lim nx nv pv hω C codes
  refine ⟨eV, cV, cutSpace, cutCodes, fun a => ?_⟩
  constructor
  · intro ha
    obtain_dep ⟨n, F, r, code⟩ := (cutCodes a).mp ha
    exact ⟨n, F, r, code, fun f => nd_cut_program_truth_l Z src.transitive cut lim nx nv px pv A R₀ F n r f E eV⟩
  · rintro ⟨n, F, r, code, _⟩
    exact (cutCodes a).mpr ⟨n, F, r, code⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
