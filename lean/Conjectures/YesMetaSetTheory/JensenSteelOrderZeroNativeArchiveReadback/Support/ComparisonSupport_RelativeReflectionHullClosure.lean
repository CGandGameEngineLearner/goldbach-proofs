import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_DerivedCommonPoint
import YesMetaZFC.Tactic.Witness.Maps

/-! # 从第 5 节反射壳拉回定长列

原壳包含 `ν+1` 时，坍塌逆图的临界点严格超过 `ν`。把传递源中的
实际 `ν` 列复合进原壳，再用初等性和有序对唯一性拉回同一张图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原壳中的整段序数约束其坍塌逆图的临界点。闭性沿原图拉回，
    保留原函数图的全部行。 -/
theoremₛ js_relative_reflected_hull_closure_l
    {ω N V A B π H ν κ κ' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π) (oν : M.IsOrdinal ν)
    (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (closed : Ec_closed_d ν H) : Ec_closed_d ν N ∧ M.mem ν κ := by
  have inject : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1
  have belowImage : M.mem κ κ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) crit.ordinal crit.ordinal_image with eq | lt | gt
    · exact (crit.moved eq).elim
    · exact lt
    · exact (crit.moved (inject.2 κ κ' κ' crit.image (crit.fixed κ' gt))).elim
  have criticalMissing : ¬ M.mem κ H := by
    intro h
    obtain ⟨x, xκ⟩ := (range κ).mp h
    have xlow := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV xκ crit.image).mpr belowImage
    have eq := inject.1.1.2 x x κ (crit.fixed x xlow) xκ
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq ▸ xlow)
  have νκ : M.mem ν κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oν crit.ordinal with eq | lt | gt
    · exact (criticalMissing (contains κ (Or.inl eq.symm))).elim
    · exact lt
    · exact (criticalMissing (contains κ (Or.inr gt))).elim
  have indexFixed i (hi : M.mem i ν) := crit.fixed i (crit.ordinal.transitive ν νκ i hi)
  refine ⟨?_, νκ⟩
  intro f fn
  have intoH : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N H :=
    ⟨inject.1.1, inject.1.2.1, fun x hx => by
      obtain ⟨y, _, xy⟩ := inject.1.2.2 x hx
      exact ⟨y, (range y).mpr ⟨x, xy⟩, xy⟩⟩
  obtainₛ g, gf, rows := ⟪π ∘ f⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn0_function_l (ZF.modelsKP Z) fn, intoH
  have gH := closed g (fn0_of_function_l (ZF.modelsKP Z) gf)
  obtain ⟨h, hg⟩ := (range g).mp gH
  have hN := inject.1.input_mem_of_pairMember hg
  have movePair {p q i x y : M.Domain} (pq : Rd_entry_d p q π)
      (ii : Rd_entry_d i i π) (xy : Rd_entry_d x y π) :
      KPair_d M p i x ↔ KPair_d M q i y := by
    have tr := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (n := 3)
      (kpair0_m (.bound 2) (.bound 1) .newest) (by simp -implicitDefEqProofs)
      (kpair0_delta_l ..)
      ⟨Fin.cases x (Fin.cases i (fun _ => p)), fun _ => p⟩
      ⟨Fin.cases y (Fin.cases i (fun _ => q)), fun _ => q⟩
      (Fin.cases xy (Fin.cases ii (fun _ => pq)))
    simpa only [kpair0_sat_l Z.1] using! tr
  have hf : h = f := Z.1.eq_of_same_members h f (fun p => by
    constructor
    · intro ph
      obtain ⟨q, _, pq⟩ := inject.1.2.2 p (tN h hN p ph)
      have qg := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV pq hg).mp ph
      obtain ⟨i, y, tag⟩ := gf.1.1 q qg
      obtain ⟨hi, x, ix, xy⟩ := (rows i y).mp ⟨q, tag, qg⟩
      obtain ⟨r, rTag, rf⟩ := ix
      have pTag := (movePair pq (indexFixed i hi) xy).mpr tag
      exact (kpair_unique_l M Z.1 rTag pTag) ▸ rf
    · intro pf
      obtain ⟨i, hi, x, hx, tag⟩ := fn.1 p pf
      obtain ⟨y, _, xy⟩ := inject.1.2.2 x hx
      have iy := (rows i y).mpr ⟨hi, x, ⟨p, tag, pf⟩, xy⟩
      obtain ⟨r, rTag, rh⟩ := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (indexFixed i hi) xy hg).mpr iy
      exact (kpair_unique_l M Z.1 rTag tag) ▸ rh)
  exact hf ▸ hN

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
