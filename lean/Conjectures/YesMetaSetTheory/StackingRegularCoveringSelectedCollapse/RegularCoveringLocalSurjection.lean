import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemElementary

/-! # Stacking 3.4 局部壳中的满射

把实际层内的满射存在断言反射到同一个规范壳，再用函数单值性逐点
恢复目标序数的全部元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_local_bounded_witness_l {ω A E α γ c D R L H p : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α D)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ D L)
    (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c D E R) (same : ∀ y, M.mem y D → (M.mem y A ↔ M.mem y E))
    (closed : Ra_sw_closed_d (ZF.modelsKP Z) ω A D L H) (pH : M.mem p H)
    {n} (φ : Delta0UnarySchema n) (ρ : Env M n) (inside : ∀ i, M.mem (ρ.bound i) H)
    {v : M.Domain} (vD : M.mem v D) (witness : φ.toUnarySchema.denote ρ v) :
    ∃ y, M.mem y H ∧ φ.toUnarySchema.denote ρ y := by
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i, closed.1 _ (inside i)⟩, fun _ => ⟨p, closed.1 _ pH⟩⟩
  have read (y : {x // M.mem x D}) :
      Formula.satisfies (η.push y) (pr_base_m φ.code.erase) ↔ φ.toUnarySchema.denote ρ y.val := by
    rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) model (ja_value_trans_l (ZF.models_kpi_l Z) lev) _ _ φ.delta0, UnarySchema.denote_iff]
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))
  obtain_dep ⟨y, yH, sat⟩ := closed.host_witness_l Z hw oa lev og ord model same pH
    (.bounded (.pure φ.delta0)) (pr_base_closed_l _ φ.code.closed) η inside
    ⟨⟨v, vD⟩, (read ⟨v, vD⟩).mpr witness⟩
  exact ⟨y.val, yH, (read y).mp sat⟩

variable (k : M.Models KP) in
private set_predicate Stacking_local_surj_d / stacking_local_surj_m (β ξ f) in M using k, k.1 :=
  ⟪fn0_sat_l(β, ξ, f) ∧ ∀ y ∈ ξ, ∃ x ∈ β, rd_entry0_sat_l(x, y, f)⟫

/-- 有界地反射 `β ↠ ξ`。由 `β ⊆ H` 和壳内函数求值推出 `ξ ⊆ H`，
    并保留所用的同一个满射图。 -/
theoremₛ stacking_covering_local_surjection_l {ω A E α γ c D R L H p β ξ f : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α D)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ D L)
    (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c D E R) (same : ∀ y, M.mem y D → (M.mem y A ↔ M.mem y E))
    (closed : Ra_sw_closed_d (ZF.modelsKP Z) ω A D L H) (pH : M.mem p H)
    (βH : M.mem β H) (ξH : M.mem ξ H) (cover : M.MemberSubset β H)
    (fD : M.mem f D) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f β ξ) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f β ξ) :
    ∃ g, M.mem g H ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g β ξ ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) g β ξ ∧
      M.MemberSubset ξ H := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ stacking_local_surj_m (.bound 1) (.bound 2) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open, stacking_local_surj_m]
      exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) }
  let ρ : Env M 2 := ⟨Fin.cases β (fun _ => ξ), fun _ => β⟩
  have read g : φ.toUnarySchema.denote ρ g ↔ Stacking_local_surj_d β ξ g :=
    readₛ stacking_local_surj_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨g, gH, sat⟩ := stacking_local_bounded_witness_l Z hw oa lev og ord model same closed pH
    φ ρ (Fin.cases βH (fun _ => ξH)) fD ((read f).mpr ⟨fn0_of_function_l (ZF.modelsKP Z) fn, onto⟩)
  obtain ⟨funGraph, surj⟩ := (read g).mp sat
  have gfn := fn0_function_l (ZF.modelsKP Z) funGraph
  refine ⟨g, gH, gfn, surj, ?_⟩
  intro y yξ
  obtain ⟨x, xβ, xy⟩ := surj y yξ
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases x (fun _ => g), fun _ => x⟩
  have graph v : ψ.toUnarySchema.denote η v ↔ Rd_entry_d x v g := readₛ rd_entry0_sat_l Z.1 ..
  have yD := ja_value_trans_l (ZF.models_kpi_l Z) lev ξ (closed.1 ξ ξH) y yξ
  obtain_dep ⟨v, vH, val⟩ := stacking_local_bounded_witness_l Z hw oa lev og ord model same closed pH
    ψ η (Fin.cases (cover x xβ) (fun _ => gH)) yD ((graph y).mpr xy)
  exact gfn.1.2 x v y ((graph v).mp val) xy ▸ vH

end YesMetaZFC.SetTheory.InnerModel.Stacking
