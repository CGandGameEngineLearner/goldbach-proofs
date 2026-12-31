import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameNumber
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameTruth
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameTransport

/-! # 由原有限名字读取末端编号的值

编号先确定一个实际有限序数子集，然后用终端预鼠的谓词和标准参数求值。
只使用恰好具有一个值的编号。一个原来就有唯一值的名字仍给出原值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def js_cover_numbered_env_l (H C p κ T J e ω : M.Domain) : Env M 8 :=
  ⟨fun i => [H,C,p,κ,T,J,e,ω].get i, fun _ => e⟩

def Js_terminal_numbered_value_d {d H C R : M.Domain} (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (p : {z // M.mem z H}) (κ T J e ω a u : M.Domain) : Prop :=
  ∃ uh : M.mem u H, ∃ P, ∃ ph : M.mem P H, Js_terminal_support_d H κ T J e ω a P ∧
    Formula.satisfies (js_cover_name_env_l (N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1)
      ⟨u, uh⟩ ⟨P, ph⟩ p) pr_sp_name_m

/-- 在载体内排除同一编号的其他值。只重排实参，逐项读取原公式。 -/
private theoremₛ js_cover_numbered_unique_formula_l (ext : Extensional M)
    (raw : Delta0BinarySchema 8) (η : Env M 8) :
    ∃ φ : Delta0BinarySchema 8, ∀ a u, φ.toBinarySchema.denote η a u ↔
      raw.toBinarySchema.denote η a u ∧
        ∀ w, M.mem w (η.bound 0) → raw.toBinarySchema.denote η a w → w = u := by
  let slots : Fin 10 → Fin 11 := Fin.cases 0 (Fin.cases 2 (fun i => i.succ.succ.succ))
  let test := raw.code.erase.rename slots
  let same : Formula 1 11 := Formula.extensionalEq .newest (.bound 1)
  let carrier : Term 10 := .bound 2
  let guard := Formula.forallMem carrier (.imp test same)
  let code : Formula 1 10 := .conj raw.code.erase guard
  have testClosed : test.FreeClosed := (Definitional.Formula.freeClosed_rename ..).mpr raw.code.closed
  have sameClosed : same.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl, rfl⟩
  have closed : code.FreeClosed := ⟨raw.code.closed,
    (Formula.forallMem_freeClosed carrier (.imp test same)).mpr ⟨rfl, testClosed, sameClosed⟩⟩
  have delta : code.IsDelta0 :=
    .conj raw.delta0 (.forallMem carrier (.imp (raw.delta0.rename_l slots) (.atom ..)))
  let φ : Delta0BinarySchema 8 := {
    code := Definitional.ClosedFormula.of_open code closed
    delta0 := delta.of_open_l closed }
  refine ⟨φ, fun a u => ?_⟩
  let ρ := (η.push a).push u
  have testRead (w : M.Domain) : Formula.satisfies (ρ.push w) test ↔
      raw.toBinarySchema.denote η a w := by
    let shifted := (ρ.push w).reindex slots
    have sameBound : shifted.bound = ((η.push a).push w).bound :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    exact (Formula.satisfies_rename (ρ.push w) slots raw.code.erase).trans
      ((Formula.closed_env_l raw.code.erase raw.code.closed sameBound).trans
        (BinarySchema.denote_iff raw.toBinarySchema η a w).symm)
  have guardRead : Formula.satisfies ρ guard ↔
      ∀ w, M.mem w (η.bound 0) → raw.toBinarySchema.denote η a w → w = u := by
    refine (Formula.satisfies_forallMem_iff ρ carrier (.imp test same)).trans ?_
    refine forall_congr' fun w => imp_congr Iff.rfl ?_
    have sameRead : Formula.satisfies (ρ.push w) same ↔ w = u :=
      Formula.satisfies_extensionalEq_iff_eq ext (ρ.push w) .newest (.bound 1)
    exact (Formula.satisfies_imp_iff (ρ.push w) test same).trans
      (imp_congr (testRead w) sameRead)
  exact (BinarySchema.read_open code closed η a u).trans
    ((Formula.satisfies_conj_iff ρ raw.code.erase guard).trans
      (and_congr (BinarySchema.denote_iff raw.toBinarySchema η a u).symm guardRead))

/-- 值的唯一性只量化实际终点载体的元素，因此整个筛选仍是有界公式。 -/
theoremₛ js_cover_terminal_numbered_formula_l {d H C R κ T J e ω : M.Domain}
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R) (th : M.TransitiveSet H) (p : {z // M.mem z H}) :
    ∃ φ : Delta0BinarySchema 8, ∀ a u, φ.toBinarySchema.denote
        (js_cover_numbered_env_l H C p.val κ T J e ω) a u ↔
      Js_terminal_numbered_value_d Z sy p κ T J e ω a u ∧
        ∀ v, Js_terminal_numbered_value_d Z sy p κ T J e ω a v → v = u := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1
  let η := js_cover_numbered_env_l H C p.val κ T J e ω
  let v : Fin 3 → Term 11 := fun i => .bound (([1,0,5] : List (Fin 11)).get i)
  obtain ⟨q, cq, dq, read⟩ := js_cover_sigma_bounded_l (ZF.modelsKP Z) sy th pr_sp_name_sigma1_l pr_sp_name_closed_l
    (.bound 3) (.bound 4) v rfl rfl (fun _ => rfl)
  let number := js_terminal_support_m (.bound 3 : Term 11) (.bound 6) (.bound 7) (.bound 8)
    (.bound 9) (.bound 10) (.bound 2) .newest
  let raw : Delta0BinarySchema 8 := {
    code := closedₛ[by
      apply (Formula.existsMem_freeClosed ..).mpr
      exact ⟨rfl, ⟨⟨rfl, rfl⟩, js_terminal_support_m_freeClosed _ _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl rfl rfl, cq⟩⟩]
      Formula.existsMem (.bound 2) (.conj (.mem (.bound 1) (.bound 3)) (.conj number q))
    delta0 := deltaₛ .existsMem _ (.conj (.mem ..) (.conj (js_terminal_support_delta_l ..) dq)) }
  have eval a u P (uh : M.mem u H) (ph : M.mem P H) :
      Formula.satisfies (((η.push a).push u).push P) q ↔
        Formula.satisfies (js_cover_name_env_l (N := N) ⟨u, uh⟩ ⟨P, ph⟩ p) pr_sp_name_m :=
    read _ rfl rfl _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have rawRead a u : raw.toBinarySchema.denote η a u ↔ Js_terminal_numbered_value_d Z sy p κ T J e ω a u := by
    simp only [raw, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, number, js_terminal_support_sat_l (ZF.modelsKP Z)]
    change (∃ P, M.mem P H ∧ M.mem u H ∧ Js_terminal_support_d H κ T J e ω a P ∧
      Formula.satisfies (((η.push a).push u).push P) q) ↔ _
    exact ⟨fun ⟨P, ph, uh, code, sat⟩ => ⟨uh, P, ph, code, (eval a u P uh ph).mp sat⟩,
      fun ⟨uh, P, ph, code, sat⟩ => ⟨P, ph, uh, code, (eval a u P uh ph).mpr sat⟩⟩
  obtain ⟨φ, law⟩ := js_cover_numbered_unique_formula_l Z.1 raw η
  refine ⟨φ, fun a u => (law a u).trans (and_congr (rawRead a u) ?_)⟩
  constructor
  · intro h w hw
    have inside : M.mem w H := by
      obtain ⟨inside, _⟩ := hw
      exact inside
    exact h w inside ((rawRead a w).mpr hw)
  · intro h w _ hw
    exact h w ((rawRead a w).mp hw)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
