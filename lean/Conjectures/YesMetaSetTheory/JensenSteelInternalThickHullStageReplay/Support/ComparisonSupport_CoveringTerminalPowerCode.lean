import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # 终端比较中的共同幂集编码

把终端一侧的实际名字关系编码成 `κ` 的子集。两侧使用同一份平方编号，
因而另一个源只需对这一个子集进行解码，就能恢复逐项相同的原关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原关系只以 `κ × κ` 的子集参与编码。无需搬运整个有限幂函数空间。 -/
theoremₛ js_cover_terminal_relation_mem_l
    {ω κ K W R Y P d T q Q : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R)
    (trans : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y P)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P) (hκY : M.mem κ Y)
    (hqW : M.mem q W) (hqY : M.mem q Y)
    (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ)
    (cover : ∀ C, M.mem C Y → M.MemberSubset C κ → M.mem C W)
    (hQY : M.mem Q Y) (bound : M.MemberSubset Q T) : M.mem Q W := by
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
  let ρ : Env M 2 := ⟨Fin.cases q (fun _ => Q), fun _ => κ⟩
  have encode i : φ.denote ρ i ↔ ∃ p, M.mem p Q ∧ Rd_entry_d p i q := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]; rfl
  obtain_dep ⟨C, hCY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega trans owner theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..)) ρ (Fin.cases hqY (fun _ => hQY)) hκY
  have code i : M.mem i C ↔ M.mem i κ ∧ ∃ p, M.mem p Q ∧ Rd_entry_d p i q :=
    (spec i).trans (and_congr_right fun _ => encode i)
  have hCW := cover C hCY (fun i hi => ((code i).mp hi).1)
  obtain_dep ⟨B, hBW, product⟩ := root.square_l Z root.cardinal_mem
  have eqB := Z.1.eq_of_same_members B T (fun p => (product p).trans (square p).symm)
  have hTW : M.mem T W := eqB ▸ hBW
  obtain_dep ⟨c, model⟩ := root.code
  let ψ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let η : Env M 2 := ⟨Fin.cases q (fun _ => C), fun _ => κ⟩
  have decode p : ψ.denote η p ↔ ∃ i, M.mem i C ∧ Rd_entry_d p i q := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]; rfl
  obtain_dep ⟨U, hUW, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive model root.theory ψ
    (by
      simp only [schema_read, ψ]
      exact .existsMem _ (rd_entry0_delta_l ..)) η (Fin.cases hqW (fun _ => hCW)) hTW
  have decoded p : M.mem p U ↔ M.mem p T ∧ ∃ i, M.mem i C ∧ Rd_entry_d p i q :=
    (read p).trans (and_congr_right fun _ => decode p)
  have same := Z.1.eq_of_same_members U Q (fun p => by
    constructor
    · intro hp
      obtain_dep ⟨_, i, hi, pi⟩ := (decoded p).mp hp
      obtain_dep ⟨_, r, hr, ri⟩ := (code i).mp hi
      exact number.2 r p i ri pi ▸ hr
    · intro hp
      have hpT := bound p hp
      obtain_dep ⟨i, hi, pi⟩ := number.1.2.2 p hpT
      exact (decoded p).mpr ⟨hpT, i, (code i).mpr ⟨hi, p, hp, pi⟩, pi⟩)
  exact same ▸ hUW

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
