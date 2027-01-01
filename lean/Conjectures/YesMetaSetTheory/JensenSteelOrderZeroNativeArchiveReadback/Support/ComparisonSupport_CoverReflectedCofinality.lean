import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_RelativeReflectionHullClosure

/-! # 反射壳保持背景共尾数

Jensen–Steel Claim 5.5 的反塌缩腿。源的定长闭性使实际共尾序列属于源。
搬运有界共尾性并读取原序列的各行，得到目标中的共尾序列和原图的连续性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_reflection_limit_l
    {ω N V A B π η η' : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V) (image : Rd_entry_d η η' π) :
    M.IsLimitOrdinal η ↔ M.IsLimitOrdinal η' := by
  let x : {a // M.mem a N} := ⟨η, fn.input_mem_of_pairMember image⟩
  let y : {a // M.mem a V} := ⟨η', fn.output_mem_of_pairMember image⟩
  let nx : Nonempty {a // M.mem a N} := ⟨x⟩
  let ny : Nonempty {a // M.mem a V} := ⟨y⟩
  let left : Env (rt_model_l N nx) 1 := ⟨fun _ => x, fun _ => x⟩
  let right : Env (rt_model_l V ny) 1 := ⟨fun _ => y, fun _ => y⟩
  have transferred := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb nx ny (Formula.isLimitOrdinal .newest)
    (by simp -implicitDefEqProofs) left right (fun _ => image)
  simp only [Formula.satisfies_isLimitOrdinal_iff] at transferred
  exact (rt_limit_l tn nx (ZF.modelsKP Z) x).symm.trans (transferred.trans (rt_limit_l tv ny (ZF.modelsKP Z) y))

/-- 原壳包含 ν 及其所有成员并对 ν 列封闭时，反塌缩图在背景共尾数为 ν
    的点连续。其像共尾序列由同一张图逐行给出。 -/
theoremₛ js_cover_reflected_ambient_cofinality_l
    {ω N V A B π H ν κ κ' η η' : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H) (closed : Ec_closed_d ν H)
    (image : Rd_entry_d η η' π) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η) :
    M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η' ∧
      (∀ y, M.mem y η' → ∃ x z, M.mem x η ∧ Rd_entry_d x z π ∧ M.mem y z) ∧
      ∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν η ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν η' ∧
        Rd_entry_d s t π ∧
        ∀ i y, Rd_entry_d i y t ↔ ∃ x, Rd_entry_d i x s ∧ Rd_entry_d x y π := by
  have graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain ⟨closedSource, νκ⟩ := js_relative_reflected_hull_closure_l Z hw tn tv emb crit hull
    cf.isCardinal.1 contains closed
  obtain ⟨s, seq⟩ := cf.hasCofinalSequence
  have fn := seq.isSetFunctionFromTo
  have fn₀ := fn0_of_function_l (ZF.modelsKP Z) fn
  have ηN := graph.input_mem_of_pairMember image
  have sN := closedSource s (fn₀.retarget_l fun _ x ix => tn η ηN x (fn.output_mem_of_pairMember ix))
  obtain ⟨t, _, st⟩ := graph.2.2 s sN
  let φ : Formula 1 3 := js_cofinal_map_m (.bound 2) (.bound 1) .newest
  let env (f α : M.Domain) : Env M 3 :=
    ⟨Fin.cases α (Fin.cases ν (fun _ => f)), fun _ => f⟩
  have read f α : Formula.satisfies (env f α) φ ↔ Js_cofinal_map_d f ν α :=
    readₛ js_cofinal_map_sat_l Z.1 ..
  have moved := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv φ (by simp -implicitDefEqProofs [φ])
    (by
      change Formula.IsDelta0 (js_cofinal_map_m (.bound 2) (.bound 1) (.newest : Term 3))
      exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.mem ..))))))
    (env s η) (env t η') (Fin.cases image (Fin.cases (crit.fixed ν νκ) (fun _ => st)))
  obtain ⟨R, range, union⟩ := seq.isLimit.2.2
  have sourceCof : Js_cofinal_map_d s ν η := ⟨fn₀, fun y hy => by
    obtain ⟨x, xR, yx⟩ := (union y).mp hy
    obtain ⟨i, ix⟩ := (range x).mp xR
    exact ⟨i, fn.input_mem_of_pairMember ix, x, fn.output_mem_of_pairMember ix, ix, yx⟩⟩
  have targetCof := (read t η').mp (moved.mp ((read s η).mpr sourceCof))
  have targetFn := fn0_function_l (ZF.modelsKP Z) targetCof.1
  have indexFixed i (hi : M.mem i ν) := crit.fixed i (crit.ordinal.transitive ν νκ i hi)
  have rows i y : Rd_entry_d i y t ↔ ∃ x, Rd_entry_d i x s ∧ Rd_entry_d x y π := by
    constructor
    · intro iy
      have hi := targetFn.input_mem_of_pairMember iy
      obtain ⟨x, xη, ix⟩ := fn.2.2 i hi
      obtain ⟨z, _, xz⟩ := graph.2.2 x (tn η ηN x xη)
      have iz := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv (indexFixed i hi) xz st).mp ix
      exact ⟨x, ix, targetFn.1.2 i z y iz iy ▸ xz⟩
    · rintro ⟨x, ix, xy⟩
      exact (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv
        (indexFixed i (fn.input_mem_of_pairMember ix)) xy st).mp ix
  have continuous y (hy : M.mem y η') : ∃ x z, M.mem x η ∧ Rd_entry_d x z π ∧ M.mem y z := by
    obtain ⟨i, _, z, _, iz, yz⟩ := targetCof.2 y hy
    obtain ⟨x, ix, xz⟩ := (rows i z).mp iz
    exact ⟨x, z, fn.output_mem_of_pairMember ix, xz, yz⟩
  have limit := (js_cover_reflection_limit_l Z hw tn tv emb graph image).mp seq.isLimitOrdinal
  have ordinalValues : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) t ν :=
    ⟨⟨cf.isCardinal.1, targetFn.1, targetFn.2.1⟩, fun _ _ _ iy =>
      limit.1.mem (targetFn.output_mem_of_pairMember iy)⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν := ⟨ordinalValues, by
    intro i hi j hj ij y z iy jz
    obtain ⟨x, ix, xy⟩ := (rows i y).mp iy
    obtain ⟨w, jw, wz⟩ := (rows j z).mp jz
    exact (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv xy wz).mp (seq.isIncreasing.2 i hi j hj ij x w ix jw)⟩
  obtainₛ T, ran := ⟪ranₛ(t)⟫ using (kp_pair_l (ZF.modelsKP Z)) via targetFn
  have isUnion : M.IsUnionOf η' T := by
    intro y
    constructor
    · intro hy
      obtain ⟨i, _, z, _, iz, yz⟩ := targetCof.2 y hy
      exact ⟨z, (ran z).mpr ⟨i, iz⟩, yz⟩
    · rintro ⟨z, zT, yz⟩
      obtain ⟨i, iz⟩ := (ran z).mp zT
      exact limit.1.transitive z (targetFn.output_mem_of_pairMember iz) y yz
  have seq' : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν η' :=
    ⟨limit, increasing, ⟨limit.1, ordinalValues, T, ran, isUnion⟩,
      fun _ _ _ iy => targetFn.output_mem_of_pairMember iy⟩
  have nond : M.IsCofinalNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν η' :=
    ⟨limit, ⟨ordinalValues, fun i hi j hj ij y z iy jz =>
      Or.inr (increasing.2 i hi j hj ij y z iy jz)⟩, seq'.isLimit, fun _ hi _ iy => seq'.value_mem hi iy⟩
  obtain ⟨μ, lengthCf⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (seq.length_isLimitOrdinal Z)
  obtain ⟨τ, targetCf⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limit
  have same : ν = τ :=
    (cf.idempotent Z (kp_pair_l (ZF.modelsKP Z)) lengthCf).symm.trans (nond.cofinality_eq_lengthCofinality Z (kp_pair_l (ZF.modelsKP Z)) lengthCf targetCf)
  exact ⟨same.symm ▸ targetCf, continuous, s, t, seq, seq', st, rows⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
