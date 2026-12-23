import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeOrbitTruth
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode

/-! # 由同一相对移位实际轨道恢复原参数实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative
universe u
variable {M : Structure.{u}} {Z : M.Models ZF}

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- 原任务域决定合法码位。真值使用实际 ω 轨道的初段及长商坍塌的命名值。 -/
set_predicate Sharp_seed_orbit_bit_d / sharp_seed_orbit_bit_m (ω J p O c X q b bit) in M using I₀ :=
  ⟪∃ a n k t s, n ∈ ω ∧ t ∈ J ∧ mc_task_sat_l(t, a, n, p) ∧ Sc_num_d(ω, a, k) ∧
    Oc_pair_d(k, n, bit) ∧ Formula.satisfies_isRestriction_iff(s, O, n) ∧
    mc_truth_sat_l(ω, c, X, X, b, n, a, q, s)⟫

/-- 在环境模型中分离实际轨道查询的正码位，用原长商的各有限赋值
    证明恢复出的集合等于原码。原实数只出现在验证步骤。 -/
theoremₛ SharpSeedCodeStage_m.recover_orbit_code_l
    {ω α κ B T Δ S c X R C E D W H θ e J Cf Qf S₀ Pf Tf A Ff : M.Domain}
    (stage : SharpSeedCodeStage_m Z ω B T Δ S α)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C E T D W)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (ord : M.IsOrdinal κ)
    (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ Pf Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e θ)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
    (start : (fun X : M.Domain => {x // M.mem x X}) α) {j : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain → ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain}
    (read : ∀ x y : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain, Rd_entry_d x.val y.val stage.graph → j x = y)
    {m : Nat} (names : Fin m → (fun X : M.Domain => {x // M.mem x X}) B) {p original : M.Domain}
    (params : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun i => (names i).val) p)
    (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω Δ p original) :
    ∃ O d P q b recovered,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) O ω stage.U ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) O ω ∧
      (∀ n i, Num_d n i → Rd_entry_d i (stage.orbitPoint_m start n).val O) ∧
      (∀ n, j (stage.orbitPoint_m start n) = stage.orbitPoint_m start (n + 1)) ∧
      (∀ i, j (stage.termInClass_m (.gen (.inl (names i)))) = stage.termInClass_m (.gen (.inl (names i)))) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d stage.U P ∧ M.mem b stage.U ∧
      Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun i => (stage.termInClass_m (.gen (.inl (names i)))).val) q ∧
      (∀ v, M.mem v recovered ↔ M.mem v ω ∧ Sharp_seed_orbit_bit_d (kp_pair_l (ZF.modelsKP Z)) ω J p O d stage.U q b v) ∧
      recovered = original := by
  have standard := (std_omega_acc_iff_l (ZF.modelsKP Z) hw).mp (wf.apply ω)
  obtain ⟨O, orbit, growing, rows, step, fixed⟩ := stage.orbit_graph_l hw standard start read
  obtain ⟨d, P, q, b, target, hb, paramRows, replay⟩ :=
    stage.orbit_truth_l hw standard src tr weak BX HX ord κX cap family bp ind cover en inc witness
      start orbit rows names params
  obtain ⟨ml, mlen⟩ := num_exists_l (ZF.modelsKP Z) m
  have mω := num_mem_l Z.1 hw mlen
  have pf := params.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) mlen (fun i => (names i).property)
  let U := stage.U
  obtainₛ recovered, spec := ⟪v ∈ ω | Sharp_seed_orbit_bit_d(ω, J, p, O, d, U, q, b, v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have equivalent {v t a n k s' : M.Domain} (ht : M.mem t J) (hn : M.mem n ω)
      (task : Mc_task_d (kp_pair_l (ZF.modelsKP Z)) t a n p) (number : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a k) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) k n v)
      (cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s' O n) :
      M.mem v original ↔ Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω d stage.U stage.U b n a q s' := by
    have ac := (family.task_l Z ht task).1
    obtain ⟨len, F, root, form⟩ := (family.codes a).mp ac
    obtain ⟨s, sf, si, truth⟩ := replay n a len F root s' hn form cut
    exact (code.read_task_l Z hw hn number pair task).trans
      ((bp.read_l (kp_pair_l (ZF.modelsKP Z)) ind ht task form hn mω (fn0_of_function_l (ZF.modelsKP Z) pf) sf si).trans truth)
  refine ⟨O, d, P, q, b, recovered, orbit, growing, rows, step, fun i => fixed (names i),
    target, hb, paramRows, spec, Z.1.eq_of_same_members recovered original (fun v => ?_)⟩
  constructor
  · intro hv
    obtain ⟨_, a, n, k, t, s', hn, ht, task, number, pair, cut, truth⟩ := (spec v).mp hv
    exact (equivalent ht hn task number pair cut).mpr truth
  · intro hv
    obtain ⟨vω, a, n, k, t, hn, number, pair, active, task⟩ := (code v).mp hv
    have ht := ((bp t).mp active).1
    obtainₛ s', cut := ⟪O ↾ n⟫ using (kp_pair_l (ZF.modelsKP Z))
    exact (spec v).mpr ⟨vω, a, n, k, t, s', hn, ht, task, number, pair, cut,
      (equivalent ht hn task number pair cut).mp hv⟩

end YesMetaZFC.SetTheory.InnerModel
