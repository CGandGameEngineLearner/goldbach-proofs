import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeClassShift
import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeOrbitInverse

/-! # 同一全 L(X) 自嵌入逐阶段恢复原图的参数实数 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Relative
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 同一正规测度的全类移位保留原图的全部有限命名实数。
    每个起始生成元和每个长商都有自己的实际轨道图。分离使用该图和本地满足关系，
    由原蓝图的同一任务编号识别出分离结果为原图的那一行。 -/
theoremₛ sharp_seed_measured_full_shift_inverse_l
    {ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ) (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D L) (BX : M.MemberSubset B X)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G Qf W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J G)
    (shape : ∀ p U v, Rd_entry_d p U G → M.mem v U →
      ∃ j f n q, M.mem j J ∧ Mc_task_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) j f n p ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω f q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q n v)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : Relative.Ja_value_d (M := M) seedSet κ X)
    {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} (sourceZF : (rt_model_l X nx).Models ZF)
    (transSeed : M.TransitiveSet seedSet)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (measure : Nm_measure_d κ V) (hH : M.mem H V) :
    let N := la_model_l seedSet (ZF.models_kpi_l (ZFC.models_zf_l ZC))
    ∃ Δ : M.Domain, ∃ stages : ∀ i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω, SharpSeedCodeStage_m (ZFC.models_zf_l ZC) ω B T Δ seedSet i.val,
      ∃ j : N.Domain → N.Domain, Pe_d j ∧
        (∀ x y : N.Domain, j x = y ↔ ∃ i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω, Rd_entry_d x.val y.val (stages i).graph) ∧
        (∀ x : N.Domain, x.val = seedSet ∨ M.mem x.val seedSet → j x = x) ∧
        (∃ a, M.IsOrdinal a.val ∧ j a ≠ a) ∧
        ∀ (i : (fun ω : M.Domain => {a : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a}) ω) (start : (fun X : M.Domain => {x // M.mem x X}) i.val) {m : Nat} (names : Fin m → (fun X : M.Domain => {x // M.mem x X}) B) {p original : M.Domain},
          Wt_seq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun k => (names k).val) p → Rd_entry_d p original G →
          let stage := stages i
          ∃ O d P q b recovered,
            M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) O ω stage.U ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) O ω ∧
            (∀ n l, Num_d n l → Rd_entry_d l (stage.orbitPoint_m start n).val O) ∧
            (∀ n, j (stage.orbitPoint_m start n) = stage.orbitPoint_m start (n + 1)) ∧
            (∀ l, j (stage.termInClass_m (.gen (.inl (names l)))) =
              stage.termInClass_m (.gen (.inl (names l)))) ∧
            Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d stage.U P ∧ M.mem b stage.U ∧
            Wt_seq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun l => (stage.termInClass_m (.gen (.inl (names l)))).val) q ∧
            (∀ v, M.mem v recovered ↔ M.mem v ω ∧ Sharp_seed_orbit_bit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω J p O d stage.U q b v) ∧
            recovered = original := by
  dsimp only
  have measuredShift :=
    sharp_seed_measured_code_full_shift_l (M := M) (κ := κ) (X := X) (seedSet := seedSet) (nx := nx)
      ZC hw wf card above ord en inc src tr weak BX family power graph read shape witness
      sourceHeight sourceLayer sourceZF transSeed seed measure hH
  obtain ⟨Δ, bits, codeAndShift⟩ := measuredShift
  obtain ⟨codes, stages, j, laws⟩ := codeAndShift
  obtain ⟨ej, actual, fixed, moved⟩ := laws
  have cover : M.MemberSubset ω θ := card.1.transitive ω above
  obtain ⟨Δ', bits', bp, ind⟩ :=
    sharp_seed_blueprint_of_code_graph_l (ZFC.models_zf_l ZC) hw family graph read cover en inc
  have same : Δ' = Δ := (ZFC.models_zf_l ZC).1.eq_of_same_members Δ' Δ (fun t => (bits' t).trans (bits t).symm)
  subst Δ'
  have cap : M.MemberSubset H κ := measure.ultra.1.1 H hH
  have κX : M.MemberSubset κ X := fun x hx => ((sourceHeight x).mp hx).1
  have HX : M.MemberSubset H X := fun x hx => κX x (cap x hx)
  refine ⟨Δ, stages, j, ?_⟩
  refine ⟨ej, actual, fixed, moved, ?_⟩
  intro i start m names p original params input
  exact (stages i).recover_orbit_code_l (j := j) hw wf src tr weak BX HX ord κX cap family bp ind
    cover en inc witness start (fun x y xy => (actual x y).mpr ⟨i, xy⟩) names params (codes p original input)

end YesMetaZFC.SetTheory.InnerModel
