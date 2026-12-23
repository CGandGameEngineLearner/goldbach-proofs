import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeClassShift
import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeOrbit
import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeOrbitTruth
import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeOrbitInverse
import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeClassInverse

theorem Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let Name := fun U : M.Domain => {x : M.Domain // M.mem x U}
  ∀ {ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal I θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo I E θ H) (inc : M.IsIncreasingOrdinalSequence I E θ)
    (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D L) (BX : M.MemberSubset B X)
    (family : YesMetaZFC.SetTheory.Internal.Mc_family_d K ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo I G Qf W)
    (read : YesMetaZFC.SetTheory.InnerModel.SharpSeedCodeReads_d I ω c X B B H J G)
    (shape : ∀ p U v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U G → M.mem v U →
      ∃ j f n q, M.mem j J ∧ YesMetaZFC.SetTheory.Internal.Mc_task_d I j f n p ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d I ω f q ∧ YesMetaZFC.SetTheory.Oc_pair_d I q n v)
    (witness : YesMetaZFC.SetTheory.Internal.Bl_witness_d
      (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d seedSet κ X)
    {nx : Nonempty (Name X)} (sourceZF : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.ZF)
    (transSeed : M.TransitiveSet seedSet)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ V) (hH : M.mem H V),
  let N := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l seedSet (YesMetaZFC.SetTheory.ZF.models_kpi_l Z)
  let Index := {α : M.Domain // M.IsUncountableCardinal I ω α}
  ∃ Δ : M.Domain,
  ∃ stages : ∀ i : Index,
      YesMetaZFC.SetTheory.InnerModel.SharpSeedCodeStage_m Z ω B T Δ seedSet i.val,
  ∃ j : N.Domain → N.Domain,
    YesMetaZFC.SetTheory.Pe_d (M := N) (N := N) j ∧
    (∀ x y : N.Domain, j x = y ↔
      ∃ i : Index, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val (stages i).graph) ∧
    (∀ x : N.Domain, x.val = seedSet ∨ M.mem x.val seedSet → j x = x) ∧
    (∃ a, M.IsOrdinal a.val ∧ j a ≠ a) ∧
    ∀ (i : Index) (start : Name i.val) {m : Nat} (names : Fin m → Name B) {p original : M.Domain},
      YesMetaZFC.SetTheory.Internal.Wt_seq_d I (fun k => (names k).val) p →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p original G →
      let stage := stages i
      let termValue := fun t : YesMetaZFC.SetTheory.Internal.Bp_term_m I ω B i.val T =>
        let x := stage.collapse (stage.quotient.term t)
        (⟨x.val, stage.height, stage.U, ⟨stage.layer.height, stage.layer.level⟩, x.property⟩ : N.Domain)
      let orbit := fun n : Nat =>
        termValue (.gen (.inr (Nat.rec start (fun _ k => stage.next k) n)))
      ∃ O d P q b recovered,
        M.IsSetFunctionFromTo I O ω stage.U ∧ M.IsIncreasingOrdinalSequence I O ω ∧
        (∀ n l, YesMetaZFC.SetTheory.Internal.Num_d n l →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d l (orbit n).val O) ∧
        (∀ n, j (orbit n) = orbit (n + 1)) ∧
        (∀ k, j (termValue (.gen (.inl (names k)))) = termValue (.gen (.inl (names k)))) ∧
        YesMetaZFC.SetTheory.Internal.Smem_d I d stage.U P ∧ M.mem b stage.U ∧
        YesMetaZFC.SetTheory.Internal.Wt_seq_d I
          (fun k => (termValue (.gen (.inl (names k)))).val) q ∧
        (∀ v, M.mem v recovered ↔ M.mem v ω ∧
          ∃ a n k t s, M.mem n ω ∧ M.mem t J ∧ YesMetaZFC.SetTheory.Internal.Mc_task_d I t a n p ∧
            YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a k ∧ YesMetaZFC.SetTheory.Oc_pair_d I k n v ∧
            M.IsRestrictionOf I s O n ∧ YesMetaZFC.SetTheory.Internal.Mc_truth_d I ω d stage.U stage.U b n a q s) ∧
        recovered = original := by
  intro M ZC Z K I Name
  intro ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V
    hw wf card above ord en inc src tr weak BX family power graph read shape witness
    sourceHeight sourceLayer nx sourceZF transSeed seed measure hH N Index
  have result :=
    YesMetaZFC.SetTheory.InnerModel.sharp_seed_measured_full_shift_inverse_l
      (M := M) (κ := κ) (X := X) (seedSet := seedSet) (nx := nx) ZC hw wf card above ord
      en inc src tr weak BX family power graph read shape witness sourceHeight sourceLayer
      sourceZF transSeed seed measure hH
  obtain ⟨Δ, stages, j, laws⟩ := result
  obtain ⟨elementary, actual, fixesSeed, moved, replay⟩ := laws
  refine ⟨Δ, stages, j, ?_⟩
  refine ⟨elementary, actual, fixesSeed, moved, ?_⟩
  intro i start m names p original params input
  dsimp only
  obtain ⟨O, d, P, q, b, recovered, orbit, growing, rows, step, fixed, model, hb, named, bits, same⟩ :=
    replay i start names params input
  refine ⟨O, d, P, q, b, recovered, orbit, growing, rows, step, fixed, model, hb, named, ?_, same⟩
  intro v
  exact bits v
