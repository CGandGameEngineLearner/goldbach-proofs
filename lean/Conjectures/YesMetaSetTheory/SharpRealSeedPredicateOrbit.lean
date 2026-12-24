import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeClassInverse
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate
import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedCodeRealPredicate
import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedCodeRealOrbitQuery
import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedCodeLiteralName

theorem Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let Name := fun U : M.Domain => {x : M.Domain // M.mem x U}
  let Index := fun w : M.Domain => {i : M.Domain // M.IsUncountableCardinal I w i}
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V a : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal I θ) (above : M.mem ω θ) (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo I E θ H) (inc : M.IsIncreasingOrdinalSequence I E θ)
    (src : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c X B C S T D L) (BX : M.MemberSubset B X)
    (family : YesMetaZFC.SetTheory.Internal.Mc_family_d K ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo I G Qf W)
    (read : YesMetaZFC.SetTheory.InnerModel.SharpSeedCodeReads_d I ω c X B B H J G)
    (shape : ∀ p U v, edge p U G → M.mem v U →
      ∃ k f n q, M.mem k J ∧ YesMetaZFC.SetTheory.Internal.Mc_task_d I k f n p ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d I ω f q ∧ YesMetaZFC.SetTheory.Oc_pair_d I q n v)
    (witness : YesMetaZFC.SetTheory.Internal.Bl_witness_d
      (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d (M := M) seedSet κ X)
    {nx : Nonempty (Name X)}
    (sourceZF : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.ZF)
    (tc : YesMetaZFC.SetTheory.Tc_d a seedSet) (real : M.MemberSubset a ω)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d κ V) (hH : M.mem H V)
    (i : Index ω) (start : Name i.val)
    {n : Nat} (φ : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula n) (closed : φ.FreeClosed)
    (bounded : (YesMetaZFC.SetTheory.InnerModel.sharp_named_formula_m φ
      (.newest : YesMetaZFC.SetTheory.Definitional.Term (n + 1)) (fun k => .bound k.succ)).IsDelta0),
    let Kpi := YesMetaZFC.SetTheory.ZF.models_kpi_l Z
    let N := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l seedSet Kpi
    let Lₐ := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z a
    ∃ Δ : M.Domain,
    ∃ stages : ∀ k : Index ω,
      YesMetaZFC.SetTheory.InnerModel.SharpSeedCodeStage_m Z ω B T Δ seedSet k.val,
    ∃ (j : N.Domain → N.Domain) (e : Lₐ.Domain → Lₐ.Domain) (t : Lₐ.Domain)
      (v : Nat → Lₐ.Domain) (p original len f l F r num bit : M.Domain),
      YesMetaZFC.SetTheory.Pe_d (M := N) (N := N) j ∧
      (∀ x y : N.Domain, j x = y ↔ ∃ k : Index ω, edge x.val y.val (stages k).graph) ∧
      (∀ x : N.Domain, x.val = seedSet ∨ M.mem x.val seedSet → j x = x) ∧
      YesMetaZFC.SetTheory.Pe_d (M := Lₐ) (N := Lₐ) e ∧
      (∀ x y : Lₐ.Domain, e x = y ↔ ∃ k : Index ω, edge x.val y.val (stages k).graph) ∧
      (∀ x : Lₐ.Domain, x.val = seedSet ∨ M.mem x.val seedSet → e x = x) ∧
      t.val = a ∧ e t = t ∧
      (∀ k, (v k).val = ((stages i).orbitPoint_m start k).val) ∧
      (∀ k, e (v k) = v (k + 1)) ∧ e (v 0) ≠ v 0 ∧
      YesMetaZFC.SetTheory.Internal.Wt_seq_d I (fun _ : Fin 1 => a) p ∧ edge p original G ∧
      YesMetaZFC.SetTheory.Internal.Num_d n len ∧ YesMetaZFC.SetTheory.Internal.Sformula_d I ω f l F r ∧
      YesMetaZFC.SetTheory.Internal.Sc_num_d I ω f num ∧ YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧
      M.mem bit ω ∧
      (M.mem bit original ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
        (fun x : N.Domain => M.mem x.val a)
        ⟨fun k => (stages i).orbitPoint_m start k.val, fun _ =>
          ⟨a, YesMetaZFC.SetTheory.InnerModel.Relative.la_transitive_l seedSet Kpi tc.1
            (YesMetaZFC.SetTheory.InnerModel.Relative.la_seed_l seedSet Kpi) tc.2.1⟩⟩ φ) ∧
      let ρ : YesMetaZFC.SetTheory.Env Lₐ n := ⟨fun k => v k.val, fun _ => t⟩
      (M.mem bit original ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
        (fun x : Lₐ.Domain => M.mem x.val a) ρ φ) ∧
      (M.mem bit original ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
        (fun x : Lₐ.Domain => M.mem x.val a) (YesMetaZFC.SetTheory.image_env_l e ρ) φ) := by
  intro M ZC
  dsimp only
  intro ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V a
  intro hw wf card above ord en inc src tr weak BX family power graph read shape witness
  intro sourceHeight sourceLayer nx sourceZF tc real seed measure hH i start n φ closed bounded
  exact YesMetaZFC.SetTheory.InnerModel.sharp_seed_measured_real_predicate_inverse_l
    (M := M) (κ := κ) (X := X) (seedSet := seedSet) (nx := nx) ZC
    hw wf card above ord en inc src tr weak BX family power graph read shape witness
    sourceHeight sourceLayer sourceZF tc real seed measure hH i start φ closed bounded
