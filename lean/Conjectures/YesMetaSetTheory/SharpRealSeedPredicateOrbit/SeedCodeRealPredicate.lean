import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedCodeLiteralName
import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedCodeRealOrbitQuery
import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.SeedPredicateShift
import Conjectures.YesMetaSetTheory.SharpRealSeedPredicateOrbit.MeasuredNamedDelta0ClassTruth

/-! # 同一实数种子和谓词的原轨道码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Relative
universe u
variable {M : Structure.{u}}

private theorem sharp_real_seed_class_query_l (Z : M.Models ZF) {a S : M.Domain}
    (tc : Tc_d a S)
    (f : (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain → (ja_model_l Z a).Domain)
    (onto : Function.Surjective f) (val : ∀ x, (f x).val = x.val)
    (name : (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain) (named : name.val = a)
    {n : Nat} (φ : LpExpandedFormula n) (closed : φ.FreeClosed)
    (ρ : Env (Relative.la_model_l S (ZF.models_kpi_l Z)) n) :
    lp_expanded_satisfies_l
      (fun x : (Relative.la_model_l S (ZF.models_kpi_l Z)).Domain => M.mem x.val a) ρ φ ↔
    lp_expanded_satisfies_l (fun x : (ja_model_l Z a).Domain => M.mem x.val a)
      (image_env_l f ρ) φ := by
  let N := Relative.la_model_l S (ZF.models_kpi_l Z)
  let L := ja_model_l Z a
  have member (x y : N.Domain) : N.mem x y ↔ L.mem (f x) (f y) := by
    change M.mem x.val y.val ↔ M.mem (f x).val (f y).val
    rw [val x, val y]
  have elementary : Pe_d (M := N) (N := L) f :=
    fun q _ σ => formula_image_l f onto member q σ
  have trace (x : L.Domain) : M.mem x.val a ↔ M.mem x.val (f name).val := by
    rw [val name, named]
  have source :
      (fun x : N.Domain => M.mem x.val a) = (fun x : N.Domain => N.mem x name) := by
    funext x
    change M.mem x.val a = M.mem x.val name.val
    rw [named]
  rw [source]
  exact sharp_ja_trace_formula_image_l Z (Relative.la_model_ext_l S (ZF.models_kpi_l Z) tc.1)
    name (f name) trace f elementary rfl φ closed ρ

variable (ZC : M.Models ZFC)

/-- 以原实数 a 的单点传递闭包为种子，使用同一个全类自嵌入和原长项商。
    同一原图行的码位同时读取 L(a) 与 L[a] 在实际轨道初段上的谓词公式。
    在 L[a] 中应用原轨道的后继图，所得像仍读同一位。 -/
theoremₛ sharp_seed_measured_real_predicate_inverse_l
    {ω θ κ B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet V a : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ) (ord : M.IsOrdinal κ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D L) (BX : M.MemberSubset B X)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (power : M.IsPowerSetOf W ω) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G Qf W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J G)
    (shape : ∀ p U v, Rd_entry_d p U G → M.mem v U →
      ∃ k f n q, M.mem k J ∧ Mc_task_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) k f n p ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω f q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q n v)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : Relative.Ja_value_d (M := M) seedSet κ X)
    {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} (sourceZF : (rt_model_l X nx).Models ZF)
    (tc : Tc_d a seedSet) (real : M.MemberSubset a ω)
    (seed : ∀ x, x = seedSet ∨ M.mem x seedSet → M.mem x B)
    (measure : Nm_measure_d κ V) (hH : M.mem H V)
    (i : (fun ω : M.Domain => {i : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω i}) ω) (start : (fun X : M.Domain => {x // M.mem x X}) i.val)
    {n : Nat} (φ : LpExpandedFormula n) (closed : φ.FreeClosed)
    (bounded : (sharp_named_formula_m φ (.newest : Term (n + 1))
      (fun k => .bound k.succ)).IsDelta0) :
    let N := Relative.la_model_l seedSet (ZF.models_kpi_l (ZFC.models_zf_l ZC))
    let Lₐ := ja_model_l (ZFC.models_zf_l ZC) a
    ∃ Δ : M.Domain,
    ∃ stages : ∀ k : (fun ω : M.Domain => {i : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω i}) ω, SharpSeedCodeStage_m (ZFC.models_zf_l ZC) ω B T Δ seedSet k.val,
    ∃ (j : N.Domain → N.Domain) (e : Lₐ.Domain → Lₐ.Domain) (t : Lₐ.Domain)
      (v : Nat → Lₐ.Domain) (p original len f l F r num bit : M.Domain),
      Pe_d j ∧
      (∀ x y : N.Domain, j x = y ↔ ∃ k : (fun ω : M.Domain => {i : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω i}) ω, Rd_entry_d x.val y.val (stages k).graph) ∧
      (∀ x : N.Domain, x.val = seedSet ∨ M.mem x.val seedSet → j x = x) ∧
      Pe_d e ∧
      (∀ x y : Lₐ.Domain, e x = y ↔ ∃ k : (fun ω : M.Domain => {i : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω i}) ω, Rd_entry_d x.val y.val (stages k).graph) ∧
      (∀ x : Lₐ.Domain, x.val = seedSet ∨ M.mem x.val seedSet → e x = x) ∧
      t.val = a ∧ e t = t ∧
      (∀ k, (v k).val = ((stages i).orbitPoint_m start k).val) ∧
      (∀ k, e (v k) = v (k + 1)) ∧ e (v 0) ≠ v 0 ∧
      Wt_seq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ : Fin 1 => a) p ∧ Rd_entry_d p original G ∧
      Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω f l F r ∧ Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω f num ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) num len bit ∧ M.mem bit ω ∧
      (M.mem bit original ↔ lp_expanded_satisfies_l (fun x : N.Domain => M.mem x.val a)
        ⟨fun k => (stages i).orbitPoint_m start k.val,
          fun _ => ⟨a, Relative.la_transitive_l seedSet (ZF.models_kpi_l (ZFC.models_zf_l ZC)) tc.1
            (Relative.la_seed_l seedSet (ZF.models_kpi_l (ZFC.models_zf_l ZC))) tc.2.1⟩⟩ φ) ∧
      let ρ : Env Lₐ n := ⟨fun k => v k.val, fun _ => t⟩
      (M.mem bit original ↔ lp_expanded_satisfies_l (fun x : Lₐ.Domain => M.mem x.val a) ρ φ) ∧
      (M.mem bit original ↔ lp_expanded_satisfies_l (fun x : Lₐ.Domain => M.mem x.val a)
        (image_env_l e ρ) φ) := by
  let Kpi := ZF.models_kpi_l (ZFC.models_zf_l ZC)
  let N := Relative.la_model_l seedSet Kpi
  let Lₐ := ja_model_l (ZFC.models_zf_l ZC) a
  let name : N.Domain := ⟨a, Relative.la_transitive_l seedSet Kpi tc.1
    (Relative.la_seed_l seedSet Kpi) tc.2.1⟩
  have same (x : M.Domain) : Relative.La_d seedSet x ↔ Ja_member_d a x :=
    la_iff_ja_of_ordinal_bound_l (ZFC.models_zf_l ZC) tc (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))) real x
  let g (x : N.Domain) : Lₐ.Domain := ⟨x.val, (same x.val).mp x.property⟩
  have onto : Function.Surjective g := fun x =>
    ⟨⟨x.val, (same x.val).mpr x.property⟩, Subtype.ext rfl⟩
  have owned (x : M.Domain) (xa : M.mem x a) : Ja_member_d a x :=
    ja_member_ordinal_l (ZFC.models_zf_l ZC) a (hw.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l ZC)) x (real x xa))
  have sourceShift := sharp_seed_measured_code_full_shift_l (M := M) (κ := κ) (X := X)
    (seedSet := seedSet) (nx := nx) ZC hw wf card above ord en inc src tr weak BX family
    power graph read shape witness sourceHeight sourceLayer sourceZF tc.1 seed measure hH
  obtain ⟨Δ, bits, codeAndShift⟩ := sourceShift
  obtain ⟨codes, stages, j, laws⟩ := codeAndShift
  obtain ⟨ej, actual, fixed, _⟩ := laws
  obtain ⟨fwd, e, t, ee, vals, action, named, fixedT, fixedPredicate, truth⟩ :=
    sharp_ja_of_seed_shift_l (ZFC.models_zf_l ZC) tc owned j ej fixed
  have edges (x y : Lₐ.Domain) : e x = y ↔ ∃ k : (fun ω : M.Domain => {i : M.Domain // M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω i}) ω, Rd_entry_d x.val y.val (stages k).graph := by
    have compare : e x = y ↔ j (fwd x) = fwd y := by
      constructor
      · intro eq
        exact Subtype.ext ((action x).symm.trans ((congrArg Subtype.val eq).trans (vals y).symm))
      · intro eq
        exact Subtype.ext ((action x).trans ((congrArg Subtype.val eq).trans (vals y)))
    exact compare.trans (by simpa only [vals] using actual (fwd x) (fwd y))
  let stage := stages i
  let oldOrbit := stage.orbitPoint_m start
  let v (k : Nat) : Lₐ.Domain := g (oldOrbit k)
  have nameB := seed a (Or.inr tc.2.1)
  let names : Fin 1 → (fun X : M.Domain => {x // M.mem x X}) B := fun _ => ⟨a, nameB⟩
  obtain ⟨p, params⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) (fun k => (names k).val)
  obtain ⟨one, hone⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 1
  have pIn : M.mem p Qf := (family.params p).mpr
    ⟨one, num_mem_l (ZFC.models_zf_l ZC).1 hw hone, params.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) hone (fun k => (names k).property)⟩
  obtain ⟨original, _, entry⟩ := graph.2.2 p pIn
  have cover : M.MemberSubset ω θ := card.1.transitive ω above
  obtain ⟨Δ', bits', bp, ind⟩ := sharp_seed_blueprint_of_code_graph_l (ZFC.models_zf_l ZC) hw family graph read cover en inc
  have sameBlueprint := (ZFC.models_zf_l ZC).1.eq_of_same_members Δ' Δ (fun k => (bits' k).trans (bits k).symm)
  subst Δ'
  have cap : M.MemberSubset H κ := measure.ultra.1.1 H hH
  have κX : M.MemberSubset κ X := fun x hx => ((sourceHeight x).mp hx).1
  have HX : M.MemberSubset H X := fun x hx => κX x (cap x hx)
  have originalRecovery := stage.recover_orbit_code_l (j := j)
    hw wf src tr weak BX HX ord κX cap family bp ind cover en inc witness
    start (fun x y xy => (actual x y).mpr ⟨i, xy⟩) names params (codes p original entry)
  obtain ⟨O, d, P', q, b, recovered, orbit, _, rows, successor, _, model, hb, args, decode, eq⟩ :=
    originalRecovery
  subst recovered
  have next (k : Nat) : e (v k) = v (k + 1) := by
    apply (edges _ _).mpr
    exact (actual (oldOrbit k) (oldOrbit (k + 1))).mp (successor k)
  have moved : e (v 0) ≠ v 0 := by
    intro eq
    have sameValue : (oldOrbit 1).val = (oldOrbit 0).val := by
      have orbitEq : v 1 = v 0 := (next 0).symm.trans eq
      have valueEq := congrArg (fun x : Lₐ.Domain => x.val) orbitEq
      exact valueEq
    have lower : M.mem (oldOrbit 0).val (oldOrbit 1).val :=
      stage.generatorIncreasing start (stage.next start) (stage.nextSpec start).predecessor_mem
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) _ (sameValue ▸ lower)
  have literal : (stage.termInClass_m (.gen (.inl ⟨a, nameB⟩))).val = a :=
    stage.literal_seed_name_l hw wf src tr weak BX HX ord κX cap family bp ind
      cover en inc witness tc.1 seed a (Or.inr tc.2.1) nameB
  have nameU : M.mem a stage.U := by
    have inside := (stage.collapse (stage.quotient.term (.gen (.inl ⟨a, nameB⟩)))).property
    change M.mem (stage.termInClass_m (.gen (.inl ⟨a, nameB⟩))).val stage.U at inside
    exact literal ▸ inside
  have qNames : Wt_seq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ : Fin 1 => a) q := by simpa only [names, literal] using args
  let localOrbit (k : Nat) : (rt_model_l stage.U stage.nonempty).Domain :=
    stage.collapse (stage.quotient.term (.gen (.inr (stage.orbitIndex_m start k))))
  obtain ⟨len, f, l, F, r, num, bit, arity, formula, number, pair, natural, bitLocal⟩ :=
    sharp_seed_orbit_named_query_l (ZFC.models_zf_l ZC) hw family nameB params model stage.layer.target_transitive
      (nu := stage.nonempty) orbit localOrbit rows nameU qNames hb decode φ closed
  have inPred : Ja_member_d a stage.U :=
    (same stage.U).mp (Relative.la_layer_l seedSet Kpi ⟨stage.layer.height, stage.layer.level⟩)
  let ρLocal : Env (rt_model_l stage.U stage.nonempty) n :=
    ⟨fun k => localOrbit k.val, fun _ => ⟨a, nameU⟩⟩
  let ρ : Env Lₐ n := ⟨fun k => v k.val, fun _ => t⟩
  let η : Env N n := ⟨fun k => oldOrbit k.val, fun _ => name⟩
  have imageLocal : image_env_l (sharp_named_layer_class_map_l (ZFC.models_zf_l ZC) inPred) ρLocal = ρ := by
    change (⟨fun k => sharp_named_layer_class_map_l (ZFC.models_zf_l ZC) inPred (localOrbit k.val),
      fun _ => sharp_named_layer_class_map_l (ZFC.models_zf_l ZC) inPred ⟨a, nameU⟩⟩ : Env Lₐ n) = _
    rw [Env.mk.injEq]
    exact ⟨funext (fun _ => Subtype.ext rfl), funext (fun _ => Subtype.ext named.symm)⟩
  have imageSeed : image_env_l g η = ρ := by
    change (⟨fun k => g (oldOrbit k.val), fun _ => g name⟩ : Env Lₐ n) = _
    rw [Env.mk.injEq]
    exact ⟨rfl, funext (fun _ => Subtype.ext named.symm)⟩
  have localTruth := sharp_named_delta0_layer_class_l (ZFC.models_zf_l ZC) inPred stage.layer.target_transitive
    nameU φ closed bounded ρLocal
  rw [imageLocal] at localTruth
  have namedTruth : M.mem bit original ↔
      lp_expanded_satisfies_l (fun x : Lₐ.Domain => M.mem x.val a) ρ φ := bitLocal.trans localTruth
  have seedTruth := sharp_real_seed_class_query_l (ZFC.models_zf_l ZC) tc g onto (fun _ => rfl) name rfl φ closed η
  rw [imageSeed] at seedTruth
  refine ⟨Δ, stages, j, e, t, v, p, original, len, f, l, F, r, num, bit, ?_⟩
  refine ⟨ej, actual, fixed, ee, edges, fixedPredicate, named, fixedT, ?_⟩
  refine ⟨(fun _ => rfl), next, moved, params, entry, ?_⟩
  exact ⟨arity, formula, number, pair, natural, namedTruth.trans seedTruth.symm,
    namedTruth, namedTruth.trans (truth φ closed ρ)⟩

end YesMetaZFC.SetTheory.InnerModel
