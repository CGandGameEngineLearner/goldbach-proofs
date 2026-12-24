import Conjectures.YesMetaSetTheory.SharpRelativeCodeOrbitRecovery.SeedCodeClassInverse
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate

/-! # 原轨道查询的实数谓词翻译 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对原图上的单个实数名字，把谓词公式编译到同一个任务域。
    原轨道的实际初段占前 n 槽，实数名字占下一槽。
    原码的位由目标结构中的原公式求值确定。 -/
theoremₛ sharp_seed_orbit_named_query_l
    {ω κ c X B Cf Qf S₀ Pf Tf J A Ff a p original O d U P q b : M.Domain}
    (hw : M.IsOmega ω)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ Pf Tf J A Ff)
    (nameB : M.mem a B) (input : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) p)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U P) (transitive : M.TransitiveSet U)
    {nu : Nonempty {x // M.mem x U}}
    (orbit : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) O ω U)
    (coord : Nat → (rt_model_l U nu).Domain)
    (rows : ∀ n k, Num_d n k → Rd_entry_d k (coord n).val O)
    (nameU : M.mem a U) (named : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun _ : Fin 1 => a) q) (hb : M.mem b U)
    (recovered : ∀ v, M.mem v original ↔ M.mem v ω ∧ Sharp_seed_orbit_bit_d (kp_pair_l (ZF.modelsKP Z)) ω J p O d U q b v)
    {n : Nat} (φ : LpExpandedFormula n) (closed : φ.FreeClosed) :
    ∃ len f l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω f l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω f num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      (M.mem bit original ↔ lp_expanded_satisfies_l
        (fun x : (rt_model_l U nu).Domain => M.mem x.val a)
        ⟨fun i => coord i.val, fun _ => ⟨a, nameU⟩⟩ φ) := by
  let N := rt_model_l U nu
  let t : Term (n + 1 + 1) := .bound (Fin.last n).castSucc
  let w (i : Fin n) : Term (n + 1 + 1) := .bound (Fin.castAdd 1 i).castSucc
  let formula := sharp_named_formula_m φ t w
  have free : formula.FreeClosed := sharp_named_formula_closed_l φ closed t w rfl (fun _ => rfl)
  obtain_dep ⟨f, l, F, r, form, decode⟩ :=
    pr_source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z (n := n) (m := 1) hw source.1 formula free
      (show M.MemberSubset U U from fun _ hx => hx) hb
  obtain ⟨len, hlen⟩ := num_exists_l (ZF.modelsKP Z) n
  obtain ⟨one, hone⟩ := num_exists_l (ZF.modelsKP Z) 1
  have lenNat := num_mem_l Z.1 hw hlen
  have param : M.mem p Qf := (family.params p).mpr
    ⟨one, num_mem_l Z.1 hw hone, input.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hone (fun _ => nameB)⟩
  obtain_dep ⟨task, taskIn, inputTask, _⟩ :=
    family.index_l Z ((family.codes f).mpr ⟨l, F, r, form⟩) lenNat param
  obtain_dep ⟨num, number⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
  let oω := hw.isOrdinal (ZF.modelsKP Z)
  have numNat := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw number
  obtain_dep ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (oω.mem numNat) (oω.mem lenNat)
  have bitNat := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw numNat lenNat pair
  let coords (i : Fin n) := (coord i.val).val
  let args : Fin 1 → M.Domain := fun _ => a
  have sourceQuery (s : M.Domain) (cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s O len) :
      Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω d U U b len f q s ↔ lp_expanded_satisfies_l
        (fun x : N.Domain => M.mem x.val a) ⟨fun i => coord i.val, fun _ => ⟨a, nameU⟩⟩ φ := by
    have sf := cut.isSetFunctionFromTo orbit (hw.transitive (ZF.modelsKP Z) len lenNat)
    obtain ⟨values, valuesSeq, _⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hlen sf
    have same : values = coords := by
      funext i
      obtain ⟨k, hk⟩ := num_exists_l (ZF.modelsKP Z) i.val
      have hit := (valuesSeq.entries k (values i)).mpr ⟨i, hk, rfl⟩
      exact orbit.1.2 k _ _ ((cut.2 k (values i)).mp hit).2 (rows i.val k hk)
    have seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) coords s := same ▸ valuesSeq
    let η := YesMetaZFC.SetTheory.Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := P) source.1.2.1 coords args b
      (fun i => (coord i.val).property) (fun _ => nameU) hb
    let τ : Env N (n + 1 + 1) := ⟨η.bound, η.free⟩
    let ρ : Env N n := ⟨fun i => coord i.val, fun _ => ⟨a, nameU⟩⟩
    have nameSlot : t.eval τ = ⟨a, nameU⟩ := by
      apply Subtype.ext
      change Pr_values_l coords args b (Fin.last n).castSucc = a
      rw [Pr_values_l, Fin.lastCases_castSucc]
      have slot : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext rfl
      rw [slot, Fin.addCases_right]
    have coordSlot (i : Fin n) : (w i).eval τ = ρ.bound i := by
      apply Subtype.ext
      change Pr_values_l coords args b (Fin.castAdd 1 i).castSucc = coords i
      simp only [Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left]
    have compiled := decode coords args len q s hlen seq named
      (fun i => (coord i.val).property) (fun _ => nameU)
    have decoded : Formula.satisfies τ formula ↔ Formula.satisfies η formula :=
      smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nu formula τ
    exact compiled.trans (decoded.symm.trans (sharp_named_formula_sat_l
      (rt_model_ext_l Z.1 transitive nu) φ closed ⟨a, nameU⟩ t w τ ρ nameSlot coordSlot))
  refine ⟨len, f, l, F, r, num, bit, hlen, form, number, pair, bitNat, ?_⟩
  constructor
  · intro h
    obtain ⟨_, g, k, sNum, j, s, _, _, _, gNumber, gPair, cut, truth⟩ := (recovered bit).mp h
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z pair gPair
    have same := sc_num_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw number gNumber
    subst g
    exact (sourceQuery s cut).mp truth
  · intro truth
    obtainₛ s, cut := ⟪O ↾ len⟫ using (kp_pair_l (ZF.modelsKP Z))
    exact (recovered bit).mpr ⟨bitNat, f, len, num, task, s, lenNat, taskIn,
      inputTask, number, pair, cut, (sourceQuery s cut).mpr truth⟩

end YesMetaZFC.SetTheory.InnerModel
