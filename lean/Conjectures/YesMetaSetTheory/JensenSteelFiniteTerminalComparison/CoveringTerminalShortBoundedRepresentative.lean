import YesMetaZFC.SetTheory.LargeCardinal.Extender.Value
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 原短超幂中的有界子集代表

在原根逐点分离临界点内的迹。对同一原支撑使用有界 Łoś，
把源内的逐点交计算送到实际传递短超幂。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原代表的点值可在原根内统一取与原临界点的交。 -/
theoremₛ js_cover_short_clip_function_l
    {ω ν K X R D f A : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (hD : M.mem D X) (hf : M.mem f X) (fn : Fn0_d D X f)
    (hA : M.mem A X) (power : Source_d X ν A) :
    ∃ g, M.mem g X ∧ Fn0_d D A g ∧
      ∀ s v w, Rd_entry_d s v f → Rd_entry_d s w g →
        ∀ x, M.mem x w ↔ M.mem x ν ∧ M.mem x v := by
  obtain_dep ⟨_, model⟩ := root.code
  obtain_dep ⟨_, V, hVX, hF⟩ := root.function_l Z hf fn
  let ψ : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
  have localTrace v (hv : M.mem v X) : ∃ w, M.mem w A ∧
      ∀ x, M.mem x w ↔ M.mem x ν ∧ M.mem x v := by
    let η : Env M 1 := ⟨fun _ => v, fun _ => v⟩
    obtain_dep ⟨w, hwX, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive model root.theory
      ψ (by
        simp only [schema_read, ψ]
        exact .mem ..)
      η (fun _ => hv) root.cardinal_mem
    have trace x : M.mem x w ↔ M.mem x ν ∧ M.mem x v := by
      have evaluate : ψ.denote η x ↔ M.mem x v := by
        simp only [ψ, schema_eval, Formula.satisfies_mem_iff]
        rfl
      exact (spec x).trans (and_congr Iff.rfl evaluate)
    exact ⟨w, (power w).mpr ⟨hwX, fun x hx => ((trace x).mp hx).1⟩, trace⟩
  let φ : BinarySchema 3 := { code := closedₛ (Formula.existsMem (.bound 3)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (Formula.forallMem (.bound 5)
        (.iff (.mem .newest (.bound 2)) (.mem .newest (.bound 1)))))) }
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases V (fun _ => ν)), fun _ => ν⟩
  have sat s w : φ.denote ρ s w ↔ ∃ z, M.mem z V ∧ Rd_entry_d s z f ∧
      ∀ x, M.mem x ν → (M.mem x w ↔ M.mem x z) := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g, hg, clipFn, clip⟩ := sc_uniform_source_l Z root.omega root.transitive model root.theory
    φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (.iff (.mem ..) (.mem ..)))))
    ρ (Fin.cases hf (Fin.cases hVX (fun _ => root.cardinal_mem))) hD hA
    (fun s hs => by
      obtain_dep ⟨v, hv, hsv⟩ := fn.2.1 s hs
      obtain_dep ⟨w, hw, atW⟩ := localTrace v hv
      exact ⟨w, hw, (sat s w).mpr ⟨v, (hF.bound_l hsv).2, hsv, fun x hx =>
        (atW x).trans ⟨And.right, fun h => ⟨hx, h⟩⟩⟩⟩)
  refine ⟨g, hg, clipFn, fun s v w hsv hsw x => ?_⟩
  obtain_dep ⟨z, _, hsz, trace⟩ := (sat s w).mp (clip s w hsw)
  have same := (fn0_function_l (ZF.modelsKP Z) fn).1.2 s z v hsz hsv
  subst z
  constructor
  · intro hx
    have bound := ((power w).mp (clipFn.bound_l hsw).2).2 x hx
    exact ⟨bound, (trace x bound).mp hx⟩
  · rintro ⟨hx, hxv⟩
    exact (trace x hx).mpr hxv

/-- 同一实际支撑上，原临界点的常值代表把点值截交解释成短超幂中的交。 -/
theoremₛ js_cover_short_clip_value_l (AM : M.Models ZFC)
    {ω ν K X R B G J O U₀ A p t V q P Q c d N S e
      m D a f k x ν' T : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R)
    (family : Em_source_d ω ν B X G)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X G)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R G J O U₀ A p t V)
    (limit : Di_limit_d A p t V q P Q)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P Q)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P N e)
    (trans : M.TransitiveSet N)
    (hT : M.mem T X) (power : Source_d X ν T)
    (hm : M.mem m ω) (ha : Fn0_d m B a) (space : Ep_space_d ν m D)
    (value : Ep_value_d q e a f x)
    (constantValue : Ep_value_d q e a k ν') (constant : Rs_const_d D ν k)
    (constantFn : Fn0_d D X k) :
    ∃ g y, M.mem g X ∧ Fn0_d D T g ∧ Ep_value_d q e a g y ∧
      ∀ z, M.mem z y ↔ M.mem z ν' ∧ M.mem z x := by
  let Z₀ := ZFC.models_zf_l AM
  let K₀ := ZF.modelsKP Z₀
  have old := value
  obtain_dep ⟨E, rep, _⟩ := old
  obtain_dep ⟨hf, n, _, af, fn⟩ := rep.source_l Z₀ family system limit
  have same := af.domain_eq_l Z₀.1 ha
  subst n
  have hD := root.space_mem_l Z₀ hm space
  obtain_dep ⟨g, hg, clipFn, trace⟩ := js_cover_short_clip_function_l Z₀ root hD hf
    (fn.at_l Z₀.1 space) hT power
  have haJ := rep.index_l Z₀ system limit
  obtain_dep ⟨F, hF, fg⟩ := ep_repr_exists_l Z₀ family system limit haJ ha space hg
    (clipFn.mono_target_l (root.transitive T hT))
  obtain_dep ⟨y, _, Fy⟩ := collapse.1.1.2.2 F hF
  have clipValue : Ep_value_d q e a g y := ⟨F, fg, Fy⟩
  obtain_dep ⟨U, haU⟩ := family.total m a hm ha
  let φ : Formula 1 3 := .conj (Formula.subset .newest (.bound 2))
    (Formula.forallMem (.bound 2) (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2))))
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]
  have delta : φ.IsDelta0 := .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.mem ..)))
  have sat (ρ : Env M 3) : Formula.satisfies ρ φ ↔
      M.MemberSubset (ρ.bound 0) (ρ.bound 2) ∧
        ∀ z, M.mem z (ρ.bound 2) → (M.mem z (ρ.bound 0) ↔ M.mem z (ρ.bound 1)) := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff]
    rfl
  let functions : Fin 3 → M.Domain := Fin.cases g (Fin.cases f (fun _ => k))
  let ρ : Env M 3 := ⟨Fin.cases y (Fin.cases x (fun _ => ν')), fun _ => ν'⟩
  have values i : Ep_value_d q e a (functions i) (ρ.bound i) :=
    Fin.cases clipValue (Fin.cases value (fun _ => constantValue)) i
  have los := ep_delta_value_l AM root family coherent system limit model trans target collapse
    haJ ha space haU φ closed delta functions ρ values
  have truth : Formula.satisfies ρ φ := los.mpr
    ⟨D, hD, (family.at_l Z₀.1 haU ha space).base.top, fun _ hs => hs, by
      intro s hs η entries
      have atConst := (fn0_function_l K₀ constantFn).1.2 s ν (η.bound 2)
        (constant s hs) (entries 2)
      have atPoint := trace s (η.bound 1) (η.bound 0) (entries 1) (entries 0)
      refine (sat η).mpr ⟨fun z hz => atConst ▸ ((atPoint z).mp hz).1, ?_⟩
      intro z hz
      exact (atPoint z).trans ⟨And.right, fun h => ⟨atConst.symm ▸ hz, h⟩⟩⟩
  obtain ⟨sub, equal⟩ := (sat ρ).mp truth
  exact ⟨g, y, hg, clipFn, clipValue, fun z => ⟨fun hz => ⟨sub z hz, (equal z (sub z hz)).mp hz⟩,
    fun ⟨hz, hzx⟩ => (equal z hz).mpr hzx⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
