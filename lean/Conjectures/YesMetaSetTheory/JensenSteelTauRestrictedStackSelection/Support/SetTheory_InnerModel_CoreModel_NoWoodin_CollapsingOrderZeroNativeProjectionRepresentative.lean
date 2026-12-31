import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSourcePushforward


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Recover the ordinary representative of a source-owned singleton-coordinate
function. The resulting source-owned graph is exact, including for nonconstant
representatives. -/
theoremₛ js_order_zero_singleton_projection_descent_l
    {ω μ K X R L F h : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hhX : M.mem h X) (hh : Fn0_d data.D X h) :
    ∃ g, M.mem g X ∧ Fn0_d μ X g ∧
      ∀ s x, Rd_entry_d s x h ↔
        ∃ y, Rd_entry_d s y data.π ∧ Rd_entry_d y x g := by
  obtain_dep ⟨_, model⟩ := owner.code
  have hD : M.mem data.D X := owner.space_mem_l Z data.one_mem data.space
  have hπ : M.mem data.π X := js_order_zero_singleton_projection_source_owned_l Z owner data
  have hπFn : Fn0_d data.D μ data.π := fn0_of_function_l (ZF.modelsKP Z) data.projection
  obtain_dep ⟨B, hBX, boundB⟩ := js_source_value_envelope_l Z owner hhX
  let ρ : Env M 3 :=
    ⟨Fin.cases data.π (Fin.cases h (fun _ => data.D)), fun _ => data.D⟩
  let φ : BinarySchema 3 := { code := closedₛ
    (Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 3))
        (rd_entry0_m .newest (.bound 1) (.bound 4)))) }
  have δ : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  have sat i x : φ.denote ρ i x ↔
      ∃ s, M.mem s data.D ∧ Rd_entry_d s i data.π ∧ Rd_entry_d s x h := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have params : ∀ j, M.mem (ρ.bound j) X :=
    Fin.cases hπ (Fin.cases hhX (fun _ => hD))
  have total i (hi : M.mem i μ) : ∃ x, M.mem x B ∧ φ.denote ρ i x := by
    obtainₛ s, hs, rows := ⟪data.one ↦ i⟫ using (kp_pair_l (ZF.modelsKP Z)) via hi
    have hsD : M.mem s data.D := (data.space s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs)
    have hsi : Rd_entry_d s i data.π :=
      (data.projection_read s i).mpr ⟨hsD, (rows data.zero i).mpr ⟨data.zero_mem, rfl⟩⟩
    obtain_dep ⟨x, _, hsx⟩ := hh.2.1 s hsD
    exact ⟨x, boundB s x hsx, (sat i x).mpr ⟨s, hsD, hsi, hsx⟩⟩
  obtain_dep ⟨g, hgX, hgB, read⟩ := sc_uniform_source_l Z owner.omega owner.transitive
    model owner.theory φ δ ρ params owner.cardinal_mem hBX total
  have hg : Fn0_d μ X g := hgB.mono_target_l (owner.transitive B hBX)
  refine ⟨g, hgX, hg, ?_⟩
  intro s x
  constructor
  · intro hsx
    obtain_dep ⟨i, hi, hsi⟩ := hπFn.2.1 s (hh.bound_l hsx).1
    obtain_dep ⟨y, _, hiy⟩ := hg.2.1 i hi
    obtain_dep ⟨t, _, hti, hty⟩ := (sat i y).mp (read i y hiy)
    have hts := data.projection_injective t s i hti hsi
    have hyx := (fn0_function_l (ZF.modelsKP Z) hh).1.2 s y x (hts ▸ hty) hsx
    exact ⟨i, hsi, hyx ▸ hiy⟩
  · rintro ⟨i, hsi, hix⟩
    obtain_dep ⟨t, _, hti, htx⟩ := (sat i x).mp (read i x hix)
    exact (data.projection_injective t s i hti hsi) ▸ htx

/-- The actual pushforward compares any two native singleton-coordinate
representatives with source-owned ordinary representatives. -/
theoremₛ js_order_zero_singleton_projection_atomic_descent_l
    {ω μ K X R L F U h h' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (push : Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V)
    (uBounds : ∀ A, M.mem A U → M.MemberSubset A μ)
    (vBounds : ∀ B, M.mem B data.V → ∀ s, M.mem s B → M.mem s data.D)
    (hhX : M.mem h X) (hh : Fn0_d data.D X h)
    (hh'X : M.mem h' X) (hh' : Fn0_d data.D X h') :
    ∃ g g', M.mem g X ∧ M.mem g' X ∧ Fn0_d μ X g ∧ Fn0_d μ X g' ∧
      (∀ s x, Rd_entry_d s x h ↔
        ∃ i, Rd_entry_d s i data.π ∧ Rd_entry_d i x g) ∧
      (∀ s x, Rd_entry_d s x h' ↔
        ∃ i, Rd_entry_d s i data.π ∧ Rd_entry_d i x g') ∧
      (Rp_eq_d X U g g' ↔ Rp_eq_d X data.V h h') ∧
      (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R g g' ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X data.V R h h') := by
  obtain_dep ⟨g, hgX, hg, read⟩ := js_order_zero_singleton_projection_descent_l Z owner data hhX hh
  obtain_dep ⟨g', hg'X, hg', read'⟩ := js_order_zero_singleton_projection_descent_l Z owner data hh'X hh'
  exact ⟨g, g', hgX, hg'X, hg, hg', read, read',
    js_order_zero_singleton_eq_transport_l Z data.projection push uBounds vBounds
      data.projection_injective read read',
    js_order_zero_singleton_rel_transport_l Z data.projection push uBounds vBounds
      data.projection_injective read read'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
