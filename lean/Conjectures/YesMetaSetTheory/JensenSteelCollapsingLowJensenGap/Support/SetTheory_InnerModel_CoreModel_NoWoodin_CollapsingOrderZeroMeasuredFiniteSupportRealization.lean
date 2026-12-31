import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredCoordinateNormalization
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroOneGeneratorReduction
import YesMetaZFC.SetTheory.Filter.Finite
import YesMetaZFC.SetTheory.Card.FiniteChoice


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_order_zero_measured_rep_data_d / js_order_zero_measured_rep_data_m
    (μ X U p zero A β g f₀) in M satisfies js_order_zero_measured_rep_data_read_l :=
  ⟪A ∈ U ∧ zero ∈ μ ∧ g ∈ X ∧ fn0_sat_l(μ, μ, g) ∧
    f₀ ∈ X ∧ fn0_sat_l(μ, X, f₀) ∧ rd_entry0_sat_l(f₀, β, p) ∧
    (∀ ξ ∈ μ, ∀ x, rd_entry0_sat_l(ξ, x, g) ↔
      ((ξ ∈ A ∧ rd_entry0_sat_l(ξ, x, f₀)) ∨ (ξ ∉ A ∧ x = zero))) ∧
    rp_eq_sat_l(X, U, f₀, g) ∧ rd_entry0_sat_l(g, β, p)⟫


set_predicate Js_order_zero_measured_rep_on_d / js_order_zero_measured_rep_on_m
    (μ X U p zero A β g) in M satisfies js_order_zero_measured_rep_on_read_l :=
  ⟪∃ f₀ ∈ X, Js_order_zero_measured_rep_data_d(μ, X, U, p, zero, A, β, g, f₀)⟫


set_predicate Js_order_zero_measured_rep_d / js_order_zero_measured_rep_m
    (μ X U p zero β g) in M satisfies js_order_zero_measured_rep_read_l :=
  ⟪∃ A ∈ U, Js_order_zero_measured_rep_on_d(μ, X, U, p, zero, A, β, g)⟫


set_predicate Js_order_zero_measured_coordinate_rep_d / js_order_zero_measured_coordinate_rep_m
    (B a μ X U p zero i g) in M satisfies js_order_zero_measured_coordinate_rep_read_l :=
  ⟪∃ β ∈ B, rd_entry0_sat_l(i, β, a) ∧ Js_order_zero_measured_rep_d(μ, X, U, p, zero, β, g)⟫


set_predicate Js_order_zero_measured_coordinate_set_d / js_order_zero_measured_coordinate_set_m
    (B a μ X U p zero reps i A) in M satisfies js_order_zero_measured_coordinate_set_read_l :=
  ⟪∃ g ∈ X, ∃ β ∈ B, rd_entry0_sat_l(i, g, reps) ∧ rd_entry0_sat_l(i, β, a) ∧
    Js_order_zero_measured_rep_on_d(μ, X, U, p, zero, A, β, g)⟫


set_predicate Js_order_zero_measured_coordinate_original_d / js_order_zero_measured_coordinate_original_m
    (B a μ X U p zero measures reps i f₀) in M
    satisfies js_order_zero_measured_coordinate_original_read_l :=
  ⟪∃ g ∈ X, ∃ β ∈ B, ∃ A ∈ U, rd_entry0_sat_l(i, g, reps) ∧
    rd_entry0_sat_l(i, β, a) ∧ rd_entry0_sat_l(i, A, measures) ∧
    Js_order_zero_measured_rep_data_d(μ, X, U, p, zero, A, β, g, f₀)⟫


set_predicate Js_order_zero_measured_restriction_d / js_order_zero_measured_restriction_m
    (X reps common μ i g) in M satisfies js_order_zero_measured_restriction_read_l :=
  ⟪∃ r ∈ X, rd_entry0_sat_l(i, r, reps) ∧ res0_sat_l(g, r, common, μ)⟫


theoremₛ js_order_zero_source_restriction_mem_l
    {ω c X R A B F G : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hA : M.mem A X) (hB : M.mem B X) (hF : M.mem F X)
    (hG : Res0_d G F A B) : M.mem G X := by
  let ρ : Env M 3 := ⟨Fin.cases A (Fin.cases B (fun _ => F)), fun _ => F⟩
  let ψ : UnarySchema 3 := { code := closedₛ
    (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (rd_entry0_m (.bound 1) .newest (.bound 5))))) }
  have δ : Formula.IsDelta0 ψ.code.erase := by
    simp only [schema_read, ψ]
    exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))
  have sat p : ψ.denote ρ p ↔ ∃ a, M.mem a A ∧ ∃ b, M.mem b B ∧
      KPair_d M p a b ∧ Rd_entry_d a b F := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨G', hG'X, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω hX hm theory ψ δ ρ
    (Fin.cases hA (Fin.cases hB (fun _ => hF))) hF
  have same : G' = G := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro hp
      obtain_dep ⟨hpF, hs⟩ := (read p).mp hp
      obtain_dep ⟨a, ha, b, hb, code, hab⟩ := (sat p).mp hs
      have habG : Rd_entry_d a b G := (hG.2.2 a ha b hb).mpr ⟨p, code, hpF⟩
      obtain_dep ⟨q, hq, hqG⟩ := habG
      exact kpair_unique_l M Z.1 hq code ▸ hqG
    · intro hpG
      obtain_dep ⟨a, ha, b, hb, code⟩ := hG.2.1 p hpG
      exact (read p).mpr ⟨hG.1 p hpG,
        (sat p).mpr ⟨a, ha, b, hb, code, ⟨p, code, hG.1 p hpG⟩⟩⟩
  exact same ▸ hG'X

structure Js_order_zero_measured_finite_support_realization_d
    (μ μ' X U p F C n a γ zero : M.Domain) : Type u where
  common : M.Domain
  range : M.Domain
  measures : M.Domain
  originals : M.Domain
  reps : M.Domain
  restricted : M.Domain
  common_mem : M.mem common X
  common_ultra : M.mem common U
  common_read : ∀ ξ, M.mem ξ common ↔ M.mem ξ μ ∧
    ∀ i, M.mem i n → ∀ A, M.mem A U → Rd_entry_d i A measures → M.mem ξ A
  range_mem : M.mem range X
  range_exact : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) range restricted
  measures_mem : M.mem measures X
  originals_mem : M.mem originals X
  reps_mem : M.mem reps X
  restricted_mem : M.mem restricted X
  measures_fn : Fn0_d n U measures
  originals_fn : Fn0_d n X originals
  reps_fn : Fn0_d n X reps
  restricted_fn : Fn0_d n range restricted
  zero_mem : M.mem zero μ
  zero_empty : ∀ z, ¬ M.mem z zero
  values_fn : Fn0_d n μ' γ
  coordinate : ∀ i, M.mem i n → ∀ g, Rd_entry_d i g restricted →
    ∃ β A f₀ r y,
      Rd_entry_d i β a ∧ Rd_entry_d i A measures ∧
      Rd_entry_d i f₀ originals ∧ Rd_entry_d i r reps ∧
      M.mem y μ' ∧ Rd_entry_d i y γ ∧ Rd_entry_d β y F ∧
      Js_order_zero_measured_rep_data_d μ X U p zero A β r f₀ ∧
      Fn0_d common μ g ∧
      (∀ ξ x, Rd_entry_d ξ x g ↔ M.mem ξ common ∧ Rd_entry_d ξ x r) ∧
      (∀ ξ x, M.mem ξ common → (Rd_entry_d ξ x r ↔ Rd_entry_d ξ x f₀))

theoremₛ js_order_zero_measured_finite_support_realization_l
    {ω μ K X R U Y j μ' n a γ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hU : M.mem U X)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hjμ : Rd_entry_d μ μ' j)
    (hn : M.mem n ω)
    (haX : M.mem a X)
    (ha : Fn0_d n cert.C a)
    (hγ : Fn0_d n μ' γ)
    (hcollapse : ∀ i b y, M.mem i n → Rd_entry_d i b a →
      Rd_entry_d i y γ → Rd_entry_d b y cert.F) :
    ∃ zero, Nonempty (Js_order_zero_measured_finite_support_realization_d
        Z μ μ' X U cert.p cert.F cert.C n a γ zero) := by
  obtain_dep ⟨_c, sourceModel⟩ := owner.code
  obtain_dep ⟨zero, hzero, hzeroω⟩ := owner.omega.1.1
  have hzeroμ : M.mem zero μ := owner.below zero hzeroω
  obtain_dep ⟨B, hBX, rangeB⟩ := sc_range_source_l Z owner.omega owner.transitive
    sourceModel owner.theory haX

  let ρG : Env M 7 := ⟨Fin.cases B (Fin.cases a (Fin.cases μ (Fin.cases X
    (Fin.cases U (Fin.cases cert.p (fun _ => zero)))))), fun _ => zero⟩
  let φG : BinarySchema 7 := { code := closedₛ
    (js_order_zero_measured_coordinate_rep_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest) }
  have satG i g : φG.denote ρG i g ↔
      Js_order_zero_measured_coordinate_rep_d B a μ X U cert.p zero i g :=
    readₛ js_order_zero_measured_coordinate_rep_read_l Z.1 ..
  have htotalG : ∀ i, M.mem i n → ∃ g, M.mem g X ∧ φG.denote ρG i g := by
    intro i hi
    obtain_dep ⟨b, hb, hib⟩ := ha.2.1 i hi
    obtain_dep ⟨y, hy, hiy⟩ := hγ.2.1 i hi
    have hby := hcollapse i b y hi hib hiy
    obtain_dep ⟨A, zero', f₀, g, hAU, _, hEmpty, hf₀X, hf₀, hf₀b,
      hgX, hg, read, heq, hgb, _⟩ :=
      js_order_zero_measured_coordinate_l Z owner hU cert realizer hjμ
        hb hby hy
    have hz : zero' = zero := Z.1.eq_of_empty_l hEmpty hzero
    subst zero'
    have readExt ξ hξ x := (read ξ hξ x).trans
      (or_congr Iff.rfl (and_congr_right fun _ => ⟨
        fun e => by subst x; exact fun _ => Iff.rfl,
        Z.1.eq_of_same_members x zero⟩))
    have hdata : Js_order_zero_measured_rep_data_d μ X U cert.p zero A b g f₀ :=
      ⟨hAU, hzeroμ, hgX, hg, hf₀X, hf₀, hf₀b, readExt, heq, hgb⟩
    have hrep : Js_order_zero_measured_rep_d μ X U cert.p zero b g :=
      ⟨A, hAU, f₀, hf₀X, hdata⟩
    exact ⟨g, hgX, (satG i g).mpr ⟨b, (rangeB b).mpr ⟨i, hib⟩, hib, hrep⟩⟩
  obtain_dep ⟨reps, hrepsFrom, hrepsSelect⟩ :=
    ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega hn φG ρG htotalG
  have hreps : Fn0_d n X reps := fn0_of_function_l (ZF.modelsKP Z) hrepsFrom
  have hrepsX : M.mem reps X := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive
    (owner.algebra_l (ZF.modelsKP Z)).pair (owner.algebra_l (ZF.modelsKP Z)).union owner.omega_mem
    (fun _ h => h) hn hreps
  let ρA : Env M 8 := ⟨Fin.cases B (Fin.cases a (Fin.cases μ (Fin.cases X
    (Fin.cases U (Fin.cases cert.p (Fin.cases zero (fun _ => reps))))))), fun _ => zero⟩
  let φA : BinarySchema 8 := { code := closedₛ
    (js_order_zero_measured_coordinate_set_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest) }
  have satA i A : φA.denote ρA i A ↔
      Js_order_zero_measured_coordinate_set_d B a μ X U cert.p zero reps i A :=
    readₛ js_order_zero_measured_coordinate_set_read_l Z.1 ..
  have htotalA : ∀ i, M.mem i n → ∃ A, M.mem A U ∧ φA.denote ρA i A := by
    intro i hi
    obtain_dep ⟨g, hg, hig⟩ := hreps.2.1 i hi
    obtain_dep ⟨β, hbB, hib, hrep⟩ := (satG i g).mp (hrepsSelect i g hig)
    obtain_dep ⟨A, hAU, f₀, hf₀X, hdata⟩ := hrep
    exact ⟨A, hAU,
      (satA i A).mpr ⟨g, hg, β, hbB, hig, hib, f₀, hf₀X, hdata⟩⟩
  obtain_dep ⟨measures, hmeasuresFrom, hmeasuresSelect⟩ :=
    ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega hn φA ρA htotalA
  have hmeasures : Fn0_d n U measures := fn0_of_function_l (ZF.modelsKP Z) hmeasuresFrom
  have hmeasuresX : M.mem measures X := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive
    (owner.algebra_l (ZF.modelsKP Z)).pair (owner.algebra_l (ZF.modelsKP Z)).union owner.omega_mem
    (owner.transitive U hU) hn hmeasures

  let ρ0 : Env M 9 := ⟨Fin.cases B (Fin.cases a (Fin.cases μ (Fin.cases X
    (Fin.cases U (Fin.cases cert.p (Fin.cases zero (Fin.cases measures (fun _ => reps)))))))),
    fun _ => zero⟩
  let φ0 : BinarySchema 9 := { code := closedₛ
    (js_order_zero_measured_coordinate_original_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest) }
  have sat0 i f₀ : φ0.denote ρ0 i f₀ ↔
      Js_order_zero_measured_coordinate_original_d B a μ X U cert.p zero measures reps i f₀ :=
    readₛ js_order_zero_measured_coordinate_original_read_l Z.1 ..
  have htotal0 : ∀ i, M.mem i n → ∃ f₀, M.mem f₀ X ∧ φ0.denote ρ0 i f₀ := by
    intro i hi
    obtain_dep ⟨g, hg, hig⟩ := hreps.2.1 i hi
    obtain_dep ⟨A, hA, hiA⟩ := hmeasures.2.1 i hi
    obtain_dep ⟨g', _, β, hbB, hig', hib, hrepOn⟩ :=
      (satA i A).mp (hmeasuresSelect i A hiA)
    obtain_dep ⟨f₀, hf₀X, hdata⟩ := hrepOn
    have hgg : g' = g := (fn0_function_l (ZF.modelsKP Z) hreps).1.2 i g' g hig' hig
    subst g'
    exact ⟨f₀, hf₀X, (sat0 i f₀).mpr
      ⟨g, hg, β, hbB, A, hA, hig, hib, hiA, hdata⟩⟩
  obtain_dep ⟨originals, horiginalsFrom, horiginalsSelect⟩ :=
    ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega hn φ0 ρ0 htotal0
  have horiginals : Fn0_d n X originals := fn0_of_function_l (ZF.modelsKP Z) horiginalsFrom
  have horiginalsX : M.mem originals X := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive
    (owner.algebra_l (ZF.modelsKP Z)).pair (owner.algebra_l (ZF.modelsKP Z)).union owner.omega_mem
    (fun _ h => h) hn horiginals
  have horiginalSpec : ∀ i A f₀ r β, M.mem i n →
      Rd_entry_d i A measures → Rd_entry_d i f₀ originals →
      Rd_entry_d i r reps → Rd_entry_d i β a →
      Js_order_zero_measured_rep_data_d μ X U cert.p zero A β r f₀ := by
    intro i A f₀ r β hi hiA hif0 hir hib
    obtain_dep ⟨g, hgX, β', hbB, A', hAU, hig, hib', hiA', hdata⟩ :=
      (sat0 i f₀).mp (horiginalsSelect i f₀ hif0)
    have hgr : g = r := (fn0_function_l (ZF.modelsKP Z) hreps).1.2 i g r hig hir
    have hβ : β' = β := (fn0_function_l (ZF.modelsKP Z) ha).1.2 i β' β hib' hib
    have hA' : A' = A := (fn0_function_l (ZF.modelsKP Z) hmeasures).1.2 i A' A hiA' hiA
    subst g
    subst β'
    subst A'
    exact hdata

  obtain_dep ⟨C, hCU, hC⟩ := finite_meet_l Z owner.omega cert.ultra.base n hn measures hmeasures
  let ρψ : Env M 3 := ⟨Fin.cases n (Fin.cases U (fun _ => measures)), fun _ => μ⟩
  let ψ : UnarySchema 3 := { code := closedₛ
    (Formula.forallMem (.bound 1)
      (Formula.forallMem (.bound 3)
        (.imp (rd_entry0_m (.bound 1) .newest (.bound 5))
          (.mem (.bound 2) .newest)))) }
  have δψ : Formula.IsDelta0 ψ.code.erase := by
    simp only [schema_read, ψ]
    exact .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem _ _)))
  have satψ ξ : ψ.denote ρψ ξ ↔
      ∀ i, M.mem i n → ∀ A, M.mem A U → Rd_entry_d i A measures → M.mem ξ A := by
    simp only [ψ, schema_eval, Formula.satisfies_mem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1]
    rfl
  have hρψ : ∀ i, M.mem (ρψ.bound i) X :=
    Fin.cases (owner.transitive ω owner.omega_mem n hn) (Fin.cases hU (fun _ => hmeasuresX))
  obtain_dep ⟨common, hcommonX, hcommonSep⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive sourceModel owner.theory
      ψ δψ ρψ hρψ owner.cardinal_mem
  have hcommonSpec ξ : M.mem ξ common ↔ M.mem ξ μ ∧
      ∀ i, M.mem i n → ∀ A, M.mem A U → Rd_entry_d i A measures → M.mem ξ A :=
    (hcommonSep ξ).trans (and_congr_right fun _ => satψ ξ)
  have hcommonSubμ : M.MemberSubset common μ := fun ξ hξ => ((hcommonSpec ξ).mp hξ).1
  have hCsubCommon : M.MemberSubset C common := by
    intro ξ hξ
    refine (hcommonSpec ξ).mpr ⟨cert.ultra.base.bounds C hCU ξ hξ, ?_⟩
    intro i hi A hAU hiA
    exact hC i A hi hiA ξ hξ
  have hcommonU : M.mem common U :=
    cert.ultra.upward C common hCU hcommonX hcommonSubμ hCsubCommon

  let ρR : Env M 4 := ⟨Fin.cases X (Fin.cases reps (Fin.cases common (fun _ => μ))), fun _ => X⟩
  let φR : BinarySchema 4 := { code := closedₛ
    (js_order_zero_measured_restriction_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 1) .newest) }
  have satR i g : φR.denote ρR i g ↔
      Js_order_zero_measured_restriction_d X reps common μ i g :=
    readₛ js_order_zero_measured_restriction_read_l Z.1 ..
  have htotalR : ∀ i, M.mem i n → ∃ g, M.mem g X ∧ φR.denote ρR i g := by
    intro i hi
    obtain_dep ⟨r, hr, hir⟩ := hreps.2.1 i hi
    obtain_dep ⟨g, hg⟩ := res0_exists_l (ZF.modelsKP Z) r common μ
    have hgX := js_order_zero_source_restriction_mem_l Z owner.omega owner.transitive
      sourceModel owner.theory hcommonX owner.cardinal_mem hr hg
    exact ⟨g, hgX, (satR i g).mpr ⟨r, hr, hir, hg⟩⟩
  obtain_dep ⟨restricted, hrestrictedFrom, hrestrictedSelect⟩ :=
    ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega hn φR ρR htotalR
  have hrestricted : Fn0_d n X restricted := fn0_of_function_l (ZF.modelsKP Z) hrestrictedFrom
  have hrestrictedX : M.mem restricted X := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive
    (owner.algebra_l (ZF.modelsKP Z)).pair (owner.algebra_l (ZF.modelsKP Z)).union owner.omega_mem
    (fun _ h => h) hn hrestricted
  obtain_dep ⟨D, hDX, rangeD⟩ := sc_range_source_l Z owner.omega owner.transitive
    sourceModel owner.theory hrestrictedX
  have hrestrictedD : Fn0_d n D restricted := hrestricted.retarget_l
    (fun i g hig => (rangeD g).mpr ⟨i, hig⟩)

  refine ⟨zero, ⟨{
    common := common
    range := D
    measures := measures
    originals := originals
    reps := reps
    restricted := restricted
    common_mem := hcommonX
    common_ultra := hcommonU
    common_read := hcommonSpec
    range_mem := hDX
    range_exact := rangeD
    measures_mem := hmeasuresX
    originals_mem := horiginalsX
    reps_mem := hrepsX
    restricted_mem := hrestrictedX
    measures_fn := hmeasures
    originals_fn := horiginals
    reps_fn := hreps
    restricted_fn := hrestrictedD
    zero_mem := hzeroμ
    zero_empty := hzero
    values_fn := hγ
    coordinate := ?_
  }⟩⟩
  intro i hi g hig
  obtain_dep ⟨r, hrX, hir, hres⟩ := (satR i g).mp (hrestrictedSelect i g hig)
  obtain_dep ⟨β, hb, hib⟩ := ha.2.1 i hi
  obtain_dep ⟨A, hA, hiA⟩ := hmeasures.2.1 i hi
  obtain_dep ⟨f₀, hf₀, hif₀⟩ := horiginals.2.1 i hi
  obtain_dep ⟨y, hy, hiy⟩ := hγ.2.1 i hi
  have hby := hcollapse i β y hi hib hiy
  have hdata := horiginalSpec i A f₀ r β hi hiA hif₀ hir hib
  rcases (And.intro hdata True.intro).1 with ⟨hAU, hzeroμ, hrX', hrFn, hf₀X', hf₀Fn, hf₀b, hread, heq, hrb⟩
  have hresFn := res0_restriction_l (ZF.modelsKP Z) hrFn hres
  have hgFn : Fn0_d common μ g := fn0_of_function_l (ZF.modelsKP Z)
    (hresFn.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) hrFn)
      (fun ξ hξ => ((hcommonSpec ξ).mp hξ).1))
  have hgRead : ∀ ξ x, Rd_entry_d ξ x g ↔
      M.mem ξ common ∧ Rd_entry_d ξ x r := by
    exact hresFn.2
  have hagree : ∀ ξ x, M.mem ξ common → (Rd_entry_d ξ x r ↔ Rd_entry_d ξ x f₀) := by
    intro ξ x hξ
    have hξA : M.mem ξ A := ((hcommonSpec ξ).mp hξ).2 i hi A hAU hiA
    have hξμ := ((hcommonSpec ξ).mp hξ).1
    constructor
    · intro hξxr
      rcases (hread ξ hξμ x).mp hξxr with ⟨_, hξxf⟩ | ⟨hξnot, _⟩
      · exact hξxf
      · exact (hξnot hξA).elim
    · intro hξxf
      exact (hread ξ hξμ x).mpr (Or.inl ⟨hξA, hξxf⟩)
  exact ⟨β, A, f₀, r, y, hib, hiA, hif₀, hir, hy, hiy, hby, hdata, hgFn, hgRead, hagree⟩

theoremₛ js_order_zero_measured_finite_support_realization_composition_l
    {ω μ K X R n E h : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hn : M.mem n ω)
    (target : Ep_space_d μ n E)
    {μ' U p F C a γ zero : M.Domain}
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U p F C n a γ zero)
    (hhX : M.mem h X) (hh : Fn0_d E X h) :
    ∃ r k, M.mem r X ∧ Fn0_d data.common E r ∧
      (∀ s u, Rd_entry_d s u r ↔ M.mem s data.common ∧
        Js_order_zero_coordinate_tuple_d n data.range μ E data.restricted s u) ∧
      M.mem k X ∧ Fn0_d data.common X k ∧ Cp0_d data.common E X r h k ∧
      ∀ s x, Rd_entry_d s x k ↔ ∃ u, Rd_entry_d s u r ∧ Rd_entry_d u x h := by
  have hcoord : ∀ i, M.mem i n → ∀ g, Rd_entry_d i g data.restricted →
      Fn0_d data.common μ g := by
    intro i hi g hig
    obtain_dep ⟨β, A, f₀, full, y, hib, hiA, hif₀, hifull, hy, hiy, hby,
      hdata, hgFn, hgRead, hagree⟩ := data.coordinate i hi g hig
    exact hgFn
  exact js_order_zero_finite_support_coordinate_composition_l Z source hn target
    data.common_mem data.range_mem data.restricted_mem data.restricted_fn hcoord hhX hh

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
