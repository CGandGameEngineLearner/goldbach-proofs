import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation

/-! # 已比较候选的 Jensen 极限栈

用同一批候选码构造载体的并和扩张子序列的并。各原载体在并序列下仍是
同一个 Jensen 层，其被动截取和主动顶行分别从并序列读出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}}

/-- Definition 4.10 的无最高候选情形。由实际候选集合构造 Jensen 极限层，
    识别候选的真初段及谓词迹，并使任意严格有界的序列行同时从一个候选读出。 -/
theoremₛ js_stack_limit_carrier_l (Z : M.Models ZF) {C : M.Domain}
    (seed : ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s C ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r C → M.mem s C →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B → Js_stack_sequence_comparison_d X η P A Y ζ Q B) :
    ∃ E U b δ T, M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      Ja_value_d E b U ∧ Ra_height_d δ U ∧ Ra_cut_d E U T ∧ Ja_value_d T b U ∧
      (∀ x, M.mem x U ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X) ∧
      (∀ p, M.mem p E ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      (∀ p, M.mem p E → Je_seq_index_below_d p δ) ∧
      (∀ p κ F, Rd_triple_d p δ κ F → ¬ M.mem p E) ∧
      (∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
        M.mem X U ∧ M.mem η δ ∧ Je_seq_passive_cut_d E η P ∧ Js_stack_top_rows_d E η A ∧
        ∃ a B, M.mem a b ∧ Ja_value_d E a X ∧ Ra_cut_d E X B ∧ Ra_cut_d P X B) ∧
      ∀ γ, M.mem γ δ →
        ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem γ η ∧
          ∀ i κ F p, Rd_triple_d p i κ F → (i = γ ∨ M.mem i γ) →
            (M.mem p E ↔ M.mem p P) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨E, rows, indexed, cuts⟩ := js_stack_sequence_union_l Z ordinal higher comparable
  obtain_dep ⟨D, trD, cD, _⟩ := ZF.tc_exists_l I Z C
  obtainₛ U, read := ⟪x ∈ D | ∃ r ∈ C, ∃ X η P A q,
    kpair0_sat_l(q, P, A) ∧ rd_triple0_sat_l(r, X, η, q) ∧ x ∈ X⟫
  have members (x : M.Domain) :
      M.mem x U ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X := by
    constructor
    · intro hx
      obtain_dep ⟨_, r, hr, X, η, P, A, q, pair, triple, member⟩ := (read x).mp hx
      exact ⟨r, X, η, P, A, hr, ⟨q, pair, triple⟩, member⟩
    · rintro ⟨r, X, η, P, A, hr, code, member⟩
      have xD := trD X (code.mem_l trD (trD C cD r hr)).1 x member
      obtain_dep ⟨q, pair, triple⟩ := code
      exact (read x).mpr ⟨xD, r, hr, X, η, P, A, q, pair, triple, member⟩
  have into {r X η P A : M.Domain} (hr : M.mem r C) (code : Rd_quad_d r X η P A) :
      M.MemberSubset X U :=
    fun x hx => (members x).mpr ⟨r, X, η, P, A, hr, code, hx⟩
  have carrierTrans {r X η P A : M.Domain} (hr : M.mem r C) (code : Rd_quad_d r X η P A) :
      M.TransitiveSet X := by
    obtain_dep ⟨a, oa, lev⟩ := (layers hr code).1
    exact ja_value_trans_l K lev
  have before {r s X η P A Y ζ Q B : M.Domain}
      (hr : M.mem r C) (hs : M.mem s C)
      (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q B) (lt : M.mem η ζ) : M.mem X Y := by
    rcases comparable hr hs cr cs with eq | ⟨xy, _, _, _⟩ | ⟨_, gt, _, _⟩
    · exact (KP.mem_irrefl_d k η (eq.2.1.symm ▸ lt)).elim
    · exact xy
    · exact (KP.mem_irrefl_d k ζ ((ordinal hs cs).transitive η lt ζ gt)).elim
  have proper {r X η P A : M.Domain} (hr : M.mem r C) (cr : Rd_quad_d r X η P A) : M.mem X U := by
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, lt⟩ := higher hr cr
    exact into hs cs X (before hr hs cr cs lt)
  have marks {r X η P A : M.Domain} (hr : M.mem r C) (cr : Rd_quad_d r X η P A)
      (p : M.Domain) (pX : M.mem p X) : M.mem p P ↔ M.mem p E := by
    have cut := (cuts hr cr).1 p
    refine ⟨fun hp => (cut.mp hp).1, fun pe => cut.mpr ⟨pe, ?_⟩⟩
    obtain_dep ⟨i, κ, F, oi, tag⟩ := indexed p pe
    have iX : M.mem i X := by
      obtain_dep ⟨q, _, pair⟩ := tag
      exact (pair.mem_l M (carrierTrans hr cr) pX).1
    exact ⟨i, ((layers hr cr).2 i).mpr ⟨iX, oi⟩, κ, F, tag⟩
  have level {r X η P A : M.Domain} (hr : M.mem r C) (cr : Rd_quad_d r X η P A) : Ra_level_d E X := by
    obtain_dep ⟨a, oa, lev⟩ := (layers hr cr).1
    exact ⟨a, oa, ja_value_congr_l K oa lev (marks hr cr)⟩
  have common {r s X η P A Y ζ Q B : M.Domain}
      (hr : M.mem r C) (hs : M.mem s C) (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q B) :
      ∃ t V ν S H, M.mem t C ∧ Rd_quad_d t V ν S H ∧ M.MemberSubset X V ∧ M.MemberSubset Y V := by
    rcases comparable hr hs cr cs with eq | ⟨xy, _, _, _⟩ | ⟨yx, _, _, _⟩
    · exact ⟨s, Y, ζ, Q, B, hs, cs, fun x hx => eq.1 ▸ hx, fun _ hx => hx⟩
    · exact ⟨s, Y, ζ, Q, B, hs, cs, carrierTrans hs cs X xy, fun _ hx => hx⟩
    · exact ⟨r, X, η, P, A, hr, cr, fun _ hx => hx, carrierTrans hr cr Y yx⟩
  have trU : M.TransitiveSet U := by
    intro x xu y yx
    obtain_dep ⟨r, X, η, P, A, hr, cr, xX⟩ := (members x).mp xu
    exact into hr cr y (carrierTrans hr cr x xX y yx)
  have closed : Rd_closed_d U := by
    intro op x y z xU yU zU w hw
    obtain_dep ⟨r, X, η, P, A, hr, cr, xX⟩ := (members x).mp xU
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, yY⟩ := (members y).mp yU
    obtain_dep ⟨t, W, γ, R, F, ht, ct, zW⟩ := (members z).mp zU
    obtain_dep ⟨j, V, ν, S, H, hj, cj, lo, mid⟩ := common hr hs cr cs
    obtain_dep ⟨j', V', ν', S', H', hj', cj', first, last⟩ := common hj ht cj ct
    obtain_dep ⟨d, od, lev⟩ := level hj' cj'
    exact into hj' cj' w ((ja_value_closed_l K od lev).1 op x y z
      (first x (lo x xX)) (first y (mid y yY)) (last z zW) w hw)
  obtain_dep ⟨r₀, X₀, η₀, P₀, A₀, hr₀, cr₀⟩ := seed
  have cover (x : M.Domain) (hx : M.mem x U) :
      ∃ X, M.mem X U ∧ Ra_level_d E X ∧ M.mem x X := by
    obtain_dep ⟨r, X, η, P, A, hr, cr, xX⟩ := (members x).mp hx
    exact ⟨X, proper hr cr, level hr cr, xX⟩
  obtain_dep ⟨b, lim, stack⟩ := ra_level_cover_l Z trU closed ⟨X₀, proper hr₀ cr₀⟩ cover
  obtainₛ δ, readHeight := ⟪i ∈ U | Ord(i)⟫
  have height : Ra_height_d δ U := readHeight
  have ordδ : M.IsOrdinal δ :=
    KP.ordinal_of_transitive_l k
      (fun i hi j ji => (height j).mpr
        ⟨trU i ((height i).mp hi).1 j ji, ((height i).mp hi).2.mem ji⟩)
      (fun i hi => ((height i).mp hi).2)
  have above {r X η P A : M.Domain} (hr : M.mem r C) (cr : Rd_quad_d r X η P A) : M.mem η δ := by
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, lt⟩ := higher hr cr
    have o := ordinal hr cr
    exact (height η).mpr ⟨into hs cs η (((layers hs cs).2 η).mp lt).1, o⟩
  have bound {γ : M.Domain} (hγ : M.mem γ δ) :
      ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem γ η := by
    obtain ⟨inside, oγ⟩ := (height γ).mp hγ
    obtain_dep ⟨r, X, η, P, A, hr, cr, hX⟩ := (members γ).mp inside
    exact ⟨r, X, η, P, A, hr, cr, ((layers hr cr).2 γ).mpr ⟨hX, oγ⟩⟩
  have limHeight : M.IsLimitOrdinal δ := by
    refine ⟨ordδ, ⟨η₀, above hr₀ cr₀⟩, fun γ hγ => ?_⟩
    obtain_dep ⟨r, X, η, P, A, hr, cr, lt⟩ := bound hγ
    exact ⟨η, above hr cr, lt⟩
  have rowBelow (p : M.Domain) (pe : M.mem p E) : Je_seq_index_below_d p δ := by
    obtain_dep ⟨r, X, η, P, A, hr, cr, pp⟩ := (rows p).mp pe
    obtain_dep ⟨i, lt, κ, F, tag⟩ := (((cuts hr cr).1 p).mp pp).2
    exact ⟨i, ordδ.transitive η (above hr cr) i lt, κ, F, tag⟩
  obtain_dep ⟨T, trace⟩ := ra_cut_exists_l k E U
  refine ⟨E, U, b, δ, T, lim, limHeight, stack, height, trace, ja_value_trace_l K lim.1 stack trace,
    members, rows, rowBelow, ?_, ?_, ?_⟩
  · intro p κ F tag pe
    obtain_dep ⟨i, lt, κ', F', tag'⟩ := rowBelow p pe
    exact KP.mem_irrefl_d k δ ((tag'.unique_l tag).1 ▸ lt)
  · intro r X η P A hr cr
    obtain_dep ⟨a, oa, lev⟩ := level hr cr
    obtain ⟨passive, top⟩ := cuts hr cr
    have xU := proper hr cr
    obtain_dep ⟨B, tr⟩ := ra_cut_exists_l k E X
    have localTrace : Ra_cut_d P X B := ra_cut_iff_l.mpr fun p =>
      ((ra_cut_iff_l.mp tr) p).trans (and_congr_right fun hp => (marks hr cr p hp).symm)
    exact ⟨xU, above hr cr, passive, top, a, B, ra_level_lt_l K lim.1 oa stack lev xU, lev, tr, localTrace⟩
  · intro γ hγ
    obtain_dep ⟨r, X, η, P, A, hr, cr, lt⟩ := bound hγ
    refine ⟨r, X, η, P, A, hr, cr, lt, fun i κ F p tag le => ?_⟩
    have iη : M.mem i η :=
      le.elim (fun eq => eq.symm ▸ lt) ((ordinal hr cr).transitive γ lt i)
    exact ⟨fun pe => ((cuts hr cr).1 p).mpr ⟨pe, i, iη, κ, F, tag⟩,
      fun pp => (((cuts hr cr).1 p).mp pp).1⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
