import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceInternalCofinality

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_prefix_pair_d / js_prefix_pair_m (d η p) in M using Z.1 :=
  ⟪∃ i ∈ d, ∃ y ∈ η, kpair0_sat_l(p, i, y)⟫

/-- Restrict the original graph to an ordinal initialSegment inside the same source. -/
theoremₛ js_source_prefix_graph_l
    {ω c X R κ η f d : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hdX : M.mem d X) (hηX : M.mem η X) (hfX : M.mem f X)
    (sub : M.MemberSubset d κ) (hf : Fn0_d κ η f) :
    ∃ g, M.mem g X ∧ Fn0_d d η g ∧
      ∀ i y, Rd_entry_d i y g ↔ M.mem i d ∧ Rd_entry_d i y f := by
  let φ : UnarySchema 2 := { code := closedₛ js_prefix_pair_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases η (fun _ => d), fun _ => η⟩
  have hDelta : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ, js_prefix_pair_m]
    exact .existsMem _ (.existsMem _ (kpair0_delta_l ..))
  have read p : φ.denote ρ p ↔ ∃ i, M.mem i d ∧ ∃ y, M.mem y η ∧ KPair_d M p i y := by
    simp only [φ, schema_eval, js_prefix_pair_m, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨g, hgX, hg⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω hX hm theory φ hDelta ρ
    (Fin.cases hηX (fun _ => hdX)) hfX
  have edge i y : Rd_entry_d i y g ↔ M.mem i d ∧ Rd_entry_d i y f := by
    constructor
    · rintro ⟨p, pair, hpg⟩
      obtain_dep ⟨hpf, hread⟩ := (hg p).mp hpg
      obtain_dep ⟨i', hi', y', _, pair'⟩ := (read p).mp hread
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨hi', p, pair, hpf⟩
    · rintro ⟨hi, p, pair, hpf⟩
      exact ⟨p, pair, (hg p).mpr ⟨hpf, (read p).mpr
        ⟨i, hi, y, (hf.bound_l ⟨p, pair, hpf⟩).2, pair⟩⟩⟩
  have graph : Fn0_d d η g := by
    refine ⟨fun p hp => (read p).mp ((hg p).mp hp).2, ?_, ?_⟩
    · intro i hi
      obtain_dep ⟨y, hy, iy⟩ := hf.2.1 i (sub i hi)
      exact ⟨y, hy, (edge i y).mpr ⟨hi, iy⟩⟩
    · intro i hi y hy z hz iy iz
      exact hf.2.2 i (sub i hi) y hy z hz ((edge i y).mp iy).2 ((edge i z).mp iz).2
  exact ⟨g, hgX, graph, edge⟩

/-- Minimality bounds every proper initialSegment in the target ordinal. -/
theoremₛ js_source_shortest_prefix_bounded_l
    {ω c X R κ η f : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hηX : M.mem η X) (hfX : M.mem f X)
    (cf : Js_internal_cofinality_d X κ η) (cofinal : Js_cofinal_map_d f κ η) :
    ∀ d, M.mem d κ → ∃ b, M.mem b η ∧
      ∀ i y, M.mem i d → Rd_entry_d i y f → M.mem y b := by
  intro d hd
  obtain_dep ⟨g, hgX, hg, edge⟩ := js_source_prefix_graph_l Z hω hX hm theory
    (hX κ cf.member d hd) hηX hfX (cf.ordinal.transitive d hd) cofinal.1
  apply Classical.byContradiction
  intro unbounded
  apply cf.least d g hd hgX
  refine ⟨hg, ?_⟩
  intro b hb
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨b', hb', hbb'⟩ := cf.limit.2.2 b hb
  apply unbounded
  refine ⟨b', hb', ?_⟩
  intro i y hi iy
  have hy := (cofinal.1.bound_l iy).2
  rcases cf.limit.1.compare_eq_l Z.1 hy hb' with he | hyb' | hb'y
  · subst y
    exact (no ⟨i, hi, b', hb', (edge i b').mpr ⟨hi, iy⟩, hbb'⟩).elim
  · exact hyb'
  · exact (no ⟨i, hi, y, hy, (edge i y).mpr ⟨hi, iy⟩,
      (cf.limit.1.mem hy).transitive b' hb'y b hbb'⟩).elim

/-- A shortest cofinal graph into a limit ordinal has limit domain. -/
theoremₛ js_source_shortest_domain_limit_l
    {ω c X R κ η : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hηX : M.mem η X) (cf : Js_internal_cofinality_d X κ η) :
    M.IsLimitOrdinal κ := by
  obtain_dep ⟨f, hfX, hf⟩ := cf.cofinal
  refine ⟨cf.ordinal, ?_, ?_⟩
  · obtain_dep ⟨b, hb⟩ := cf.limit.2.1
    obtain_dep ⟨i, hi, _, _, _, _⟩ := hf.2 b hb
    exact ⟨i, hi⟩
  · intro d hd
    apply Classical.byContradiction
    intro max
    obtain_dep ⟨b, hb, bound⟩ :=
      js_source_shortest_prefix_bounded_l Z hω hX hm theory hηX hfX cf hf d hd
    obtain_dep ⟨y, hy, dy⟩ := hf.1.2.1 d hd
    have contradict (a : M.Domain) (ha : M.mem a η)
        (hbLe : b = a ∨ M.mem b a) (hyLe : y = a ∨ M.mem y a) : False := by
      obtain_dep ⟨i, hi, v, _, iv, hav⟩ := hf.2 a ha
      rcases cf.ordinal.compare_eq_l Z.1 hi hd with eq | hid | hdi
      · subst i
        have ve := (fn0_function_l (ZF.modelsKP Z) hf.1).1.2 d v y iv dy
        subst v
        rcases hyLe with he | hya
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (he ▸ hav)
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) y ((cf.limit.1.mem hy).transitive a hav y hya)
      · have hvb := bound i v hid iv
        have hva : M.mem v a := hbLe.elim (fun eq => eq ▸ hvb)
          (fun hba => (cf.limit.1.mem ha).transitive b hba v hvb)
        exact KP.mem_irrefl_d (ZF.modelsKP Z) a ((cf.limit.1.mem ha).transitive v hva a hav)
      · exact max ⟨i, hi, hdi⟩
    rcases cf.limit.1.compare_eq_l Z.1 hb hy with eq | hby | hyb
    · exact contradict y hy (Or.inl eq) (Or.inl rfl)
    · exact contradict y hy (Or.inr hby) (Or.inl rfl)
    · exact contradict b hb (Or.inl rfl) (Or.inr hyb)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
