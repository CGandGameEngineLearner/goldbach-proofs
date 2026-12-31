import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBranchAttemptBoundedReflection


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The concrete correspondence produced by an actual elementary collapse of
two joint-attempt shells.  The target node and relation carriers are part of
the output, not an input protocol. -/
structure Ja_collapsed_attempt_relation_d
    (I : kpair_convention_l.Interpretation M)
    (ω T Q G E Y W z π A R
     T' Q' G' E' Y' W' z' π' A' R' j : M.Domain) : Prop where
  sourceSpace : Ja_space_d I ω T Q G E Y W z π A R
  targetSpace : Ja_space_d I ω T' Q' G' E' Y' W' z' π' A' R'
  nodeImage : Rd_entry_d A A' j
  relationImage : Rd_entry_d R R' j
  edge_image : ∀ s t s' t',
    Rd_entry_d s s' j → Rd_entry_d t t' j →
    (Rd_entry_d t s R ↔ Rd_entry_d t' s' R')
  extend_image : ∀ s t s' t',
    M.mem s A → M.mem t A → M.mem s' A' → M.mem t' A' →
    Rd_entry_d s s' j → Rd_entry_d t t' j →
    (Ja_extend_d T s t ↔ Ja_extend_d T' s' t')
  code_image : ∀ s s' k P k' P',
    M.mem s A → KPair_d M s k P → KPair_d M s' k' P' →
    Rd_entry_d s s' j → k' = k ∧ Rd_entry_d P P' j
  function_image : ∀ s s' k P k' P' i p p',
    M.mem i ω → M.mem s A →
    KPair_d M s k P → KPair_d M s' k' P' →
    Rd_entry_d s s' j → Rd_entry_d p p' j →
    (Rd_entry_d i p P ↔ Rd_entry_d i p' P')
  tree_image : ∀ s t s' t' k P l Q k' P' l' Q',
    M.mem s A → M.mem t A →
    KPair_d M s k P → KPair_d M t l Q →
    KPair_d M s' k' P' → KPair_d M t' l' Q' →
    Rd_entry_d s s' j → Rd_entry_d t t' j →
    k' = k ∧ l' = l ∧ (Rd_entry_d k l T ↔ Rd_entry_d k l T')

/-- A real bounded elementary shell transports the entire concrete attempt
relation.  In particular, edges of the collapsed relation read back as
compatible-attempt extensions on both sides, while the original ordered-pair
node code keeps its finite label and function graph. -/
theoremₛ ja_collapsed_attempt_relation_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π A R T' Q' G' E' Y' W' z' π' A' R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (sourceSpace : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (targetDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T' Q' G')
    (targetEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q' E')
    (hT : Rd_entry_d T T' j) (hQ : Rd_entry_d Q Q' j)
    (hG : Rd_entry_d G G' j) (hE : Rd_entry_d E E' j)
    (hY : Rd_entry_d Y Y' j) (hW : Rd_entry_d W W' j)
    (hz : Rd_entry_d z z' j) (hπ : Rd_entry_d π π' j)
    (hA : Rd_entry_d A A' j) (hR : Rd_entry_d R R' j) :
    Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R
      T' Q' G' E' Y' W' z' π' A' R' j := by
  have hωω : Rd_entry_d ω ω j :=
    map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive target.transitive mh mv source.omega_mem
  let ρ : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => T | 2 => Q | 3 => G
    | 4 => E | 5 => Y | 6 => W | 7 => z
    | 8 => π | 9 => A | 10 => R, fun _ => ω⟩
  let η : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => T' | 2 => Q' | 3 => G'
    | 4 => E' | 5 => Y' | 6 => W' | 7 => z'
    | 8 => π' | 9 => A' | 10 => R', fun _ => ω⟩
  have hw : ρ.bound 0 = ω := rfl
  have himages : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j :=
    Fin.cases hωω
      (Fin.cases hT
        (Fin.cases hQ
          (Fin.cases hG
            (Fin.cases hE
              (Fin.cases hY
                (Fin.cases hW
                  (Fin.cases hz
                    (Fin.cases hπ
                      (Fin.cases hA
                        (Fin.cases hR (fun i => Fin.elim0 i)))))))))))
  have targetSpace : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T' Q' G' E' Y' W' z' π' A' R' :=
    sourceSpace.full_image_l Z source target mh mv map ρ η hw himages
      targetDiagram targetEnum
  have codeImage : ∀ s s' k P k' P',
      M.mem s A → KPair_d M s k P → KPair_d M s' k' P' →
      Rd_entry_d s s' j → k' = k ∧ Rd_entry_d P P' j := by
    intro s s' k P k' P' hsA hsPair htPair hss'
    obtain_dep ⟨a, b, _, _, hsab, hak, hbp⟩ :=
      map.kpair_preimage_l Z source.omega source.transitive target.transitive
        mh mv hss' htPair
    obtain ⟨ha, hb⟩ := kpair_injective_l M hsab hsPair
    rw [ha] at hak
    rw [hb] at hbp
    have hkω : M.mem k ω := (sourceSpace.node_l Z hsA hsPair).length
    have hkfix : Rd_entry_d k k j :=
      map.natural_l Z source.omega source.transitive target.transitive
        mh mv source.omega_mem k hkω
    exact ⟨map.1.1.1.2 k k' k hak hkfix, hbp⟩
  have functionImage : ∀ s s' k P k' P' i p p',
      M.mem i ω → M.mem s A →
      KPair_d M s k P → KPair_d M s' k' P' →
      Rd_entry_d s s' j → Rd_entry_d p p' j →
      (Rd_entry_d i p P ↔ Rd_entry_d i p' P') := by
    intro s s' k P k' P' i p p' hiω hsA hsPair htPair hss' hpp'
    have hPP' := (codeImage s s' k P k' P' hsA hsPair htPair hss').2
    have hiifix : Rd_entry_d i i j :=
      map.natural_l Z source.omega source.transitive target.transitive
        mh mv source.omega_mem i hiω
    exact map.entry_l Z source.omega source.transitive target.transitive
      mh mv hiifix hpp' hPP'
  have treeImage : ∀ s t s' t' k P l Q k' P' l' Q',
      M.mem s A → M.mem t A →
      KPair_d M s k P → KPair_d M t l Q →
      KPair_d M s' k' P' → KPair_d M t' l' Q' →
      Rd_entry_d s s' j → Rd_entry_d t t' j →
      k' = k ∧ l' = l ∧ (Rd_entry_d k l T ↔ Rd_entry_d k l T') := by
    intro s t s' t' k P l Q k' P' l' Q' hsA htA hsPair htPair hs'Pair ht'Pair hss' htt'
    have hk' := (codeImage s s' k P k' P' hsA hsPair hs'Pair hss').1
    have hl' := (codeImage t t' l Q l' Q' htA htPair ht'Pair htt').1
    have hkω : M.mem k ω := (sourceSpace.node_l Z hsA hsPair).length
    have hlω : M.mem l ω := (sourceSpace.node_l Z htA htPair).length
    have hkfix : Rd_entry_d k k j :=
      map.natural_l Z source.omega source.transitive target.transitive
        mh mv source.omega_mem k hkω
    have hlfix : Rd_entry_d l l j :=
      map.natural_l Z source.omega source.transitive target.transitive
        mh mv source.omega_mem l hlω
    exact ⟨hk', hl', map.entry_l Z source.omega source.transitive target.transitive
      mh mv hkfix hlfix hT⟩
  refine ⟨sourceSpace, targetSpace, hA, hR, ?_, ?_, codeImage, functionImage, treeImage⟩
  · intro s t s' t' hss' htt'
    exact map.entry_l Z source.omega source.transitive target.transitive
      mh mv htt' hss' hR
  · intro s t s' t' hsA htA hsA' htA' hss' htt'
    constructor
    · intro extend
      have edge : Rd_entry_d t s R :=
        (sourceSpace.edges s t).mpr ⟨hsA, htA, extend⟩
      have edge' : Rd_entry_d t' s' R' :=
        (map.entry_l Z source.omega source.transitive target.transitive
          mh mv htt' hss' hR).mp edge
      exact ((targetSpace.edges s' t').mp edge').2.2
    · intro extend'
      have edge' : Rd_entry_d t' s' R' :=
        (targetSpace.edges s' t').mpr ⟨hsA', htA', extend'⟩
      have edge : Rd_entry_d t s R :=
        (map.entry_l Z source.omega source.transitive target.transitive
          mh mv htt' hss' hR).mpr edge'
      exact ((sourceSpace.edges s t).mp edge).2.2

/-- Construct the source attempt carriers from the actual diagram and
enumeration, then collapse them in a real bounded elementary shell.  The only
shell-specific input is closure of the resulting finite carriers; their node
and edge specifications are proved, not assumed. -/
theoremₛ ja_collapsed_attempt_relation_of_shell_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π T' Q' G' E' Y' W' z' π' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E)
    (targetDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T' Q' G')
    (targetEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q' E')
    (payloadClosed : ∀ A R, Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R →
      M.mem A X ∧ M.mem R X)
    (hT : Rd_entry_d T T' j) (hQ : Rd_entry_d Q Q' j)
    (hG : Rd_entry_d G G' j) (hE : Rd_entry_d E E' j)
    (hY : Rd_entry_d Y Y' j) (hW : Rd_entry_d W W' j)
    (hz : Rd_entry_d z z' j) (hπ : Rd_entry_d π π' j) :
    ∃ A R A' R',
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R
        T' Q' G' E' Y' W' z' π' A' R' j := by
  obtain_dep ⟨A, R, sourceSpace⟩ :=
    ja_space_l Z source.omega sourceDiagram sourceEnum (Y := Y) (W := W) (z := z) (π := π)
  obtain_dep ⟨hAX, hRX⟩ := payloadClosed A R sourceSpace
  obtain_dep ⟨A', hA⟩ := map.1.1.2.2 A hAX
  obtain_dep ⟨R', hR⟩ := map.1.1.2.2 R hRX
  exact ⟨A, R, A', R', ja_collapsed_attempt_relation_l Z source target mh mv map
    sourceSpace targetDiagram targetEnum hT hQ hG hE hY hW hz hπ hA.2 hR.2⟩

/-- Exact Round-104 consumer: an actual internal descending attempt branch is
transported point by point, and every image is certified as a node of the
constructed target attempt space. -/
theoremₛ ja_collapsed_attempt_branch_image_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π A R T' Q' G' E' Y' W' z' π' A' R' rows : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (relation : Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R
      T' Q' G' E' Y' W' z' π' A' R' j)
    (branch : Ja_attempt_branch_d ω A R rows) :
    ∃ rows',
      Ja_attempt_branch_d ω A' R' rows' ∧
      ∀ i x y, Rd_entry_d i x rows → Rd_entry_d i y rows' →
        Rd_entry_d x y j ∧
        Ja_cell_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π x ∧
        Ja_cell_d (kp_pair_l (ZF.modelsKP Z)) ω T' Q' G' E' Y' W' z' π' y := by
  exact ja_bounded_attempt_branch_image_l Z source target mh mv map
    relation.sourceSpace relation.targetSpace relation.nodeImage relation.relationImage branch

/-- The same concrete correspondence feeds the Round-104 no-branch reflection
without passing through an abstract isomorphism of well-founded relations. -/
theoremₛ ja_collapsed_attempt_no_branch_reflection_l
    {ω κ K X R₀ μ K' V S₀ c d j
     T Q G E Y W z π A R T' Q' G' E' Y' W' z' π' A' R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (relation : Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R
      T' Q' G' E' Y' W' z' π' A' R' j)
    (bad : ¬ ∃ rows', Ja_attempt_branch_d ω A' R' rows') :
    ¬ ∃ rows, Ja_attempt_branch_d ω A R rows := by
  exact ja_bounded_attempt_no_branch_reflection_l Z source target mh mv map
    relation.sourceSpace relation.targetSpace relation.nodeImage relation.relationImage bad

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
