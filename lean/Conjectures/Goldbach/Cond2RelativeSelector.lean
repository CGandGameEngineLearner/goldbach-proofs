import Mathlib

open CategoryTheory

private lemma exists_continuous_on_clopen {Y E : Type} [TopologicalSpace Y]
    [TopologicalSpace E] [DecidableEq E] (C : Set E) (G : Set (Y × E)) :
    ∀ (L : List (Set Y × E)),
      (∀ p ∈ L, IsClopen p.1 ∧ p.2 ∈ C ∧ ∀ y ∈ p.1, (y, p.2) ∈ G) →
      ∀ (base : ContinuousMap Y E),
        (∀ y, base y ∈ C) →
        ∃ g : ContinuousMap Y E,
          (∀ y, y ∉ (L.map Prod.fst).foldr (· ∪ ·) ∅ → g y = base y) ∧
          (∀ y ∈ (L.map Prod.fst).foldr (· ∪ ·) ∅, g y ∈ C ∧ (y, g y) ∈ G) ∧
          (∀ y, g y ∈ C) ∧
          (Set.range g \ Set.range base ⊆ (L.map Prod.snd).toFinset) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ base hbaseC
    exact ⟨base, fun _ _ => rfl, fun _ h => h.elim, hbaseC, by
      intro x hx
      exact (hx.2 hx.1).elim⟩
  | cons p L' ih =>
    intro hL base hbaseC
    have hp := hL p (by simp only [List.mem_cons, true_or])
    have hL' : ∀ q ∈ L', IsClopen q.1 ∧ q.2 ∈ C ∧ ∀ y ∈ q.1, (y, q.2) ∈ G :=
      fun q hq => hL q (by simp only [List.mem_cons, hq, or_true])
    obtain ⟨g', houtside, hinside, hg'C, hrange⟩ := ih hL' base hbaseC
    let g_fun : Y → E := fun y => if y ∈ p.1 then p.2 else g' y
    have hg_cont : Continuous g_fun := by
      refine Continuous.if ?_ continuous_const g'.continuous
      intro y hy
      have hfr : frontier {x | x ∈ p.1} = ∅ := hp.1.frontier_eq
      rw [hfr] at hy
      exact hy.elim
    refine ⟨⟨g_fun, hg_cont⟩, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.map_cons, List.foldr_cons, Set.mem_union, not_or] at hy
      show (if y ∈ p.1 then p.2 else g' y) = base y
      rw [if_neg hy.1]
      exact houtside y hy.2
    · intro y hy
      simp only [List.map_cons, List.foldr_cons, Set.mem_union] at hy
      show (if y ∈ p.1 then p.2 else g' y) ∈ C ∧ (y, if y ∈ p.1 then p.2 else g' y) ∈ G
      by_cases hyp : y ∈ p.1
      · rw [if_pos hyp]
        exact ⟨hp.2.1, hp.2.2 y hyp⟩
      · rw [if_neg hyp]
        exact hinside y (hy.resolve_left hyp)
    · intro y
      show (if y ∈ p.1 then p.2 else g' y) ∈ C
      by_cases hyp : y ∈ p.1
      · rw [if_pos hyp]
        exact hp.2.1
      · rw [if_neg hyp]
        exact hg'C y
    · intro x hx
      obtain ⟨⟨y, rfl⟩, hxnot⟩ := hx
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_coe, Finset.mem_insert]
      show (if y ∈ p.1 then p.2 else g' y) = p.2 ∨
        (if y ∈ p.1 then p.2 else g' y) ∈ (L'.map Prod.snd).toFinset
      by_cases hyp : y ∈ p.1
      · left
        rw [if_pos hyp]
      · right
        change (if y ∈ p.1 then p.2 else g' y) ∉ Set.range base at hxnot
        rw [if_neg hyp] at hxnot ⊢
        have := hrange ⟨⟨y, rfl⟩, hxnot⟩
        simpa only [Finset.mem_coe] using this

private lemma exists_clopen_list_cover {Y E : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] [TopologicalSpace E]
    (C : Set E) (G : Set (Y × E)) (K : Set Y)
    (hG : IsOpen G) (hK : IsCompact K) (hcov : ∀ y : Y, ∃ z ∈ C, (y, z) ∈ G) :
    ∃ L : List (Set Y × E),
      (∀ p ∈ L, IsClopen p.1 ∧ p.2 ∈ C ∧ ∀ y ∈ p.1, (y, p.2) ∈ G) ∧
      (K ⊆ (L.map Prod.fst).foldr (· ∪ ·) ∅) := by
  classical
  have hloc : ∀ y : Y,
      ∃ V : Set Y, ∃ z ∈ C, IsClopen V ∧ y ∈ V ∧ ∀ y' ∈ V, (y', z) ∈ G := by
    intro y
    obtain ⟨z, hzC, hyzG⟩ := hcov y
    have hopenU : IsOpen {y' : Y | (y', z) ∈ G} :=
      hG.preimage (continuous_id.prodMk continuous_const)
    have hmemU : y ∈ {y' : Y | (y', z) ∈ G} := hyzG
    obtain ⟨V, hVclopen, hyV, hVU⟩ :=
      (isTopologicalBasis_isClopen (X := Y)).exists_subset_of_mem_open hmemU hopenU
    exact ⟨V, z, hzC, hVclopen, hyV, fun y' hy' => hVU hy'⟩
  let Vfun : Y → Set Y := fun y => (hloc y).choose
  let zfun : Y → E := fun y => (hloc y).choose_spec.choose
  have hV_spec : ∀ y : Y,
      IsClopen (Vfun y) ∧ y ∈ Vfun y ∧ zfun y ∈ C ∧ ∀ y' ∈ Vfun y, (y', zfun y) ∈ G := by
    intro y
    have h := (hloc y).choose_spec.choose_spec
    exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2⟩
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun y _ => (hV_spec y).1.isOpen)
    (fun y _ => Set.mem_iUnion₂.mpr ⟨y, Set.mem_univ y, (hV_spec y).2.1⟩)
  let L : List (Set Y × E) := ht_fin.toFinset.toList.map (fun y => (Vfun y, zfun y))
  refine ⟨L, ?_, ?_⟩
  · intro p hp
    simp only [L, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset] at hp
    obtain ⟨y, _, rfl⟩ := hp
    have hs := hV_spec y
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  · intro y hy
    obtain ⟨y0, hy0t, hyV0⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    have hmem : Vfun y0 ∈ L.map Prod.fst := by
      simp only [L, List.map_map, List.mem_map, Finset.mem_toList,
        Set.Finite.mem_toFinset, Function.comp_apply]
      exact ⟨y0, hy0t, rfl⟩
    have hfold : ∀ (S : List (Set Y)) (W : Set Y),
        W ∈ S → W ⊆ S.foldr (· ∪ ·) ∅ := by
      intro S W hW
      induction S with
      | nil => cases hW
      | cons a S' ih =>
        intro x hx
        simp only [List.foldr_cons, Set.mem_union]
        rcases List.mem_cons.mp hW with rfl | hW'
        · exact Or.inl hx
        · exact Or.inr (ih hW' hx)
    exact hfold (L.map Prod.fst) (Vfun y0) hmem hyV0

theorem Conjectures.Goldbach.Cond2RelativeSelector : (∀ (Y : LightProfinite.{0}) (E : Type) [TopologicalSpace E] (A : Set Y)
    (C : Set E) (G : Set (Y × E)) (f : ContinuousMap A E),
  IsClosed A → IsOpen G → (∀ y : Y, ∃ z ∈ C, (y,z) ∈ G) →
    (∀ a : A, f a ∈ C ∧ (a.val, f a) ∈ G) →
    ∃ g : ContinuousMap Y E, (∀ a : A, g a = f a) ∧
      (∀ y : Y, g y ∈ C ∧ (y,g y) ∈ G) ∧ (Set.range g \ Set.range f).Finite) := by
  classical
  intro Y E _ A C G f hAclosed hGopen hcov hf
  by_cases hAne : A.Nonempty
  · haveI : Nonempty A := hAne.to_subtype
    haveI : CompactSpace A := isCompact_iff_compactSpace.mp hAclosed.isCompact
    let A_lp : LightProfinite.{0} := LightProfinite.of A
    let ι : A_lp ⟶ Y := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
    haveI : Mono ι := (CompHausLike.mono_iff_injective ι).mpr Subtype.val_injective
    obtain ⟨r_hom, hr_eq⟩ := Injective.factors (𝟙 A_lp) ι
    let r : ContinuousMap Y A := r_hom.hom.hom
    have hr_val : ∀ a : A, r a.val = a := by
      intro a
      have h := congrArg (fun φ : A_lp ⟶ A_lp => φ.hom.hom a) hr_eq
      exact h
    let base : ContinuousMap Y E := f.comp r
    have hbase_eq : ∀ a : A, base a.val = f a := by
      intro a
      show f (r a.val) = f a
      rw [hr_val a]
    have hbase_C : ∀ y : Y, base y ∈ C := fun y => (hf (r y)).1
    let W : Set Y := {y : Y | (y, base y) ∈ G}
    have hWopen : IsOpen W := hGopen.preimage (continuous_id.prodMk base.continuous)
    have hAW : A ⊆ W := by
      intro a ha
      show (a, base a) ∈ G
      rw [hbase_eq ⟨a, ha⟩]
      exact (hf ⟨a, ha⟩).2
    have hUloc : ∀ a : A, ∃ U : Set Y, IsClopen U ∧ a.val ∈ U ∧ U ⊆ W := by
      intro a
      exact (isTopologicalBasis_isClopen (X := Y)).exists_subset_of_mem_open (hAW a.property) hWopen
    obtain ⟨tU, htU_cov⟩ := hAclosed.isCompact.elim_finite_subcover
      (fun a : A => (hUloc a).choose)
      (fun a : A => (hUloc a).choose_spec.1.isOpen)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (hUloc ⟨y, hy⟩).choose_spec.2.1⟩)
    let U : Set Y := ⋃ a ∈ tU, (hUloc a).choose
    have hUclopen : IsClopen U :=
      isClopen_biUnion_finset (fun a _ => (hUloc a).choose_spec.1)
    have hAU : A ⊆ U := htU_cov
    have hUW : U ⊆ W := by
      intro y hy
      obtain ⟨a, _, hya⟩ := Set.mem_iUnion₂.mp hy
      exact (hUloc a).choose_spec.2.2 hya
    obtain ⟨L0, hL0_spec, hL0_cov⟩ := exists_clopen_list_cover C G Uᶜ hGopen
      hUclopen.compl.isClosed.isCompact hcov
    let L : List (Set Y × E) := L0.map (fun p => (p.1 ∩ Uᶜ, p.2))
    have hL_spec : ∀ p ∈ L, IsClopen p.1 ∧ p.2 ∈ C ∧ ∀ y ∈ p.1, (y, p.2) ∈ G := by
      intro p hp
      simp only [L, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hqs := hL0_spec q hq
      exact ⟨hqs.1.inter hUclopen.compl, hqs.2.1, fun y hy => hqs.2.2 y hy.1⟩
    obtain ⟨g, houtside, hinside, _, hrange⟩ := exists_continuous_on_clopen C G L hL_spec base hbase_C
    have hsub_compl : (L.map Prod.fst).foldr (· ∪ ·) ∅ ⊆ Uᶜ := by
      have haux : ∀ (M : List (Set Y × E)),
          (∀ p ∈ M, p.1 ⊆ Uᶜ) → (M.map Prod.fst).foldr (· ∪ ·) ∅ ⊆ Uᶜ := by
        intro M
        induction M with
        | nil =>
          intro _ x hx
          exact hx.elim
        | cons q M' ih =>
          intro hM x hx
          simp only [List.map_cons, List.foldr_cons, Set.mem_union] at hx
          rcases hx with hxq | hxM'
          · exact hM q (by simp only [List.mem_cons, true_or]) hxq
          · exact ih (fun r hr => hM r (by simp only [List.mem_cons, hr, or_true])) hxM'
      exact haux L (fun p hp => by
        simp only [L, List.mem_map] at hp
        obtain ⟨q, _, rfl⟩ := hp
        exact Set.inter_subset_right)
    have hcompl_sub : Uᶜ ⊆ (L.map Prod.fst).foldr (· ∪ ·) ∅ := by
      intro y hy
      have hy0 : y ∈ (L0.map Prod.fst).foldr (· ∪ ·) ∅ := hL0_cov hy
      have haux : ∀ (M : List (Set Y × E)),
          y ∈ (M.map Prod.fst).foldr (· ∪ ·) ∅ →
          y ∈ ((M.map (fun p => (p.1 ∩ Uᶜ, p.2))).map Prod.fst).foldr (· ∪ ·) ∅ := by
        intro M
        induction M with
        | nil => exact id
        | cons q M' ih =>
          intro hM
          simp only [List.map_cons, List.foldr_cons, Set.mem_union] at hM ⊢
          rcases hM with hxq | hxM'
          · exact Or.inl ⟨hxq, hy⟩
          · exact Or.inr (ih hxM')
      exact haux L0 hy0
    refine ⟨g, ?_, ?_, ?_⟩
    · intro a
      have haU : a.val ∈ U := hAU a.property
      have haNot : a.val ∉ (L.map Prod.fst).foldr (· ∪ ·) ∅ :=
        fun h => hsub_compl h haU
      rw [houtside a.val haNot, hbase_eq a]
    · intro y
      by_cases hyU : y ∈ U
      · have hyNot : y ∉ (L.map Prod.fst).foldr (· ∪ ·) ∅ :=
          fun h => hsub_compl h hyU
        rw [houtside y hyNot]
        exact ⟨hbase_C y, hUW hyU⟩
      · exact hinside y (hcompl_sub hyU)
    · have hbase_sub_f : Set.range base ⊆ Set.range f := by
        rintro _ ⟨y, rfl⟩
        exact ⟨r y, rfl⟩
      have hsub : Set.range g \ Set.range f ⊆ ((L.map Prod.snd).toFinset : Set E) := by
        intro x hx
        exact hrange ⟨hx.1, fun hb => hx.2 (hbase_sub_f hb)⟩
      exact (L.map Prod.snd).toFinset.finite_toSet.subset hsub
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    by_cases hYne : Nonempty Y
    · obtain ⟨y0⟩ := hYne
      obtain ⟨z0, hz0C, _⟩ := hcov y0
      let base : ContinuousMap Y E := ContinuousMap.const Y z0
      obtain ⟨L, hL_spec, hL_cov⟩ := exists_clopen_list_cover C G Set.univ hGopen
        isCompact_univ hcov
      obtain ⟨g, _, hinside, _, hrange⟩ := exists_continuous_on_clopen C G L hL_spec base (fun _ => hz0C)
      refine ⟨g, ?_, ?_, ?_⟩
      · intro a
        exact (hAne ⟨a.val, a.property⟩).elim
      · intro y
        exact hinside y (hL_cov (Set.mem_univ y))
      · have hbase_fin : (Set.range base).Finite :=
          (Set.finite_singleton z0).subset (by rintro _ ⟨_, rfl⟩; rfl)
        have hsub : Set.range g \ Set.range f ⊆ Set.range base ∪ ((L.map Prod.snd).toFinset : Set E) := by
          intro x hx
          by_cases hxb : x ∈ Set.range base
          · exact Or.inl hxb
          · exact Or.inr (hrange ⟨hx.1, hxb⟩)
        exact (hbase_fin.union (L.map Prod.snd).toFinset.finite_toSet).subset hsub
    · haveI : IsEmpty Y := not_nonempty_iff.mp hYne
      let g : ContinuousMap Y E := ⟨isEmptyElim, continuous_of_discreteTopology⟩
      refine ⟨g, fun a => isEmptyElim a.val, fun y => isEmptyElim y, ?_⟩
      have hsub : Set.range g \ Set.range f = ∅ := by
        ext x
        simp only [Set.mem_diff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨y, _⟩, _⟩
        exact isEmptyElim y
      rw [hsub]
      exact Set.finite_empty
