import Mathlib

theorem Conjectures.MolsTen.LatinRectangleCompletion : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R : Finset ι), (∀ r ∈ R, ∀ c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → ∃ Y : ι → ι → ι, (∀ r ∈ R, ∀ c : ι, Y r c = X r c) ∧ (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) := by
  intro ι _ _ X₀ R₀ hX₀r hX₀c
  have hExtend : ∀ (X : ι → ι → ι) (R : Finset ι),
      (∀ r ∈ R, ∀ c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) →
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ c : ι, X r₁ c = X r₂ c → r₁ = r₂) →
      R.card < Fintype.card ι →
      ∃ f : ι → ι, (∀ a b : ι, f a = f b → a = b) ∧
        ∀ c : ι, ∀ r ∈ R, X r c ≠ f c := by
    intro X R hXr hXc hR
    have hHall : ∀ T : Finset ι, T.card ≤ (Finset.univ.filter (fun s => ∃ c ∈ T, ∀ r ∈ R, X r c ≠ s)).card := by
      intro T
      set U : Finset ι :=
        Finset.univ.filter (fun s => ∃ c ∈ T, ∀ r ∈ R, X r c ≠ s) with hUdef
      set P : Finset (ι × ι) :=
        (T ×ˢ U).filter (fun p => ∀ r ∈ R, X r p.1 ≠ p.2) with hPdef
      have hUmem : ∀ s : ι, s ∈ U ↔ ∃ c ∈ T, ∀ r ∈ R, X r c ≠ s := by
        intro s
        simp [hUdef]
      have hPmem : ∀ p : ι × ι,
          p ∈ P ↔ p.1 ∈ T ∧ p.2 ∈ U ∧ ∀ r ∈ R, X r p.1 ≠ p.2 := by
        intro p
        rw [hPdef]
        simp only [Finset.mem_filter, Finset.mem_product]
        tauto
      have hk : 0 < Fintype.card ι - R.card := Nat.sub_pos_of_lt hR
      have hcol_card : ∀ c ∈ T,
          (P.filter (fun p => p.1 = c)).card = Fintype.card ι - R.card := by
        intro c hcT
        have hmiss : ∀ s : ι, (∀ r ∈ R, X r c ≠ s) ↔
            s ∈ Finset.univ \ R.image (fun r => X r c) := by
          intro s
          constructor
          · intro hs
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, ?_⟩
            intro hmem
            obtain ⟨r, hr, hrEq⟩ := Finset.mem_image.mp hmem
            exact hs r hr hrEq
          · intro hs r hr hEq
            have hs' := Finset.mem_sdiff.mp hs
            exact hs'.2 (Finset.mem_image.mpr ⟨r, hr, hEq⟩)
        have hfilter_eq : P.filter (fun p => p.1 = c) =
            (Finset.univ \ R.image (fun r => X r c)).image (fun s => (c, s)) := by
          ext p
          constructor
          · intro hp
            have hp' := Finset.mem_filter.mp hp
            have hpP := (hPmem p).mp hp'.1
            refine Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩
            · apply (hmiss p.2).mp
              intro r hr
              rw [← hp'.2]
              exact hpP.2.2 r hr
            · exact Prod.ext hp'.2.symm rfl
          · intro hp
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
            have hs' : ∀ r ∈ R, X r c ≠ s := (hmiss s).mpr hs
            refine Finset.mem_filter.mpr ⟨?_, rfl⟩
            apply (hPmem (c, s)).mpr
            refine ⟨hcT, ?_, hs'⟩
            exact (hUmem s).mpr ⟨c, hcT, hs'⟩
        rw [hfilter_eq]
        have himage_card : ((Finset.univ \ R.image (fun r => X r c)).image
            (fun s => (c, s))).card =
            (Finset.univ \ R.image (fun r => X r c)).card := by
          apply Finset.card_image_of_injOn
          intro s₁ _ s₂ _ h
          exact congrArg Prod.snd h
        rw [himage_card, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ]
        congr 1
        apply Finset.card_image_of_injOn
        intro r₁ hr₁ r₂ hr₂ h
        exact hXc r₁ hr₁ r₂ hr₂ c h
      have hsym_card : ∀ s ∈ U,
          (P.filter (fun p => p.2 = s)).card ≤ Fintype.card ι - R.card := by
        intro s _
        have hexcol : ∀ r : ι, ∃ c : ι, r ∈ R → X r c = s := by
          intro r
          by_cases hr : r ∈ R
          · obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp
              (fun c₁ c₂ h => hXr r hr c₁ c₂ h) s
            exact ⟨c, fun _ => hc⟩
          · exact ⟨s, fun h => absurd h hr⟩
        choose g hg using hexcol
        have hle : (P.filter (fun p => p.2 = s)).card ≤
            (Finset.univ \ R.image g).card := by
          apply Finset.card_le_card_of_injOn (fun p => p.1)
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hpP := (hPmem p).mp hp'.1
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p.1, ?_⟩
            intro hmem
            obtain ⟨r, hr, hrEq⟩ := Finset.mem_image.mp hmem
            have hrEq' : g r = p.1 := hrEq
            apply hpP.2.2 r hr
            rw [hp'.2, ← hrEq']
            exact hg r hr
          · intro p hp q hq h
            have hp2 : p.2 = s := (Finset.mem_filter.mp hp).2
            have hq2 : q.2 = s := (Finset.mem_filter.mp hq).2
            exact Prod.ext h (hp2.trans hq2.symm)
        have hsdiff : (Finset.univ \ R.image g).card =
            Fintype.card ι - R.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          congr 1
          apply Finset.card_image_of_injOn
          intro r₁ hr₁ r₂ hr₂ h
          apply hXc r₁ hr₁ r₂ hr₂ (g r₁)
          rw [hg r₁ hr₁, h, hg r₂ hr₂]
        rw [hsdiff] at hle
        exact hle
      have hcount_col : P.card = T.card * (Fintype.card ι - R.card) := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := P) (t := T) (f := fun p : ι × ι => p.1)
          (fun p hp => ((hPmem p).mp hp).1)
        rw [h]
        rw [Finset.sum_congr rfl hcol_card]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hcount_sym : P.card ≤ U.card * (Fintype.card ι - R.card) := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := P) (t := U) (f := fun p : ι × ι => p.2)
          (fun p hp => ((hPmem p).mp hp).2.1)
        rw [h]
        calc (∑ s ∈ U, (P.filter (fun p => p.2 = s)).card)
            ≤ ∑ _s ∈ U, (Fintype.card ι - R.card) :=
              Finset.sum_le_sum hsym_card
          _ = U.card * (Fintype.card ι - R.card) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      rw [hcount_col] at hcount_sym
      exact le_of_mul_le_mul_right hcount_sym hk
    set S : ι → Finset ι := fun c => Finset.univ \ R.image (fun r => X r c) with hSdef
    have hHall' : ∀ T : Finset ι, T.card ≤ (T.biUnion S).card := by
      intro T
      have hEq : T.biUnion S =
          Finset.univ.filter (fun s => ∃ c ∈ T, ∀ r ∈ R, X r c ≠ s) := by
        ext s
        constructor
        · intro hs
          obtain ⟨c, hcT, hsc⟩ := Finset.mem_biUnion.mp hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, c, hcT, ?_⟩
          intro r hr hEq2
          have hsc' : s ∈ Finset.univ \ R.image (fun r => X r c) := hsc
          exact (Finset.mem_sdiff.mp hsc').2
            (Finset.mem_image.mpr ⟨r, hr, hEq2⟩)
        · intro hs
          obtain ⟨-, c, hcT, hc⟩ := Finset.mem_filter.mp hs
          refine Finset.mem_biUnion.mpr ⟨c, hcT, ?_⟩
          show s ∈ Finset.univ \ R.image (fun r => X r c)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, ?_⟩
          intro hmem
          obtain ⟨r, hr, hrEq⟩ := Finset.mem_image.mp hmem
          exact hc r hr hrEq
      rw [hEq]
      exact hHall T
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective S).mp hHall'
    refine ⟨f, fun a b h => hf_inj h, ?_⟩
    intro c r hr hEq2
    have hfc : f c ∈ Finset.univ \ R.image (fun r => X r c) := hf_mem c
    exact (Finset.mem_sdiff.mp hfc).2
      (Finset.mem_image.mpr ⟨r, hr, hEq2⟩)

  have key : ∀ k : ℕ, ∀ (X : ι → ι → ι) (R : Finset ι),
      R.card + k = Fintype.card ι →
      (∀ r ∈ R, ∀ c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) →
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ c : ι, X r₁ c = X r₂ c → r₁ = r₂) →
      ∃ Y : ι → ι → ι, (∀ r ∈ R, ∀ c : ι, Y r c = X r c) ∧
        (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) ∧
        (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) := by
    intro k
    induction k with
    | zero =>
      intro X R hk hXr hXc
      have hRuniv : R = Finset.univ :=
        Finset.eq_univ_of_card R (by omega)
      refine ⟨X, fun r _ c => rfl, ?_, ?_⟩
      · intro r c₁ c₂ h
        apply hXr r _ c₁ c₂ h
        rw [hRuniv]
        exact Finset.mem_univ r
      · intro r₁ r₂ c h
        apply hXc r₁ _ r₂ _ c h <;> rw [hRuniv] <;> exact Finset.mem_univ _
    | succ k ih =>
      intro X R hk hXr hXc
      have hRlt : R.card < Fintype.card ι := by omega
      have hex : ∃ r₀ : ι, r₀ ∉ R := by
        by_contra hcon
        push_neg at hcon
        have hRuniv : R = Finset.univ := by
          ext r
          simp [hcon r]
        rw [hRuniv, Finset.card_univ] at hRlt
        exact lt_irrefl _ hRlt
      obtain ⟨r₀, hr₀⟩ := hex
      obtain ⟨f, hf_inj, hf_ne⟩ := hExtend X R hXr hXc hRlt
      set X' : ι → ι → ι := fun r c => if r = r₀ then f c else X r c with hX'def
      have hX'eq : ∀ r : ι, r ≠ r₀ → ∀ c : ι, X' r c = X r c := by
        intro r hr c
        simp [hX'def, hr]
      have hX'r₀ : ∀ c : ι, X' r₀ c = f c := by
        intro c
        simp [hX'def]
      have hmem : ∀ r : ι, r ∈ insert r₀ R → r = r₀ ∨ r ∈ R := by
        intro r hr
        exact Finset.mem_insert.mp hr
      have hX'r : ∀ r ∈ insert r₀ R, ∀ c₁ c₂ : ι,
          X' r c₁ = X' r c₂ → c₁ = c₂ := by
        intro r hr c₁ c₂ h
        rcases hmem r hr with rfl | hrR
        · rw [hX'r₀, hX'r₀] at h
          exact hf_inj c₁ c₂ h
        · have hrne : r ≠ r₀ := fun he => hr₀ (he ▸ hrR)
          rw [hX'eq r hrne, hX'eq r hrne] at h
          exact hXr r hrR c₁ c₂ h
      have hX'c : ∀ r₁ ∈ insert r₀ R, ∀ r₂ ∈ insert r₀ R, ∀ c : ι,
          X' r₁ c = X' r₂ c → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ c h
        rcases hmem r₁ hr₁ with rfl | hr₁R <;> rcases hmem r₂ hr₂ with rfl | hr₂R
        · rfl
        · rw [hX'r₀, hX'eq r₂ (fun he => hr₀ (he ▸ hr₂R))] at h
          exact absurd h.symm (hf_ne c r₂ hr₂R)
        · rw [hX'eq r₁ (fun he => hr₀ (he ▸ hr₁R)), hX'r₀] at h
          exact absurd h (hf_ne c r₁ hr₁R)
        · rw [hX'eq r₁ (fun he => hr₀ (he ▸ hr₁R)),
            hX'eq r₂ (fun he => hr₀ (he ▸ hr₂R))] at h
          exact hXc r₁ hr₁R r₂ hr₂R c h
      have hcard' : (insert r₀ R).card + k = Fintype.card ι := by
        rw [Finset.card_insert_of_notMem hr₀]
        omega
      obtain ⟨Y, hYagree, hYr, hYc⟩ := ih X' (insert r₀ R) hcard' hX'r hX'c
      refine ⟨Y, ?_, hYr, hYc⟩
      intro r hrR c
      have hrne : r ≠ r₀ := fun he => hr₀ (he ▸ hrR)
      rw [hYagree r (Finset.mem_insert_of_mem hrR) c, hX'eq r hrne]
  have hRle : R₀.card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ R₀)
  exact key (Fintype.card ι - R₀.card) X₀ R₀ (by omega) hX₀r hX₀c
