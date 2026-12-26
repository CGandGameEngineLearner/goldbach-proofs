import Mathlib

theorem Conjectures.MolsTen.GeneralizedQuadranglePointCount : ∀ (v b s t : ℕ) (L : Fin b → Finset (Fin v)), 0 < b → (∀ l : Fin b, (L l).card = s + 1) → (∀ p : Fin v, (Finset.univ.filter (fun l => p ∈ L l)).card = t + 1) → (∀ l l' : Fin b, ∀ p q : Fin v, p ≠ q → p ∈ L l → q ∈ L l → p ∈ L l' → q ∈ L l' → l = l') → (∀ l : Fin b, ∀ p : Fin v, p ∉ L l → ∃! q : Fin v, q ∈ L l ∧ ∃ l' : Fin b, p ∈ L l' ∧ q ∈ L l') → v = (s + 1) * (s * t + 1) := by
  intro v b s t L hb hline hpoint htwo hax
  classical
  set l0 : Fin b := ⟨0, hb⟩ with hl0
  set P : Finset (Σ _ : Fin v, Fin b) :=
    (L l0).sigma (fun p => (Finset.univ.filter (fun l => p ∈ L l)).erase l0) with hP
  set W : Finset (Fin v) := P.biUnion (fun x => (L x.2).erase x.1) with hW
  have hPcard : P.card = (s + 1) * t := by
    rw [hP, Finset.card_sigma]
    have hterm : ∀ p ∈ L l0,
        ((Finset.univ.filter (fun l => p ∈ L l)).erase l0).card = t := by
      intro p hp
      have hmem : l0 ∈ Finset.univ.filter (fun l => p ∈ L l) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      rw [Finset.card_erase_of_mem hmem, hpoint p]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hline l0]
    simp
  have hdisjP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      Disjoint ((L x.2).erase x.1) ((L y.2).erase y.1) := by
    intro x hx y hy hxy
    obtain ⟨px, lx⟩ := x
    obtain ⟨py, ly⟩ := y
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx hy
    obtain ⟨hpx0, hlxne, hpxlx⟩ := hx
    obtain ⟨hpy0, hlyne, hpyly⟩ := hy
    rw [Finset.disjoint_left]
    intro q hqx hqy
    simp only [Finset.mem_erase] at hqx hqy
    have hq0 : q ∉ L l0 := by
      intro hq0
      exact hlxne (htwo l0 lx q px hqx.1 hq0 hpx0 hqx.2 hpxlx).symm
    have hpxeq : px = py := by
      obtain ⟨r, hr, huniq⟩ := hax l0 q hq0
      have h1 : px = r := huniq px ⟨hpx0, lx, hqx.2, hpxlx⟩
      have h2 : py = r := huniq py ⟨hpy0, ly, hqy.2, hpyly⟩
      rw [h1, h2]
    have hlxeq : lx = ly := by
      apply htwo lx ly px q (Ne.symm hqx.1) hpxlx hqx.2
      · rw [hpxeq]; exact hpyly
      · exact hqy.2
    exact hxy (by simp [hpxeq, hlxeq])
  have hWcard : W.card = (s + 1) * t * s := by
    rw [hW, Finset.card_biUnion hdisjP]
    have hterm : ∀ x ∈ P, ((L x.2).erase x.1).card = s := by
      intro x hx
      obtain ⟨px, lx⟩ := x
      simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rw [Finset.card_erase_of_mem hx.2.2, hline lx]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hPcard]
    simp
  have hcover : Finset.univ ⊆ L l0 ∪ W := by
    intro q _
    by_cases hq : q ∈ L l0
    · exact Finset.mem_union_left W hq
    · obtain ⟨r, ⟨hr0, l', hql', hrl'⟩, -⟩ := hax l0 q hq
      have hl'ne : l' ≠ l0 := by
        intro h
        rw [h] at hql'
        exact hq hql'
      have hqr : q ≠ r := by
        intro h
        rw [h] at hq
        exact hq hr0
      apply Finset.mem_union_right
      rw [hW, Finset.mem_biUnion]
      refine ⟨⟨r, l'⟩, ?_, ?_⟩
      · simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hr0, hl'ne, hrl'⟩
      · simp only [Finset.mem_erase]
        exact ⟨hqr, hql'⟩
  have hdisj : Disjoint (L l0) W := by
    rw [Finset.disjoint_left]
    intro q hq0 hqW
    rw [hW, Finset.mem_biUnion] at hqW
    obtain ⟨⟨r, l'⟩, hmem, hq⟩ := hqW
    simp only [hP, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    simp only [Finset.mem_erase] at hq
    exact hmem.2.1 (htwo l0 l' q r hq.1 hq0 hmem.1 hq.2 hmem.2.2).symm
  have hunion : L l0 ∪ W = Finset.univ :=
    Finset.eq_univ_of_forall (fun q => hcover (Finset.mem_univ q))
  have hv : v = (L l0).card + W.card := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  rw [hline l0, hWcard] at hv
  rw [hv]
  ring
