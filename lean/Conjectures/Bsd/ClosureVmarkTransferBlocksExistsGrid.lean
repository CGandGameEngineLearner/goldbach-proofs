import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferBlocksExistsGrid : (∀ c : Conjectures.Bsd.SeedC03.Color, ∃ g : ℕ ≃ ℕ × ℕ, {i | Conjectures.Bsd.SeedC03.color i = c} ⊆ {i | (g i).2 = 0}) := by
  intro c
  have hinf : {i | Conjectures.Bsd.SeedC03.color i = c}.Infinite :=
    Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i : ℕ // Conjectures.Bsd.SeedC03.color i = c}))
  have hcompl : {i | Conjectures.Bsd.SeedC03.color i = c}ᶜ.Infinite := by
    obtain ⟨c', h⟩ : ∃ c' : Conjectures.Bsd.SeedC03.Color, c' ≠ c := by
      cases c
      · exact ⟨Conjectures.Bsd.SeedC03.Color.M, by decide⟩
      · exact ⟨Conjectures.Bsd.SeedC03.Color.E, by decide⟩
    have hi : {i | Conjectures.Bsd.SeedC03.color i = c'}.Infinite :=
      Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i : ℕ // Conjectures.Bsd.SeedC03.color i = c'}))
    exact hi.mono fun _ e e' => h (Eq.trans (Eq.symm e) e')
  have equiv_countable : ∀ {α β : Type} [Countable α] [Countable β]
      {s : Set α} {t : Set β}, s.Infinite → t.Infinite → Nonempty (s ≃ t) := by
    intro α β _ _ s t hs ht
    have := Set.infinite_coe_iff.mpr hs
    have := Set.infinite_coe_iff.mpr ht
    let := Encodable.ofCountable s
    let := Encodable.ofCountable t
    let := Denumerable.ofEncodableOfInfinite s
    let := Denumerable.ofEncodableOfInfinite t
    exact ⟨(Denumerable.eqv s).trans (Denumerable.eqv t).symm⟩
  classical
  let L : Set (ℕ × ℕ) := {p | p.2 = 0}
  have hL : L.Infinite :=
    Set.infinite_coe_iff.mp (Infinite.of_injective (fun i : ℕ => ⟨(i, 0), rfl⟩)
      (fun _ _ h => congrArg (fun p => p.val.1) h))
  have hH : Lᶜ.Infinite :=
    Set.infinite_coe_iff.mp (Infinite.of_injective (fun i : ℕ => ⟨(i, 1), Nat.succ_ne_zero _⟩)
      (fun _ _ h => congrArg (fun p => p.val.1) h))
  obtain ⟨e⟩ := equiv_countable hinf hL
  obtain ⟨f⟩ := equiv_countable hcompl hH
  obtain ⟨g, hg⟩ := (Equiv.Set.compl e).symm f
  refine ⟨g, fun i hi => ?_⟩
  change g (⟨i, hi⟩ : {i | Conjectures.Bsd.SeedC03.color i = c}).val ∈ L
  exact (hg ⟨i, hi⟩).symm ▸ (e ⟨i, hi⟩).property
