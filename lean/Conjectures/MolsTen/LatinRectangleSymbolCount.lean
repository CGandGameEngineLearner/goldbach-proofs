import Mathlib

theorem Conjectures.MolsTen.LatinRectangleSymbolCount : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R : Finset ι) (s : ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → ((R ×ˢ Finset.univ).filter (fun p => X p.1 p.2 = s)).card = R.card := by
  intro ι _ _ X R s hXr
  set P : Finset (ι × ι) :=
    (R ×ˢ Finset.univ).filter (fun p => X p.1 p.2 = s) with hPdef
  have hPmem : ∀ p : ι × ι, p ∈ P ↔ p.1 ∈ R ∧ X p.1 p.2 = s := by
    intro p
    rw [hPdef]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true]
  have hinj : Set.InjOn Prod.fst (P : Set (ι × ι)) := by
    intro p hp q hq h
    have hp' := (hPmem p).mp (Finset.mem_coe.mp hp)
    have hq' := (hPmem q).mp (Finset.mem_coe.mp hq)
    apply Prod.ext h
    apply hXr p.1 p.2 q.2
    rw [hp'.2, ← hq'.2, h]
  have himage : P.image Prod.fst = R := by
    ext r
    constructor
    · intro hr
      obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hr
      have hp' := (hPmem p).mp (Finset.mem_coe.mp hp)
      rw [← hpr]
      exact hp'.1
    · intro hr
      obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp
        (fun c₁ c₂ h => hXr r c₁ c₂ h) s
      exact Finset.mem_image.mpr
        ⟨(r, c), (hPmem (r, c)).mpr ⟨hr, hc⟩, rfl⟩
  have hcard : (P.image Prod.fst).card = P.card :=
    Finset.card_image_of_injOn hinj
  rw [himage] at hcard
  exact hcard.symm
