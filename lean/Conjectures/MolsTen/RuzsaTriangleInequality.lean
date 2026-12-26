import Mathlib

theorem Conjectures.MolsTen.RuzsaTriangleInequality : ∀ A B C : Finset ℤ, A.Nonempty → A.card * ((B ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)).card ≤ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)).card * ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)).card := by
  intro A B C _hA
  classical
  set D := (B ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2) with hD
  have hchoice : ∀ d : ℤ, ∃ b c : ℤ, d ∈ D → b ∈ B ∧ c ∈ C ∧ d = b - c := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨⟨b, c⟩, hbc, hbd⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_product] at hbc
      exact ⟨b, c, fun _ => ⟨hbc.1, hbc.2, hbd.symm⟩⟩
    · exact ⟨0, 0, fun h => absurd h hd⟩
  choose b c hb using hchoice
  set f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 - b p.2, p.1 - c p.2) with hf
  have hmaps : ∀ p ∈ A ×ˢ D, f p ∈ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)) ×ˢ
      ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)) := by
    intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hbB, hcC, _⟩ := hb p.2 hp.2
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_image.mpr ⟨(p.1, b p.2), by
        rw [Finset.mem_product]; exact ⟨hp.1, hbB⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(p.1, c p.2), by
        rw [Finset.mem_product]; exact ⟨hp.1, hcC⟩, rfl⟩
  have hinj : Set.InjOn f ↑(A ×ˢ D) := by
    intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [hf] at h1 h2
    obtain ⟨-, -, hpd⟩ := hb p.2 hp.2
    obtain ⟨-, -, hqd⟩ := hb q.2 hq.2
    have hd : p.2 = q.2 := by linarith
    have ha : p.1 = q.1 := by rw [hd] at h1; linarith
    exact Prod.ext ha hd
  calc A.card * D.card = (A ×ˢ D).card := (Finset.card_product A D).symm
    _ ≤ (((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)) ×ˢ
        ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2))).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 - p.2)).card *
        ((A ×ˢ C).image (fun p : ℤ × ℤ => p.1 - p.2)).card := Finset.card_product _ _
