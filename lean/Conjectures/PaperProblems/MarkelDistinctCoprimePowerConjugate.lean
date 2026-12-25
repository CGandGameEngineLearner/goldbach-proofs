import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctCoprimePowerConjugate : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ (z : G) (k : ℕ), Nat.Coprime k (orderOf z) → IsConj z (z ^ k)) := by
  intro G _ _ hdist z k hk
  classical
  obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime hk
  have hpow : ∀ (c x : G) (n : ℕ), c * x ^ n * c⁻¹ = (c * x * c⁻¹) ^ n := by
    intro c x n
    induction n with
    | zero => simp
    | succ n ih =>
      calc c * x ^ (n + 1) * c⁻¹ = (c * x ^ n * c⁻¹) * (c * x * c⁻¹) := by
            rw [pow_succ]; group
        _ = (c * x * c⁻¹) ^ (n + 1) := by rw [ih, pow_succ]
  have hmem : ∀ {x y : G}, x ∈ (ConjClasses.mk y).carrier ↔
      ∃ c : G, c * x * c⁻¹ = y := by
    intro x y
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff
  -- power map from the class of z to the class of z ^ k is surjective
  have hsurj1 : Function.Surjective
      (fun x : (ConjClasses.mk z).carrier =>
        (⟨x.1 ^ k, by
          obtain ⟨c, hc⟩ := hmem.mp x.2
          exact hmem.mpr ⟨c, by rw [hpow, hc]⟩⟩ :
          (ConjClasses.mk (z ^ k)).carrier)) := by
    intro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := hmem.mp hy
    refine ⟨⟨c⁻¹ * z * c, hmem.mpr ⟨c, by group⟩⟩, ?_⟩
    apply Subtype.ext
    show (c⁻¹ * z * c) ^ k = y
    have h := hpow c⁻¹ z k
    simp only [inv_inv] at h
    rw [← h, ← hc]
    group
  -- l-th power map back is surjective since (z ^ k) ^ l = z
  have hsurj2 : Function.Surjective
      (fun y : (ConjClasses.mk (z ^ k)).carrier =>
        (⟨y.1 ^ l, by
          obtain ⟨c, hc⟩ := hmem.mp y.2
          exact hmem.mpr ⟨c, by rw [hpow, hc, hl]⟩⟩ :
          (ConjClasses.mk z).carrier)) := by
    intro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := hmem.mp hx
    refine ⟨⟨c⁻¹ * (z ^ k) * c, hmem.mpr ⟨c, by group⟩⟩, ?_⟩
    apply Subtype.ext
    show (c⁻¹ * (z ^ k) * c) ^ l = x
    have h := hpow c⁻¹ (z ^ k) l
    simp only [inv_inv] at h
    rw [← h, hl, ← hc]
    group
  have hsize : Nat.card (ConjClasses.mk z).carrier =
      Nat.card (ConjClasses.mk (z ^ k)).carrier :=
    le_antisymm (Nat.card_le_card_of_surjective _ hsurj2)
      (Nat.card_le_card_of_surjective _ hsurj1)
  exact ConjClasses.mk_eq_mk_iff_isConj.mp (hdist _ _ hsize)
