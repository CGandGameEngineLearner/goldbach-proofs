import New.Congruences.FirstOrder.RibetElement

/-!
# A single finite-depth test for the odd columns in the joint Ribet estimate

The strict local conditions and conjugation sign of `shaOdd` are homogeneous linear relations.
Consequently its level modulo `ℓ^ν` is the `ℓ^ν`-torsion of a fixed module. A total normalized
length at most `b` at level `b + 1` then bounds every level, over the same coefficient ring.
-/

namespace New.Selmer

open Module Submodule Finset Filter CoeffRing

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E]

/-- Relations cutting out the local zeros and the conjugation sign at positive weight. -/
private noncomputable def oddRelations (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (ℓ : ℕ) [ThePrime ℓ] (O : CoeffRing ℓ) (e : ℕ) :
    Set (Gal(Ω/E) →₀ Matrix Unit Unit O) :=
  (fun g ↦ Finsupp.single g 1) '' shaLocalSet ℓ E e ∪
    {f | e ≠ 0 ∧ ∃ g, f = Finsupp.single (conjGal g) 1 + Finsupp.single g 1}

private lemma mem_obeying_oddRelations {O : CoeffRing ℓ} {e : ℕ} {B : Type}
    [AddCommGroup B] [Module O B] {z : Gal(Ω/E) → Unit → B} :
    z ∈ obeying (oddRelations E ℓ O e) B ↔
      (∀ g ∈ shaLocalSet ℓ E e, z g = 0) ∧ (e ≠ 0 → ∀ g, z (conjGal g) = -z g) := by
  rw [mem_obeying]
  constructor
  · intro h
    refine ⟨fun g hg ↦ ?_, fun he g ↦ ?_⟩
    · simpa using h _ (Or.inl ⟨g, hg, rfl⟩)
    · simpa [add_eq_zero_iff_eq_neg] using h _ (Or.inr ⟨he, g, rfl⟩)
  · rintro ⟨h_local, h_odd⟩ f (⟨g, hg, rfl⟩ | ⟨he, g, rfl⟩)
    · simpa using h_local g hg
    · simp [h_odd he g]

/-- The genuine odd cocycles modulo `ℓ^ν` have the length of the corresponding torsion
in one module with coefficients in the fraction field modulo the valuation ring. -/
private lemma length_shaOdd_eq_torsionBy {O : CoeffRing ℓ} (e ν : ℕ) :
    length O (shaOdd ℓ E O e ν) =
      length O (torsionBy O (selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ)
        (oddRelations E ℓ O e) (DivisibleQuot O)) (ℓ ^ ν : ↑O)) := by
  rw [length_torsionBy_selmerModule_divisibleQuot _ _ _ (pow_ne_zero ν (NeZero.ne _))]
  apply congrArg (fun V : Submodule (↑O) (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)) ↦ length O V)
  ext z
  simp only [mem_shaOdd, mem_selmerModule_iff, mem_obeying_oddRelations]
  have h_empty : z ∈ obeying (∅ : Set (Gal(Ω/E) →₀ Matrix Unit Unit O))
      (QuotSpan (ℓ ^ ν : ↑O)) := by simp [mem_obeying]
  exact ⟨fun ⟨hl, hs, hc, hu, _, hz⟩ ↦ ⟨hc, hu, ⟨hl, hs⟩, hz⟩,
    fun ⟨hc, hu, ⟨hl, hs⟩, hz⟩ ↦ ⟨hl, hs, hc, hu, h_empty, hz⟩⟩

/-- If the normalized length of `ℓ^k`-torsion is strictly below `k`, it already contains
every `ℓ^ν`-torsion submodule. The ambient module need not itself be torsion. -/
private lemma normLength_torsionBy_pow_le {O : CoeffRing ℓ} (M : Type)
    [AddCommGroup M] [Module O M] {k : ℕ}
    (h : O.normLength (length O (torsionBy O M (ℓ ^ k : ↑O))) < k) (ν : ℕ) :
    O.normLength (length O (torsionBy O M (ℓ ^ ν : ↑O))) ≤
      O.normLength (length O (torsionBy O M (ℓ ^ k : ↑O))) := by
  let W := torsionBy O M (ℓ ^ ν : ↑O)
  let U := torsionBy O M (ℓ ^ k : ↑O)
  have h_map : (torsionBy O W (ℓ ^ k : ↑O)).map W.subtype ≤ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact congrArg Subtype.val ((mem_torsionBy_iff _ _).1 hw)
  have h_top : torsionBy O W (ℓ ^ k : ↑O) = ⊤ := by
    by_contra h_ne
    have h_tors (w : W) : ∃ a : ↑O, a ≠ 0 ∧ a • w = 0 :=
      ⟨(ℓ : ↑O) ^ ν, pow_ne_zero _ (NeZero.ne _), Subtype.ext w.prop⟩
    have h_len : length O (torsionBy O W (ℓ ^ k : ↑O)) ≤ length O U := by
      rw [(Submodule.equivMapOfInjective W.subtype W.injective_subtype _).length_eq]
      exact length_le_of_injective (inclusion h_map) (inclusion_injective _)
    have h_bad := normLength_mono (O := O) ((addVal_le_length_torsionBy h_tors h_ne).trans h_len)
    rw [normLength_addVal_pow] at h_bad
    exact (not_le_of_gt h) h_bad
  have h_le : W ≤ U := by simpa [h_top] using h_map
  exact normLength_mono (length_le_of_injective (inclusion h_le) (inclusion_injective _))

/-- Once the normalized strict odd length at depth `k` is below `k`, it bounds all depths. -/
theorem normLength_shaOdd_le_of_lt_depth {O : CoeffRing ℓ} {e k : ℕ}
    (h : O.normLength (length O (shaOdd ℓ E O e k)) < k) (ν : ℕ) :
    O.normLength (length O (shaOdd ℓ E O e ν)) ≤ O.normLength (length O (shaOdd ℓ E O e k)) := by
  simp only [length_shaOdd_eq_torsionBy] at h ⊢
  exact normLength_torsionBy_pow_le _ h ν

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

/-- The full joint odd-column budget has a single finite-depth test at each prime, with no
enumeration or bound on the depths of the detecting triangles. -/
theorem oddColumnCostLe_iff_at_succ {b : ℕ} :
    OddColumnCostLe D ℓ b ↔
      ∃ᶠ O : CoeffRing ℓ in atTop,
        ∑ e ∈ range D.t, O.normLength (length O (shaOdd ℓ D.E O e (b + 1))) ≤ b := by
  constructor
  · intro h
    exact h (b + 1)
  · intro h ν
    refine h.mono fun O hO ↦ ?_
    calc
      _ ≤ ∑ e ∈ range D.t, O.normLength (length O (shaOdd ℓ D.E O e (b + 1))) := by
        refine sum_le_sum fun e he ↦ normLength_shaOdd_le_of_lt_depth ?_ ν
        have h_one := (single_le_sum (f := fun j ↦ O.normLength
          (length O (shaOdd ℓ D.E O j (b + 1)))) (fun _ _ ↦ bot_le) he).trans hO
        exact h_one.trans_lt (by exact_mod_cast Nat.lt_succ_self b)
      _ ≤ _ := hO

theorem oddColumnBudget_iff_at_succ {X : ℕ} :
    OddColumnBudget D ℓ X ↔
      let b := D.t * padicValNat ℓ X
      ∃ᶠ O : CoeffRing ℓ in atTop,
        ∑ e ∈ range D.t, O.normLength (length O (shaOdd ℓ D.E O e (b + 1))) ≤ b :=
  oddColumnCostLe_iff_at_succ

end New.Selmer
