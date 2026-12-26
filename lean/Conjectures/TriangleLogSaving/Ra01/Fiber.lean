import Conjectures.TriangleLogSaving.Ra01.Slots

/-! Holding the set of centers fixed leaves a permutation problem.
Each center supplies two rows of its adjacency matrix, restricted to
the complement. The remaining rows impose no conditions. -/

namespace RAOne
open Finset Equiv Ra05Graph Matrix
open scoped Classical

variable {k s m n : ℕ} (G : Fin n → Fin n → Bool)
  (u : Ports k s ≃ Fin m) {C : Finset (Fin n)}

def entries (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C) (i j : Fin m) : Bool :=
  match u.symm i with
  | .inl a => G (c a) (f j)
  | .inr (.inl a) => G (c a) (f j)
  | .inr (.inr _) => true

def fits (A : Fin m → Fin m → Bool) (σ : Perm (Fin m)) : Prop :=
  ∀ i, A i (σ i) = true

noncomputable def solutions (A : Fin m → Fin m → Bool) : Finset (Perm (Fin m)) :=
  univ.filter (fits A)

def weights (A : Fin m → Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if A i j then (1:ℝ) else 0

lemma indicator_perm (A : Fin m → Fin m → Bool) (σ : Perm (Fin m)) :
    (if fits A σ then (1 : ℝ) else 0) = ∏ i, weights A i (σ i) := by
  by_cases h : fits A σ
  · simp [h, weights, show ∀ i, A i (σ i) = true from h]
  · rw [ite_eq_right h]
    unfold fits at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    exact prod_eq_zero (mem_univ i) (by simp [weights, hi])

lemma solutions_eq (A : Fin m → Fin m → Bool) :
    ((solutions A).card : ℝ) = ∑ σ : Perm (Fin m), ∏ i, weights A i (σ i) := by
  rw [solutions, ← sum_boole]
  exact sum_congr rfl fun σ _ => indicator_perm A σ

lemma permanent_eq_solutions (A : Fin m → Fin m → Bool) :
    (weights A).permanent = ((solutions A).card : ℝ) := by
  rw [← permanent_transpose, solutions_eq]
  rfl

lemma mem_solutions_iff (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)
    (σ : Perm (Fin m)) :
    σ ∈ solutions (entries G u c f) ↔ pathCond G u (pack c f σ) := by
  simp only [solutions, mem_filter, mem_univ, true_and, fits, pathCond, pack_left, pack_right]
  constructor
  · intro h i
    exact ⟨by simpa [entries, left] using h (left u i),
      by simpa [entries, right] using h (right u i)⟩
  · intro h i
    obtain ⟨x, rfl⟩ := u.surjective i
    rcases x with a | (a | a)
    · simpa [entries, left] using (h a).1
    · simpa [entries, right] using (h a).2
    · simp [entries]

noncomputable def fiber (C : Finset (Fin n)) :=
  (placements G u).filter fun p => centers p = C

lemma card_fiber (C : Finset (Fin n)) (f : Fin m ≃ Outside C) :
    (fiber G u C).card =
      ∑ c : Fin k ≃ ↥C, (solutions (entries G u c f)).card := by
  rw [← card_sigma]
  symm
  refine card_bij (fun a _ => pack a.1 f a.2) ?_ ?_ ?_
  · rintro ⟨c,σ⟩ h
    simp only [fiber, placements, mem_filter, mem_univ, true_and, centers_pack, and_true]
    exact (mem_solutions_iff G u c f σ).mp (mem_sigma.mp h).2
  · rintro ⟨c,σ⟩ _ ⟨c',σ'⟩ _ h
    obtain ⟨h1,h2⟩ := pack_injective f (c:=c) (c':=c') (σ:=σ) (σ':=σ') h
    rw [h1, h2]
  · intro p hp
    simp only [fiber, placements, mem_filter, mem_univ, true_and] at hp
    obtain ⟨c,σ,rfl⟩ := exists_pack f p hp.2
    exact ⟨⟨c,σ⟩, mem_sigma.mpr ⟨mem_univ _, (mem_solutions_iff G u c f σ).mpr hp.1⟩, rfl⟩

def parts (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k

lemma mem_parts {C : Finset (Fin n)} : C ∈ parts n k ↔ C.card = k := by
  simp [parts]

lemma card_parts : (parts n k).card = Nat.choose n k := by
  simp [parts]

lemma card_paths (hk : 3 * k ≤ n) (hn : k + m = n) :
    (canonGoodPerms G k hk).card = ∑ C ∈ parts n k, (fiber G u C).card := by
  obtain ⟨e⟩ : Nonempty (Layout k m n) := Fintype.card_eq.mp (by simp [hn])
  rw [← card_placements G u e hk]
  exact card_eq_sum_card_fiberwise (f := centers)
    (fun p _ => mem_parts.mpr (card_centers p))

lemma card_orderings (hc : C.card = k) :
    Fintype.card (Fin k ≃ ↥C) = k.factorial := by
  obtain ⟨e⟩ : Nonempty (Fin k ≃ ↥C) := Fintype.card_eq.mp (by simp [hc])
  rw [Fintype.card_equiv e, Fintype.card_fin]

lemma upper_fiber {v : ℝ} (hn : k + m = n) (hc : C.card = k)
    (h : ∀ (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C),
      ((solutions (entries G u c f)).card : ℝ) ≤ v) :
    ((fiber G u C).card : ℝ) ≤ k.factorial * v := by
  obtain ⟨f⟩ : Nonempty (Fin m ≃ Outside C) :=
    Fintype.card_eq.mp (by rw [card_outside, Fintype.card_fin]; omega)
  rw [card_fiber G u C f, Nat.cast_sum]
  exact (sum_le_card_nsmul univ _ v fun c _ => h c f).trans_eq
    (by rw [card_univ, card_orderings hc, nsmul_eq_mul])

lemma lower_fiber {v : ℝ} (hn : k + m = n) (hc : C.card = k)
    (h : ∀ (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C),
      v ≤ ((solutions (entries G u c f)).card : ℝ)) :
    k.factorial * v ≤ ((fiber G u C).card : ℝ) := by
  obtain ⟨f⟩ : Nonempty (Fin m ≃ Outside C) :=
    Fintype.card_eq.mp (by rw [card_outside, Fintype.card_fin]; omega)
  rw [card_fiber G u C f, Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum (s := univ) (f := fun _ => v) fun c _ => h c f)
  rw [sum_const, card_univ, card_orderings hc, nsmul_eq_mul]

end RAOne
