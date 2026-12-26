import Conjectures.TriangleLogSaving.Ra05.Graph

/-! Coordinates for the path forest. A placement lists all the centers,
then the two leaves at each center, then the unrestricted labels. -/

namespace RAOne
open Finset Equiv Ra05Graph
open scoped Classical

abbrev Ports (k s : ℕ) := Fin k ⊕ Fin k ⊕ Fin s
abbrev Layout (k m n : ℕ) := (Fin k ⊕ Fin m) ≃ Fin n

variable {k s m n : ℕ} (G : Fin n → Fin n → Bool)
  (u : Ports k s ≃ Fin m)

def left (i : Fin k) : Fin m := u (.inl i)
def right (i : Fin k) : Fin m := u (.inr (.inl i))

def pathCond (p : Layout k m n) : Prop :=
  ∀ i : Fin k, G (p (.inl i)) (p (.inr (left u i))) = true ∧
    G (p (.inl i)) (p (.inr (right u i))) = true

def pattern (e : Layout k m n) (i : Fin k) : Fin n × Fin n × Fin n :=
  (e (.inl i), e (.inr (left u i)), e (.inr (right u i)))

lemma pattern_dist (e : Layout k m n) (a : Fin k) :
    (pattern u e a).1 ≠ (pattern u e a).2.1 ∧
    (pattern u e a).1 ≠ (pattern u e a).2.2 ∧
    (pattern u e a).2.1 ≠ (pattern u e a).2.2 := by
  simp [pattern, left, right]

lemma pattern_disj (e : Layout k m n) (a b : Fin k) (hab : a ≠ b) :
    ({(pattern u e a).1, (pattern u e a).2.1, (pattern u e a).2.2} : Finset (Fin n)) ∩
     {(pattern u e b).1, (pattern u e b).2.1, (pattern u e b).2.2} = ∅ := by
  apply disjoint_iff_inter_eq_empty.mp
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> simp [pattern, left, right, hab] at hy

noncomputable def placements : Finset (Layout k m n) :=
  univ.filter (pathCond G u)

lemma card_placements (e : Layout k m n) (hk : 3 * k ≤ n) :
    (placements G u).card = (canonGoodPerms G k hk).card := by
  have hr : 3 * (univ : Finset (Fin k)).card ≤ n := by simpa
  have ht := goodPerms_eq_canon G (pattern u e) (pattern_disj u e)
    (pattern_dist u e) univ hr
  simp only [card_univ, Fintype.card_fin] at ht
  refine Eq.trans ?_ ht
  refine card_bij (fun p _ => e.symm.trans p) ?_ ?_ ?_
  · intro p hp
    simp only [placements, mem_filter, mem_univ, true_and] at hp
    simpa [pattern, pathCond] using hp
  · intro p _ q _ hpq
    apply Equiv.ext; intro x
    simpa using DFunLike.congr_fun hpq (e x)
  · intro π hπ
    refine ⟨e.trans π, ?_, ?_⟩
    · simpa [placements, pattern, pathCond] using hπ
    · ext x
      simp

def centers (p : Layout k m n) : Finset (Fin n) :=
  univ.image fun i => p (.inl i)

lemma mem_centers (p : Layout k m n) (x : Fin n) :
    x ∈ centers p ↔ ∃ i, p (.inl i) = x := by
  simp [centers]

lemma card_centers (p : Layout k m n) : (centers p).card = k := by
  unfold centers
  rw [card_image_of_injective]
  · simp
  · intro i j h
    exact Sum.inl.inj (p.injective h)

lemma second_not_center (p : Layout k m n) (i : Fin m) :
    p (.inr i) ∉ centers p := by
  simp [mem_centers]

abbrev Outside (C : Finset (Fin n)) := {x : Fin n // x ∉ C}

variable {C : Finset (Fin n)}

lemma card_outside (C : Finset (Fin n)) :
    Fintype.card (Outside C) = n - C.card := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ C), Fintype.card_fin, Fintype.card_coe]

noncomputable def pack (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)
    (σ : Equiv.Perm (Fin m)) : Layout k m n :=
  (Equiv.sumCongr c (σ.trans f)).trans (Equiv.sumCompl fun i => i ∈ C)

@[simp] lemma pack_left (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)
    (σ : Equiv.Perm (Fin m)) (i : Fin k) : pack c f σ (.inl i) = c i := rfl
@[simp] lemma pack_right (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : pack c f σ (.inr i) = f (σ i) := rfl

lemma centers_pack (c : Fin k ≃ ↥C) (f : Fin m ≃ Outside C)
    (σ : Equiv.Perm (Fin m)) : centers (pack c f σ) = C := by
  ext x
  rw [mem_centers]
  constructor
  · rintro ⟨i, rfl⟩
    exact (c i).property
  · intro h
    refine ⟨c.symm ⟨x,h⟩, ?_⟩
    simp

lemma pack_injective (f : Fin m ≃ Outside C) {c c' : Fin k ≃ ↥C}
    {σ σ' : Equiv.Perm (Fin m)} (h : pack c f σ = pack c' f σ') : c = c' ∧ σ = σ' := by
  constructor
  · apply Equiv.ext; intro i; apply Subtype.ext
    exact DFunLike.congr_fun h (.inl i)
  · apply Equiv.ext; intro i
    apply f.injective
    apply Subtype.ext
    exact DFunLike.congr_fun h (.inr i)

lemma exists_pack (f : Fin m ≃ Outside C) (p : Layout k m n) (hp : centers p = C) :
    ∃ (c : Fin k ≃ ↥C) (σ : Equiv.Perm (Fin m)), pack c f σ = p := by
  let c0 : Fin k → ↥C := fun i => ⟨p (.inl i), hp ▸ (mem_centers p _).mpr ⟨i,rfl⟩⟩
  let f0 : Fin m → Outside C := fun i => ⟨p (.inr i), hp ▸ second_not_center p i⟩
  have hc0 : Function.Injective c0 := by
    intro i j h
    exact Sum.inl.inj (p.injective (congrArg Subtype.val h))
  have hf0 : Function.Injective f0 := by
    intro i j h
    exact Sum.inr.inj (p.injective (congrArg Subtype.val h))
  let c := Equiv.ofBijective c0 ((Fintype.bijective_iff_injective_and_card c0).mpr
    ⟨hc0, by rw [Fintype.card_coe, Fintype.card_fin, ← hp, card_centers]⟩)
  let g := Equiv.ofBijective f0 ((Fintype.bijective_iff_injective_and_card f0).mpr
    ⟨hf0, Fintype.card_congr f⟩)
  refine ⟨c, g.trans f.symm, ?_⟩
  ext x
  cases x with
  | inl i => rfl
  | inr i => rw [pack_right, Equiv.trans_apply, apply_symm_apply]; rfl

end RAOne
