import Conjectures.TriangleLogSaving.Ra01.Edges

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

/-!
The forty paths are precisely the two-point rows. This proof uses
the coordinates and the disjointness lemma of Ra05Bridge.
-/

def passAll (a : Lab) : Prop := ∀ i ∈ range 175, (row i).card = 2 → short a i

lemma covered : ∀ i : Fin 80, ∃ j : Fin 40,
    chR1 j = 28 + i.val ∨ chR2 j = 28 + i.val := by
  decide +kernel

lemma passAll_iff (a : Lab) :
    passAll a ↔ ∀ j : Fin 40, cherryGood a j := by
  constructor
  · intro h j
    obtain ⟨_, _, _, h1, h2, _, _, _, _, _, _, _, _, h3, h4⟩ := cherries_props j
    exact ⟨h _ (mem_range.mpr h1) h3, h _ (mem_range.mpr h2) h4⟩
  · intro h i hi hcard
    have hi' := mem_range.mp hi
    rw [row_card_eq hi', isPair_iff hi'] at hcard
    obtain ⟨j, hj⟩ := covered ⟨i - 28, by omega⟩
    change chR1 j = 28 + (i - 28) ∨ chR2 j = 28 + (i - 28) at hj
    rw [show 28 + (i - 28) = i by omega] at hj
    rcases hj with h1 | h2
    · rw [← h1]
      exact (h j).1
    · rw [← h2]
      exact (h j).2

lemma split_iff (a : Lab) :
    passAll a ↔
      (∀ j, cherryGood a (emb0 j)) ∧ (∀ j, cherryGood a (emb1 j)) ∧
      (∀ j, cherryGood a (emb2 j)) ∧ (∀ j, cherryGood a (emb3 j)) := by
  rw [passAll_iff]
  constructor
  · exact fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _, fun _ => h _⟩
  · rintro ⟨h0,h1,h2,h3⟩ j
    by_cases hj : j.val < 16
    · exact h0 ⟨j.val,hj⟩
    by_cases hj' : j.val < 24
    · rw [show j = emb1 ⟨j.val-16, by omega⟩ from Fin.ext (by simp only [emb1]; omega)]
      exact h1 _
    by_cases hj'' : j.val < 32
    · rw [show j = emb2 ⟨j.val-24, by omega⟩ from Fin.ext (by simp only [emb2]; omega)]
      exact h2 _
    · rw [show j = emb3 ⟨j.val-32, by omega⟩ from Fin.ext (by simp only [emb3]; omega)]
      exact h3 _

lemma good_of_small {a : Lab} (ha : Enc (fn a)) {π : ℕ → ℕ}
    (hπD : ∀ x ∈ D, π x ∈ D) (hπq : ∀ x ∈ D, q (π x) = fn a x)
    (hπinj : Set.InjOn π (↑D : Set ℕ)) (j : Fin 40)
    (h : small (π (chX j)) (π (chL1 j)) ∧ small (π (chX j)) (π (chL2 j))) :
    cherryGood a j := by
  obtain ⟨hx, hy, hz, h1, h2, _, _, _, hxy, hxz, _, h3, h4, _, _⟩ := cherries_props j
  exact ⟨short_pair_of_small ha hπD hπq hπinj h1 hx hy hxy h3 h.1,
         short_pair_of_small ha hπD hπq hπinj h2 hx hz hxz h4 h.2⟩

def atPath {n : ℕ} (G : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (t : Fin n × Fin n × Fin n) : Prop :=
  G (π t.1) (π t.2.1) = true ∧ G (π t.1) (π t.2.2) = true

noncomputable def pathSet {n r : ℕ} (G : Fin n → Fin n → Bool)
    (t : Fin r → Fin n × Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π => ∀ j, atPath G π (t j)

lemma mem_pathSet {n r : ℕ} {G : Fin n → Fin n → Bool}
    {t : Fin r → Fin n × Fin n × Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ pathSet G t ↔ ∀ j, atPath G π (t j) := by
  simp only [pathSet, mem_filter, mem_univ, true_and]

noncomputable def count48 (G : Fin 48 → Fin 48 → Bool) : ℕ :=
  (canonGoodPerms G 16 (by decide)).card

noncomputable def count43 (G : Fin 43 → Fin 43 → Bool) : ℕ :=
  (canonGoodPerms G 8 (by decide)).card

noncomputable def count37 (G : Fin 37 → Fin 37 → Bool) : ℕ :=
  (canonGoodPerms G 8 (by decide)).card

lemma pathCard0 (G : Fin 48 → Fin 48 → Bool) :
    (pathSet G trip0).card = count48 G := by
  unfold count48
  have hd := trip_disj_dist 0 0 (by omega) (fun i => by simp [cherryExpectedClass, Nat.blt_eq, i.2]) trip0 (fun i => ⟨by simp [trip0], by simp [trip0], by simp [trip0]⟩)
  have h := goodPerms_eq_canon G trip0 hd.1 hd.2 univ (by simp)
  simp only [card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext π
  simp only [mem_pathSet, atPath, mem_filter, mem_univ, true_and, forall_true_left]

lemma pathCard1 (G : Fin 43 → Fin 43 → Bool) :
    (pathSet G trip1).card = count43 G := by
  unfold count43
  have hd := trip_disj_dist 16 1 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]) trip1 (fun _ => ⟨rfl, rfl, rfl⟩)
  have h := goodPerms_eq_canon G trip1 hd.1 hd.2 univ (by simp)
  simp only [card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext π
  simp only [mem_pathSet, atPath, mem_filter, mem_univ, true_and, forall_true_left]

lemma pathCard2 (G : Fin 43 → Fin 43 → Bool) :
    (pathSet G trip2).card = count43 G := by
  unfold count43
  have hd := trip_disj_dist 24 2 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]) trip2 (fun _ => ⟨rfl, rfl, rfl⟩)
  have h := goodPerms_eq_canon G trip2 hd.1 hd.2 univ (by simp)
  simp only [card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext π
  simp only [mem_pathSet, atPath, mem_filter, mem_univ, true_and, forall_true_left]

lemma pathCard3 (G : Fin 37 → Fin 37 → Bool) :
    (pathSet G trip3).card = count37 G := by
  unfold count37
  have hd := trip_disj_dist 32 3 (by omega) (fun i => by simp only [cherryExpectedClass, Nat.blt_eq]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) trip3 (fun _ => ⟨rfl, rfl, rfl⟩)
  have h := goodPerms_eq_canon G trip3 hd.1 hd.2 univ (by simp)
  simp only [card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext π
  simp only [mem_pathSet, atPath, mem_filter, mem_univ, true_and, forall_true_left]


end RAOne
