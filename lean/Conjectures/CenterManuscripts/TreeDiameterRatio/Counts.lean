import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Order.Filter.AtTopBot.Basic

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph Filter

namespace TreeRatio

noncomputable section

def orbit {V : Type} (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {H | Nonempty (G ≃g H)}

theorem orbit_eq_iff {V : Type} {G H : SimpleGraph V} :
    orbit G = orbit H ↔ Nonempty (G ≃g H) := by
  constructor
  · intro h
    have hh : H ∈ orbit H := ⟨Iso.refl⟩
    rwa [← h] at hh
  · rintro ⟨e⟩
    ext J
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

def classes (n b : ℕ) : Set (Set (SimpleGraph (Fin n))) :=
  {s | ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Nat.mod G.diam 2 = b ∧ s = orbit G}

def count (n b : ℕ) := Nat.card (classes n b)

theorem count_pos_iff (n b : ℕ) :
    0 < count n b ↔ ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Nat.mod G.diam 2 = b := by
  classical
  unfold count
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨_, G, ht, hd, _⟩⟩, _⟩
    exact ⟨G, ht, hd⟩
  · rintro ⟨G, ht, hd⟩
    exact ⟨⟨⟨orbit G, G, ht, hd, rfl⟩⟩, inferInstance⟩

theorem step {V : Type} {G : SimpleGraph V} (hc : G.Connected)
    {x y : V} (hne : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist x y = G.dist z y + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ e q =>
    refine ⟨z, e, ?_⟩
    have hu := hc.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr e] at hu
    rw [Walk.length_cons] at hp
    have := dist_le q
    omega

private def fork {V : Type} (a b c : V) : SimpleGraph V where
  Adj x y := (x = a ∧ y ≠ a ∧ y ≠ c) ∨ (y = a ∧ x ≠ a ∧ x ≠ c) ∨
    (x = b ∧ y = c ∧ x ≠ y) ∨ (y = b ∧ x = c ∧ y ≠ x)
  symm := by
    constructor
    intro x y h
    exact h.elim (fun e => Or.inr (Or.inl e)) (fun e => e.elim Or.inl (fun e => Or.inr (Or.inr e.symm)))
  loopless := by constructor; intro; simp; tauto

theorem three {V : Type} [Finite V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ T : SimpleGraph V, T.IsTree ∧ T.diam = 3 := by
  let G := fork a b c
  have reach : ∀ x, G.Reachable a x := by
    intro x
    by_cases ha : x = a
    · subst x; exact Reachable.rfl
    by_cases hx : x = c
    · subst x
      exact (show G.Adj a b from Or.inl ⟨rfl, hab.symm, hbc⟩).reachable.trans
        (show G.Adj b c from Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hbc⟩))).reachable
    exact (show G.Adj a x from Or.inl ⟨rfl, ha, hx⟩).reachable
  have hc : G.Connected := G.connected_iff_exists_forall_reachable.mpr ⟨a, reach⟩
  obtain ⟨T, sub, ht⟩ := hc.exists_isTree_le
  have near : ∀ x, x ≠ a → x ≠ c → T.dist x a = 1 := by
    intro x hxa hxc
    obtain ⟨y, hy, he⟩ := step ht.connected hxa
    have hy' := sub hy
    change (x = a ∧ y ≠ a ∧ y ≠ c) ∨ (y = a ∧ x ≠ a ∧ x ≠ c) ∨
      (x = b ∧ y = c ∧ x ≠ y) ∨ (y = b ∧ x = c ∧ y ≠ x) at hy'
    rcases hy' with h | h | h | h
    · exact (hxa h.1).elim
    · exact dist_eq_one_iff_adj.mpr (h.1 ▸ hy)
    · obtain ⟨rfl, rfl, _⟩ := h
      obtain ⟨z, hz, hze⟩ := step ht.connected hac.symm
      have ez : z = x := by
        have := sub hz
        simp [G, fork, Ne.symm hac, hbc.symm] at this
        tauto
      subst z
      omega
    · exact (hxc h.2.1).elim
  have leaf : ∀ y, y ≠ c → T.dist c y = T.dist b y + 1 := by
    intro y hy
    obtain ⟨z, hz, he⟩ := step ht.connected hy.symm
    have ez : z = b := by
      have := sub hz
      simp [G, fork, hac.symm, hbc.symm] at this
      tauto
    rwa [ez] at he
  have short : ∀ x, x ≠ c → T.dist x a ≤ 1 := by
    intro x hx
    by_cases h : x = a
    · simp [h]
    exact (near x h hx).le
  have bound : ∀ x y, x ≠ c → y ≠ c → T.dist x y ≤ 2 := by
    intro x y hx hy
    have h := ht.connected.dist_triangle (u := x) (v := a) (w := y)
    rw [dist_comm (u := a)] at h
    exact h.trans (Nat.add_le_add (short x hx) (short y hy))
  have far : T.dist b d = 2 := by
    have hu := bound b d hbc hcd.symm
    have hn : T.dist b d ≠ 0 := mt ht.connected.dist_eq_zero_iff.mp hbd
    have h1 : T.dist b d ≠ 1 := by
      intro e
      have := sub (dist_eq_one_iff_adj.mp e)
      simp [G, fork, hab.symm, had.symm, hcd.symm, hbd.symm] at this
    omega
  have : Nonempty V := ⟨a⟩
  refine ⟨T, ht, le_antisymm ?_ ?_⟩
  · obtain ⟨x, y, e⟩ := T.exists_dist_eq_diam
    rw [← e]
    by_cases hx : x = c
    · subst x
      by_cases hy : y = c
      · simp [hy]
      rw [leaf y hy]
      exact Nat.succ_le_succ (bound _ _ hbc hy)
    by_cases hy : y = c
    · subst y
      rw [dist_comm, leaf x hx]
      exact Nat.succ_le_succ (bound _ _ hbc hx)
    exact (bound x y hx hy).trans (by decide)
  · have h := dist_le_diam (u := c) (v := d) (connected_iff_ediam_ne_top.mp ht.connected)
    rwa [leaf d hcd.symm, far] at h

theorem count_odd_pos (n : ℕ) (hn : 4 ≤ n) : 0 < count n 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  obtain ⟨G, ht, hd⟩ := three (a := a) (b := b) (c := c) (d := d)
    (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
    (by simp [a,d]) (by simp [b,d]) (by simp [c,d])
  exact (count_pos_iff n 1).mpr ⟨G, ht, by rw [hd]⟩

theorem positive : ∀ᶠ n in atTop, 0 < count n 1 :=
  (eventually_ge_atTop 4).mono count_odd_pos

end
end TreeRatio
