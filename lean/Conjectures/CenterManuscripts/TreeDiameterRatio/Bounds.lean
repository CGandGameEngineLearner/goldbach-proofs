import Conjectures.CenterManuscripts.TreeDiameterRatio.Insert
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.BigOperators

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset SimpleGraph

namespace TreeRatio
noncomputable section

def longOdd (n H : ℕ) := Nat.card {s : OddCode n // H ≤ level s.val}

def small (n H : ℕ) := Nat.card (rooted n (· ≤ H))

def tall (n H : ℕ) := Nat.card (rooted n (H ≤ ·))

theorem long_le (n H : ℕ) : longOdd n H ≤ count n 1 := by
  rw [← odd_card]
  unfold longOdd
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem odd_height_bound (n : ℕ) (P : ℕ → Prop) :
    Nat.card {s : OddCode n // P (2*level s.val+1)} ≤ Nat.card (rooted n P) := by
  refine le_trans ?_ (root_at_end n P)
  choose G ht a b e h using (fun z : OddCode n => pair_lift z)
  have he (z) := (h z).1
  have hh (z) := (h z).2
  have hd (z) : (G z).diam = 2*level z.val+1 := by
    rw [he z, level_pair, (equal_halves (ht z) (e z) (hh z)).1, hh z, max_self]
  let f : {s : OddCode n // P (2*level s.val+1)} → diameterClasses n P :=
    fun s => ⟨orbit (G s.val), G s.val, ht s.val, (hd s.val).symm ▸ s.property, rfl⟩
  apply Nat.card_le_card_of_injective f
  intro x y eq
  obtain ⟨g⟩ := orbit_eq_iff.mp (show orbit (G x.val) = orbit (G y.val) from congrArg Subtype.val eq)
  exact Subtype.ext (Subtype.ext ((he x.val).trans ((edge_unique (ht _) (e _) (ht _) (e _)
    (hh _) (hh _) g).trans (he y.val).symm)))

theorem long_tall (n H : ℕ) : longOdd n H ≤ tall n H := by
  refine le_trans ?_ (odd_height_bound n (H ≤ ·))
  exact Nat.card_le_card_of_injective (fun x : {s : OddCode n // H ≤ level s.val} =>
    ⟨x.val, show H ≤ 2 * level x.val.val + 1 from by have := x.property; omega⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

theorem long_lower (n H : ℕ) : count n 1 ≤ longOdd n H + small n (2*H) := by
  classical
  rw [← odd_card]
  let p := fun s : OddCode n => H ≤ level s.val
  have hc := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at hc
  rw [← hc]
  apply Nat.add_le_add_left
  refine le_trans ?_ (odd_height_bound n (· ≤ 2*H))
  refine Nat.card_le_card_of_injective (fun x : {s : OddCode n // ¬p s} =>
    ⟨x.val, show 2*level x.val.val+1 ≤ 2*H from by
      have h : ¬ H ≤ level x.val.val := x.property
      omega⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

abbrev Roots (k : ℕ) := {r : Root // order r = k}

instance (k : ℕ) : Finite (Roots k) := (finite_order k).to_subtype

abbrev Inputs (n H K : ℕ) := Σ i : Fin K, Roots (i.val+1) ×
  {s : OddCode (n-(i.val+1)) // H ≤ level s.val}

def output {n H K : ℕ} (x : Inputs n H K) : Root := insertRoot x.2.2.val.val x.2.1.val

theorem inputs_card (n H K : ℕ) :
    Nat.card (Inputs n H K) = ∑ i ∈ range K, rn (i+1) * longOdd (n-(i+1)) H := by
  rw [← Fin.sum_univ_eq_sum_range, Nat.card_sigma]
  exact sum_congr rfl fun _ _ => Nat.card_prod _ _

theorem lower_count {K H n : ℕ} (hK : K ≤ H) (hn : K ≤ n) :
    (∑ i ∈ range K, rn (i+1) * longOdd (n-(i+1)) H) ≤ count n 0 := by
  rw [← inputs_card, ← even_card]
  have hr (x : Inputs n H K) : height x.2.1.val ≤ level x.2.2.val.val := by
    have := height_lt_order x.2.1.val
    have := x.2.1.property
    have := x.2.2.property
    omega
  let f : Inputs n H K → EvenCode n := fun x => ⟨output x, by
    have hu := inserted x.2.2.val x.2.1.val ((hr x).trans (Nat.le_succ _))
    unfold output
    rw [hu.1, hu.2.1, hu.2.2, x.2.1.property]
    exact ⟨by omega,rfl⟩⟩
  apply Nat.card_le_card_of_injective f
  rintro ⟨i,r,s⟩ ⟨j,t,u⟩ he
  obtain ⟨hs,hrt⟩ := reversible s.val u.val (hr ⟨i,r,s⟩) (hr ⟨j,t,u⟩) (congrArg Subtype.val he)
  have hij : i = j := Fin.ext (Nat.succ.inj (r.property.symm.trans
    ((congrArg order hrt).trans t.property)))
  subst j
  have er : r = t := Subtype.ext hrt
  have es : s = u := Subtype.ext (Subtype.ext hs)
  rw [er,es]

theorem upper_count (n H : ℕ) :
    count n 0 ≤ small n H + ∑ i ∈ range n, rn (i+1) * longOdd (n-(i+1)) H := by
  have : Finite (rooted n (· ≤ H)) := (finite_rooted _ _).to_subtype
  rw [← inputs_card, ← even_card, small, ← Nat.card_sum]
  let f : rooted n (· ≤ H) ⊕ Inputs n H n → Root := Sum.elim Subtype.val output
  have cover (x : EvenCode n) : ∃ y, f y = x.val := by
    by_cases hx : height x.val ≤ H
    · exact ⟨.inl ⟨x.val,x.property.1,hx⟩,rfl⟩
    let h := height x.val - 1
    have he : height x.val = h+1 := by unfold h; omega
    obtain ⟨m,s,t,hs,ht,eq⟩ := decompose_even (x.property.2.trans (by rw [he])) he
    have ho := (inserted s t (by omega)).1
    rw [← eq, x.property.1] at ho
    have ht' := order_pos t
    let i : Fin n := ⟨order t - 1, by omega⟩
    have hi : order t = i.val+1 := by unfold i; simp; omega
    have hm : m = n-(i.val+1) := by omega
    let u : OddCode (n-(i.val+1)) := ⟨s.val, by rw [← hm]; exact s.property⟩
    have hu : H ≤ level s.val := by omega
    exact ⟨.inr ⟨i,⟨t,hi⟩,⟨u,hu⟩⟩,eq.symm⟩
  choose g hg using cover
  exact Nat.card_le_card_of_injective g fun x y h =>
    Subtype.ext ((hg x).symm.trans ((congrArg f h).trans (hg y)))

end
end TreeRatio
