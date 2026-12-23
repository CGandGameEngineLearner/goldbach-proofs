import Conjectures.CenterManuscripts.TreeDiameterRatio.Recurrence
import Mathlib.SetTheory.Cardinal.Order

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset
open scoped Classical

namespace TreeRatio
noncomputable section

def orders (n : ℕ) := bucket n n

theorem mem_orders {n : ℕ} {p : Root} : p ∈ orders n ↔ order p = n := by
  rw [orders,in_bucket]
  exact ⟨And.left,fun he => ⟨he, (height_lt_order p).le.trans he.le⟩⟩

theorem card_orders (n : ℕ) : (orders n).card = rn n := by
  rw [orders,bucket_card,small_stable (by omega)]

def ordered (n : ℕ) := (range (n+1)).biUnion fun d => orders d ×ˢ orders (n-d)

theorem mem_ordered {n : ℕ} {p : Root × Root} :
    p ∈ ordered n ↔ order p.1 + order p.2 = n := by
  simp only [ordered,mem_biUnion,mem_product,mem_orders,mem_range]
  constructor
  · rintro ⟨i,hi,h1,h2⟩; omega
  · intro h; exact ⟨order p.1,by omega,rfl,by omega⟩

theorem ordered_card (n : ℕ) :
    (ordered n).card = ∑ i ∈ range (n+1), rn i * rn (n-i) := by
  unfold ordered
  rw [card_biUnion]
  · simp only [card_product,card_orders]
  · intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    intro x hx hy
    exact h (((mem_orders.mp (mem_product.mp hx).1).symm).trans (mem_orders.mp (mem_product.mp hy).1))

private theorem orient {α : Type} [LinearOrder α] (f : Root → α) (s : Finset (Root × Root))
    (hs : ∀ p ∈ s, Prod.swap p ∈ s) :
    2 * (s.filter fun p => f p.2 ≤ f p.1).card =
    s.card + (s.filter fun p => f p.1 = f p.2).card := by
  let L := s.filter fun p => f p.2 ≤ f p.1
  let R := s.filter fun p => f p.1 ≤ f p.2
  have hc : L.card = R.card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      exact mem_filter.mpr ⟨hs _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · intro x _ y _ h; exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap,mem_filter.mpr ⟨hs _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,rfl⟩
  have hu : L ∪ R = s := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total (f x.2) (f x.1)).imp (And.intro h) (And.intro h)⟩
  have hi : L ∩ R = s.filter fun p => f p.1 = f p.2 := by
    ext x
    simp only [L,R,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1.1,le_antisymm h.2.2 h.1.2⟩,fun h =>
      ⟨⟨h.1,h.2.ge⟩,⟨h.1,h.2.le⟩⟩⟩
  have := card_union_add_card_inter L R
  rw [hu,hi,← hc,← two_mul] at this
  exact this.symm

def leaning (n : ℕ) := (ordered n).filter fun p => height p.2 ≤ height p.1
def tied (n : ℕ) := (ordered n).filter fun p => height p.1 = height p.2

theorem sprout_noncentral {p q : Root} (h : height q ≤ height p) :
    span (sprout p q) ≠ 2 * height (sprout p q) := by
  have := sprout_span p q
  dsimp only at this
  rw [sprout_height]
  omega

theorem lean_unique {p q r t : Root} (h : height q ≤ height p) (g : height t ≤ height r)
    (he : sprout p q = sprout r t) : p = r ∧ q = t := by
  have hd := congrArg height he
  rw [sprout_height,sprout_height] at hd
  have hc := congrArg children he
  rw [sprout_children,sprout_children] at hc
  have hm : p ∈ r ::ₘ children t := hc ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp hm with hpr | hm
  · subst r
    exact ⟨rfl,sprout_inj p he⟩
  · have := child_height hm
    omega

theorem split_noncentral {r : Root} (h : span r ≠ 2 * height r) :
    ∃ p q, r = sprout p q ∧ height q ≤ height p := by
  have h0 := span_le r
  have hp : 0 < height r := by omega
  obtain ⟨p,q,eq,he,hu⟩ := maximal_child (r := r) (k := height r-1) (by omega)
  have hb := sprout_span p q
  dsimp only at hb
  rw [← eq] at hb
  exact ⟨p,q,eq,by omega⟩

theorem lean_count (n : ℕ) : (leaning n).card + count n 0 = rn n := by
  let P := fun p => span p = 2*height p
  have he : (orders n |>.filter P).card = count n 0 := by
    rw [← even_card,← Set.ncard_coe_finset]
    have e : (↑((orders n).filter P) : Set Root) = {r | order r = n ∧ span r = 2*height r} := by
      ext
      simp [mem_orders,P]
    rw [e]
    rfl
  have hl : (leaning n).card = (orders n |>.filter fun p => ¬P p).card := by
    apply card_bij (fun p _ => sprout p.1 p.2)
    · intro p hp
      exact mem_filter.mpr ⟨mem_orders.mpr ((sprout_order _ _).trans
        (mem_ordered.mp (mem_filter.mp hp).1)),sprout_noncentral (mem_filter.mp hp).2⟩
    · intro p hp q hq eq
      exact Prod.ext_iff.mpr (lean_unique (mem_filter.mp hp).2 (mem_filter.mp hq).2 eq)
    · intro r hr
      obtain ⟨p,q,rfl,h⟩ := split_noncentral (mem_filter.mp hr).2
      exact ⟨(p,q),mem_filter.mpr ⟨mem_ordered.mpr ((sprout_order p q).symm.trans
        (mem_orders.mp (mem_filter.mp hr).1)),h⟩,rfl⟩
  rw [hl,← he,add_comm,card_filter_add_card_filter_not,card_orders]

def diagonal (n : ℕ) := if 2 ∣ n then rn (n/2) else 0

theorem diag_count (n : ℕ) : ((tied n).filter fun p => p.1 = p.2).card = diagonal n := by
  unfold diagonal
  split
  next h =>
    rw [← card_orders]
    symm
    apply card_bij (fun p _ => (p,p))
    · intro p hp
      have := mem_orders.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordered.mpr
        (show order p + order p = n by omega),rfl⟩,rfl⟩
    · intro p _ q _ hq; exact congrArg Prod.fst hq
    · rintro ⟨p,q⟩ hpq
      simp only [tied,mem_filter,mem_ordered] at hpq
      obtain ⟨⟨ho,_⟩,rfl⟩ := hpq
      exact ⟨p,mem_orders.mpr (by omega),rfl⟩
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨p,q⟩ hpq
    simp only [tied,mem_filter,mem_ordered] at hpq
    obtain ⟨⟨ho,_⟩,rfl⟩ := hpq
    omega

theorem tied_count (n : ℕ) : 2*count n 1 = (tied n).card + diagonal n := by
  let _ : LinearOrder Root := linearOrderOfSTO WellOrderingRel
  have h (p : Root × Root) (hp : p ∈ tied n) : p.swap ∈ tied n := by
    simp only [tied,mem_filter,mem_ordered,Prod.fst_swap,Prod.snd_swap] at hp ⊢
    exact ⟨(add_comm _ _).trans hp.1,hp.2.symm⟩
  let L := (tied n).filter fun p => p.2 ≤ p.1
  have hc : L.card = count n 1 := by
    let f : L → OddCode n := fun p => ⟨s(p.val.1,p.val.2),_,_,rfl,
      mem_ordered.mp (mem_filter.mp (mem_filter.mp p.property).1).1,
      (mem_filter.mp (mem_filter.mp p.property).1).2⟩
    have bij : Function.Bijective f := by
      constructor
      · intro x y he
        have hx : x.val.2 ≤ x.val.1 := (mem_filter.mp x.property).2
        have hy : y.val.2 ≤ y.val.1 := (mem_filter.mp y.property).2
        have eq : s(x.val.1,x.val.2) = s(y.val.1,y.val.2) := congrArg Subtype.val he
        apply Subtype.ext
        rcases Sym2.eq_iff.mp eq with hu | ⟨ha,hb⟩
        · exact Prod.ext_iff.mpr hu
        · rw [ha,hb] at hx
          exact Prod.ext (ha.trans (le_antisymm hy hx)) (hb.trans (le_antisymm hx hy))
      · rintro ⟨s,p,q,rfl,ho,he⟩
        rcases le_total q p with hl | hl
        · exact ⟨⟨(p,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordered.mpr ho,he⟩,hl⟩⟩,rfl⟩
        · exact ⟨⟨(q,p),mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_ordered.mpr ((add_comm _ _).trans ho),he.symm⟩,hl⟩⟩,Subtype.ext (Sym2.eq_swap ..)⟩
    rw [← odd_card,← Nat.card_congr (Equiv.ofBijective f bij)]
    simp
  rw [← hc,← diag_count]
  have hh := orient id (tied n) h
  have eq : ((tied n).filter fun p => id p.1 = id p.2) =
      ((tied n).filter fun p => p.1 = p.2) := by ext; simp
  convert hh using 3
  all_goals ext; simp [L]

theorem dissymmetry (n : ℕ) :
    2*(count n 0 + count n 1) + (∑ i ∈ range (n+1), rn i * rn (n-i)) =
      2*rn n + diagonal n := by
  have h : 2*(leaning n).card = (ordered n).card + (tied n).card := by
    apply orient height
    intro p hp
    exact mem_ordered.mpr ((add_comm _ _).trans (mem_ordered.mp hp))
  rw [← ordered_card]
  have := lean_count n
  have := tied_count n
  omega

end
end TreeRatio
