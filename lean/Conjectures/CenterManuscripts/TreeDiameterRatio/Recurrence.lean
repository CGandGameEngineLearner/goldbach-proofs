import Conjectures.CenterManuscripts.TreeDiameterRatio.Bounds

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset
open scoped Classical

namespace TreeRatio
noncomputable section

def bucket (n h : ℕ) : Finset Root := (finite_rooted n (· ≤ h)).toFinset

theorem in_bucket {p : Root} {n h : ℕ} : p ∈ bucket n h ↔ order p = n ∧ height p ≤ h :=
  Set.Finite.mem_toFinset _

theorem bucket_card (n h : ℕ) : (bucket n h).card = small n h := by
  unfold bucket small
  rw [← Set.ncard_eq_toFinset_card _ (finite_rooted n (· ≤ h))]
  rfl

theorem empty_bucket (h : ℕ) : bucket 0 h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact (order_pos r).ne' (in_bucket.mp hr).1

theorem small_zero (h : ℕ) : small 0 h = 0 := by rw [← bucket_card,empty_bucket,card_empty]

theorem small_one (h : ℕ) : small 1 h = 1 := by
  have h1 : bucket 1 h = {leaf} := by
    ext p
    rw [in_bucket,mem_singleton]
    constructor
    · rintro ⟨e,_⟩
      exact height_zero (by have := height_lt_order p; omega)
    · rintro rfl
      exact ⟨leaf_order,by rw [leaf_height]; omega⟩
  rw [← bucket_card,h1,card_singleton]

theorem small_stable {n h : ℕ} (hn : n ≤ h+1) : small n h = rn n := by
  have he : rooted n (· ≤ h) = {r : Root | order r = n} := by
    ext r
    change order r = n ∧ height r ≤ h ↔ order r = n
    exact ⟨And.left, fun e => ⟨e,by have := height_lt_order r; omega⟩⟩
  rw [small,he]
  rfl

theorem small_le (n h : ℕ) : small n h ≤ rn n := by
  rw [← small_stable (n := n) (h := max h n) (by omega),← bucket_card,← bucket_card]
  apply card_le_card
  intro p hp
  exact in_bucket.mpr ⟨(in_bucket.mp hp).1,(in_bucket.mp hp).2.trans (le_max_left _ _)⟩

def occurrences (p : Root) (n h : ℕ) : ℕ :=
  ∑ r ∈ bucket n h, (children r).count p

theorem sprout_inj (p : Root) : Function.Injective (sprout p) := by
  intro q r h
  have e := congrArg children h
  rw [sprout_children,sprout_children,Multiset.cons_inj_right] at e
  exact children_bijective.1 e

theorem occurrence_step {p : Root} {h : ℕ} (hp : height p ≤ h) (n : ℕ) :
    occurrences p n (h+1) = occurrences p (n-order p) (h+1) + small (n-order p) (h+1) := by
  let s := bucket (n-order p) (h+1)
  have h1 : occurrences p n (h+1) = ∑ q ∈ s, ((children q).count p + 1) := by
    unfold occurrences
    rw [← sum_filter_ne_zero]
    symm
    apply sum_bij (fun q _ => sprout p q)
    · intro q hq
      obtain ⟨ho,he⟩ := in_bucket.mp hq
      have := order_pos q
      rw [mem_filter,in_bucket,sprout_order,sprout_height,sprout_children,
        Multiset.count_cons_self]
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · exact fun _ _ _ _ eq => sprout_inj p eq
    · intro r hr
      rw [mem_filter,in_bucket,Multiset.count_ne_zero] at hr
      obtain ⟨q,rfl⟩ := unroll hr.2
      rw [sprout_order,sprout_height] at hr
      exact ⟨q,in_bucket.mpr ⟨by omega,by omega⟩,rfl⟩
    · intro q _
      rw [sprout_children,Multiset.count_cons_self]
  rw [h1,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← bucket_card]
  rfl

theorem occurrence_sum {p : Root} {h : ℕ} (hp : height p ≤ h) (n N : ℕ) (hn : n ≤ N) :
    occurrences p n (h+1) = ∑ j ∈ range N, small (n-(j+1)*order p) (h+1) := by
  induction N generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this,occurrences,empty_bucket]
  | succ N ih =>
    have := order_pos p
    rw [occurrence_step hp,ih _ (by omega),sum_range_succ',zero_add,one_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.sub_sub,Nat.add_mul (j+1),one_mul,add_comm (order p)]

theorem size_sum (r : Root) (N h : ℕ) (hn : order r ≤ N) (hh : height r ≤ h+1) :
    (∑ d ∈ range N, ∑ p ∈ bucket d h, d * (children r).count p) = order r - 1 := by
  by_cases he : children r = 0
  · rw [he,childless he,leaf_order]
    simp
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero he
  obtain ⟨q,eq⟩ := unroll hp
  rw [eq,sprout_order] at hn ⊢
  rw [eq,sprout_height] at hh
  have hp' := order_pos p
  have hq := order_pos q
  have hsum := size_sum q N h (by omega) (by omega)
  have hterm (d : ℕ) : (∑ u ∈ bucket d h, d * (if u = p then 1 else 0)) =
      if d = order p then d else 0 := by
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',in_bucket]
    have ht : height p ≤ h := by omega
    simp [ht,eq_comm]
  simp only [sprout_children,Multiset.count_cons,mul_add,sum_add_distrib,hterm]
  rw [hsum,sum_ite_eq_of_mem' _ _ _ (mem_range.mpr (by omega))]
  omega
termination_by order r
decreasing_by rw [eq,sprout_order]; omega

theorem height_recurrence (n h N : ℕ) (hn : n ≤ N) :
    (n-1) * small n (h+1) =
      ∑ d ∈ range N, d * small d h * ∑ j ∈ range N, small (n-(j+1)*d) (h+1) := by
  have he : (n-1) * small n (h+1) =
      ∑ r ∈ bucket n (h+1), ∑ d ∈ range N, ∑ p ∈ bucket d h,
        d * (children r).count p := by
    rw [← bucket_card,mul_comm,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨ho,hh⟩ := in_bucket.mp hr
    rw [size_sum _ _ _ (ho.le.trans hn) hh,ho]
  rw [he,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  have hs (p : Root) (hp : p ∈ bucket d h) :
      (∑ r ∈ bucket n (h+1), d * (children r).count p) =
        d * ∑ j ∈ range N, small (n-(j+1)*d) (h+1) := by
    rw [← mul_sum]
    obtain ⟨ho,hh⟩ := in_bucket.mp hp
    exact congrArg (d * ·) (by simpa only [ho,occurrences] using occurrence_sum hh n N hn)
  rw [sum_congr rfl hs,sum_const,nsmul_eq_mul,bucket_card]
  ac_rfl

end
end TreeRatio
