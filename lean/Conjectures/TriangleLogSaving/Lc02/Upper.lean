import Conjectures.TriangleLogSaving.Lc02.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Card

namespace LC02

open Finset

private def small := (Icc 1 D).filter Nat.Prime

private def charge (w : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ p ∈ small, if p ∣ x then 1 + w p else 0

lemma factors {x : ℕ} (lo : N ≤ 4*x) (hi : 2*x < N)
    (hrough : N < x.minFac^3) (hsq : x.sqrt^2 ≠ x) (hn : ¬ x.Prime) :
    x.minFac.Prime ∧ (x/x.minFac).Prime ∧ x.minFac < x/x.minFac ∧ x.minFac ≤ D := by
  let p := x.minFac
  let q := x/p
  have hx : 2 ≤ x := by unfold N at lo; omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hle : p ≤ q := Nat.minFac_le_div (by omega) hn
  have hq : q.Prime := by
    by_contra h
    have q2 := hp.two_le.trans hle
    have hdiv : q ∣ x := ⟨p, by rw [Nat.mul_comm]; exact he.symm⟩
    have hm : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show q ≠ 1 by omega)).two_le ((Nat.minFac_dvd _).trans hdiv)
    have hs : p^2 ≤ q := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) h)
    apply (Nat.not_le.mpr hrough)
    calc
      p^3 = p*p^2 := Nat.pow_succ'
      _ ≤ p*q := Nat.mul_le_mul_left p hs
      _ = x := he
      _ ≤ N := by omega
  have hlt : p < q := by
    refine lt_of_le_of_ne hle ?_
    intro e
    have ee : p*p = x := by rw [e] at he ⊢; exact he
    exact hsq (by rw [← ee, Nat.sqrt_eq, sq])
  have hD : p ≤ D := by
    by_contra h
    have hge : D*D ≤ x := (Nat.mul_le_mul (by omega : D ≤ p) (by omega : D ≤ q)).trans he.le
    unfold N at hi
    unfold D at hge
    omega
  exact ⟨hp,hq,hlt,hD⟩

private lemma charge_prod (w : ℕ → ℤ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hD : p ≤ D) :
    charge w (p*q) = 1+w p + (if q ≤ D then 1+w q else 0) := by
  have he : small.filter (fun j => j ∣ p*q) =
      insert p (if q ≤ D then ({q} : Finset ℕ) else ∅) := by
    ext j
    rw [mem_filter,mem_insert]
    constructor
    · rintro ⟨hj,hdiv⟩
      obtain ⟨hu,hj'⟩ := mem_filter.mp hj
      rcases hj'.dvd_mul.mp hdiv with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hj' hp).mp h)
      · have eq := (Nat.prime_dvd_prime_iff_eq hj' hq).mp h
        subst j
        exact .inr (by rw [ite_eq_left (mem_Icc.mp hu).2]; exact mem_singleton_self _)
    · rintro (rfl | h)
      · exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hD⟩,hp⟩,dvd_mul_right _ _⟩
      · split at h
        next hqD =>
          obtain rfl := mem_singleton.mp h
          exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hqD⟩,hq⟩,dvd_mul_left _ _⟩
        next => exact False.elim (notMem_empty _ h)
  rw [charge, ← sum_filter, he]
  split <;> simp [hlt.ne]

private lemma row_balance (w : ℕ → ℤ) (hw : ∀ p, D < p → w p = 0)
    {j x : ℕ} (hj : j ∈ A) (hx : x ∈ col j) :
    W w x + charge w x + 2 * (if x.Prime then 1 else 0) = 2 := by
  obtain ⟨lo,hi,_,rough,ns⟩ := (mem_filter.mp hj).2 x hx
  by_cases h : x.Prime
  · have cz : charge w x = 0 := by
      apply sum_eq_zero
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      have hpd := (mem_Icc.mp hp).2
      have hpx : p < x := by unfold D at hpd; unfold N at lo; omega
      exact ite_eq_right ((Nat.prime_def_lt'.mp h).2 p hp'.two_le hpx)
    rw [W, ite_eq_left h, cz, ite_eq_left h]
    decide
  · obtain ⟨hp,hq,hlt,hD⟩ := factors lo hi rough ns h
    have hc := charge_prod w hp hq hlt hD
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd x)] at hc
    rw [W, ite_eq_right h, hc, ite_eq_right h]
    by_cases hqD : D < x/x.minFac
    · rw [hw _ hqD, ite_eq_left hqD, ite_eq_right (Nat.not_le.mpr hqD)]
      omega
    · rw [ite_eq_right hqD, ite_eq_left (Nat.le_of_not_gt hqD)]
      omega

private lemma cols_disj {S : Finset ℕ} (hs : S ⊆ A) :
    (↑S : Set ℕ).PairwiseDisjoint col := by
  intro j hj u hu hne
  have hj' := mem_range.mp (mem_filter.mp (hs hj)).1
  have hu' := mem_range.mp (mem_filter.mp (hs hu)).1
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨i,_,ei⟩ := mem_image.mp hx
  obtain ⟨l,_,el⟩ := mem_image.mp hx'
  have e : j + k*i = u + k*l := by
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.add_left_cancel (ei.trans el.symm))
  apply hne
  have eq := congrArg (· % k) e
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj',Nat.mod_eq_of_lt hu'] using eq

private lemma cols_card (j : ℕ) : (col j).card = 3 := by
  have inj : Function.Injective (cell j) := by
    intro i l e
    suffices k*i = k*l from Nat.eq_of_mul_eq_mul_left (by decide : 0 < k) this
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.add_left_cancel e))
  rw [col,card_image_of_injective _ inj,card_range]

private lemma rows_card {S : Finset ℕ} (hs : S ⊆ A) : (rows S).card = S.card * 3 := by
  rw [rows,card_biUnion (cols_disj hs)]
  simp [cols_card]

private lemma same_size {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A)
    (he : same S T) : S.card = T.card := by
  have e := he 1 (mem_Icc.mpr ⟨by decide,by decide⟩)
  simp only [one_dvd,filter_true,rows_card hs,rows_card ht] at e
  omega

private lemma charge_same (w : ℕ → ℤ) {S T : Finset ℕ} (he : same S T) :
    (∑ x ∈ rows S, charge w x) = ∑ x ∈ rows T, charge w x := by
  unfold charge
  rw [sum_comm,sum_comm (s := rows T)]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, he p (mem_filter.mp hp).1]

private lemma full_balance (w : ℕ → ℤ) (hw : ∀ p, D < p → w p = 0)
    {S : Finset ℕ} (hs : S ⊆ A) :
    (∑ j ∈ S, R w j) + (∑ x ∈ rows S, charge w x) + 2*(G S : ℤ) =
      (rows S).card • (2:ℤ) := by
  have he : (∑ x ∈ rows S, W w x) = ∑ j ∈ S, R w j := sum_biUnion (cols_disj hs)
  rw [← he,G,← sum_boole,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_const]
  refine sum_congr rfl ?_
  intro x hx
  obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hx
  exact row_balance w hw (hs hj) hx'

private lemma two_diff (w : ℕ → ℤ) (hw : ∀ p, D < p → w p = 0)
    {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A)
    (e : same S T) (hs' : H S = 101) (ht' : H T = 101) (ms : M S = 0) (mt : M T = -10) :
    (∑ j ∈ T, R w j) - (∑ j ∈ S, R w j) = 2 := by
  have c := same_size hs ht e
  have s := full_balance w hw hs
  have t := full_balance w hw ht
  rw [charge_same w e, rows_card hs, c, ← rows_card ht] at s
  unfold M at ms mt
  rw [hs',c] at ms
  rw [ht'] at mt
  omega

private lemma two_on_pair {S T Z : Finset ℕ} {f : ℕ → ℤ}
    (h : (∑ j ∈ T, f j) - (∑ j ∈ S, f j) = 2)
    (cap : ∀ j ∈ S ∪ T, |f j| ≤ if j ∈ Z then 1 else 0) :
    2 ≤ ((S ∪ T) ∩ Z).card := by
  have e : (2:ℤ) ≤ (((S ∪ T) ∩ Z).card:ℤ) := by
    calc
      (2:ℤ) = (∑ j ∈ S ∪ T, if j ∈ T then f j else 0) -
          (∑ j ∈ S ∪ T, if j ∈ S then f j else 0) := by
        rw [sum_ite_mem, sum_ite_mem, inter_eq_right.mpr subset_union_right,
          inter_eq_right.mpr subset_union_left, h]
      _ ≤ ∑ j ∈ S ∪ T, if j ∈ Z then 1 else 0 := by
        rw [← sum_sub_distrib]
        apply sum_le_sum
        intro j hj
        have ha := cap j hj
        rw [Int.abs_eq_natAbs] at ha
        by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;>
          simp only [hs,ht,ite_true,ite_false] <;> omega
      _ = (((S ∪ T) ∩ Z).card:ℤ) := by rw [sum_boole, filter_mem_eq_inter]
  omega

theorem upper (w : ℕ → ℤ) (hw : ∀ p, D < p → w p = 0)
    (Z : Finset ℕ) (hz : Z.card ≤ 25)
    (hr : ∀ j ∈ A, |R w j| ≤ if j ∈ Z then 1 else 0) :
    ∀ (r : ℕ) (S T : Fin r → Finset ℕ), valid r S T → r ≤ 12 := by
  intro r S T hv
  let U : Fin r → Finset ℕ := fun i => (S i ∪ T i) ∩ Z
  have lower (i : Fin r) : 2 ≤ (U i).card := by
    obtain ⟨hs,ht,h,_,hs',ht',ms,mt⟩ := hv.1 i
    exact two_on_pair (two_diff w hw hs ht h hs' ht' ms mt)
      (fun j hj => hr j (union_subset hs ht hj))
  have hd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint U := by
    intro i _ j _ h
    exact (hv.2 i j h).mono inter_subset_left inter_subset_left
  have ub : univ.biUnion U ⊆ Z := by
    intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact (mem_inter.mp hi).2
  have hsum : r * 2 ≤ 25 := by
    calc
      r * 2 = ∑ _i : Fin r, (2:ℕ) := by simp
      _ ≤ ∑ i : Fin r, (U i).card := sum_le_sum fun i _ => lower i
      _ = (univ.biUnion U).card := (card_biUnion hd).symm
      _ ≤ Z.card := card_le_card ub
      _ ≤ 25 := hz
  omega

end LC02
