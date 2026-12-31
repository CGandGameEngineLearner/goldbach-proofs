import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
open Finset
namespace DAEight
def cut (K X p i : ℕ) : ℕ := if (2^i*p)^2 < 2^(K-1)*X then 1 else 0
def wt (K X p : ℕ) := ∑ i ∈ range K, cut K X p i
theorem bounds {K X p q : ℕ} (hk : 1 ≤ K) (h : p*q < X) (hh : X ≤ 2*(p*q)) :
    K ≤ wt K X p + wt K X q ∧ wt K X p + wt K X q ≤ K+1 := by
  have ke : K-1+1=K := by omega
  unfold wt
  constructor
  · rw [← sum_range_reflect (cut K X q) K, ← sum_add_distrib]
    have hs : K = ∑ _i ∈ range K, (1:ℕ) := by simp
    refine hs.trans_le (sum_le_sum ?_)
    intro i hi
    replace hi := mem_range.mp hi
    unfold cut
    split_ifs with a b c
    · omega
    · omega
    · omega
    · have he : 2^i*p*(2^(K-1-i)*q) = 2^(K-1)*(p*q) := by
        rw [mul_mul_mul_comm, ← pow_add, show i+(K-1-i) = K-1 by omega]
      have lt := Nat.mul_lt_mul_of_pos_left h (show 0 < 2^(K-1) by exact Nat.pow_pos (by decide))
      rw [← he] at lt
      have ht := Nat.mul_le_mul (le_of_not_gt a) (le_of_not_gt c)
      rw [← mul_pow, ← pow_two] at ht
      exact False.elim ((not_lt_of_ge ht) (Nat.pow_lt_pow_left lt (by decide)))
  · have de (r : ℕ) : ∑ i ∈ range K, cut K X r i =
        (∑ i ∈ range (K-1), cut K X r (i+1)) + cut K X r 0 := by
      simpa only [ke] using sum_range_succ' (cut K X r) (K-1)
    rw [de p, de q, add_add_add_comm, ← sum_range_reflect (fun i => cut K X q (i+1)) (K-1), ← sum_add_distrib]
    refine (Nat.add_le_add (sum_le_sum (g := fun _ => 1) ?_) (show cut K X p 0 + cut K X q 0 ≤ 2 by unfold cut; split_ifs <;> omega)).trans ?_
    · intro i hi
      replace hi := mem_range.mp hi
      unfold cut
      split_ifs with a b
      · have he : 2^(i+1)*p*(2^(K-1-1-i+1)*q) = 2^(K-1)*(2*(p*q)) := by
          rw [mul_mul_mul_comm, ← pow_add, show i+1+(K-1-1-i+1) = K-1+1 by omega, pow_succ, mul_assoc]
        have lt := Nat.mul_le_mul_left (2^(K-1)) hh
        rw [← he] at lt
        have ht := Nat.mul_lt_mul_of_lt_of_lt a b
        rw [← mul_pow, ← pow_two] at ht
        exact False.elim ((not_lt_of_ge (Nat.pow_le_pow_left lt 2)) ht)
      all_goals omega
    · simp; omega
def score (D K X x : ℕ) :=
  ∑ p ∈ (Icc 1 D).filter Nat.Prime, if p ∣ x then wt K X p else 0
theorem large {K D X p : ℕ} (hK : 2^(K-1)*X ≤ D^2) (hp : p.Prime) :
    (∑ r ∈ (Icc 1 D).filter Nat.Prime, if p = r then wt K X r else 0) = wt K X p := by
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i h
    have hD : D < p := by
      by_contra! h'
      exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h'⟩,hp⟩)
    symm
    apply sum_eq_zero
    intro i _
    have hle : D ≤ 2^i*p := hD.le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    exact ite_eq_right (not_lt_of_ge (hK.trans (Nat.pow_le_pow_left hle 2)))
theorem cost {K D X x : ℕ} (hk : 1 ≤ K) (hK : 2^(K-1)*X ≤ D^2)
    (hx : D < x) (hx' : 1 < x) (hh : X ≤ 2*x) (h : x < X)
    (hfac : x < x.minFac^3) (hsq : ¬∃ r : ℕ, r^2 = x) :
    let v := score D K X x + if Nat.Prime x then K+1 else 0
    K ≤ v ∧ v ≤ K+1 := by
  by_cases he : Nat.Prime x
  · have h0 : score D K X x = 0 := by
      apply sum_eq_zero
      intro r hr
      obtain ⟨hd,hr⟩ := mem_filter.mp hr
      have hrd := (mem_Icc.mp hd).2
      exact ite_eq_right (fun h' => (show r ≠ x by omega) ((Nat.prime_dvd_prime_iff_eq hr he).mp h'))
    simp [he,h0]
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  let p := x.minFac
  change x = p*q at hq
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hqp : q.Prime := by
    have hq1 : q ≠ 1 := by
      intro eq
      rw [eq,mul_one] at hq
      rw [hq] at he; exact he hp
    have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hq; omega)
    by_contra hn
    have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      ((Nat.minFac_dvd q).trans (by rw [hq]; exact Nat.dvd_mul_left q p : q ∣ x))
    have hsq' := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hqpos hn)
    apply (not_le_of_gt hfac)
    change p^3 ≤ x
    calc
      _ = p * p^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul_left p hsq'
      _ = x := hq.symm
  have hn : p ≠ q := by
    intro eq
    exact hsq ⟨p, by rw [sq]; exact (congrArg (p * ·) eq).trans hq.symm⟩
  have calcS : score D K X x = wt K X p + wt K X q := by
    unfold score
    conv_rhs => rw [← large hK hp, ← large hK hqp, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    have hrp := (mem_filter.mp hr).2
    simp only [hq, hrp.dvd_mul, Nat.prime_dvd_prime_iff_eq hrp hp, Nat.prime_dvd_prime_iff_eq hrp hqp]
    by_cases h1 : p = r
    · subst r; simp [hn, Ne.symm hn]
    by_cases h2 : q = r
    · subst r; simp [hn, Ne.symm hn]
    simp [h1,h2,Ne.symm h1,Ne.symm h2]
  dsimp only
  rw [calcS,ite_eq_right he,add_zero]
  exact bounds hk (hq ▸ h) (hq ▸ hh)
end DAEight
open DAEight


theorem Conjectures.TriangleLogSaving.Da08 : (open scoped Classical in
∀ N D : ℕ, 1024 ≤ N → Even N →
let X := N/2
X ≤ D^2 → 2*D < X →
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
∀ K : ℕ, 1 ≤ K → 2^(K-1)*X ≤ D^2 → D^2 < 2^K*X →
∀ S T : Finset ℕ, S ⊆ F → T ⊆ F → same S T →
 (K+1)*Nat.dist (G S) (G T) ≤ (S \ T).card) := by
  classical
  intro N D hN hn X _ hD I R G same F K hk hK _ S T hS hT hst
  have he : 2*X = N := by
    obtain ⟨m,hm⟩ := hn
    unfold X
    omega
  have cs : S.card = T.card := by
    have ht := hst 1 (mem_Icc.mpr ⟨le_rfl,by
      by_contra! hd
      have hz : D=0 := by omega
      rw [hz, Nat.zero_pow (by decide : 0 < (2:ℕ))] at hK
      have : 0 < 2^(K-1)*X := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      omega⟩)
    simpa using ht
  let v := fun x => score D K X x + if Nat.Prime x then K+1 else 0
  have hcost : ∀ x ∈ F, K ≤ v x ∧ v x ≤ K+1 := by
    intro x hx
    obtain ⟨hr,hsq⟩ := mem_filter.mp hx
    obtain ⟨hi,_,hm⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    exact cost hk hK (by omega) (by omega) (by omega) (by omega) (by omega) hsq
  have eq : ∑ x ∈ S, score D K X x = ∑ x ∈ T, score D K X x := by
    unfold score
    rw [sum_comm, sum_comm (s := T)]
    apply sum_congr rfl
    intro p hp
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, hst p (mem_filter.mp hp).1]
  have de (A : Finset ℕ) : ∑ x ∈ A, v x = (∑ x ∈ A, score D K X x) + (K+1)*G A := by
    unfold v G
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have bd (A B : Finset ℕ) (ha : A ⊆ F) (hb : B ⊆ F) (hc : A.card = B.card) :
      ∑ x ∈ A, v x ≤ (∑ x ∈ B, v x) + (A \ B).card := by
    have u := sum_le_sum (fun x (h : x ∈ A \ B) => (hcost x (ha (mem_sdiff.mp h).1)).2)
    have l := sum_le_sum (fun x (h : x ∈ B \ A) => (hcost x (hb (mem_sdiff.mp h).1)).1)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_add, Nat.mul_one] at u
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← card_sdiff_comm hc] at l
    rw [← sum_sdiff (inter_subset_left : A ∩ B ⊆ A), ← sum_sdiff (inter_subset_left : B ∩ A ⊆ B),
      sdiff_inter_self_left, sdiff_inter_self_left, inter_comm B A]
    omega
  have u := bd S T hS hT cs
  have l := bd T S hT hS cs.symm
  rw [de, de, eq] at u l
  rw [← card_sdiff_comm cs] at l
  unfold Nat.dist
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  omega
