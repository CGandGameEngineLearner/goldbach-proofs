import Mathlib
import Conjectures.Collatz.GapRank
import Conjectures.Collatz.GapConvex
import Conjectures.Collatz.ReturnQuotient

open Finset
open scoped Classical
namespace GapCount

private def diff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | j+1 => f (j+1) - f j

private lemma pieces {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    ∑ j ∈ range (m+1), diff f j = f m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,Nat.add_sub_of_le (hf (Nat.le_succ _))]

/-- Discrete integration by parts with nonnegative increments. -/
private lemma expand {f : ℕ → ℕ} (hf : Monotone f) (P : ℕ → Prop)
    [DecidablePred P] (n : ℕ) :
    ∑ b ∈ (Icc 1 n).filter P, f (n-b) =
    ∑ j ∈ range n, ((Icc 1 (n-j)).filter P).card * diff f j := by
  have hx (b : ℕ) (hb : b ∈ (Icc 1 n).filter P) :
      f (n-b) = ∑ j ∈ range n, if b ≤ n-j then diff f j else 0 := by
    obtain ⟨hb1,hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [← sum_filter,show (range n).filter (fun j => b ≤ n-j) = range (n-b+1) by
      ext j; simp; omega,pieces hf]
  rw [sum_congr rfl hx, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, show ((Icc 1 n).filter P).filter (fun b => b ≤ n-j) =
      (Icc 1 (n-j)).filter P by
        ext b
        simp only [mem_filter,mem_Icc]
        grind, sum_const,smul_eq_mul]

private lemma full {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (n-i)*diff f i := by
  have e := expand hf (fun _ => True) n
  simp only [filter_true,Nat.card_Icc,Nat.add_sub_cancel] at e
  rw [← e]
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]; intros; first | omega | congr 1; omega

/-- Prefix discrepancy of size a translates to horizontal error a for every
nondecreasing convolution kernel. No independence of successive gaps is needed. -/
private lemma sandwich {P : ℕ → Prop} [DecidablePred P] {w a : ℕ}
    (bound : ∀ m, m-a ≤ w*((Icc 1 m).filter P).card ∧ w*((Icc 1 m).filter P).card ≤ m+a)
    {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    ∑ i ∈ range (n-a), f i ≤ w*(∑ b ∈ (Icc 1 n).filter P, f (n-b)) ∧
      w*(∑ b ∈ (Icc 1 n).filter P, f (n-b)) ≤ ∑ i ∈ range (n+a), f i := by
  rw [full hf, full hf, expand hf P, mul_sum]
  simp_rw [← mul_assoc]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.sub_le n a)))
    refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
    exact (show n-a-i = n-i-a by omega) ▸ (bound (n-i)).1
  · apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.le_add_right n a)))
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    have := mem_range.mp hi
    exact (bound (n-i)).2.trans (by omega)

private abbrev allowed (h z b : ℕ) :=
  0 < b ∧ 2^b*z % 3 = 1 ∧ (h = 0 ∨ 2^b*z % 9 ≠ 1)

private def back (z b : ℕ) := (2^b*z-1)/3

private lemma unit {h z b : ℕ} (pos : 0 < h) (a : allowed h z b) : back z b % 3 ≠ 0 := by
  unfold back
  have one := a.2.1
  have nine := a.2.2.resolve_left pos.ne'
  omega

private def width (h : ℕ) := if h = 0 then 2 else 3
private def margin (h : ℕ) := if h = 0 then 1 else 3

private lemma rank_bound (h z : ℕ) (hz : z % 3 ≠ 0) (m : ℕ) :
    m-margin h ≤ width h * ((Icc 1 m).filter (allowed h z)).card ∧
    width h * ((Icc 1 m).filter (allowed h z)).card ≤ m+margin h := by
  let S (u : ℕ) := (Icc 1 u).filter (allowed h z)
  let r := (S m).card
  have mono {u v : ℕ} (huv : u ≤ v) : S u ⊆ S v := by
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl huv)
  have rank (j : ℕ) (hj : 0 < j) : ∃ b, allowed h z b ∧ (S b).card = j ∧
      width h*j ≤ b+margin h ∧ b+width h ≤ width h*j+margin h+1 := by
    obtain ⟨ex,bd⟩ := Conjectures.Collatz.GapRank h z j hz hj
    obtain ⟨b,⟨ab,rb⟩,_⟩ := ex
    refine ⟨b,ab,rb,?_⟩
    obtain ⟨lo,hi⟩ := bd b ab rb
    unfold width margin
    by_cases e : h = 0
    · simp only [e, ite_true]; have := lo e; omega
    · simp only [ite_eq_right e]; have := hi (by omega); omega
  change m-margin h ≤ width h*r ∧ width h*r ≤ m+margin h
  constructor
  · obtain ⟨b,_,rb,_,hi⟩ := rank (r+1) (by omega)
    have lt : m < b := by
      by_contra! small
      have : (S b).card ≤ r := card_le_card (mono small)
      omega
    rw [Nat.mul_succ] at hi
    omega
  · by_cases z0 : r = 0
    · simp [z0]
    obtain ⟨b,ab,rb,lo,_⟩ := rank r (by omega)
    have le : b ≤ m := by
      by_contra! lt
      have same : S m = S b := eq_of_subset_of_card_le (mono lt.le) rb.le
      have : b ∈ S m := same.symm ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨ab.1,le_rfl⟩,ab⟩
      exact lt.not_ge (mem_Icc.mp (mem_filter.mp this).1).2
    omega

private lemma low_sum (h a n : ℕ) (ha : h = 0 → a = 0) :
    ∑ i ∈ range n, (i-a).choose h = (n-a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases a' : a ≤ n
    · rw [show n+1-a = n-a+1 by omega, Nat.choose_succ_succ,add_comm]
    · have h0 : 0 < h := by by_contra! bad; have := ha (by omega); omega
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ a),
        Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a),Nat.choose_eq_zero_of_lt h0,add_zero]

private def radius (h : ℕ) := 3*h-2
private def cost (h : ℕ) := if h = 0 then 1 else 2*3^(h-1)
private lemma radius_succ (h : ℕ) : radius (h+1) = radius h + margin h := by
  unfold radius margin; split <;> omega
private lemma cost_succ (h : ℕ) : cost (h+1) = width h * cost h := by
  cases h with
  | zero => rfl
  | succ k => simp [cost,width,pow_succ]; ring


end GapCount

open GapCount

namespace Backward

private def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
private def R (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
private def K (n x : ℕ) := ((range n).filter (fun i => R i x % 2 = 1)).card

private lemma next (n x : ℕ) : R (n+1) x = T (R n x) := rfl

private lemma visits (n x : ℕ) : K (n+1) x = K n x + if R n x % 2 = 1 then 1 else 0 := by
  unfold K
  rw [range_add_one,filter_insert]
  split <;> simp_all

private lemma small (n x : ℕ) : x ≤ 2^n * R n x := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [pow_succ,mul_assoc,next]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    unfold T
    split <;> omega

private lemma indiv (n x : ℕ) (hx : 0 < K n x) : R n x % 3 ≠ 0 := by
  induction n with
  | zero => simp [K] at hx
  | succ n ih =>
    rw [visits] at hx
    rw [next]
    unfold T
    split
    · have e : 0 < K n x := by split at hx <;> omega
      have := ih e
      omega
    · omega

private def fiber (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :=
  (Icc 1 (2^n*z)).filter (fun x => P x ∧ K n x = k ∧ R n x = z)

private lemma mem {P : ℕ → Prop} [DecidablePred P] {x k n z : ℕ} :
    x ∈ fiber P k n z ↔ 0 < x ∧ P x ∧ K n x = k ∧ R n x = z := by
  rw [fiber,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hx,hp,hk,rfl⟩
    exact ⟨⟨hx,small n x⟩,hp,hk,rfl⟩

private def size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) := (fiber P k n z).card

private lemma split_size (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) (n+1) z =
      (if allowed k z 1 then size P k n (back z 1) else 0) + size P (k+1) n (2*z) := by
  let L := if allowed k z 1 then fiber P k n (back z 1) else ∅
  let E := fiber P (k+1) n (2*z)
  have elm (x : ℕ) : x ∈ L ↔ allowed k z 1 ∧ 0 < x ∧ P x ∧ K n x = k ∧ R n x = back z 1 := by
    unfold L
    split
    · rename_i h
      rw [mem,and_iff_right h]
    · rename_i h
      simp only [h, false_and, notMem_empty,iff_self]
  have disj : Disjoint L E := by
    refine disjoint_left.mpr (fun {x} hl he => ?_)
    have := (elm x).mp hl
    have := mem.mp he
    omega
  have decomp : fiber P (k+1) (n+1) z = L ∪ E := by
    ext x
    rw [mem_union,elm,mem,visits,next]
    change _ ↔ _ ∨ x ∈ fiber P (k+1) n (2*z)
    rw [mem]
    simp only [T,back,allowed,pow_one]
    have := indiv n x
    split_ifs <;> grind
  unfold size
  rw [decomp,card_union_of_disjoint disj]
  unfold L E
  split <;> simp

private lemma tails (P : ℕ → Prop) [DecidablePred P] (k n z : ℕ) :
    size P (k+1) n z =
      ∑ b ∈ Icc 1 n, if allowed k z b then size P k (n-b) (back z b) else 0 := by
  induction n generalizing z with
  | zero => simp [size,fiber,K]
  | succ n ih =>
    rw [split_size,ih,show Icc 1 (n+1) = insert 1 ((Icc 1 n).image (fun b => b+1)) by
      ext b
      simp only [mem_Icc,mem_insert,mem_image]
      constructor
      · rintro ⟨h,h'⟩
        by_cases e : b = 1
        · exact .inl e
        · exact .inr ⟨b-1,by omega,by omega⟩
      · rintro (rfl|⟨a,ha,rfl⟩) <;> omega,
      sum_insert (by simp), Nat.add_sub_cancel, sum_image (by intro a _ b _ e; exact Nat.succ.inj e)]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have : 0 < b := (mem_Icc.mp hb).1
    simp [allowed,back,pow_succ,mul_assoc,this]

private lemma zero_size (P : ℕ → Prop) [DecidablePred P] (n z : ℕ) (hz : 0 < z) :
    size P 0 n z = if P (2^n*z) then 1 else 0 := by
  induction n generalizing z with
  | zero =>
    have e : fiber P 0 0 z = if P z then {z} else ∅ := by
      ext x
      rw [mem]
      simp only [K,R,range_zero]
      by_cases h : P z <;> simp [h] <;> grind
    rw [size,e]
    split <;> simp_all
  | succ n ih =>
    have e : fiber P 0 (n+1) z = fiber P 0 n (2*z) := by
      ext x
      rw [mem,mem,visits,next]
      unfold T
      split_ifs <;> grind
    rw [size,e,pow_succ,mul_assoc]
    exact ih (2*z) (by omega)

private lemma band {n k y x : ℕ} (hl : 3^k < y) (hu : y < 2*3^k) (hit : R n x = y) :
    x ∈ Ico (2^n) (2^(n+1)) ↔ K n x = k := by
  have eq : R n x / 3^(K n x) = x / 2^n := Conjectures.Collatz.ReturnQuotient n x
  rw [hit] at eq
  have i : x ∈ Ico (2^n) (2^(n+1)) ↔ x / 2^n = 1 := by
    rw [mem_Ico,pow_succ',show x / 2^n = 1 ↔ 1 ≤ x / 2^n ∧ x / 2^n < 2 by omega,
      Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity),one_mul]
  rw [i,← eq,show y / 3^(K n x) = 1 ↔ 1 ≤ y / 3^(K n x) ∧ y / 3^(K n x) < 2 by omega,
    Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),one_mul]
  constructor
  · rintro ⟨a,b⟩
    rcases lt_trichotomy (K n x) k with e|e|e
    · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show K n x+1 ≤ k from e)
      rw [pow_succ] at h
      omega
    · exact e
    · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ K n x from e)
      rw [pow_succ] at h
      omega
  · intro h; rw [h]; exact ⟨hl.le,hu⟩

private lemma restrict {k y : ℕ} (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (hl : 3^k < y) (hu : y < 2*3^k) :
    ((Ico (2^n) (2^(n+1))).filter (fun x => P x ∧ R n x = y)).card = size P k n y := by
  unfold size
  congr 1
  ext x
  rw [mem_filter,mem]
  by_cases e : R n x = y
  · have pos (a : x ∈ Ico (2^n) (2^(n+1))) : 0 < x :=
      lt_of_lt_of_le (by positivity) (mem_Ico.mp a).1
    have := band hl hu e
    tauto
  · simp [e]

private lemma choose_convex {h : ℕ} (hp : 0 < h) (m i : ℕ) :
    2*(m-(i+1)).choose h ≤ (m-i).choose h+(m-(i+2)).choose h := by
  by_cases big : i+1 < m
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    let a := m-(i+2)
    rw [show m-i = (a+1)+1 by unfold a; omega,
        show m-(i+1) = a+1 by unfold a; omega, Nat.choose_succ_succ (a+1) j]
    have e : (a+1).choose (j+1) = a.choose j + a.choose (j+1) := Nat.choose_succ_succ a j
    have h : a.choose j ≤ (a+1).choose j := Nat.choose_le_choose j (Nat.le_succ a)
    change 2*(a+1).choose (j+1) ≤ (a+1).choose j + (a+1).choose (j+1) + a.choose (j+1)
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : m ≤ i+1),Nat.choose_eq_zero_of_lt hp]
    omega

private lemma sharp (h n y : ℕ) (hp : 0 < h) (hy : y % 3 ≠ 0) :
    3*(∑ b ∈ (Icc 1 n).filter (allowed h y), (n-b + (2*h-1)).choose h) ≤
      (n+2*h+1).choose (h+1) := by
  let m := n+2*h
  let f (i : ℕ) := (m-i).choose h
  have conv := Conjectures.Collatz.GapConvex m y hy f
    (fun _ _ e => Nat.choose_le_choose _ (Nat.sub_le_sub_left e m))
    (choose_convex hp m) (fun i hi => by
      unfold f; rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.choose_eq_zero_of_lt hp)
  have rhs : ∑ i ∈ range (m+2), f i = (m+1).choose (h+1) := by
    rw [sum_range_succ, show f (m+1) = 0 by
      unfold f; rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.choose_eq_zero_of_lt hp,add_zero]
    have e := low_sum h 0 (m+1) (by simp)
    simp only [Nat.sub_zero] at e
    rw [← e, ← sum_range_reflect (fun i => i.choose h) (m+1)]
    simp [f,add_comm]
  rw [rhs] at conv
  refine le_trans (Nat.mul_le_mul_left 3 ?_) conv
  have sub : (Icc 1 n).filter (allowed h y) ⊆ (Icc 1 m).filter (allowed 1 y) := by
    intro b hb
    obtain ⟨⟨lb,ub⟩,l,e,j⟩ := (mem_filter.mp hb).imp_left mem_Icc.mp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lb,ub.trans (Nat.le_add_right _ _)⟩,
      l,e,Or.inr (j.resolve_left hp.ne')⟩
  apply le_trans _ (sum_le_sum_of_subset sub)
  refine sum_le_sum fun b hb => ?_
  have := (mem_Icc.mp (mem_filter.mp hb).1).2
  unfold f m
  exact Nat.choose_le_choose _ (by omega)

private lemma go_back {h z b : ℕ} (e : allowed h z b) : 0 < back z b := by
  have := e.2.1
  have t : 2 ∣ 2^b*z := dvd_mul_of_dvd_left (dvd_pow_self _ e.1.ne') _
  unfold back
  omega

private lemma estimate (k : ℕ) (n y : ℕ) (hy : 0 < y) (hu : k = 0 ∨ y % 3 ≠ 0) :
    (n-radius k).choose k ≤ cost k * size (fun _ => True) k n y ∧
    cost k * size (fun _ => True) k n y ≤ (n+(2*k-1)).choose k := by
  induction k generalizing n y with
  | zero => simp [cost,zero_size _ _ _ hy]
  | succ h ih =>
    have u := hu.resolve_left (by omega)
    have bs (b : ℕ) (hb : b ∈ (Icc 1 n).filter (allowed h y)) :=
      ih (n-b) (back y b) (go_back (mem_filter.mp hb).2)
        (or_iff_not_imp_left.mpr fun e => unit (Nat.pos_of_ne_zero e) (mem_filter.mp hb).2)
    rw [tails,← sum_filter,cost_succ,mul_assoc,mul_sum (Icc 1 n |>.filter (allowed h y))
      (fun b => size (fun _ => True) h (n-b) (back y b)) (cost h), radius_succ]
    constructor
    · have L := (sandwich (rank_bound h y u) (f := fun t => (t-radius h).choose h)
        (fun _ _ e => Nat.choose_le_choose _ (Nat.sub_le_sub_right e _)) n).1
      rw [low_sum _ _ _ (by intro e; subst h; rfl),show n-margin h-radius h =
        n-(radius h+margin h) by omega] at L
      exact L.trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (bs b hb).1))
    · apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (bs b hb).2))
      by_cases z : h = 0
      · subst h
        have j := (rank_bound 0 y u n).2
        simpa [Nat.choose_one_right,margin] using j
      · rw [show width h = 3 by simp [width,z],show n+(2*(h+1)-1) = n+2*h+1 by omega]
        exact sharp h n y (by omega) u

end Backward

open Backward

private theorem uniformBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → Nat.choose (n + 2 - 3 * k) k ≤ q k * N n y ∧ q k * N n y ≤ Nat.choose (n + 2 * k - 1) k)) := by
  intro t l i c q n k y hk lo hi hy
  have m := estimate k n y (by omega) (.inr hy)
  have e := restrict (fun _ => True) n lo hi
  simp only [true_and] at e
  rw [← e,cost,ite_eq_right hk.ne',radius,
    show n-(3*k-2) = n+2-3*k by omega,show n+(2*k-1) = n+2*k-1 by omega] at m
  exact m

namespace RelativeBounds

/-- The endpoint slope controls the loss under any left translation. -/
private lemma translate (a b k : ℕ) (h : 0 < k) (hab : a ≤ b) :
    b * b.choose k ≤ b * a.choose k + (b-a)*k*b.choose k := by
  obtain _|k := k
  · omega
  obtain _|m := b
  · simp
  have step (i : ℕ) (ha : a ≤ i) (hi : i ≤ m+1) :
      i.choose (k+1) ≤ a.choose (k+1) + (i-a) * m.choose k := by
    induction i, ha using Nat.le_induction with
    | base => simp
    | succ i ha ih =>
      have t := Nat.choose_le_choose k (show i ≤ m by omega)
      have ih' := ih (by omega)
      rw [Nat.choose_succ_succ',show i+1-a = i-a+1 by omega,add_mul,one_mul]
      omega
  calc
    _ ≤ (m+1)*(a.choose (k+1) + (m+1-a) * m.choose k) :=
      Nat.mul_le_mul_left _ (step _ hab le_rfl)
    _ = (m+1)*a.choose (k+1) + (m+1-a) * ((m+1)*m.choose k) := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

private lemma compare (n k X : ℕ) (hk : 0 < k) (hn : 6*k^2 ≤ n)
    (h : (n+2-3*k).choose k ≤ X ∧ X ≤ (n+2*k-1).choose k) :
    n * X ≤ (n+3*k^2) * n.choose k ∧ n * n.choose k ≤ n * X + 3*k^2*n.choose k := by
  set b := n+2*k-1 with hb
  have hnb : n ≤ b := by omega
  have t := translate n b k hk hnb
  have l := Nat.choose_le_choose k hnb
  have u : n * b.choose k ≤ n * n.choose k + 2*k^2*b.choose k := by
    have sm := Nat.mul_le_mul_right (b.choose k) (Nat.mul_le_mul_right k (show b-n ≤ 2*k by omega))
    nlinarith only [t, sm, Nat.mul_le_mul_right (b-n) l,
      congrArg (fun j => j * b.choose k) (Nat.sub_add_cancel hnb),
      congrArg (fun j => j * n.choose k) (Nat.sub_add_cancel hnb)]
  have m : 2 * b.choose k ≤ 3 * n.choose k := by
    apply le_of_mul_le_mul_left _ (show 0 < n by nlinarith)
    have sm := Nat.mul_le_mul_right (b.choose k) hn
    nlinarith only [u,sm]
  refine ⟨?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_left n h.2, u, Nat.mul_le_mul_left (k^2) m]
  · have j := translate (n+2-3*k) n k hk (by omega)
    have sm := Nat.mul_le_mul_right (n.choose k)
      (Nat.mul_le_mul_right k (show n-(n+2-3*k) ≤ 3*k by omega))
    nlinarith only [j,sm,Nat.mul_le_mul_left n h.1]

end RelativeBounds

theorem Conjectures.Collatz.GapRelative : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → 6 * k ^ 2 ≤ n → n * (q k * N n y) ≤ (n + 3 * k ^ 2) * Nat.choose n k ∧ n * Nat.choose n k ≤ n * (q k * N n y) + 3 * k ^ 2 * Nat.choose n k)) := by
  intro T Tn I N q n k y hk lo hi hy hn
  exact RelativeBounds.compare n k (q k * N n y) hk hn
    (uniformBound n k y hk lo hi hy)
