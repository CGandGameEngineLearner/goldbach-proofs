import Mathlib
import Conjectures.Collatz.GapRank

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

private lemma high_sum (h a n : ℕ) :
    ∑ i ∈ range n, (i+a).choose h ≤ (n+a).choose (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show n+1+a = n+a+1 by omega, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add_left ih _

private def radius (h : ℕ) := 3*h-2
private def cost (h : ℕ) := if h = 0 then 1 else 2*3^(h-1)
private lemma radius_succ (h : ℕ) : radius (h+1) = radius h + margin h := by
  unfold radius margin; split <;> omega
private lemma cost_succ (h : ℕ) : cost (h+1) = width h * cost h := by
  cases h with
  | zero => rfl
  | succ k => simp [cost,width,pow_succ]; ring

private noncomputable def ways (k n y : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
    (fun h g m w => ∑ b ∈ Icc 1 m, if allowed h w b then g (m-b) (back w b) else 0) k n y

private lemma step (h n y : ℕ) :
    cost (h+1)*ways (h+1) n y = width h * ∑ b ∈ (Icc 1 n).filter (allowed h y),
      cost h*ways h (n-b) (back y b) := by
  rw [cost_succ, mul_assoc, ← mul_sum,sum_filter]
  rfl

private lemma boxes (k : ℕ) (n y : ℕ) (hy : k = 0 ∨ y % 3 ≠ 0) :
    (n-radius k).choose k ≤ cost k * ways k n y ∧
      cost k * ways k n y ≤ (n+radius k).choose k := by
  induction k generalizing n y with
  | zero => simp [cost,ways]
  | succ h ih =>
    have u := hy.resolve_left (by omega)
    have bs (b : ℕ) (hb : b ∈ (Icc 1 n).filter (allowed h y)) :=
      ih (n-b) (back y b) (or_iff_not_imp_left.mpr fun e => unit (Nat.pos_of_ne_zero e)
        (mem_filter.mp hb).2)
    rw [step,radius_succ]
    constructor
    · have L := (sandwich (rank_bound h y u) (f := fun t => (t-radius h).choose h)
        (fun _ _ e => Nat.choose_le_choose _ (Nat.sub_le_sub_right e _)) n).1
      rw [low_sum _ _ _ (by intro e; subst h; rfl), show n-margin h-radius h =
        n-(radius h+margin h) by omega] at L
      exact L.trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (bs b hb).1))
    · have U := (sandwich (rank_bound h y u) (f := fun t => (t+radius h).choose h)
        (fun _ _ e => Nat.choose_le_choose _ (Nat.add_le_add_right e _)) n).2
      have e := U.trans (high_sum h (radius h) _)
      rw [show n+margin h+radius h = n+(radius h+margin h) by omega] at e
      exact le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun b hb => (bs b hb).2)) e

end GapCount

open GapCount

theorem Conjectures.Collatz.GapBoxes : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let D : ℕ → ℕ → ℕ := fun z b => (2 ^ b * z - 1) / 3; let G : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if A h w b then g (m - b) (D w b) else 0)) k n z; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k n y : ℕ, 0 < k → y % 3 ≠ 0 → Nat.choose (n + 2 - 3 * k) k ≤ q k * G k n y ∧ q k * G k n y ≤ Nat.choose (n + 3 * k - 2) k)) := by
  intro A D G q k n y hk hy
  have h := boxes k n y (Or.inr hy)
  rw [cost,ite_eq_right hk.ne',radius,show n-(3*k-2) = n+2-3*k by omega,
    show n+(3*k-2) = n+3*k-2 by omega] at h
  exact h
