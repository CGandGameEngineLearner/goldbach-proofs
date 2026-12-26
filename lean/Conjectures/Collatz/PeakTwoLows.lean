import Mathlib

namespace PeakTwoLowsProof
open Finset

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
private def W (t x : ℕ) := ((range t).filter (fun i => X i x % 2 = 1)).card

private theorem xzero (x : ℕ) : X 0 x = x := rfl
private theorem step (i x : ℕ) : X (i+1) x = T (X i x) := rfl
private theorem wzero (x : ℕ) : W 0 x = 0 := by simp [W]
private theorem wstep (i x : ℕ) :
    W (i+1) x = W i x + if X i x % 2 = 1 then 1 else 0 := by
  unfold W
  rw [range_add_one, filter_insert]
  split <;> simp [mem_filter]
private theorem teven (x : ℕ) (he : x % 2 = 0) : 2*T x = x := by
  unfold T
  rw [ite_eq_left he]
  omega
private theorem todd (x : ℕ) (ho : x % 2 = 1) : 2*T x = 3*x+1 := by
  unfold T
  rw [ite_eq_right (by omega : ¬ x % 2 = 0)]
  omega
private theorem xadd (a b x : ℕ) : X (a+b) x = X b (X a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, step, ih, step]

private theorem wadd (a b x : ℕ) : W (a+b) x = W a x + W b (X a x) := by
  induction b with
  | zero => simp [wzero]
  | succ b ih =>
    rw [← Nat.add_assoc, wstep, ih, xadd, wstep, Nat.add_assoc]

private theorem wpos (a x : ℕ) (ha : 0 < a) (hx : x % 2 = 1) : 0 < W a x :=
  card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr ha,hx⟩⟩

-- A repeated interior point would force an earlier return to m.
private theorem distinct (m A : ℕ) (hc : X A m = m)
    (hi : ∀ i : ℕ, 0 < i → i < A → m < X i m)
    (i j : ℕ) (hij : i < j) (hj : j < A) : X i m ≠ X j m := by
  intro h
  have hr := hi (i + (A-j)) (by omega) (by omega)
  rw [xadd, h, ← xadd, show j+(A-j) = A by omega, hc] at hr
  exact lt_irrefl _ hr

private theorem nonthree (x : ℕ) (hx : x % 2 = 1) (i : ℕ) (hi : 0 < i) :
    X i x % 3 ≠ 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [step]
    by_cases e : X i x % 2 = 0
    · have ip : 0 < i := by
        by_contra! iz
        rw [show i = 0 by omega, xzero] at e
        omega
      have := teven _ e
      specialize ih ip
      omega
    · have := todd (X i x) (by omega)
      omega

private def Arc (t x : ℕ) : Prop :=
  0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧
  x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧
  (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x)

private theorem arcs (m A : ℕ) (hm : 1 < m) (ha : 0 < A) (hc : X A m = m)
    (hi : ∀ i : ℕ, 0 < i → i < A → m < X i m) :
    m % 2 = 1 ∧ ∃ j : ℕ, 0 < j ∧ j < A ∧
      (∀ i : ℕ, 0 < i → i < A → i ≠ j → X j m < X i m) ∧
      Arc j m ∧ Arc (A - j) (X j m) ∧
      ((W j m < W A m ∧ W A m ≤ 2 * W j m) ∨
       (W (A-j) (X j m) < W A m ∧ W A m ≤ 2 * W (A-j) (X j m))) := by
  have first : X 1 m = T m := rfl
  have ha2 : 1 < A := by
    by_contra! h
    rw [show A = 1 by omega, first] at hc
    unfold T at hc
    split at hc <;> omega
  have hm1 := hi 1 (by decide) ha2
  rw [first] at hm1
  have ho : m % 2 = 1 := by
    by_contra he
    have := teven m (by omega)
    omega
  have ne : (Ico 1 A).Nonempty := ⟨1,mem_Ico.mpr ⟨le_rfl,ha2⟩⟩
  obtain ⟨j,hj,least⟩ := exists_min_image (Ico 1 A) (fun i => X i m) ne
  obtain ⟨hj0,hjA⟩ := mem_Ico.mp hj
  have hmin := hi j hj0 hjA
  have unique : ∀ i : ℕ, 0 < i → i < A → i ≠ j → X j m < X i m := by
    intro i ip ia ij
    refine lt_of_le_of_ne (least i (mem_Ico.mpr ⟨ip,ia⟩)) ?_
    rcases lt_or_gt_of_ne ij with he|he
    · exact (distinct m A hc hi i j he hjA).symm
    · exact distinct m A hc hi j i he ia
  have bound : 2 * X j m ≤ 3*m+1 := by
    have h : X j m ≤ X 1 m := least _ (mem_Ico.mpr ⟨le_rfl,ha2⟩)
    rw [first] at h
    have := todd m ho
    omega
  have hn : X j m % 2 = 1 := by
    have hl : m ≤ X (j+1) m := by
      by_cases e : j+1=A
      · rw [e,hc]
      exact (hi _ (by omega : 0 < j+1) (by omega)).le
    rw [step] at hl
    by_contra he
    have := teven (X j m) (by omega)
    omega
  have h3 := nonthree m ho A ha
  rw [hc] at h3
  have hn3 := nonthree m ho j hj0
  have eq : j+(A-j) = A := by omega
  have ret : X (A-j) (X j m) = m := by rw [← xadd,eq,hc]
  refine ⟨ho,j,hj0,hjA,unique,?_,?_,?_⟩
  · unfold Arc
    rw [max_eq_right hmin.le, min_eq_left hmin.le]
    exact ⟨hj0,hm,hm.trans hmin,hmin.ne,ho,hn,h3,hn3,bound,
      fun i ip il => unique i ip (by omega) (by omega)⟩
  · unfold Arc
    rw [ret, max_eq_left hmin.le, min_eq_right hmin.le]
    refine ⟨by omega,hm.trans hmin,hm,hmin.ne',hn,ho,hn3,h3,bound,?_⟩
    intro i ip il
    rw [← xadd]
    exact unique _ (by omega) (by omega) (by omega)
  · have count := wadd j (A-j) m
    rw [eq] at count
    have p := wpos j m hj0 ho
    have q := wpos (A-j) (X j m) (by omega) hn
    omega
-- Each odd input increases the local multiplier strictly above 3,
-- but by no more than 1/m. Even inputs contribute exactly 1.
private theorem ratio (m A : ℕ) (hm : 1 < m) (ha : 0 < A) (hc : X A m = m)
    (hi : ∀ i : ℕ, 0 < i → i < A → m < X i m) (ho : m % 2 = 1) :
    0 < W A m ∧ 3 ^ W A m < 2 ^ A ∧ 2 ^ A * m ^ W A m ≤ (3*m+1)^W A m := by
  have hw : 0 < W A m := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr ha, ho⟩⟩
  have bound (k : ℕ) (hk : k ≤ A) :
      3 ^ W k m * m ≤ 2 ^ k * X k m ∧
      (0 < W k m → 3 ^ W k m * m < 2 ^ k * X k m) ∧
      2 ^ k * X k m * m ^ W k m ≤ (3*m + 1) ^ W k m * m := by
    induction k with
    | zero => simp [wzero, xzero]
    | succ k ih =>
      obtain ⟨hle, hlt, hup⟩ := ih (by omega)
      rw [wstep, step, pow_succ 2, mul_assoc (2^k) 2]
      by_cases h : X k m % 2 = 1
      · rw [ite_eq_left h, todd _ h, pow_succ 3, pow_succ m, pow_succ (3*m+1)]
        have hstrict : 3 ^ W k m * 3 * m < 2 ^ k * (3 * X k m + 1) := by
          have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
          linarith only [hle, hp]
        refine ⟨hstrict.le, fun _ => hstrict, ?_⟩
        have hmin : m ≤ X k m := by
          by_cases hz : k = 0
          · rw [hz, xzero]
          exact (hi k (by omega) (by omega)).le
        have hlocal : (3 * X k m + 1) * m ≤ X k m * (3*m+1) := by
          linarith only [hmin]
        calc
          _ = (2^k * m^W k m) * ((3 * X k m + 1) * m) := by ring
          _ ≤ (2^k * m^W k m) * (X k m * (3*m+1)) := Nat.mul_le_mul_left _ hlocal
          _ = (2^k * X k m * m^W k m) * (3*m+1) := by ring
          _ ≤ ((3*m+1)^W k m * m) * (3*m+1) := Nat.mul_le_mul_right _ hup
          _ = _ := by ring
      · rw [ite_eq_right h, Nat.add_zero, teven _ (by omega)]
        exact ⟨hle, hlt, hup⟩
  obtain ⟨_, hl, hu⟩ := bound A le_rfl
  rw [hc] at hl hu
  rw [mul_right_comm (2^A) m] at hu
  exact ⟨hw, lt_of_mul_lt_mul_right (hl hw) (Nat.zero_le _),
    Nat.le_of_mul_le_mul_right hu (by omega)⟩

end PeakTwoLowsProof

open PeakTwoLowsProof in
theorem Conjectures.Collatz.PeakTwoLows : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ m A : ℕ, 1 < m → 0 < A → X A m = m → (∀ i : ℕ, 0 < i → i < A → m < X i m) → ∃ j : ℕ, 0 < j ∧ j < A ∧ (∀ i : ℕ, 0 < i → i < A → i ≠ j → X j m < X i m) ∧ G j m ∧ G (A - j) (X j m) ∧ R m A (W A m) ∧ ((W j m < W A m ∧ W A m ≤ 2 * W j m) ∨ (W (A - j) (X j m) < W A m ∧ W A m ≤ 2 * W (A - j) (X j m))))) := by
  dsimp only
  intro m A hm ha hc hi
  obtain ⟨ho,j,hj,hjA,unique,left,right,counts⟩ := arcs m A hm ha hc hi
  exact ⟨j,hj,hjA,unique,left,right,ratio m A hm ha hc hi ho,counts⟩
