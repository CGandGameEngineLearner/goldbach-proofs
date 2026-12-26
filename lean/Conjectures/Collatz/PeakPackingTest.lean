import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/- SPDX-License-Identifier: Apache-2.0
Adaptations from Goldbach proofs, public Collatz modules at
f3d23c29717bf7d4a720c94827dd1946ee98319f.
The imports and namespaces are local to this proof. -/
-- PeakArc.lean, SHA-256 a77385169f5aa061968843546e192892b9b3ab12105d265e3a88388a386937fe

private def colT (x : ℕ) : ℕ := if x  %  2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colO (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => colTn i x  %  2 = 1)
private def colW (t x : ℕ) : ℕ := (colO t x).card

private lemma peak_arc_aux (x : ℕ) (hx : 1 ≤ x) :
    ∀ t : ℕ, 2 ^ t * colTn t x ≤ 3 ^ (colW t x) * (x + 2 ^ t - 1) ∧
      3 ^ (colW t x) * x ≤ 2 ^ t * colTn t x ∧
      (0 < colW t x → 3 ^ (colW t x) * x < 2 ^ t * colTn t x)
  | 0 => by
    have h0 : colO 0 x = ∅ := by simp [colO]
    simp [colW, h0, colTn]
  | t + 1 => by
    obtain ⟨hup, hlo, hstr⟩ := peak_arc_aux x hx t
    have hnotmem : t ∉ colO t x := by simp [colO]
    have hOsucc : colO (t + 1) x = if colTn t x  %  2 = 1 then insert t (colO t x) else colO t x := by
      unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
    have h2pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h3pos : 1 ≤ 3 ^ colW t x := Nat.one_le_pow _ _ (by decide)
    change 2 ^ (t + 1) * colT (colTn t x) ≤ 3 ^ colW (t + 1) x * (x + 2 ^ (t + 1) - 1) ∧
      3 ^ colW (t + 1) x * x ≤ 2 ^ (t + 1) * colT (colTn t x) ∧
      (0 < colW (t + 1) x → 3 ^ colW (t + 1) x * x < 2 ^ (t + 1) * colT (colTn t x))
    unfold colT
    by_cases hev : colTn t x  %  2 = 0
    · have hodd : ¬ (colTn t x  %  2 = 1) := by omega
      have hW : colW (t + 1) x = colW t x := by unfold colW; rw [hOsucc, if_neg hodd]
      rw [hW, if_pos hev]
      have hstep : 2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * colTn t x := by
        have h2 : 2 * (colTn t x / 2) = colTn t x := by omega
        calc
          2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * (2 * (colTn t x / 2)) := by ring
          _ = 2 ^ t * colTn t x := by rw [h2]
      rw [hstep]
      refine ⟨hup.trans (Nat.mul_le_mul_left _ (by
        have : 2 ^ t ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
        omega)), hlo, hstr⟩
    · have hodd : colTn t x  %  2 = 1 := by omega
      have hW : colW (t + 1) x = colW t x + 1 := by
        unfold colW; rw [hOsucc, if_pos hodd, Finset.card_insert_of_notMem hnotmem]
      rw [hW, if_neg hev]
      have hstep : 2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 3 * (2 ^ t * colTn t x) + 2 ^ t := by
        have h2 : 2 * ((3 * colTn t x + 1) / 2) = 3 * colTn t x + 1 := by omega
        calc
          2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 2 ^ t * (2 * ((3 * colTn t x + 1) / 2)) := by ring
          _ = 2 ^ t * (3 * colTn t x + 1) := by rw [h2]
          _ = 3 * (2 ^ t * colTn t x) + 2 ^ t := by ring
      rw [hstep]
      have hup1 : 3 * (2 ^ t * colTn t x) + 2 ^ t ≤ 3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by
        have h1 : 3 * (2 ^ t * colTn t x) ≤ 3 * (3 ^ colW t x * (x + 2 ^ t - 1)) :=
          Nat.mul_le_mul_left 3 hup
        have h2 : 2 ^ t ≤ 3 ^ (colW t x + 1) * 2 ^ t := by
          have : 1 ≤ 3 ^ (colW t x + 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.le_mul_of_pos_left (2 ^ t) (by omega)
        have h3 : 3 * (3 ^ colW t x * (x + 2 ^ t - 1)) + 3 ^ (colW t x + 1) * 2 ^ t =
            3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by
          have ha : x + 2 ^ t - 1 + 2 ^ t = x + 2 ^ (t + 1) - 1 := by
            have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
            omega
          calc
            3 * (3 ^ colW t x * (x + 2 ^ t - 1)) + 3 ^ (colW t x + 1) * 2 ^ t
                = 3 ^ (colW t x + 1) * ((x + 2 ^ t - 1) + 2 ^ t) := by ring
            _ = 3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by rw [ha]
        omega
      have hstr1 : 3 ^ (colW t x + 1) * x < 3 * (2 ^ t * colTn t x) + 2 ^ t := by
        have h1 : 3 ^ (colW t x + 1) * x = 3 * (3 ^ colW t x * x) := by ring
        rw [h1]
        have h2 : 3 * (3 ^ colW t x * x) ≤ 3 * (2 ^ t * colTn t x) := Nat.mul_le_mul_left 3 hlo
        omega
      exact ⟨hup1, hstr1.le, fun _ => hstr1⟩

theorem PeakSuite.PeakArc : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x  %  2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x  %  2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∀ x t : ℕ, x ≥ 1 → 2 ^ t * Tn t x ≤ 3 ^ (W t x) * (x + 2 ^ t - 1) ∧ (0 < W t x → 3 ^ (W t x) * x < 2 ^ t * Tn t x))) := by
  dsimp only
  intro x t hx
  obtain ⟨h1, _, h3⟩ := peak_arc_aux x hx t
  exact ⟨h1, h3⟩

-- PeakTail.lean, SHA-256 15bdbb2b2c9c2011399d70e0fbbf749e54ae57da4604959a72fee85d80656094

open Finset

namespace Itinerary

/-- A length-n residue word in an affine process with unit slopes
determines the initial state modulo the nth power of the base.
The transition rules may change with time. -/
theorem recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a i r))
    (step : ∀ i x, d * U (i+1) x =
      a i (U i x  %  d) * U i x + b i (U i x  %  d))
    {n x y : ℕ} (word : ∀ i < n, U i x  %  d = U i y  %  d) :
    U 0 x ≡ U 0 y [MOD d^n] := by
  suffices aux : ∀ k i : ℕ, i+k ≤ n → U i x ≡ U i y [MOD d^k] from
    aux n 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro i hi
    have h := (ih (i+1) (by omega)).mul_left' d
    rw [step,step,word i (by omega),← pow_succ'] at h
    exact Nat.ModEq.cancel_left_of_coprime ((unit _ _).pow_left _)
      (Nat.ModEq.add_right_cancel' _ h)

def code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x  %  2 = 1)

theorem binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x  %  2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : code U n x = code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z  %  2 = 0 then 1 else 3) * U i z + U i z  %  2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x  %  2 = U i y  %  2 := by
    have e : i ∈ code U n x ↔ i ∈ code U n y := by rw [eq]
    simp only [code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h

end Itinerary

open Real

/-- Bernoulli generating function bound for any injective binary encoding. -/
private lemma binaryMoment {s : Finset ℕ} (t : ℕ) (f : ℕ → Finset ℕ)
    (inside : ∀ x ∈ s, f x ⊆ range t) (inj : Set.InjOn f s)
    (b : ℝ) (hb : 0 ≤ b) : (∑ x ∈ s, b^(f x).card) ≤ (1+b)^t := by
  calc
    _ = ∑ v ∈ s.image f, b^v.card :=
      (sum_image (f := fun v => b^v.card) inj).symm
    _ ≤ ∑ v ∈ (range t).powerset, b^v.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hb _)
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_powerset.mpr (inside x hx)
    _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ => b) (range t)).symm

private lemma radicalRate :
    1 < (1 + √3) / √2 ∧ ((1 + √3) / √2)^20 < (2:ℝ)^19 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : √3 ≤ 17321 / 10000 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),a]
    norm_num
  constructor
  · rw [one_lt_div (by positivity)]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sqrt_nonneg 3])
  · have e : ((1+√3)/√2)^2 = 2+√3 := by
      rw [div_pow,b]
      nlinarith
    rw [show 20 = 2*10 from rfl, pow_mul, e]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (add_le_add_right hc 2) 10)
    norm_num

private lemma comparePowers (t w : ℕ) (h : 2^t < 4 * 3^w) : (√2)^t ≤ 2 * (√3)^w := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
    pow_right_comm (√3),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num
  exact_mod_cast h.le

theorem PeakSuite.PeakTail : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x  %  2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x  %  2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ t : ℕ, (((Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (W t x))).card : ℝ) ≤ 4 * r ^ t)) := by
  intro T U O W
  refine ⟨(1 + √3) / √2,radicalRate.1,radicalRate.2,?_⟩
  intro t
  let S := (Icc 1 (2^t)).filter (fun x : ℕ => 2^t < 4*3^(W t x))
  have inj : Set.InjOn (O t) S := by
    intro x hx y hy he
    have h := Itinerary.binary U (fun _ => rfl) (fun _ _ => rfl) t (x := x) (y := y) he
    have a := mem_Icc.mp (mem_filter.mp hx).1
    have b := mem_Icc.mp (mem_filter.mp hy).1
    apply h.eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  have moment := binaryMoment t (O t) (fun _ _ => filter_subset _ _) inj (√3) (by positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change S.card * (√2)^t ≤ _
  calc
    _ = ∑ _x ∈ S, (√2)^t := by simp
    _ ≤ ∑ x ∈ S, 2 * (√3)^(O t x).card :=
      sum_le_sum fun x hx => comparePowers _ _ (mem_filter.mp hx).2
    _ = 2 * ∑ x ∈ S, (√3)^(O t x).card := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul (by norm_num) moment (by positivity) (by positivity)

-- PeakTwoLows.lean, SHA-256 d485c86a7b49e8693ef1cc4b950eca5187832aee19282eb0ad5803899aa94852

namespace PeakTwoLowsProof
open Finset

private def T (x : ℕ) := if x  %  2 = 0 then x / 2 else (3*x+1)/2
private def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
private def W (t x : ℕ) := ((range t).filter (fun i => X i x  %  2 = 1)).card

private theorem xzero (x : ℕ) : X 0 x = x := rfl
private theorem step (i x : ℕ) : X (i+1) x = T (X i x) := rfl
private theorem wzero (x : ℕ) : W 0 x = 0 := by simp [W]
private theorem wstep (i x : ℕ) :
    W (i+1) x = W i x + if X i x  %  2 = 1 then 1 else 0 := by
  unfold W
  rw [range_add_one, filter_insert]
  split <;> simp [mem_filter]
private theorem teven (x : ℕ) (he : x  %  2 = 0) : 2*T x = x := by
  unfold T
  rw [ite_eq_left he]
  omega
private theorem todd (x : ℕ) (ho : x  %  2 = 1) : 2*T x = 3*x+1 := by
  unfold T
  rw [ite_eq_right (by omega : ¬ x  %  2 = 0)]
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

private theorem wpos (a x : ℕ) (ha : 0 < a) (hx : x  %  2 = 1) : 0 < W a x :=
  card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr ha,hx⟩⟩

-- A repeated interior point would force an earlier return to m.
private theorem distinct (m A : ℕ) (hc : X A m = m)
    (hi : ∀ i : ℕ, 0 < i → i < A → m < X i m)
    (i j : ℕ) (hij : i < j) (hj : j < A) : X i m ≠ X j m := by
  intro h
  have hr := hi (i + (A-j)) (by omega) (by omega)
  rw [xadd, h, ← xadd, show j+(A-j) = A by omega, hc] at hr
  exact lt_irrefl _ hr

private theorem nonthree (x : ℕ) (hx : x  %  2 = 1) (i : ℕ) (hi : 0 < i) :
    X i x  %  3 ≠ 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [step]
    by_cases e : X i x  %  2 = 0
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
  0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x  %  2 = 1 ∧ X t x  %  2 = 1 ∧
  x  %  3 ≠ 0 ∧ X t x  %  3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧
  (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x)

private theorem arcs (m A : ℕ) (hm : 1 < m) (ha : 0 < A) (hc : X A m = m)
    (hi : ∀ i : ℕ, 0 < i → i < A → m < X i m) :
    m  %  2 = 1 ∧ ∃ j : ℕ, 0 < j ∧ j < A ∧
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
  have ho : m  %  2 = 1 := by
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
  have hn : X j m  %  2 = 1 := by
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
    (hi : ∀ i : ℕ, 0 < i → i < A → m < X i m) (ho : m  %  2 = 1) :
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
      by_cases h : X k m  %  2 = 1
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
theorem PeakSuite.PeakTwoLows : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x  %  2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x  %  2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x  %  2 = 1 ∧ X t x  %  2 = 1 ∧ x  %  3 ≠ 0 ∧ X t x  %  3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ m A : ℕ, 1 < m → 0 < A → X A m = m → (∀ i : ℕ, 0 < i → i < A → m < X i m) → ∃ j : ℕ, 0 < j ∧ j < A ∧ (∀ i : ℕ, 0 < i → i < A → i ≠ j → X j m < X i m) ∧ G j m ∧ G (A - j) (X j m) ∧ R m A (W A m) ∧ ((W j m < W A m ∧ W A m ≤ 2 * W j m) ∨ (W (A - j) (X j m) < W A m ∧ W A m ≤ 2 * W (A - j) (X j m))))) := by
  dsimp only
  intro m A hm ha hc hi
  obtain ⟨ho,j,hj,hjA,unique,left,right,counts⟩ := arcs m A hm ha hc hi
  exact ⟨j,hj,hjA,unique,left,right,ratio m A hm ha hc hi ho,counts⟩

-- PeakGuardBridge.lean, SHA-256 7b7f30f7d69fff19b76d7d76715bda9c51060f9a9a18837800bf409eed4693ce

/- Use the PeakPoints dyadic decomposition on indices of a simple path.
   Points whose next h steps do not fit in the path cost at most h.
   See the PeakTwoLows and PeakSmallPower arguments and the peak guide. -/
namespace OpenPath
open Finset Function

def T (x : ℕ) := if x  %  2 = 0 then x/2 else (3*x+1)/2
def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
def W (t x : ℕ) := ((range t).filter fun i => X i x  %  2 = 1).card
def P (t x : ℕ) := (range (t+1)).sup fun i => X i x
def Simple (t x : ℕ) := Set.InjOn (fun i => X i x) (Set.Iic t)
def visits (t x h : ℕ) := (range (t+1)).filter fun i => X i x ≤ 2^h
def bad (h : ℕ) := (Finset.Icc 1 (2^h)).filter (fun x => 2^h < 4*3^W h x)

@[simp] lemma zero (x : ℕ) : X 0 x = x := rfl
lemma succ (i x : ℕ) : X (i+1) x = T (X i x) := rfl
lemma it (i x : ℕ) : X i x = T^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [succ,ih,iterate_succ_apply']

lemma add (i j x : ℕ) : X (i+j) x = X j (X i x) := by
  simp only [it,← iterate_add_apply,add_comm i]

lemma pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < X i x := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [succ,T]; split <;> omega

lemma shrink {h y : ℕ} (hy : 0 < y) (hb : y ≤ 2^(h+1))
    (hg : 4*3^W (h+1) y ≤ 2^(h+1)) : X (h+1) y ≤ 2^h := by
  have hp : 2^(h+1) * X (h+1) y ≤ 3^W (h+1) y * (y+2^(h+1)-1) :=
    (PeakSuite.PeakArc y (h+1) hy).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(h+1) by positivity)
  calc
    _ ≤ _ := hp
    _ ≤ 3^W (h+1) y * (4*2^h) := Nat.mul_le_mul_left _ (by rw [pow_succ] at hb ⊢;omega)
    _ = 4*3^W (h+1) y*2^h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hg

lemma stepCount {t x : ℕ} (hx : 0 < x) (hs : Simple t x) (h : ℕ) :
    (visits t x (h+1)).card ≤ (bad (h+1)).card + (h+1) + (visits t x h).card := by
  let S := visits t x (h+1)
  let b := fun i => 2^(h+1) < 4*3^W (h+1) (X i x)
  let G := S.filter fun i => ¬b i
  let e := fun i : ℕ => t < i+(h+1)
  have info (i : ℕ) (hi : i ∈ S) : i ≤ t ∧ X i x ≤ 2^(h+1) := by
    simpa only [S,visits,mem_filter,mem_range,Nat.lt_succ_iff] using hi
  have hb : (S.filter b).card ≤ (bad (h+1)).card := by
    apply card_le_card_of_injOn (fun i => X i x)
    · intro i hi
      obtain ⟨hi',hb'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos hx _,(info i hi').2⟩,hb'⟩
    · exact Set.InjOn.mono (fun i hi => (info i (mem_filter.mp hi).1).1) hs
  have he : (G.filter e).card ≤ h+1 := by
    apply le_trans _ (card_range (h+1)).le
    apply card_le_card_of_injOn (fun i => t-i)
    · intro i hi
      apply mem_range.mpr
      have : t < i+(h+1) := (mem_filter.mp hi).2
      dsimp only; omega
    · intro i hi j hj eq
      have h1 := (info i (mem_filter.mp (mem_filter.mp hi).1).1).1
      have h2 := (info j (mem_filter.mp (mem_filter.mp hj).1).1).1
      dsimp only at eq; omega
  have hg : (G.filter fun i => ¬ e i).card ≤ (visits t x h).card := by
    apply card_le_card_of_injOn (fun i => i+(h+1))
    · intro i hi
      obtain ⟨hi',he'⟩ := mem_filter.mp hi
      obtain ⟨hS,hb'⟩ := mem_filter.mp hi'
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt he')),?_⟩
      rw [add]
      exact shrink (pos hx _) (info i hS).2 (le_of_not_gt hb')
    · intro i _ j _ hij; exact Nat.add_right_cancel hij
  have h1 : (S.filter b).card + G.card = S.card := card_filter_add_card_filter_not b
  have h2 := card_filter_add_card_filter_not (s:=G) e
  change S.card ≤ _
  omega

lemma dyadic :
    ∃ r c : ℝ, 1 < r ∧ r^20 < 2^19 ∧ 0 < c ∧
      ∀ t x, 0 < x → Simple t x → ∀ h, ((visits t x h).card:ℝ) ≤ c * r^h := by
  obtain ⟨r,hr,hq,ht⟩ : ∃ r : ℝ, 1 < r ∧ r^20 < 2^19 ∧
      ∀ h, ((bad h).card:ℝ) ≤ 4*r^h := PeakSuite.PeakTail
  have hr' : 0 < r := by linarith
  have hd : 0 < r-1 := by linarith
  let A := 4+1/(r-1)
  have hA : 1 ≤ A := by unfold A; linarith [show 0 < 1/(r-1) by positivity]
  let c := A*r/(r-1)
  have hc : 1 ≤ c := by
    unfold c
    rw [le_div_iff₀ hd]
    nlinarith
  have heq : A*r+c = c*r := by unfold c; field_simp; ring
  have hh (h : ℕ) : (h:ℝ) ≤ 1/(r-1)*r^h := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hd]
    linarith [one_add_mul_sub_le_pow (show -1 ≤ r by linarith) h]
  refine ⟨r,c,hr,hq,by linarith,?_⟩
  intro t x hx hs h
  induction h with
  | zero =>
    have h : (visits t x 0).card ≤ 1 := by
      apply le_trans _ (card_singleton (1:ℕ)).le
      apply card_le_card_of_injOn (fun i => X i x)
      · intro i hi
        have ha := (mem_filter.mp hi).2
        rw [pow_zero] at ha
        exact mem_singleton.mpr (le_antisymm ha (pos hx i))
      · exact Set.InjOn.mono (fun i hi =>
          Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)) hs
    rw [pow_zero,mul_one]
    exact (show ((visits t x 0).card:ℝ) ≤ 1 by exact_mod_cast h).trans hc
  | succ h ih =>
    have hu : ((visits t x (h+1)).card:ℝ) ≤ (bad (h+1)).card + ((h+1:ℕ):ℝ) +
        (visits t x h).card := by exact_mod_cast stepCount hx hs h
    calc
      _ ≤ _ := hu
      _ ≤ (4*r^(h+1)+1/(r-1)*r^(h+1)) + c*r^h :=
        by linarith only [ht (h+1),hh (h+1),ih]
      _ = (A*r+c)*r^h := by unfold A; ring
      _ = _ := by rw [heq,pow_succ'];ring

lemma peakLe {t x : ℕ} (j : ℕ) (hj : j ≤ t) : X j x ≤ P t x :=
  le_sup (f:=fun i => X i x) (mem_range.mpr (Nat.lt_succ_of_le hj))

lemma lengths {t x : ℕ} (hx : 0 < x) (hs : Simple t x) : t+1 ≤ P t x := by
  rw [←card_range (t+1)]
  apply le_trans _ (show (Icc 1 (P t x)).card ≤ P t x by simp)
  apply card_le_card_of_injOn (fun i => X i x)
  · intro i hi
    exact mem_Icc.mpr ⟨pos hx i, peakLe _ (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · exact Set.InjOn.mono (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)) hs

theorem boundSimple (b : ℕ) :
    ∃ B : ℕ, ∀ x t, 0 < x → Simple t x → P t x ^ 19 ≤ b * W t x ^ 20 →
      t ≤ B ∧ P t x ≤ B := by
  obtain ⟨r,c,hr,h20,hc,hd⟩ := dyadic
  have hp : 0 < r := by linarith
  have hh : 1 < (2:ℝ)^19/r^20 := (one_lt_div (by positivity)).mpr h20
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((2:ℝ)^19*b*c^20) hh
  refine ⟨2^k,?_⟩
  intro x t hx hs hb
  have hl := lengths hx hs
  let h := Nat.log 2 (P t x) + 1
  have hhigh : P t x ≤ 2^h := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hlow : 2^h ≤ 2 * P t x := by
    unfold h
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hw : W t x ≤ (visits t x h).card := by
    apply card_le_card
    intro i hi
    have ht := (mem_range.mp (mem_filter.mp hi).1).le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(peakLe _ ht).trans hhigh⟩
  have hwr : (W t x:ℝ) ≤ c*r^h := (Nat.cast_le.mpr hw).trans (hd t x hx hs h)
  have hlow' : (2:ℝ)^h ≤ 2 * P t x := by exact_mod_cast hlow
  have hb' : (P t x:ℝ)^19 ≤ b * (W t x:ℝ)^20 := by exact_mod_cast hb
  have hrat : ((2:ℝ)^19/r^20)^h ≤ 2^19*b*c^20 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    calc
      _ = ((2:ℝ)^h)^19 := by rw [←pow_mul,mul_comm,pow_mul]
      _ ≤ (2 * (P t x:ℝ))^19 := pow_le_pow_left₀ (by positivity) hlow' _
      _ = 2^19*(P t x:ℝ)^19 := by ring
      _ ≤ 2^19*(b*(W t x:ℝ)^20) := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ ≤ 2^19*(b*(c*r^h)^20) := by gcongr
      _ = _ := by rw [mul_pow,←pow_mul r,←pow_mul r,mul_comm h]; ring
  have hk' : h ≤ k := (pow_le_pow_iff_right₀ hh).mp (hrat.trans hk.le)
  have hP := hhigh.trans (Nat.pow_le_pow_right (by decide) hk')
  exact ⟨by omega,hP⟩


def G (t x : ℕ) := 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧
    x  %  2 = 1 ∧ X t x  %  2 = 1 ∧ x  %  3 ≠ 0 ∧ X t x  %  3 ≠ 0 ∧
    2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧
      (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x)
def R (m a b : ℕ) := 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b
def D (t x : ℕ) := G t x ∧ (∃ a b : ℕ, R (min x (X t x)) a b ∧ b ≤ 2 * W t x)
def Short (B : ℕ) := ∀ x t, D t x → t ≤ B ∧ P t x ≤ B

lemma simple {t x : ℕ} (hg : G t x) : Simple t x := by
  obtain ⟨_,_,_,hne,_,_,_,_,_,hi⟩ := hg
  have no (i : ℕ) (h : i < t) : X i x ≠ X t x := by
    by_cases h0 : i = 0
    · simpa [h0] using hne
    exact ((le_max_right _ _).trans_lt (hi i (by omega) h)).ne'
  have dist (i j : ℕ) (h : i < j) (hj : j ≤ t) (e : X i x = X j x) : False := by
    apply no (i+(t-j)) (by omega)
    rw [add,e,←add,Nat.add_sub_of_le hj]
  intro i hi' j hj' he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact dist i j h hj' he
  · exact dist j i h hi' he.symm

lemma boundD (hb : ∃ c : ℕ, 0 < c ∧ ∀ x t, D t x → P t x ^ 19 ≤ c*W t x ^ 20) :
    ∃ B, Short B := by
  obtain ⟨c,_,hc⟩ := hb
  obtain ⟨B,hB⟩ := boundSimple c
  refine ⟨B,fun x t h => hB x t (lt_trans (by decide) h.1.2.1) (simple h.1) (hc x t h)⟩

lemma sizeFromR {m a b : ℕ} (hm : 0 < m) (hr : R m a b) : a ≤ 2*b := by
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^b by positivity)
  apply hr.2.2.trans
  rw [pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by norm_num;omega) _

lemma lowPoint {m A B : ℕ} (hb : Short B) (hm : 1 < m) (ha : 0 < A)
    (he : X A m = m) (hmin : ∀ i, 0 < i → i < A → m < X i m) :
    m ≤ B ∧ A ≤ 4*B := by
  obtain ⟨j,hj,hjA,_,hg1,hg2,hr,hs⟩ := PeakSuite.PeakTwoLows m A hm ha he hmin
  change G j m at hg1
  change G (A-j) (X j m) at hg2
  change R m A (W A m) at hr
  change W j m < W A m ∧ W A m ≤ 2*W j m ∨
    W (A-j) (X j m) < W A m ∧ W A m ≤ 2*W (A-j) (X j m) at hs
  have hlow := hmin j hj hjA
  have hlen := sizeFromR (by omega) hr
  have transfer (x t : ℕ) (g : G t x) (hl : min x (X t x) = m)
      (hw : W A m ≤ 2*W t x) : m ≤ B ∧ A ≤ 4*B := by
    have hd : D t x := ⟨g,A,W A m,by rwa [hl], hw⟩
    obtain ⟨ht,hp⟩ := hb _ _ hd
    have hx : x ≤ P t x := peakLe 0 (by omega)
    have hw' : W t x ≤ t := (card_filter_le _ _).trans_eq (card_range _)
    exact ⟨hl.symm.trans_le ((min_le_left _ _).trans (hx.trans hp)),by omega⟩
  rcases hs with hs|hs
  · exact transfer _ _ hg1 (min_eq_left hlow.le) hs.2
  · apply transfer _ _ hg2 _ hs.2
    rw [←add,Nat.add_sub_of_le hjA.le,he,min_eq_right hlow.le]

lemma double (x i : ℕ) : X i x ≤ 2^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ,pow_succ',mul_assoc,T]
    split <;> omega

lemma one (i : ℕ) : X i 1 ≤ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ,T]; split <;> omega


lemma allCycles {B : ℕ} (hb : Short B) :
    ∃ N : ℕ, ∀ x k, 0 < x → 0 < k → X k x = x → x ≤ N := by
  refine ⟨max 2 (2^(4*B)*B),?_⟩
  intro x k hx hk he
  rw [it] at he
  have hper : IsPeriodicPt T k x := he
  have hpx : x ∈ periodicPts T := ⟨k,hk,hper⟩
  let A := minimalPeriod T x
  have ha : 0 < A := hper.minimalPeriod_pos hk
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range A) (fun i => X i x)
    (nonempty_range_iff.mpr ha.ne')
  let m := X i x
  have hm : 0 < m := pos hx i
  have hpa : minimalPeriod T m = A := by
    unfold m A
    rw [it,minimalPeriod_apply_iterate hpx]
  have hcyc : X A m = m := by rw [it,←hpa,iterate_minimalPeriod]
  have hret : X (A-i) m = x := by
    unfold m
    rw [←add,Nat.add_sub_of_le (mem_range.mp hi).le,it]
    exact iterate_minimalPeriod
  have hbottom (j : ℕ) (hj : 0 < j) (hl : j < A) : m < X j m := by
    have hh : m ≤ X j m := by
      have h : m ≤ X ((i+j)  %  A) x := hmin _ (mem_range.mpr (Nat.mod_lt _ ha))
      rw [it,iterate_mod_minimalPeriod_eq,←it,add] at h
      exact h
    apply lt_of_le_of_ne hh
    intro heq
    have hpj : IsPeriodicPt T j m := (it j m).symm.trans heq.symm
    exact hl.not_ge (hpa.symm.trans_le (hpj.minimalPeriod_le hj))
  by_cases hm1 : m = 1
  · apply le_trans _ (le_max_left _ _)
    rw [←hret,hm1]
    exact one _
  obtain ⟨hmB,hAB⟩ := lowPoint hb (by omega) ha hcyc hbottom
  exact hret.symm.trans_le ((double _ _).trans ((Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (show A-i ≤ 4*B by omega)) hmB).trans
    (le_max_right _ _)))

end OpenPath


namespace NianPeak
open PeakSuite OpenPath Finset
noncomputable section
def b (h : ℕ) := (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0)
def Pack (H x : ℕ) (I : Finset ℕ) (t : ℕ → ℕ) : Prop :=
  (∀ i ∈ I, i + t i ≤ b H ^ 2 ∧ D (t i) (X i x) ∧ P (t i) (X i x) ≤ H) ∧
  (∀ i ∈ I, ∀ j ∈ I, i < j → i + t i ≤ j)
def Budget : Prop := ∃ c : ℕ, 0 < c ∧ ∀ H x : ℕ, 0 < x → x ≤ H →
  ∀ (I : Finset ℕ) (t : ℕ → ℕ), Pack H x I t →
    (∑ i ∈ I, P (t i) (X i x) ^ 19) ≤
      c * (∑ i ∈ I, W (t i) (X i x) ^ 20) + H ^ 19 * b H
def F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X p x = x → x ≤ M
end
end NianPeak

namespace NianPeak
open PeakSuite OpenPath Finset Function
noncomputable section

lemma repeated {x A : ℕ} (e : X A x = x) (i : ℕ) : X (i*A) x = x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_mul,OpenPath.add,ih,e]

lemma many (c : ℕ) (pay : ∀ H x : ℕ, 0 < x → x ≤ H →
  ∀ (I : Finset ℕ) (t : ℕ → ℕ), Pack H x I t →
    (∑ i ∈ I, P (t i) (X i x) ^ 19) ≤
      c * (∑ i ∈ I, W (t i) (X i x) ^ 20) + H ^ 19 * b H)
    {x t A : ℕ} (hA : 0 < A) (he : X A x = x)
    (ht : t ≤ A) (d : D t x) (hl : 2*A ≤ b (P t x)) :
    P t x ^ 19 ≤ (2*c) * W t x ^ 20 := by
  let H := P t x
  let J := range (2*b H)
  let f : ℕ → ℕ := fun j => j*A
  have inj : Set.InjOn f (↑J : Set ℕ) := by
    intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right hA eq
  have ok : Pack H x (J.image f) (fun _ => t) := by
    constructor
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      unfold f
      rw [repeated he]
      refine ⟨?_,d,le_rfl⟩
      have hj' := mem_range.mp hj
      calc
        j*A + t ≤ (j+1)*A := by rw [Nat.succ_mul];omega
        _ ≤ (2*b H)*A := Nat.mul_le_mul_right _ hj'
        _ = b H*(2*A) := by ring
        _ ≤ b H ^ 2 := by rw [pow_two];exact Nat.mul_le_mul_left _ hl
    · intro i hi j hj hij
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨c,_,rfl⟩ := mem_image.mp hj
      have z : a < c := lt_of_not_ge (fun l => Nat.not_le_of_lt hij (Nat.mul_le_mul_right _ l))
      unfold f
      exact le_trans (show a*A+t ≤ (a+1)*A by rw [Nat.succ_mul];omega)
        (Nat.mul_le_mul_right _ z)
  have h := pay H x (by have := d.1.2.1;omega) (peakLe 0 (Nat.zero_le _)) _ _ ok
  rw [sum_image inj, sum_image inj] at h
  simp only [J,f,repeated he,sum_const,card_range,smul_eq_mul] at h
  have hb : 0 < b H := by unfold H;omega
  apply Nat.le_of_mul_le_mul_left _ hb
  have eq : b H * H^19 + b H * H^19 ≤ b H * (2*c*W t x^20) + b H*H^19 := by
    convert h using 1 <;> unfold H <;> ring
  exact Nat.le_of_add_le_add_right eq

lemma periodic_short (root : ∀ {q H : ℕ}, q^20 ≤ H^19 → q ≤ b H)
    (budget : Budget) : ∃ M : ℕ, ∀ x t A, D t x → 0 < A → X A x = x → t ≤ A →
    A ≤ 4*W t x → t ≤ M ∧ P t x ≤ M := by
  obtain ⟨c,hc,pay⟩ := budget
  obtain ⟨M,hm⟩ := boundSimple (2*c+8^20)
  refine ⟨M,?_⟩
  intro x t A d ha he ht hw
  apply hm _ _ (by have := d.1.2.1;omega) (simple d.1)
  by_cases g : 2*A ≤ b (P t x)
  · exact (many c pay ha he ht d g).trans (Nat.mul_le_mul_right _ (by omega))
  · have low : P t x ^ 19 ≤ (2*A)^20 := le_of_not_ge (fun h => g (root h))
    calc
      _ ≤ (2*A)^20 := low
      _ ≤ (8*W t x)^20 := Nat.pow_le_pow_left (by omega) _
      _ = 8^20 * W t x ^20 := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

-- Adapt the low-point argument of PeakGuardBridge to bounds restricted to periodic starts.
lemma pack_lowPoint {m A B : ℕ} (hb : ∀ x t A, D t x → 0 < A → X A x = x → t ≤ A → A ≤ 4*W t x → t ≤ B ∧ P t x ≤ B) (hm : 1 < m) (ha : 0 < A)
    (he : X A m = m) (hmin : ∀ i, 0 < i → i < A → m < X i m) :
    m ≤ B ∧ A ≤ 4*B := by
  obtain ⟨j,hj,hjA,_,hg1,hg2,hr,hs⟩ := PeakSuite.PeakTwoLows m A hm ha he hmin
  change G j m at hg1
  change G (A-j) (X j m) at hg2
  change R m A (W A m) at hr
  change W j m < W A m ∧ W A m ≤ 2*W j m ∨
    W (A-j) (X j m) < W A m ∧ W A m ≤ 2*W (A-j) (X j m) at hs
  have hlow := hmin j hj hjA
  have hlen := sizeFromR (by omega) hr
  have transfer (x t : ℕ) (h1 : X A x = x) (h2 : t ≤ A) (g : G t x) (hl : min x (X t x) = m)
      (hw : W A m ≤ 2*W t x) : m ≤ B ∧ A ≤ 4*B := by
    have hd : D t x := ⟨g,A,W A m,by rwa [hl], hw⟩
    obtain ⟨ht,hp⟩ := hb _ _ A hd ha h1 h2 (by omega)
    have hx : x ≤ P t x := peakLe 0 (by omega)
    have hw' : W t x ≤ t := (card_filter_le _ _).trans_eq (card_range _)
    exact ⟨hl.symm.trans_le ((min_le_left _ _).trans (hx.trans hp)),by omega⟩
  rcases hs with hs|hs
  · exact transfer _ _ he hjA.le hg1 (min_eq_left hlow.le) hs.2
  · apply transfer _ _ (show X A (X j m) = X j m by rw [← OpenPath.add,Nat.add_comm,OpenPath.add,he]) (Nat.sub_le A j) hg2 _ hs.2
    rw [←OpenPath.add,Nat.add_sub_of_le hjA.le,he,min_eq_right hlow.le]

lemma backward (root : ∀ {q H : ℕ}, q^20 ≤ H^19 → q ≤ b H) (h : Budget) : F := by
  obtain ⟨B,hb⟩ := periodic_short root h
  refine ⟨max 2 (2^(4*B)*B),?_⟩
  intro x k hx hk he
  rw [it] at he
  have hper : IsPeriodicPt T k x := he
  have hpx : x ∈ periodicPts T := ⟨k,hk,hper⟩
  let A := minimalPeriod T x
  have ha : 0 < A := hper.minimalPeriod_pos hk
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range A) (fun i => X i x)
    (nonempty_range_iff.mpr ha.ne')
  let m := X i x
  have hm : 0 < m := pos hx i
  have hpa : minimalPeriod T m = A := by
    unfold m A
    rw [it,minimalPeriod_apply_iterate hpx]
  have hcyc : X A m = m := by rw [it,←hpa,iterate_minimalPeriod]
  have hret : X (A-i) m = x := by
    unfold m
    rw [←OpenPath.add,Nat.add_sub_of_le (mem_range.mp hi).le,it]
    exact iterate_minimalPeriod
  have hbottom (j : ℕ) (hj : 0 < j) (hl : j < A) : m < X j m := by
    have hh : m ≤ X j m := by
      have h : m ≤ X ((i+j)  %  A) x := hmin _ (mem_range.mpr (Nat.mod_lt _ ha))
      rw [it,iterate_mod_minimalPeriod_eq,←it,OpenPath.add] at h
      exact h
    apply lt_of_le_of_ne hh
    intro heq
    have hpj : IsPeriodicPt T j m := (it j m).symm.trans heq.symm
    exact hl.not_ge (hpa.symm.trans_le (hpj.minimalPeriod_le hj))
  by_cases hm1 : m = 1
  · apply le_trans _ (le_max_left _ _)
    rw [←hret,hm1]
    exact OpenPath.one _
  obtain ⟨hmB,hAB⟩ := pack_lowPoint hb (by omega) ha hcyc hbottom
  exact hret.symm.trans_le ((double _ _).trans ((Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (show A-i ≤ 4*B by omega)) hmB).trans
    (le_max_right _ _)))


end
end NianPeak


namespace NianPeak
open OpenPath Finset
noncomputable section

lemma b_ge {q H : ℕ} (h : q^20 ≤ H^19) : q ≤ b H := by
  by_cases z : q = 0
  · rw [z];exact Nat.zero_le _
  have le : q ≤ H := by
    apply le_of_not_gt
    intro ht
    have lt := Nat.pow_lt_pow_left ht (by decide : (19:ℕ) ≠ 0)
    have eq := Nat.pow_le_pow_right (show 0 < q by omega) (by decide : 19 ≤ (20:ℕ))
    omega
  have a := Finset.le_sup (f := fun j : ℕ => if j ^ 20 ≤ H ^ 19 then j else 0)
    (mem_range.mpr (Nat.lt_succ_of_le le))
  rwa [ite_eq_left h] at a

/-- The dyadic visit estimate from the published PeakGuardBridge, with
    the scale set by H rather than the height of the entire path. -/
private lemma simple_visits :
    ∃ Z : ℕ, ∀ H x t : ℕ, Z < H → 0 < x → Simple t x →
      (visits t x (Nat.log 2 H + 1)).card ≤ b H := by
  obtain ⟨r,c,hr,h20,hc,hd⟩ := OpenPath.dyadic
  have hp : 0 < r := by linarith
  have hh : 1 < (2:ℝ)^19/r^20 := (one_lt_div (by positivity)).mpr h20
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((2:ℝ)^19*c^20) hh
  refine ⟨2^k,?_⟩
  intro H x t hH hx hs
  let h := Nat.log 2 H + 1
  have hhigh : H ≤ 2^h := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hlow : 2^h ≤ 2 * H := by
    unfold h
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.zero_lt_of_lt hH).ne')
  apply b_ge
  by_contra! hb
  have hw : ((visits t x h).card:ℝ) ≤ c*r^h := hd t x hx hs h
  have hlow' : (2:ℝ)^h ≤ 2 * H := by exact_mod_cast hlow
  have hb' : (H:ℝ)^19 ≤ ((visits t x h).card:ℝ)^20 := by exact_mod_cast hb.le
  have hrat : ((2:ℝ)^19/r^20)^h ≤ 2^19*c^20 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    calc
      _ = ((2:ℝ)^h)^19 := by rw [←pow_mul,mul_comm,pow_mul]
      _ ≤ (2 * (H:ℝ))^19 := pow_le_pow_left₀ (by positivity) hlow' _
      _ = 2^19*(H:ℝ)^19 := by ring
      _ ≤ 2^19*((visits t x h).card:ℝ)^20 := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ ≤ 2^19*(c*r^h)^20 := by gcongr
      _ = _ := by rw [mul_pow,←pow_mul r,←pow_mul r,mul_comm h]; ring
  have hk' : h ≤ k := (pow_le_pow_iff_right₀ hh).mp (hrat.trans hk.le)
  exact hH.not_ge (hhigh.trans (Nat.pow_le_pow_right (by decide) hk'))

private lemma before_high {x i t M : ℕ}
    (bound : ∀ x p : ℕ, 0 < x → 0 < p → X p x = x → x ≤ M)
    (hx : 0 < x) (high : M < P t (X i x)) : Simple i x := by
  have no (u v : ℕ) (uv : u < v) (vi : v ≤ i) (eq : X u x = X v x) : False := by
    apply high.not_ge
    apply Finset.sup_le
    intro j _
    refine bound _ (v-u) (OpenPath.pos (OpenPath.pos hx i) j) (by omega) ?_
    have r : X (v-u) (X u x) = X u x := by
      rw [← OpenPath.add,show u+(v-u)=v by omega,eq]
    have hrep : X j (X i x) = X (i-u+j) (X u x) := by
      rw [← OpenPath.add,← OpenPath.add,show u+(i-u+j)=i+j by omega]
    rw [hrep,← OpenPath.add (i-u+j), Nat.add_comm (i-u+j), OpenPath.add, r]
  intro u hu v hv e
  rcases lt_trichotomy u v with l|r|l
  · exact (no u v l hv e).elim
  · exact r
  · exact (no v u l hu e.symm).elim

theorem forward (h : F) : Budget := by
  obtain ⟨M,bd⟩ := h
  obtain ⟨Z,sv⟩ := simple_visits
  let L := M + Z + 1
  refine ⟨L^19, by unfold L; positivity, ?_⟩
  intro H x hx _ I t pack
  let peak (i : ℕ) := P (t i) (X i x)
  let wt (i : ℕ) := W (t i) (X i x)
  let J := I.filter fun i => L < peak i
  have cost : J.card ≤ b H := by
    by_cases em : J.Nonempty
    · let m := J.max' em
      have mi : m ∈ J := J.max'_mem em
      obtain ⟨hm,high⟩ := mem_filter.mp mi
      have ph : peak m ≤ H := (pack.1 _ hm).2.2
      have hs := before_high (i := m) (t := t m) bd hx
        (show M < peak m by unfold L at high;omega)
      apply le_trans _ (sv H x m (by unfold L at high;omega) hx hs)
      apply Finset.card_le_card
      intro i hi
      have iI := (mem_filter.mp hi).1
      have im : i ≤ m := J.le_max' i hi
      have low : X i x ≤ H :=
        (show X i x ≤ peak i from OpenPath.peakLe 0 (Nat.zero_le _)).trans (pack.1 _ iI).2.2
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le im),
        low.trans (Nat.lt_pow_succ_log_self (by decide) _).le⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp em,card_empty]
      exact Nat.zero_le _
  have one (i : ℕ) (hi : i ∈ I) : 0 < wt i := by
    obtain ⟨_,_,d,pe⟩ := (pack.1 i hi).2.1.2
    have dd := d.1
    unfold wt
    omega
  have point (i : ℕ) (hi : i ∈ I) :
      peak i ^ 19 ≤ L ^ 19 * wt i ^ 20 + (if L < peak i then H^19 else 0) := by
    split
    · exact (Nat.pow_le_pow_left (pack.1 _ hi).2.2 19).trans (Nat.le_add_left _ _)
    · rename_i no
      rw [add_zero]
      exact (Nat.pow_le_pow_left (le_of_not_gt no) _).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (one i hi)))
  calc
    _ ≤ ∑ i ∈ I, (L ^ 19 * wt i ^ 20 + (if L < peak i then H^19 else 0)) :=
      Finset.sum_le_sum point
    _ = L ^ 19 * (∑ i ∈ I, wt i ^ 20) + H ^ 19 * J.card := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,
        smul_eq_mul,Nat.mul_comm _ (H^19)]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _

end
end NianPeak

theorem Conjectures.Collatz.PeakPackingTest : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let K : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => X x i % 2 = 1)).card;
    let b : ℕ → ℕ := fun h => (Finset.range (h + 1)).sup (fun j => if j ^ 20 ≤ h ^ 19 then j else 0);
    let P : ℕ → ℕ → ℕ := fun x t => (Finset.range (t + 1)).sup (X x);
    let G : ℕ → ℕ → Prop := fun x t =>
      let y := X x t
      let m := min x y
      let z := max x y
      0 < t ∧ 1 < m ∧ x ≠ y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧
      2 * z ≤ 3 * m + 1 ∧ (∀ i : ℕ, 0 < i → i < t → z < X x i) ∧
      (∃ a d : ℕ, 0 < d ∧ d ≤ 2 * K x t ∧ 3 ^ d < 2 ^ a ∧ 2 ^ a * m ^ d ≤ (3 * m + 1) ^ d);
    let Pack : ℕ → ℕ → Finset ℕ → (ℕ → ℕ) → Prop := fun H x I t =>
      (∀ i ∈ I, i + t i ≤ b H ^ 2 ∧ G (X x i) (t i) ∧ P (X x i) (t i) ≤ H) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → i + t i ≤ j);
    let Budget : Prop := ∃ c : ℕ, 0 < c ∧ ∀ H x : ℕ, 0 < x → x ≤ H →
      ∀ (I : Finset ℕ) (t : ℕ → ℕ), Pack H x I t →
        (∑ i ∈ I, P (X x i) (t i) ^ 19) ≤
          c * (∑ i ∈ I, K (X x i) (t i) ^ 20) + H ^ 19 * b H;
    let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → X x p = x → x ≤ M;
    (Budget ↔ F))) := by
  have ti : (fun u : ℕ => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2) = OpenPath.T := rfl
  have arc (x t : ℕ) : (0 < t ∧ 1 < min x (OpenPath.X t x) ∧ x ≠ OpenPath.X t x ∧
      x % 2 = 1 ∧ OpenPath.X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ OpenPath.X t x % 3 ≠ 0 ∧
      2 * max x (OpenPath.X t x) ≤ 3 * min x (OpenPath.X t x) + 1 ∧
      (∀ i : ℕ, 0 < i → i < t → max x (OpenPath.X t x) < OpenPath.X i x) ∧
      (∃ a d : ℕ, 0 < d ∧ d ≤ 2 * ((Finset.range t).filter (fun i => OpenPath.X i x % 2 = 1)).card ∧
       3 ^ d < 2 ^ a ∧ 2 ^ a * (min x (OpenPath.X t x)) ^ d ≤ (3 * min x (OpenPath.X t x) + 1) ^ d))
      ↔ OpenPath.D t x := by
    simp only [OpenPath.D, OpenPath.G, OpenPath.R, OpenPath.W, lt_min_iff, and_assoc]
    constructor
    · rintro ⟨a,b,c,d,e,f,g,h,i,j,r,s,u,v,w,z⟩
      exact ⟨a,b,c,d,e,f,g,h,i,j,r,s,u,w,z,v⟩
    · rintro ⟨a,b,c,d,e,f,g,h,i,j,r,s,u,w,z,v⟩
      exact ⟨a,b,c,d,e,f,g,h,i,j,r,s,u,v,w,z⟩
  dsimp only
  simp only [ti, ← OpenPath.it, arc]
  change NianPeak.Budget ↔ NianPeak.F
  exact ⟨NianPeak.backward NianPeak.b_ge, NianPeak.forward⟩
