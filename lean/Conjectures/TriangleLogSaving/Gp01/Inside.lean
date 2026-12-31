import Conjectures.TriangleLogSaving.Gp01.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ConeM

private def row (p i : ℕ) := (Ico p (p+i)).filter Nat.Prime

private theorem layers (p B : ℕ) :
    ∑ q ∈ row p B, ((strip p B q).card : ℝ) =
      2 * (p:ℝ) * ∑ i ∈ range B, ((row p (i+1)).card : ℝ) := by
  have hrow (i : ℕ) (hi : i ∈ range B) :
      row p (i+1) = (row p B).filter (fun q => q ≤ p+i) := by
    simp only [mem_range] at hi
    ext q
    simp only [row, mem_filter, mem_Ico]
    grind
  have count (i : ℕ) (hi : i ∈ range B) :
      ((row p (i+1)).card : ℝ) =
        ∑ q ∈ row p B, if q ≤ p+i then (1:ℝ) else 0 := by
    rw [hrow i hi, ← sum_filter]
    simp
  rw [sum_congr rfl count, sum_comm, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨⟨hl,hu⟩,_⟩ := mem_filter.mp hq |>.imp_left mem_Ico.mp
  have hs : (range B).filter (fun i => q ≤ p+i) = Ico (q-p) B := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, hs, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
    strip, Nat.card_Ioc]
  have hmul := Nat.mul_le_mul_left p hu.le
  rw [mul_assoc 2 p, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub hl]
  push_cast
  ring

private theorem tri (B : ℕ) :
    2 * (∑ i ∈ range B, ((i:ℝ)+1)) = (B:ℝ)*(B+1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem accum (s : Finset ℕ) (f g : ℕ → ℝ) (a e : ℝ)
    (h : ∀ i ∈ s, |f i * a - g i| ≤ e) :
    |(∑ i ∈ s, f i) * a - ∑ i ∈ s, g i| ≤ s.card * e := by
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  simp

theorem inside (ε : ℝ) (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
  ∀ (p B : ℕ) (w v h : ℝ), 1 ≤ p → 0 ≤ v → 0 ≤ h → 1 ≤ w → B = ⌊w⌋₊ → 1 ≤ δ*w →
    (∀ i : ℕ, i ≤ B → Fine v (Ico p (p+i)) (δ*w)) →
    (∀ q ∈ Ico p (p+B), Fine h (strip p B q) (δ*p*w)) →
    |((minor p B).card:ℝ)*v*h - p*w^2| ≤ ε * (p*w^2) := by
  let δ := min 1 (ε / 5)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, ?_⟩
  intro p B w v h _hp hv _hh hw hB hδ pref cols
  have hw0 : 0 ≤ w := by linarith
  have hb : (B:ℝ) ≤ w := hB ▸ Nat.floor_le hw0
  have hb' : w < (B:ℝ)+1 := by rw [hB]; exact Nat.lt_floor_add_one _
  have rp (i : ℕ) (hi : i ≤ B) : |((row p i).card:ℝ) * v - i| ≤ δ*w := by
    simpa only [Fine, Nat.card_Ico, Nat.add_sub_cancel_left, row] using pref i hi
  have rb : ((row p B).card:ℝ)*v ≤ 2*w := by
    have h1 := (abs_le.mp (rp B le_rfl)).2
    have h2 := mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_left _ _) hw0
    linarith
  have c := accum (row p B) (fun q => ((strip p B q).filter Nat.Prime).card)
    (fun q => (strip p B q).card) h (δ*p*w) (fun q hq => cols q (mem_filter.mp hq).1)
  have cm : ((minor p B).card:ℝ) =
      ∑ q ∈ row p B, (((strip p B q).filter Nat.Prime).card:ℝ) := by
    rw [minor, card_sigma, Nat.cast_sum]
    rfl
  rw [← cm, layers] at c
  have r := accum (range B) (fun i => (row p (i+1)).card)
    (fun i => (i:ℝ)+1) v (δ*w) (by
      intro i hi
      simpa only [Nat.cast_add, Nat.cast_one] using rp (i+1) (mem_range.mp hi))
  rw [card_range] at r
  have e1 := mul_le_mul_of_nonneg_right c hv
  rw [← abs_of_nonneg hv, ← abs_mul, abs_of_nonneg hv] at e1
  have e2 := mul_le_mul_of_nonneg_left r (show 0 ≤ 2*(p:ℝ) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*(p:ℝ) by positivity), ← abs_mul, abs_of_nonneg (show 0 ≤ 2*(p:ℝ) by positivity)] at e2
  have e3 : |(B:ℝ)*(B+1)-w^2| ≤ w := by
    rw [abs_le]
    constructor <;> nlinarith
  have e4 := mul_le_mul_of_nonneg_left (abs_le.mp e3).1 (Nat.cast_nonneg (α := ℝ) p)
  have e5 := mul_le_mul_of_nonneg_left (abs_le.mp e3).2 (Nat.cast_nonneg (α := ℝ) p)
  have a := mul_le_mul_of_nonneg_right rb (show 0 ≤ δ*p*w by positivity)
  have b := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*(p:ℝ)*(δ*w) by positivity)
  have d := mul_le_mul_of_nonneg_right hδ (show 0 ≤ (p:ℝ)*w by positivity)
  have f := mul_le_mul_of_nonneg_right (show δ ≤ ε/5 from min_le_right _ _)
    (show 0 ≤ (p:ℝ)*w^2 by positivity)
  have t := congrArg (fun x : ℝ => (p:ℝ)*x) (tri B)
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith only [e1, e2, e4, e5, a, b, d, f, t]

end ConeM
