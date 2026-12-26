import Conjectures.ArxivProblems.HoweRigidTwo.Symbols

/-!
Large correlations with the quadratic symbols of a variable integer,
and of a complementary factor of a²−1 along a progression.
-/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Symbols
noncomputable section

variable {ι : Type*} [Fintype ι] {X P n : ℕ}
    {p : ι → ℕ} [∀ i, Fact (p i).Prime] {w : ι → ℝ}

structure Data (X : ℕ) (p : ι → ℕ) (w : ι → ℝ) : Prop where
  many : 0 < Fintype.card ι
  distinct : Function.Injective p
  small : ∀ i, p i ≤ X
  big : ∀ i, 13 < p i
  unit : ∀ i, |w i| ≤ 1

def Large (p : ι → ℕ) [∀ i, Fact (p i).Prime] (w : ι → ℝ) (D : ℕ) : Prop :=
  (Fintype.card ι : ℝ) ≤ 2 * ∑ i, w i * chi (D : ZMod (p i))

private theorem product_le_one {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hy'

theorem direct (d : Data X p w) (hw : Periods.Window X (Fintype.card ι) P n)
    (S : Finset ℕ) (hs : S ⊆ range n) (hl : ∀ x ∈ S, Large p w x) :
    S.card * P ≤ 2*n := by
  let f (i : ι) (x : ℕ) := w i * chi (x : ZMod (p i))
  have h : Periods.Law X p f := by
    refine ⟨fun _ => Fact.out,d.distinct,d.small,?_,?_,?_⟩
    · intro i x y hy
      simp only [f, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy]
    · intro i x
      rw [show f i x = _ from rfl,abs_mul]
      exact (product_le_one (d.unit i) (abs_nonneg _) (abs_le _)).trans (by norm_num)
    · intro i
      unfold f
      rw [← mul_sum, range_sum chi, prime_sum (by have := d.big i; omega), mul_zero]
  refine Periods.tail h hw d.many S hs ?_
  intro x hx
  have hh := hl x hx
  change (Fintype.card ι:ℝ) ≤ 2 * ∑ i, f i x at hh
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

def centered {q : ℕ} [Fact q.Prime] (y : ℝ) (m t : ZMod q) : ℝ :=
  y * chi m * (chi (t^2-1) + 1 / q)

theorem abs_correction {q : ℕ} [Fact q.Prime] (hq : 13 < q)
    {y : ℝ} (hy : |y| ≤ 1) (m : ZMod q) :
    |y * chi m * (1/(q:ℝ))| ≤ 1/4 := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 1/q by positivity)]
  exact (mul_le_of_le_one_left (by positivity)
    (product_le_one hy (abs_nonneg _) (abs_le _))).trans (one_div_le_one_div_of_le (by norm_num) hq')

theorem centered_law (d : Data X p w) (m a t : ℕ) (hc : ∀ i, (p i).Coprime t) :
    Periods.Law X p (fun i n => centered (w i) (m : ZMod (p i)) (↑(a+n*t))) := by
  refine ⟨fun _ => Fact.out,d.distinct,d.small,?_,?_,?_⟩
  · intro i x y hy
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hy.mul_right t).add_left a)]
  · intro i x
    unfold centered
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    have hj := abs_correction (d.big i) (d.unit i) (m : ZMod (p i))
    rw [abs_mul (w i * _)]
    have hh (z : ZMod (p i)) : |w i * chi (m : ZMod (p i))| * |chi z| ≤ 1 := by
      rw [abs_mul]
      exact product_le_one (product_le_one (d.unit i) (abs_nonneg _) (abs_le _))
        (abs_nonneg _) (abs_le _)
    exact (add_le_add (hh _) hj).trans (by norm_num)
  · intro i
    have hp : 0 < p i := (d.big i).trans' (by decide : 0 < 13)
    let v (z : ZMod (p i)) := centered (w i) (m : ZMod (p i)) z
    rw [Periods.affine_sum hp (hc i) (fun n => v ↑n)
        (by intro x y h; rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]) a, range_sum v]
    unfold v centered
    rw [← mul_sum,sum_add_distrib,polynomial_sum (p := p i) (by have := d.big i; omega),sum_const,card_univ,ZMod.card,
      nsmul_eq_mul, mul_one_div, div_self (by positivity),neg_add_cancel,mul_zero]

theorem complement {D m x : ℕ} (d : Data X p w)
    (hx : 0 < x) (hm : ∀ i, ¬p i ∣ m) (he : x^2-1 = D*m) (hl : Large p w D) :
    (Fintype.card ι:ℝ) ≤ 4 * ∑ i, centered (w i) (m : ZMod (p i)) (x : ZMod (p i)) := by
  have lo (i : ι) : w i * chi (D : ZMod (p i)) - 1/4 ≤
      centered (w i) (m : ZMod (p i)) (x : ZMod (p i)) := by
    have he' := congrArg (Nat.cast : ℕ → ZMod (p i)) he
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hx),Nat.cast_pow,Nat.cast_one,Nat.cast_mul] at he'
    have hz : (m : ZMod (p i)) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hm i)
    have hi : (w i * chi (m : ZMod (p i))) * chi ((D : ZMod (p i))*(m : ZMod (p i))) =
        w i * chi (D : ZMod (p i)) := by
      rw [mul]
      calc
        _ = w i * chi (D : ZMod (p i)) * chi ((m : ZMod (p i))^2) := by
          rw [sq,mul]; ring
        _ = _ := by rw [square hz, mul_one]
    unfold centered
    rw [he',mul_add,hi]
    linarith [neg_le_of_abs_le (abs_correction (d.big i) (d.unit i) (m : ZMod (p i)))]
  have ht := sum_le_sum (s := univ) fun i _ => lo i
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
  unfold Large at hl
  linarith

theorem indirect (d : Data X p w) (hw : Periods.Window X (Fintype.card ι) P n)
    (m a t : ℕ) (hc : ∀ i, (p i).Coprime t) (hm : ∀ i, ¬p i ∣ m)
    (S : Finset ℕ) (hs : S ⊆ range n)
    (hl : ∀ j ∈ S, 0 < a+j*t ∧ ∃ D : ℕ, (a+j*t)^2-1 = D*m ∧ Large p w D) :
    S.card * P ≤ 2*n := by
  refine Periods.tail (centered_law d m a t hc) hw d.many S hs ?_
  intro j hj
  obtain ⟨hpos,D,he,hlarge⟩ := hl j hj
  exact complement d hpos hm he hlarge

end
end RigidTwo.Symbols
