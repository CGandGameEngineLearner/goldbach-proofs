import Conjectures.TriangleLogSaving.Eg05.Rule
import Conjectures.TriangleLogSaving.Eg05.SizeLog

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {S M T n a b p q A F i j : ℕ} {x y : PrimePart} {v u : ℝ}

lemma band_distinct (hs : 0 < S) (hp : p ∈ primeBand S i) (hq : q ∈ primeBand S j)
    (he : j+1 ≤ i) : p ≠ q := by
  have hl := (mem_primeBand.mp hp).1
  have hu := (mem_primeBand.mp hq).2.1
  exact (hu.trans_lt ((Nat.pow_le_pow_right hs he).trans_lt hl)).ne'

lemma Endpoint.product (h : Endpoint S n i j v x) (r : Regime S M T)
    (ha : Coord S M A a) : S^(9999+(2498+i)) ≤ a*x.mult ∧
      a*x.mult ≤ S^(10000+(2521+j)) := by
  rw [pow_add S 9999,pow_add S 10000]
  exact ⟨Nat.mul_le_mul ha.range.1 h.lo,
    Nat.mul_le_mul (ha.range.2.trans_eq r.size) h.hi⟩

lemma Endpoint.prime_bound (h : Endpoint S n i j v x) (r : Regime S M T) (ht : Target T n) :
    n < x.p^2 := by
  apply (ht.max r).trans_lt
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left h.gt (by decide : 2 ≠ 0))
  rw [←pow_mul]
  exact r.pow (by decide)

lemma Endpoint.row (h : Endpoint S n 50 80 v x) (r : Regime S M T)
    (ht : Target T n) (ha : Coord S M A a) : n < (a*x.mult)^4 := by
  apply (ht.max r).trans_lt
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (h.product r ha).1 4)
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right r.two (by decide)

lemma Endpoint.col (g : Endpoint S n 300 370 u y) (r : Regime S M T)
    (ht : Target T n) (hb : Coord S M F b) : (b*y.mult)^3 ≤ n := by
  apply le_trans (Nat.pow_le_pow_left (g.product r hb).2 3)
  rw [←pow_mul]
  exact (r.pow (by decide)).trans (ht.min r)

lemma Endpoint.gap (h : Endpoint S n 50 80 v x) (g : Endpoint S n 300 370 u y)
    (r : Regime S M T) (ht : Target T n) (ha : Coord S M A a) (hb : Coord S M F b) :
    (↑(a*x.mult:ℕ):ℝ)*Real.exp (height n^(3/50:ℝ)) < ↑(b*y.mult:ℕ) := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ht.exp_log r)
    (Nat.cast_nonneg (a*x.mult)))
  have he := Nat.mul_le_mul_right S (h.product r ha).2
  rw [←pow_succ] at he
  have hh := he.trans_lt ((Nat.pow_lt_pow_right r.two (by decide :
    10000+(2521+80)+1 < 9999+(2498+300))).trans_le (g.product r hb).1)
  exact_mod_cast hh

lemma left_mem (ha : 0 < a) (hp : 0 < p) (hu : a*p ≤ n) :
    a ∈ Icc 1 n ∧ p ∈ Icc 1 n :=
  ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hp).trans hu⟩,
    mem_Icc.mpr ⟨hp,(Nat.le_mul_of_pos_left p ha).trans hu⟩⟩

lemma make_edge (h : Endpoint S n 50 80 v x) (g : Endpoint S n 300 370 u y)
    (r : Regime S M T) (ht : Target T n) (ha : Coord S M A a) (hb : Coord S M F b)
    (hpq : x.p ≠ y.p) (he : a*x.mult*x.p + b*y.mult*y.p = n)
    (h₁ : n ≤ 20*(a*x.mult*x.p)) (h₂ : n ≤ 20*(b*y.mult*y.p)) :
    edge a b x y ∈ edges n := by
  have hl := ht.cut_small r h₁
  have hu := ht.cut_small r h₂
  obtain ⟨hia,hip⟩ := left_mem ((pow_pos r.pos _).trans_le (h.product r ha).1)
    h.prime.pos (by omega : a*x.mult*x.p ≤ n)
  obtain ⟨hib,hiq⟩ := left_mem ((pow_pos r.pos _).trans_le (g.product r hb).1)
    g.prime.pos (by omega : b*y.mult*y.p ≤ n)
  have hx : a*x.mult*x.p + cut n < n := by omega
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hia,hib⟩,mem_product.mpr ⟨hip,hiq⟩⟩,
    he,hpq,h.prime,g.prime,h.prime_bound r ht,g.prime_bound r ht,hl,hx,h.row r ht ha,
    g.col r ht hb,h.gap g r ht ha hb⟩

end EG05
end
