import Conjectures.ArxivProblems.HoweRigidTwo.Band04
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr

/-!
Elementary moment method for prime periods.
A tuple with a singleton index has vanishing complete sums, even if the other
indices occur with multiplicity. The period used is the product with repetitions.
-/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.Periods

theorem affine_sum {p d : ℕ} (hp : 0 < p) (hc : p.Coprime d)
    (f : ℕ → ℝ) (hf : ∀ x y, x ≡ y [MOD p] → f x = f y) (a : ℕ) :
    ∑ i ∈ range p, f (a+i*d) = ∑ i ∈ range p, f i := by
  let g := fun i : ℕ => (a+i*d) % p
  have hin : Set.InjOn g ↑(range p) := by
    intro i hi j hj he
    have hh : a+i*d ≡ a+j*d [MOD p] := he
    have hij := Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a hh)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hij
  have hg : (range p).image g = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hin).ge
    exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  calc
    _ = ∑ i ∈ range p, f (g i) := sum_congr rfl fun i _ => hf _ _ (Nat.mod_modEq _ _).symm
    _ = ∑ i ∈ (range p).image g, f i := (sum_image hin).symm
    _ = _ := by rw [hg]

theorem blocks (f : ℕ → ℝ) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ i ∈ range m, ∑ j ∈ range p, f (i+j*m) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => congrArg f (Nat.add_comm _ _))

theorem incomplete (f : ℕ → ℝ) {m : ℕ} {b : ℝ} (hm : 0 < m)
    (hb : 0 ≤ b) (h : ∀ i, |f i| ≤ b) (hz : ∀ a, ∑ i ∈ range m, f (a+i) = 0) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ m*b := by
  have hmul (k a : ℕ) : ∑ i ∈ range (k*m), f (a+i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      simp_rw [← add_assoc]
      exact hz _
  have he : n = n % m + n/m * m := by rw [Nat.mul_comm (n / m), Nat.mod_add_div]
  conv_lhs => rw [he, sum_range_add, hmul, add_zero]
  calc
    _ ≤ ∑ _ ∈ range (n % m), b := sum_le_sum fun i _ => (le_abs_self _).trans (h i)
    _ = (n % m : ℕ) * b := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ hm).le) hb

variable {ι : Type*} {X : ℕ} {p : ι → ℕ} {f : ι → ℕ → ℝ}

structure Law (X : ℕ) (p : ι → ℕ) (f : ι → ℕ → ℝ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  bound : ∀ i, p i ≤ X
  mod : ∀ i x y, x ≡ y [MOD p i] → f i x = f i y
  point : ∀ i x, |f i x| ≤ 2
  zero : ∀ i, ∑ n ∈ range (p i), f i n = 0

variable {l : ℕ} (h : Law X p f)
include h

theorem term (a : Fin l → ι) (i : ℕ) :
    |∏ j, f (a j) i| ≤ (2 : ℝ)^l := by
  rw [abs_prod]
  have hle := prod_le_prod₀ (s := (univ : Finset (Fin l)))
    (f := fun j => |f (a j) i|) (g := fun _ => (2 : ℝ)) (fun _ _ => abs_nonneg _)
    (fun j _ => h.point (a j) i)
  simpa using hle

theorem cycle (a : Fin l → ι) (j : Fin l) (hj : ∀ i, a i = a j → i = j)
    (b : ℕ) :
    ∑ n ∈ range (∏ i, p (a i)), ∏ i, f (a i) (b+n) = 0 := by
  let s := (univ : Finset (Fin l)).erase j
  let d := ∏ i ∈ s, p (a i)
  have hc : (p (a j)).Coprime d := by
    refine Nat.Coprime.prod_right fun i hi => ?_
    exact (Nat.coprime_primes (h.prime _) (h.prime _)).mpr
      (fun he => (mem_erase.mp hi).1 (hj i (h.inj he.symm)))
  have he : (∏ i, p (a i)) = p (a j) * d :=
    (mul_prod_erase _ (fun i => p (a i)) (mem_univ j)).symm
  rw [he, blocks]
  refine sum_eq_zero fun i _ => ?_
  let c := ∏ t ∈ s, f (a t) (b+i)
  have hf (k : ℕ) : (∏ t, f (a t) (b+(i+k*d))) = f (a j) (b+i+k*d) * c := by
    rw [← add_assoc, ← mul_prod_erase _ (fun t => f (a t) (b+i+k*d)) (mem_univ j)]
    refine congrArg (_ * ·) (prod_congr rfl fun t ht => h.mod _ _ _ ?_)
    have hd : p (a t) ∣ d := dvd_prod_of_mem (fun x => p (a x)) ht
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd k)).add_left (b+i)
  simp_rw [hf]
  rw [← sum_mul, affine_sum (h.prime _).pos hc _ (h.mod _) (b+i), h.zero, zero_mul]

theorem minor (a : Fin l → ι) (j : Fin l) (hj : ∀ i, a i = a j → i = j) (n : ℕ) :
    ∑ i ∈ range n, ∏ t, f (a t) i ≤ (X:ℝ)^l * (2:ℝ)^l := by
  have hp : 0 < ∏ t, p (a t) := prod_pos fun t _ => (h.prime _).pos
  have hu : (∏ t, p (a t)) ≤ X^l := by
    simpa using prod_le_prod (s := (univ : Finset (Fin l)))
      (f := fun t => p (a t)) (g := fun _ => X) (fun _ _ => h.bound _)
  refine (incomplete _ hp (by positivity) (term h a) (cycle h a j hj) n).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)

end RigidTwo.Periods
