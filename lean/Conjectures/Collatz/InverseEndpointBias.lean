import Conjectures.Collatz.FourthFibreDecay
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.GeomSum


-- Recursion and mixed difference estimate adapted from @66maer's
-- InverseMixedDifference (goldbach-proofs PR 14705).
open Finset
namespace MX

def valid (b z : ℕ) : Prop := 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)
instance (b z : ℕ) : Decidable (valid b z) := by unfold valid; infer_instance
def nxt (b z : ℕ) : ℕ := (2 ^ b * z - 1) / 3

def F : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, s, n, _ => Nat.choose n s
  | k+1, s, n, z => 3 * ∑ i ∈ range n, if valid (i+1) z then F k s (n-(i+1)) (nxt (i+1) z) else 0

def E (k s n z : ℕ) : ℤ := F (k+1) s n z - F k (s+1) n z

def units (k : ℕ) := (range (3^(k+1))).filter fun z => z % 3 ≠ 0

def Bal (k : ℕ) (g : ℕ → ℤ) : Prop :=
  (∀ a b : ℕ, a % (3^(k+1)) = b % (3^(k+1)) → g a = g b) ∧ (∑ z ∈ units k, g z) = 0

def step (b : ℕ) (g : ℕ → ℤ) (z : ℕ) : ℤ := if valid b z then g (nxt b z) else 0

end MX

open Finset
namespace MX
private def baseW (b z : ℕ) : ℤ := 3 * (if valid b z then 1 else 0) - 1

private theorem baseW_period (z : ℕ) : Function.Periodic (fun b => baseW b z) 6 := by
  intro b
  have he : 2 ^ (b+6) * z % 9 = 2 ^ b * z % 9 := by
    rw [pow_add, mul_right_comm, Nat.mul_mod, show (2:ℕ)^6 % 9 = 1 by decide,
      mul_one, Nat.mod_mod]
  simp [baseW,valid,he]

private theorem baseW_cong (b a c : ℕ) (h : a % 9 = c % 9) :
    baseW b a = baseW b c := by
  have he : 2 ^ b * a % 9 = 2 ^ b * c % 9 := by
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ b) c, h]
  simp [baseW,valid,he]

private theorem baseW_bal (b : ℕ) : Bal 1 (baseW b) := by
  refine ⟨fun a c h => baseW_cong b a c h,?_⟩
  have table : ∀ j : Fin 6, (∑ z ∈ units 1, baseW j.val z) = 0 := by
    decide +kernel
  have he : baseW b = baseW (b % 6) := funext fun z =>
    ((baseW_period z).map_mod_nat b).symm
  rw [he]
  exact table ⟨b % 6, Nat.mod_lt _ (by decide)⟩

private theorem base_zero (s z : ℕ) : E 0 s 0 z = 0 := by
  simp [E,F]

private theorem base_step_zero (n z : ℕ) :
    E 0 0 (n+1) z = E 0 0 n z + baseW (n+1) z := by
  simp only [E,F,Nat.choose_zero_right,Nat.cast_one,Nat.zero_add,Nat.choose_one_right,
    sum_range_succ,Nat.cast_add,baseW]
  ring

private theorem base_step (s n z : ℕ) :
    E 0 (s+1) (n+1) z = E 0 s n z + E 0 (s+1) n z := by
  have hf : F 1 (s+1) (n+1) z = F 1 s n z + F 1 (s+1) n z := by
    simp only [F]
    rw [sum_range_succ,Nat.sub_self,Nat.choose_zero_succ,Nat.cast_zero,ite_self, add_zero,
     ← mul_add,← sum_add_distrib]
    apply congrArg ((3:ℤ) * ·)
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show n + 1 - (i+1) = n - (i+1) + 1 by omega, Nat.choose_succ_succ',
      Nat.cast_add]
    split <;> simp
  unfold E
  rw [hf]
  change _ - (Nat.choose (n+1) ((s+1)+1) : ℤ) =
    (_ - (Nat.choose n (s+1) : ℤ)) + (_ - (Nat.choose n ((s+1)+1) : ℤ))
  rw [Nat.choose_succ_succ',Nat.cast_add]
  ring

private theorem base_bal_add (g h : ℕ → ℤ) (hg : Bal 1 g) (hh : Bal 1 h) :
    Bal 1 (fun z => g z + h z) := by
  refine ⟨fun a b e => congrArg₂ (· + ·) (hg.1 a b e) (hh.1 a b e),?_⟩
  rw [sum_add_distrib,hg.2,hh.2,zero_add]

theorem base_bal (s n : ℕ) : Bal 1 (E 0 s n) := by
  induction n generalizing s with
  | zero => simp [Bal,base_zero]
  | succ n ih =>
    cases s with
    | zero =>
      rw [show E 0 0 (n+1) = fun z => E 0 0 n z + baseW (n+1) z from
        funext (base_step_zero n)]
      exact base_bal_add _ _ (ih 0) (baseW_bal (n+1))
    | succ s =>
      rw [show E 0 (s+1) (n+1) = fun z => E 0 s n z + E 0 (s+1) n z from
        funext (base_step s n)]
      exact base_bal_add _ _ (ih s) (ih (s+1))

private theorem base_period (z : ℕ) (hz : z % 3 ≠ 0) :
    Function.Periodic (fun n => E 0 0 n z) 6 := by
  intro n
  change E 0 0 (n+6) z = E 0 0 n z
  induction n with
  | zero =>
    have table : ∀ r : Fin 9, r.val % 3 ≠ 0 → E 0 0 6 r.val = 0 := by
      decide +kernel
    have hu : z % 9 % 3 ≠ 0 := by omega
    rw [base_zero, (base_bal 0 6).1 z (z % 9) (by change z % 9 = z % 9 % 9; omega)]
    exact table ⟨z % 9,Nat.mod_lt _ (by decide)⟩ hu
  | succ n ih =>
    rw [show n.succ + 6 = n+6+1 by omega, base_step_zero, ih, base_step_zero n,
      show n + 6 + 1 = n+1+6 by omega]
    exact congrArg (E 0 0 n z + ·) (baseW_period z (n+1))

private theorem base_uniform (n z : ℕ) (hz : z % 3 ≠ 0) : |E 0 0 n z| ≤ 3 := by
  have tab : ∀ (j : Fin 6) (r : Fin 9), r.val % 3 ≠ 0 → |E 0 0 j.val r.val| ≤ 3 := by
    decide +kernel
  have hp : E 0 0 (n % 6) z = E 0 0 n z := (base_period z hz).map_mod_nat n
  rw [← hp, (base_bal 0 (n % 6)).1 z (z % 9) (by change z % 9 = z % 9 % 9; omega)]
  exact tab ⟨n % 6,Nat.mod_lt _ (by decide)⟩ ⟨z % 9,Nat.mod_lt _ (by decide)⟩
    (show z % 9 % 3 ≠ 0 by omega)

theorem base_bound (s n z : ℕ) (hz : z % 3 ≠ 0) :
    |E 0 s n z| ≤ 3 * (Nat.choose (n-1) s : ℤ) := by
  induction n generalizing s with
  | zero => rw [base_zero, abs_zero]; positivity
  | succ n ih =>
    cases s with
    | zero => simpa using base_uniform (n+1) z hz
    | succ s =>
      rw [base_step]
      cases n with
      | zero => simp [base_zero]
      | succ n =>
        refine le_trans (abs_add_le _ _) (le_trans (add_le_add (ih s) (ih (s+1))) ?_)
        simp only [Nat.succ_sub_one,Nat.choose_succ_succ,Nat.cast_add]
        exact le_of_eq (by ring)

theorem pow_bij (k z : ℕ) (hz : z % 3 ≠ 0) :
    Set.BijOn (fun i : ℕ => 2^(i+1)*z % (3^(k+1))) (↑(range (2*3^k))) (↑(units k)) := by
  have hd : 3 ∣ 3^(k+1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
  have hc : Nat.Coprime 3 z :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hz (Nat.mod_eq_zero_of_dvd h))
  have ht : Nat.Coprime 3 2 := by decide
  have ho : orderOf (2 : ZMod (3^(k+1))) = 2*3^k := by
    have hm : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hdiv : 2 ∣ orderOf (2 : ZMod (3^(k+1))) := by
      have h := orderOf_map_dvd (ZMod.castHom hd (ZMod 3)).toMonoidHom (2 : ZMod (3^(k+1)))
      change orderOf (ZMod.castHom hd (ZMod 3) 2) ∣ orderOf (2 : ZMod (3^(k+1))) at h
      rwa [map_ofNat, hm] at h
    have hsq : orderOf ((2 : ZMod (3^(k+1)))^2) = 3^k := by
      convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k using 1
      norm_num
    rw [orderOf_pow_of_dvd (by decide) hdiv] at hsq
    exact (Nat.mul_div_cancel' hdiv).symm.trans (congrArg (2 * ·) hsq)
  have hcard : (units k).card = 2*3^k := by
    have hu : units k = (range (3^(k+1))).filter (fun a => Nat.Coprime (3^(k+1)) a) := by
      ext a
      simp only [units, mem_filter, Nat.coprime_pow_left_iff (Nat.succ_pos k),
        Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ne_eq]
    rw [hu, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ Nat.prime_three, mul_comm]
  let f := fun i : ℕ => 2^(i+1)*z % (3^(k+1))
  have hmap : Set.MapsTo f (↑(range (2*3^k))) (↑(units k)) := by
    intro i _
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    dsimp only [f]
    rw [Nat.mod_mod_of_dvd _ hd]
    exact fun h => (Nat.prime_three.coprime_iff_not_dvd.mp
      ((ht.pow_right (i+1)).mul_right hc)) (Nat.dvd_of_mod_eq_zero h)
  have hinj : Set.InjOn f (↑(range (2*3^k))) := by
    intro i hi j hj hij
    change 2^(i+1)*z ≡ 2^(j+1)*z [MOD 3^(k+1)] at hij
    rw [pow_succ 2 i, pow_succ 2 j, mul_assoc, mul_assoc] at hij
    have hp := Nat.ModEq.cancel_right_of_coprime ((ht.mul_right hc).pow_left (k+1)) hij
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hp
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod (3^(k+1)))) _ _ hp
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hi
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hj
  exact ⟨hmap, hinj, Finset.surjOn_of_injOn_of_card_le f hmap hinj (by rw [hcard, card_range])⟩


def pickV (g : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x % 9 ∈ ({4,7} : Finset ℕ) then g (x/3) else 0

lemma pick_period {k : ℕ} {g : ℕ → ℤ} (hg : Bal k g) (x : ℕ) :
    pickV g x = pickV g (x % 3^(k+2)) := by
  have hd : 9 ∣ 3^(k+2) := by rw [pow_add]; exact dvd_mul_left _ _
  unfold pickV
  rw [Nat.mod_mod_of_dvd x hd]
  split
  · apply hg.1
    rw [show 3^(k+2) = 3*3^(k+1) by ring, Nat.mod_mul_right_div_self, Nat.mod_mod]
  · rfl

lemma step_pick (b z : ℕ) (g : ℕ → ℤ) :
    step b g z = pickV g (2^b*z) := by
  unfold step
  by_cases h : valid b z
  · rw [ite_eq_left h]
    unfold pickV
    unfold valid at h
    rw [ite_eq_left h]
    simp only [mem_insert, mem_singleton] at h
    exact congrArg g (by unfold nxt; omega)
  · rw [ite_eq_right h]
    unfold pickV
    unfold valid at h
    rw [ite_eq_right h]

lemma pick_sum (k : ℕ) (g : ℕ → ℤ) :
    ∑ x ∈ units (k+1), pickV g x = ∑ x ∈ units k, g x := by
  unfold pickV
  rw [← sum_filter]
  refine sum_nbij' (fun x => x/3) (fun u => 3*u+1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    simp only [units, mem_filter, mem_range, mem_insert, mem_singleton,
      show 3^(k+1+1) = 3^(k+1)*3 by ring]
    intros
    omega

lemma pow_unit (b z : ℕ) (hz : z % 3 ≠ 0) : 2^b*z % 3 ≠ 0 := by
  simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at hz ⊢
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h | h
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact hz h

lemma step_bal {k : ℕ} {g : ℕ → ℤ} (hg : Bal k g) (b : ℕ) :
    Bal (k+1) (step b g) := by
  let M := 3^(k+2)
  let f (z : ℕ) := 2^b*z % M
  have hstep (z : ℕ) : step b g z = pickV g (f z) :=
    (step_pick _ _ _).trans (pick_period hg _)
  constructor
  · intro x y he
    rw [hstep, hstep]
    exact congrArg (pickV g) (show f x = f y from Nat.ModEq.mul_left _ he)
  · have hm : ∀ x ∈ units (k+1), f x ∈ units (k+1) := by
      intro x hx
      simp only [units, mem_filter, mem_range] at hx ⊢
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      unfold f M
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
      exact pow_unit _ _ hx.2
    have hi : Set.InjOn f ↑(units (k+1)) := by
      intro x hx y hy he
      have hc : M.Coprime (2^b) :=
        ((show Nat.Coprime 3 2 by decide).pow_left (k+2)).pow_right b
      have hxy : x % M = y % M := Nat.ModEq.cancel_left_of_coprime hc he
      rwa [Nat.mod_eq_of_lt (show x < M from mem_range.mp (mem_filter.mp hx).1),
           Nat.mod_eq_of_lt (show y < M from mem_range.mp (mem_filter.mp hy).1)] at hxy
    have hi' : (units (k+1)).image f = units (k+1) :=
      eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_iff.mpr hi).ge
    calc
      _ = ∑ z ∈ units (k+1), pickV g (f z) := sum_congr rfl fun z _ => hstep z
      _ = 0 := by rw [← sum_image hi, hi', pick_sum, hg.2]

lemma orbit_sum (k z : ℕ) (hz : z % 3 ≠ 0) {g : ℕ → ℤ}
    (hg : Bal k g) (f : ℤ → ℤ) (hf : f 0 = 0) :
    (∑ i ∈ range (2*3^(k+1)), f (step (i+1) g z)) = ∑ u ∈ units k, f (g u) := by
  have H := pow_bij (k+1) z hz
  rw [← pick_sum]
  refine sum_nbij _ (fun x hx => H.1 hx) H.2.1 H.2.2 ?_
  intro a _
  rw [step_pick, pick_period hg]
  simp only [pickV]
  split <;> simp [hf]

lemma orbit_bound {k : ℕ} {g : ℕ → ℤ} (hg : Bal k g)
    (z : ℕ) (hz : z % 3 ≠ 0) (t : ℕ) (A : ℤ)
    (ha : ∀ u : ℕ, u % 3 ≠ 0 → |g u| ≤ A) :
    |∑ i ∈ range t, step (i+1) g z| ≤ (3:ℤ)^k * A := by
  let L := 2*3^(k+1)
  let a := fun i : ℕ => step (i+1) g z
  have block (x : ℕ) (hx : x % 3 ≠ 0) :
      ∑ i ∈ range L, step (i+1) g x = 0 :=
    (orbit_sum k x hx hg id rfl).trans hg.2
  have ht : ∀ m : ℕ, |∑ i ∈ range m, a i| ≤ (3:ℤ)^k * A := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m ≤ L
      · have hb : ∑ i ∈ range m, a i + ∑ i ∈ Ico m L, a i = 0 := by
          rw [sum_range_add_sum_Ico a hm]
          exact block z hz
        have h1 := abs_sum_le_sum_abs a (range m)
        have h2 := abs_sum_le_sum_abs a (Ico m L)
        rw [show (∑ i ∈ Ico m L, a i) = -(∑ i ∈ range m, a i) by omega, abs_neg] at h2
        have hs := add_le_add h1 h2
        rw [sum_range_add_sum_Ico (fun i => |a i|) hm] at hs
        have he : ∑ i ∈ range L, |a i| = ∑ u ∈ units k, |g u| :=
          orbit_sum k z hz hg abs (abs_zero)
        have hu := pow_bij k 1 (by decide)
        have hc : (units k).card = 2*3^k :=
          (card_nbij _ hu.1 hu.2.1 hu.2.2).symm.trans (card_range _)
        have hx := sum_le_sum (s := units k) (fun i hi => ha i (mem_filter.mp hi).2)
        rw [sum_const, nsmul_eq_mul, hc] at hx
        push_cast at hx
        linarith only [hs,he,hx]
      · let r := m-L
        have hpos : 0 < L := by unfold L; positivity
        have hsub := ih r (by unfold r; omega)
        have hshift : (∑ i ∈ range L, a (r+i)) = 0 := by
          rw [← block (2^r*z) (pow_unit r z hz)]
          apply sum_congr rfl
          intro i _
          dsimp only [a]
          rw [step_pick, step_pick, show r+i+1 = i+1+r by omega, pow_add, mul_assoc]
        rw [show m = r+L by unfold r; omega, sum_range_add a, hshift, add_zero]
        exact hsub
  exact ht t

lemma err_step (k s n z : ℕ) :
    E (k+1) s n z = 3 * ∑ i ∈ range n, step (i+1) (E k s (n-(i+1))) z := by
  unfold E
  conv_lhs => rhs; rw [F]
  conv_lhs => lhs; rw [F]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold step
  split <;> simp

lemma err_bal (k s n : ℕ) : Bal (k+1) (E k s n) := by
  induction k generalizing n with
  | zero => exact base_bal s n
  | succ k ih =>
    constructor
    · intro a b hab
      rw [err_step, err_step]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      exact (step_bal (ih _) _).1 a b hab
    · simp only [err_step, ← mul_sum]
      rw [sum_comm]
      rw [sum_eq_zero (fun i _ => (step_bal (ih _) (i+1)).2), mul_zero]

lemma err_pascal (k s n z : ℕ) :
    E k (s+1) (n+1) z = E k s n z + E k (s+1) n z := by
  induction k generalizing n z with
  | zero => exact base_step _ _ _
  | succ k ih =>
    rw [err_step, err_step k, err_step k, sum_range_succ, Nat.sub_self,
      show step (n+1) (E k (s+1) 0) z = 0 by cases k <;> simp [step,E,F], add_zero,
      ← mul_add, ← sum_add_distrib]
    apply congrArg ((3:ℤ)*·)
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n+1-(i+1) = n-(i+1)+1 by omega]
    simp only [step, ih]
    split <;> simp

lemma err_sum (k s n z : ℕ) :
    E k (s+1) n z = ∑ i ∈ range n, E k s i z := by
  induction n with
  | zero => cases k <;> simp [E,F]
  | succ n ih => rw [err_pascal, ih, sum_range_succ, add_comm]

lemma err_small (k s n z : ℕ) (hn : n < k+1) : E k s n z = 0 := by
  induction k generalizing n z with
  | zero =>
    have : n = 0 := by omega
    rw [this, base_zero]
  | succ k ih =>
    rw [err_step]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i _ => ?_
    simp only [step, ih (n-(i+1)) (nxt (i+1) z) (by omega), ite_self]

lemma triangle_swap (n : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range n, ∑ j ∈ range (n-(i+1)), f i j) =
    (∑ j ∈ range n, ∑ i ∈ range (n-(j+1)), f i j) := by
  have ht (i : ℕ) : range (n-(i+1)) = (range n).filter (fun j => i+j+1 < n) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  simp only [ht, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_comm i j]

lemma err_swap (k s n z : ℕ) :
    E (k+1) (s+1) n z =
    3 * ∑ j ∈ range n, ∑ i ∈ range (n-(j+1)), step (i+1) (E k s j) z := by
  rw [err_step, ← triangle_swap n (fun i j => step (i+1) (E k s j) z)]
  apply congrArg ((3:ℤ)*·)
  refine sum_congr rfl fun i _ => ?_
  unfold step
  split <;> simp_all only [err_sum, sum_const_zero]

lemma pascal_sum (k s n : ℕ) :
    (∑ j ∈ range n, if k+1 ≤ j then (Nat.choose (j-(k+1)) s : ℤ) else 0) =
      (Nat.choose (n-(k+1)) (s+1) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split
    next h =>
      rw [show n+1-(k+1) = n-(k+1)+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
      ring
    next h =>
      rw [show n+1-(k+1) = 0 by omega, show n-(k+1) = 0 by omega, add_zero]

theorem err_bound (k s n z : ℕ) (hk : k ≤ s) (hz : z % 3 ≠ 0) :
    |E k s n z| ≤ (3:ℤ)^((k+1)*(k+2)/2) * (Nat.choose (n-(k+1)) s : ℤ) := by
  induction k generalizing s n z with
  | zero =>
    simpa using base_bound s n z hz
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s =>
      by_cases hn : n = 0
      · subst n
        rw [err_small (k+1) (s+1) 0 z (by omega), abs_zero]
        positivity
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      let C := (3:ℤ)^((k+1)*(k+2)/2)
      let H := fun j : ℕ => if k+1 ≤ j then (Nat.choose (j-(k+1)) s : ℤ) else 0
      have bj (j : ℕ) (u : ℕ) (hu : u % 3 ≠ 0) : |E k s j u| ≤ C * H j := by
        unfold H
        split
        · exact ih s j u (by omega) hu
        next h =>
          rw [err_small k s j u (by omega), abs_zero, mul_zero]
      have hsum := sum_le_sum (s := range m) (fun j _ =>
        orbit_bound (err_bal k s j) z hz (m+1-(j+1)) (C * H j) (bj j))
      have hc : ∑ j ∈ range m, H j = (Nat.choose (m-(k+1)) (s+1) : ℤ) :=
        pascal_sum k s m
      rw [← mul_sum, ← mul_sum, hc] at hsum
      rw [err_swap, sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero,
        show m.succ-(k+1+1) = m-(k+1) by omega, abs_mul, abs_of_pos (by decide : (0:ℤ)<3)]
      refine le_trans (mul_le_mul_of_nonneg_left
        ((abs_sum_le_sum_abs _ _).trans hsum) (by decide : (0:ℤ) ≤ 3)) ?_
      unfold C
      rw [show (k+1+1)*(k+1+2)/2 = (k+1)*(k+2)/2 + (k+1) + 1 by
        have h : (k+1+1)*(k+1+2) = (k+1)*(k+2) + 2*(k+1) + 2 := by ring
        omega, pow_add, pow_add]
      apply le_of_eq
      ring
end MX

open Finset
namespace MX

theorem Fnonneg (k s n z : ℕ) : 0 ≤ F k s n z := by
  induction k generalizing n z with
  | zero => rw [F]; positivity
  | succ k ih =>
    rw [F]
    exact mul_nonneg (by decide) (sum_nonneg fun i _ => by split; exact ih _ _; rfl)

theorem shortError {d k s : ℕ} (hd : 0 < d) (hk : d ≤ k+1) (hs : d ≤ s+1)
    (n z : ℕ) (hz : z % 3 ≠ 0) :
    |E k s n z| ≤ (3:ℤ)^(d*(d+1)/2) * F (k+1-d) s (n-d) z := by
  induction k generalizing z n with
  | zero =>
    obtain rfl : d = 1 := by omega
    rw [Nat.sub_self, F]
    exact err_bound 0 s n z (by omega) hz
  | succ k ih =>
    by_cases ht : d = k+1+1
    · subst d
      rw [Nat.sub_self, F]
      exact err_bound (k+1) s n z (by omega) hz
    have hk' : d ≤ k+1 := by omega
    let f (i : ℕ) := step (i+1) (E k s (n-(i+1))) z
    have he : E (k+1) s n z = 3 * ∑ i ∈ range (n-d), f i := by
      rw [err_step, sum_subset (s₁:=range (n-d)) (s₂:=range n) (f:=f)
        (range_mono (Nat.sub_le n d)) (by
          intro i hi hi'
          simp only [mem_range] at hi hi'
          simp [f,step, err_small k s (n-(i+1)) _ (by omega)])]
    rw [he, abs_mul,abs_of_pos (by decide : (0:ℤ)<3),
      show k+1+1-d = k+1-d+1 by omega, F, mul_left_comm _ (3:ℤ),mul_sum (s:=range (n-d)) (a:=(3:ℤ)^(d*(d+1)/2))]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    apply sum_le_sum
    intro i hi
    unfold f step
    split
    next hv =>
      have hunit : nxt (i+1) z % 3 ≠ 0 := by
        simp only [valid, mem_insert,mem_singleton] at hv
        unfold nxt
        omega
      rw [show n-d-(i+1) = n-(i+1)-d by omega]
      exact ih hk' _ _ hunit
    · simp

end MX


namespace MX
open Finset

def trunc (K L j : ℕ) := min (min j (K-j+1)) L
def tri (d : ℕ) : ℕ := d*(d+1)/2

private theorem triNext (d : ℕ) : tri (d+1) = tri d + (d+1) := by
  unfold tri
  rw [show (d+1)*(d+1+1) = d*(d+1)+2*(d+1) by ring]
  omega

private theorem nearEdge {d L : ℕ} {x : ℝ} (hd : 2 ≤ d) (hle : d ≤ L)
    (hx : 0 ≤ x) (hs : 3^(L+4)*x ≤ 1) :
    (3:ℝ)^(tri d) * x^d ≤ 27*x^2*(1/3:ℝ)^(d-2) := by
  induction d,hd using Nat.le_induction with
  | base => norm_num [tri]
  | succ d hd ih =>
    have hr : (3:ℝ)^(d+1)*x ≤ 1/3 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
      rw [mul_right_comm, ← pow_succ]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show d+1+1 ≤ L+4 by omega)) hx).trans hs
    calc
      _ = (3^(tri d)*x^d) * (3^(d+1)*x) := by
        rw [triNext, pow_add, pow_succ x]; ring
      _ ≤ (27*x^2*(1/3:ℝ)^(d-2)) * (1/3) :=
        mul_le_mul (ih (by omega)) hr (by positivity) (by positivity)
      _ = _ := by rw [show d+1-2 = d-2+1 by omega, pow_succ (1/3:ℝ), mul_assoc]

private theorem middle {K L : ℕ} {x : ℝ} (hl : 4 ≤ L) (hk : K ≤ 3^(tri L))
    (hx : 0 ≤ x) (hs : 3^(L+4)*x ≤ 1) :
    (K:ℝ) * (3^(tri L) * x^L) ≤ 81*x^2 := by
  have he : tri L + tri L ≤ 4 + (L+4)*(L-2) := by
    have h1 : tri L + tri L ≤ L*(L+1) := by unfold tri; omega
    have h2 := congrArg ((L+4) * ·) (show L-2+2 = L by omega)
    nlinarith only [h1,h2,hl]
  have H : (K:ℝ)*3^(tri L) ≤ 81*(3^(L+4))^(L-2) := by
    calc
      _ ≤ (3:ℝ)^(tri L)*3^(tri L) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ ≤ 3^(4+(L+4)*(L-2)) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  have hpow : ((3:ℝ)^(L+4)*x)^(L-2) ≤ 1 := pow_le_one₀ (by positivity) hs
  calc
    _ = ((K:ℝ)*3^(tri L))*x^L := (mul_assoc _ _ _).symm
    _ ≤ (81*(3^(L+4))^(L-2))*x^L := mul_le_mul_of_nonneg_right H (by positivity)
    _ = 81*x^2*((3:ℝ)^(L+4)*x)^(L-2) := by
      rw [mul_pow, show x^L = x^2*x^(L-2) by rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ L)]]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hpow

private theorem sideSum (K : ℕ) (f : ℕ → ℕ)
    (hm : ∀ j ∈ Ico 2 K, f j < K) (hin : Set.InjOn f (Ico 2 K)) :
    (∑ j ∈ Ico 2 K, (1/3:ℝ)^(f j)) ≤ 3/2 := by
  have hi : (Ico 2 K).image f ⊆ Ico 0 K := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨Nat.zero_le _,hm j hj⟩
  calc
    _ = ∑ v ∈ (Ico 2 K).image f, (1/3:ℝ)^v := (sum_image hin).symm
    _ ≤ ∑ v ∈ Ico 0 K, (1/3:ℝ)^v := sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
    _ ≤ _ := (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).trans_eq
      (by norm_num)

theorem budget {K L : ℕ} {x : ℝ} (hl : 4 ≤ L) (hk : K ≤ 3^(tri L))
    (hx : 0 ≤ x) (hs : 3^(L+4)*x ≤ 1) :
    (∑ j ∈ Ico 2 K, (3:ℝ)^(tri (trunc K L j))*x^(trunc K L j)) ≤ 162*x^2 := by
  have left := sideSum K (fun j => j-2)
    (fun j hj => by have := mem_Ico.mp hj; omega)
    (by intro u hu v hv e; have := mem_Ico.mp hu; have := mem_Ico.mp hv; dsimp at e; omega)
  have right := sideSum K (fun j => K-j+1-2)
    (fun j hj => by have := mem_Ico.mp hj; omega)
    (by intro u hu v hv e; have := mem_Ico.mp hu; have := mem_Ico.mp hv; dsimp at e; omega)
  have mid : ((Ico 2 K).card:ℝ) * (3^(tri L)*x^L) ≤ 81*x^2 := by
    apply le_trans _ (middle hl hk hx hs)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)) (by positivity)
  calc
    _ ≤ ∑ j ∈ Ico 2 K, (27*x^2*(1/3:ℝ)^(j-2) + 27*x^2*(1/3:ℝ)^(K-j+1-2)
          + 3^(tri L)*x^L) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_Ico.mp hj
      by_cases h : L ≤ min j (K-j+1)
      · rw [trunc, min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      rw [trunc, min_eq_left (le_of_not_ge h)]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rcases le_total j (K-j+1) with hg|hg
      · rw [min_eq_left hg]
        exact le_add_of_le_of_nonneg (nearEdge hj'.1 (by omega) hx hs) (by positivity)
      · rw [min_eq_right hg]
        exact le_add_of_nonneg_of_le (by positivity) (nearEdge (by omega) (by omega) hx hs)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
      linarith only [mid, mul_le_mul_of_nonneg_left left (show 0 ≤ 27*x^2 by positivity),
        mul_le_mul_of_nonneg_left right (show 0 ≤ 27*x^2 by positivity)]

theorem decrease {n K d : ℕ} (h : 0 < n) (hk : K ≤ n) (hd : d ≤ K) :
    ((n-d).choose (K-d):ℝ) ≤ ((K:ℝ)/n)^d * n.choose K := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hn : 0 < n-d := by omega
    have he := Nat.add_one_mul_choose_eq (n-(d+1)) (K-(d+1))
    rw [show n-(d+1)+1 = n-d by omega, show K-(d+1)+1 = K-d by omega] at he
    have he' : ((n-d:ℕ):ℝ)*((n-(d+1)).choose (K-(d+1))) =
        ((n-d).choose (K-d):ℝ)*(K-d:ℕ) := by exact_mod_cast he
    have hr : ((K-d:ℕ):ℝ)/((n-d:ℕ):ℝ) ≤ (K:ℝ)/n := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hk' : (K:ℝ) ≤ n := by exact_mod_cast hk
      linarith only [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg d)]
    calc
      _ = ((n-d).choose (K-d):ℝ) * (((K-d:ℕ):ℝ)/((n-d:ℕ):ℝ)) := by
        rw [← mul_div_assoc, eq_div_iff (by positivity), mul_comm]
        exact he'
      _ ≤ (((K:ℝ)/n)^d * n.choose K) * ((K:ℝ)/n) :=
        mul_le_mul (ih (by omega)) hr (by positivity) (by positivity)
      _ = _ := by rw [pow_succ, mul_right_comm]

end MX


namespace MX
open Finset
noncomputable section

def depth (K L n : ℕ) : Prop := 4 ≤ L ∧ K ≤ 3^(tri L) ∧ 3^(L+4)*K ≤ n

lemma descend {K L n : ℕ} (h : depth K L n) (d : ℕ) : depth (K-d) L (n-d) := by
  refine ⟨h.1,le_trans (Nat.sub_le _ _) h.2.1,?_⟩
  rw [Nat.mul_sub]
  have := h.2.2
  have := Nat.le_mul_of_pos_left d (by positivity : 0<3^(L+4))
  omega

lemma thick {K L n : ℕ} (h : depth K L n) : K ≤ n :=
  (Nat.le_mul_of_pos_left K (by positivity : 0 < 3^(L+4))).trans h.2.2

lemma slim {K L n : ℕ} (h : depth K L n) (hn : 0 < n) :
    3^(L+4)*((K:ℝ)/n) ≤ 1 ∧ (K:ℝ)/n ≤ 1/6561 := by
  have hp : (0:ℝ) < n := by positivity
  have hx : (3:ℝ)^(L+4)*((K:ℝ)/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact_mod_cast h.2.2
  have ha : (6561:ℝ) ≤ 3^(L+4) := by
    rw [show (6561:ℝ) = 3^8 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by have := h.1; omega : 8 ≤ L+4)
  exact ⟨hx,by linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (K:ℝ)/n by positivity)]⟩

def controlled (K L : ℕ) := ∀ n z : ℕ, depth K L n → z % 3 ≠ 0 →
    ∀ k : ℕ, k ≤ K → (F k (K-k) n z:ℝ) ≤ 2*n.choose K

def charge (K n z j : ℕ) : ℝ := |(E (j-1) (K-j) n z:ℝ)|

theorem margin {K L n z j d : ℕ} (h : depth K L n) (hn : 0 < n) (hz : z % 3 ≠ 0)
    (hj : j ≤ K) (hd : 0 < d) (hle : d ≤ j) (het : d ≤ K-j+1)
    (ih : ∀ q, q < K → controlled q L) :
    charge K n z j ≤ (3:ℝ)^(tri d) * ((K:ℝ)/n)^d * (2 * n.choose K) := by
  have he := shortError (k:=j-1) (s:=K-j) hd (by omega) het n z hz
  rw [show j-1+1-d=j-d by omega] at he
  have ha : charge K n z j ≤ (3:ℝ)^(tri d) * F (j-d) (K-j) (n-d) z := by
    unfold charge tri
    exact_mod_cast he
  have hi := ih (K-d) (by omega) _ _ (descend h d) hz (j-d) (by omega)
  rw [show K-d-(j-d) = K-j by omega] at hi
  refine ha.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hi,decrease hn (thick h) (by omega : d ≤ K)]

theorem midSum {K L n z : ℕ} (h : depth K L n) (hn : 0 < n) (hz : z % 3 ≠ 0)
    (ih : ∀ q, q < K → controlled q L) :
    (∑ j ∈ Ico 2 K, charge K n z j) ≤ 324*((K:ℝ)/n)^2 * n.choose K := by
  let x := (K:ℝ)/n
  have hb := budget h.1 h.2.1 (by positivity) (slim h hn).1
  calc
    _ ≤ ∑ j ∈ Ico 2 K, (3:ℝ)^(tri (trunc K L j)) * x^(trunc K L j) * (2 * n.choose K) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj,hk⟩ := mem_Ico.mp hj
      have hl := h.1
      apply margin h hn hz hk.le _ _ _ ih <;> unfold trunc <;> omega
    _ ≤ _ := by
      rw [← sum_mul]
      unfold x
      linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (n.choose K))]

theorem telescope {K n z a b : ℕ} (ha : 0 < a) (hb : b ≤ K+1) (hab : a ≤ b) :
    |(F (b-1) (K-(b-1)) n z:ℝ) - F (a-1) (K-(a-1)) n z| ≤
      ∑ j ∈ Ico a b, charge K n z j := by
  let f (j : ℕ) : ℝ := F (j-1) (K-(j-1)) n z
  change |f b - f a| ≤ _
  rw [← sum_Ico_sub f hab]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  unfold charge E f
  rw [Int.cast_sub, Nat.add_sub_cancel, show K-(j-1)=K-j+1 by omega,show j-1+1=j by omega]

theorem dev {K L n z : ℕ} (h : depth K L n) (hp : 0 < K) (hz : z % 3 ≠ 0)
    (ih : ∀ q, q < K → controlled q L) (k : ℕ) (hk : k ≤ K) :
    |(F k (K-k) n z:ℝ) - n.choose K| ≤ 13 * ((K:ℝ)/n) * n.choose K := by
  have hn := hp.trans_le (thick h)
  let x := (K:ℝ)/n
  have edge (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ K) :
      charge K n z j ≤ 6 * x * n.choose K := by
    have he := margin h hn hz hj' (by decide : 0<1) hj (by omega) ih
    rw [show tri 1 = 1 by decide,pow_one,pow_one] at he
    unfold x
    linarith only [he]
  have he := telescope (n:=n) (z:=z) (a:=1) (b:=k+1) (by decide) (by omega : k+1≤K+1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.sub_self,Nat.sub_zero,F,Int.cast_natCast] at he
  apply he.trans
  have hsub : Ico 1 (k+1) ⊆ Ico 1 (K+1) :=
    fun _ hj => mem_Ico.mpr ⟨(mem_Ico.mp hj).1,lt_of_lt_of_le (mem_Ico.mp hj).2 (by omega)⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold charge; positivity)).trans
  have hm : (∑ j ∈ Ico 1 K, charge K n z j) ≤ charge K n z 1 + ∑ j ∈ Ico 2 K, charge K n z j := by
    by_cases ht : K = 1
    · subst K
      simp [charge]
    have he : Ico 1 K = insert 1 (Ico 2 K) := by ext j; simp; omega
    rw [he,sum_insert (by simp)]
  have hs : 324 * x^2 ≤ x := by
    have hh : x ≤ 1/6561 := (slim h hn).2
    have hxp : 0 ≤ x := by unfold x; positivity
    nlinarith
  rw [sum_Ico_succ_top (by omega : 1 ≤ K)]
  change _ ≤ 13 * x * n.choose K
  have ha := midSum h hn hz ih
  change _ ≤ 324 * x^2 * n.choose K at ha
  linarith only [hm,edge 1 le_rfl hp,edge K hp le_rfl,ha,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (n.choose K))]

theorem strong (K L : ℕ) : controlled K L := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro n z h hz k hk
    rcases Nat.eq_zero_or_pos K with he|hp
    · subst K
      obtain rfl : k=0 := by omega
      norm_num [F]
    have hd := (abs_le.mp (dev h hp hz ih k hk)).2
    have sl := (slim h (hp.trans_le (thick h))).2
    have hc := Nat.cast_nonneg (α:=ℝ) (n.choose K)
    linarith only [hd,hc,mul_le_mul_of_nonneg_right sl hc]

theorem inner {K L n z : ℕ} (h : depth K L n) (hk : 2 ≤ K) (hz : z % 3 ≠ 0) :
    |(F (K-1) 1 n z:ℝ) - F 1 (K-1) n z| ≤ 324*((K:ℝ)/n)^2 * n.choose K := by
  have hn : 0 < n := (show 0<K by omega).trans_le (thick h)
  have he := telescope (n:=n) (z:=z) (by decide : 0<2) (Nat.le_succ K) hk
  rw [show K - (K-1) = 1 by omega] at he
  exact he.trans (midSum h hn hz (fun q _ => strong q L))

end
end MX

namespace MX
open Finset FourthLift

theorem valid_unit {b z : ℕ} (h : valid b z) : nxt b z % 3 ≠ 0 := by
  simp only [valid,mem_insert,mem_singleton] at h
  unfold nxt
  omega

-- The all-even fiber argument is adapted from FourthFibreDecay, LocalBoxes.
private theorem onlyZero (n x z : ℕ) : K n x = 0 ∧ R n x = z ↔ x = 2^n*z := by
  induction n generalizing z with
  | zero => rw [show K 0 x = 0 from rfl, show R 0 x = x from rfl, pow_zero, one_mul, and_iff_right rfl]
  | succ n ih =>
    rw [visits, next, pow_succ, mul_assoc, ← ih (2*z), T]
    by_cases he : R n x % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega : R n x % 2 ≠ 1), add_zero]
      exact and_congr_right fun _ => by omega
    · rw [ite_eq_right he, ite_eq_left (by omega : R n x % 2 = 1)]
      constructor <;> rintro ⟨_,_⟩ <;> omega

private theorem sizeZero (n z : ℕ) (hz : 0 < z) :
    size (fun _ => True) 0 n z = 1 := by
  have h : fiber (fun _ => True) 0 n z = {2^n*z} := by
    ext x
    rw [FourthLift.mem,onlyZero,mem_singleton]
    exact ⟨fun hx => hx.2.2,fun hx => ⟨hx.symm ▸ (by positivity : 0 < 2^n*z),trivial,hx⟩⟩
  rw [size,h,card_singleton]

private theorem Fsplit (k s n z : ℕ) :
    F (k+1) s (n+1) z =
      3*(if valid 1 z then F k s n (nxt 1 z) else 0) + F (k+1) s n (2*z) := by
  conv_lhs => rw [F]
  conv_rhs => rhs; rw [F]
  rw [sum_range_succ',Nat.add_sub_cancel,add_comm,mul_add]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [valid,nxt,pow_succ (2:ℕ) (i+1), mul_assoc, Nat.add_sub_add_right]

private def remErr (k n z : ℕ) : ℤ :=
  ((2*3^k * size (fun _ => True) (k+1) n z:ℕ):ℤ) - F k 1 n z

private theorem errZero (k z : ℕ) : remErr k 0 z = 0 := by
  have h : F k 1 0 z = 0 := by cases k <;> simp [F]
  rw [remErr,h]
  simp [size,fiber,K]

private theorem oddErr (n z : ℕ) (hz : z % 3 ≠ 0) :
    remErr 0 n z = if n % 2 = 0 then 0 else if z % 3 = 1 then -1 else 1 := by
  induction n generalizing z with
  | zero => simp [errZero]
  | succ n ih =>
    have e := ih (2*z) (by omega)
    simp only [remErr,pow_zero,mul_one,F,Nat.choose_one_right] at e ⊢
    rw [split_size]
    by_cases h : ok 0 z 1
    · have hm := h.2.1
      rw [pow_one] at hm
      have hp : 0 < D z 1 := by rw [D,pow_one]; omega
      rw [ite_eq_left h,sizeZero _ _ hp]
      split_ifs <;> omega
    · have hm : 2*z % 3 ≠ 1 := by
        intro he
        exact h ⟨by decide, by rwa [pow_one],Or.inl rfl⟩
      rw [ite_eq_right h]
      split_ifs <;> omega

private theorem errNext (k n z : ℕ) :
    remErr (k+1) (n+1) z =
      3*(if valid 1 z then remErr k n (nxt 1 z) else 0) + remErr (k+1) n (2*z) := by
  have hv : ok (k+1) z 1 ↔ valid 1 z := by
    simp only [ok,valid,mem_insert,mem_singleton]
    omega
  unfold remErr
  rw [split_size,Fsplit,show D z 1 = nxt 1 z from rfl]
  by_cases h : valid 1 z
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (hv.mpr h)]
    push_cast
    rw [pow_succ]
    ring
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (mt hv.mp h)]
    simp

private def phase (n z : ℕ) : ℤ :=
  if n % 2 = 0 then (if z % 9 = 8 then 1 else 0)
  else (if (2*z) % 9 = 8 then 1 else 0)

private theorem phaseShift (n z : ℕ) :
    phase (n+1) z = (if valid 1 z then remErr 0 n (nxt 1 z) else 0) + phase n (2*z) := by
  by_cases h : valid 1 z
  · rw [ite_eq_left h, oddErr n _ (valid_unit h)]
    simp only [valid,mem_insert,mem_singleton,pow_one] at h
    simp only [phase,nxt,pow_one]
    split_ifs <;> omega
  · rw [ite_eq_right h,zero_add]
    simp only [valid,mem_insert,mem_singleton,pow_one] at h
    unfold phase
    split_ifs <;> omega

private theorem pairBound (n z : ℕ) (hz : z % 3 ≠ 0) : |remErr 1 n z| ≤ 3 := by
  suffices h : 3*phase n z - 3 ≤ remErr 1 n z ∧ remErr 1 n z ≤ 3*phase n z by
    rw [abs_le]
    unfold phase at h
    split_ifs at h <;> omega
  induction n generalizing z with
  | zero => rw [errZero]; unfold phase; split_ifs <;> omega
  | succ n ih =>
    have h := ih (2*z) (by omega)
    rw [errNext 0 n z,phaseShift,zero_add]
    omega

private theorem errOne (k z : ℕ) : remErr (k+1) 1 z = 0 := by
  rw [errNext k 0 z,errZero,errZero]
  simp

private theorem truncErr (k n z : ℕ) (hz : z % 3 ≠ 0) :
    |remErr (k+1) n z| ≤ 3*F k 0 (n-2) z := by
  induction k generalizing n z with
  | zero => simpa only [F,Nat.choose_zero_right,Nat.cast_one,mul_one] using pairBound n z hz
  | succ k ih =>
    induction n generalizing z with
    | zero => simp [errZero,F]
    | succ n ihn =>
      have h2 := ihn (2*z) (by omega)
      cases n with
      | zero => simp [errOne,F]
      | succ n =>
        rw [errNext]
        cases n with
        | zero =>
          rw [errOne k,errOne (k+1)]
          simp [F]
        | succ n =>
          rw [show n+1+1+1-2 = n+1 by omega,Fsplit]
          rw [show n+1+1-2 = n by omega] at h2
          by_cases h : valid 1 z
          · have h1 := ih (n+1+1) (nxt 1 z) (valid_unit h)
            rw [show n+1+1-2 = n by omega] at h1
            rw [ite_eq_left h, ite_eq_left h]
            rw [abs_le] at h1 h2 ⊢
            omega
          · rw [ite_eq_right h, ite_eq_right h]
            simpa only [mul_zero,zero_add] using h2

theorem lastError (k n z : ℕ) (hz : z % 3 ≠ 0) (_hn : 2 ≤ n) :
    |((2*3^(k+1)*FourthLift.size (fun _ => True) (k+2) n z:ℕ):ℤ) - F (k+1) 1 n z| ≤
      3 * F k 0 (n-2) z := truncErr k n z hz

end MX

namespace MX

def G (z : ℕ) : ℤ :=
  match z % 9 with
  | 1 => 1
  | 2 => 3
  | 4 => -1
  | 5 => -1
  | 7 => -3
  | 8 => 1
  | _ => 0

private theorem Gmod (z : ℕ) : G (z % 9) = G z := by simp [G]

private theorem Gpair {z r s : ℕ} (hz : z % 3 ≠ 0) (hr : 0 < r) (hrs : r < s)
    (hs : s ≤ 6) (h1 : valid r z) (h2 : valid s z) :
    G z = 7-(r:ℤ)-s := by
  have tab : ∀ a : Fin 9, ∀ b c : Fin 7, a.val % 3 ≠ 0 → 0 < b.val → b.val < c.val →
      valid b.val a.val → valid c.val a.val → G a.val = 7-(b.val:ℤ)-c.val := by
    decide +kernel
  have congrV (u : ℕ) (h : valid u z) : valid u (z % 9) := by
    have e : 2^u*(z % 9) % 9 = 2^u*z % 9 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rwa [valid, e]
  rw [← Gmod]
  exact tab ⟨z % 9, Nat.mod_lt _ (by decide)⟩ ⟨r,by omega⟩ ⟨s,by omega⟩
    (show z % 9 % 3 ≠ 0 by omega) hr hrs (congrV _ h1) (congrV _ h2)

private theorem advance (n z : ℕ) (hz : z % 3 ≠ 0) :
    E 0 1 (n+6) z = E 0 1 n z + 3 * G z := by
  induction n with
  | zero =>
    have tab : ∀ a : Fin 9, a.val % 3 ≠ 0 → E 0 1 6 a.val = 3 * G a.val := by
      decide +kernel
    rw [Nat.zero_add, base_zero, zero_add, ← Gmod z,
      (base_bal 1 6).1 z (z % 9) (by change z % 9 = z % 9 % 9; omega)]
    exact tab ⟨z % 9,Nat.mod_lt _ (by decide)⟩ (show z % 9 % 3 ≠ 0 by omega)
  | succ n ih =>
    have e : E 0 0 (n+6) z = E 0 0 n z := base_period z hz n
    rw [show n.succ+6 = n+6+1 by omega,base_step 0 (n+6),base_step 0 n,e,ih]
    ring

private theorem firstStep (n z : ℕ) (hz : z % 3 ≠ 0) :
    |2 * E 0 1 (n+1) z - G z * (n:ℤ)| ≤ 40 := by
  have per : Function.Periodic (fun m : ℕ => 2 * E 0 1 (m+1) z - G z * (m:ℤ)) 6 := by
    intro m
    dsimp only
    rw [show m+6+1 = m+1+6 by omega,advance (m+1) z hz]
    push_cast
    ring
  have tab : ∀ a : Fin 9, ∀ j : Fin 6, a.val % 3 ≠ 0 →
      |2 * E 0 1 (j.val+1) a.val - G a.val * (j.val:ℤ)| ≤ 40 := by
    decide +kernel
  have h := per.map_mod_nat n
  rw [← h, ← Gmod z, (base_bal 1 (n % 6+1)).1 z (z % 9) (by change z % 9 = z % 9 % 9; omega)]
  exact tab ⟨z % 9,Nat.mod_lt _ (by decide)⟩ ⟨n % 6,Nat.mod_lt _ (by decide)⟩
    (show z % 9 % 3 ≠ 0 by omega)

private theorem firstInt (n s z : ℕ) (hz : z % 3 ≠ 0) :
    |2 * E 0 (s+1) n z - G z * ((n-1).choose (s+1):ℤ)| ≤ 40 * ((n-2).choose s:ℤ) := by
  induction n generalizing s with
  | zero =>
    simp only [base_zero, Nat.zero_sub,Nat.choose_zero_succ,Nat.cast_zero,mul_zero,
      sub_zero,abs_zero]
    positivity
  | succ n ih =>
    cases s with
    | zero => simpa using firstStep n z hz
    | succ s =>
      cases n with
      | zero => simp [base_step,base_zero]
      | succ n =>
        cases n with
        | zero => simp [base_step,base_zero,Nat.choose_succ_succ]
        | succ n =>
          have ha := ih s
          have hb := ih (s+1)
          rw [base_step]
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at ha hb ⊢
          rw [Nat.choose_succ_succ' n s, Nat.choose_succ_succ' (n+1) (s+1),
            Nat.cast_add, Nat.cast_add]
          rw [abs_le] at ha hb ⊢
          constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem firstBias {n K z r s : ℕ} (hn : K ≤ n) (hk : 2 ≤ K) (hz : z % 3 ≠ 0)
    (hr : 0 < r) (hrs : r < s) (hs : s ≤ 6) (h1 : valid r z) (h2 : valid s z) :
    |(E 0 (K-1) n z:ℝ) - (7-(r:ℝ)-s)/2 * ((n-1).choose (K-1):ℝ)| ≤
      20 * ((n-2).choose (K-2):ℝ) := by
  have H := firstInt (n-2+2) (K-2) z hz
  rw [Nat.sub_add_cancel (hk.trans hn)] at H
  rw [show K-2+1 = K-1 by omega, Gpair hz hr hrs hs h1 h2, abs_le] at H
  have aux : -(40 * ((n-2).choose (K-2):ℝ)) ≤
      2*(E 0 (K-1) n z:ℝ) - (7-(r:ℝ)-s)*((n-1).choose (K-1):ℝ) ∧
      2*(E 0 (K-1) n z:ℝ) - (7-(r:ℝ)-s)*((n-1).choose (K-1):ℝ) ≤
      40 * ((n-2).choose (K-2):ℝ) := by exact_mod_cast H
  rw [abs_le]
  constructor <;> linarith only [aux.1,aux.2]

end MX


namespace MX

theorem finish {K n z : ℕ} (hk : 2 ≤ K) (hn : K ≤ n) (hz : z % 3 ≠ 0) (g : ℝ)
    (hfirst : |(E 0 (K-1) n z:ℝ) - g * ((n-1).choose (K-1):ℝ)| ≤
      20 * ((n-2).choose (K-2):ℝ))
    (hmiddle : |(F (K-1) 1 n z:ℝ) - F 1 (K-1) n z| ≤ 324*((K:ℝ)/n)^2 * n.choose K)
    (hlast : (F (K-2) 0 (n-2) z:ℝ) ≤ 2*((n-2).choose (K-2):ℝ)) :
    |(((2*3^(K-1)*FourthLift.size (fun _=> True) K n z:ℕ):ℝ) / (n.choose K:ℝ)) -
      1 - g*((K:ℝ)/n)| ≤ 400*((K:ℝ)/n)^2 := by
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hC : (0:ℝ) < n.choose K := by exact_mod_cast Nat.choose_pos hn
  have he := Nat.add_one_mul_choose_eq (n-1) (K-1)
  rw [Nat.sub_add_cancel hn0, Nat.sub_add_cancel (by omega : 1 ≤ K)] at he
  have hq : ((n-1).choose (K-1):ℝ) = ((K:ℝ)/n) * n.choose K := by
    rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm, mul_comm (K:ℝ)]
    exact_mod_cast he
  have hd := decrease hn0 hn hk
  have hl := lastError (K-2) n z hz (by omega)
  rw [show K-2+1=K-1 by omega,Nat.sub_add_cancel hk] at hl
  let X : ℝ := ((2*3^(K-1)*FourthLift.size (fun _ => True) K n z : ℕ):ℝ)
  have hbound : |X - F (K-1) 1 n z| ≤ 3*(F (K-2) 0 (n-2) z:ℝ) := by
    unfold X
    exact_mod_cast hl
  rw [E,zero_add, Nat.sub_add_cancel (by omega : 1 ≤ K), show F 0 K n z = (n.choose K:ℤ) from rfl, hq] at hfirst
  push_cast at hfirst
  have hnon : 0 ≤ ((K:ℝ)/n)^2 * n.choose K := by positivity
  change |X / (n.choose K:ℝ) - 1 - g*((K:ℝ)/n)| ≤ _
  rw [show X / (n.choose K:ℝ) - 1 - g*((K:ℝ)/n) =
    (X - n.choose K - g*((K:ℝ)/n) * n.choose K) / n.choose K by
      field_simp, abs_div, abs_of_pos hC]
  apply (div_le_iff₀ hC).mpr
  rw [abs_le] at hbound hfirst hmiddle ⊢
  constructor <;> linarith only [hbound,hfirst,hmiddle,hlast,hd,hnon]

end MX

open MX FourthLift
theorem Conjectures.Collatz.InverseEndpointBias : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let F : ℕ → ℕ → ℕ → ℕ := fun s l z => ((Finset.Icc 1 (2 ^ l * z)).filter (fun x => Tn l x = z ∧ ((Finset.range l).filter (fun j => Tn j x % 2 = 1)).card = s)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n k L z r s : ℕ, 2 ≤ k → 4 ≤ L → k ≤ 3 ^ (L * (L + 1) / 2) → 3 ^ (L + 4) * k ≤ n → z % 3 ≠ 0 → 0 < r → r < s → s ≤ 6 → 2 ^ r * z % 9 ∈ ({4, 7} : Finset ℕ) → 2 ^ s * z % 9 ∈ ({4, 7} : Finset ℕ) → let x : ℝ := (k : ℝ) / (n : ℝ); |((q k * F k n z : ℕ) : ℝ) / (Nat.choose n k : ℝ) - 1 - (7 - (r : ℝ) - (s : ℝ)) / 2 * x| ≤ 400 * x ^ 2)) := by
  classical
  dsimp only
  intro n k L z r s hk hl hkm hn hz hr hrs hs h1 h2
  have h : depth k L n := ⟨hl,hkm,hn⟩
  have hd := strong (k-2) L (n-2) z (descend h 2) hz (k-2) le_rfl
  rw [Nat.sub_self] at hd
  have he := finish hk (thick h) hz _ (firstBias (thick h) hk hz hr hrs hs h1 h2)
    (inner h hk hz) hd
  have eq : size (fun _=>True) k n z =
      ((Finset.Icc 1 (2^n*z)).filter (fun x => R n x = z ∧ K n x = k)).card := by
    unfold size fiber
    congr 1
    ext x
    simp only [Finset.mem_filter,true_and,and_comm]
  rw [eq] at he
  exact he
