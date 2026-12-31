import Conjectures.TriangleLogSaving.Eg05.Frequency
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Fourier

variable {K L Q N : ℕ} [NeZero L]

def centers (L Q : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun u => addOrderOf u ≤ Q

def window (L N : ℕ) : Finset ℤ :=
  Icc (-((L/N : ℕ):ℤ)) ((L/N : ℕ):ℤ)

def Major (Q N : ℕ) (t : ZMod L) : Prop :=
  ∃ u : ZMod L, addOrderOf u ≤ Q ∧ ∃ z : ℤ, z.natAbs*N ≤ L ∧ t = u+z

def arcs (L Q N : ℕ) [NeZero L] : Finset (ZMod L) := univ.filter (Major Q N)

@[simp] lemma mem_centers (u : ZMod L) : u ∈ centers L Q ↔ addOrderOf u ≤ Q := by
  simp [centers]
@[simp] lemma mem_arcs (u : ZMod L) : u ∈ arcs L Q N ↔ Major Q N u := by simp [arcs]

omit [NeZero L] in
lemma mem_window (hN : 0 < N) (z : ℤ) :
    z ∈ window L N ↔ z.natAbs*N ≤ L := by
  rw [← Nat.le_div_iff_mul_le hN,window,mem_Icc]
  omega

omit [NeZero L] in
lemma window_card (_hN : 0 < N) (hl : N ≤ L) :
    (window L N).card * N ≤ 3*L := by
  rw [window,Int.card_Icc,show ((((L/N:ℕ):ℤ)+1 - -((L/N:ℕ):ℤ))).toNat = 2*(L/N)+1 by omega]
  rw [Nat.add_mul, Nat.mul_assoc,one_mul]
  have := Nat.div_mul_le_self L N
  omega

omit [NeZero L] in
lemma order_test {u : ZMod L} {q : ℕ} :
    addOrderOf u ∣ q ↔ (q : ZMod L)*u = 0 := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]

omit [NeZero L] in
lemma order_diff {u v : ZMod L} {q r : ℕ} (hu : addOrderOf u ∣ q)
    (hv : addOrderOf v ∣ r) : addOrderOf (u-v) ∣ q*r := by
  rw [order_test, Nat.cast_mul, mul_sub]
  have hu' := order_test.mp hu
  have hv' := order_test.mp hv
  rw [mul_assoc,mul_left_comm,hu',mul_assoc,hv',mul_zero,mul_zero,sub_zero]

omit [NeZero L] in
lemma order_scale {u : ZMod L} (m : ℕ) :
    addOrderOf ((m : ZMod L)*u) ∣ addOrderOf u := by
  rw [order_test, mul_left_comm, order_test.mp (dvd_refl (addOrderOf u)), mul_zero]

omit [NeZero L] in
lemma order_cancel {u : ZMod L} {m : ℕ} (hm : (addOrderOf u).Coprime m)
    (hu : (m : ZMod L)*u = 0) : u = 0 := by
  have h : addOrderOf u = 1 := Nat.eq_one_of_dvd_one
    (by rw [← hm.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) (order_test.mpr hu))
  simpa using order_test.mp (show addOrderOf u ∣ 1 by rw [h])

omit [NeZero L] in
lemma near_zero {z : ℤ} (h : z.natAbs < L) (he : (z : ZMod L) = 0) : z = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    (by simpa using h)

lemma major_of_approx {t : ZMod L} (q : ℕ) (a : ℤ) (hq : 0 < q) (hQ : q ≤ Q)
    (hL : q ∣ L) (hp : |(q:ℤ)*t.val - a*L| * (N:ℤ) ≤ (L:ℤ)) :
    Major Q N t := by
  obtain ⟨k,hk⟩ := hL
  let u : ZMod L := (a:ZMod L)*k
  have hu : (q : ZMod L)*u = 0 := by
    unfold u
    rw [mul_left_comm,← Nat.cast_mul,← hk,ZMod.natCast_self,mul_zero]
  refine ⟨u,(Nat.le_of_dvd hq (order_test.mpr hu)).trans hQ,(t.val:ℤ)-a*k,?_,?_⟩
  · have he : (q:ℤ)*t.val - a*L = (q:ℤ)*((t.val:ℤ)-a*k) := by
      have hk' : (L:ℤ) = q*(k:ℤ) := by exact_mod_cast hk
      rw [hk']; ring
    rw [he,abs_mul,abs_of_nonneg (Int.natCast_nonneg q),mul_assoc] at hp
    have hp' : |(t.val:ℤ)-a*k| * (N:ℤ) ≤ L :=
      (le_mul_of_one_le_left (by positivity) (show (1:ℤ) ≤ q by omega)).trans hp
    rw [← Int.natCast_natAbs] at hp'
    exact_mod_cast hp'
  · simp [u]

lemma order_card {q : ℕ} (hq : 0 < q) (S : Finset (ZMod L))
    (h : ∀ u ∈ S, addOrderOf u ∣ q) : S.card ≤ q := by
  have hd (u) (hu : u ∈ S) : L ∣ u.val*q := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm]
    exact order_test.mp (h _ hu)
  have hl := NeZero.pos L
  have hc : S.card ≤ (range q).card := by
    apply card_le_card_of_injOn (fun u : ZMod L => u.val*q/L)
    · intro u _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr
        (by rw [mul_comm q L]; exact Nat.mul_lt_mul_of_pos_right u.val_lt hq))
    · intro u hu v hv e
      have eq := congrArg (fun t : ℕ => t*L) e
      change u.val*q/L*L = v.val*q/L*L at eq
      rw [Nat.div_mul_cancel (hd _ hu),Nat.div_mul_cancel (hd _ hv)] at eq
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hq eq)
  rwa [card_range] at hc

lemma center_card : (centers L Q).card ≤ Q^2 := by
  let S := centers L Q
  have ht : (∑ _u ∈ S, (1:ℕ)) =
      ∑ q ∈ Icc 1 Q, ∑ _u ∈ S.filter (fun u => addOrderOf u = q), (1 : ℕ) :=
    (sum_fiberwise_of_maps_to (s := S) (t := Icc 1 Q)
      (g := fun u : ZMod L => addOrderOf u)
      (fun u h => mem_Icc.mpr ⟨addOrderOf_pos u,(mem_centers (Q:=Q) u).mp h⟩)
      (fun _ => (1:ℕ))).symm
  calc
    _ = ∑ _u ∈ S, (1:ℕ) := by simp [S]
    _ ≤ ∑ _q ∈ Icc 1 Q, Q := by
      rw [ht]
      refine sum_le_sum fun q hq => ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact (order_card (mem_Icc.mp hq).1 _ (fun u hu =>
        dvd_of_eq (mem_filter.mp hu).2)).trans (mem_Icc.mp hq).2
    _ = _ := by simp [sq]

lemma arc_cover (hN : 0 < N) :
    arcs L Q N = (centers L Q ×ˢ window L N).image fun p => p.1 + (p.2 : ZMod L) := by
  ext t
  simp [Major,mem_window hN,eq_comm, and_assoc, ← exists_and_left]

lemma arc_card (hN : 0 < N) (hl : N ≤ L) :
    (arcs L Q N).card * N ≤ Q^2*(3*L) := by
  rw [arc_cover hN]
  refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
  rw [card_product,mul_assoc]
  exact Nat.mul_le_mul center_card (window_card hN hl)

end EG05.Fourier
end
