import Conjectures.OddPerfect.UpwardOrderUnconditional.MDPacking

/-! Removing a fixed collection of primes from a cyclotomic value.
If p divides the index, its valuation is at most one. Otherwise the
index divides p - 1. This gives unconditional cases beyond S = ∅. -/
namespace UpwardOrder.MD
open Finset Polynomial
open scoped Classical
noncomputable section
variable {x p d : ℕ}

theorem phi_dvd_iff (d x p : ℕ) :
    p ∣ phiVal d x ↔ (cyclotomic d (ZMod p)).IsRoot (x : ZMod p) := by
  have hc := cyclotomic.eval_apply (x : ℤ) d (Int.castRingHom (ZMod p))
  simp only [map_natCast,Int.coe_castRingHom] at hc
  rw [IsRoot.def,hc,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := (cyclotomic d ℤ).eval (x : ℤ)))

theorem phi_order {d x p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (h : p ∣ phiVal d x) :
    (x : ZMod p) ^ d = 1 ∧ (x : ZMod p) ≠ 0 := by
  have rt := (phi_dvd_iff d x p).mp h
  have hu := (Polynomial.dvd_iff_isRoot.mpr rt).trans
    (cyclotomic.dvd_X_pow_sub_one d (ZMod p))
  have hh := Polynomial.dvd_iff_isRoot.mp hu
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] at hh
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hh,?_⟩
  intro hz
  rw [hz,zero_pow (by omega)] at hh
  exact zero_ne_one hh

theorem phi_order_dvd {d x p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (h : p ∣ phiVal d x) (hnd : ¬p ∣ d) : d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (d : ZMod p) := ⟨fun he => hnd ((ZMod.natCast_eq_zero_iff _ _).mp he)⟩
  have ht := (isRoot_cyclotomic_iff.mp ((phi_dvd_iff d x p).mp h)).eq_orderOf
  have hh := (phi_order hd hp h).2
  exact ht ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hh)

theorem div_product {k : ℕ} (hkd : k ∣ d) (hlt : k < d) (hx : 1 < x) :
    (x^k - 1) * phiVal d x ∣ x^d - 1 := by
  have hv := map_dvd (evalRingHom (x : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hkd,hlt⟩))
  simp only [coe_evalRingHom, eval_mul, eval_sub, eval_X, eval_one, eval_pow] at hv
  have ha (a : ℕ) : ((x : ℤ)^a - 1).natAbs = x^a - 1 := by
    rw [← Int.natAbs_neg, neg_sub]
    simpa using Int.natAbs_natCast_sub_natCast_of_le
      (show 1 ≤ x^a from Nat.one_le_pow a x (by omega))
  have hr := Int.natAbs_dvd_natAbs.mpr hv
  rw [Int.natAbs_mul,ha,ha] at hr
  exact hr

theorem index_val {x d p : ℕ} (hx : 1 < x) (hd : 1 < d)
    (ho : Odd d) (hp : p.Prime) (hpd : p ∣ d) :
    (phiVal d x).factorization p ≤ 1 := by
  by_cases hdv : p ∣ phiVal d x
  · let : Fact p.Prime := ⟨hp⟩
    have hp' := hp.one_lt
    have hop := ho.of_dvd_nat hpd
    obtain ⟨hxpow,_⟩ := phi_order hd hp hdv
    obtain ⟨k,hk⟩ := hpd
    rw [mul_comm] at hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
    have hlt : k < d := by
      rw [hk]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp' hk0
    have hkr : (x : ZMod p)^k = 1 := by
      rw [hk,pow_mul] at hxpow
      rwa [ZMod.pow_card] at hxpow
    have hkn : 1 < x^k := one_lt_pow₀ hx hk0.ne'
    have hs : p ∣ x^k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hkn.le, Nat.cast_pow, Nat.cast_one,
        hkr,sub_self]
    have hnot : ¬ p ∣ x^k := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_pow,hkr]
      exact one_ne_zero
    have hm : (x^d - 1).factorization p =
        (x^k - 1).factorization p + p.factorization p := by
      rw [hk,pow_mul]
      have h := Nat.multiplicity_pow_sub_pow hop hkn hs hnot hp.ne_zero
      simpa only [Nat.factorization_def _ hp,one_pow] using h
    rw [hp.factorization_self] at hm
    have hdiv := div_product (show k ∣ d from ⟨p,hk⟩) hlt hx
    have hφ : (phiVal d x) ≠ 0 :=
      (lt_of_le_of_lt (Nat.zero_le _) (sub_one_lt_natAbs_cyclotomic_eval hd hx.ne')).ne'
    have hk' := (Nat.sub_pos_of_lt hkn).ne'
    have hdd := (Nat.sub_pos_of_lt (one_lt_pow₀ hx (show d ≠ 0 by omega))).ne'
    have le := (Nat.factorization_le_iff_dvd (mul_ne_zero hk' hφ) hdd).mpr hdiv p
    rw [Nat.factorization_mul hk' hφ,Finsupp.add_apply,hm] at le
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hdv]
    omega

theorem part_bound {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (hx : 1 < x) (hd : 1 < d) (ho : Odd d)
    (avoid : ∀ p ∈ S, ¬ d ∣ p-1) :
    part S (phiVal d x) ≤ ∏ p ∈ S, p := by
  unfold part
  refine prod_le_prod ?_
  intro p hm
  refine (Nat.pow_le_pow_right (pr p hm).pos (j := 1) ?_).trans (pow_one p).le
  by_cases h : p ∣ phiVal d x
  · have hp := pr p hm
    exact index_val hx hd ho hp (by
      by_contra he
      exact avoid p hm (phi_order_dvd hd hp h he))
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    omega

end
end UpwardOrder.MD
#print axioms UpwardOrder.MD.index_val
#print axioms UpwardOrder.MD.part_bound
