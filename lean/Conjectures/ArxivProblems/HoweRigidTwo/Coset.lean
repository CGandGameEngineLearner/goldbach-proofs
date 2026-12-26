import Conjectures.ArxivProblems.HoweRigidTwo.Band08

/-!
A coset of a subgroup of odd order can realize at most one of the
two roots of unity at each odd prime. Hence the forbidden lifts for BOTH
signs constitute just one class modulo the prime square.
-/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.SieveCoset
open OldPowerImage NeighbourClass MasterCrt

variable {Q r a b A E : ℕ} {H : Subgroup (ZMod Q)ˣ} {x : (ZMod Q)ˣ}

theorem power_image_odd {S : Finset ℕ} (hS : Primes S) (hE : 0 < E)
    (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    (K : Subgroup (ZMod (modulus S))ˣ) :
    powers (powerImage K E) E := by
  letI : NeZero (modulus S) := ⟨(MasterLaw.squarefree hS).ne_zero⟩
  have hh := HitExponent.label S hS E hE ht
  let m := Monoid.exponent (ZMod (modulus S))ˣ
  have hm : 0 < m := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hd : m ∣ E * oddPart m := by
    calc
      m = 2^m.factorization 2 * oddPart m := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
      _ ∣ E * oddPart m := mul_dvd_mul hh dvd_rfl
  constructor
  · intro y hy
    obtain ⟨z,_,hz⟩ := (mem_powerImage_iff K E y).mp hy
    exact ⟨z,hz⟩
  · refine ⟨oddPart m,oddPart_odd hm,?_⟩
    intro y hy
    obtain ⟨z,_,rfl⟩ := (mem_powerImage_iff K E y).mp hy
    rw [← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent z).trans hd)

theorem common_power (h : oddOrder H) (ha : meets a H x A) (hb : meets b H x A) :
    ∃ n : ℕ, Odd n ∧ a^n ≡ b^n [MOD Q] := by
  obtain ⟨n,hn,hg⟩ := h
  have aux (c : ℕ) (hc : meets c H x A) :
      (↑(c^n) : ZMod Q) * (↑(x^A) : ZMod Q)^n = (-1)^n := by
    obtain ⟨y,hy,he⟩ := hc
    have hh := congrArg (fun u : ZMod Q => u^n) (eq_neg_of_add_eq_zero_left he)
    rw [mul_pow,← Units.val_pow_eq_pow_val,mul_pow,hg _ hy,mul_one,
      Units.val_pow_eq_pow_val] at hh
    rw [Nat.cast_pow]
    exact hh
  exact ⟨n,hn,(ZMod.natCast_eq_natCast_iff _ _ _).mp
    ((IsUnit.pow n (x^A).isUnit).mul_right_cancel ((aux a ha).trans (aux b hb).symm))⟩

private theorem root_pow {n : ℕ} (hn : Odd n) (ha : a^2 ≡ 1 [MOD r]) :
    a^n ≡ a [MOD r] := by
  obtain ⟨k,hk⟩ := hn
  rw [hk,pow_succ,pow_mul]
  simpa using (ha.pow k).mul_right a

theorem roots_unique (hp : Nat.Prime r) (hr : 2 < r)
    (ha : a^2 ≡ 1 [MOD r^2]) (hb : b^2 ≡ 1 [MOD r^2])
    (he : a ≡ b [MOD r]) : a ≡ b [MOD r^2] := by
  have hc : r.Coprime (a+b) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hdiv : r ∣ 2*b := by
      rw [two_mul]
      exact Nat.modEq_zero_iff_dvd.mp ((he.add_right b).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    have hrb := (hp.dvd_mul.mp hdiv).resolve_left (fun h => hr.not_ge (Nat.le_of_dvd (by decide) h))
    have hzero := (Nat.modEq_zero_iff_dvd.mpr hrb).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hzero
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((hb.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).symm.trans hzero))
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2).gcd_eq_one
  rw [show (a+b)*a = a^2+a*b by ring,show (a+b)*b = b^2+a*b by ring]
  exact (ha.trans hb.symm).add_right _

theorem unique_lift (hp : Nat.Prime r) (hr : 2 < r) (hd : r ∣ Q)
    (h : oddOrder H) (ha : meets a H x A) (hb : meets b H x A)
    (ha' : 1 < a) (hb' : 1 < b) (hsa : r^2 ∣ a^2-1) (hsb : r^2 ∣ b^2-1) :
    a ≡ b [MOD r^2] := by
  have ha₂ := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a ha'.le)).mpr hsa).symm
  have hb₂ := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 b hb'.le)).mpr hsb).symm
  obtain ⟨n,hn,hpow⟩ := common_power h ha hb
  have hrr : r ∣ r^2 := dvd_pow_self _ (by decide)
  exact roots_unique hp hr ha₂ hb₂ ((root_pow hn (ha₂.of_dvd hrr)).symm.trans
    ((hpow.of_dvd hd).trans (root_pow hn (hb₂.of_dvd hrr))))

end RigidTwo.SieveCoset
