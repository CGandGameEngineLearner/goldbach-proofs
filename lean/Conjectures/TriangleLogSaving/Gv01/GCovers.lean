import Conjectures.TriangleLogSaving.Gv01.GPeriodic
import Mathlib.Data.Nat.ModEq

namespace GV01

private def okWheel (p : ℕ) : Bool :=
  decide (2 < p ∧ p < 4900 ∧ p.gcd 2 = 1 ∧ xoff p < p ∧ yoff p < p ∧
    (16000057+2*xoff p) % p = 0 ∧ (2*yoff p) % p = 23999999 % p)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem verifyWheel : wheel.all okWheel = true := by decide +kernel

theorem wheel_spec (p : ℕ) (hp : p ∈ wheel) :
    2 < p ∧ p < 4900 ∧ p.gcd 2 = 1 ∧ xoff p < p ∧ yoff p < p ∧
      16000057+2*xoff p ≡ 0 [MOD p] ∧ 2*yoff p ≡ 23999999 [MOD p] := by
  have h := List.all_eq_true.mp verifyWheel p hp
  unfold okWheel at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨h1,h2,h3,h4,h5,Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h6),h7⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem verifyCoverage :
    ((mark (fun _ => 0) 4900 wheel ||| mask 0 4900 2 ||| (2^2-1)) % 2^4900) = 2^4900-1 := by
  decide +kernel

private theorem coverage {q : ℕ} (hq : 2 < q) (hb : q < 4900) (ho : q % 2 = 1) :
    ∃ p ∈ wheel, p ∣ q := by
  have hm := congrArg (fun z : ℕ => z.testBit q) verifyCoverage
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one] at hm
  have he : ¬(mask 0 4900 2).testBit q = true := by
    rw [mask_test (by decide : 0 < 2) hb, ho]
    decide
  have ht : ¬q < 2 := by omega
  simp [hb, he, ht] at hm
  obtain ⟨p,hp,h⟩ := (mark_test (off := fun _ => 0) (ps := wheel)
    (fun r hr => by have := (wheel_spec r hr).1; omega) hb).mp hm
  exact ⟨p,hp,Nat.dvd_of_mod_eq_zero h⟩

theorem prime_iff_wheel {n : ℕ} (hl : 4900 ≤ n) (hu : n < 4900^2) (ho : n % 2 = 1) :
    n.Prime ↔ ¬∃ p ∈ wheel, p ∣ n := by
  constructor
  · rintro hn ⟨p,hp,hd⟩
    obtain ⟨ha,hb,_⟩ := wheel_spec p hp
    have := (Nat.prime_def_lt.mp hn).2 p (by omega) hd
    omega
  · intro h
    by_contra hn
    have hd := Nat.minFac_dvd n
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hq : n.minFac % 2 = 1 := by
      rcases hp.eq_two_or_odd with he|he
      · rw [he] at hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      · exact he
    have hb : n.minFac < 4900 := by
      by_contra! he
      exact (not_lt.mpr (Nat.pow_le_pow_left he 2))
        ((Nat.minFac_sq_le_self (by omega) hn).trans_lt hu)
    obtain ⟨p,hp',hpd⟩ := coverage (by have := hp.two_le; omega) hb hq
    exact h ⟨p,hp',dvd_trans hpd hd⟩

end GV01
