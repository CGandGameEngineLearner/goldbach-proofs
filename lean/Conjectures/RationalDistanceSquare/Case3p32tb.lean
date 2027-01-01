import Mathlib

namespace CornerSlope

private theorem twoTest {D C Y : ℤ} (ho : D % 2 = 1)
    (hc : IsCoprime C D) (hy : (Y : ZMod D.natAbs)^2 = 2*(C : ZMod D.natAbs)^2) :
    D % 8 = 1 ∨ D % 8 = 7 := by
  have ha := Int.natCast_natAbs D
  have hn : Odd D.natAbs := Nat.odd_iff.mpr (by omega)
  obtain ⟨u,v,hu⟩ := hc
  have hd : (D : ZMod D.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr Int.natAbs_dvd_self
  have hz := congrArg (fun a : ℤ => (a : ZMod D.natAbs)) hu
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, hd, mul_zero, add_zero] at hz
  have hs : IsSquare ((2:ℤ) : ZMod D.natAbs) := by
    refine ⟨(u : ZMod D.natAbs) * Y, ?_⟩
    rw [← sq, mul_pow, hy]
    push_cast
    calc
      _ = 2 * ((u : ZMod D.natAbs) * C)^2 := by rw [hz]; ring
      _ = _ := by ring
  by_contra h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (a:=2) _ hs
  rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

private theorem slope {P Q Y k d : ℤ}
    (hp : Odd P) (hc : IsCoprime P Q) (hd : ¬ 5 ∣ 2*Q-k*P)
    (he : IsCoprime d (2*Q-k*P))
    (hk : (5*k^2-8*k-20)^2+(k^2-16)^2 = 2*(5*d)^2)
    (hy : (5*Q^2-4*P*Q-5*P^2)^2+(Q^2-4*P^2)^2 = Y^2)
    (ho : k % 2 = 1) : (2*Q-k*P) % 8 = 1 ∨ (2*Q-k*P) % 8 = 7 := by
  let D := 2*Q-k*P
  have hp' := Int.odd_iff.mp hp
  have hc2 : IsCoprime (2:ℤ) P :=
    (show Prime (2:ℤ) by rw [Int.prime_iff_natAbs_prime]; decide).coprime_iff_not_dvd.mpr (by omega)
  have hc5 : IsCoprime (5:ℤ) D :=
    (show Prime (5:ℤ) by rw [Int.prime_iff_natAbs_prime]; decide).coprime_iff_not_dvd.mpr hd
  have hpc : IsCoprime P D := by
    rw [show D = 2*Q + (-k)*P by dsimp [D]; ring]
    exact (hc2.symm.mul_right hc).add_mul_right_right _
  apply twoTest (D:=D) (Y:=4*Y) (C:=5*d*P^2) _ ((hc5.mul_left he).mul_left hpc.pow_left)
  · have h0 : (D : ZMod D.natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr Int.natAbs_dvd_self
    unfold D at h0 ⊢
    push_cast at h0 ⊢
    let R := ZMod (2*Q-k*P).natAbs
    have ht : 2*(Q : R) = k*P := sub_eq_zero.mp h0
    have h1 := congrArg (fun a : ℤ => (a : R)) hy
    have h2 := congrArg (fun a : ℤ => (a : R)) hk
    push_cast at h1 h2
    calc
      _ = (5*(2*(Q:R))^2-4*(2*P)*(2*Q)-5*(2*P)^2)^2+
            ((2*Q)^2-4*(2*P)^2)^2 := by linear_combination -16*h1
      _ = _ := by rw [ht]; linear_combination (P:R)^4*h2
  · dsimp [D]
    rw [Int.sub_emod, Int.mul_emod k, ho, hp']
    omega

private theorem force {P Q Y : ℤ} (hp : Odd P) (hq : Odd Q) (hc : IsCoprime P Q)
    (hd : ¬5 ∣ P-Q) (he : ¬5 ∣ P+Q)
    (hy : (5*Q^2-4*P*Q-5*P^2)^2+(Q^2-4*P^2)^2 = Y^2) : 7 ∣ 2*Q+3*P := by
  by_contra h
  have ha := slope (k:=3) (d:=1) hp hc (by omega) ⟨1,0,by ring⟩ (by norm_num) hy (by norm_num)
  have hb := slope (k:=-3) (d:=7) hp hc (by omega)
    ((show Prime (7:ℤ) by rw [Int.prime_iff_natAbs_prime]; decide).coprime_iff_not_dvd.mpr (by omega))
    (by norm_num) hy (by norm_num)
  have hp' := Int.odd_iff.mp hp
  have hq' := Int.odd_iff.mp hq
  omega

private theorem nocollapse {P Q : ℤ} (hc : IsCoprime P Q)
    (ht : 5 ∣ Q^2-4*P^2+(4*Q^2-P^2)-4*P*Q ∨ 5 ∣ Q^2-4*P^2)
    (h : 5 ∣ Q^2-P^2) : False := by
  have hp : Prime (5:ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hpq : 5 ∣ P ∨ 5 ∣ Q := by
    rcases ht with ht|ht
    · rw [mul_assoc 4 P Q] at ht
      exact hp.dvd_or_dvd (show 5 ∣ P*Q by omega)
    · exact Or.inl (hp.dvd_of_dvd_pow (show 5 ∣ P^2 by omega))
  have hh : 5 ∣ P ∧ 5 ∣ Q := by
    rcases hpq with hpq|hpq
    · have := dvd_pow hpq (by decide : 2 ≠ 0)
      exact ⟨hpq,hp.dvd_of_dvd_pow (show 5 ∣ Q^2 by omega)⟩
    · have := dvd_pow hpq (by decide : 2 ≠ 0)
      exact ⟨hp.dvd_of_dvd_pow (show 5 ∣ P^2 by omega),hpq⟩
  obtain ⟨a,b,hab⟩ := hc
  have hd := dvd_add (dvd_mul_of_dvd_right hh.1 a) (dvd_mul_of_dvd_right hh.2 b)
  rw [hab] at hd
  omega

end CornerSlope

theorem Conjectures.RationalDistanceSquare.Case3p32tb : (by
  classical
  exact (
    ∀ P Q : ℤ, 0 < P → P < Q → Odd P → Odd Q → Int.gcd P Q = 1 →
      let h := 4*P*Q
      let b := Q^2-4*P^2
      let c := 4*Q^2-P^2
      let t := b+c-h
      c < h → h.natAbs.primeFactors.card = 3 →
      Int.gcd h b = 1 → Int.gcd h c = 1 → Nat.gcd (Int.gcd t b) (b+c).natAbs = 1 →
      (5 ∣ (b+c) ∧ ((5 ∣ t ∧ ¬ 5 ∣ b) ∨ (5 ∣ b ∧ ¬ 5 ∣ t))) → 25080 ∣ b+c → Int.gcd t b ∣ 161 → Int.gcd t c ∣ 161 →
      (∀ p : ℕ, Nat.Prime p → (p:ℤ) ∣ P*Q →
              IsSquare (26 : ZMod p) ∧ IsSquare (41 : ZMod p)) →
      IsSquare (t^2+b^2) → ¬ IsSquare (t^2+c^2))) := by
  intro P Q _ _ hP hQ hG h b c t _ _ _ _ _ h5 _ _ _ _ h1 h2
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hG
  have hn := CornerSlope.nocollapse hc (h5.2.imp And.left And.left)
  have hl : ¬5 ∣ P-Q := fun hv => hn (by
    rw [sq_sub_sq, show Q-P = -(P-Q) by ring]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr hv) _)
  have hr : ¬5 ∣ P+Q := fun hv => hn (by
    rw [sq_sub_sq, add_comm Q P]
    exact dvd_mul_of_dvd_left hv _)
  obtain ⟨y,hy⟩ := h1
  obtain ⟨z,hz⟩ := h2
  dsimp [t,b,c,h] at hy hz
  have hL := CornerSlope.force (Y:=y) hP hQ hc hl hr (by linear_combination hy)
  have hQ' : Odd (-P) := by rw [Int.odd_iff]; have := Int.odd_iff.mp hP; omega
  have hR := CornerSlope.force (Y:=z) hQ hQ' hc.symm.neg_right (by omega) (by omega)
    (by linear_combination hz)
  obtain ⟨a,d,had⟩ := hc
  have hd := dvd_add (dvd_mul_of_dvd_right (show 7 ∣ P by omega) a)
    (dvd_mul_of_dvd_right (show 7 ∣ Q by omega) d)
  rw [had] at hd
  omega
