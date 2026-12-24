import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Final
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.IntegerForm
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuarticArithmetic

namespace M25.Cyclo

namespace QuarticStep

lemma oddQuartic {u v z : ℤ} (hz : Odd z) (e : u^2-5*v^2=z) :
    IsCoprime (q u v) (2:ℤ) := by
  have h : q u v = z^2+2*(10*v^2*(u^2-v^2)) := by
    unfold q;rw [←e];ring
  rw [h]
  exact (E0.coprimeAdd (Int.isCoprime_two_right.mpr hz).symm.pow_right).symm

lemma factorPair {a b u v d t : ℤ}
    (ha : 0<a) (h5 : ¬5 ∣ a) (hc : IsCoprime u v)
    (ea : a=d*u) (eb : b=d*v) (dd : d=1 ∨ d=2)
    (hn : ∃ z : ℤ, Odd z ∧ a^2-5*b^2=4*z)
    (hd : t ∣ 5*b) (hs : IsSquare (t*q a b)) :
    IsSquare (q a b) ∧ IsSquare t := by
  have hd' : 0 < d := by omega
  have hu : 0 < u := pos_of_mul_pos_right (ea ▸ ha : 0<d*u) hd'.le
  have q5 : IsCoprime (q u v) 5 := by
    have h5' : ¬ (5:ℤ) ∣ u := by
      intro h
      apply h5
      rw [ea]
      exact dvd_mul_of_dvd_right h d
    have hp : Prime (5:ℤ) := by norm_num
    have he : IsCoprime 5 u := hp.irreducible.coprime_iff_not_dvd.mpr h5'
    rw [show q u v = u^4+5*(2*u^2*v^2+v^4) by unfold q;ring]
    exact (E0.coprimeAdd he.pow_right).symm
  have qv : IsCoprime (q u v) v := by
    rw [show q u v = u^4+v*(10*u^2*v+5*v^3) by unfold q;ring]
    exact (E0.coprimeAdd hc.symm.pow_right).symm
  have qd : IsCoprime (q u v) d := by
    rcases dd with e|e
    · exact ⟨0,1,by rw [e];ring⟩
    · obtain ⟨z,hz,hze⟩ := hn
      rw [e]
      apply oddQuartic hz
      rw [ea,eb,e] at hze
      apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination hze
  have qt : IsCoprime (q u v) t := by
    apply IsCoprime.of_isCoprime_of_dvd_right _ hd
    rw [eb]
    exact q5.mul_right (qd.mul_right qv)
  have hq : 0 < q u v := by unfold q; positivity
  have eq : q a b = (d^2)^2*q u v := by unfold q;rw [ea,eb];ring
  rw [eq] at hs
  have hst := E0.unsquare (pow_ne_zero 2 hd'.ne') hs
  have hts : IsSquare (q u v*t) := by rw [mul_comm];exact hst
  obtain ⟨k,hk⟩ := E0.sqFactor hq qt hts
  have hkn : (k:ℤ) ≠ 0 := by intro e;rw [hk,e] at hq;norm_num at hq
  have hs' : IsSquare t := by
    have hh : IsSquare (t*(((k:ℤ))^2*1)) := by rw [mul_one,← hk];exact hst
    simpa only [mul_one] using E0.unsquare hkn hh
  exact ⟨⟨d^2*k,by rw [eq,hk];ring⟩,hs'⟩

lemma productSquares {x y a b : ℤ} (ha : 0<a)
    (h : Lin x y (m a b) (n a b)) :
    IsSquare (|b| * q a b) ∨ IsSquare ((5*|b|)*q a b) := by
  have hq : 0 < q a b := by unfold q;positivity
  rcases separate h with ⟨_,e⟩|⟨_,e⟩
  · have h' : (4*(x-y))^2 = -(5*b*q a b) := by unfold n at e;linear_combination e
    have he := congrArg abs h'
    rw [abs_of_nonneg (sq_nonneg _),abs_neg,abs_mul,abs_mul,
      abs_of_pos hq,abs_of_pos (by decide : (0:ℤ)<5)] at he
    exact .inr ⟨4*(x-y),by rw [←sq,he]⟩
  · have h' : (4*(x+y))^2 = 25*b*q a b := by unfold n at e;linear_combination e
    have he := congrArg abs h'
    rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_pos hq,
      abs_of_pos (by decide : (0:ℤ)<25)] at he
    left
    apply E0.unsquare (show (5:ℤ) ≠ 0 by decide)
    exact ⟨4*(x+y),by rw [←sq,he];ring⟩

lemma both {x y a b : ℤ} (ha : 0<a) (hd : Int.gcd a b ∣ 2)
    (h5 : ¬5 ∣ a) (hn : ∃ z : ℤ, Odd z ∧ a^2-5*b^2=4*z)
    (h : Lin x y (m a b) (n a b)) :
    IsSquare (q a b) ∧ (IsSquare |b| ∨ IsSquare (5*|b|)) := by
  let d := GCDMonoid.gcd a b
  have dd : d=1 ∨ d=2 := by
    change (Int.gcd a b:ℤ)=1 ∨ (Int.gcd a b:ℤ)=2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with e|e <;> simp [e]
  have dn : d ≠ 0 := by omega
  have hc : IsCoprime (a/d) (b/d) := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero dn
  have ea : a=d*(a/d) := (EuclideanDomain.mul_div_cancel' dn (GCDMonoid.gcd_dvd_left a b)).symm
  have eb : b=d*(b/d) := (EuclideanDomain.mul_div_cancel' dn (GCDMonoid.gcd_dvd_right a b)).symm
  have db : |b| ∣ b := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_dvd]
  rcases productSquares ha h with e|e
  · obtain ⟨hs,ht⟩ := factorPair ha h5 hc ea eb dd hn (dvd_mul_of_dvd_right db 5) e
    exact ⟨hs,.inl ht⟩
  · obtain ⟨hs,ht⟩ := factorPair ha h5 hc ea eb dd hn (mul_dvd_mul_left 5 db) e
    exact ⟨hs,.inr ht⟩

end QuarticStep
open QuarticStep

theorem quartic_end (x y A B : ℤ) (hxy : |y| < |x|) (hc : IsCoprime x y)
    (hl : Real.log |(x:ℝ)| < 180) (h5 : ¬5 ∣ A)
    (hn : ∃ z : ℤ, Odd z ∧ 0 < z ∧ A^2-5*B^2 = 4*z)
    (he :
      (32*(2*x^2-x*y+2*y^2) = 3*(A^5+50*A^3*B^2+125*A*B^4) +
          5*(5*B*(A^4+10*A^2*B^2+5*B^4)) ∧
        32*(x*y) = (A^5+50*A^3*B^2+125*A*B^4) + 3*(5*B*(A^4+10*A^2*B^2+5*B^4))) ∨
      (32*(2*x^2-x*y+2*y^2) = 5*(A^5+50*A^3*B^2+125*A*B^4) -
          5*(5*B*(A^4+10*A^2*B^2+5*B^4)) ∧
        32*(x*y) = -(A^5+50*A^3*B^2+125*A*B^4)+5*(5*B*(A^4+10*A^2*B^2+5*B^4)))) :
    False := by
  have h : Lin x y (m A B) (n A B) := he
  obtain ⟨ha,hl'⟩ := height hxy hl h
  have hb := secondNonzero hxy h
  have hd := gcdBound hc h
  obtain ⟨z,hz,hp,hez⟩ := hn
  have ht : ∃ z : ℤ, Odd z ∧ A^2-5*B^2=4*z := ⟨z,hz,hez⟩
  obtain ⟨hs,hv⟩ := both ha hd h5 ht h
  exact M25.exclude_quartic A B ha hb (by omega) hd ht hl' hs hv

end M25.Cyclo
