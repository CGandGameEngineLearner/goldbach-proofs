import Conjectures.OddPerfect.UpwardOrderUnconditional.AbcSlow

namespace UpwardOrder.Abc
open Polynomial

/-- A cubic column of arbitrarily large prime index, with one fixed
nontrivial cube root defining a progression of source primes. -/
theorem cubic_column (B : ℕ) :
    ∃ y : ℕ, y.Prime ∧ B < y ∧ 3 < y ∧
      ∀ N : ℕ, ∃ x : ℕ, x.Prime ∧ N < x ∧ deg x y = 3 ∧ y ∣ MD.cubic x := by
  let t := (B+3).factorial
  have ht : 0 < t := Nat.factorial_pos _
  obtain ⟨y,hy,hdy⟩ := Nat.exists_prime_and_dvd
    (show MD.cubic t ≠ 1 by unfold MD.cubic; omega)
  have hphi : y ∣ MD.phiVal 3 t := by rwa [MD.phi_three]
  have hn := (MD.phi_order (by decide : 1 < 3) hy hphi).2
  have hgt : B+3 < y := by
    by_contra! h
    exact hn ((ZMod.natCast_eq_zero_iff t y).mpr (Nat.dvd_factorial hy.pos h))
  have : Fact y.Prime := ⟨hy⟩
  have : NeZero (3 : ZMod y) := ⟨by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 3 y).mp (by exact_mod_cast h)
    exact (not_le.mpr (show 3 < y by omega)) (Nat.le_of_dvd (by decide) hh)⟩
  refine ⟨y,hy,by omega,by omega,?_⟩
  intro N
  obtain ⟨x,hx,hp,hr⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_iff_ne_zero.mpr hn) N
  have hroot := (MD.phi_dvd_iff 3 t y).mp hphi
  rw [← hr] at hroot
  have hxphi := (MD.phi_dvd_iff 3 x y).mpr hroot
  rw [MD.phi_three] at hxphi
  exact ⟨x,hp,hx,(isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm,hxphi⟩

/-- Arbitrarily deep charged edges even for actual primes and Φ₃.
No perfect-number completion or return path is asserted. -/
theorem deep_prime_drop (abc : EffectiveAbc) {S : Finset ℕ}
    (pr : ∀ p ∈ S, Nat.Prime p) (B K : ℕ) :
    ∃ y : ℕ, y.Prime ∧ B < y ∧
      ∀ N : ℕ, ∃ x : ℕ, x.Prime ∧ N < x ∧ y^(K+2) < x ∧ deg x y = 3 ∧
        y ∣ MD.cubic x ∧ MD.heavy S x y ∧
        499 * MD.L x < 1000 * MD.L (MD.residual S x y) := by
  obtain ⟨y,hy,hB,_,hcol⟩ := cubic_column B
  refine ⟨y,hy,hB,?_⟩
  intro N
  obtain ⟨x,hx,hx0,hdeg,hdiv⟩ := hcol (max N (max (start S) (y^(K+2))))
  have hN : N < x := lt_of_le_of_lt (le_max_left _ _) hx0
  have h1 := lt_of_le_of_lt (le_max_right _ _) hx0
  have hX : start S ≤ x := (le_max_left _ _).trans h1.le
  have hK : y^(K+2) < x := lt_of_le_of_lt (le_max_right _ _) h1
  have hi : MD.idx x y = 3 := by simp [MD.idx,hdeg]
  have hm : y ∣ MD.phiVal (MD.idx x y) x := by rwa [hi,MD.phi_three]
  have hL : MD.L (y^2) < MD.L x := by
    have h := (Nat.pow_le_pow_right hy.pos (by omega : 2 ≤ K+2)).trans_lt hK
    exact Real.log_lt_log (by exact_mod_cast pow_pos hy.pos 2) (by exact_mod_cast h)
  have h2 : x^2 < MD.phiVal (MD.idx x y) x := by rw [hi,MD.phi_three,MD.cubic]; omega
  have hl := MD.Lmono (pow_pos hx.pos 2) h2.le
  rw [MD.Lpow] at hL hl
  norm_num only [Nat.cast_ofNat] at hL hl
  have hs := MD.row_split S hy.pos ((pow_pos hx.pos _).trans h2) hm
  have ht := single abc pr x hx hX _ (by rw [hi]; decide : 1 < MD.idx x y)
    (by rw [hi]; decide)
  have hp := MD.Lpos hx.one_lt
  exact ⟨x,hx,hN,hK,hdeg,hdiv,⟨by unfold MD.fast; linarith,by linarith⟩,by linarith⟩

#print axioms cubic_column
#print axioms deep_prime_drop
end UpwardOrder.Abc
