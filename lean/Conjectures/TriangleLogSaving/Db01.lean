import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

namespace DB01
open Finset

def amp {K : Type} [Field K] (n : ℕ) (ζ : K) (u : ℕ → ℤ) : K :=
  ∑ x ∈ Finset.range n, (u x : K) * ζ^x

def M (p a : ℕ) (u : ℕ → ℤ) (i r : ℕ) : ℤ :=
  ∑ x ∈ range (p^a), if x % (p^i) = r % (p^i) then u x else 0

def L (p a : ℕ) (u : ℕ → ℤ) (i r : ℕ) : ℤ :=
  (p:ℤ)*M p a u i r - M p a u (i-1) r

def D (p a : ℕ) (u : ℕ → ℤ) (h : ℕ) : ℤ :=
  ∑ x ∈ range (p^a), ∑ y ∈ range (p^a), ∑ z ∈ range (p^a),
  if (x+y) % (p^a) = (h+2*z) % (p^a) then u x*u y*u z else 0

end DB01

namespace DB01
open Finset

theorem order_layer {p a : ℕ} (hp : p.Prime) {ζ : ℂ} (hz : ζ^(p^a) = 1) :
    ∃ i ≤ a, IsPrimitiveRoot ζ (p^i) := by
  obtain ⟨m,_,hm⟩ := IsPrimitiveRoot.exists_pos hz (pow_ne_zero a hp.ne_zero)
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hm.dvd_of_pow_eq_one _ hz)
  exact ⟨i,hi,hm⟩

private lemma geom_zero {z : ℂ} {n : ℕ} (h : z^n = 1) (hne : z ≠ 1) :
    ∑ i ∈ range n, z^i = 0 := by
  have hh := geom_sum_mul z n
  rw [h, sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

private lemma recover {n : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ n)
    (u : ℕ → ℤ) {x : ℕ} (hx : x ∈ range n) :
    ∑ k ∈ range n, amp n (ζ^k) u * ((ζ^k)^x)⁻¹ = (n:ℂ) * (u x : ℂ) := by
  have hxn := mem_range.mp hx
  have hn : n ≠ 0 := by omega
  have hnz := hz.ne_zero hn
  unfold amp
  simp_rw [sum_mul]
  rw [sum_comm]
  have step (y : ℕ) :
      ∑ k ∈ range n, ((u y:ℂ) * (ζ^k)^y) * ((ζ^k)^x)⁻¹ =
        (u y:ℂ) * ∑ k ∈ range n, (ζ^y / ζ^x)^k := by
    rw [mul_sum]
    exact sum_congr rfl (fun k _ => by
      rw [div_pow, pow_right_comm ζ y k, pow_right_comm ζ x k, mul_assoc, div_eq_mul_inv])
  simp_rw [step]
  rw [sum_eq_single_of_mem x hx]
  · simp [div_self (pow_ne_zero x hnz), mul_comm]
  · intro y hy hne
    have h1 : ζ^y / ζ^x ≠ 1 := by
      intro he
      exact hne (hz.pow_inj (mem_range.mp hy) hxn
        ((div_eq_one_iff_eq (pow_ne_zero x hnz)).mp he))
    have h2 : (ζ^y / ζ^x)^n = 1 := by
      rw [div_pow, pow_right_comm ζ y n, pow_right_comm ζ x n, hz.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [geom_zero h2 h1, mul_zero]

private lemma recover_eq {n x y : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ n)
    (u v : ℕ → ℤ) (hx : x ∈ range n) (hy : y ∈ range n)
    (h : ∀ z : ℂ, z^n = 1 → z ≠ 0 → amp n z u * (z^x)⁻¹ = amp n z v * (z^y)⁻¹) :
    u x = v y := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (mem_range.mp hx)
  apply Int.cast_injective (α := ℂ)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0)
  rw [← recover hz u hx, ← recover hz v hy]
  exact sum_congr rfl (fun k _ => h _ (by rw [pow_right_comm, hz.pow_eq_one, one_pow])
    (pow_ne_zero k (hz.ne_zero hn)))

theorem amp_ext {n : ℕ} (hn : 0 < n) (u v : ℕ → ℤ)
    (h : ∀ ζ : ℂ, ζ^n = 1 → amp n ζ u = amp n ζ v) : ∀ x ∈ range n, u x = v x := by
  intro x hx
  exact recover_eq (Complex.isPrimitiveRoot_exp n hn.ne') u v hx hx
    (fun z hz _ => by rw [h z hz])

theorem inversion {p a : ℕ} (hp : p.Prime) (u v : ℕ → ℤ) (β : ℤ)
    (h : ∀ i ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
      amp (p^a) ζ v = ζ^β * amp (p^a) ζ u) :
    ∀ x ∈ range (p^a), ∃ y ∈ range (p^a), v x = u y := by
  intro x hx
  let n := p^a
  have hn : 0 < n := pow_pos hp.pos a
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  let y := ((x - β) % (n:ℤ)).toNat
  have hy : (y:ℤ) = (x - β) % (n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hym : y ∈ range n := by
    apply mem_range.mpr
    have : (y:ℤ) < n := hy.trans_lt (Int.emod_lt_of_pos _ hn')
    exact_mod_cast this
  have hmod : (y:ℤ) ≡ x - β [ZMOD n] := hy.symm ▸ Int.mod_modEq _ _
  obtain ⟨d,hd⟩ := hmod.symm.dvd
  refine ⟨y,hym,recover_eq (Complex.isPrimitiveRoot_exp n hn.ne') v u hx hym ?_⟩
  intro z hz hz0
  obtain ⟨i,hi,hi'⟩ := order_layer hp hz
  have hr : z^β * (z^x)⁻¹ = (z^y)⁻¹ := by
    rw [← zpow_natCast z x, ← div_eq_mul_inv, ← zpow_sub₀ hz0,
        show β - (x:ℤ) = -(y:ℤ) + n*d by omega, zpow_add₀ hz0, zpow_mul,
        zpow_natCast, hz, one_zpow, mul_one, zpow_neg, zpow_natCast]
  rw [h i hi z hi', mul_comm (z^β), mul_assoc, hr]

private lemma fold_amp {p a i : ℕ} (hp : p.Prime) (u : ℕ → ℤ) {z : ℂ} (hz : z^(p^i) = 1) :
    amp (p^i) z (M p a u i) = amp (p^a) z u := by
  have hq : 0 < p^i := pow_pos hp.pos _
  unfold amp M
  simp only [Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_eq_single_of_mem (x % (p^i)) (mem_range.mpr (Nat.mod_lt _ hq))]
  · rw [Nat.mod_mod, ite_eq_left rfl, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz]
  · intro y hy hne
    rw [Nat.mod_eq_of_lt (mem_range.mp hy), ite_eq_right (Ne.symm hne), Int.cast_zero, zero_mul]

private lemma repeat_amp (m : ℕ) (w : ℕ → ℤ) (hp : ∀ k j : ℕ, w (k*m+j) = w j)
    (z : ℂ) (t : ℕ) : amp (t*m) z w = (∑ k ∈ range t, (z^m)^k) * amp m z w := by
  induction t with
  | zero => simp [amp]
  | succ t ih =>
    rw [Nat.succ_mul, amp, sum_range_add, sum_range_succ, add_mul, ← ih]
    refine congrArg ((amp (t*m) z w) + ·) ?_
    rw [amp, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hp, pow_add, pow_mul' z t m]
    ring

private lemma amp_layer {p a i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (u : ℕ → ℤ)
    {z : ℂ} (hz : z^(p^i) = 1) :
    amp (p^i) z (L p a u i) =
      if z^(p^(i-1)) = 1 then 0 else (p:ℂ) * amp (p^a) z u := by
  have hn : p^i = p * p^(i-1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
  have hper : ∀ k j, M p a u (i-1) (k * p^(i-1) + j) = M p a u (i-1) j := by
    intro k j
    simp only [M, Nat.mul_add_mod']
  have hh : amp (p^i) z (L p a u i) =
      (p:ℂ) * amp (p^i) z (M p a u i) - amp (p^i) z (M p a u (i-1)) := by
    simp only [amp, L, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [hh, fold_amp hp u hz, hn, repeat_amp _ _ hper]
  by_cases h : z^(p^(i-1)) = 1
  · rw [ite_eq_left h, fold_amp hp u h, h]
    simp
  · have he : (z^(p^(i-1)))^p = 1 := by rw [← pow_mul', ← hn, hz]
    rw [ite_eq_right h, geom_zero he h, zero_mul, sub_zero]

theorem layer_iff {p a i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hia : i ≤ a)
    (u v : ℕ → ℤ) :
    (∀ x ∈ range (p^a), L p a u i x = L p a v i x) ↔
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) → amp (p^a) ζ u = amp (p^a) ζ v := by
  have hn : 0 < p^i := pow_pos hp.pos i
  constructor
  · intro h ζ hz
    have he : amp (p^i) ζ (L p a u i) = amp (p^i) ζ (L p a v i) := by
      refine sum_congr rfl (fun x hx => ?_)
      rw [h x (mem_range.mpr ((mem_range.mp hx).trans_le (Nat.pow_le_pow_right hp.pos hia)))]
    have hne := hz.pow_ne_one_of_pos_of_lt (pow_ne_zero (i-1) hp.ne_zero)
      (Nat.pow_lt_pow_right hp.one_lt (by omega))
    rw [amp_layer hp hi u hz.pow_eq_one, amp_layer hp hi v hz.pow_eq_one,
      ite_eq_right hne, ite_eq_right hne] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ) ≠ 0) he
  · intro h x _
    have he : ∀ z : ℂ, z^(p^i) = 1 →
        amp (p^i) z (L p a u i) = amp (p^i) z (L p a v i) := by
      intro z hz
      rw [amp_layer hp hi u hz, amp_layer hp hi v hz]
      by_cases hsmall : z^(p^(i-1)) = 1
      · rw [ite_eq_left hsmall, ite_eq_left hsmall]
      obtain ⟨j,hj,hzj⟩ := order_layer hp hz
      have hji : j = i := by
        by_contra hne
        exact hsmall ((hzj.pow_eq_one_iff_dvd _).mpr (Nat.pow_dvd_pow _ (by omega)))
      subst j
      rw [h z hzj]
    have hx := amp_ext hn (L p a u i) (L p a v i) he (x % (p^i))
      (mem_range.mpr (Nat.mod_lt _ hn))
    simpa only [L, M, Nat.mod_mod, Nat.mod_mod_of_dvd x
      (Nat.pow_dvd_pow p (Nat.sub_le i 1))] using hx

end DB01

namespace DB01
open Finset

theorem get_aut {n : ℕ} [NeZero n] (hodd : Odd n) {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hz : IsPrimitiveRoot ζ n) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ζ = (ζ^2)⁻¹ := by
  have hξ := (hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)).inv
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  have he : minpoly ℚ (hz.powerBasis ℚ).gen = minpoly ℚ (hξ.powerBasis ℚ).gen := by
    rw [hz.powerBasis_gen ℚ, hξ.powerBasis_gen ℚ]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
      (hξ.minpoly_eq_cyclotomic_of_irreducible hirr)
  refine ⟨(hz.powerBasis ℚ).equivOfMinpoly (hξ.powerBasis ℚ) he, ?_⟩
  simpa only [IsPrimitiveRoot.powerBasis_gen] using
    (hz.powerBasis ℚ).equivOfMinpoly_gen (hξ.powerBasis ℚ) he

private lemma ratio_pow_one {n : ℕ} [NeZero n] (hodd : Odd n)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (σ : K ≃ₐ[ℚ] K) (z : K) (hz : z ≠ 0) (hσ : σ z = (z^2)⁻¹) :
    z ^ n = 1 := by
  have h₂ : (σ^2) z = z^4 := by
    rw [sq, AlgEquiv.mul_apply, hσ, map_inv₀, map_pow, hσ, inv_pow, inv_inv, ← pow_mul]
  have iter (j : ℕ) : ((σ^2)^j) z = z^(4^j) := by
    induction j with
    | zero => rw [pow_zero, AlgEquiv.one_apply, pow_zero, pow_one]
    | succ j ih =>
      rw [pow_succ, AlgEquiv.mul_apply, h₂, map_pow, ih, ← pow_mul, pow_succ]
  let d := orderOf (σ^2)
  have h₄ : 1 < (4:ℕ)^d := one_lt_pow₀ (by decide) (orderOf_pos _).ne'
  have hp : z^(4^d-1) = 1 := by
    rw [pow_sub_of_lt z h₄, ← iter d, pow_one]
    unfold d
    rw [pow_orderOf_eq_one, AlgEquiv.one_apply, mul_inv_cancel₀ hz]
  obtain ⟨m,hm,hroot⟩ := IsPrimitiveRoot.exists_pos hp (by omega)
  have : NeZero m := ⟨hm.ne'⟩
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hroot
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), ite_eq_right (Nat.not_even_iff_odd.mpr hodd)] at hd
  have h2n : z^(2*n) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, pow_mul, hroot.pow_eq_one, one_pow]
  apply σ.injective
  rw [map_pow, hσ, inv_pow, ← pow_mul, h2n, inv_one, map_one]

theorem root_shift {n : ℕ} [NeZero n] (hodd : Odd n) {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hz : IsPrimitiveRoot ζ n)
    (A B : K) (σ : K ≃ₐ[ℚ] K) (h : A^2 * σ A = B^2 * σ B) :
    ∃ j : ℕ, j < n ∧ A = ζ^j * B := by
  have hzero : A = 0 ↔ B = 0 := by
    simpa using (show A^2 * σ A = 0 ↔ B^2 * σ B = 0 by rw [h])
  by_cases ha : A = 0
  · exact ⟨0, NeZero.pos n, by rw [ha, hzero.mp ha, mul_zero]⟩
  have hb : B ≠ 0 := mt hzero.mpr ha
  let z := A/B
  have hz' : z ≠ 0 := div_ne_zero ha hb
  have hσ : σ z = (z^2)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero 2 hz')).mp
    unfold z
    rw [mul_comm, map_div₀, div_pow, div_mul_div_comm, h, div_self]
    exact mul_ne_zero (pow_ne_zero 2 hb) ((map_ne_zero σ).mpr hb)
  obtain ⟨j,hj,hp⟩ := hz.eq_pow_of_pow_eq_one (ratio_pow_one hodd σ z hz' hσ)
  exact ⟨j,hj,by rw [hp]; exact (div_mul_cancel₀ A hb).symm⟩

private theorem fourier_term {n : ℕ} [NeZero n] {K : Type} [Field K] {ζ : K}
    (hz : ζ^n = 1) (hz0 : ζ ≠ 0) (x y z : ℕ) (hz' : z < n) (a b c : K) :
    (∑ h ∈ range n, (if (x+y) % n = (h+2*z) % n then a*b*c else 0) * ζ^h) =
      (a*ζ^x)*(b*ζ^y)*(c*((ζ^2)⁻¹)^z) := by
  let r := (x+y+2*n-2*z) % n
  have hr : r < n := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))
  have he : (x+y) % n = (r+2*z) % n := by
    unfold r
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (show 2*z ≤ x+y+2*n by omega),
      Nat.add_mul_mod_self_right]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr), ite_eq_left he]
  · have hv : ζ^r = ζ^(x+y)*(ζ^(2*z))⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hz0)).mpr
      rw [← pow_add]
      exact pow_eq_pow_of_modEq (n := n) he.symm hz
    rw [hv, pow_add, pow_mul, inv_pow]
    ring
  · intro j hj hne
    have hh : (x+y) % n ≠ (j+2*z) % n := by
      intro hj'
      have hd : j ≡ r [MOD n] := Nat.ModEq.add_right_cancel' (2*z) (hj'.symm.trans he)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hj), Nat.mod_eq_of_lt hr] at hd
      exact hne hd
    rw [ite_eq_right hh, zero_mul]

theorem amp_D {p a : ℕ} [NeZero (p^a)] {K : Type} [Field K] {ζ : K}
    (hz : ζ^(p^a) = 1) (hz0 : ζ ≠ 0) (u : ℕ → ℤ) :
    amp (p^a) ζ (D p a u) =
      amp (p^a) ζ u ^ 2 * amp (p^a) ((ζ^2)⁻¹) u := by
  rw [pow_two]
  unfold amp D
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, sum_mul]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z h => ?_
  exact fourier_term hz hz0 x y z (mem_range.mp h) _ _ _


open Polynomial in
private noncomputable def amp_poly (n : ℕ) (u : ℕ → ℤ) : ℚ[X] :=
  ∑ x ∈ range n, C (u x : ℚ) * X^x

open Polynomial in
private lemma amp_eval {K : Type} [Field K] [CharZero K] (n : ℕ) (u : ℕ → ℤ) (ζ : K) :
    aeval ζ (amp_poly n u) = amp n ζ u := by
  simp only [amp_poly, amp, map_sum, map_mul, map_intCast, map_pow, aeval_X]

open Polynomial in
private lemma transport_shift {n m : ℕ} (hm : 0 < m)
    {K : Type} [Field K] [CharZero K] {ζ : K} {ξ : ℂ}
    (u v : ℕ → ℤ) (j : ℕ) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (he : amp n ζ u = ζ^j * amp n ζ v) : amp n ξ u = ξ^j * amp n ξ v := by
  let P := amp_poly n u - X^j * amp_poly n v
  have h0 : aeval ζ P = 0 := by
    unfold P
    rw [map_sub, map_mul, map_pow, aeval_X, amp_eval, amp_eval, he,
      sub_self]
  have hd := minpoly.dvd ℚ ζ h0
  rw [← cyclotomic_eq_minpoly_rat hz hm, cyclotomic_eq_minpoly_rat hx hm] at hd
  have h1 : aeval ξ P = 0 := by
    obtain ⟨Q,hQ⟩ := hd
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  unfold P at h1
  rwa [map_sub, map_mul, map_pow, aeval_X, amp_eval, amp_eval, sub_eq_zero] at h1

theorem transport {n m : ℕ} (hm : 0 < m) (u v : ℕ → ℤ) {ζ ξ : ℂ}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (he : amp n ζ u = amp n ζ v) : amp n ξ u = amp n ξ v := by
  simpa only [pow_zero, one_mul] using
    (transport_shift (n := n) hm u v 0 hz hx (by simpa only [pow_zero, one_mul] using he))

private lemma torsion_field {p a i : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hi : i ≤ a)
    (u v : ℕ → ℤ) (he : ∀ h ∈ Finset.range (p^a), D p a u h = D p a v h)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p^i} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ (p^i)) :
    ∃ j : ℕ, amp (p^a) ζ v = ζ^j * amp (p^a) ζ u := by
  have : NeZero (p^i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hodd : Odd (p^i) := (hp.odd_of_ne_two (by omega)).pow
  have hζ := (hz.pow_eq_one_iff_dvd (p^a)).mpr (pow_dvd_pow p hi)
  have hz0 := hz.ne_zero (pow_ne_zero _ hp.ne_zero)
  obtain ⟨σ,hσ⟩ := get_aut hodd hz
  have ha (f : ℕ → ℤ) : amp (p^a) ζ (D p a f) =
      amp (p^a) ζ f ^ 2 * σ (amp (p^a) ζ f) := by
    rw [amp_D hζ hz0]
    simp only [amp, map_sum, map_mul, map_intCast, map_pow, hσ]
  have h : amp (p^a) ζ (D p a v) = amp (p^a) ζ (D p a u) :=
    sum_congr rfl (fun x hx => by rw [he x hx])
  rw [ha,ha] at h
  obtain ⟨j,_,hj⟩ := root_shift hodd hz _ _ σ h
  exact ⟨j,hj⟩

theorem torsion {p a i : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hi : i ≤ a)
    (u v : ℕ → ℤ) (he : ∀ h ∈ Finset.range (p^a), D p a u h = D p a v h) :
    ∃ β : ℤ, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
      amp (p^a) ζ v = ζ^β * amp (p^a) ζ u := by
  have : NeZero (p^i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero ((p^i : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
  have : IsCyclotomicExtension {p^i} ℚ (CyclotomicField (p^i) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p^i) ℚ
  have hz := IsCyclotomicExtension.zeta_spec (p^i) ℚ (CyclotomicField (p^i) ℚ)
  obtain ⟨j,hj⟩ := torsion_field hp h3 hi u v he hz
  refine ⟨j,fun ξ hx => ?_⟩
  rw [zpow_natCast]
  exact transport_shift (pow_pos hp.pos i) v u j hz hx hj


theorem deq {p a : ℕ} (hp : p.Prime) (u v : ℕ → ℤ) (β : ℕ → ℤ)
    (h : ∀ i ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
      amp (p^a) ζ v = ζ^(β i) * amp (p^a) ζ u) (h3 : 3 ≤ p) :
    ∀ h ∈ Finset.range (p^a), D p a u h = D p a v h := by
  have : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply amp_ext (pow_pos hp.pos a)
  intro ζ hz
  obtain ⟨i,hi,hx⟩ := order_layer hp hz
  have hodd : Odd (p^i) := (hp.odd_of_ne_two (by omega)).pow
  have hy := (hx.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)).inv
  have hn := hx.ne_zero (pow_ne_zero _ hp.ne_zero)
  have heq : ((ζ^2)⁻¹)^(β i) = ((ζ^(β i))^2)⁻¹ := by
    rw [inv_zpow, ← zpow_natCast ζ 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [amp_D hz hn, amp_D hz hn, h i hi ζ hx, h i hi _ hy, heq, mul_pow, mul_mul_mul_comm,
    mul_inv_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hn)), one_mul]

end DB01

namespace DB01
open Finset

private def pulse (d : ℕ) (t : ℤ) (x : ℕ) : ℤ :=
  if (x:ℤ) ≡ t [ZMOD (d:ℤ)] then d else 0

private theorem pulse_sum {n d l : ℕ} (hd : 0 < d) (he : n = d*l)
    (t : ℤ) (ζ : ℂ) :
    amp n ζ (pulse d t) = (d:ℂ) * ζ^((t % d).toNat) *
      ∑ k ∈ range l, (ζ^d)^k := by
  let r := (t % (d:ℤ)).toNat
  have hpd : 0 < (d:ℤ) := by exact_mod_cast hd
  have hr : (r:ℤ) = t % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hpd.ne')
  have hr' : r < d := by
    have hh := Int.emod_lt_of_pos t hpd
    omega
  have hmem (x : ℕ) : ((x:ℤ) ≡ t [ZMOD (d:ℤ)]) ↔ x % d = r := by
    rw [Int.ModEq, ← Int.natCast_mod, ← hr, Int.natCast_inj]
  unfold amp pulse
  simp only [Int.cast_ite, Int.cast_natCast, Int.cast_zero, hmem, ite_mul, zero_mul]
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun k _ => r+d*k) ?_ ?_ ?_ ?_
  · intro k hk
    have hle := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (mem_range.mp hk))
    rw [Nat.mul_succ] at hle
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']⟩
  · intro k _ j _ hj
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hj)
  · intro x hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    refine ⟨x/d,mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_), ?_⟩
    · rw [Nat.mul_comm, ← he]
      exact mem_range.mp hx
    · rw [← hm, Nat.mod_add_div]
  · intro k _
    change (d:ℂ) * ζ^r * (ζ^d)^k = (d:ℂ) * ζ^(r+d*k)
    rw [pow_add, pow_mul, mul_assoc]

private theorem pulse_eval {n d : ℕ} (hd : 0 < d) (he : d ∣ n)
    (t : ℤ) {ζ : ℂ} (hz : ζ^n = 1) (hz' : ζ ≠ 0) :
    amp n ζ (pulse d t) = if ζ^d = 1 then (n:ℂ) * ζ^t else 0 := by
  obtain ⟨l,hl⟩ := he
  rw [pulse_sum hd hl]
  split
  next h =>
    have hpd : 0 < (d:ℤ) := by exact_mod_cast hd
    have ht : ζ^((t % (d:ℤ)).toNat) = ζ^t := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpd.ne')]
      conv_rhs => rw [← Int.emod_add_mul_ediv t d, zpow_add₀ hz', zpow_mul, zpow_natCast,
        h, one_zpow, mul_one]
    rw [ht, h]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, hl, Nat.cast_mul]
    ring
  next h =>
    have he := geom_sum_mul (ζ^d) l
    rw [← pow_mul, ← hl, hz, sub_self] at he
    rw [(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h), mul_zero]

private theorem level_eval {p i j a : ℕ} (hp : p.Prime) (hi : i ≤ a) (hj : j ≤ a)
    (t : ℤ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^i)) :
    amp (p^a) ζ (pulse (p^j) t) =
      if i ≤ j then ((p^a:ℕ):ℂ) * ζ^t else 0 := by
  have hpow {k : ℕ} : ζ^(p^k) = 1 ↔ i ≤ k := by
    refine ⟨fun h => (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hz.dvd_of_pow_eq_one _ h), fun h => ?_⟩
    obtain ⟨d,hd⟩ := Nat.pow_dvd_pow p h
    rw [hd, pow_mul, hz.pow_eq_one, one_pow]
  rw [pulse_eval (pow_pos hp.pos _) (Nat.pow_dvd_pow p hj) t (hpow.mpr hi)
    (hz.ne_zero (pow_pos hp.pos i).ne')]
  simp only [hpow]

private def wave (p j : ℕ) (t : ℤ) (x : ℕ) : ℤ :=
  ((p^(j-1):ℕ):ℤ) * pulse (p^0) 0 x + pulse (p^j) t x - pulse (p^(j-1)) t x

private theorem wave_eval {p i j a : ℕ} (hp : p.Prime) (hi : i ≤ a)
    (hj : j ∈ Icc 1 a) (t : ℤ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^i)) :
    amp (p^a) ζ (wave p j t) =
      if i = 0 then ((p^(j-1):ℕ):ℂ) * ((p^a:ℕ):ℂ)
      else if i = j then ((p^a:ℕ):ℂ) * ζ^t else 0 := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have he : amp (p^a) ζ (wave p j t) =
      ((p^(j-1):ℕ):ℂ) * amp (p^a) ζ (pulse (p^0) 0) +
      amp (p^a) ζ (pulse (p^j) t) - amp (p^a) ζ (pulse (p^(j-1)) t) := by
    simp only [amp, wave, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [he, level_eval hp hi (Nat.zero_le a) _ hz,
    level_eval hp hi hj₂ _ hz, level_eval hp hi (show j-1 ≤ a by omega) _ hz]
  by_cases hi₀ : i = 0
  · simp [hi₀]
  rcases lt_trichotomy i j with h|h|h
  · simp [hi₀, h.ne, h.le, show i ≤ j-1 by omega]
  · simp [← h,hi₀,show ¬ i ≤ i-1 by omega]
  · simp [hi₀, h.ne', h.not_ge, show ¬i ≤ j-1 by omega]

private theorem wave_point {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (t : ℤ) (x : ℕ) :
    0 ≤ wave p j t x ∧ wave p j t x ≤ ((p^j:ℕ):ℤ) ∧
    (wave p j t x = ((p^j:ℕ):ℤ) ↔ (x:ℤ) ≡ t [ZMOD (p:ℤ)^j]) := by
  have hh : p^(j-1) < p^j := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have he : pulse (p^0) 0 x = 1 := by simp [pulse, Int.ModEq]
  unfold wave
  rw [he, mul_one]
  by_cases h : (x:ℤ) ≡ t [ZMOD (p:ℤ)^j]
  · have h' := h.of_dvd (pow_dvd_pow (p:ℤ) (show j-1 ≤ j by omega))
    simp only [pulse, Int.natCast_pow, ite_eq_left h, ite_eq_left h']
    have : 0 ≤ (p:ℤ)^j := by exact_mod_cast Nat.zero_le (p^j)
    simp [h, this]
  · have h₀ : pulse (p^j) t x = 0 := by simp [pulse, h]
    rw [h₀]
    have hh' : ((p^(j-1):ℕ):ℤ) < ((p^j:ℕ):ℤ) := by exact_mod_cast hh
    have hp' : 0 ≤ ((p^(j-1):ℕ):ℤ) := by exact_mod_cast Nat.zero_le (p^(j-1))
    simp only [h, iff_false]
    unfold pulse
    split <;> omega

private def waves (p : ℕ) (S : Finset ℕ) (s : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ j ∈ S, wave p j (s j) x

private theorem waves_eval {p i a : ℕ} (hp : p.Prime) (hi : i ≤ a)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 a) (s : ℕ → ℤ)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^i)) :
    amp (p^a) ζ (waves p S s) =
      if i = 0 then ∑ j ∈ S, ((p^(j-1):ℕ):ℂ) * ((p^a:ℕ):ℂ)
      else if i ∈ S then ((p^a:ℕ):ℂ) * ζ^(s i) else 0 := by
  have he : amp (p^a) ζ (waves p S s) = ∑ j ∈ S, amp (p^a) ζ (wave p j (s j)) := by
    simp only [amp,waves,Int.cast_sum,sum_mul]
    rw [sum_comm]
  rw [he]
  by_cases he' : i = 0
  · rw [ite_eq_left he']
    exact sum_congr rfl fun j hj => (wave_eval hp hi (hS hj) _ hz).trans (ite_eq_left he')
  rw [ite_eq_right he', ← sum_ite_eq S i (fun j => ((p^a:ℕ):ℂ) * ζ^(s j))]
  exact sum_congr rfl fun j hj => (wave_eval hp hi (hS hj) _ hz).trans (ite_eq_right he')

theorem construct {p a : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 a) (β : ℕ → ℤ)
    (hb : ¬∃ b : ℤ, ∀ i ∈ S, β i ≡ b [ZMOD (p:ℤ)^i]) :
    ∃ u v : ℕ → ℤ, (∀ x ∈ Finset.range (p^a), 0 ≤ u x ∧ 0 ≤ v x) ∧
      (∃ z : ℤ, (∀ x ∈ Finset.range (p^a), u x ≤ z) ∧
        ∃ x ∈ Finset.range (p^a), z < v x) ∧
      (∀ i ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
        amp (p^a) ζ v = ζ^(β i) * amp (p^a) ζ u) ∧
      (∀ i ∈ Finset.Icc 1 a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
        (amp (p^a) ζ u ≠ 0 ↔ i ∈ S)) := by
  have hn : 0 < p^a := pow_pos (show 0 < p by omega) a
  have hw (x : ℕ) (j : ℕ) (hj : j ∈ S) (t : ℤ) :=
    wave_point hp (mem_Icc.mp (hS hj)).1 t x
  let Z := ∑ j ∈ S, ((p^j:ℕ):ℤ)
  refine ⟨waves p S (fun i => -β i), waves p S (fun _ => 0), ?_, ?_, ?_, ?_⟩
  · intro x _
    exact ⟨sum_nonneg fun j hj => (hw x j hj _).1, sum_nonneg fun j hj => (hw x j hj _).1⟩
  · refine ⟨Z-1, ?_, 0, mem_range.mpr hn, ?_⟩
    · intro x _
      have hmiss : ∃ i ∈ S, ¬ (x:ℤ) ≡ -β i [ZMOD (p:ℤ)^i] := by
        by_contra! h
        refine hb ⟨-(x:ℤ), fun i hi => ?_⟩
        simpa only [neg_neg] using (h i hi).neg.symm
      obtain ⟨i,hi,hx⟩ := hmiss
      have hlt : waves p S (fun i => -β i) x < Z := by
        refine sum_lt_sum (fun j hj => (hw x j hj _).2.1) ⟨i,hi,?_⟩
        exact lt_of_le_of_ne (hw x i hi _).2.1 (mt (hw x i hi _).2.2.mp hx)
      omega
    · have he : waves p S (fun _ => 0) 0 = Z := by
        refine sum_congr rfl fun j hj => (hw 0 j hj 0).2.2.mpr ?_
        simp [Int.ModEq]
      omega
  · intro i hi ζ hz
    rw [waves_eval hp hi hS _ hz, waves_eval hp hi hS _ hz]
    by_cases hi₀ : i = 0
    · subst i
      have hζ : ζ = 1 := IsPrimitiveRoot.one_right_iff.mp (by simpa using hz)
      simp [hζ]
    rw [ite_eq_right hi₀, ite_eq_right hi₀]
    by_cases hmem : i ∈ S
    · have hζ := hz.ne_zero (pow_pos hp.pos i).ne'
      rw [ite_eq_left hmem, ite_eq_left hmem, zpow_zero, mul_one, zpow_neg, mul_left_comm,
        mul_inv_cancel₀ (zpow_ne_zero _ hζ), mul_one]
    · rw [ite_eq_right hmem, ite_eq_right hmem, mul_zero]
  · intro i hi ζ hz
    obtain ⟨hi₀,hi'⟩ := mem_Icc.mp hi
    rw [waves_eval hp hi' hS _ hz, ite_eq_right (show i ≠ 0 by omega)]
    have hn' : ((p^a:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hz' := hz.ne_zero (pow_pos hp.pos i).ne'
    by_cases hmem : i ∈ S
    · rw [ite_eq_left hmem]
      exact iff_of_true (mul_ne_zero hn' (zpow_ne_zero _ hz')) hmem
    · simp [hmem]

end DB01

namespace DB01
open Finset

open scoped Classical in
noncomputable def act (p a : ℕ) (u : ℕ → ℤ) : Finset ℕ :=
  (Finset.Icc 1 a).filter fun i => ∃ x ∈ Finset.range (p^a), L p a u i x ≠ 0

theorem active_iff {p a i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hia : i ≤ a)
    (u : ℕ → ℤ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^i)) :
    i ∈ act p a u ↔ amp (p^a) ζ u ≠ 0 := by
  let w := fun _ : ℕ => (0:ℤ)
  have hw : amp (p^a) ζ w = 0 := by simp [amp,w]
  have hl : ∀ x, L p a w i x = 0 := by simp [L,M,w]
  constructor
  · intro hm he
    obtain ⟨x,hx,hne⟩ := (mem_filter.mp hm).2
    have hh := (layer_iff hp hi hia u w).mpr
      (fun _ hξ => transport (pow_pos hp.pos _) u w hz hξ (he.trans hw.symm))
    exact hne ((hh x hx).trans (hl x))
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨hi,hia⟩,?_⟩
    by_contra hh
    have he : ∀ x ∈ range (p^a), L p a u i x = L p a w i x := by
      intro x hx
      rw [hl]
      exact not_not.mp (fun hn => hh ⟨x,hx,hn⟩)
    exact h (((layer_iff hp hi hia u w).mp he ζ hz).trans hw)

theorem peak_clash {p a : ℕ} (hp : p.Prime) (u v : ℕ → ℤ) (β : ℕ → ℤ)
    (h : ∀ i ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
      amp (p^a) ζ v = ζ^(β i) * amp (p^a) ζ u)
    (hpeak : ∃ z : ℤ, (∀ x ∈ Finset.range (p^a), u x ≤ z) ∧
      ∃ x ∈ Finset.range (p^a), z < v x) :
    ¬∃ b : ℤ, ∀ i ∈ act p a u, β i ≡ b [ZMOD (p:ℤ)^i] := by
  rintro ⟨b,hb⟩
  obtain ⟨z,hu,x,hx,hv⟩ := hpeak
  have hh : ∀ i ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
      amp (p^a) ζ v = ζ^b * amp (p^a) ζ u := by
    intro i hi ζ hz
    rw [h i hi ζ hz]
    by_cases h0 : i = 0
    · subst i
      have hζ : ζ = 1 := by simpa using hz.pow_eq_one
      rw [hζ, one_zpow, one_zpow]
    by_cases ha : i ∈ act p a u
    · obtain ⟨d,hd⟩ := (hb i ha).dvd
      have hb' : b = β i + (p:ℤ)^i * d := by omega
      rw [hb', zpow_add₀ (hz.ne_zero (pow_ne_zero i hp.ne_zero)), zpow_mul,
        ← Nat.cast_pow, zpow_natCast, hz.pow_eq_one, one_zpow, mul_one]
    · have he := not_not.mp (mt (active_iff hp (by omega) hi u hz).mpr ha)
      rw [he, mul_zero, mul_zero]
  obtain ⟨y,hy,hxy⟩ := inversion hp u v b hh x hx
  exact (not_lt.mpr (hu y hy)) (hxy ▸ hv)

end DB01

namespace DB01
open Finset

theorem witness {p a : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 a) (β : ℕ → ℤ)
    (hb : ¬∃ b : ℤ, ∀ i ∈ S, β i ≡ b [ZMOD (p:ℤ)^i]) :
    ∃ u v : ℕ → ℤ, (∀ x ∈ Finset.range (p^a), 0 ≤ u x ∧ 0 ≤ v x) ∧
      (∃ z : ℤ, (∀ x ∈ Finset.range (p^a), u x ≤ z) ∧
        ∃ x ∈ Finset.range (p^a), z < v x) ∧
      (∀ i ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
        amp (p^a) ζ v = ζ^(β i) * amp (p^a) ζ u) ∧
      act p a u = S ∧ act p a v = S := by
  obtain ⟨u,v,hu,hz,hph,hact⟩ := construct hp h3 S hS β hb
  have good (w : ℕ → ℤ)
      (hw : ∀ i ∈ Icc 1 a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
        (amp (p^a) ζ w ≠ 0 ↔ i ∈ S)) : act p a w = S := by
    ext i
    by_cases hi : i ∈ Icc 1 a
    · have hξ := Complex.isPrimitiveRoot_exp (p^i) (pow_ne_zero i hp.ne_zero)
      exact (active_iff hp (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 w hξ).trans (hw i hi _ hξ)
    · exact iff_of_false (fun h => hi (mem_filter.mp h).1) (fun h => hi (hS h))
  refine ⟨u,v,hu,hz,hph,good u hact,good v ?_⟩
  intro i hi ζ hζ
  rw [hph i (mem_Icc.mp hi).2 ζ hζ]
  have hne := zpow_ne_zero (β i) (hζ.ne_zero (pow_ne_zero i hp.ne_zero))
  simpa only [ne_eq, mul_eq_zero, hne, false_or] using hact i hi ζ hζ

end DB01

namespace DB01
open Finset

def triple (p a : ℕ) (u : ℕ → ℤ) (e : ℕ × ℕ × ℤ) (h : ℕ) : ℤ :=
  let b := p^(e.2.1-e.1)
  ∑ x ∈ range (p^a), ∑ y ∈ range (p^a), ∑ z ∈ range (p^a),
    if ((x:ℤ)+((b:ℤ)-1)*y-e.2.2*b*z-h) % ((p^a:ℕ):ℤ) = 0 then u x*u y*u z else 0

theorem edge_roots {p i j : ℕ} (hp : p.Prime) (hij : i < j)
    {ε : ℤ} (hε : |ε| = 1) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^j)) :
    IsPrimitiveRoot (ζ^(p^(j-i)-1 : ℕ)) (p^j) ∧
    IsPrimitiveRoot (ζ^(-ε*(p:ℤ)^(j-i))) (p^i) := by
  have hd : p ∣ p^(j-i) := dvd_pow_self p (by omega)
  have hc : Nat.Coprime (p^(j-i)-1) (p^(j-i)) :=
    (Nat.coprime_self_sub_left (pow_pos hp.pos _)).mpr (Nat.coprime_one_left _)
  have h₂ : IsPrimitiveRoot (ζ^(p^(j-i))) (p^i) :=
    hz.pow (pow_pos hp.pos _) (by rw [← pow_add, Nat.sub_add_cancel hij.le])
  refine ⟨hz.pow_of_coprime _ ((hc.of_dvd_right hd).pow_right j), ?_⟩
  rw [← Nat.cast_pow]
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hε with rfl|rfl
  · rw [neg_one_mul, zpow_neg, zpow_natCast]
    exact h₂.inv
  · rw [neg_neg, one_mul, zpow_natCast]
    exact h₂

private lemma select_term {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hz : ζ^n = 1) (hz' : ζ ≠ 0)
    (t : ℤ) (a : ℂ) :
    (∑ h ∈ range n, (if (t-h) % (n:ℤ) = 0 then a else 0) * ζ^h) = a * ζ^t := by
  let r := (t % (n:ℤ)).toNat
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have hr : (r:ℤ) = t % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hr' : r < n := by
    have hh := Int.emod_lt_of_pos t hn'
    omega
  have hmem (h : ℕ) (lh : h < n) : (t-h) % (n:ℤ) = 0 ↔ r = h := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_mod,
      Nat.mod_eq_of_lt lh, ← hr, Int.natCast_inj]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr'), ite_eq_left ((hmem r hr').mpr rfl)]
  · rw [← zpow_natCast, hr]
    conv_rhs => rw [← Int.emod_add_mul_ediv t n, zpow_add₀ hz', zpow_mul, zpow_natCast,
      hz, one_zpow, mul_one]
  · intro h hh hne
    rw [ite_eq_right (mt (hmem h (mem_range.mp hh)).mp hne.symm), zero_mul]

theorem triple_amp {p a i j : ℕ} (hp : p.Prime) (hij : i < j) (hja : j ≤ a)
    (ε : ℤ) (u : ℕ → ℤ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^j)) :
    amp (p^a) ζ (triple p a u (i,j,ε)) =
    amp (p^a) ζ u * amp (p^a) (ζ^(p^(j-i)-1 : ℕ)) u *
      amp (p^a) (ζ^(-ε*(p:ℤ)^(j-i))) u := by
  have hn := pow_pos hp.pos a
  have hζ := (hz.pow_eq_one_iff_dvd (p^a)).mpr (pow_dvd_pow p hja)
  have hz' := hz.ne_zero (pow_ne_zero _ hp.ne_zero)
  have hpow : 1 ≤ p^(j-i) :=
    (one_lt_pow₀ hp.one_lt (Nat.sub_ne_zero_of_lt hij)).le
  unfold amp triple
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, sum_mul]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [select_term hn hζ hz']
  have hsub : ((p^(j-i):ℕ):ℤ) - 1 = ((p^(j-i)-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hpow, Nat.cast_one]
  rw [hsub, sub_eq_add_neg, ← neg_mul, ← neg_mul, zpow_add₀ hz', zpow_add₀ hz',
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, Nat.cast_pow]
  ring

end DB01

namespace DB01

theorem phase_iff {p i j : ℕ} (hp : p.Prime) (hij : i < j)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ (p^j)) (ε u v : ℤ) (X Y Z : ℂ)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hz' : Z ≠ 0) :
    ((ζ^v * X) * ((ζ^(p^(j-i)-1 : ℕ))^v * Y) *
      ((ζ^(-ε*(p:ℤ)^(j-i)))^u * Z) = X*Y*Z) ↔
    (v ≡ ε * u [ZMOD (p:ℤ)^i]) := by
  have hn : 0 < p^j := pow_pos hp.pos _
  have hq : 1 ≤ p^(j-i) := pow_pos hp.pos _
  have hη : IsPrimitiveRoot (ζ^(p^(j-i))) (p^i) :=
    hz.pow hn (by rw [← pow_add, Nat.sub_add_cancel hij.le])
  have he : ζ^v * (ζ^(p^(j-i)-1 : ℕ))^v * (ζ^(-ε*(p:ℤ)^(j-i)))^u =
      (ζ^(p^(j-i)))^(v - ε*u) := by
    rw [← zpow_natCast ζ (p^(j-i)-1), ← zpow_natCast ζ (p^(j-i)),
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hz.ne_zero hn.ne'),
      ← zpow_add₀ (hz.ne_zero hn.ne'), Int.natCast_sub hq, Int.natCast_pow,
      Int.natCast_one]
    congr 1
    ring
  rw [show (ζ^v * X) * ((ζ^(p^(j-i)-1 : ℕ))^v * Y) *
      ((ζ^(-ε*(p:ℤ)^(j-i)))^u * Z) =
      (ζ^v * (ζ^(p^(j-i)-1 : ℕ))^v * (ζ^(-ε*(p:ℤ)^(j-i)))^u) * (X*Y*Z) by ring,
    he, mul_eq_right₀ (mul_ne_zero (mul_ne_zero hx hy) hz'),
    hη.zpow_eq_one_iff_dvd, Int.natCast_pow, Int.modEq_iff_dvd, ← neg_sub v (ε*u), dvd_neg]

end DB01

namespace DB01
open Finset

abbrev Edge := ℕ × ℕ × ℤ

def Valid (S : Finset ℕ) (E : Finset Edge) : Prop :=
  ∀ e ∈ E, e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.1 < e.2.1 ∧ |e.2.2| = 1

def Compatible (p : ℕ) (β : ℕ → ℤ) (e : Edge) : Prop :=
  β e.2.1 ≡ e.2.2 * β e.1 [ZMOD (p:ℤ)^e.1]

def Broken (p : ℕ) (E : Finset Edge) (β : ℕ → ℤ) : Finset Edge :=
  E.filter fun e => ¬(β e.2.1 ≡ e.2.2 * β e.1 [ZMOD (p:ℤ)^e.1])

def NoShift (p : ℕ) (S : Finset ℕ) (β : ℕ → ℤ) : Prop :=
  ¬∃ b : ℤ, ∀ i ∈ S, β i ≡ b [ZMOD (p:ℤ)^i]

def Colors (S : Finset ℕ) (E : Finset Edge) (t : ℕ) : Prop :=
  ∃ r ∈ S, ∃ c : ℕ → ℤ, (∀ i ∈ S, |c i| ≤ 1) ∧
    (∃ i ∈ S, ∃ k ∈ S, r ≤ i ∧ r ≤ k ∧ c i ≠ c k) ∧
    (E.filter fun e => r ≤ e.1 ∧ c e.2.1 ≠ e.2.2 * c e.1).card ≤ t

private def paint (m t x : ℤ) :=
  (if x ≡ t [ZMOD m] then (1:ℤ) else 0) - (if x ≡ -t [ZMOD m] then 1 else 0)

private lemma paint_abs (m t x : ℤ) : |paint m t x| ≤ 1 := by
  unfold paint
  split_ifs <;> norm_num

private lemma paint_congr {m x y : ℤ} (t : ℤ) (h : x ≡ y [ZMOD m]) :
    paint m t x = paint m t y := by
  have r (z : ℤ) : (x ≡ z [ZMOD m]) ↔ y ≡ z [ZMOD m] :=
    ⟨h.symm.trans, h.trans⟩
  simp only [paint, r]

private lemma paint_neg (m t x : ℤ) : paint m t (-x) = -paint m t x := by
  have h (z : ℤ) : (-x ≡ z [ZMOD m]) ↔ x ≡ -z [ZMOD m] := by
    constructor
    · intro he
      simpa using he.neg
    · intro he
      simpa using he.neg
  simp only [paint,h,neg_neg,neg_sub]

private lemma paint_self {p r : ℕ} (hp : Odd p) {x y : ℤ}
    (hne : ¬ x ≡ 0 [ZMOD (p:ℤ)^r]) (hd : ¬ x ≡ y [ZMOD (p:ℤ)^r]) :
    paint ((p:ℤ)^r) x x ≠ paint ((p:ℤ)^r) x y := by
  have hh : ¬ x ≡ -x [ZMOD (p:ℤ)^r] := by
    intro h
    have hf : (p:ℤ)^r ∣ x*2 := by
      have := Int.modEq_iff_dvd.mp h.symm
      rwa [show x*2 = x - -x by ring]
    apply hne
    apply Int.modEq_zero_iff_dvd.mpr
    apply Int.dvd_of_dvd_mul_left_of_gcd_one hf
    rw [Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.coprime_two_left.mpr (hp.pow (n := r))).symm
  have h' : ¬ y ≡ x [ZMOD (p:ℤ)^r] := fun h => hd h.symm
  simp only [paint, Int.ModEq.refl, hh, h', ite_true, ite_false]
  split <;> norm_num

theorem colors_of_shift {p t : ℕ} {S : Finset ℕ} {E : Finset Edge}
    (hp : Odd p) (hS : S.Nonempty) (hE : Valid S E) (β : ℕ → ℤ)
    (hb : NoShift p S β) (hsize : (Broken p E β).card ≤ t) : Colors S E t := by
  let k := S.max' hS
  have hk : k ∈ S := max'_mem S hS
  have ht : ¬∀ i ∈ S, β i ≡ β k [ZMOD (p:ℤ)^i] := fun h => hb ⟨β k,h⟩
  obtain ⟨r,hr,hd⟩ := not_forall.mp ht |>.imp fun i h => not_forall.mp h
  have hrk : r ≤ k := le_max' S r hr
  have hpaint : ∃ z : ℤ, paint ((p:ℤ)^r) z (β r) ≠ paint ((p:ℤ)^r) z (β k) := by
    by_cases h0 : β r ≡ 0 [ZMOD (p:ℤ)^r]
    · exact ⟨β k,Ne.symm (paint_self hp (fun h => hd (h0.trans h.symm)) (fun h => hd h.symm))⟩
    · exact ⟨β r,paint_self hp h0 hd⟩
  obtain ⟨z,hz⟩ := hpaint
  refine ⟨r,hr,fun i => paint ((p:ℤ)^r) z (β i),fun i _ => paint_abs _ _ _,
    ⟨r,hr,k,hk,le_rfl,hrk,hz⟩,le_trans (card_le_card ?_) hsize⟩
  intro e he
  obtain ⟨he,hri,hn⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨he,fun h => hn ?_⟩
  dsimp only
  rw [paint_congr z (Int.ModEq.of_dvd (pow_dvd_pow _ hri) h)]
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp (hE e he).2.2.2 with hε|hε
  · simp [hε]
  · simp [hε,paint_neg]

end DB01

namespace DB01
open Finset

theorem shift_of_colors {p a t : ℕ} {S : Finset ℕ} {E : Finset Edge}
    (h3 : 3 ≤ p) (hS : S ⊆ Icc 1 a) (hE : Valid S E) (hc : Colors S E t) :
    ∃ β : ℕ → ℤ, NoShift p S β ∧ (Broken p E β).card ≤ t := by
  obtain ⟨r,hr,c,hc,⟨i,hi,k,hk,hri,hrk,hne⟩,hs⟩ := hc
  have h₁ := (mem_Icc.mp (hS hr)).1
  let q := (p:ℤ)^(r-1)
  let β := fun j => if r ≤ j then q*c j else 0
  refine ⟨β,?_,le_trans (card_le_card ?_) hs⟩
  · rintro ⟨b,hb⟩
    have h₀ := (Int.ModEq.of_dvd (pow_dvd_pow (p:ℤ) hri) (hb i hi)).trans
      (Int.ModEq.of_dvd (pow_dvd_pow (p:ℤ) hrk) (hb k hk)).symm
    have he : (p:ℤ)^r = q*p := by
      dsimp [q]
      rw [← pow_succ,Nat.sub_add_cancel h₁]
    simp only [he,β,hri,hrk,ite_true] at h₀
    have hq : q ≠ 0 := pow_ne_zero _ (by omega)
    have hd := Int.modEq_iff_dvd.mp (Int.ModEq.mul_left_cancel' hq h₀)
    have hl := abs_le.mp (hc i hi)
    have hk' := abs_le.mp (hc k hk)
    have he' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact hne (by omega)
  · intro e he
    obtain ⟨he,hf⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he,?_⟩
    by_cases hle : r ≤ e.1
    · refine ⟨hle,fun heq => hf ?_⟩
      have hle' := hle.trans (hE e he).2.2.1.le
      have hβ : β e.2.1 = e.2.2 * β e.1 := by
        simp only [β,hle,hle',ite_true,heq]
        ring
      exact hβ ▸ Int.ModEq.refl _
    · apply False.elim
      apply hf
      simp only [β,hle,ite_false,mul_zero]
      apply Int.modEq_zero_iff_dvd.mpr
      split
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show e.1 ≤ r-1 by omega)) _
      · exact dvd_zero _

end DB01


namespace DB01

theorem probe_eq {p a i j : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j)
    (hja : j ≤ a) {ε : ℤ} (hε : |ε| = 1) (u v : ℕ → ℤ) (β : ℕ → ℤ)
    (h : ∀ k ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^k) →
      amp (p^a) ζ v = ζ^(β k) * amp (p^a) ζ u)
    (hui : i ∈ act p a u) (huj : j ∈ act p a u) (ζ : ℂ)
    (hz : IsPrimitiveRoot ζ (p^j)) :
    (amp (p^a) ζ (triple p a v (i,j,ε)) = amp (p^a) ζ (triple p a u (i,j,ε))) ↔
      β j ≡ ε * β i [ZMOD (p:ℤ)^i] := by
  obtain ⟨hy,hw⟩ := edge_roots hp hij hε hz
  have hj := hi.trans hij.le
  have hia := hij.le.trans hja
  rw [triple_amp hp hij hja ε v hz, triple_amp hp hij hja ε u hz,
    h j hja ζ hz, h j hja _ hy, h i hia _ hw]
  exact phase_iff hp hij hz ε (β i) (β j) _ _ _
    ((active_iff hp hj hja u hz).mp huj)
    ((active_iff hp hj hja u hy).mp huj)
    ((active_iff hp hi hia u hw).mp hui)

end DB01

namespace DB01
open Finset
open scoped Classical

noncomputable def damaged (p a : ℕ) (E : Finset Edge) (u v : ℕ → ℤ) :=
  E.filter fun e => ∃ x ∈ range (p^a),
    L p a (triple p a u e) e.2.1 x ≠ L p a (triple p a v e) e.2.1 x

theorem damage_eq {p a : ℕ} (hp : p.Prime) {S : Finset ℕ} {E : Finset Edge}
    (hS : S ⊆ Icc 1 a) (hE : Valid S E)
    (u v : ℕ → ℤ) (β : ℕ → ℤ)
    (h : ∀ k ≤ a, ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^k) →
      amp (p^a) ζ v = ζ^(β k) * amp (p^a) ζ u)
    (hu : act p a u = S) : damaged p a E u v = Broken p E β := by
  apply filter_congr
  rintro ⟨i,j,ε⟩ he
  obtain ⟨hsi,hsj,hij,hε⟩ := hE _ he
  have hi := (mem_Icc.mp (hS hsi)).1
  obtain ⟨hj,hja⟩ := mem_Icc.mp (hS hsj)
  have hl := layer_iff hp hj hja (triple p a v (i,j,ε)) (triple p a u (i,j,ε))
  have hz := Complex.isPrimitiveRoot_exp (p^j) (pow_ne_zero _ hp.ne_zero)
  have hζ := probe_eq hp hi hij hja hε u v β h (hu.symm ▸ hsi) (hu.symm ▸ hsj)
  constructor
  · rintro ⟨x,hx,hn⟩ hb
    exact hn ((hl.mpr (fun z hz' => (hζ z hz').mpr hb)) x hx).symm
  · intro hb
    by_contra hn
    apply hb
    apply (hζ _ hz).mp
    refine hl.mp ?_ _ hz
    intro x hx
    exact Eq.symm (not_not.mp fun hne => hn ⟨x,hx,hne⟩)

end DB01

theorem Conjectures.TriangleLogSaving.Db01 : (open scoped Classical in
∀ p a : ℕ, p.Prime → 3 ≤ p → 1 ≤ a →
let n := p^a
let I := Finset.range n
let D := fun (u : ℕ → ℤ) (b h : ℕ) =>
 ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
 if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0
let M := fun (u : ℕ → ℤ) (i r : ℕ) =>
 ∑ x ∈ I, if x % (p^i) = r % (p^i) then u x else 0
let L := fun (u : ℕ → ℤ) (i r : ℕ) => (p:ℤ)*M u i r - M u (i-1) r
let act := fun u : ℕ → ℤ => (Finset.Icc 1 a).filter fun i => ∃ x ∈ I, L u i x ≠ 0
∀ (S : Finset ℕ) (E : Finset (ℕ × ℕ × ℤ)), S ⊆ Finset.Icc 1 a → 2 ≤ S.card →
 (∀ e ∈ E, e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.1 < e.2.1 ∧ |e.2.2| = 1) →
let probe := fun (u : ℕ → ℤ) (e : ℕ × ℕ × ℤ) =>
 let b := p^(e.2.1-e.1)
 let f := fun h : ℕ => ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
  if ((x:ℤ)+((b:ℤ)-1)*y-e.2.2*b*z-h) % (n:ℤ) = 0 then u x*u y*u z else 0
 L f e.2.1
∀ t : ℕ,
 (∃ u v : ℕ → ℤ, (∀ x ∈ I, 0 ≤ u x ∧ 0 ≤ v x) ∧ act u = S ∧ act v = S ∧
   (∀ h ∈ I, D u 2 h = D v 2 h) ∧
   (∃ z : ℤ, (∀ x ∈ I, u x ≤ z) ∧ ∃ x ∈ I, z < v x) ∧
   (E.filter fun e => ∃ x ∈ I, probe u e x ≠ probe v e x).card ≤ t) ↔
 (∃ r ∈ S, ∃ c : ℕ → ℤ, (∀ i ∈ S, |c i| ≤ 1) ∧
   (∃ i ∈ S, ∃ k ∈ S, r ≤ i ∧ r ≤ k ∧ c i ≠ c k) ∧
   (E.filter fun e => r ≤ e.1 ∧ c e.2.1 ≠ e.2.2 * c e.1).card ≤ t)) := by
  classical
  intro p a hp h3 _ n I D M L act S E hS h2 hE probe t
  have he : DB01.Valid S E := hE
  constructor
  · rintro ⟨u,v,_,hu,_,hd,hpks,hcost⟩
    have hd' : ∀ x ∈ Finset.range (p^a), DB01.D p a u x = DB01.D p a v x := by
      intro x hx
      simpa only [DB01.D,D,I,n,show (2:ℕ)-1=1 by decide,one_mul] using hd x hx
    have hb (i : ℕ) : ∃ j : ℤ, i ≤ a → ∀ ζ : ℂ, IsPrimitiveRoot ζ (p^i) →
        DB01.amp (p^a) ζ v = ζ^j * DB01.amp (p^a) ζ u := by
      by_cases hi : i ≤ a
      · obtain ⟨j,hj⟩ := DB01.torsion hp h3 hi u v hd'
        exact ⟨j,fun _ => hj⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    let β := fun i => Classical.choose (hb i)
    have hβ := fun i => Classical.choose_spec (hb i)
    have hu' : DB01.act p a u = S := hu
    have hc := DB01.peak_clash hp u v β hβ hpks
    rw [hu'] at hc
    apply DB01.colors_of_shift (hp.odd_of_ne_two (by omega))
      (Finset.card_pos.mp (show 0 < S.card by omega)) he β hc
    rw [← DB01.damage_eq hp hS he u v β hβ hu']
    exact hcost
  · intro hc
    obtain ⟨β,hb,hs⟩ := DB01.shift_of_colors h3 hS he (show DB01.Colors S E t from hc)
    obtain ⟨u,v,hw,hpeak,hβ,hu,hv⟩ := DB01.witness hp h3 S hS β hb
    refine ⟨u,v,hw,hu,hv,?_,hpeak,?_⟩
    · intro x hx
      simpa only [DB01.D,D,I,n,show (2:ℕ)-1=1 by decide,one_mul] using
        DB01.deq hp u v β hβ h3 x hx
    · rw [← DB01.damage_eq hp hS he u v β hβ hu] at hs
      exact hs
