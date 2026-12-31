import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Round
import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Max

namespace GH03
open Finset
noncomputable section

def phase (n b x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (b:ℂ) * (x:ℂ) / (n:ℂ))
def ph (n : ℕ) (C : Finset ℕ) (b : ℕ) := (∑ x ∈ C, phase n b x) / (C.card : ℂ)
def pairs (C D : Finset ℕ) (z : ℕ) :=
  (((C ×ˢ D).filter fun u => u.1 + u.2 = z).card:ℝ)
def delta (n : ℕ) := ∏ p ∈ (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n),
  ((p:ℝ)-1)/((p:ℝ)-2)
def base (n : ℕ) := (n:ℝ)/(Real.log n)^2 * delta n
def moment (n : ℕ) (Y : Finset ℕ) := ∑ b ∈ Finset.range n, ‖ph n Y b‖^3

def ee (u : ℝ) := Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
def wave (Y : Finset ℕ) (t : ℝ) := ∑ x ∈ Y, ee ((x:ℝ) * t)
def units (q : ℕ) := (Finset.range q).filter (fun a => Nat.Coprime a q)
def moduli (R : ℕ) (D : Finset ℕ) :=
  (Finset.Icc 1 R).filter fun q => Squarefree q ∧ Disjoint q.primeFactors D ∧ Odd q
def wt (n p : ℕ) := if p ∣ n then (1:ℝ)/((p:ℝ)-1) else (2:ℝ)/((p:ℝ)-2)
def mass (n R : ℕ) (D : Finset ℕ) :=
  ∑ q ∈ moduli R D, ∏ p ∈ q.primeFactors, wt n p

end
end GH03

namespace GH03
open Finset
open scoped ComplexConjugate
noncomputable section

def dFourier (n : ℕ) (f : ℕ → ℝ) (b : ℕ) : ℂ :=
  ∑ x ∈ range n, (f x : ℂ) * phase n b x

theorem ee_phase (x a p : ℕ) : ee ((x:ℝ) * ((a:ℝ)/p)) = phase p a x := by
  unfold ee phase
  push_cast
  congr 1
  ring

theorem harm_norm (n b x : ℕ) : ‖phase n b x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

theorem harm_add (n b x y : ℕ) : phase n b (x+y) = phase n b x * phase n b y := by
  unfold phase
  rw [← Complex.exp_add, Nat.cast_add]
  congr 1
  ring

private theorem harm_pow (n b x : ℕ) :
    phase n b x = (Complex.exp (2 * (Real.pi:ℂ) * Complex.I / (n:ℂ)) ^ x)^b := by
  unfold phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem ee_sum {p : ℕ} (hp : 0 < p) (x : ℕ) :
    (∑ a ∈ range p, ee ((x:ℝ) * ((a:ℝ)/p))) = if p ∣ x then (p:ℂ) else 0 := by
  let ζ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / (p:ℂ))
  have hz : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne'
  simp only [ee_phase, harm_pow]
  change (∑ a ∈ range p, (ζ^x)^a) = _
  by_cases h : p ∣ x
  · simp [(hz.pow_eq_one_iff_dvd _).mpr h, h]
  rw [ite_eq_right h]
  have hg := geom_sum_mul (ζ^x) p
  rw [pow_right_comm ζ x p,hz.pow_eq_one,one_pow,sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right
    (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd x).mp h))

private theorem harm_conj (n b x : ℕ) : conj (phase n b x) = (phase n b x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,harm_norm]
  simp

private theorem harm_orth {n x y : ℕ} (hx : x ∈ range n) (hy : y ∈ range n) :
    (∑ b ∈ range n, phase n b x * conj (phase n b y)) =
      if x = y then (n:ℂ) else 0 := by
  by_cases hxy : x = y
  · subst y
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, harm_norm]
  rw [ite_eq_right hxy]
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (mem_range.mp hx)
  let ζ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / (n:ℂ))
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hp : (ζ^x/ζ^y)^n = 1 := by
    rw [div_pow, pow_right_comm ζ x n, pow_right_comm ζ y n, hz.pow_eq_one,
      one_pow,one_pow,div_one]
  have hd : ζ^x/ζ^y ≠ 1 := fun eq => hxy (hz.pow_inj (mem_range.mp hx) (mem_range.mp hy)
    ((div_eq_one_iff_eq (pow_ne_zero y (hz.ne_zero hn))).mp eq))
  have h := geom_sum_mul (ζ^x/ζ^y) n
  rw [hp,sub_self] at h
  refine Eq.trans ?_ ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hd))
  refine sum_congr rfl fun b _ => ?_
  rw [harm_conj,harm_pow,harm_pow,div_pow,div_eq_mul_inv]
  rfl

theorem parseval {n : ℕ} (f : ℕ → ℝ) :
    (∑ b ∈ range n, ‖dFourier n f b‖^2) = (n:ℝ)*∑ x ∈ range n, f x^2 := by
  have row (x : ℕ) (hx : x ∈ range n) :
      (∑ b ∈ range n, (f x : ℂ)*phase n b x * conj (dFourier n f b)) =
      (n:ℂ) * (f x : ℂ)^2 := by
    simp only [dFourier,map_sum,map_mul,Complex.conj_ofReal,mul_sum]
    rw [sum_comm]
    have ent (y : ℕ) (hy : y ∈ range n) :
        (∑ b ∈ range n, (f x : ℂ)*phase n b x * ((f y:ℂ)*conj (phase n b y))) =
        (f x:ℂ)*(f y:ℂ) * (if x = y then (n:ℂ) else 0) := by
      rw [← harm_orth hx hy, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [sum_eq_single_of_mem x hx]
    · rw [ent x hx,ite_eq_left rfl]
      ring
    · intro y hy hne
      rw [ent y hy,ite_eq_right (Ne.symm hne),mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_natCast,
    Complex.ofReal_pow]
  conv_lhs =>
    arg 2
    ext b
    lhs
    unfold dFourier
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl row

end
end GH03

namespace GH03
open Finset
open scoped ComplexConjugate
noncomputable section

theorem swell (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem wave_shift (Y : Finset ℕ) (t : ℝ) (a p : ℕ) :
    wave Y (t + a/p) = ∑ x ∈ Y, ee ((x:ℝ)*t) * phase p a x := by
  simp only [wave, mul_add, swell, ee_phase]

theorem prime_units {p : ℕ} (hp : p.Prime) : units p = (range p).erase 0 := by
  ext a
  simp only [units, mem_filter, mem_erase, mem_range]
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact ⟨fun h => ⟨fun ha => h.2 (ha ▸ dvd_zero p), h.1⟩,
    fun h => ⟨h.2, fun hd => (Nat.not_le.mpr h.2) (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) hd)⟩⟩

theorem prime_phase_sum {p x : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) :
    ∑ a ∈ units p, phase p a x = -1 := by
  have h := ee_sum hp.pos x
  simp only [ee_phase, ite_eq_right hx] at h
  rw [prime_units hp, sum_erase_eq_sub (mem_range.mpr hp.pos), h]
  simp [phase]

theorem phase_cancel (p a x n : ℕ) (hx : x ≤ n) :
    conj (phase p a n) * phase p a x = conj (phase p a (n-x)) := by
  have h : phase p a n = phase p a x * phase p a (n-x) := by
    rw [← harm_add, Nat.add_sub_of_le hx]
  rw [h, map_mul, mul_comm, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, harm_norm]
  simp

theorem prime_row {n p : ℕ} {Y : Finset ℕ} (hp : p.Prime)
    (hy : ∀ x ∈ Y, x ≤ n ∧ ¬ p ∣ x ∧ ¬ p ∣ n-x) (t : ℝ) :
    (∑ a ∈ units p, wave Y (t + (a:ℝ)/p)) = -wave Y t ∧
    (∑ a ∈ units p, conj (phase p a n) * wave Y (t + (a:ℝ)/p)) = -wave Y t := by
  simp only [wave_shift, mul_sum]
  constructor
  · rw [sum_comm, wave, ← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum, prime_phase_sum hp (hy x hx).2.1, mul_neg_one]
  · rw [sum_comm, wave, ← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    simp_rw [mul_left_comm (conj _) (ee _), phase_cancel p _ x n (hy x hx).1]
    rw [← mul_sum, ← map_sum, prime_phase_sum hp (hy x hx).2.2]
    simp

theorem prime_Norm {n p : ℕ} (hp : p.Prime) (h : ¬p ∣ n) :
    (∑ a ∈ units p, ‖1 + conj (phase p a n)‖^2) = 2 * ((p:ℝ)-2) := by
  have card : ((units p).card:ℂ) = (p:ℂ) - 1 := by
    rw [prime_units hp, card_erase_of_mem (mem_range.mpr hp.pos), card_range,
      Nat.cast_sub hp.pos, Nat.cast_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have aux (a : ℕ) :
      ((‖1 + conj (phase p a n)‖^2 : ℝ):ℂ) =
      2 + phase p a n + conj (phase p a n) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_one, starRingEnd_self_apply,
      right_distrib, one_mul, mul_add, mul_one, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, harm_norm]
    push_cast
    ring
  simp_rw [aux, sum_add_distrib, ← map_sum, prime_phase_sum hp h]
  rw [sum_const, nsmul_eq_mul, card]
  simp only [map_neg, map_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub,
    Complex.ofReal_natCast]
  ring

theorem wave_Cauchy {p : ℕ} (A W : ℕ → ℂ) :
    ‖∑ a ∈ units p, A a * W a‖^2 ≤
    (∑ a ∈ units p, ‖A a‖^2)*(∑ a ∈ units p, ‖W a‖^2) := by
  have h := norm_sum_le (units p) (fun a => A a * W a)
  simp only [norm_mul] at h
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem shift_energy {n p : ℕ} {Y : Finset ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hy : ∀ x ∈ Y, x ≤ n ∧ ¬ p ∣ x ∧ ¬ p ∣ n-x) (t : ℝ) :
    wt n p * ‖wave Y t‖^2 ≤ ∑ a ∈ units p, ‖wave Y (t+(a:ℝ)/p)‖^2 := by
  obtain ⟨hs,hr⟩ := prime_row hp hy t
  have hp' : (2:ℝ) < p := by exact_mod_cast hp2
  unfold wt
  split
  next _ =>
    have h := wave_Cauchy (p := p) (fun _ => 1) (fun a => wave Y (t+(a:ℝ)/p))
    simp only [one_mul, hs, norm_neg, norm_one, one_pow, sum_const, nsmul_eq_mul,
      mul_one] at h
    have card : ((units p).card:ℝ) = (p:ℝ) - 1 := by
      rw [prime_units hp, card_erase_of_mem (mem_range.mpr hp.pos), card_range,
        Nat.cast_sub hp.pos, Nat.cast_one]
    rw [card, mul_comm ((p:ℝ)-1)] at h
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    exact h
  next hn =>
    have h := wave_Cauchy (p := p) (fun a => 1 + conj (phase p a n))
      (fun a => wave Y (t+(a:ℝ)/p))
    simp only [add_mul, one_mul, sum_add_distrib, hr, hs, prime_Norm hp hn,
      ← two_mul, norm_neg, norm_mul, show ‖(2:ℂ)‖ = 2 by simp] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith

end
end GH03

namespace GH03
open Finset
noncomputable section

private def combine (r p : ℕ) (u : ℕ × ℕ) := (u.1*p + u.2*r) % (r*p)

private theorem combine_inj {r p : ℕ} (hc : r.Coprime p) :
    Set.InjOn (combine r p) (↑(units r ×ˢ units p)) := by
  rintro ⟨a,b⟩ h ⟨x,y⟩ h' he
  simp only [mem_coe, mem_product, units, mem_filter, mem_range] at h h'
  have he' : a*p+b*r ≡ x*p+y*r [MOD r*p] := he
  have h₁ := he'.of_dvd (Nat.dvd_mul_right r p)
  have h₂ := he'.of_dvd (Nat.dvd_mul_left p r)
  rw [Nat.add_mul_modulus_modEq_iff,Nat.modEq_add_mul_modulus_iff] at h₁
  rw [add_comm (a*p),add_comm (x*p),Nat.add_mul_modulus_modEq_iff,
    Nat.modEq_add_mul_modulus_iff] at h₂
  exact Prod.ext ((Nat.ModEq.cancel_right_of_coprime hc h₁).eq_of_lt_of_lt h.1.1 h'.1.1)
    ((Nat.ModEq.cancel_right_of_coprime hc.symm h₂).eq_of_lt_of_lt h.2.1 h'.2.1)

private theorem combine_subset {r p : ℕ} (hr : 0 < r) (hp : 0 < p) (hc : r.Coprime p) :
    (units r ×ˢ units p).image (combine r p) ⊆ units (r*p) := by
  intro z hz
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hz
  simp only [mem_product, units, mem_filter] at h
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hr hp)),?_⟩
  change Nat.gcd ((a*p+b*r) % (r*p)) (r*p) = 1
  rw [← Nat.gcd_rec]
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · exact ((Nat.coprime_add_mul_right_left _ _ _).mpr
      (Nat.coprime_mul_iff_left.mpr ⟨h.1.2,hc.symm⟩)).symm
  · rw [add_comm (a*p)]
    exact ((Nat.coprime_add_mul_right_left _ _ _).mpr
      (Nat.coprime_mul_iff_left.mpr ⟨h.2.2,hc⟩)).symm

private theorem ee_nat_shift (s : ℝ) (m : ℕ) : ee (s + m) = ee s := by
  unfold ee
  rw [← mul_one (Complex.exp (((2*Real.pi*s:ℝ):ℂ)*Complex.I)),
    ← Complex.exp_nat_mul_two_pi_mul_I m,← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem combine_wave (Y : Finset ℕ) (t : ℝ) {r p : ℕ}
    (hr : 0 < r) (hp : 0 < p) (a b : ℕ) :
    wave Y (t + (a:ℝ)/r + (b:ℝ)/p) =
      wave Y (t + (combine r p (a,b):ℝ)/(r*p : ℕ)) := by
  let z := a*p+b*r
  let d := z / (r*p)
  have he : (combine r p (a,b):ℝ) + (r:ℝ)*p*d = (a:ℝ)*p+(b:ℝ)*r := by
    exact_mod_cast (show combine r p (a,b) + r*p*d = a*p+b*r from Nat.mod_add_div z (r*p))
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have ht : t + (a:ℝ)/r + (b:ℝ)/p = t + (combine r p (a,b):ℝ)/(r*p : ℕ) + (d:ℝ) := by
    rw [Nat.cast_mul]
    field_simp
    linarith
  unfold wave
  refine sum_congr rfl fun x _ => ?_
  rw [ht,mul_add,← Nat.cast_mul,ee_nat_shift]

theorem crt_energy (Y : Finset ℕ) (t : ℝ) {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (hc : r.Coprime p) :
    (∑ a ∈ units r, ∑ b ∈ units p, ‖wave Y (t + (a:ℝ)/r + (b:ℝ)/p)‖^2) ≤
      ∑ c ∈ units (r*p), ‖wave Y (t + (c:ℝ)/(r*p : ℕ))‖^2 := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (combine_subset hr hp hc)
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image (combine_inj hc),sum_product]
  exact le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [combine_wave Y t hr hp a b])

end
end GH03

namespace GH03
open Finset
noncomputable section

def sifted (n : ℕ) (Y : Finset ℕ) :=
  ∀ x ∈ Y, 2*x < n ∧ (n-x).Prime ∧ n < x.minFac^4

theorem sifted_prime {n R p : ℕ} {Y : Finset ℕ}
    (hR : 2*R^4 < n) (hy : sifted n Y) (hp : p.Prime) (hle : p ≤ R) :
    ∀ x ∈ Y, x ≤ n ∧ ¬ p ∣ x ∧ ¬ p ∣ n-x := by
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hy x hx
  have h4 := Nat.le_self_pow (by decide : 4 ≠ 0) R
  refine ⟨by omega, ?_, ?_⟩
  · intro hd
    have h5 := Nat.pow_le_pow_left ((Nat.minFac_le_of_dvd hp.two_le hd).trans hle) 4
    omega
  · intro hd
    have h5 := (Nat.dvd_prime h2).mp hd
    have h6 := hp.two_le
    omega

theorem sifted_range {n : ℕ} {Y : Finset ℕ} (hy : sifted n Y) : Y ⊆ range (n+1) := by
  intro x hx
  have := (hy x hx).1
  rw [mem_range]
  omega

theorem weight_nonneg (n p : ℕ) (hp : 2 < p) : 0 ≤ wt n p := by
  have hp' : (2:ℝ) < p := by exact_mod_cast hp
  unfold wt
  split <;> exact div_nonneg (by norm_num) (by linarith)

theorem good_odd_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) : 2 < p := by
  have h := hp.two_le
  have h' := ho.not_two_dvd_nat
  omega

theorem lifted {n R : ℕ} {Y : Finset ℕ} (hR : 2*R^4 < n) (hy : sifted n Y)
    (t : ℝ) (q : ℕ) (hq : 0 < q) (hle : q ≤ R) (hsq : Squarefree q) (ho : Odd q) :
    (∏ p ∈ q.primeFactors, wt n p) * ‖wave Y t‖^2 ≤
    ∑ a ∈ units q, ‖wave Y (t + (a:ℝ)/q)‖^2 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : q = 1
    · subst q
      have hu : units 1 = {0} := by simp [units]
      simp [hu]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r, rfl⟩ := hd
    rw [Nat.mul_comm p r] at hq hle hsq ho ih ⊢
    have hr : 0 < r := Nat.pos_of_mul_pos_right hq
    have hlt : r < r*p := by
      have := Nat.mul_lt_mul_of_pos_left hp.one_lt hr
      simpa using this
    obtain ⟨hcop,hsqr,_⟩ := squarefree_mul_iff.mp hsq
    have hc := Nat.coprime_iff_isRelPrime.mpr hcop
    obtain ⟨hor,hop⟩ := Nat.odd_mul.mp ho
    have hp2 := good_odd_prime hp hop
    have hpR := (Nat.le_of_dvd hq (Nat.dvd_mul_left p r)).trans hle
    have hi := ih r hlt hr (hlt.le.trans hle) hsqr hor
    rw [Nat.primeFactors_mul hr.ne' hp.ne_zero, prod_union hc.disjoint_primeFactors,
      hp.primeFactors, prod_singleton, mul_comm _ (wt n p), mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi (weight_nonneg n p hp2)).trans ?_
    rw [mul_sum]
    refine le_trans ?_ (crt_energy Y t hr hp.pos hc)
    exact sum_le_sum fun a _ => shift_energy hp hp2 (sifted_prime hR hy hp hpR) _

end
end GH03

namespace GH03
open Finset
noncomputable section

theorem make_scale {n : ℕ} (hn : 2^64 ≤ n) : ∃ X : ℕ,
    2 ≤ X ∧ X ≤ n ∧ 2*(X^8)^4 < n ∧ Real.log n ≤ 128 * Real.log X := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have hk := Nat.log_mono_right (b := 2) hn
  rw [Nat.log_pow (by decide)] at hk
  let m := Nat.log 2 n / 64
  have h1 : 1 ≤ m := by unfold m; omega
  have h2 : m*(8*4) + 1 < Nat.log 2 n := by unfold m; omega
  have h3 : (Nat.log 2 n).succ ≤ m*128 := by unfold m; omega
  have h4 := Nat.pow_log_le_self 2 hn0.ne'
  refine ⟨2^m, Nat.one_lt_pow (by omega) (by decide),
    (Nat.pow_le_pow_right (by decide) (show m ≤ Nat.log 2 n by omega)).trans h4, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, mul_comm, ← pow_succ]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by decide) h2) h4
  · have hu := (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le.trans
      (Nat.pow_le_pow_right (by decide) h3)
    rw [pow_mul] at hu
    have hv : (n:ℝ) ≤ ((↑(2^m : ℕ):ℝ))^128 := by exact_mod_cast hu
    have h := Real.log_le_log (by positivity) hv
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h

theorem delta_pos (n : ℕ) : 0 < delta n := by
  apply prod_pos
  intro p hp
  have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  exact div_pos (by linarith) (by linarith)

theorem base_pos {n : ℕ} (hn : 1 < n) : 0 < base n := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have h' := Real.log_pos h
  exact mul_pos (by positivity) (delta_pos n)

end
end GH03

namespace GH03
open Finset

private theorem small_rat {n : ℕ} (hn : 0 < n) (x : ℚ) (hden : x.den ≤ n)
    (hx : |(x:ℝ)| < 1 / (n:ℝ)) : x = 0 := by
  by_contra h
  have ha : (1:ℝ) ≤ |(x.num:ℝ)| := by
    exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr h)
  have hd : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  have hdn : (x.den:ℝ) ≤ n := by exact_mod_cast hden
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Rat.cast_def, abs_div, abs_of_pos hd] at hx
  exact hx.not_ge ((one_div_le_one_div_of_le hd hdn).trans (div_le_div_of_nonneg_right ha hd.le))

private theorem unique_near {n R : ℕ} (hn : 0 < n) (hR : 2 * R^4 < n)
    {t : ℝ} {x y : ℚ}
    (hx : x.den ≤ R^2 ∧ |t - (x:ℝ)| < 1 / (2*(n:ℝ)))
    (hy : y.den ≤ R^2 ∧ |t - (y:ℝ)| < 1 / (2*(n:ℝ))) :
    x = y := by
  apply sub_eq_zero.mp
  apply small_rat hn
  · calc
      _ ≤ x.den * y.den :=
        Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      _ ≤ R^2 * R^2 := Nat.mul_le_mul hx.1 hy.1
      _ = R^4 := by ring
      _ ≤ n := by omega
  · rw [Rat.cast_sub]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hsum : 1 / (2*(n:ℝ)) + 1 / (2*(n:ℝ)) = 1 / (n:ℝ) := by
      field_simp
      ring
    rw [← hsum]
    have hx' := abs_lt.mp hx.2
    have hy' := abs_lt.mp hy.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem small_integer {n b c : ℕ} (hn : 0 < n) (hb : b < n) (hc : c < n)
    (x : ℚ) (hd : x.den = 1)
    (hx : |(b:ℝ)/n - (c:ℝ)/n - (x:ℝ)| < 1/(2*(n:ℝ))) :
    b = c ∧ x = 0 := by
  have hm : (x:ℝ) = (x.num:ℝ) := by simp only [Rat.cast_def, hd, Nat.cast_one, div_one]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : |(b:ℝ) - c - (x.num:ℝ)*n| < 1 := by
    have h := (lt_div_iff₀ (show (0:ℝ) < 2*n by positivity)).mp hx
    rw [hm, show (b:ℝ)/n - (c:ℝ)/n - (x.num:ℝ) =
        ((b:ℝ) - c - (x.num:ℝ)*n)/n by field_simp,
      abs_div, abs_of_pos hn'] at h
    have hr : |(b:ℝ) - c - (x.num:ℝ)*n| / n * (2*(n:ℝ)) =
        2*|(b:ℝ) - c - (x.num:ℝ)*n| := by field_simp
    linarith
  have h2 : |(b:ℤ) - c - x.num*n| < 1 := by exact_mod_cast h1
  rw [abs_lt] at h2
  have h0 : x.num = 0 := by
    rcases lt_trichotomy x.num 0 with h | h | h
    · have hh := mul_le_mul_of_nonneg_right (show x.num ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · exact h
    · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ x.num by omega) (Int.natCast_nonneg n)
      omega
  rw [h0,zero_mul,sub_zero] at h2
  exact ⟨by omega, not_ne_iff.mp (fun h => Rat.num_ne_zero.mpr h h0)⟩

private theorem den_reduced {a q : ℕ} (ha : a ∈ units q) :
    ((a:ℚ)/q).den = q := by
  have hq : 0 < q := Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
  have hcop : (a:ℤ).natAbs.Coprime (q:ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using (mem_filter.mp ha).2
  have h := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := (q:ℤ))
    (Int.natCast_pos.mpr hq) hcop
  rw [Int.cast_natCast, Int.cast_natCast] at h
  exact Int.ofNat_inj.mp h

private theorem unit_unique {a q a' q' : ℕ} (ha : a ∈ units q) (ha' : a' ∈ units q')
    {m : ℤ} (heq : ((a':ℚ)/q' - (a:ℚ)/q) + m = 0) :
    q = q' ∧ a = a' := by
  have aux (z d : ℕ) (hz : z ∈ units d) : 0 ≤ (z:ℚ)/d ∧ (z:ℚ)/d < 1 := by
    have hzd := mem_range.mp (mem_filter.mp hz).1
    have hd := Nat.zero_lt_of_lt hzd
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hzd)⟩
  have h := aux _ _ ha
  have h' := aux _ _ ha'
  have hm1 : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℚ) < (m:ℚ) by linarith)
  have hm2 : m < (1:ℤ) := by exact_mod_cast (show (m:ℚ) < 1 by linarith)
  have hm : m = 0 := by omega
  rw [hm, Int.cast_zero, add_zero, sub_eq_zero] at heq
  have hh := congrArg Rat.den heq
  rw [den_reduced ha', den_reduced ha] at hh
  subst q'
  have hq := Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
  have hnum := (div_left_inj₀ (show (q:ℚ) ≠ 0 by positivity)).mp heq
  exact ⟨rfl, by exact_mod_cast hnum.symm⟩

private theorem ban_prime {n R : ℕ} (hn : 0 < n) (hR : 2*R^4 < n) (b c : ℕ) :
    ∃ p : ℕ, ∀ x : ℚ, x.den ≤ R^2 →
      |(b:ℝ)/n - (c:ℝ)/n - (x:ℝ)| < 1/(2*(n:ℝ)) → x.den ≠ 1 →
      p.Prime ∧ p ∣ x.den := by
  by_cases h : ∃ x : ℚ, x.den ≤ R^2 ∧
      |(b:ℝ)/n - (c:ℝ)/n - (x:ℝ)| < 1/(2*(n:ℝ))
  · obtain ⟨x,hx⟩ := h
    refine ⟨x.den.minFac, ?_⟩
    intro y hyd hy hy1
    have hh : x = y := unique_near hn hR hx ⟨hyd,hy⟩
    subst y
    exact ⟨Nat.minFac_prime hy1, Nat.minFac_dvd _⟩
  · exact ⟨2, fun x h₁ h₂ _ => (h ⟨x,h₁,h₂⟩).elim⟩

theorem gap {n R : ℕ} {H : Finset ℕ} (hn : 0 < n) (hR : 2*R^4 < n)
    (hh : H ⊆ range n) :
    ∃ D : Finset ℕ, D.card ≤ H.card^2 ∧
      ∀ b ∈ H, ∀ c ∈ H, ∀ q ∈ moduli R D, ∀ q' ∈ moduli R D,
      ∀ a ∈ units q, ∀ a' ∈ units q', ∀ m : ℤ,
      |((b:ℝ)/n + (a:ℝ)/q) - ((c:ℝ)/n + (a':ℝ)/q') - (m:ℝ)| < 1/(2*(n:ℝ)) →
      b = c ∧ q = q' ∧ a = a' := by
  classical
  choose ban hban using ban_prime hn hR
  let D := (H ×ˢ H).image fun bc => ban bc.1 bc.2
  refine ⟨D, ?_, ?_⟩
  · exact (card_image_le).trans (by rw [card_product, sq])
  intro b hb c hc q hq q' hq' a ha a' ha' m hsmall
  obtain ⟨hq0, _, hqd, _⟩ := mem_filter.mp hq
  obtain ⟨hq0', _, hqd', _⟩ := mem_filter.mp hq'
  obtain ⟨hq1,hqr⟩ := mem_Icc.mp hq0
  obtain ⟨hq1',hqr'⟩ := mem_Icc.mp hq0'
  let x : ℚ := ((a':ℚ)/q' - (a:ℚ)/q) + m
  have hden : x.den ∣ q' * q := by
    unfold x
    rw [Rat.add_intCast_den]
    simpa only [den_reduced ha',den_reduced ha] using
      Rat.sub_den_dvd ((a':ℚ)/q') ((a:ℚ)/q)
  have hd : x.den ≤ R^2 := by
    rw [sq]
    exact (Nat.le_of_dvd (Nat.mul_pos hq1' hq1) hden).trans (Nat.mul_le_mul hqr' hqr)
  have hx : |(b:ℝ)/n - (c:ℝ)/n - (x:ℝ)| < 1/(2*(n:ℝ)) := by
    have h : (b:ℝ)/n - (c:ℝ)/n - (x:ℝ) =
        ((b:ℝ)/n + (a:ℝ)/q) - ((c:ℝ)/n + (a':ℝ)/q') - (m:ℝ) := by
      unfold x
      push_cast
      ring
    rw [h]
    exact hsmall
  have hd1 : x.den = 1 := by
    by_contra hne
    obtain ⟨hprime,hdiv⟩ := hban b c x hd hx hne
    have hmem : ban b c ∈ D :=
      mem_image.mpr ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,rfl⟩
    rcases hprime.dvd_mul.mp (hdiv.trans hden) with hp | hp
    · exact disjoint_left.mp hqd' (hprime.mem_primeFactors hp (by omega)) hmem
    · exact disjoint_left.mp hqd (hprime.mem_primeFactors hp (by omega)) hmem
  have he := small_integer hn (mem_range.mp (hh hb)) (mem_range.mp (hh hc)) x hd1 hx
  exact ⟨he.1,unit_unique ha ha' he.2⟩

end GH03

namespace GH03
open Finset

theorem large {n R : ℕ} {Y H : Finset ℕ}
    (hn : 0 < n) (hR : 2*R^4 < n) (hy : Y ⊆ range (n+1)) (hh : H ⊆ range n) :
    ∃ D : Finset ℕ, D.card ≤ H.card^2 ∧
      (∑ b ∈ H, ∑ q ∈ moduli R D, ∑ a ∈ units q,
        ‖wave Y ((b:ℝ)/n + (a:ℝ)/q)‖^2) ≤ 5 * (n:ℝ) * Y.card := by
  classical
  obtain ⟨D,hD,hgap⟩ := gap hn hR hh
  refine ⟨D,hD,?_⟩
  let A : Finset (ℕ × (Σ _ : ℕ, ℕ)) := H ×ˢ (moduli R D).sigma (fun q => units q)
  let x := fun p : ℕ × (Σ _ : ℕ, ℕ) => (p.1:ℝ)/n + (p.2.2:ℝ)/p.2.1
  let δ : ℝ := 1/(2*(n:ℝ))
  let e := A.equivFin.symm
  let f : ℕ → ℂ := fun k => if k ∈ Y then 1 else 0
  have hpos : 0 < δ := by unfold δ; positivity
  have hclose : ∀ i ∈ A, ∀ j ∈ A, ∀ m : ℤ, |x i - x j - (m:ℝ)| < δ → i = j := by
    rintro ⟨b,q,a⟩ hi ⟨c,q',a'⟩ hj m hm
    simp only [A,mem_product,mem_sigma] at hi hj
    obtain ⟨rfl,rfl,rfl⟩ :=
      hgap b hi.1 c hj.1 q hi.2.1 q' hj.2.1 a hi.2.2 a' hj.2.2 m hm
    rfl
  have hsep : ∀ i j : Fin A.card, i ≠ j →
      δ ≤ |x (e i).val - x (e j).val - ((round (x (e i).val - x (e j).val) : ℤ) : ℝ)| := by
    intro i j hij
    exact le_of_not_gt fun h =>
      hij (e.injective (Subtype.ext (hclose _ (e i).property _ (e j).property _ h)))
  have hweight : (∑ k ∈ range (n+1), ‖f k‖^2) = (Y.card:ℝ) := by
    calc
      _ = ∑ k ∈ range (n+1), if k ∈ Y then (1:ℝ) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ Y <;> simp [f,hk]
      _ = _ := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hy]
        simp
  have hw (t : ℝ) : (∑ k ∈ range (n+1), f k * ee ((k:ℝ)*t)) = wave Y t := by
    simp only [f,ite_mul,one_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hy]
    rfl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ) + max 1 (2/δ) = 5*(n:ℝ) := by
    have hp : 2/δ = 4*(n:ℝ) := by
      unfold δ
      rw [div_div_eq_mul_div]
      ring
    rw [hp, max_eq_right (by linarith)]
    ring
  have hs : (∑ i : Fin A.card,
      ‖∑ k ∈ range (n+1), f k * ee ((k:ℝ)*x (e i).val)‖^2) ≤
      ((n:ℝ) + max 1 (2/δ)) * ∑ k ∈ range (n+1), ‖f k‖^2 :=
    Conjectures.Goldbach.SelbergSharpLargeSieve A.card n (fun i => x (e i).val) δ f hpos hsep
  rw [hd, hweight] at hs
  simp only [hw] at hs
  refine le_trans (le_of_eq ?_) hs
  let g := fun p : ℕ × (Σ _ : ℕ, ℕ) => ‖wave Y (x p)‖^2
  calc
    _ = ∑ p ∈ A, g p := by
      unfold A
      rw [sum_product]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_sigma]
    _ = ∑ p : A, g p.val := (sum_coe_sort A g).symm
    _ = ∑ i : Fin A.card, g (e i).val :=
      (Equiv.sum_comp e (fun p : A => g p.val)).symm

end GH03

namespace GH03
open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation
noncomputable section

def kept (X : ℕ) (D : Finset ℕ) := X.primesLE.filter fun p => 2 < p ∧ p ∉ D

lemma weightPositive {X n p : ℕ} {D : Finset ℕ} (hp : p ∈ kept X D) : 0 < wt n p := by
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  unfold wt
  split <;> apply div_pos <;> linarith

private lemma densityUpper {X n p : ℕ} {D : Finset ℕ} (hp : p ∈ kept X D) :
    wt n p / (1 + wt n p) ≤ 2/(p:ℝ) := by
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  have h₁ : 0 < (p:ℝ) - 1 := by linarith
  have h₂ : 0 < (p:ℝ) - 2 := by linarith
  have h₃ : 0 < (p:ℝ) := by linarith
  rw [div_le_div_iff₀ (add_pos zero_lt_one (weightPositive hp)) h₃]
  unfold wt
  split <;> field_simp <;> linarith

private lemma wtNonneg {n R q : ℕ} {D : Finset ℕ} (hq : q ∈ moduli R D) :
    0 ≤ ∏ p ∈ q.primeFactors, wt n p := by
  refine prod_nonneg fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hq).2.2.2) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hl : (2:ℝ) < p := by exact_mod_cast (lt_of_le_of_ne h.two_le hp2.symm)
  unfold wt
  split <;> apply div_nonneg <;> linarith

lemma massTrunc_nonneg (n R : ℕ) (D : Finset ℕ) : 0 ≤ mass n R D :=
  sum_nonneg fun _ h => wtNonneg h

/- The first logarithmic moment truncation adapts SiftGU.retainHalf from
   Conjectures.TriangleLogSaving.Gf05, using the varying weights of this problem. -/
theorem mass_trunc (n X : ℕ) (hX : 2 ≤ X) (D : Finset ℕ) :
    (∏ p ∈ kept X D, (1+wt n p)) ≤ 2 * mass n (X^8) D := by
  let P := kept X D
  let T := P.powerset
  let V := fun t : Finset ℕ => ∏ p ∈ t, wt n p
  let G := ∏ p ∈ P, (1 + wt n p)
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  have prime (t : Finset ℕ) (ht : t ∈ T) (p : ℕ) (h : p ∈ t) : p.Prime :=
    hp _ (mem_powerset.mp ht h)
  have vpos (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ V t :=
    prod_nonneg fun _ h => (weightPositive (mem_powerset.mp ht h)).le
  have total : (∑ t ∈ T, V t) = G := (prod_one_add _).symm
  have gpos : 0 ≤ G := total ▸ sum_nonneg vpos
  have avg : (∑ p ∈ P, wt n p / (1+wt n p) * Real.log p) ≤ 4*Real.log X := by
    calc
      _ ≤ ∑ p ∈ P, 2 * (Real.log p / p) := by
        refine sum_le_sum fun p h => ?_
        have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_le
        exact (mul_le_mul_of_nonneg_right (densityUpper h) (Real.log_nonneg h1)).trans_eq
          (by ring)
      _ ≤ ∑ p ∈ X.primesLE, 2 * (Real.log p / p) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p h _ => ?_
        have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le
        exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [CentralSelberg.weighted_harmonic X (by omega)]
  have moment : (∑ t ∈ T, V t * Real.log (idx t)) ≤ G * (4*Real.log X) := by
    calc
      _ = ∑ t ∈ T, (∏ p ∈ t, wt n p) * (∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        unfold V idx
        rw [Nat.cast_prod,Real.log_prod]
        intro p hu
        exact_mod_cast (prime t ht p hu).ne_zero
      _ = G * (∑ p ∈ P, wt n p / (1+wt n p) * Real.log p) :=
        CentralSelberg.powerset_moment P (wt n) (fun p => Real.log (p:ℝ))
          (fun _ h => (weightPositive h).le)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg gpos
  let U := T.filter fun t => idx t ≤ X^8
  have tail (t : Finset ℕ) (ht : t ∈ T) :
      (if idx t ≤ X^8 then 0 else V t) * (8*Real.log X) ≤ V t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      have hpos : 0 < idx t := prod_pos fun p h => (prime t ht p h).pos
      exact mul_nonneg (vpos t ht) (Real.log_nonneg (by exact_mod_cast hpos))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (vpos t ht)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((X^8:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : X^8 ≤ idx t) : ((X^8:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  have diff : (∑ t ∈ T, if idx t ≤ X^8 then 0 else V t) = G - ∑ t ∈ U, V t := by
    unfold U
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have res := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at res
  have ly : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have keep : G ≤ 2 * ∑ t ∈ U, V t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [res]
  apply keep.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have fac (t : Finset ℕ) (ht : t ∈ T) : (idx t).primeFactors = t :=
    Nat.primeFactors_prod (prime t ht)
  have inj : Set.InjOn idx U := by
    intro t ht u hu e
    exact (fac t (mem_filter.mp ht).1).symm.trans
      ((congrArg Nat.primeFactors e).trans (fac u (mem_filter.mp hu).1))
  have sub : U.image idx ⊆ moduli (X^8) D := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨hT,hx⟩ := mem_filter.mp ht
    have htP : t ⊆ P := mem_powerset.mp hT
    have hp0 : 0 < idx t := prod_pos fun p h => (prime t hT p h).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0,hx⟩,?_,?_,?_⟩
    · apply (squarefree_primorial X).squarefree_of_dvd
      exact prod_dvd_prod_of_subset _ _ _ (htP.trans (filter_subset _ _))
    · rw [fac _ hT]
      exact disjoint_left.mpr fun _ h => (mem_filter.mp (htP h)).2.2
    · rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
      intro hv
      have h2 : 2 ∈ (idx t).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hv,hp0.ne'⟩
      rw [fac _ hT] at h2
      exact (lt_irrefl 2) (mem_filter.mp (htP h2)).2.1
  calc
    _ = ∑ q ∈ U.image idx, ∏ p ∈ q.primeFactors, wt n p := by
      rw [sum_image inj]
      exact sum_congr rfl fun t ht => by rw [fac _ (mem_filter.mp ht).1]
    _ ≤ mass n (X^8) D := sum_le_sum_of_subset_of_nonneg sub (fun _ h _ => wtNonneg h)

end
end GH03

namespace GH03
open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section

/- costBoost through costSquarefree are from the verified source
   Conjectures.TriangleLogSaving.Gf05 (SiftGU). -/
def costBoost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

lemma costBoost_one (p : ℕ) (hp : p.Prime) : 1 ≤ costBoost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold costBoost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costFactor (p : ℕ) (hp : p.Prime) :
    costBoost p = (1+(p:ℝ)⁻¹) * costCorr p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ)^2-1 := by nlinarith
  unfold costBoost costCorr
  field_simp
  ring

/- Truncate the squarefree sum at y^4.  The logarithmic moment is at
   most twice log y times the total, so at least half the mass remains. -/
private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma mass_boost_small (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, costBoost p) ≤ 4 * (1+4*Real.log y) := by
  calc
    _ = ∏ p ∈ y.primesLE, ((1+(p:ℝ)⁻¹) * costCorr p) :=
      prod_congr rfl (fun p hp => costFactor p (Nat.prime_of_mem_primesLE hp))
    _ ≤ (2*(1+4*Real.log y))*2 := by
      rw [prod_mul_distrib]
      have ly := Real.log_nonneg (show (1:ℝ) ≤ y by exact_mod_cast (show 1 ≤ y by omega))
      exact mul_le_mul (costSquarefree y hy) (costCorr_le y hy)
        (prod_nonneg fun p hp => zero_le_one.trans
          (costCorr_one p (Nat.prime_of_mem_primesLE hp).two_le)) (by positivity)
    _ = _ := by ring

lemma boost_eq (p : ℕ) (hp : p.Prime) :
    costBoost p = 1 + 1 / ((p:ℝ) - 1) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  unfold costBoost
  field_simp
  ring

theorem mass_blocked (X h : ℕ) (D : Finset ℕ) (hD : D.card ≤ h^2) :
    (∏ p ∈ X.primesLE.filter (fun p => ¬(2 < p ∧ p ∉ D)), costBoost p) ≤
      (40 * Real.exp 1) * Real.log ((h:ℝ) + 2) := by
  let y := (h+2)^2
  let S := X.primesLE.filter (fun p => ¬(2 < p ∧ p ∉ D))
  have hy : 2 ≤ y := le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left (by omega : 2 ≤ h+2) 2)
  have hy' : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have prime {p : ℕ} (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have small : (∏ p ∈ S.filter (fun p => p ≤ y), costBoost p) ≤ 40 * Real.log ((h:ℝ)+2) := by
    have sub : S.filter (fun p => p ≤ y) ⊆ y.primesLE := by
      intro p hp
      obtain ⟨hs,hl⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hl,prime hs⟩
    calc
      _ ≤ ∏ p ∈ y.primesLE, costBoost p :=
        prod_le_prod_of_subset_of_one_le₀ sub
          (fun p hp => zero_le_one.trans (costBoost_one p (Nat.prime_of_mem_primesLE (sub hp))))
          (fun p hp _ => costBoost_one p (Nat.prime_of_mem_primesLE hp))
      _ ≤ _ := by
        apply (mass_boost_small y hy).trans
        have hl := Real.log_le_log (by norm_num : (0:ℝ)<2)
          (by linarith [Nat.cast_nonneg (α:=ℝ) h] : (2:ℝ) ≤ (h:ℝ)+2)
        simp only [y,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Real.log_pow]
        linarith only [hl,Real.log_two_gt_d9]
  let T := S.filter (fun p => ¬ p ≤ y)
  have sub : T ⊆ D := by
    intro p hp
    obtain ⟨hS,hl⟩ := mem_filter.mp hp
    by_contra hnot
    exact (mem_filter.mp hS).2 ⟨by omega,hnot⟩
  have big : (∏ p ∈ T, costBoost p) ≤ Real.exp 1 := by
    calc
      _ ≤ ∏ _p ∈ T, Real.exp (1/(y:ℝ)) := by
        refine prod_le_prod₀ (fun p hp => zero_le_one.trans
          (costBoost_one p (prime (mem_filter.mp hp).1))) ?_
        intro p hp
        obtain ⟨hS,hl⟩ := mem_filter.mp hp
        have hlt : (y:ℝ)+1 ≤ p := by exact_mod_cast (show y + 1 ≤ p by omega)
        rw [boost_eq p (prime hS),add_comm]
        exact (add_le_add_left (one_div_le_one_div_of_le hy' (by linarith : (y:ℝ) ≤ p-1)) 1).trans
          (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_sum,sum_const,nsmul_eq_mul,mul_one_div,Real.exp_le_exp]
        apply (div_le_one hy').mpr
        exact_mod_cast (card_le_card sub).trans (hD.trans (Nat.pow_le_pow_left (by omega : h ≤ h+2) 2))
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ y)]
  exact (mul_le_mul small big (prod_nonneg fun p hp =>
    zero_le_one.trans (costBoost_one p (prime (mem_filter.mp hp).1)))
    ((prod_nonneg fun p hp => zero_le_one.trans
      (costBoost_one p (prime (mem_filter.mp hp).1))).trans small)).trans_eq (by ring)

end
end GH03

namespace GH03
open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation
noncomputable section

private def dBoost (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)

private lemma dBoost_one {p : ℕ} (hp : 2 < p) : 1 ≤ dBoost p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

private lemma kept_factor {n X p : ℕ} {D : Finset ℕ} (hp : p ∈ kept X D) :
    costBoost p ^ 2 ≤ (1+wt n p) * (if p ∣ n then dBoost p else 1) := by
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  have h₁ : 0 < (p:ℝ) - 1 := by linarith
  have h₂ : 0 < (p:ℝ) - 2 := by linarith
  have h₃ : 0 < (p:ℝ) := by linarith
  rw [boost_eq p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)]
  unfold wt dBoost
  split <;> field_simp <;> nlinarith

private lemma mass_kept (n X : ℕ) (hX : 2 ≤ X) (hXn : X ≤ n) (D : Finset ℕ) :
    (∏ p ∈ kept X D, costBoost p)^2 ≤ (2 * mass n (X^8) D) * delta n := by
  let U := (kept X D).filter fun p => p ∣ n
  have h₀ : 0 ≤ ∏ p ∈ U, dBoost p := prod_nonneg fun p hp =>
    zero_le_one.trans (dBoost_one (mem_filter.mp (mem_filter.mp hp).1).2.1)
  have hδ : (∏ p ∈ U, dBoost p) ≤ delta n := by
    have sub : U ⊆ (Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n) := by
      intro p hp
      obtain ⟨hP,hd⟩ := mem_filter.mp hp
      obtain ⟨hX',hl,_⟩ := mem_filter.mp hP
      obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hX'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hle.trans hXn⟩,hpr,hd⟩
    exact prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (dBoost_one (mem_filter.mp (mem_filter.mp hp).1).2.1))
      (fun p hp _ => dBoost_one (mem_Icc.mp (mem_filter.mp hp).1).1)
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ kept X D, (1+wt n p) * (if p ∣ n then dBoost p else 1) :=
      prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ hp => kept_factor hp)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter]
      exact mul_le_mul (mass_trunc n X hX D) hδ h₀
        (mul_nonneg (by norm_num) (massTrunc_nonneg _ _ _))

theorem mass_lower : ∃ K : ℝ, 0 < K ∧ ∀ n X h : ℕ, 2 ≤ X → X ≤ n →
    ∀ D : Finset ℕ, D.card ≤ h^2 →
      (Real.log X)^2 ≤ K * delta n * (Real.log ((h:ℝ)+2))^2 * mass n (X^8) D := by
  refine ⟨2*(40*Real.exp 1)^2,by positivity,?_⟩
  intro n X h hX hXn D hD
  have hh : Real.log X ≤ ∏ p ∈ X.primesLE, costBoost p :=
    (Real.log_le_log (by positivity : (0:ℝ) < X)
      (by linarith : (X:ℝ) ≤ X+1)).trans (CentralSelberg.harmonic_product X)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hs := pow_le_pow_left₀ hlog hh 2
  rw [← prod_filter_mul_prod_filter_not X.primesLE (fun p => 2 < p ∧ p ∉ D),mul_pow] at hs
  have hk := mass_kept n X hX hXn D
  have hb := mass_blocked X h D hD
  have h₀ : 0 ≤ ∏ p ∈ X.primesLE.filter (fun p => ¬ (2 < p ∧ p ∉ D)), costBoost p :=
    prod_nonneg fun p hp => zero_le_one.trans
      (costBoost_one p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  apply hs.trans
  exact (mul_le_mul hk (pow_le_pow_left₀ h₀ hb 2) (sq_nonneg _) ((sq_nonneg _).trans hk)).trans_eq
    (by ring)

end
end GH03

namespace GH03
open Finset

private theorem rank_step {x B k : ℝ} (hk : 1 ≤ k) (hB : 0 ≤ B)
    (h : k * x^2 ≤ B * Real.log (k+2)^2) :
    x^3 ≤ Real.sqrt ((144*B)^3) * k^((-5:ℝ)/4) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hl : Real.log (k+2) ≤ 12*k^((1:ℝ)/12) := by
    have h1 := Real.log_le_log (show 0 < k+2 by positivity) (show k+2 ≤ 3*k by linarith)
    rw [Real.log_mul (by norm_num) hk0.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk0 ((1:ℝ)/12))
    rw [Real.log_rpow hk0] at h2
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have hs : x^2 ≤ 144*B*k^((-5:ℝ)/6) := by
    apply (mul_le_mul_iff_right₀ hk0).mp
    calc
      _ ≤ B * Real.log (k+2)^2 := h
      _ ≤ B * (12*k^((1:ℝ)/12))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl _) hB
      _ = k * (144*B*k^((-5:ℝ)/6)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hk0.le,
          show (1:ℝ)/12 * ((2:ℕ):ℝ) = (-5:ℝ)/6+1 by norm_num,
          Real.rpow_add_one hk0.ne']
        ring
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    (x^3)^2 = (x^2)^3 := by ring
    _ ≤ (144*B*k^((-5:ℝ)/6))^3 := pow_le_pow_left₀ (sq_nonneg _) hs _
    _ = (Real.sqrt ((144*B)^3) * k^((-5:ℝ)/4))^2 := by
      rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity),
        ← Real.rpow_mul_natCast hk0.le, ← Real.rpow_mul_natCast hk0.le,
        show (-5:ℝ)/6 * ((3:ℕ):ℝ) = (-5:ℝ)/4 * ((2:ℕ):ℝ) by norm_num]

private theorem rank_prefix {n : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, 0 ≤ f i)
    (hu : ∀ H ⊆ range n, (∑ i ∈ H, (f i)^2) ≤ B * Real.log ((H.card:ℝ)+2)^2)
    (H : Finset ℕ) (hh : H ⊆ range n) :
    (∑ i ∈ H, (f i)^3) ≤ Real.sqrt ((144*B)^3) *
      (∑ k ∈ range (H.card+1), (k:ℝ)^((-5:ℝ)/4)) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with hempty | hne
    · rw [hempty,sum_empty]
      exact mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => by positivity)
    obtain ⟨i, hi, hmin⟩ := H.exists_min_image f hne
    have hk : 1 ≤ (H.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    have hsum : (H.card:ℝ) * (f i)^2 ≤ B * Real.log ((H.card:ℝ)+2)^2 := by
      calc
        _ = ∑ _j ∈ H, (f i)^2 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ j ∈ H, (f j)^2 :=
          sum_le_sum fun j hj => pow_le_pow_left₀ (hf i) (hmin j hj) _
        _ ≤ _ := hu H hh
    have herase := ih (H.erase i) (erase_ssubset hi) ((erase_subset i H).trans hh)
    rw [card_erase_add_one hi] at herase
    rw [← sum_erase_add H (fun j => (f j)^3) hi, sum_range_succ, mul_add]
    exact add_le_add herase (rank_step hk hB hsum)

theorem rank_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : ℕ → ℝ) (B : ℝ),
    0 ≤ B → (∀ i, 0 ≤ f i) →
    (∀ H ⊆ Finset.range n, (∑ i ∈ H, (f i)^2) ≤ B * Real.log ((H.card:ℝ)+2)^2) →
    (∑ i ∈ Finset.range n, (f i)^3)^2 ≤ C * B^3 := by
  let g := fun k : ℕ => (k:ℝ)^((-5:ℝ)/4)
  have hsum : Summable g := Real.summable_nat_rpow.mpr (by norm_num)
  have hg (k : ℕ) : 0 ≤ g k := by unfold g; positivity
  let T := ∑' k, g k
  have ht : 0 ≤ T := tsum_nonneg hg
  refine ⟨144^3 * (T+1)^2, by positivity, ?_⟩
  intro n f B hB hf hu
  have hh : (∑ i ∈ range n, (f i)^3) ≤ Real.sqrt ((144*B)^3) * (T+1) := by
    refine le_trans (rank_prefix hB hf hu (range n) (Subset.refl _)) ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (hsum.sum_le_tsum _ (fun k _ => hg k)).trans (by dsimp [T]; linarith)
  calc
    _ ≤ (Real.sqrt ((144*B)^3) * (T+1))^2 :=
      pow_le_pow_left₀ (sum_nonneg fun i _ => pow_nonneg (hf i) 3) hh _
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

end GH03

namespace GH03
open Finset
noncomputable section

theorem total_sieve {n R : ℕ} {Y H : Finset ℕ}
    (hn : 0 < n) (hR : 2*R^4 < n) (hy : sifted n Y) (hh : H ⊆ range n) :
    ∃ D : Finset ℕ, D.card ≤ H.card^2 ∧
      mass n R D * (∑ b ∈ H, ‖wave Y ((b:ℝ)/n)‖^2) ≤ 5 * (n:ℝ) * Y.card := by
  obtain ⟨D,hD,hs⟩ := large hn hR (sifted_range hy) hh
  refine ⟨D,hD, le_trans ?_ hs⟩
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hmem,hsq,_,ho⟩ := mem_filter.mp hq
  obtain ⟨hpos,hle⟩ := mem_Icc.mp hmem
  exact lifted hR hy _ q hpos hle hsq ho

theorem ph_weight {n : ℕ} {Y : Finset ℕ} (ht : 0 < (Y.card:ℝ)) (b : ℕ) :
    ‖ph n Y b‖^2 * (Y.card:ℝ)^2 = ‖wave Y ((b:ℝ)/n)‖^2 := by
  simp only [ph,wave,ee_phase,norm_div, Complex.norm_natCast, div_pow]
  exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')

theorem norm_sieve {n R : ℕ} {Y H : Finset ℕ}
    (hn : 0 < n) (hR : 2*R^4 < n) (hy : sifted n Y) (ht : 0 < (Y.card:ℝ))
    (hh : H ⊆ range n) :
    ∃ D : Finset ℕ, D.card ≤ H.card^2 ∧
      mass n R D * ((∑ b ∈ H, ‖ph n Y b‖^2) * (Y.card:ℝ)) ≤ 5 * (n:ℝ) := by
  obtain ⟨D,hD,hs⟩ := total_sieve hn hR hy hh
  refine ⟨D,hD, (mul_le_mul_iff_left₀ ht).mp ?_⟩
  rw [mul_assoc, mul_assoc, ← sq, sum_mul]
  simp_rw [ph_weight ht]
  exact hs

theorem norm_bound {K : ℝ} (hK : 0 < K)
    (hl : ∀ n X h : ℕ, 2 ≤ X → X ≤ n → ∀ D : Finset ℕ, D.card ≤ h^2 →
      (Real.log X)^2 ≤ K * delta n * (Real.log ((h:ℝ)+2))^2 * mass n (X^8) D)
    {n : ℕ} {Y : Finset ℕ} (hn : 2^64 ≤ n) (hy : sifted n Y)
    (ht : 0 < (Y.card:ℝ)) (H : Finset ℕ) (hh : H ⊆ range n) :
    (∑ b ∈ H, ‖ph n Y b‖^2) ≤ ((5 * 128^2 * K) * base n / (Y.card:ℝ)) *
      Real.log ((H.card:ℝ)+2)^2 := by
  obtain ⟨X,hX,hxn,hR,hlog⟩ := make_scale hn
  have hn1 : 1 < n := lt_of_lt_of_le (by decide) hn
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn1
  have hnL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨D,hD,hu⟩ := norm_sieve hn0 hR hy ht hh
  let L := Real.log ((H.card:ℝ)+2)
  let T := ∑ b ∈ H, ‖ph n Y b‖^2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (Real.log n)^2 ≤ 128^2 * (K * delta n * L^2 * mass n (X^8) D) := by
    refine le_trans (pow_le_pow_left₀ hnL.le hlog 2) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hl n X H.card hX hxn D hD) (sq_nonneg _)
  have hd := delta_pos n
  apply (mul_le_mul_iff_right₀ (show 0 < (Real.log n)^2 * (Y.card:ℝ) by positivity)).mp
  calc
    _ = (Real.log n)^2 * (T * (Y.card:ℝ)) := by
      change _ * T = _
      ring
    _ ≤ (128^2 * (K * delta n * L^2 * mass n (X^8) D)) * (T * (Y.card:ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (128^2 * (K * delta n * L^2)) * (mass n (X^8) D * (T * (Y.card:ℝ))) := by ring
    _ ≤ (128^2 * (K * delta n * L^2)) * (5 * (n:ℝ)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by
      unfold base L
      field_simp

theorem moment_bound : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {Y : Finset ℕ}, 2^64 ≤ n →
    sifted n Y → 0 < (Y.card:ℝ) → (moment n Y)^2 * (Y.card:ℝ)^3 ≤ C * base n^3 := by
  obtain ⟨K,hK,hl⟩ := mass_lower
  obtain ⟨D,hD,hd⟩ := rank_bound
  refine ⟨D * (5 * 128^2 * K)^3,by positivity,?_⟩
  intro n Y hn hy ht
  have hb := base_pos (show 1 < n from lt_of_lt_of_le (by decide) hn)
  have h := hd n (fun i => ‖ph n Y i‖) (5 * 128^2 * K * base n / (Y.card:ℝ))
    (by positivity) (fun i => norm_nonneg _) (norm_bound hK hl hn hy ht)
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 3)).trans (le_of_eq ?_)
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 ht.ne'), mul_pow, mul_assoc D]

theorem sifted_of {n : ℕ} {Y : Finset ℕ}
    (hy : ∀ x ∈ Y, 2*x < n ∧ (n-x).Prime ∧ n < x.minFac^3) : sifted n Y := by
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hy x hx
  have hpos : 0 < x.minFac := by
    by_contra! h
    have : x.minFac = 0 := by omega
    simp [this] at h3
  exact ⟨h1,h2,h3.trans_le (Nat.pow_le_pow_right hpos (by decide))⟩

end
end GH03

namespace GH03
open Finset
noncomputable section

def residual (T M : Finset ℕ) (r : ℝ) (z : ℕ) := pairs M T z - r * pairs T T z

def disparity (n : ℕ) (T M : Finset ℕ) (b : ℕ) := ‖ph n T b‖ * ‖ph n M b - ph n T b‖

theorem pair_last {n : ℕ} {A B : Finset ℕ}
    (ha : ∀ x ∈ A, 2*x < n) (hb : ∀ y ∈ B, 2*y < n) : pairs A B n = 0 := by
  have hem : ((A ×ˢ B).filter fun u => u.1 + u.2 = n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hh,he⟩ := mem_filter.mp hu
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    have := ha _ hx
    have := hb _ hy
    omega
  simp [pairs,hem]

private theorem ph_zero {A : Finset ℕ} (n : ℕ) (ha : 0 < (A.card:ℝ)) :
    ph n A 0 = 1 := by
  have hne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast ha.ne')
  simp [ph,phase, hne]

private theorem ph_small {A : Finset ℕ} (n b : ℕ) (ha : 0 < (A.card:ℝ)) :
    ‖ph n A b‖ ≤ 1 := by
  rw [ph,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ ha).mpr
  exact (norm_sum_le _ _).trans (by simp [harm_norm])

theorem pair_dft {n : ℕ} {A B : Finset ℕ}
    (ha : ∀ x ∈ A, 2*x < n) (hb : ∀ y ∈ B, 2*y < n)
    (hta : 0 < (A.card:ℝ)) (htb : 0 < (B.card:ℝ)) (b : ℕ) :
    dFourier n (pairs A B) b =
      ((A.card:ℂ)*ph n A b) * ((B.card:ℂ)*ph n B b) := by
  have ha' : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hta.ne')
  have hb' : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast htb.ne')
  have hmap : ∀ u ∈ A ×ˢ B, u.1+u.2 ∈ range n := by
    intro u hu
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    have := ha _ hx
    have := hb _ hy
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ z ∈ range n, ∑ _u ∈ (A ×ˢ B).filter (fun u => u.1+u.2 = z), phase n b z := by
      simp only [dFourier, pairs, sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
    _ = ∑ u ∈ A ×ˢ B, phase n b (u.1+u.2) :=
      sum_fiberwise_of_maps_to' (g := fun u : ℕ × ℕ => u.1+u.2) hmap _
    _ = _ := by
      rw [sum_product,ph,ph,mul_div_cancel₀ _ ha',mul_div_cancel₀ _ hb']
      simp only [harm_add,sum_mul,mul_sum]
      exact sum_comm

private theorem dif_dft {n : ℕ} {T M : Finset ℕ}
    (ht : 0 < (T.card:ℝ)) (hm : 0 < (M.card:ℝ))
    (hT : ∀ x ∈ T, 2*x < n) (hM : ∀ x ∈ M, 2*x < n) (r : ℝ) (b : ℕ) :
    dFourier n (residual T M r) b =
      ((M.card:ℂ)*ph n M b) * ((T.card:ℂ)*ph n T b) -
      (r:ℂ)*(((T.card:ℂ)*ph n T b) * ((T.card:ℂ)*ph n T b)) := by
  rw [← pair_dft hM hT hm ht,← pair_dft hT hT ht ht]
  simp only [dFourier,residual,Complex.ofReal_sub,Complex.ofReal_mul,
    sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem norm_dft {n : ℕ} {T M : Finset ℕ}
    (ht : 0 < (T.card:ℝ)) (hm : 0 < (M.card:ℝ))
    (hT : ∀ x ∈ T, 2*x < n) (hM : ∀ x ∈ M, 2*x < n) (b : ℕ) :
    ‖dFourier n (residual T M ((M.card:ℝ)/T.card)) b‖ =
      (M.card:ℝ) * T.card * disparity n T M b := by
  have ht' : (T.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast ht.ne')
  have he : dFourier n (residual T M ((M.card:ℝ)/T.card)) b =
      (M.card:ℂ)*T.card * (ph n T b * (ph n M b - ph n T b)) := by
    rw [dif_dft ht hm hT hM]
    push_cast
    field_simp
  rw [he]
  simp only [norm_mul,Complex.norm_natCast,disparity]

theorem l1_dft {n : ℕ} (f : ℕ → ℝ) (b : ℕ) :
    ‖dFourier n f b‖ ≤ ∑ z ∈ range n, |f z| := by
  apply (norm_sum_le _ _).trans
  simp [harm_norm]

theorem upper_disparity {n : ℕ} {T M : Finset ℕ}
    (ht : 0 < (T.card:ℝ)) (hm : 0 < (M.card:ℝ))
    (hT : ∀ x ∈ T, 2*x < n) (hM : ∀ x ∈ M, 2*x < n) (r : ℝ) (b : ℕ) :
    disparity n T M b ≤ 2 * ((∑ z ∈ range n, |residual T M r z|)/((M.card:ℝ)*T.card)) := by
  let D := residual T M r
  have hb : dFourier n (residual T M ((M.card:ℝ)/T.card)) b =
      dFourier n D b - dFourier n D 0 * ph n T b ^ 2 := by
    dsimp only [D]
    rw [dif_dft ht hm hT hM,dif_dft ht hm hT hM,dif_dft ht hm hT hM,
      ph_zero n ht, ph_zero n hm]
    have ht' : (T.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast ht.ne')
    push_cast
    field_simp
    ring
  have hn : ‖ph n T b ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ph_small n b ht)
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hm ht), mul_comm, ← norm_dft ht hm hT hM, hb]
  apply (norm_sub_le _ _).trans
  rw [two_mul,norm_mul]
  exact add_le_add (l1_dft D b) ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (l1_dft D 0))

end
end GH03

namespace GI08
open Finset GH03
noncomputable section
def good (n : ℕ) (u : ℕ × ℕ) : Prop :=
  u.1.Prime ∧ n < u.1^3 ∧ u.1 ≤ u.2 ∧ n ≤ 4*(u.1*u.2) ∧ 2*(u.1*u.2) < n ∧
  (n-u.1*u.2).Prime ∧ n < u.2.minFac^4 ∧ n^2 < u.1^5
def raw (n : ℕ) (Y : Finset ℕ) (j : ℕ) := ∑ x ∈ Y, phase n j x
def lev (n : ℕ) (T : Finset ℕ) (τ : ℝ) :=
  (Finset.range n).filter fun j => τ ≤ delta n ^6 * ‖ph n T j‖
def Z (n : ℕ) := (n:ℝ)/(Real.log n)^2
end
end GI08

namespace GI08
open Finset GH03

private theorem factor_order {n p q u v : ℕ} (hp : good n (p,u)) (hq : good n (q,v))
    (he : p*u = q*v) (h : p < q) : False := by
  obtain ⟨hp,_,_,_,hsmall,_,hrough,hp5⟩ := hp
  obtain ⟨hq,_,hord,_,_,_,_,hq5⟩ := hq
  change 2*(p*u) < n at hsmall
  change n < u.minFac^4 at hrough
  change q ≤ v at hord
  have hd : q ∣ p*u := he.symm ▸ dvd_mul_right q v
  have hnq : ¬ q ∣ p := fun hdiv =>
    (ne_of_gt h) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv)
  obtain ⟨w,hw⟩ := (hq.dvd_mul.mp hd).resolve_left hnq
  have hv : v = p*w := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [← he,hw,mul_left_comm]
  have hw2 : 2 ≤ w := by
    by_contra h2
    have hw1 : w = 0 ∨ w = 1 := by omega
    rcases hw1 with h0 | h1
    · rw [hv,h0,mul_zero] at hord
      omega
    · rw [hv,h1,mul_one] at hord
      omega
  have hm : u.minFac ≤ w := Nat.minFac_le_of_dvd hw2 ⟨q,by rw [hw,mul_comm]⟩
  have hw5 : n ≤ w^5 := (hrough.le.trans (Nat.pow_le_pow_left hm 4)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hpow : n^5 ≤ (p*u)^5 := by
    calc
      _ = n^2 * n^2 * n := by ring
      _ ≤ p^5 * q^5 * w^5 := Nat.mul_le_mul (Nat.mul_le_mul hp5.le hq5.le) hw5
      _ = _ := by rw [hw]; ring
  exact (Nat.pow_lt_pow_left (show p*u < n by omega) (by decide : 5 ≠ 0)).not_ge hpow

private theorem factor_sift {n p u : ℕ} (h : good n (p,u)) :
    2*(p*u) < n ∧ (n-p*u).Prime ∧ n < (p*u).minFac^4 := by
  obtain ⟨hp,hp3,_,_,hsmall,hprime,hrough,_⟩ := h
  refine ⟨hsmall,hprime,?_⟩
  have hne : p*u ≠ 1 := by
    intro hone
    exact hp.ne_one (Nat.eq_one_of_dvd_one (show p ∣ 1 by rw [← hone]; exact dvd_mul_right p u))
  have hfac := Nat.minFac_prime hne
  rcases hfac.dvd_mul.mp (Nat.minFac_dvd (p*u)) with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hfac hp).mp h]
    exact hp3.trans_le (Nat.pow_le_pow_right hp.pos (by decide))
  · exact hrough.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hfac.two_le h) 4)

theorem product_sifted {n : ℕ} {U : Finset (ℕ × ℕ)} (hu : ∀ u ∈ U, good n u) :
    Set.InjOn (fun u : ℕ × ℕ => u.1*u.2) ↑U ∧ GH03.sifted n (U.image fun u => u.1*u.2) := by
  constructor
  · rintro ⟨p,u⟩ hpu ⟨q,v⟩ hqv he
    change p*u = q*v at he
    have hp := hu _ hpu
    have hq := hu _ hqv
    rcases lt_trichotomy p q with h | rfl | h
    · exact (factor_order hp hq he h).elim
    · have := Nat.eq_of_mul_eq_mul_left hp.1.pos he
      subst v
      rfl
    · exact (factor_order hq hp he.symm h).elim
  · intro x hx
    obtain ⟨⟨p,u⟩,hpu,rfl⟩ := mem_image.mp hx
    exact factor_sift (hu _ hpu)

end GI08

namespace GI08
open Finset GH03
open scoped ComplexConjugate

private theorem cross_parseval (n : ℕ) (f g : ℕ → ℝ) :
    (∑ j ∈ range n, (dFourier n f j * star (dFourier n g j)).re) =
      (n:ℝ) * ∑ z ∈ range n, f z * g z := by
  have hr (x y : ℝ) : (x+y)^2 = x^2 + y^2 + 2*(x*y) := by ring
  have hc (x y : ℂ) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*(x * star y).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.star_def]
  have hd (j : ℕ) :
      dFourier n (fun z => f z + g z) j = dFourier n f j + dFourier n g j := by
    simp only [dFourier,Complex.ofReal_add,add_mul,sum_add_distrib]
  have h := parseval (n := n) (fun z => f z + g z)
  simp only [hd,hc,hr,sum_add_distrib,← mul_sum] at h
  linarith only [h, parseval (n := n) f, parseval (n := n) g]

private theorem raw_pair_dft {n : ℕ} {Y T : Finset ℕ}
    (hY : ∀ x ∈ Y, 2*x < n) (hT : ∀ x ∈ T, 2*x < n) (ht : 0 < (T.card:ℝ)) (j : ℕ) :
    dFourier n (pairs Y T) j = raw n Y j * ((T.card:ℂ) * ph n T j) := by
  rcases Y.eq_empty_or_nonempty with h0 | hp
  · subst Y
    simp [dFourier,pairs,raw]
  have hy : 0 < (Y.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have hne : (Y.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hp).ne'
  rw [pair_dft hY hT hy ht,ph, mul_div_cancel₀ _ hne]
  rfl

private theorem cross_entry (Q P : ℂ) (t : ℝ) :
    ((Q * ((t:ℂ)*P)) * star (((t:ℂ)*P) * ((t:ℂ)*P))).re =
      t^3 * ((Q * star P).re * ‖P‖^2) := by
  simp only [Complex.star_def,map_mul,Complex.conj_ofReal]
  have he : Q * ((t:ℂ)*P) * (((t:ℂ)*conj P) * ((t:ℂ)*conj P)) =
      ((t^3:ℝ):ℂ) * ((Q * conj P) * (P * conj P)) := by
    rw [Complex.ofReal_pow]
    ring
  rw [he,Complex.mul_conj,Complex.re_ofReal_mul,Complex.re_mul_ofReal,Complex.normSq_eq_norm_sq]

private theorem cross_sum {n : ℕ} {T Y : Finset ℕ}
    (hT : ∀ x ∈ T, 2*x < n) (hY : ∀ x ∈ Y, 2*x < n) (ht : 0 < (T.card:ℝ)) :
    (T.card:ℝ)^3 * (∑ j ∈ range n, (raw n Y j * star (ph n T j)).re * ‖ph n T j‖^2) =
      (n:ℝ) * ∑ x ∈ Y, ∑ y ∈ T, pairs T T (x+y) := by
  have hmap : ∀ u ∈ Y ×ˢ T, u.1+u.2 ∈ range n := by
    intro u hu
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    have := hY _ hx
    have := hT _ hy
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ range n, (dFourier n (pairs Y T) j * star (dFourier n (pairs T T) j)).re := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [raw_pair_dft hY hT ht, pair_dft hT hT ht ht]
      simpa only [Complex.ofReal_natCast] using
        (cross_entry (raw n Y j) (ph n T j) (T.card:ℝ)).symm
    _ = (n:ℝ) * ∑ z ∈ range n, pairs Y T z * pairs T T z := cross_parseval _ _ _
    _ = (n:ℝ) * ∑ z ∈ range n, ∑ _u ∈ (Y ×ˢ T).filter (fun u => u.1+u.2=z),
        pairs T T z := by simp only [pairs, sum_const, nsmul_eq_mul]
    _ = (n:ℝ) * ∑ u ∈ Y ×ˢ T, pairs T T (u.1+u.2) := by
      rw [sum_fiberwise_of_maps_to' (g := fun u : ℕ × ℕ => u.1+u.2) hmap]
    _ = _ := by rw [sum_product]

private theorem four_sum {n : ℕ} {T : Finset ℕ}
    (hT : ∀ x ∈ T, 2*x < n) (ht : 0 < (T.card:ℝ)) :
    (T.card:ℝ)^4 * (∑ j ∈ range n, ‖ph n T j‖^4) =
    (n:ℝ) * ∑ z ∈ Icc 0 n, (pairs T T z)^2 := by
  have hI : Icc 0 n = range (n+1) := by
    ext z
    simp only [mem_Icc,mem_range]
    omega
  rw [hI,sum_range_succ,pair_last hT hT,zero_pow (by decide : (2:ℕ) ≠ 0)]
  simp only [add_zero]
  rw [← parseval (pairs T T), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_dft hT hT ht ht]
  simp only [norm_mul,Complex.norm_natCast]
  ring

private theorem four_ge_one {n : ℕ} {T : Finset ℕ} (hn : 0 < n) (ht : 0 < (T.card:ℝ)) :
    1 ≤ ∑ j ∈ range n, ‖ph n T j‖^4 := by
  have hne : (T.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast ht.ne')
  have hz : ph n T 0 = 1 := by simp [ph,phase,hne]
  calc
    (1:ℝ) = ‖ph n T 0‖^4 := by rw [hz,norm_one,one_pow]
    _ ≤ _ := single_le_sum (f := fun j => ‖ph n T j‖^4) (fun _ _ => by positivity)
      (mem_range.mpr hn)

private theorem excess_arithmetic {n b t d V A L : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hl : 1 ≤ L)
    (ha : t^3 * A = n * V) (hd : t^4 * L = n * d)
    (he : (20*b+t)*d < 20*t*V) :
    t/100 < A - (b+t/25)*L := by
  have h₁ : (20*b+t)*(t^4*L) < 20*t*(t^3*A) := by
    rw [ha,hd]
    linarith only [mul_lt_mul_of_pos_left he hn]
  have h₂ : (20*b+t)*L < 20*A := by
    apply (mul_lt_mul_iff_right₀ (show 0 < t^4 by positivity)).mp
    linarith only [h₁]
  linarith only [h₂, mul_le_mul_of_nonneg_left hl ht.le]

theorem excess {n : ℕ} {T : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hn : 0 < n) (hT : GH03.sifted n T) (hu : ∀ u ∈ U, good n u) (ht : 0 < (T.card:ℝ)) :
    let Y := U.image (fun u => u.1*u.2)
    let t := (T.card:ℝ)
    let b := (U.card:ℝ)
    let d := ∑ z ∈ Finset.Icc 0 n, (GH03.pairs T T z)^2
    let V := ∑ h ∈ U, ∑ y ∈ T, GH03.pairs T T (h.1*h.2+y)
    (20*b+t)*d < 20*t*V →
      t/100 < ∑ j ∈ Finset.range n,
        ((raw n Y j * star (GH03.ph n T j)).re - (b+t/25)*‖GH03.ph n T j‖^2) *
          ‖GH03.ph n T j‖^2 := by
  intro Y t b d V he
  obtain ⟨hinj, hY⟩ := product_sifted hu
  have hT' (x : ℕ) (hx : x ∈ T) := (hT x hx).1
  have hY' (x : ℕ) (hx : x ∈ Y) := (hY x hx).1
  have hv : ∑ x ∈ Y, ∑ y ∈ T, pairs T T (x+y) = V := by
    unfold Y V
    rw [sum_image hinj]
  have ha := cross_sum hT' hY' ht
  rw [hv] at ha
  have hs := excess_arithmetic (n := (n:ℝ)) (by exact_mod_cast hn) ht
    (four_ge_one hn ht) ha (four_sum hT' ht) he
  refine lt_of_lt_of_eq hs ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold t
  ring

end GI08

namespace GI08
open Finset GH03
noncomputable section

theorem one_le_delta (n : ℕ) : 1 ≤ delta n := by
  refine one_le_prod₀ fun p hp => ?_
  have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

private lemma idx_absorb {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x D : ℝ, 1 ≤ D →
      x ≤ C * D^13 * Real.log (x+2)^2 → x ≤ K * D^17 := by
  let F : ℝ := Nat.factorial 10
  have hF : 0 < F := by unfold F; exact_mod_cast Nat.factorial_pos 10
  let K := 1 + 3*F*C^5
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro x D hD hx
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  by_cases h : x ≤ 1
  · exact h.trans (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hD))
  have h₀ : 0 < x := by linarith
  have hlog : Real.log (x+2)^10 ≤ 3*x*F := by
    have hu := Real.pow_div_factorial_le_exp (Real.log (x+2))
      (Real.log_nonneg (by linarith : 1 ≤ x+2)) 10
    rw [Real.exp_log (by positivity)] at hu
    exact (div_le_iff₀ hF).mp (hu.trans (by linarith))
  have hpoly : x^4 ≤ (3*F*C^5) * D^65 := by
    apply le_of_mul_le_mul_right _ h₀
    calc
      x^4*x = x^5 := by ring
      _ ≤ (C * D^13 * Real.log (x+2)^2)^5 := pow_le_pow_left₀ h₀.le hx _
      _ = C^5 * D^65 * Real.log (x+2)^10 := by ring
      _ ≤ C^5 * D^65 * (3*x*F) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul]
  exact hpoly.trans (mul_le_mul
    ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hK (by decide : 4 ≠ 0)))
    (pow_le_pow_right₀ hD (by decide)) (by positivity) (by positivity))

theorem idx_card {c A τ : ℝ} (hc : 0 < c) (ha : 0 < A) (htau : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (T : Finset ℕ), 0 < Z n → c*Z n ≤ (T.card:ℝ) →
      (∀ H ⊆ Finset.range n, (∑ j ∈ H, ‖ph n T j‖^2) ≤
        A * base n / (T.card:ℝ) * Real.log ((H.card:ℝ)+2)^2) →
      ((lev n T τ).card:ℝ) ≤ K * delta n^17 := by
  obtain ⟨K,hK,h⟩ := idx_absorb (by positivity : 0 < A/c/τ^2)
  refine ⟨K,hK,?_⟩
  intro n T hZ hT hsum
  let H := lev n T τ
  have hD := one_le_delta n
  have hD₀ := zero_lt_one.trans_le hD
  have hT₀ : 0 < (T.card:ℝ) := (mul_pos hc hZ).trans_le hT
  have hbase : A * base n / (T.card:ℝ) ≤ A/c * delta n := by
    change A * (Z n * delta n) / (T.card:ℝ) ≤ _
    calc
      _ ≤ A * (Z n * delta n) / (c * Z n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hT
      _ = _ := by field_simp
  have hs := (hsum H (filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_right hbase (sq_nonneg _))
  apply h _ _ hD
  have hp : (H.card:ℝ) * τ^2 ≤ (delta n)^12 * ∑ j ∈ H, ‖ph n T j‖^2 := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun j hj => ?_
    apply (pow_le_pow_left₀ htau.le (mem_filter.mp hj).2 2).trans_eq
    ring
  apply le_of_mul_le_mul_right _ (pow_pos htau 2)
  exact (hp.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq (by
    dsimp only [H]
    field_simp)

end
end GI08

namespace GI08
open Finset GH03
noncomputable section

private lemma cubic_envelope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y^2 ≤ x^3 + y^3 := by
  rcases le_total x y with h | h
  · calc
      _ ≤ y*y^2 := mul_le_mul_of_nonneg_right h (sq_nonneg y)
      _ = y^3 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · calc
      _ ≤ x*x^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) hx
      _ = x^3 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma tail_point {t d τ a : ℝ} (q p : ℂ) (ht : 0 < t) (hd : 1 ≤ d)
    (hτ : 0 < τ) (ha : 0 ≤ a) (h : τ ≤ d^6 * ‖p‖ → (q * star p).re ≤ a * ‖p‖^2) :
    (t^2*d^3) * (((q * star p).re - a * ‖p‖^2) * ‖p‖^2) ≤
      τ * (‖q‖^3 + t^3 * ‖p‖^3) := by
  have hd₀ := zero_lt_one.trans_le hd
  by_cases hl : τ ≤ d^6 * ‖p‖
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h hl)) (sq_nonneg _))) (by positivity)
  have hp : d^3*‖p‖ ≤ τ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 3 ≤ 6)) (norm_nonneg p)).trans
      (le_of_not_ge hl)
  have hq : (q * star p).re - a * ‖p‖^2 ≤ ‖q‖*‖p‖ := by
    apply (sub_le_self _ (by positivity)).trans
    simpa only [norm_mul,norm_star] using (Complex.re_le_norm (q * star p))
  calc
    _ ≤ (t^2*d^3) * (‖q‖*‖p‖ * ‖p‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) (by positivity)
    _ = (d^3 * ‖p‖) * (‖q‖ * (t*‖p‖)^2) := by ring
    _ ≤ τ * (‖q‖^3 + (t*‖p‖)^3) :=
      mul_le_mul hp (cubic_envelope (norm_nonneg _) (by positivity)) (by positivity) hτ.le
    _ = _ := by rw [mul_pow]

theorem tau_bound {A : ℝ} (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (T Y : Finset ℕ), let t := (T.card:ℝ)
    0 < t → (∑ j ∈ Finset.range n, ‖raw n Y j‖^3) ≤ A * t^3 * delta n^3 →
    (moment n T) ≤ A * delta n^3 →
    (∑ j ∈ Finset.range n, ((raw n Y j * star (ph n T j)).re -
      ((Y.card:ℝ)+t/25)*‖ph n T j‖^2) * ‖ph n T j‖^2) > t/100 →
    ∃ j ∈ lev n T τ, ((Y.card:ℝ)+t/25)*‖ph n T j‖^2 <
      (raw n Y j * star (ph n T j)).re := by
  let τ := 1/(200*A)
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨τ,hτ,?_⟩
  intro n T Y t ht hY hT hw
  by_contra h
  have hD := one_le_delta n
  have hd := zero_lt_one.trans_le hD
  have hu (j : ℕ) (hj : j ∈ range n) :=
    tail_point (t := t) (a := (Y.card:ℝ)+t/25) (raw n Y j) (ph n T j)
      ht hD hτ (by positivity) (fun hl => le_of_not_gt (fun hb =>
        h ⟨j,mem_filter.mpr ⟨hj,hl⟩,hb⟩))
  have hs := sum_le_sum hu
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at hs
  apply (not_le_of_gt hw)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2 * delta n^3)
  refine hs.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hY
    (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t^3))) hτ.le).trans_eq ?_
  unfold τ
  field_simp
  ring

end
end GI08

namespace GI08
open Finset GH03
noncomputable section

theorem ph_first (n : ℕ) {Y : Finset ℕ} (ht : 0 < (Y.card:ℝ)) : ph n Y 0 = 1 := by
  have hne : (Y.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast ht.ne')
  simp [ph,phase,hne]

private lemma mid_phase {n j x : ℕ} (hn : 1024 ≤ n) (he : 2*j = n)
    (hx : n < x.minFac^4) : phase n j x = -1 := by
  have ho : Odd x := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro hd
    have hu := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd) 4
    omega
  have hn₀ : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hje : (n:ℂ) = 2 * (j:ℂ) := by exact_mod_cast he.symm
  calc
    _ = Complex.exp ((x:ℂ)*((Real.pi:ℂ)*Complex.I)) := by
      unfold phase
      congr 1
      rw [div_eq_iff hn₀,hje]
      ring
    _ = -1 := by rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I,ho.neg_one_pow]

theorem nonexceptional {n j : ℕ} {T Y : Finset ℕ}
    (hn : 1024 ≤ n) (hy : sifted n T) (ht : 0 < (T.card:ℝ))
    (h : ((Y.card:ℝ)+(T.card:ℝ)/25)*‖ph n T j‖^2 < (raw n Y j * star (ph n T j)).re) :
    j ≠ 0 ∧ 2*j ≠ n := by
  have hraw : ‖raw n Y j‖ ≤ (Y.card:ℝ) := (norm_sum_le _ _).trans (by simp [harm_norm])
  have hne : ‖ph n T j‖ ≠ 1 := by
    intro hu
    have hb := h.trans_le (Complex.re_le_norm _)
    rw [norm_mul,norm_star,hu] at hb
    linarith
  constructor
  · rintro rfl
    exact hne (by rw [ph_first n ht,norm_one])
  · intro he
    have hs : (∑ x ∈ T, phase n j x) = ∑ _x ∈ T, (-1:ℂ) :=
      sum_congr rfl fun x hx => mid_phase hn he (hy x hx).2.2
    apply hne
    rw [ph,hs,sum_const,nsmul_eq_mul,norm_div,norm_mul,norm_neg,norm_one,
      mul_one,Complex.norm_natCast,div_self ht.ne']

end
end GI08

namespace GI08
open Finset GH03
noncomputable section

theorem mass_cmp {C c : ℝ} {n : ℕ} {T : Finset ℕ} (hC : 0 < C) (hc : 0 < c)
    (ht : c*Z n ≤ (T.card:ℝ)) :
    C * base n^3 ≤ (C / c^3) * (T.card:ℝ)^3 * delta n^3 := by
  have hd := delta_pos n
  have hz : 0 ≤ Z n := by unfold Z; positivity
  change C * (Z n * delta n)^3 ≤ _
  calc
    _ = (C / c^3) * (c * Z n)^3 * delta n^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 3) (by positivity))
      (by positivity)

theorem raw_moment {C : ℝ} {n : ℕ} {Y : Finset ℕ} (hn : 1 < n)
    (hC : 0 < C) (hy : 0 < (Y.card:ℝ) →
    (moment n Y)^2 * (Y.card:ℝ)^3 ≤ C * base n^3) :
    (∑ j ∈ range n, ‖raw n Y j‖^3) ≤ C * base n^3 := by
  have hb := base_pos hn
  by_cases he : Y = ∅
  · simp only [he, raw, sum_empty, norm_zero, zero_pow (by decide : (3:ℕ) ≠ 0), sum_const_zero]
    positivity
  have ht : 0 < (Y.card:ℝ) := by
    exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  have hm : 1 ≤ moment n Y := by
    have h0 := single_le_sum (f := fun j => ‖ph n Y j‖^3)
      (fun _ _ => by positivity) (mem_range.mpr (show 0 < n by omega))
    rw [ph_first n ht, norm_one, one_pow] at h0
    exact h0
  calc
    _ = moment n Y * (Y.card:ℝ)^3 := by
      rw [moment,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_pow,ph,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ ht.ne']
      rfl
    _ ≤ (moment n Y)^2 * (Y.card:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := hy ht

theorem norm_moment {C c : ℝ} {n : ℕ} {T : Finset ℕ} (hc : 0 < c) (hC : 0 < C)
    (ht : c*Z n ≤ (T.card:ℝ)) (htp : 0 < (T.card:ℝ))
    (hb : (moment n T)^2 * (T.card:ℝ)^3 ≤ C * base n^3) :
    moment n T ≤ (C/c^3+1) * delta n^3 := by
  have h := hb.trans (mass_cmp hC hc ht)
  rw [mul_right_comm _ ((T.card:ℝ)^3), mul_le_mul_iff_left₀ (pow_pos htp 3)] at h
  have he := one_le_pow₀ (one_le_delta n) (n := 3)
  nlinarith [sq_nonneg (moment n T - 1)]

end
end GI08

theorem Conjectures.TriangleLogSaving.Gi08 : (open scoped Classical in
∀ c : ℝ, 0 < c → ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n:ℝ)/L^2
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let R := I.filter fun x => (n-x).Prime ∧ n < x.minFac^3
let G := R.filter Nat.Prime
let T := (R \ G).filter fun x => x.minFac^5 ≤ n^2
let t := (T.card:ℝ)
let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
 let p := a.1
 let u := a.2
 p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
 (n-p*u).Prime ∧ n < u.minFac^4
let U := A.filter fun a => n^2 < a.1^5
let b := (U.card:ℝ)
let R₂ := fun z : ℕ => (((T ×ˢ T).filter fun p => p.1+p.2=z).card:ℝ)
let d := ∑ z ∈ Finset.Icc 0 n, (R₂ z)^2
let V := ∑ h ∈ U, ∑ y ∈ T, R₂ (h.1*h.2+y)
let Δ := ∏ p ∈ (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2)
let phase := fun (j x : ℕ) => Complex.exp (2 * (Real.pi:ℂ)*Complex.I*(j:ℂ)*(x:ℂ)/(n:ℂ))
let P := fun j : ℕ => (∑ x ∈ T, phase j x)/(t:ℂ)
let Q := fun j : ℕ => ∑ h ∈ U, phase j (h.1*h.2)
let bad := fun j : ℕ => (b+t/25)*‖P j‖^2 < ((Q j) * star (P j)).re
c*Z ≤ t →
let idx := (Finset.range n).filter fun j => τ ≤ Δ^6 * ‖P j‖
(idx.card:ℝ) ≤ K * Δ^17 ∧
 ((20*b+t)*d < 20*t*V → ∃ j ∈ idx, j ≠ 0 ∧ 2*j ≠ n ∧ bad j)) := by
  intro c hc
  obtain ⟨C,hC,hm⟩ := GH03.moment_bound
  obtain ⟨D,hD,hl⟩ := GH03.mass_lower
  obtain ⟨τ,hτ,htail⟩ := GI08.tau_bound (A := C/c^3+1) (by positivity)
  obtain ⟨K,hK,hidx⟩ := GI08.idx_card hc (A := 5 * 128^2 * D) (by positivity) hτ
  refine ⟨τ,K,hτ,hK,2^64,?_⟩
  intro n hn h1024 _ L Z I R G T t A U b R₂ d V Δ phase P Q bad ht idx
  have hn1 : 1 < n := by omega
  have hn0 : 0 < n := by omega
  have hz : 0 < GI08.Z n := by
    have := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn1)
    unfold GI08.Z
    positivity
  have ht' : c * GI08.Z n ≤ (T.card:ℝ) := ht
  have htp := (mul_pos hc hz).trans_le ht'
  have hT : GH03.sifted n T := by
    apply GH03.sifted_of
    intro x hx
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    exact ⟨(Finset.mem_filter.mp hi).2.2,ha⟩
  have hU : ∀ u ∈ U, GI08.good n u := by
    intro u hu
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hu
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨h1,h2,h3,h4,h5,h6,h7,hb⟩
  have hP : P = GH03.ph n T := by
    funext j
    simp only [P,t,Complex.ofReal_natCast]
    rfl
  have hi : idx = GI08.lev n T τ := by
    unfold idx
    rw [hP]
    rfl
  rw [hi]
  refine ⟨hidx n T hz ht' (GH03.norm_bound hD hl hn hT htp),?_⟩
  intro he
  let Y := U.image fun u => u.1*u.2
  obtain ⟨hinj,hy⟩ := GI08.product_sifted hU
  have hcard : Y.card = U.card := Finset.card_image_of_injOn hinj
  have hraw (j : ℕ) : GI08.raw n Y j = Q j := Finset.sum_image hinj
  have hr : (∑ j ∈ Finset.range n, ‖GI08.raw n Y j‖^3) ≤
      (C/c^3+1)*(T.card:ℝ)^3*(GH03.delta n)^3 := by
    have hd := GH03.delta_pos n
    refine (GI08.raw_moment hn1 hC (hm hn hy)).trans ((GI08.mass_cmp hC hc ht').trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)
  obtain ⟨j,hj,hbad⟩ := htail n T Y htp hr
    (GI08.norm_moment hc hC ht' htp (hm hn hT htp))
    (by rw [hcard]; exact GI08.excess hn0 hT hU htp he)
  obtain ⟨hj0,hj2⟩ := GI08.nonexceptional h1024 hT htp hbad
  refine ⟨j,hj,hj0,hj2,?_⟩
  unfold bad
  rw [hP, ← hraw j]
  rw [hcard] at hbad
  exact hbad
