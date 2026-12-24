import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.LocalCore

namespace X13.Dyadic

open Polynomial
open scoped nonZeroDivisors

noncomputable def G : ℤ[X] := X^3 + X^2 + 1

noncomputable def f : ℤ[X] := G^2 + 4 * (X^2+X)

lemma ratG : rat G = g := by
  simp [rat, G, g]

lemma ratF : rat f = F := by
  simp [rat, f, G, F]
  ring

lemma inj : Function.Injective rat :=
  Polynomial.map_injective _ (Int.cast_injective (α := ℚ))

lemma degRat (p : ℤ[X]) : (rat p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) p

lemma degRed (p : ℤ[X]) : (red2 p).natDegree ≤ p.natDegree :=
  natDegree_map_le

lemma rm (p q : ℤ[X]) : rat (p*q) = rat p * rat q :=
  Polynomial.map_mul _

lemma rc (x : ℤ) : rat (C x) = C (x : ℚ) :=
  Polynomial.map_C _

lemma rp (p : ℤ[X]) (n : ℕ) : rat (p^n) = rat p ^ n :=
  Polynomial.map_pow _ _

lemma ra (p q : ℤ[X]) : rat (p+q) = rat p + rat q :=
  Polynomial.map_add _

lemma rs (p q : ℤ[X]) : rat (p-q) = rat p - rat q :=
  Polynomial.map_sub _

lemma rt : rat 2 = 2 := by simp [rat]

lemma ratN {p : ℤ[X]} (h : p ≠ 0) : rat p ≠ 0 := by
  intro e
  exact h (inj (e.trans (by simp [rat])))

lemma dm (p q : ℤ[X]) : red2 (p*q) = red2 p * red2 q :=
  Polynomial.map_mul _

lemma dp (p : ℤ[X]) (n : ℕ) : red2 (p^n) = red2 p ^ n :=
  Polynomial.map_pow _ _

lemma da (p q : ℤ[X]) : red2 (p+q) = red2 p + red2 q :=
  Polynomial.map_add _

lemma ds (p q : ℤ[X]) : red2 (p-q) = red2 p - red2 q :=
  Polynomial.map_sub _

lemma dt : red2 2 = 0 := by
  rw [show (2:ℤ[X]) = C 2 by simp, red2, Polynomial.map_C]
  change C (((2:ℤ):ZMod 2)) = 0
  rw [show (((2:ℤ) : ZMod 2)) = 0 by decide,map_zero]

lemma dz : red2 0 = 0 := by simp [red2]

lemma do' {x : ℤ} (h : Odd x) : red2 (C x) = 1 := by
  rw [red2, Polynomial.map_C]
  change C (x : ZMod 2) = 1
  rw [ZMod.intCast_eq_one_iff_odd.mpr h, map_one]

lemma dpp {n : ℕ} (h : 0 < n) : red2 (2^n) = 0 := by
  rw [dp,dt,zero_pow h.ne']

lemma dg : red2 G = X^3 + X^2 + 1 := by simp [G,red2]
lemma df : red2 f = red2 G ^ 2 := by
  rw [f,show (4:ℤ[X]) = 2*2 by norm_num,da,dm,dm,dt,zero_mul,zero_mul,add_zero,dp]

lemma twoPowN (n : ℕ) : (2:ℤ[X])^n ≠ 0 := by norm_num

lemma evenRed {p : ℤ[X]} (h : red2 p = 0) : (2:ℤ[X]) ∣ p := by
  rw [show (2:ℤ[X]) = C 2 by simp,C_dvd_iff_dvd_coeff]
  intro i
  have ei := congrArg (fun a : (ZMod 2)[X] => a.coeff i) h
  simp [red2] at ei
  exact even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp ei)

lemma primitiveN {p : ℤ[X]} (h : p.IsPrimitive) : red2 p ≠ 0 := by
  intro e
  have t := evenRed e
  rw [show (2:ℤ[X]) = C 2 by simp] at t
  have hunit := isPrimitive_iff_isUnit_of_C_dvd.mp h 2 t
  norm_num [Int.isUnit_iff] at hunit

lemma redN {p : ℤ[X]} (h : red2 p ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact h dz

lemma liftRed {p : (ZMod 2)[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ red2 q = p := by
  have hs : Function.Surjective (Int.castRingHom (ZMod 2)) := by
    intro a
    exact ⟨a.val,by simp⟩
  obtain ⟨y,hy⟩ := Polynomial.map_surjective _ hs p
  refine ⟨y %ₘ X^(n+1),?_,?_⟩
  · have e : (X^(n+1) : ℤ[X]) ≠ 1 := by
      intro e
      have := congrArg natDegree e
      simp at this
    simpa [Nat.lt_succ_iff] using natDegree_modByMonic_lt y (monic_X_pow _) e
  · rw [red2,Polynomial.map_modByMonic _ (monic_X_pow _), hy,Polynomial.map_pow,
        Polynomial.map_X,modByMonic_eq_self_iff (monic_X_pow _)]
    exact degree_lt_degree (by simpa using Nat.lt_succ_of_le h)

lemma integral {p q : ℤ[X]} (h : p.IsPrimitive) {r : ℚ[X]}
    (e : rat q = rat p * r) : ∃ z : ℤ[X], q = p*z ∧ rat z = r := by
  have hd : rat p ∣ rat q := ⟨r,e⟩
  obtain ⟨z,hz⟩ := h.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hd
  refine ⟨z,hz,?_⟩
  rw [hz,rm] at e
  exact mul_left_cancel₀ (ratN h.ne_zero) e

lemma integralDeg {p q : ℤ[X]} (h : p.IsPrimitive) {r : ℚ[X]} {n : ℕ}
    (e : rat q = rat p * r) (d : r.natDegree ≤ n) :
    ∃ z : ℤ[X], q = p*z ∧ z.natDegree ≤ n := by
  obtain ⟨z,hz,hzr⟩ := integral h e
  exact ⟨z,hz,by rwa [← degRat z,hzr]⟩

lemma clearRat (p : ℚ[X]) :
    ∃ (d : ℤ) (q : ℤ[X]), d ≠ 0 ∧ rat q = C (d : ℚ) * p := by
  obtain ⟨d,hd,he⟩ := IsLocalization.integerNormalization_spec (ℤ⁰) p
  refine ⟨d,IsLocalization.integerNormalization ℤ⁰ p,nonZeroDivisors.ne_zero hd,?_⟩
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
  exact he

lemma twoCancel {p q : ℤ[X]} {n : ℕ} (h : red2 p ≠ 0)
    (hd : (2:ℤ[X])^n ∣ p*q) : (2:ℤ[X])^n ∣ q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    obtain ⟨x,hx⟩ := hd
    rw [pow_succ'] at hx
    obtain ⟨y,hy⟩ : (2:ℤ[X]) ∣ q := by
      apply evenRed
      apply (mul_eq_zero.mp _).resolve_left h
      rw [← dm,hx,dm,dm,dt,zero_mul,zero_mul]
    rw [hy] at hx
    have hxy : p*y = 2^n*x := by
      apply mul_left_cancel₀ (show (2:ℤ[X]) ≠ 0 by norm_num)
      linear_combination hx
    obtain ⟨z,hz⟩ := ih (q := y) ⟨x,hxy⟩
    exact ⟨z,by rw [hy,hz,pow_succ',mul_assoc]⟩


lemma degProd {K : Type*} [Semiring K] {p q : K[X]} {n m : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m) : (p*q).natDegree ≤ n+m :=
  natDegree_mul_le.trans (Nat.add_le_add hp hq)

lemma degSum {K : Type*} [Semiring K] {p q : K[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p+q).natDegree ≤ n :=
  natDegree_add_le _ _ |>.trans (max_le hp hq)

lemma degSub {K : Type*} [Ring K] {p q : K[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p-q).natDegree ≤ n :=
  natDegree_sub_le _ _ |>.trans (max_le hp hq)

lemma degFactor {K : Type*} [Semiring K] [NoZeroDivisors K] {p q : K[X]} {n : ℕ}
    (hp : p ≠ 0) (h : (p*q).natDegree ≤ n) : q.natDegree ≤ n := by
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_mul hp hq] at h
  exact (Nat.le_add_left _ _).trans h

lemma degTwo {p : ℤ[X]} {b : ℕ} (n : ℕ) (h : p.natDegree ≤ b) :
    ((2:ℤ[X])^n*p).natDegree ≤ b := by
  simpa using (degProd (natDegree_pow_le (p := (2:ℤ[X])) (n := n)) h)

lemma degG : G.natDegree ≤ 3 := by
  unfold G
  compute_degree

lemma degF : f.natDegree ≤ 6 := by
  unfold f G
  compute_degree

lemma degg : g.natDegree ≤ 3 := by rw [← ratG,degRat]; exact degG

lemma degf : F.natDegree ≤ 6 := by rw [← ratF,degRat]; exact degF

lemma degConst {K : Type*} [Semiring K] {p : K[X]} {n : ℕ} (c : K)
    (h : p.natDegree ≤ n) : (C c * p).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans h

lemma degSquare {K : Type*} [Semiring K] {p : K[X]} {n : ℕ}
    (h : p.natDegree ≤ n) : (p^2).natDegree ≤ n+n := by
  rw [sq]
  exact degProd h h

lemma primSquare {p : ℤ[X]} (hp : p.IsPrimitive) : (p^2).IsPrimitive := by
  rw [sq]
  exact hp.mul hp

lemma powerIntegral {n : ℕ} {p q : ℤ[X]}
    (hq : red2 p ≠ 0)
    (e : p ∣ (2:ℤ[X])^n * q) : p ∣ q := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := twoCancel (q:=a) (n:=n) hq ⟨q,ha.symm⟩
  rw [hb] at ha
  exact ⟨b,mul_left_cancel₀ (twoPowN n) (by linear_combination ha)⟩

end X13.Dyadic
