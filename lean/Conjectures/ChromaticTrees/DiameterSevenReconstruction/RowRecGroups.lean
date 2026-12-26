import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.HomRules

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Quadratic
/-!
# The quadratic denominators in the low-order exclusion

The variables are the sizes divided by the distinguished size. The
hypotheses are the divisibility and linear pencil forced by the
multiplicity argument. The entries of a row are counted with multiplicity.
-/

noncomputable section
open Polynomial
namespace D7.Low

abbrev Poly := ℚ[X]

def lin (x : ℚ) : Poly := X + C x
def quad (a b : ℚ) : Poly := C a + X * (C b + X)
def cubic (a b c : ℚ) : Poly := C a + X * (C b + X * (C c + X))
def quart (a b c d : ℚ) : Poly :=
  C a + X * (C b + X * (C c + X * (C d + X)))

lemma quad_deg (a b : ℚ) : (quad a b).natDegree = 2 := by
  unfold quad
  compute_degree!

lemma equal_quad {a b c d : ℚ} (h : quad a b = quad c d) : a=c ∧ b=d := by
  constructor
  · simpa [quad] using congrArg (fun f : Poly => f.coeff 0) h
  · simpa [quad] using congrArg (fun f : Poly => f.coeff 1) h

lemma no_linear_remainder {a b r s : ℚ} (h : quad a b ∣ C r + X * C s) :
    r=0 ∧ s=0 := by
  have hz := eq_zero_of_dvd_of_natDegree_lt h (by rw [quad_deg]; compute_degree!)
  constructor
  · simpa using congrArg (fun f : Poly => f.coeff 0) hz
  · simpa using congrArg (fun f : Poly => f.coeff 1) hz

lemma no_constant {D : Poly} (hD : 0 < D.natDegree) {a : ℚ} (h : D ∣ C a) :
    a = 0 :=
  C_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt h (by rwa [natDegree_C]))

lemma residue_power {D U N Q V : Poly} {b c : ℚ} (k : ℕ)
    (hQ : D ∣ Q - C b) (hp : U = D + C c * N) (hq : Q * V = U^k) :
    D ∣ C c^k * N^k - C b * V := by
  have hd : D ∣ U - C c*N := by rw [hp, add_sub_cancel_right]
  have H := dvd_sub (dvd_mul_of_dvd_left hQ V)
    (dvd_trans hd (sub_dvd_pow_sub_pow U (C c*N) k))
  rw [sub_mul, hq, mul_pow] at H
  convert H using 1
  ring

/-- Profile 1,1,1 against x,x,x. -/
theorem equal_triples (x : ℚ) (h : quad 3 3 ∣ lin x ^ 3 - C (x^3)) : x=1 := by
  have e : lin x^3 - C (x^3) =
      quad 3 3 * (X+C (3*x-3)) + (C (9-9*x) + X*C (3*x^2-9*x+6)) := by
    simp [quad,lin,map_ofNat]
    ring
  rw [e, dvd_add_right (dvd_mul_right _ _)] at h
  linarith [(no_linear_remainder h).1]

/-- Profile 1,1,1 against x,x,x,t. -/
theorem triple_and_spare (x t c : ℚ) (hc : c ≠ 0)
    (hp : lin x * lin t = quad 3 3 + C c)
    (hQ : quad 3 3 ∣ lin x^3 * lin t - C (x^3*t)) : False := by
  have e : quad (x*t) (x+t) = quad (3+c) 3 := by
    rw [show quad (x*t) (x+t) = lin x * lin t by simp [quad,lin]; ring, hp]
    simp [quad,map_ofNat]
    ring
  obtain ⟨e0,e1⟩ := equal_quad e
  have r : lin x^3 * lin t - C (x^3*t) =
      quad 3 3 * (lin x^2+C c) +
      (C (c*(x^2-3)-x^3*t)+X*C (c*(2*x-3))) := by
    rw [show lin x^3 * lin t = (lin x * lin t)*lin x^2 by ring, hp]
    simp [quad,lin,map_ofNat]
    ring
  rw [r, dvd_add_right (dvd_mul_right _ _)] at hQ
  obtain ⟨h0,h1⟩ := no_linear_remainder hQ
  have hx : x=3/2 := by linarith [(mul_eq_zero.mp h1).resolve_left hc]
  have ht : t=3/2 := by linarith
  rw [hx,ht] at e0 h0
  linarith

/-- Opposite nonzero differences at the distinguished size.
This also includes t=1. -/
theorem cancelled_pair (t c b : ℚ) (ht : 0 < t) (hc : c ≠ 0) (U : Poly)
    (hp : U = quad (1+2*t) (2+t) + C c)
    (hQ : quad (1+2*t) (2+t) ∣ U^3 * lin 1^2 - C b) : False := by
  let D := quad (1+2*t) (2+t)
  have hmod : D ∣ U^3 - C c^3 := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow U (C c) 3)
    rw [hp, add_sub_cancel_right]
  have H := dvd_sub hQ (dvd_mul_of_dvd_left hmod (lin 1^2))
  have e : U^3 * lin 1^2 - C b - (U^3-C c^3)*lin 1^2 =
      D * C c^3 + (C (-2*t*c^3-b) + X * C (-t*c^3)) := by
    simp [D,quad,lin,map_ofNat]
    ring
  rw [e, dvd_add_right (dvd_mul_right _ _)] at H
  exact (mul_ne_zero (neg_ne_zero.mpr ht.ne') (pow_ne_zero 3 hc)) (no_linear_remainder H).2

/-- The common factor for four identical positions reduces the denominator to degree two. -/
theorem four_uniform (U : Poly) (c : ℚ) (hp : U = quad 2 2 + C c)
    (hQ : quad 2 2 ∣ U^3 - C ((2+c)^3)) : False := by
  have hd : quad 2 2 ∣ U-C c := by rw [hp, add_sub_cancel_right]
  have H := dvd_sub hQ (dvd_trans hd (sub_dvd_pow_sub_pow U (C c) 3))
  rw [show U^3-C ((2+c)^3)-(U^3-C c^3) = C (c^3-(2+c)^3) by simp] at H
  have h := sub_eq_zero.mp (no_constant (by rw [quad_deg]; decide) H)
  have he : c=2+c := Odd.pow_injective (by decide : Odd 3) h
  linarith

end D7.Low
end

-- Original module D7.FullCost
/-!
# Consequences of the first-difference equation

D and N are a denominator and numerator on the smaller side.
On the other side Z is the cleared moment QJ, j is J(0), and U
is the product of all unused linear factors of Q, with multiplicities.
No assumption that the active sizes on the two sides are disjoint is used.
-/

noncomputable section
open Polynomial
namespace D7.Low

lemma constant_unit {b : ℚ} (hb : b ≠ 0) : IsUnit (C b : Poly) :=
  Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)

lemma projected_divisibility {D N Q Z U : Poly} {b j : ℚ} (hb : b ≠ 0)
    (hu : U ∣ Q) (hz : U ∣ Z)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) :
    U ∣ N + C j * D := by
  have h : U ∣ C b * (N + C j * D) := by
    have e : C b * (N + C j * D) = N*Q + D*Z := by
      rw [map_mul] at cross
      linear_combination -cross
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hz _)
  exact (IsUnit.dvd_mul_left (constant_unit hb)).mp h

lemma reduced_divisibility {D N Q Z : Poly} {b j : ℚ} (hc : IsCoprime D N)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) :
    D ∣ Q-C b :=
  hc.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_right _ _)

lemma projected_leading {D N : Poly} (hD : D.Monic)
    (hd : N.natDegree < D.natDegree) (j : ℚ) :
    (N + C j * D).coeff D.natDegree = j := by
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hd, coeff_C_mul, hD.coeff_natDegree, zero_add, mul_one]

lemma projected_nonzero {D N : Poly} (hD : D.Monic) (hn : N ≠ 0)
    (hd : N.natDegree < D.natDegree) (j : ℚ) :
    N + C j * D ≠ 0 := by
  intro h
  have hj := projected_leading hD hd j
  rw [h,coeff_zero] at hj
  rw [←hj,map_zero,zero_mul,add_zero] at h
  exact hn h

lemma projected_degree {D N : Poly} (hd : N.natDegree < D.natDegree) (j : ℚ) :
    (N + C j * D).natDegree ≤ D.natDegree :=
  natDegree_add_le_of_degree_le hd.le (natDegree_C_mul_le _ _)

theorem cost_bound {D N Q Z U : Poly} {b j : ℚ}
    (hD : D.Monic) (hn : N ≠ 0) (hd : N.natDegree < D.natDegree)
    (hb : b ≠ 0) (hu : U ∣ Q) (hz : U ∣ Z)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) :
    U.natDegree ≤ D.natDegree :=
  (natDegree_le_of_dvd (projected_divisibility hb hu hz cross)
    (projected_nonzero hD hn hd j)).trans (projected_degree hd j)

/-- At full cost the unused polynomial is forced into a one-parameter pencil. -/
theorem full_cost {D N Q Z U : Poly} {b j : ℚ}
    (hD : D.Monic) (hU : U.Monic) (hn : N ≠ 0) (hd : N.natDegree < D.natDegree)
    (hc : IsCoprime D N) (hb : b ≠ 0) (hu : U ∣ Q) (hz : U ∣ Z)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) (eqd : U.natDegree = D.natDegree) :
    D ∣ Q-C b ∧ j ≠ 0 ∧ U = D + C j⁻¹ * N := by
  refine ⟨reduced_divisibility hc cross, ?_⟩
  have hnz := projected_nonzero hD hn hd j
  have hdeg := projected_degree hd j
  have hlead := projected_leading hD hd j
  obtain ⟨p, e⟩ := projected_divisibility hb hu hz cross
  rw [e] at hnz hdeg hlead
  have hp := right_ne_zero_of_mul hnz
  rw [natDegree_mul hU.ne_zero hp,eqd] at hdeg
  have hp0 := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
  rw [hp0, coeff_mul_C, ← eqd, hU.coeff_natDegree, one_mul] at hlead
  rw [hp0, hlead] at e
  have hj : j ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, add_zero, mul_zero] at e
    exact hn e
  refine ⟨hj, ?_⟩
  have hh : C j⁻¹ * C j = (1:Poly) := by rw [← map_mul, inv_mul_cancel₀ hj, map_one]
  linear_combination -(C j⁻¹) * e + (D-U) * hh

end D7.Low
end

-- Original module D7.RankBudget
/-!
# Both dimension bounds for first differences

V is the space of linear functionals on the span of the coefficient
vectors. Evaluating on all nonzero positions gives an injective map.
The polynomial form of the second bound retains the full dimension,
including a possible zero numerator at individual positions.
-/

noncomputable section
open Module Matrix Polynomial
namespace D7.Rank

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {s d : ℕ}

lemma vandermonde_zero (x w : Fin s → ℚ) (hx : Function.Injective x)
    (mom : ∀ i : Fin s, ∑ j, x j ^ i.val * w j = 0) : w=0 := by
  have hu : IsUnit (vandermonde x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero,
      det_vandermonde_ne_zero_iff]
    exact hx
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [mulVec_zero]
  funext i
  simpa only [mulVec,dotProduct,transpose_apply,vandermonde_apply,Pi.zero_apply] using mom i

lemma tail_injective {r : ℕ} (x : Fin (d+r) → ℚ) (hx : Function.Injective x)
    (S : V →ₗ[ℚ] (Fin (d+r) → ℚ)) (hs : Function.Injective S)
    (mom : ∀ v i, i<d → ∑ j, x j ^ i * S v j = 0) :
    Function.Injective (fun v => fun j : Fin r => S v (Fin.natAdd d j)) := by
  intro v w same
  let y : Fin d → ℚ := x ∘ Fin.castAdd r
  let a : Fin d → ℚ := fun j => S (v-w) (Fin.castAdd r j)
  have h0 (j : Fin r) : S (v-w) (Fin.natAdd d j) = 0 := by
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun same j
  have hy : Function.Injective y := hx.comp (Fin.castAdd_injective d r)
  have hz : a=0 := by
    apply vandermonde_zero y a hy
    intro i
    have he := mom (v-w) i.val i.isLt
    rw [Fin.sum_univ_add] at he
    simpa only [a,y,Function.comp_apply,h0,mul_zero,Finset.sum_const_zero,add_zero] using he
  apply sub_eq_zero.mp
  apply hs
  rw [map_zero]
  funext j
  refine Fin.addCases (motive:=fun i => S (v-w) i = (0:Fin (d+r) → ℚ) i)
    (fun i => ?_) h0 j
  exact congrFun hz i

theorem positions (x : Fin s → ℚ) (hx : Function.Injective x)
    (S : V →ₗ[ℚ] (Fin s → ℚ)) (hs : Function.Injective S)
    (mom : ∀ v i, i<d → ∑ j, x j ^ i * S v j = 0)
    (pos : 0 < finrank ℚ V) : d + finrank ℚ V ≤ s := by
  have lt : d<s := by
    by_contra! hle
    have zero (v : V) : S v=0 := vandermonde_zero x (S v) hx
      (fun i => mom v i.val (lt_of_lt_of_le i.isLt hle))
    let T : V →ₗ[ℚ] (Fin 0 → ℚ) := 0
    have ht : Function.Injective T := fun {v w} _ => hs ((zero v).trans (zero w).symm)
    have := LinearMap.finrank_le_finrank_of_injective ht
    simp only [Module.finrank_pi,Fintype.card_fin] at this
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  let T : V →ₗ[ℚ] (Fin r → ℚ) := {
    toFun := fun v j => S v (Fin.natAdd d j)
    map_add' := by intros; funext j; simp
    map_smul' := by intros; funext j; simp }
  have hT : Function.Injective T := tail_injective x hx S hs mom
  have h := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_pi,Fintype.card_fin] at h
  omega

theorem multiples (U : ℚ[X]) (hu : U≠0)
    (F : V →ₗ[ℚ] ℚ[X]) (hf : Function.Injective F)
    (div : ∀ v, U ∣ F v) (deg : ∀ v, (F v).natDegree ≤ d)
    (pos : 0 < finrank ℚ V) :
    U.natDegree + finrank ℚ V ≤ d+1 := by
  choose f eq using div
  let L : V →ₗ[ℚ] ℚ[X] := {
    toFun := f
    map_add' := by
      intro x y
      apply mul_left_cancel₀ hu
      rw [mul_add,←eq,←eq,←eq,map_add]
    map_smul' := by
      intro c v
      apply mul_left_cancel₀ hu
      change U * f (c • v) = U * (c • f v)
      rw [mul_smul_comm,←eq,←eq,map_smul] }
  let k := d+1-U.natDegree
  have range (v : V) : L v ∈ degreeLT ℚ k := by
    change f v ∈ degreeLT ℚ k
    by_cases h : f v=0
    · rw [h]
      exact Submodule.zero_mem _
    have hdeg := deg v
    rw [eq,natDegree_mul hu h] at hdeg
    rw [mem_degreeLT,←natDegree_lt_iff_degree_lt h]
    unfold k
    omega
  let R := (degreeLTEquiv ℚ k).toLinearMap.comp (L.codRestrict _ range)
  have hi : Function.Injective R := by
    intro x y h
    have he := (degreeLTEquiv ℚ k).injective h
    have same : f x = f y := congrArg Subtype.val he
    apply hf
    rw [eq,eq,same]
  have lim := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_fin] at lim
  unfold k at lim
  omega

/-- Apply the dimension estimate before specializing to a scalar
numerator. The cross equation at every projected direction supplies
the same common divisor, regardless of cancellations at some sizes. -/
theorem degree_budget {D Q U : ℚ[X]} {b : ℚ}
    (hD : D.Monic) (hu : U ≠ 0) (hb : b ≠ 0) (hQ : U ∣ Q)
    (N : V →ₗ[ℚ] ℚ[X]) (hj : V →ₗ[ℚ] ℚ) (Z : V → ℚ[X])
    (hn : Function.Injective N) (hd : ∀ v, (N v).natDegree < D.natDegree)
    (hz : ∀ v, U ∣ Z v)
    (cross : ∀ v, N v * (Q-C b) = D * (C (b*hj v) - Z v))
    (pos : 0 < finrank ℚ V) :
    U.natDegree + finrank ℚ V ≤ D.natDegree+1 := by
  let F : V →ₗ[ℚ] ℚ[X] := {
    toFun := fun v => N v + C (hj v) * D
    map_add' := by
      intro x y
      rw [map_add,map_add,map_add,add_mul]
      ring
    map_smul' := by
      intro x y
      simp only [map_smul,RingHom.id_apply,smul_eq_mul,map_mul,smul_eq_C_mul]
      ring }
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    by_contra ne
    have n : N v ≠ 0 := by
      intro he
      exact ne (hn (he.trans (map_zero N).symm))
    exact Low.projected_nonzero hD n (hd v) (hj v) h
  exact multiples U hu F hi (fun v => Low.projected_divisibility hb hQ (hz v) (cross v))
    (fun v => Low.projected_degree (hd v) (hj v)) pos

end D7.Rank
end

-- Original module D7.Head
/-!
# Algebra of the unknown positive head

These are the two obstructions after pairing the rows by size in
the single-head calculation. Only nonvanishing of the sizes is needed.
For two rows the two head intervals may overlap in one coordinate.
-/

noncomputable section
open Polynomial
namespace D7.Head
open D7.Low

variable {n : ℕ} (k m t : Fin n → ℚ)

def factor (r : Poly) (i : Fin n) : Poly := 1 + C (k i) * r + C (m i) * X

def perturbation : Prop :=
  ∀ r : Poly, (∏ i, factor k m r i) - (∏ i, factor k t r i) = X

def zeroLine (i : Fin n) : Poly := -C (k i)⁻¹ * (1 + C (m i)*X)

lemma restricted (hk : ∀ i, k i ≠ 0) (i : Fin n) :
    factor k t (zeroLine k m i) i = C (t i - m i)*X := by
  have e : C (k i) * C (k i)⁻¹ = (1:Poly) := by
    rw [←map_mul,mul_inv_cancel₀ (hk i),map_one]
  unfold factor zeroLine
  rw [map_sub]
  linear_combination -(1+C (m i)*X)*e

lemma restrict_product (hk : ∀ i, k i ≠ 0) (h : perturbation k m t) (i : Fin n) :
    C (t i - m i) *
      (∏ j ∈ (Finset.univ.erase i), factor k t (zeroLine k m i) j) = -1 := by
  have hi : factor k m (zeroLine k m i) i = 0 := by
    rw [restricted k m m hk,sub_self,map_zero,zero_mul]
  have eq := h (zeroLine k m i)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,zero_sub,
      ←Finset.mul_prod_erase _ _ (Finset.mem_univ i),restricted k m t hk] at eq
  apply mul_left_cancel₀ (X_ne_zero : (X:Poly) ≠ 0)
  linear_combination -eq

lemma slopes (hk : ∀ i, k i ≠ 0) (h : perturbation k m t) :
    (∀ i, t i / k i ≠ m i / k i) ∧
    (∀ i j, i≠j → t j / k j = m i / k i) := by
  constructor
  · intro i eq
    have e := restrict_product k m t hk h i
    have he : t i=m i := mul_right_cancel₀ (hk i) ((div_eq_div_iff (hk i) (hk i)).mp eq)
    rw [he,sub_self,map_zero,zero_mul] at e
    exact neg_ne_zero.mpr one_ne_zero e.symm
  · intro i j ne
    have hu : IsUnit (factor k t (zeroLine k m i) j) := by
      apply isUnit_of_dvd_one
      have hd := Finset.dvd_prod_of_mem (factor k t (zeroLine k m i))
        (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)
      have hv := dvd_mul_of_dvd_right hd (C (t i-m i))
      rw [restrict_product k m t hk h i] at hv
      simpa using hv
    have hf := coeff_eq_zero_of_natDegree_lt
      (show (factor k t (zeroLine k m i) j).natDegree < 1 by
        rw [natDegree_eq_zero_of_isUnit hu]; decide)
    have hl : t j - k j * (k i)⁻¹ * m i = 0 := by
      simp [factor,zeroLine,coeff_one] at hf
      linear_combination hf
    apply (div_eq_div_iff (hk j) (hk i)).mpr
    have e := inv_mul_cancel₀ (hk i)
    linear_combination k i * hl + k j * m i * e

theorem three_or_more (hn : 3≤n) (hk : ∀ i, k i ≠ 0) :
    ¬ perturbation k m t := by
  intro h
  obtain ⟨ne,eq⟩ := slopes k m t hk h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  exact ne a ((eq b a (by simp [a,b])).trans
    ((eq b c (by simp [b,c])).symm.trans (eq a c (by simp [a,c]))))

/-- Coefficients of u, the constant term and its linearization at the
uniform point, after the two terminal rows have been paired by size. -/
def twoEquations (u v r R s S : ℚ) : Prop :=
  ∃ d e a b : ℚ, d+e = -r+R+s-S ∧ v*d+u*e=0 ∧
    d*b+e*a+(d+r-s)*(e+r-s) = (r-s)*(R-s)

theorem two_rows {u v : ℚ} (hu : u≠0) {i j : ℕ} (h : i<j)
    (eq : ∀ x : ℕ → ℚ, twoEquations u v (x i) (x (i+1)) (x j) (x (j+1))) : False := by
  have ne : u≠v := by
    rintro rfl
    obtain ⟨d,e,a,b,hs,hw,_⟩ := eq (fun k => if k=j+1 then 1 else 0)
    simp only [ite_eq_right (by omega : i≠j+1),ite_eq_right (by omega : i+1≠j+1),
      ite_eq_right (by omega : j≠j+1),ite_true] at hs
    apply hu
    linear_combination u*hs-hw
  obtain ⟨d,e,a,b,hs,hw,hc⟩ :=
    eq (fun k => if k=i then 1 else if k=j+1 then -1 else 0)
  simp only [ite_true,ite_eq_right (by omega : i+1≠i),ite_eq_right (by omega : j≠i),
    ite_eq_right (by omega : j+1≠i),ite_eq_right (by omega : i+1≠j+1),
    ite_eq_right (by omega : j≠j+1)] at hs hc
  have d0 : d=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination u*hs-hw
  have e0 : e=0 := by linarith
  rw [d0,e0] at hc
  norm_num at hc

end D7.Head
end

-- Original module D7.RowRec
/-!
# Single-side star coordinates

Use an arbitrary coefficient domain for the specializations of the x's.
A row is a multiset of labels, including repeated labels. The independent
polynomial variable X stands for u after changing basis, and for v before.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

abbrev Row := Multiset ℕ
abbrev Side := Multiset Row
abbrev Poly := ℚ[X]

variable {R : Type*} [CommRing R]

def form (x : ℕ → R) (c : Row) : R := (c.map x).sum

def product (L : Multiset R) : R[X] := (L.map fun a => X + C a).prod

lemma product_cons (a : R) (L : Multiset R) :
    product (a ::ₘ L) = (X + C a) * product L := by
  simp [product]

lemma product_add (L M : Multiset R) :
    product (L+M) = product L * product M := by
  simp [product]

lemma product_neg (L : Multiset R) :
    product L = ((L.map Neg.neg).map (fun a => X - C a)).prod := by
  simp [product,Multiset.map_map,sub_eq_add_neg]

lemma product_monic (L : Multiset R) : (product L).Monic := by
  rw [product_neg]
  exact monic_multisetProd_X_sub_C _

lemma product_degree [Nontrivial R] (L : Multiset R) :
    (product L).natDegree = L.card := by
  rw [product_neg,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma product_injective [IsDomain R] : Function.Injective (product (R:=R)) := by
  intro L M h
  have e := congrArg Polynomial.roots h
  rw [product_neg,product_neg,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at e
  exact Multiset.map_injective neg_injective e

/-- Ascending products, including the empty product. -/
def rising (x : ℕ → R) (h n : ℕ) : R[X] :=
  ∏ i ∈ Finset.range n, (X + C (x (h+i)))

lemma rising_monic (x : ℕ → R) (h n : ℕ) : (rising x h n).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

lemma rising_degree [Nontrivial R] (x : ℕ → R) (h n : ℕ) :
    (rising x h n).natDegree = n := by
  rw [rising,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

def transform (x : ℕ → R) (h : ℕ) : R[X] →+ R[X] where
  toFun p := p.sum fun n a => C a * rising x h n
  map_zero' := by simp
  map_add' p q := sum_add_index _ _ _ (by simp) (by simp [add_mul])

lemma transform_apply (x : ℕ → R) (h : ℕ) (p : R[X]) :
    transform x h p = p.sum (fun n a => C a * rising x h n) := rfl

lemma transform_top [Nontrivial R] (x : ℕ → R) (h : ℕ) {p : R[X]} (hp : p ≠ 0) :
    (transform x h p).coeff p.natDegree = p.coeff p.natDegree := by
  rw [transform_apply,coeff_sum,sum_def,
    Finset.sum_eq_single_of_mem _ (natDegree_mem_support_of_ne_zero hp),coeff_C_mul]
  · have e := (rising_monic x h p.natDegree).coeff_natDegree
    rw [rising_degree] at e
    rw [e,mul_one]
  · intro j hj hn
    have lt := lt_of_le_of_ne (le_natDegree_of_mem_supp _ hj) hn
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=rising x h j) (by rwa [rising_degree]),mul_zero]

theorem transform_injective [Nontrivial R] (x : ℕ → R) (h : ℕ) :
    Function.Injective (transform x h) := by
  intro p q e
  by_contra ne
  have H := transform_top x h (sub_ne_zero.mpr ne)
  rw [map_sub,e,sub_self,coeff_zero] at H
  exact mem_support_iff.mp (natDegree_mem_support_of_ne_zero (sub_ne_zero.mpr ne)) H.symm

lemma uniform (r : R) (h : ℕ) (p : R[X]) :
    transform (fun _ => r) h p = p.comp (X+C r) := by
  simp [transform_apply,rising,comp_eq_sum_left]

def full (x : ℕ → R) (W : Side) := product (W.map (form x))

def F (h : ℕ) (x : ℕ → R) (W : Side) := transform x h (full x W)

def G (x : ℕ → R) (W : Side) := transform x 1 (full x W).divX

theorem F_iff [IsDomain R] (h : ℕ) (x : ℕ → R) (A B : Side) :
    F h x A = F h x B ↔ A.map (form x) = B.map (form x) := by
  rw [F,F,(transform_injective x h).eq_iff,full,full,product_injective.eq_iff]

theorem divX_iff (P Q : R[X]) :
    P.divX = Q.divX ↔ ∃ a : R, P-Q=C a := by
  constructor
  · intro h
    refine ⟨P.coeff 0-Q.coeff 0,?_⟩
    have hP := divX_mul_X_add P
    rw [h] at hP
    rw [map_sub]
    linear_combination divX_mul_X_add Q - hP
  · rintro ⟨a,e⟩
    ext i
    rw [coeff_divX,coeff_divX,←sub_eq_zero,←coeff_sub,e,coeff_C,ite_eq_right (Nat.succ_ne_zero _)]

theorem G_iff [Nontrivial R] (x : ℕ → R) (A B : Side) :
    G x A = G x B ↔ ∃ a : R, full x A-full x B=C a := by
  rw [G,G,(transform_injective x 1).eq_iff,divX_iff]

/-- On the curve x_i=Z^i the coefficient of Z^i is a label count. -/
def curve (i : ℕ) : Poly := X^i

lemma form_coeff (c : Row) (i : ℕ) :
    (form curve c).coeff i = (c.count i : ℚ) := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons j c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,coeff_add,←form,ih,
      curve,coeff_X_pow,Multiset.count_cons]
    by_cases h : i=j <;> simp [h,add_comm]

lemma curve_injective : Function.Injective (form curve) := by
  intro c d h
  apply Multiset.ext'
  intro i
  apply Nat.cast_injective (R:=ℚ)
  rw [←form_coeff,←form_coeff,h]

theorem known_head (h : ℕ) : Function.Injective (F h curve) := by
  intro A B e
  exact Multiset.map_injective curve_injective ((F_iff h curve A B).mp e)

theorem split_difference {A B : Side} (e : G curve A = G curve B) (ne : A ≠ B) :
    ∃ a : Poly, a ≠ 0 ∧ full curve A-full curve B=C a := by
  obtain ⟨a,ha⟩ := (G_iff curve A B).mp e
  refine ⟨a,fun h => ne ?_,ha⟩
  rw [h,map_zero] at ha
  exact Multiset.map_injective curve_injective (product_injective (sub_eq_zero.mp ha))

end D7.RowRec
end

-- Original module D7.RowRecPerturb
/-!
# From the actual positive-head polynomial to the last-slot test

At a uniform specialization the head disappears, so one may index both
families by the same finite type and pair the sizes, including repeats.
The largest head slot of the second family then moves only its monic term.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type*} [CommRing R]

lemma form_const (r : R) (c : Row) :
    form (fun _ => r) c = (c.card:R)*r := by
  change (c.map (Function.const ℕ r)).sum = _
  rw [Multiset.map_const,Multiset.sum_replicate,nsmul_eq_mul]

lemma sizes {h j : ℕ} {A B : Side}
    (eq : F h (fun _ => (1:Poly)) A = F j (fun _ => 1) B) :
    A.map Multiset.card = B.map Multiset.card := by
  have e : F h (fun _ => (1:Poly)) B = F j (fun _ => 1) B := by
    rw [F,F,uniform,uniform]
  rw [←e,F_iff] at eq
  apply Multiset.map_injective (f:=Nat.cast (R:=Poly)) Nat.cast_injective
  simp only [Multiset.map_map,Function.comp_def]
  simpa only [show form (fun _ => (1:Poly)) = (fun c => (c.card:Poly)) from
    funext (fun c => by rw [form_const,mul_one])] using eq

lemma paired {A B : Side} (eq : A.map Multiset.card = B.map Multiset.card) :
    ∃ (n : ℕ) (f g : Fin n → Row), A = ↑(List.ofFn f) ∧ B = ↑(List.ofFn g) ∧
      ∀ i, (f i).card=(g i).card := by
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at eq
  induction eq with
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,by simp,by simp,fun i => Fin.elim0 i⟩
  | @cons a b A B e _ ih =>
    obtain ⟨n,f,g,rfl,rfl,h⟩ := ih
    refine ⟨n+1,Fin.cons a f,Fin.cons b g,?_,?_,?_⟩
    · rw [List.ofFn_cons]; rfl
    · rw [List.ofFn_cons]; rfl
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using e
      | succ i => simpa only [Fin.cons_succ] using h i

lemma full_degree [Nontrivial R] (x : ℕ → R) (A : Side) :
    (full x A).natDegree = A.card := by
  rw [full,product_degree,Multiset.card_map]

lemma eval_rising (x : ℕ → R) (u : R) (h n : ℕ) :
    eval u (rising x h n) = ∏ i ∈ Finset.range n, (u + x (h+i)) := by
  simp [rising,eval_prod]

lemma eval_F_top [Nontrivial R] (x : ℕ → R) (u : R) (h : ℕ) (A : Side)
    (low : ∀ n, n<A.card → eval u (rising x h n)=1) :
    eval u (F h x A) - eval 1 (full x A) = eval u (rising x h A.card)-1 := by
  have mon : (full x A).Monic := product_monic _
  have hm := natDegree_mem_support_of_ne_zero mon.ne_zero
  have hc := mon.coeff_natDegree
  rw [full_degree] at hm hc
  rw [F,transform_apply,eval_sum,eval_eq_sum (x:=1),sum_def,sum_def,
    ←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem _ hm]
  · rw [eval_mul,eval_C,hc,one_mul,one_pow,one_mul]
  · intro i hi hn
    have hle := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hle
    rw [eval_mul,eval_C,low i (lt_of_le_of_ne hle hn),one_pow,sub_self]

def bump (m : ℕ) (r : Poly) (i : ℕ) : Poly := if i=m then r+X else r

lemma bump_form (m : ℕ) (r : Poly) (c : Row) :
    form (bump m r) c = C (c.card:ℚ)*r + C (c.count m:ℚ)*X := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons,
      Multiset.count_cons]
    by_cases he : i=m
    · simp [bump,he]; ring
    · simp [bump,he,Ne.symm he]; ring

lemma unperturbed (m : ℕ) (r : Poly) (h n : ℕ) (hn : h+n ≤ m) :
    eval (1-r) (rising (bump m r) h n) = 1 := by
  rw [eval_rising]
  apply Finset.prod_eq_one
  intro i hi
  have hit := Finset.mem_range.mp hi
  rw [bump,ite_eq_right (by omega : h+i≠m),sub_add_cancel]

lemma last_slot (h : ℕ) (r : Poly) (n : ℕ) :
    eval (1-r) (rising (bump (h+n) r) h (n+1)) = 1+X := by
  rw [eval_rising,Finset.prod_range_succ,←eval_rising,unperturbed _ _ _ _ le_rfl]
  simp [bump,←add_assoc]

lemma perturb_eval {n : ℕ} (m : ℕ) (r : Poly) (f : Fin n → Row) :
    eval 1 (full (bump m r) ↑(List.ofFn f)) =
      ∏ i, Head.factor (fun i => ((f i).card : ℚ)) (fun i => ((f i).count m : ℚ)) r i := by
  rw [full,product,eval_multiset_prod]
  simp only [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  simp [Head.factor,bump_form,add_assoc]

theorem larger_head {h j n : ℕ} (lt : h<j) (hn : 3≤n) (f g : Fin n → Row)
    (pos : ∀ i, 0<(f i).card) (pair : ∀ i, (f i).card=(g i).card)
    (eq : ∀ x : ℕ → Poly, F h x ↑(List.ofFn f) = F j x ↑(List.ofFn g)) : False := by
  let m := j+(n-1)
  apply Head.three_or_more (fun i => ((f i).card : ℚ))
    (fun i => ((f i).count m : ℚ)) (fun i => ((g i).count m : ℚ))
    hn (fun i => Nat.cast_ne_zero.mpr (pos i).ne')
  intro r
  have hA : (↑(List.ofFn f) : Side).card = n := by simp
  have hB : (↑(List.ofFn g) : Side).card = n := by simp
  have eA := eval_F_top (bump m r) (1-r) h ↑(List.ofFn f)
    (fun k hk => unperturbed _ _ _ _ (by unfold m; omega))
  have eB := eval_F_top (bump m r) (1-r) j ↑(List.ofFn g)
    (fun k hk => unperturbed _ _ _ _ (by unfold m; omega))
  have top : eval (1-r) (rising (bump m r) j n) = 1+X := by
    convert last_slot j r (n-1) using 2
    congr 1
    omega
  rw [eq,hA,unperturbed _ _ _ _ (by unfold m; omega),perturb_eval] at eA
  rw [hB,top,perturb_eval,show (fun i => ((g i).card:ℚ)) =
    (fun i => ((f i).card:ℚ)) from funext (fun i => by rw [pair])] at eB
  linear_combination eB-eA

end D7.RowRec
end

-- Original module D7.RowRecHead
/-!
# Identification of the positive head

In the two-row case translate all coordinates by the same indeterminate.
After pairing the sizes, the discrepancies between corresponding rows
are constant in that indeterminate. Evaluation at the first head separates
the constant equation and its linearization without assuming that the
two head intervals are disjoint.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type*} [CommRing R]

lemma F_pair [Nontrivial R] (h : ℕ) (x : ℕ → R) (c d : Row) :
    F h x {c,d} =
      C (form x c * form x d) + C (form x c + form x d) * (X + C (x h)) +
        (X+C (x h))*(X+C (x (h+1))) := by
  have bound : (full x {c,d}).support ⊆ Finset.range 3 := by
    intro i hi
    have hh := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hh
    simp at hh
    exact Finset.mem_range.mpr (by omega)
  have e : full x {c,d} = (X+C (form x c))*(X+C (form x d)) := by
    simp [full,product]
  have top := (product_monic (({c,d} : Side).map (form x))).coeff_natDegree
  change (full x {c,d}).coeff (full x {c,d}).natDegree = 1 at top
  rw [full_degree] at top
  change (full x {c,d}).coeff 2 = 1 at top
  rw [F,transform_apply,sum_eq_of_subset _ (by simp) bound,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,top,e]
  simp [rising,Finset.prod_range_succ,add_mul,coeff_zero_eq_eval_zero,eval_mul]
  ring

lemma pair_linear [Nontrivial R] (h : ℕ) (x : ℕ → R) (c d : Row) :
    (F h x {c,d}).coeff 1 = form x c + form x d + x h + x (h+1) := by
  rw [F_pair]
  simp [add_mul]
  ring

lemma pair_point [Nontrivial R] (h : ℕ) (x : ℕ → R) (c d : Row) (u : R) :
    eval u (F h x {c,d}) =
      (form x c+u+x h)*(form x d+u+x h)+(u+x h)*(x (h+1)-x h) := by
  rw [F_pair]
  simp [eval_mul]
  ring

def translate (x : ℕ → ℚ) (i : ℕ) : Poly := C (x i)+X

lemma form_translate (x : ℕ → ℚ) (c : Row) :
    form (translate x) c = C (form x c)+C (c.card:ℚ)*X := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons,
      show form x (i ::ₘ c) = x i + form x c by simp [form]]
    simp [translate]
    ring

lemma pair_equations {h j : ℕ} {c d e f : Row} (ce : c.card=e.card) (df : d.card=f.card)
    (x : ℕ → ℚ) (eq : F h (translate x) {c,d} = F j (translate x) {e,f}) :
    Head.twoEquations (c.card:ℚ) (d.card:ℚ) (x h) (x (h+1)) (x j) (x (j+1)) := by
  let a := form x e - form x c - x h + x j
  let b := form x f - form x d - x h + x j
  have l := congrArg (fun P : Poly[X] => P.coeff 1) eq
  simp only [pair_linear,form_translate,translate,←ce,←df] at l
  have l₀ := congrArg (eval 0) l
  simp only [eval_add,eval_C,eval_X,eval_mul,mul_zero,add_zero] at l₀
  have sum : a+b = -x h+x (h+1)+x j-x (j+1) := by
    unfold a b
    linear_combination -l₀
  have t := congrArg (eval (-(translate x h))) eq
  rw [pair_point,pair_point] at t
  simp only [form_translate,translate,←ce,←df] at t
  have identity : C (b*form x c+a*form x d+a*b+(x j-x h)*(x (j+1)-x j)) +
      C (b*(c.card:ℚ)+a*(d.card:ℚ))*X = (0:Poly) := by
    unfold a b
    simp only [map_add,map_mul,map_sub]
    linear_combination -t
  have hw := congrArg (fun p : Poly => p.coeff 1) identity
  have hz := congrArg (eval 0) identity
  simp only [coeff_add,coeff_mul_X,coeff_C,ite_eq_right one_ne_zero,ite_true,zero_add,
    coeff_zero] at hw
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_zero,add_zero,eval_zero] at hz
  refine ⟨a,b,form x c,form x d,sum,?_,?_⟩
  · linear_combination hw
  · linear_combination hz + (x h-x j)*sum

theorem pair_head {h j : ℕ} {c d e f : Row} (lt : h<j) (hc : 0<c.card)
    (ce : c.card=e.card) (df : d.card=f.card)
    (eq : ∀ x : ℕ → Poly, F h x {c,d} = F j x {e,f}) : False :=
  Head.two_rows (u:=(c.card:ℚ)) (v:=(d.card:ℚ)) (Nat.cast_ne_zero.mpr hc.ne') lt
    (fun x => pair_equations ce df x (eq (translate x)))

lemma exclude_smaller {h j : ℕ} {A B : Side} (lt : h<j) (s : 2≤A.card)
    (positive : ∀ c ∈ A, 0<c.card)
    (eq : ∀ x : ℕ → Poly, F h x A = F j x B) : False := by
  obtain ⟨n,f,g,rfl,rfl,he⟩ := paired (sizes (eq (fun _ => 1)))
  have pos (i : Fin n) : 0 < (f i).card :=
    positive _ (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hn : 2≤n := by simpa using s
  rcases eq_or_lt_of_le hn with h₂|h₃
  · subst n
    apply pair_head lt (pos 0) (he 0) (he 1)
    intro x
    simpa [List.ofFn_succ] using! eq x
  · exact larger_head lt h₃ f g pos he eq

/-- This is a test on one fixed coefficient ring. It uses arbitrary
polynomial substitutions of the label variables, including Z^i. -/
theorem unknown_head {h j : ℕ} {A B : Side} (s : 2≤A.card)
    (positive : ∀ c ∈ A, 0<c.card)
    (eq : ∀ x : ℕ → Poly, F h x A = F j x B) : h=j ∧ A=B := by
  have hs := sizes (eq (fun _ => 1))
  have e : A.card=B.card := by simpa using congrArg Multiset.card hs
  rcases lt_trichotomy h j with hlt|rfl|hgt
  · exact False.elim (exclude_smaller hlt s positive eq)
  · exact ⟨rfl,known_head _ (eq curve)⟩
  · have pos (d : Row) (hd : d ∈ B) : 0<d.card := by
      have hm : d.card ∈ A.map Multiset.card := by
        rw [hs]
        exact Multiset.mem_map.mpr ⟨d,hd,rfl⟩
      obtain ⟨c,hc,he⟩ := Multiset.mem_map.mp hm
      rw [←he]
      exact positive c hc
    exact False.elim (exclude_smaller hgt (by omega) pos (fun x => (eq x).symm))

end D7.RowRec
end

-- Original module D7.RowRecPair
/-!
# Monic rows with their constant terms deleted

A zero in the row records a zero root. For a positive label the root is
its reciprocal. All statements keep multiplicities, even at zero.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def reciprocal (i : ℕ) : ℚ := (i : ℚ)⁻¹

def monicRow (c : Row) : Poly :=
  ((c.map reciprocal).map (fun a => X - C a)).prod

def N (c : Row) : Poly := monicRow c - C ((monicRow c).coeff 0)

def weight (c : Row) : ℚ := (c.map reciprocal).sum

lemma monicRow_monic (c : Row) : (monicRow c).Monic :=
  monic_multisetProd_X_sub_C _

lemma monicRow_degree (c : Row) : (monicRow c).natDegree = c.card := by
  rw [monicRow,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma monicRow_roots (c : Row) : (monicRow c).roots = c.map reciprocal :=
  roots_multiset_prod_X_sub_C _

lemma monicRow_injective : Function.Injective monicRow := by
  intro c d h
  apply Multiset.map_injective (f:=reciprocal) (inv_injective.comp Nat.cast_injective)
  rw [←monicRow_roots,←monicRow_roots,h]

lemma monicRow_add (c d : Row) : monicRow (c+d) = monicRow c * monicRow d := by
  simp [monicRow]

lemma N_top (c : Row) {p : ℕ} (hp : 0<p) (hc : c.card=p) :
    (N c).coeff p = 1 := by
  have e := (monicRow_monic c).coeff_natDegree
  rw [monicRow_degree,hc] at e
  rw [N,coeff_sub,coeff_C,ite_eq_right hp.ne',sub_zero,e]

lemma N_difference {c d : Row} (h : N c = N d) :
    ∃ a : ℚ, monicRow c - monicRow d = C a := by
  refine ⟨(monicRow c).coeff 0 - (monicRow d).coeff 0,?_⟩
  rw [map_sub]
  unfold N at h
  linear_combination h

lemma row_root {c : Row} {i : ℕ} (hi : i ∈ c) :
    eval (reciprocal i) (monicRow c) = 0 := by
  rw [←IsRoot.def,←mem_roots (monicRow_monic c).ne_zero,monicRow_roots]
  exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩

theorem shared_root {c d : Row} {i : ℕ} (h : N c = N d) (hc : i ∈ c) (hd : i ∈ d) : c=d := by
  obtain ⟨a,ha⟩ := N_difference h
  have hz := congrArg (eval (reciprocal i)) ha
  rw [eval_sub,row_root hc,row_root hd,sub_self,eval_C] at hz
  rw [←hz,map_zero] at ha
  exact monicRow_injective (sub_eq_zero.mp ha)

lemma N_weight (c : Row) (hc : 2 ≤ c.card) :
    (N c).coeff (c.card-1) = -weight c := by
  have h := multiset_prod_X_sub_C_coeff_card_pred (c.map reciprocal)
    (by rw [Multiset.card_map]; omega)
  rw [Multiset.card_map] at h
  rw [N,coeff_sub,coeff_C,ite_eq_right (by omega : c.card-1≠0),sub_zero]
  exact h

theorem weight_eq {c d : Row} (h : N c = N d) (hc : 2 ≤ c.card) (hd : c.card=d.card) :
    weight c = weight d := by
  apply neg_injective
  rw [←N_weight c hc,←N_weight d (by omega),h,hd]

/-- Two monic products with matched positive-degree coefficients.
The leading term first forces the two shifts to sum to zero. -/
lemma pair_algebra {P Q R S : Poly} {p : ℕ} (hp : 0 < p)
    (hP : P.coeff p = 1) (hQ : Q.coeff p = 1)
    (h : P*Q=R*S) (h₁ : ∃ a, P-R=C a) (h₂ : ∃ b, Q-S=C b) :
    (P=R ∧ Q=S) ∨ (P=S ∧ Q=R) := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have he : C b*P + C a*Q = C (a*b) := by
    rw [map_mul]
    linear_combination h - Q*ha - R*hb + C b*ha
  have hab := congrArg (fun f : Poly => f.coeff p) he
  simp only [coeff_add,coeff_C_mul,hP,hQ,mul_one,coeff_C,ite_eq_right hp.ne'] at hab
  have hb' : b= -a := eq_neg_of_add_eq_zero_left hab
  rw [hb',map_neg] at hb he
  by_cases hz : a=0
  · rw [hz,map_zero] at ha hb
    rw [neg_zero] at hb
    exact Or.inl ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩
  · rw [map_mul,map_neg] at he
    right
    have hs : P=S := by
      apply mul_left_cancel₀ (C_eq_zero.not.mpr hz)
      linear_combination -he + C a*hb
    exact ⟨hs,by linear_combination ha + hb - hs⟩

lemma two_matched {c d r s : Row} (hc : 0<c.card) (hd : c.card=d.card)
    (roots : c+d=r+s) (h₁ : N c=N r) (h₂ : N d=N s) :
    (c=r ∧ d=s) ∨ (c=s ∧ d=r) := by
  have H := congrArg monicRow roots
  rw [monicRow_add,monicRow_add] at H
  have hP := (monicRow_monic c).coeff_natDegree
  have hQ := (monicRow_monic d).coeff_natDegree
  rw [monicRow_degree] at hP
  rw [monicRow_degree,←hd] at hQ
  simpa only [monicRow_injective.eq_iff] using
    pair_algebra hc hP hQ H (N_difference h₁) (N_difference h₂)

theorem two_rows {c d r s : Row} (hc : 0<c.card) (hd : c.card=d.card)
    (roots : c+d=r+s) (rows : ({N c,N d} : Multiset Poly) = {N r,N s}) :
    ({c,d} : Side) = {r,s} := by
  have choose : (N c=N r ∧ N d=N s) ∨ (N c=N s ∧ N d=N r) := by
    have hm : N c ∈ ({N r,N s} : Multiset Poly) := by rw [←rows]; simp
    rcases (show N c=N r ∨ N c=N s by simpa using hm) with h|h
    · rw [h] at rows
      exact Or.inl ⟨h,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp rows)⟩
    · rw [h,show ({N r,N s} : Multiset Poly) = {N s,N r} from Multiset.cons_swap _ _ 0] at rows
      exact Or.inr ⟨h,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp rows)⟩
  rcases choose with ⟨h,k⟩ | ⟨h,k⟩
  · rcases two_matched hc hd roots h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Multiset.cons_swap _ _ 0
  · rw [add_comm r s] at roots
    rcases two_matched hc hd roots h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Multiset.cons_swap _ _ 0
    · rfl

end D7.RowRec
end

-- Original module D7.StateDirection
/-!
# A prime factor at a primitive direction

Write the difference of a univariate polynomial as P(ZT)-P(T),
viewed as a polynomial in T over ℚ[Z]. Its leading coefficient
is lc(P)(Z^d-1). A prime factor whose leading coefficient vanishes
at a primitive d-th root cannot divide any such nonzero difference
of smaller degree. This replaces the formal-root argument by
factorization in ℚ[Z][T].
-/

noncomputable section
namespace D7.State
open Polynomial

abbrev Uni := Polynomial ℚ
abbrev Bi := Polynomial Uni
abbrev Closure := AlgebraicClosure ℚ

def delta (p : Uni) : Bi := (p.map C).comp (C X * X) - p.map C
def direction (ζ : Closure) : Uni →+* Closure := eval₂RingHom (algebraMap ℚ _) ζ

lemma delta_sub (p q : Uni) : delta (p-q) = delta p - delta q := by
  unfold delta
  rw [Polynomial.map_sub,sub_comp]
  ring

lemma delta_ignore (p : Uni) (c : ℚ) : delta (p-C c) = delta p := by
  rw [delta_sub]
  simp [delta]

lemma delta_top {p : Uni} (hp : 0 < p.natDegree) :
    (delta p).leadingCoeff = C p.leadingCoeff * (X ^ p.natDegree - 1) := by
  have h : ((p.map C).comp (C X*X) : Bi).natDegree = p.natDegree := by
    rw [natDegree_comp,natDegree_C_mul_X _ X_ne_zero,natDegree_map,mul_one]
  have h₁ := ne_zero_of_natDegree_gt (hp.trans_eq h.symm)
  have h₂ : (p.map C : Bi) ≠ 0 :=
    ne_zero_of_natDegree_gt (hp.trans_eq (natDegree_map _).symm)
  have hd : ((p.map C).comp (C X*X) : Bi).degree = (p.map C : Bi).degree := by
    rw [degree_eq_natDegree h₁,degree_eq_natDegree h₂,h,natDegree_map]
  have hn : (X^p.natDegree : Uni) ≠ 1 := by
    intro e
    have ev := congrArg (eval 0) e
    simp [hp.ne'] at ev
  have hc : (C p.leadingCoeff : Uni) ≠ 0 :=
    C_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  have he : ((p.map C).comp (C X*X) : Bi).leadingCoeff =
      C p.leadingCoeff * X^p.natDegree := by
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ X_ne_zero]; exact one_ne_zero),
      leadingCoeff_map,leadingCoeff_C_mul_X,natDegree_map]
  have hx : ((p.map C).comp (C X*X) : Bi).leadingCoeff ≠ (p.map C : Bi).leadingCoeff := by
    rw [he,leadingCoeff_map]
    intro e
    exact hn (mul_left_cancel₀ hc (e.trans (mul_one _).symm))
  rw [delta,leadingCoeff_sub_of_degree_eq hd hx,he,leadingCoeff_map,mul_sub,mul_one]

lemma delta_nonzero {p : Uni} (hp : 0 < p.natDegree) : delta p ≠ 0 := by
  rw [←leadingCoeff_ne_zero,delta_top hp]
  refine mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))) ?_
  intro e
  have ev := congrArg (eval 0) e
  simp [hp.ne'] at ev

lemma direction_iff {p : Uni} (hp : 0 < p.natDegree) (ζ : Closure) :
    direction ζ (delta p).leadingCoeff = 0 ↔ ζ ^ p.natDegree = 1 := by
  have hc : algebraMap ℚ Closure p.leadingCoeff ≠ 0 :=
    (D7.HomRules.map_ne_zero (algebraMap ℚ Closure)).mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  have e : direction ζ X = ζ := eval₂_X _ _
  have c : direction ζ (C p.leadingCoeff) = algebraMap ℚ Closure p.leadingCoeff :=
    eval₂_C _ _
  rw [delta_top hp,map_mul,c,mul_eq_zero,or_iff_right hc,map_sub,map_pow,e,map_one,sub_eq_zero]

lemma prime_at {r : Bi} (ζ : Closure) (hr : r ≠ 0) (h : direction ζ r.leadingCoeff = 0) :
    ∃ f : Bi, Prime f ∧ f ∣ r ∧ direction ζ f.leadingCoeff = 0 := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hr rfl).elim
  | h₂ a ha =>
    obtain ⟨u,hu,rfl⟩ := Polynomial.isUnit_iff.mp ha
    rw [leadingCoeff_C] at h
    exact ((hu.map (direction ζ)).ne_zero h).elim
  | h₃ a f ha hf ih =>
    rw [leadingCoeff_mul,map_mul,mul_eq_zero] at h
    rcases h with hx|hx
    · exact ⟨f,hf,dvd_mul_right _ _,hx⟩
    obtain ⟨g,hg,hd,he⟩ := ih ha hx
    exact ⟨g,hg,hd.trans (dvd_mul_left _ _),he⟩

lemma direction_dvd {f r : Bi} {ζ : Closure} (hf : direction ζ f.leadingCoeff = 0)
    (hd : f ∣ r) : direction ζ r.leadingCoeff = 0 := by
  obtain ⟨a,rfl⟩ := hd
  rw [leadingCoeff_mul,map_mul,hf,zero_mul]

lemma prime_direction {p : Uni} (hp : 0 < p.natDegree) :
    ∃ (ζ : Closure) (f : Bi), IsPrimitiveRoot ζ p.natDegree ∧
      Prime f ∧ f ∣ delta p ∧ direction ζ f.leadingCoeff = 0 := by
  let : NeZero p.natDegree := ⟨hp.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure p.natDegree
  obtain ⟨f,hf,hd,he⟩ := prime_at ζ (delta_nonzero hp) ((direction_iff hp ζ).mpr hζ.pow_eq_one)
  exact ⟨ζ,f,hζ,hf,hd,he⟩

end D7.State
end

-- Original module D7.StateDifferences
/-!
# Recovering the monic differences, with repetitions

The prime selected at a maximal degree divides one factor on the
other side. Subtracting the two polynomials makes the degree drop.
The same prime rules out any nonconstant remainder.
-/

noncomputable section
namespace D7.State
open Polynomial

def centered (p : Uni) : Prop := p.Monic ∧ p.coeff 0 = 0 ∧ 0 < p.natDegree

def differences (s : Multiset Uni) : Bi := (s.map delta).prod

lemma prime_hits {f : Bi} (hf : Prime f) {s : Multiset Uni} (h : f ∣ differences s) :
    ∃ p ∈ s, f ∣ delta p := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [differences,Multiset.map_zero,Multiset.prod_zero] at h
    exact (hf.not_dvd_one h).elim
  | cons p s ih =>
    rw [differences,Multiset.map_cons,Multiset.prod_cons,←differences] at h
    rcases hf.dvd_or_dvd h with hp|hs
    · exact ⟨p,Multiset.mem_cons_self _ _,hp⟩
    obtain ⟨q,hq,hd⟩ := ih hs
    exact ⟨q,Multiset.mem_cons_of_mem hq,hd⟩

lemma same_direction {p q : Uni} (hp : centered p) (hq : centered q)
    (hle : q.natDegree ≤ p.natDegree) {ζ : Closure} (hζ : IsPrimitiveRoot ζ p.natDegree)
    {f : Bi} (hf : direction ζ f.leadingCoeff = 0) (hd : f ∣ delta p)
    (he : f ∣ delta q) : p = q := by
  have same : q.natDegree = p.natDegree := hle.eq_or_lt.resolve_right fun hlt =>
    hζ.pow_ne_one_of_pos_of_lt hq.2.2.ne' hlt
      ((direction_iff hq.2.2 ζ).mp (direction_dvd hf he))
  by_contra hn
  have hne := sub_ne_zero.mpr hn
  have hdeg : p.degree = q.degree := by
    rw [degree_eq_natDegree hp.1.ne_zero,degree_eq_natDegree hq.1.ne_zero,same]
  have hl : (p-q).natDegree < p.natDegree :=
    natDegree_lt_natDegree hne (degree_sub_lt_left hdeg hp.1.ne_zero
      (hp.1.leadingCoeff.trans hq.1.leadingCoeff.symm))
  have hpos : 0 < (p-q).natDegree := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := eq_C_of_natDegree_eq_zero hz
    rw [coeff_sub,hp.2.1,hq.2.1,sub_self,map_zero] at hh
    exact hne hh
  have ht : f ∣ delta (p-q) := by rw [delta_sub]; exact dvd_sub hd he
  exact hζ.pow_ne_one_of_pos_of_lt hpos.ne' hl
    ((direction_iff hpos ζ).mp (direction_dvd hf ht))

lemma match_max {s t : Multiset Uni} (hs : ∀ p ∈ s, centered p) (ht : ∀ q ∈ t, centered q)
    (h : Associated (differences s) (differences t))
    {p : Uni} (hp : p ∈ s) (hle : ∀ q ∈ t, q.natDegree ≤ p.natDegree) : p ∈ t := by
  obtain ⟨ζ,f,hζ,hf,hd,he⟩ := prime_direction (hs p hp).2.2
  have hh : f ∣ differences s :=
    hd.trans (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  obtain ⟨q,hq,hd'⟩ := prime_hits hf (h.dvd_iff_dvd_right.mp hh)
  rw [same_direction (hs p hp) (ht q hq) (hle q hq) hζ he hd hd']
  exact hq

theorem differences_determine {s t : Multiset Uni}
    (hs : ∀ p ∈ s, centered p) (ht : ∀ q ∈ t, centered q)
    (h : Associated (differences s) (differences t)) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t = 0
    · have hc := congrArg Multiset.card hn
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨p,hp,hle⟩ := Multiset.exists_max_image Polynomial.natDegree hn
    have both : p ∈ s ∧ p ∈ t := by
      rcases Multiset.mem_add.mp hp with hp|hp
      · exact ⟨hp,match_max hs ht h hp (fun q hq => hle q (Multiset.mem_add.mpr (.inr hq)))⟩
      exact ⟨match_max ht hs h.symm hp (fun q hq => hle q (Multiset.mem_add.mpr (.inl hq))),hp⟩
    have hne := delta_nonzero (hs p both.1).2.2
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem both.2
    simp only [differences,Multiset.map_cons,Multiset.prod_cons] at h
    exact congrArg (p ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi))
      (h.of_mul_left (Associated.refl _) hne))

lemma N_centered {c : RowRec.Row} (hc : 0 < c.card) : centered (RowRec.N c) := by
  have h : 0 < (RowRec.monicRow c).natDegree := by rw [RowRec.monicRow_degree]; exact hc
  refine ⟨(RowRec.monicRow_monic c).sub_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp h)),?_,?_⟩
  · simp [RowRec.N]
  rw [RowRec.N,natDegree_sub_C]
  exact h

theorem rows_of_differences {s t : Multiset RowRec.Row}
    (hs : ∀ p ∈ s, 0 < p.card) (ht : ∀ q ∈ t, 0 < q.card)
    (h : Associated (differences (s.map RowRec.N)) (differences (t.map RowRec.N))) :
    s.map RowRec.N = t.map RowRec.N := by
  refine differences_determine ?_ ?_ h
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
    exact N_centered (hs c hc)
  intro p hp
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  exact N_centered (ht c hc)

end D7.State
end

-- Original module D7.RowRecNewton
/-!
# First changing elementary coefficient

We truncate the logarithmic derivative by finite geometric identities.
No analytic expansion or choice of a logarithm is involved. Multiplication
by k is kept in the statements, which fixes the sign and normalization.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def moment (L : Multiset ℚ) (k : ℕ) : ℚ := (L.map fun a => a^k).sum

def elementary (L : Multiset ℚ) : Poly := (L.map fun a => 1+C a*X).prod

def logarithmic (L : Multiset ℚ) (n : ℕ) : Poly :=
  ∑ i ∈ Finset.range n, C ((-1)^i * moment L (i+1)) * X^i

lemma moment_cons (a : ℚ) (L : Multiset ℚ) (j : ℕ) :
    moment (a ::ₘ L) j = a^j + moment L j := by simp [moment]

lemma elementary_cons (a : ℚ) (L : Multiset ℚ) :
    elementary (a ::ₘ L) = (1+C a*X)*elementary L := by simp [elementary]

lemma elementary_zero (L : Multiset ℚ) : (elementary L).coeff 0 = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary]
  | cons a L ih =>
    rw [elementary_cons,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,ih]
    simp

lemma elementary_bound (L : Multiset ℚ) : (elementary L).natDegree ≤ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary]
  | cons a L ih =>
    rw [elementary_cons,Multiset.card_cons]
    have h : (1+C a*X).natDegree ≤ 1 := by compute_degree!
    exact natDegree_mul_le.trans (by omega)

lemma log_cons (a : ℚ) (L : Multiset ℚ) (n : ℕ) :
    logarithmic (a ::ₘ L) n = logarithmic {a} n + logarithmic L n := by
  unfold logarithmic
  simp [moment,mul_add,add_mul,Finset.sum_add_distrib]

lemma log_single (a : ℚ) (n : ℕ) :
    (1+C a*X)*logarithmic {a} n = C a - X^n*C ((-1)^n*a^(n+1)) := by
  induction n with
  | zero => simp [logarithmic]
  | succ n ih =>
    rw [logarithmic,Finset.sum_range_succ,←logarithmic,mul_add,ih]
    simp [moment,pow_succ]
    ring

lemma log_derivative (L : Multiset ℚ) (n : ℕ) :
    X^n ∣ derivative (elementary L) - elementary L * logarithmic L n := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary,logarithmic,moment]
  | cons a L ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨(1+C a*X)*P + C ((-1)^n*a^(n+1))*elementary L,?_⟩
    rw [elementary_cons,derivative_mul,log_cons]
    simp only [map_add,derivative_one,derivative_C,derivative_mul,derivative_X,zero_mul,
      mul_one,zero_add]
    linear_combination (1+C a*X)*hP - elementary L * log_single a n

lemma newton (L : Multiset ℚ) (n : ℕ) :
    (elementary L).coeff (n+1) * ((n:ℚ)+1) =
      ∑ i ∈ Finset.range (n+1), (-1:ℚ)^i * moment L (i+1) * (elementary L).coeff (n-i) := by
  have h := X_pow_dvd_iff.mp (log_derivative L (n+1)) n (by omega)
  rw [coeff_sub,sub_eq_zero,coeff_derivative,logarithmic,mul_comm (elementary L),Finset.sum_mul,
    finsetSum_coeff] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

lemma newton_low {L M : Multiset ℚ} {k : ℕ}
    (low : ∀ j, 0<j → j<k → moment L j = moment M j) :
    ∀ i, i<k → (elementary L).coeff i = (elementary M).coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => rw [elementary_zero,elementary_zero]
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℚ)+1≠0 by positivity)
      rw [newton,newton]
      apply Finset.sum_congr rfl
      intro j hj
      have lt := Finset.mem_range.mp hj
      rw [low (j+1) (by omega) (by omega),ih (n-j) (by omega) (by omega)]

theorem newton_first {L M : Multiset ℚ} {k : ℕ} (hk : 0<k)
    (low : ∀ j, 0<j → j<k → moment L j = moment M j) :
    (k:ℚ)*((elementary L).coeff k - (elementary M).coeff k) =
      (-1:ℚ)^(k-1) * (moment L k - moment M k) := by
  obtain _|n := k
  · omega
  rw [mul_sub,mul_comm (↑(n+1):ℚ),mul_comm (↑(n+1):ℚ),Nat.cast_succ,newton,newton,
    ←Finset.sum_sub_distrib,Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (s:=Finset.range n)]
  · rw [Nat.sub_self,elementary_zero,elementary_zero,Nat.add_sub_cancel]
    ring
  · intro i hi
    have lt := Finset.mem_range.mp hi
    rw [low (i+1) (by omega) (by omega),newton_low low (n-i) (by omega),sub_self]

lemma eval_elementary (L : Multiset ℚ) {x : ℚ} (hx : x≠0) :
    eval x (product L) = x^L.card * eval x⁻¹ (elementary L) := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary,product]
  | cons a L ih =>
    rw [product_cons,elementary_cons,Multiset.card_cons,pow_succ,eval_mul,eval_add,
      eval_X,eval_C,ih,eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X]
    field_simp

theorem moments_determine {L M : Multiset ℚ} (card : L.card=M.card)
    (low : ∀ j, 0<j → j≤L.card → moment L j = moment M j) : L=M := by
  have e : elementary L = elementary M := by
    ext i
    by_cases hi : i≤L.card
    · exact newton_low (k:=L.card+1) (fun j hj hl => low j hj (by omega)) i (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt ((elementary_bound L).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((elementary_bound M).trans_lt (by omega))]
  apply product_injective
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
  intro x hx
  change x≠0 at hx
  change eval x (product L) = eval x (product M)
  rw [eval_elementary L hx,eval_elementary M hx,e,card]

end D7.RowRec
end

-- Original module D7.RowRecJet
/-!
# Coefficient extraction through the rising-product operators

The inner variable is t, the outer variable is v. We set x_i=1+t z_i
and express both operators in v=u+1. At the first order where the input
changes, every nonconstant term of the change of basis is too late.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

abbrev Bi := Poly[X]

def jet (k : ℕ) (P : Bi) : Poly :=
  P.sum fun n a => C (a.coeff k) * X^n

lemma jet_coeff (k : ℕ) (P : Bi) (n : ℕ) :
    (jet k P).coeff n = (P.coeff n).coeff k := by
  rw [jet,coeff_sum,sum_def,Finset.sum_eq_single n]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow,ite_eq_right hi.symm]
  · intro hn
    rw [notMem_support_iff.mp hn,coeff_zero,map_zero,zero_mul,coeff_zero]

lemma jet_sub (k : ℕ) (P Q : Bi) : jet k (P-Q) = jet k P - jet k Q := by
  ext n
  rw [jet_coeff,coeff_sub,coeff_sub,coeff_sub,jet_coeff,jet_coeff]

lemma jet_div (k : ℕ) (P : Bi) : jet k P.divX = (jet k P).divX := by
  ext n
  rw [jet_coeff,coeff_divX,coeff_divX,jet_coeff]

lemma jet_eval (k : ℕ) (P : Bi) (v : ℚ) :
    eval v (jet k P) = (eval (C v) P).coeff k := by
  rw [jet,sum_def,eval_finsetSum,eval_eq_sum (x:=C v),coeff_sum,sum_def]
  simp only [eval_mul,eval_C,eval_pow,eval_X,←map_pow,coeff_mul_C]

lemma jet_low {k : ℕ} {P : Bi} (low : ∀ j, j<k → jet j P = 0) (n : ℕ) :
    X^k ∣ P.coeff n := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [←jet_coeff,low j hj,coeff_zero]

lemma first_factor {a : Poly} {k : ℕ} (ha : X^k ∣ a) (b : Poly) :
    (a*b).coeff k = a.coeff k * eval 0 b := by
  obtain ⟨q,rfl⟩ := ha
  rw [mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,coeff_zero_eq_eval_zero]

def displacement (z : ℕ → ℚ) (i : ℕ) : Poly := C (z i)*X
def direction (z : ℕ → ℚ) (i : ℕ) : Poly := 1+displacement z i

lemma displacement_zero (z : ℕ → ℚ) (h n : ℕ) (v : ℚ) :
    eval 0 (eval (C v) (rising (displacement z) h n)) = v^n := by
  rw [eval_rising,eval_prod]
  simp [displacement,eval_mul]

theorem first_transform (z : ℕ → ℚ) (h k : ℕ) (P : Bi)
    (low : ∀ j, j<k → jet j P=0) :
    jet k (transform (displacement z) h P) = jet k P := by
  apply Polynomial.funext
  intro v
  rw [jet_eval,transform_apply,eval_sum,coeff_sum,jet,sum_def,sum_def,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul,eval_C,first_factor (jet_low low n),displacement_zero,eval_mul,eval_C,
    eval_pow,eval_X]

lemma translate_transform (z : ℕ → ℚ) (h : ℕ) (P : Bi) :
    (transform (direction z) h P).comp (X-1) = transform (displacement z) h P := by
  rw [transform_apply,transform_apply,sum_def,sum_def,sum_comp]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comp,C_comp,rising,rising,prod_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [add_comp,X_comp,C_comp,direction,map_add,map_one]
  ring

def delta (z : ℕ → ℚ) (A B : Side) : Bi := full (direction z) A - full (direction z) B

lemma div_sub {R : Type*} [CommRing R] (P Q : R[X]) : (P-Q).divX = P.divX - Q.divX := by
  ext n
  simp only [coeff_divX,coeff_sub]

theorem first_F (z : ℕ → ℚ) (h k : ℕ) (A B : Side)
    (low : ∀ j, j<k → jet j (delta z A B)=0) :
    jet k ((F h (direction z) A - F h (direction z) B).comp (X-1)) =
      jet k (delta z A B) := by
  rw [F,F,←map_sub,translate_transform]
  exact first_transform z h k _ low

theorem first_G (z : ℕ → ℚ) (k : ℕ) (A B : Side)
    (low : ∀ j, j<k → jet j (delta z A B)=0) :
    jet k ((G (direction z) A - G (direction z) B).comp (X-1)) =
      (jet k (delta z A B)).divX := by
  rw [G,G,←map_sub,←div_sub,translate_transform,←jet_div]
  apply first_transform
  intro j hj
  rw [jet_div,←delta,low j hj]
  simp

end D7.RowRec
end

-- Original module D7.RowRecGroups
/-!
# Grouped moments at a regular test point

The size multiset contains one copy for every row. Only the denominator
of each individual summand is required to be nonzero when evaluating.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def profile (A : Side) : Multiset ℕ := A.map Multiset.card

def group (A : Side) (p : ℕ) : Side := A.filter (fun c => p=c.card)

def values (z : ℕ → ℚ) (A : Side) (p : ℕ) := (group A p).map (form z)

def change (z : ℕ → ℚ) (A B : Side) (k p : ℕ) :=
  moment (values z A p) k - moment (values z B p) k

def earlier (z : ℕ → ℚ) (A B : Side) (k : ℕ) : Prop :=
  ∀ j, 0<j → j<k → ∀ p, change z A B j p=0

def scaled (z : ℕ → ℚ) (A : Side) (v : ℚ) : Multiset ℚ :=
  A.map fun c => form z c / (v+c.card)

def base (L : Multiset ℕ) : Poly := product (L.map Nat.cast)

def regular (L : Multiset ℕ) (v : ℚ) : Prop := ∀ p ∈ L, v+(p:ℚ)≠0

lemma regular_ext (L : Multiset ℕ) {P Q : Poly}
    (eq : ∀ v, regular L v → eval v P = eval v Q) : P=Q := by
  apply eq_of_infinite_eval_eq
  apply ((L.toFinset.finite_toSet.image (fun p : ℕ => -(p:ℚ))).infinite_compl).mono
  intro v hv
  apply eq
  intro p hp he
  exact hv ⟨p,Multiset.mem_toFinset.mpr hp,(eq_neg_of_add_eq_zero_left he).symm⟩

lemma profile_cons (c : Row) (A : Side) :
    profile (c ::ₘ A) = c.card ::ₘ profile A := by simp [profile]

lemma group_card (A : Side) (p : ℕ) : (group A p).card = (profile A).count p :=
  (Multiset.count_map _ _ _).symm

lemma values_card (z : ℕ → ℚ) (A : Side) (p : ℕ) :
    (values z A p).card = (profile A).count p := by
  rw [values,Multiset.card_map,group_card]

lemma short_change {z : ℕ → ℚ} {A B : Side} {k p : ℕ}
    (same : profile A=profile B) (low : earlier z A B k)
    (lt : (profile A).count p < k) : change z A B k p = 0 := by
  have eq : values z A p = values z B p := by
    apply moments_determine
    · rw [values_card,values_card,same]
    · intro j hj hle
      rw [values_card] at hle
      exact sub_eq_zero.mp (low j hj (hle.trans_lt lt) p)
  rw [change,eq,sub_self]

lemma form_direction (z : ℕ → ℚ) (c : Row) :
    form (direction z) c = C (c.card:ℚ)+C (form z c)*X := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons,
      show form z (i ::ₘ c) = z i + form z c by simp [form]]
    simp [direction,displacement]
    ring

lemma base_cons (p : ℕ) (L : Multiset ℕ) : base (p ::ₘ L) = (X+C (p:ℚ))*base L := by
  rw [base,Multiset.map_cons,product_cons]; rfl

lemma scaled_cons (z : ℕ → ℚ) (A : Side) (c : Row) (v : ℚ) :
    scaled z (c ::ₘ A) v = (form z c / (v+c.card)) ::ₘ scaled z A v := by
  simp [scaled]

lemma eval_direction (z : ℕ → ℚ) (A : Side) (v : ℚ) (hv : regular (profile A) v) :
    eval (C v) (full (direction z) A) =
      C (eval v (base (profile A))) * elementary (scaled z A v) := by
  induction A using Multiset.induction_on with
  | empty => simp [full,product,base,profile,scaled,elementary]
  | cons c A ih =>
    rw [profile_cons] at hv
    have hn := hv c.card (Multiset.mem_cons.mpr (Or.inl rfl))
    have factor : C v + form (direction z) c =
        C (v+c.card)*(1+C (form z c/(v+c.card))*X) := by
      rw [form_direction,mul_add,mul_one,←mul_assoc,←map_mul,mul_div_cancel₀ _ hn,map_add]
      ring
    rw [full,Multiset.map_cons,product_cons,←full,eval_mul,eval_add,eval_X,eval_C,
      factor,ih (fun p hp => hv p (Multiset.mem_cons.mpr (Or.inr hp))),
      profile_cons,base_cons,eval_mul,eval_add,eval_X,
      eval_C,map_mul,scaled_cons,elementary_cons]
    ring

lemma eval_jet (z : ℕ → ℚ) (A : Side) (v : ℚ) (hv : regular (profile A) v) (k : ℕ) :
    eval v (jet k (full (direction z) A)) =
      eval v (base (profile A)) * (elementary (scaled z A v)).coeff k := by
  rw [jet_eval,eval_direction z A v hv,coeff_C_mul]

lemma moment_group_cons (z : ℕ → ℚ) (A : Side) (c : Row) (p k : ℕ) :
    moment (values z (c ::ₘ A) p) k =
      (if p=c.card then (form z c)^k else 0) + moment (values z A p) k := by
  by_cases he : p=c.card
  · rw [ite_eq_left he,values,group,Multiset.filter_cons_of_pos (p:=fun c : Row => p=c.card) (a:=c) _ he,Multiset.map_cons,
      moment_cons]
    rfl
  · rw [ite_eq_right he,zero_add,values,group,Multiset.filter_cons_of_neg (p:=fun c : Row => p=c.card) (a:=c) _ he]
    rfl

lemma scaled_moment (z : ℕ → ℚ) (A : Side) (v : ℚ) (k : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ profile A, p ∈ S) :
    moment (scaled z A v) k =
      ∑ p ∈ S, moment (values z A p) k / (v+p)^k := by
  induction A using Multiset.induction_on with
  | empty => simp [scaled,moment,values,group]
  | cons c A ih =>
    rw [profile_cons] at hs
    have hc := hs c.card (Multiset.mem_cons.mpr (Or.inl rfl))
    rw [scaled,Multiset.map_cons,←scaled,moment_cons,div_pow,
      ih (fun p hp => hs p (Multiset.mem_cons.mpr (Or.inr hp)))]
    simp only [moment_group_cons,add_div,Finset.sum_add_distrib,ite_div,zero_div]
    rw [Finset.sum_ite_eq',ite_eq_left hc]

def fractions (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (v : ℚ) :=
  ∑ p ∈ L.toFinset, f p / (v+p)^k

lemma scaled_change {A B : Side} (same : profile A=profile B)
    (z : ℕ → ℚ) (k : ℕ) (v : ℚ) :
    moment (scaled z A v) k - moment (scaled z B v) k =
      fractions (profile A) k (change z A B k) v := by
  rw [scaled_moment z A v k (profile A).toFinset (fun _ => Multiset.mem_toFinset.mpr),
    scaled_moment z B v k (profile A).toFinset
      (fun _ h => Multiset.mem_toFinset.mpr (same.symm ▸ h)),←Finset.sum_sub_distrib]
  simp only [fractions,change,sub_div]

lemma scaled_earlier {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (low : earlier z A B k) (v : ℚ) :
    ∀ j, 0<j → j<k → moment (scaled z A v) j = moment (scaled z B v) j := by
  intro j hj lt
  rw [←sub_eq_zero,scaled_change same, fractions]
  exact Finset.sum_eq_zero (fun p _ => by rw [low j hj lt p,zero_div])

theorem jet_earlier {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (low : earlier z A B k) :
    ∀ i, i<k → jet i (delta z A B) = 0 := by
  intro i hi
  apply regular_ext (profile A)
  intro v hv
  have hv' : regular (profile B) v := same ▸ hv
  rw [delta,jet_sub,eval_sub,eval_jet z A v hv,eval_jet z B v hv',
    newton_low (scaled_earlier same low v) i hi,same,sub_self,eval_zero]

theorem first_column_at {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k)
    (v : ℚ) (hv : regular (profile A) v) :
    (k:ℚ) * eval v (jet k (delta z A B)) =
      (-1:ℚ)^(k-1)*eval v (base (profile A))*fractions (profile A) k (change z A B k) v := by
  have hv' : regular (profile B) v := same ▸ hv
  rw [delta,jet_sub,eval_sub,eval_jet z A v hv,eval_jet z B v hv',←same,←scaled_change same]
  linear_combination eval v (base (profile A)) * newton_first hk (scaled_earlier same low v)

end D7.RowRec
end
