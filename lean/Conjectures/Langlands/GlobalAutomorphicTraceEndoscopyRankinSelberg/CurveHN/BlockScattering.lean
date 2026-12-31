
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.CurveHN.PolynomialOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-! Spherical scattering along a polynomial path. We keep numerator and denominator
separate until after pulling back and taking the entire product over positive block pairs. -/

noncomputable section
namespace LFInfra.CurveHN

open Polynomial Filter Topology

structure Blocks (k : ℕ) where
  two : 2 ≤ k
  size : Fin k → ℕ
  positive : ∀ a, 0 < size a

variable {k : ℕ}

abbrev PairIndex (k : ℕ) := Fin k × Fin k

def pairs (k : ℕ) : Finset (PairIndex k) :=
  Finset.univ.filter (fun i => i.1 < i.2)

namespace Blocks

variable (B : Blocks k)

def weight (i : PairIndex k) : ℕ := B.size i.1 * B.size i.2

theorem weight_pos (i : PairIndex k) : 0 < B.weight i :=
  Nat.mul_pos (B.positive _) (B.positive _)

def cross : ℕ := ∑ i ∈ pairs k, B.weight i

theorem cross_pos : 0 < B.cross := by
  have := B.two
  refine Finset.sum_pos (fun i _ => B.weight_pos i)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact Nat.zero_lt_one

def pull (t : PairIndex k → ℂ[X]) (p : ℂ[X]) : ℂ[X] :=
  ∏ i ∈ pairs k, (p.comp (t i)) ^ B.weight i

theorem pull_order (t : PairIndex k → ℂ[X]) (p : ℂ[X]) (x : ℂ) :
    ord (B.pull t p) x = ∑ i ∈ pairs k, B.weight i * ord (p.comp (t i)) x := by
  unfold pull
  induction pairs k using Finset.induction_on with
  | empty => simp [ord_unit (p := 1) (x := x) (by simp)]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ord_mul, ord_pow, ih]

theorem pull_ne_iff (t : PairIndex k → ℂ[X]) {p : ℂ[X]} (hp : p ≠ 0) :
    B.pull t p ≠ 0 ↔ ∀ i ∈ pairs k, ∀ a : ℂ, t i = C a → p.eval a ≠ 0 := by
  rw [pull, Finset.prod_ne_zero_iff]
  constructor
  · intro h i hi a ha
    have hv := (pow_ne_zero_iff (B.weight_pos i).ne').mp (h i hi)
    simpa [ha, comp_C] using hv
  · intro h i hi
    apply pow_ne_zero
    intro hz
    obtain ⟨hv, hc⟩ := (comp_eq_zero_iff.mp hz).resolve_left hp
    exact h i hi _ hc hv

end Blocks

/-- Arbitrary nonzero polynomial. The curve symmetry is a separate condition. -/
structure Picard where
  q : ℂ
  g : ℕ
  P : ℂ[X]
  nq : q ≠ 0
  np : P ≠ 0

namespace Picard

variable (S : Picard)

def FE : Prop :=
  ∀ t : ℂ, t ≠ 0 → S.P.eval t = (S.q * t ^ 2) ^ S.g * S.P.eval (1 / (S.q * t))

def N : ℂ[X] := (C S.q - X) * S.P

def D : ℂ[X] := (1 - C S.q * X) * C (S.q ^ S.g) * S.P.comp (C S.q⁻¹ * X)

theorem N_ne : S.N ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (X_ne_C S.q).symm) S.np

theorem D_ne : S.D ≠ 0 := by
  have hu : 1 - C S.q * X ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp at this
  refine mul_ne_zero (mul_ne_zero hu (C_ne_zero.mpr (pow_ne_zero _ S.nq))) ?_
  intro h
  obtain ⟨_, hc⟩ := (comp_eq_zero_iff.mp h).resolve_left S.np
  have := congrArg natDegree hc
  simp [natDegree_C_mul_X _ (inv_ne_zero S.nq)] at this

def factor (t : ℂ) : ℂ := S.N.eval t / S.D.eval t

theorem eval_N (t : ℂ) : S.N.eval t = (S.q - t) * S.P.eval t := by simp [N]

theorem eval_D (t : ℂ) :
    S.D.eval t = (1 - S.q * t) * S.q ^ S.g * S.P.eval (t / S.q) := by
  simp only [D, eval_mul, eval_sub, eval_one, eval_comp, eval_C, eval_X, div_eq_mul_inv]
  rw [mul_comm S.q⁻¹ t]

theorem factor_formula (t : ℂ) :
    S.factor t = (S.q - t) * S.P.eval t / ((1 - S.q * t) * S.q ^ S.g * S.P.eval (t / S.q)) := by
  rw [factor, eval_N, eval_D]

/-- Evaluate the spherical scalar at a tuple of cross-block parameters. -/
def scalar (B : Blocks k) (v : PairIndex k → ℂ) : ℂ :=
  ∏ i ∈ pairs k, S.factor (v i) ^ B.weight i

def scattering (B : Blocks k) (t : PairIndex k → ℂ[X]) : Fraction :=
  ⟨B.pull t S.N, B.pull t S.D⟩

variable (B : Blocks k) (t : PairIndex k → ℂ[X])

theorem product_formula (z : ℂ) :
    (S.scattering B t).value z = S.scalar B (fun i => (t i).eval z) := by
  simp only [scattering, Fraction.value, Blocks.pull, eval_prod, eval_pow, eval_comp,
    scalar, factor, div_pow, Finset.prod_div_distrib]

theorem path_order (x : ℂ) :
    meromorphicOrderAt (S.scattering B t).value x =
      (∑ i ∈ pairs k, B.weight i * ord (S.N.comp (t i)) x) -
      (∑ i ∈ pairs k, B.weight i * ord (S.D.comp (t i)) x) := by
  rw [Fraction.value_order, scattering, B.pull_order, B.pull_order]

theorem valid_iff :
    (S.scattering B t).den ≠ 0 ↔
      ∀ i ∈ pairs k, ∀ a : ℂ, t i = C a → S.D.eval a ≠ 0 :=
  B.pull_ne_iff t S.D_ne

theorem nonconstant_valid (ht : ∀ i ∈ pairs k, 0 < (t i).natDegree) :
    (S.scattering B t).num ≠ 0 ∧ (S.scattering B t).den ≠ 0 := by
  have aux : ∀ i ∈ pairs k, ∀ a : ℂ, t i ≠ C a := by
    intro i hi a ha
    have := ht i hi
    simp [ha] at this
  exact ⟨(B.pull_ne_iff t S.N_ne).mpr fun i hi a h => (aux i hi a h).elim,
    (S.valid_iff B t).mpr fun i hi a h => (aux i hi a h).elim⟩

theorem pole_set (hd : (S.scattering B t).den ≠ 0) :
    (S.scattering B t).poles =
      {z | ord (B.pull t S.N) z < ord (B.pull t S.D) z} ∧
      (S.scattering B t).poles.Finite :=
  ⟨Set.ext ((S.scattering B t).pole_iff hd), (S.scattering B t).poles_finite hd⟩

theorem regularized_iff (hd : (S.scattering B t).den ≠ 0) (z : ℂ) :
    (S.scattering B t).regularized z ≠ 0 ↔ ord (B.pull t S.N) z = ord (B.pull t S.D) z :=
  (S.scattering B t).invertible_iff hd z

/-- The two reflected polynomials have the same nonzero scaling factor. The proof
does not divide by a Picard value, which may vanish at the point under study. -/
theorem factor_reflection (h : S.FE) {a : ℂ} (ha : a ≠ 0) :
    S.factor a⁻¹ = (S.factor a)⁻¹ := by
  have hq := S.nq
  let s := -a⁻¹ * (a⁻¹ ^ 2) ^ S.g
  have hs : s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha))
    (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero ha)))
  have h₁ := h a⁻¹ (inv_ne_zero ha)
  rw [show 1 / (S.q * a⁻¹) = a / S.q by field_simp, mul_pow] at h₁
  have h₂ := h (a⁻¹ / S.q) (div_ne_zero (inv_ne_zero ha) hq)
  rw [show 1 / (S.q * (a⁻¹ / S.q)) = a by field_simp,
    show S.q * (a⁻¹ / S.q) ^ 2 = a⁻¹ ^ 2 / S.q by field_simp, div_pow] at h₂
  have hn : S.N.eval a⁻¹ = s * S.D.eval a := by
    rw [eval_N, eval_D, h₁]
    unfold s
    field_simp
    ring
  have hd : S.D.eval a⁻¹ = s * S.N.eval a := by
    rw [eval_D, eval_N, h₂]
    unfold s
    field_simp
    ring
  rw [factor, factor, hn, hd, mul_div_mul_left _ _ hs, inv_div]

def reflected (z : ℂ) : ℂ := S.scalar B (fun i => ((t i).eval z)⁻¹)

theorem reflected_germ (h : S.FE) (ht : ∀ i ∈ pairs k, t i ≠ 0) (x : ℂ) :
    S.reflected B t =ᶠ[𝓝[≠] x] (S.scattering B t).value⁻¹ := by
  have he : ∀ᶠ z in 𝓝[≠] x, ∀ i ∈ pairs k, (t i).eval z ≠ 0 :=
    (eventually_all_finset _).mpr fun i hi => eval_eventually_ne (ht i hi) x
  filter_upwards [he] with z hz
  rw [Pi.inv_apply, product_formula, reflected, scalar, scalar, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i hi => by rw [S.factor_reflection h (hz i hi), inv_pow]

theorem reflection (h : S.FE) (ht : ∀ i ∈ pairs k, t i ≠ 0)
    (hn : (S.scattering B t).num ≠ 0) (hd : (S.scattering B t).den ≠ 0) (x : ℂ) :
    (S.scattering B t).value * S.reflected B t =ᶠ[𝓝[≠] x] 1 := by
  filter_upwards [S.reflected_germ B t h ht x, (S.scattering B t).generic_nonzero hn hd x]
    with z hz hv
  rw [Pi.mul_apply, hz, Pi.inv_apply, mul_inv_cancel₀ hv, Pi.one_apply]

theorem order_reversal (h : S.FE) (ht : ∀ i ∈ pairs k, t i ≠ 0) (x : ℂ) :
    MeromorphicAt (S.reflected B t) x ∧
    meromorphicOrderAt (S.reflected B t) x = -meromorphicOrderAt (S.scattering B t).value x := by
  have he := S.reflected_germ B t h ht x
  exact ⟨((S.scattering B t).meromorphic x).inv.congr he.symm,
    (meromorphicOrderAt_congr he).trans meromorphicOrderAt_inv⟩

end Picard
end LFInfra.CurveHN
