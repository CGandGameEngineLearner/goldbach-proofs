import Conjectures.Erdos.P388.Part080
import Conjectures.Erdos.P388.Part088
import Conjectures.Erdos.P388.Part097
import Conjectures.Erdos.P388.Part098
import Conjectures.Erdos.P388.Part105
import Conjectures.Erdos.P388.Part106
import Mathlib.Analysis.Complex.ExponentialBounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.RealizeLift
section FileRealizeLift
section
noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.WittGrid
open Consecutive.Fibre
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {V B : ℝ}

def small (M : ℕ) (z : ZMod M) : ℕ := if z.val = 0 then M else z.val

theorem small_pos (hM : 0 < M) (z : ZMod M) : 0 < small M z := by
  unfold small
  split <;> omega

theorem small_le (hM : 0 < M) (z : ZMod M) : small M z ≤ M := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold small
  split
  · exact le_rfl
  · exact z.val_lt.le

theorem small_cast (hM : 0 < M) (z : ZMod M) : (small M z : ZMod M) = z := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold small
  split
  next hz => rw [ZMod.natCast_self, (ZMod.val_eq_zero z).mp hz]
  next => exact ZMod.natCast_zmod_val z

structure Lift (p : Params) (u a : ℤ) (ℓ s d N L J : ℕ) (B : ℝ) where
  valid : Admissible p
  shift : |u| ≤ (p.k : ℤ)
  prime : ℓ.Prime
  order : 0 < s
  degree : 0 < d
  coprime : ¬ ℓ ∣ p.D
  clearing : p.B₀ = Fibre.clearing d N
  large : ℤ[X]
  lead : ℤ[X]
  rows : Cell L J → ℤ[X]
  large_spec : Representative ℓ (2 * s) d N (4 * p.k + 1) p.x a
    (u - 2 * (p.k : ℤ)) B large
  lead_spec : Representative ℓ (2 * s) d N p.n p.x a (u + 1) B lead
  rows_spec : ∀ i, Representative ℓ (2 * s) d N (i.1.val * p.Bx) p.x a u B (rows i)

theorem exists_lift [Fact ℓ.Prime] {x r t : ℤ} {z : ℤ_[ℓ]}
    (h : LocalData ℓ d N s x a r t z V B)
    (hx : x = p.x) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ))
    (hD : ¬ ℓ ∣ p.D) (hc : p.B₀ = clearing d N) (hk : 4 * p.k + 1 ≤ N)
    (hn : p.n ≤ N) (hL : L * p.Bx ≤ N) (hv : 3 * (p.k : ℝ) + 1 ≤ V) :
    Nonempty (Lift p u a ℓ s d N L J B) := by
  subst x
  have ht : ‖u‖ ≤ (p.k : ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast hu
  obtain ⟨C, hC⟩ := h.representatives _ (u - 2 * (p.k : ℤ)) hk (by
    have he := norm_sub_le u (2 * (p.k : ℤ))
    rw [norm_mul, Int.norm_eq_abs 2, Int.norm_eq_abs (p.k : ℤ), Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)] at he
    norm_num at he
    linarith)
  obtain ⟨T, hT⟩ := h.representatives _ (u + 1) hn (by
    have he := norm_add_le u 1
    rw [norm_one] at he
    linarith)
  have hA (i : Cell L J) := h.representatives (i.1.val * p.Bx) u
    ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.1.isLt)).trans hL) (by linarith)
  choose rows hr using hA
  exact ⟨hp, hu, h.place.normalized.prime, h.place.normalized.order, h.place.degree_pos,
    hD, hc, C, T, rows, hC, hT, hr⟩

namespace Params

open Consecutive.Ratio (P)

variable (p : Params) (M : ℕ)

def yLift := small M (p.y : ZMod M)
def dLift := small M (p.D : ZMod M)
def radixLift := small M (p.θ : ZMod M)
def quotientLift (u : ℤ) (i : Cell L J) := small M (p.entries u (.quo i) : ZMod M)
def scalar := small M ((centerUnit p.k : ZMod M) * (p.D : ZMod M)⁻¹)
def unitLift := p.scalar M * p.dLift M
def sLift := p.scalar M * P (p.yLift M) p.l

theorem unitLift_pos (hM : 0 < M) : 0 < p.unitLift M :=
  Nat.mul_pos (small_pos hM _) (small_pos hM _)

theorem unitLift_le (hM : 0 < M) : p.unitLift M ≤ M ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul (small_le hM _) (small_le hM _)

theorem unitLift_cast (hM : 0 < M) (hD : IsUnit (p.D : ZMod M)) :
    (p.unitLift M : ZMod M) = centerUnit p.k := by
  rw [unitLift, scalar, dLift, Nat.cast_mul, small_cast hM, small_cast hM, mul_assoc,
    ZMod.inv_mul_of_unit _ hD, mul_one]

end Params

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

include h in
theorem modulus_pos : 0 < ℓ ^ (2 * s) := pow_pos h.prime.pos _

include h in
theorem divisor_unit : IsUnit (p.D : ZMod (ℓ ^ (2 * s))) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow h.prime
    (Nat.mul_pos (by decide : 0 < 2) h.order)).mpr h.coprime

def entries (h : Lift p u a ℓ s d N L J B) : Entry L J → ℤ[X]
  | .Y => C (p.yLift (ℓ ^ (2 * s)) : ℤ)
  | .D => C (p.dLift (ℓ ^ (2 * s)) : ℤ)
  | .R => C (p.scalar (ℓ ^ (2 * s)) : ℤ) * h.large
  | .S => C (p.sLift (ℓ ^ (2 * s)) : ℤ)
  | .quo i => C (p.quotientLift (ℓ ^ (2 * s)) u i : ℤ)
  | .rem i =>
      let M := ℓ ^ (2 * s)
      C (↑(p.dLift M ^ p.b * p.radixLift M ^ (i.2.val * p.Bθ)) : ℤ) * h.rows i -
      C (↑(p.yLift M ^ p.m * p.quotientLift M u i) : ℤ) * h.lead

end Lift

end Consecutive.Realize
end
end
end FileRealizeLift

-- Runs.RealizeExact
section FileRealizeExact
section
noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.WittGrid
open Consecutive.Fibre
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N : ℕ} {a u : ℤ} {p : Params} {B : ℝ} {R : Type} [CommRing R]

def specialize (α : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) α

theorem specialize_eq (α : R) (Q : ℤ[X]) : specialize α Q = atRoot Q α := by
  rw [atRoot, eval_map]
  rfl

theorem specialize_nat (α : R) (n : ℕ) : specialize α (C (n : ℤ)) = n := by
  rw [specialize, coe_eval₂RingHom, eval₂_C, map_natCast]

theorem specialize_shift (α : R) (x : ℤ) : specialize α (X + C x) = α + x := by
  rw [specialize, coe_eval₂RingHom, eval₂_add, eval₂_X, eval₂_C]
  rfl

theorem specialize_rep {m : ℕ} {v : ℤ} {Q : ℤ[X]} {α : R}
    (hd : 0 < d) (hQ : Representative ℓ (2*s) d N m p.x a v B Q)
    (hα : atRoot (fibrePolynomial ℤ d a) α = 0) :
    (m.factorial : R) * specialize α Q =
      (normalizingFactor d N m : R) * (ascPochhammer R m).eval (α + (v : R)) := by
  have hn := Polynomial.dvd_modByMonic_sub (numerator d N m v) (fibrePolynomial ℤ d a)
  rw [numerator_modByMonic hd hQ.remainder] at hn
  have he := map_dvd (specialize α) hn
  rw [specialize_eq α (fibrePolynomial ℤ d a), hα, zero_dvd_iff, map_sub, sub_eq_zero,
    map_mul, specialize_nat, numerator, map_mul, specialize_nat] at he
  rw [he, rising, specialize, coe_eval₂RingHom, eval₂_comp, eval₂_add,
    eval₂_X, eval₂_C, ← eval_map, ascPochhammer_map]
  rfl

theorem rising_product (α : R) (n : ℕ) :
    (ascPochhammer R n).eval α = ∏ i ∈ Finset.range n, (α + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]

theorem inner_rising (α : R) (k : ℕ) :
    block (WittGrid.inner k) α = (ascPochhammer R (4*k+1)).eval (α - 2 * k) := by
  let f (j : ℕ) := (j : ℤ) - 2 * k
  have hf : Function.Injective f := fun i j he => by unfold f at he; omega
  have he : WittGrid.inner k = (Finset.range (4*k+1)).image f := by
    ext j
    simp only [WittGrid.inner, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(j + 2 * k).toNat, by omega, by unfold f; omega⟩
    · rintro ⟨i, hi, rfl⟩
      unfold f
      omega
  rw [block, he, Finset.prod_image hf.injOn, rising_product]
  apply Finset.prod_congr rfl
  intro i _
  unfold f
  push_cast
  ring

theorem Lift.equations (h : Lift p u a ℓ s d N L J B) {α : R}
    (hα : atRoot (fibrePolynomial ℤ d a) α = 0) :
    Equations p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ
      (six (α + u) (p.unitLift (ℓ ^ (2*s)) : R) (specialize α ∘ h.entries))
      (p.radixLift (ℓ ^ (2*s)) : R)
      (fun i => specialize α (h.entries (.rem i))) (fun i => specialize α (h.entries (.quo i)))
      (specialize α h.lead) (fun i => specialize α (h.rows i)) := by
  let M := ℓ ^ (2 * s)
  constructor
  · have hc := specialize_rep (p := p) h.degree h.large_spec hα
    rw [normalizingFactor, ite_eq_right (by omega : 4*p.k+1 ≠ 0), ← h.clearing,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, ← add_sub_assoc] at hc
    change (p.unitLift M : R) * p.B₀ * block (WittGrid.inner p.k) (α + u) =
      specialize α (h.entries .D) * ((4*p.k+1).factorial * specialize α (h.entries .R))
    rw [inner_rising, mul_assoc, ← hc, entries, specialize_nat, entries, map_mul, specialize_nat,
      Params.unitLift, Nat.cast_mul]
    ring
  · change (p.unitLift M : R) * block (positive p.l) (specialize α (h.entries .Y)) =
      specialize α (h.entries .D) * specialize α (h.entries .S)
    rw [entries, specialize_nat, positive_cast, entries, specialize_nat, entries, specialize_nat,
      Params.unitLift, Params.sLift, Nat.cast_mul, Nat.cast_mul]
    unfold M
    ring
  · have ht := specialize_rep (p := p) h.degree h.lead_spec hα
    rw [normalizingFactor, ite_eq_right h.valid.n.ne', ← h.clearing,
      Int.cast_add, Int.cast_one, ← add_assoc] at ht
    exact ht
  · intro i
    have hr := specialize_rep (p := p) h.degree (h.rows_spec i) hα
    rw [normalizingFactor, ← h.clearing, apply_ite (Nat.cast : ℕ → R), Nat.cast_one] at hr
    exact hr
  · intro i
    change specialize α (h.entries .D) ^ p.b * specialize α (h.rows i) *
        (p.radixLift M : R) ^ (i.2.val * p.Bθ) =
      specialize α (h.entries (.rem i)) +
        (specialize α h.lead * specialize α (h.entries .Y) ^ p.m) *
          specialize α (h.entries (.quo i))
    simp only [entries]
    rw [map_sub, map_mul, map_mul]
    simp only [specialize_nat]
    unfold M
    simp only [Nat.cast_mul, Nat.cast_pow]
    ring

end Consecutive.Realize
end
end
end FileRealizeExact

-- Runs.RealizeResidue
section FileRealizeResidue
section
noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.WittGrid
open Consecutive.Fibre
open Consecutive.Detect (binom binom_eq_multichoose)
open Consecutive.Ratio (P)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {B : ℝ}

def reduceAt (x : ℤ) (M : ℕ) : ℤ[X] →+* ZMod M :=
  (Int.castRingHom _).comp (evalRingHom x)

theorem reduceAt_C (x : ℤ) (M : ℕ) (n : ℤ) : reduceAt x M (C n) = n := by
  rw [reduceAt, RingHom.comp_apply, coe_evalRingHom, eval_C]
  rfl

theorem reduceAt_nat (x : ℤ) (M n : ℕ) : reduceAt x M (C (n : ℤ)) = n := by
  rw [reduceAt_C, Int.cast_natCast]

theorem reduceAt_rep {m y : ℕ} {v : ℤ} {Q : ℤ[X]}
    (hQ : Representative ℓ (2*s) d N m p.x a v B Q)
    (hc : p.B₀ = clearing d N) (hv : (p.x : ℤ) + v = (y : ℤ) + 1) :
    reduceAt p.x (ℓ ^ (2*s)) Q = ↑(if m = 0 then 1 else p.B₀ * binom y m) := by
  have h := hQ.residue
  rw [hv] at h
  have hb : normalized d N ((y : ℤ) + 1) m =
      (↑(if m = 0 then 1 else p.B₀ * binom y m) : ℤ) := by
    rw [normalized, hc]
    split
    · rfl
    · rw [Nat.cast_mul, binom_eq_multichoose]
  rw [hb] at h
  change (↑(Q.eval (p.x : ℤ)) : ZMod (ℓ ^ (2*s))) = _
  rw [← Int.cast_natCast (R := ZMod (ℓ ^ (2*s))), ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
  exact h

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem large_residue :
    reduceAt p.x (ℓ ^ (2*s)) h.large =
      ↑(p.B₀ * binom (p.X₀ u - (2*p.k+1)) (4*p.k+1)) := by
  obtain ⟨_, _, hX, hx⟩ := h.valid.offset_bounds h.shift
  have he := reduceAt_rep (p := p) (y := p.X₀ u - (2*p.k+1)) h.large_spec h.clearing (by omega)
  rwa [ite_eq_right (by omega : 4 * p.k + 1 ≠ 0)] at he

theorem lead_residue : reduceAt p.x (ℓ ^ (2*s)) h.lead = ↑(p.tx u) := by
  have hx := (h.valid.offset_bounds h.shift).2.2.2
  have he := reduceAt_rep (p := p) (y := p.X₀ u) h.lead_spec h.clearing (by omega)
  rw [ite_eq_right h.valid.n.ne'] at he
  exact he

theorem row_residue (i : Cell L J) :
    reduceAt p.x (ℓ ^ (2*s)) (h.rows i) = ↑(p.part u i) := by
  obtain ⟨_, _, hX, hx⟩ := h.valid.offset_bounds h.shift
  exact reduceAt_rep (p := p) (y := p.X₀ u - 1) (h.rows_spec i) h.clearing (by omega)

include h in
theorem scalar_residue :
    (p.D : ZMod (ℓ ^ (2*s))) * p.scalar (ℓ ^ (2*s)) = centerUnit p.k := by
  have he := p.unitLift_cast _ h.modulus_pos h.divisor_unit
  rw [Params.unitLift, Nat.cast_mul, Params.dLift, small_cast h.modulus_pos] at he
  exact (mul_comm _ _).trans he

theorem R_residue :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries .R) = ↑(p.entries (L := L) (J := J) u .R) := by
  rw [entries, map_mul, reduceAt_nat, h.large_residue]
  apply h.divisor_unit.mul_left_cancel
  rw [← mul_assoc, h.scalar_residue, ← Nat.cast_mul, ← Nat.cast_mul,
    (h.valid.center (L := L) (J := J) h.shift).1]

theorem S_residue :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries .S) = ↑(p.entries (L := L) (J := J) u .S) := by
  rw [entries, reduceAt_nat, Params.sLift, Nat.cast_mul]
  apply h.divisor_unit.mul_left_cancel
  rw [← mul_assoc, h.scalar_residue, ← positive_cast, Params.yLift, small_cast h.modulus_pos,
    positive_cast, ← Nat.cast_mul, ← Nat.cast_mul, (h.valid.center (L := L) (J := J) h.shift).2]

theorem rem_residue (i : Cell L J) :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries (.rem i)) = ↑(p.entries u (.rem i)) := by
  have ht := congrArg (Nat.cast : ℕ → ZMod (ℓ ^ (2*s))) (p.table u i)
  simp only [Params.t₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at ht
  rw [entries, map_sub, map_mul, map_mul, reduceAt_nat, reduceAt_nat, h.lead_residue, h.row_residue]
  simp only [Nat.cast_mul, Nat.cast_pow, Params.dLift, Params.radixLift, Params.yLift,
    Params.quotientLift, small_cast h.modulus_pos]
  apply sub_eq_iff_eq_add.mpr
  convert ht using 1 <;> ring

theorem entries_residue (e : Entry L J) :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries e) = ↑(p.entries u e) := by
  cases e with
  | R => exact h.R_residue
  | S => exact h.S_residue
  | rem i => exact h.rem_residue i
  | Y => rw [entries, reduceAt_nat, Params.yLift, small_cast h.modulus_pos]; rfl
  | D => rw [entries, reduceAt_nat, Params.dLift, small_cast h.modulus_pos]; rfl
  | quo i => rw [entries, reduceAt_nat, Params.quotientLift, small_cast h.modulus_pos]

end Lift

end Consecutive.Realize
end
end
end FileRealizeResidue

-- Runs.RealizeLabel
section FileRealizeLabel
section
noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.Fibre
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {R : Type} [CommRing R]

def initial (M : ℕ) (z : Slot len → ℤ) (e : Entry L J) (i : Fin (len e)) : ℤ[X] :=
  C (small M (z (.digit e i) : ZMod M) : ℤ)

theorem initial_residue (hM : 0 < M) (x : ℤ) (e : Entry L J) (i : Fin (len e)) :
    reduceAt x M (initial M z e i) = (z (.digit e i) : ZMod M) := by
  rw [initial, reduceAt_nat, small_cast hM]

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

def digits (z : Slot len → ℤ) (e : Entry L J) : Fin (len e) → ℤ[X] :=
  correct (C (p.radixLift (ℓ ^ (2*s)) : ℤ)) (h.entries e) (initial (ℓ ^ (2*s)) z e)

def label (z : Slot len → ℤ) : Slot len → ℤ[X] :=
  pack (X + C u) (C (p.unitLift (ℓ ^ (2*s)) : ℤ))
    (C (p.radixLift (ℓ ^ (2*s)) : ℤ)) (h.digits z)

theorem unpack_label (hn : ∀ e, 0 < len e) :
    unpack (h.label z) = h.entries :=
  unpack_pack (fun e => read_correct (hn e) _ _ _)

theorem label_encoded (hn : ∀ e, 0 < len e) {α : R}
    (hα : atRoot (fibrePolynomial ℤ d a) α = 0) :
    Encoded p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ (fun j => atRoot (h.label z j) α) := by
  have hu : unpack (specialize α ∘ h.label z) = specialize α ∘ h.entries := by
    funext e
    rw [← map_unpack, h.unpack_label hn]
    rfl
  simp_rw [← specialize_eq]
  change Encoded _ _ _ _ _ _ _ _ (specialize α ∘ h.label z)
  unfold Encoded
  rw [decode, hu]
  refine ⟨specialize α h.lead, fun i => specialize α (h.rows i), ?_⟩
  simp only [Function.comp_apply, label, pack, specialize_nat, specialize_shift]
  exact h.equations hα

theorem digit_residue (hz : Target p u z) (e : Entry L J) (i : Fin (len e)) :
    reduceAt p.x (ℓ ^ (2*s)) (h.digits z e i) = (z (.digit e i) : ZMod (ℓ ^ (2*s))) := by
  let f := reduceAt p.x (ℓ ^ (2*s))
  have hc : f (h.entries e) = read (f (C (p.radixLift (ℓ ^ (2*s)) : ℤ)))
      (fun i => f (initial (ℓ ^ (2*s)) z e i)) := by
    unfold f
    rw [h.entries_residue, ← Int.cast_natCast, ← hz.values]
    change Int.castRingHom (ZMod (ℓ ^ (2*s))) (unpack z e) = _
    unfold unpack
    rw [map_read, hz.radix]
    simp only [reduceAt_nat, Params.radixLift, small_cast h.modulus_pos,
      initial_residue h.modulus_pos, Int.coe_castRingHom, Int.cast_natCast]
  exact (map_correct hc i).trans (initial_residue h.modulus_pos _ _ _)

theorem residue (hz : Target p u z) (j : Slot len) :
    reduceAt p.x (ℓ ^ (2*s)) (h.label z j) = (z j : ZMod (ℓ ^ (2*s))) := by
  cases j with
  | x =>
    rw [hz.x_eq h.valid h.shift, label, pack, reduceAt, RingHom.comp_apply,
      coe_evalRingHom, eval_add, eval_X, eval_C]
    rfl
  | unit =>
    rw [hz.unit, label, pack, reduceAt_nat, Int.cast_natCast,
      Params.unitLift_cast p _ h.modulus_pos h.divisor_unit]
  | radix =>
    rw [hz.radix, label, pack, reduceAt_nat, Int.cast_natCast,
      Params.radixLift, small_cast h.modulus_pos]
  | digit e i => exact h.digit_residue hz e i

theorem divisible (hz : Target p u z) (j : Slot len) :
    (ℓ : ℤ) ^ (2*s) ∣ (h.label z j).eval (p.x : ℤ) - z j := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact h.residue hz j

theorem unit_slot (z : Slot len → ℤ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (ℓ ^ (2*s)) ^ 2 ∧ h.label z .unit = C (n : ℤ) :=
  ⟨p.unitLift (ℓ ^ (2*s)), p.unitLift_pos _ h.modulus_pos, p.unitLift_le _ h.modulus_pos, rfl⟩

theorem unit_ne_zero {K : Type} [Field K] {q : ℕ} [CharP K q] (z : Slot len → ℤ)
    (hq : (ℓ ^ (2*s)) ^ 2 < q) (α : K) : atRoot (h.label z .unit) α ≠ 0 := by
  obtain ⟨c, hc, hc', he⟩ := h.unit_slot z
  rw [he, ← specialize_eq, specialize_nat, Ne, CharP.cast_eq_zero_iff]
  exact fun hd => (hc'.trans_lt hq).not_ge (Nat.le_of_dvd hc hd)

end Lift

end Consecutive.Realize
end
end
end FileRealizeLabel

-- Runs.RealizeDegree
section FileRealizeDegree
section
noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ}

theorem initial_read (M : ℕ) (z : Slot len → ℤ) (e : Entry L J) (θ : ℤ) :
    read (C θ) (initial M z e) =
      C (read θ (fun i => (small M (z (.digit e i) : ZMod M) : ℤ))) :=
  (map_read C θ _).symm

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem entry_degree (e : Entry L J) : (h.entries e).natDegree < d := by
  have hd := h.degree
  cases e with
  | Y | D | S | quo => rw [entries, natDegree_C]; exact hd
  | R =>
    rw [entries]
    exact (natDegree_C_mul_le _ _).trans_lt h.large_spec.degree_lt
  | rem i =>
    rw [entries]
    exact (natDegree_sub_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_le _ _).trans_lt (h.rows_spec i).degree_lt)
      ((natDegree_C_mul_le _ _).trans_lt h.lead_spec.degree_lt))

theorem digit_degree (e : Entry L J) (i : Fin (len e)) : (h.digits z e i).natDegree < d := by
  have hd := h.degree
  rw [digits, correct]
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [initial, natDegree_C]
    exact hd
  split
  · refine (natDegree_sub_le _ _).trans_lt (max_lt (h.entry_degree _) ?_)
    rw [initial_read, natDegree_C]
    exact hd
  · rw [natDegree_zero]
    exact hd

theorem degree_le (j : Slot len) : (h.label z j).natDegree ≤ d := by
  have hd := h.degree
  cases j with
  | x => rw [label, pack, natDegree_add_C, natDegree_X]; exact hd
  | unit | radix => rw [label, pack, natDegree_C]; exact Nat.zero_le _
  | digit e i => exact (h.digit_degree e i).le

theorem degree_lt (hd : 1 < d) (j : Slot len) : (h.label z j).natDegree < d := by
  cases j with
  | x => rw [label, pack, natDegree_add_C, natDegree_X]; exact hd
  | unit | radix => rw [label, pack, natDegree_C]; omega
  | digit e i => exact h.digit_degree e i

def signed (z : Slot len → ℤ) (w : Slot len → ℤ) (c : ℤ) : ℤ[X] :=
  C c + ∑ j, C (w j) * h.label z j

theorem signed_degree (w : Slot len → ℤ) (c : ℤ) : (h.signed z w c).natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (h.degree_le _)

theorem signed_degree_lt (hd : 1 < d) (w : Slot len → ℤ) (c : ℤ) :
    (h.signed z w c).natDegree < d := by
  apply Nat.lt_of_le_pred (by omega : 0 < d)
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (Nat.le_pred_of_lt (h.degree_lt hd j))

end Lift

end Consecutive.Realize
end
end
end FileRealizeDegree

-- Runs.RealizeCost
section FileRealizeCost
section
noncomputable section

namespace Consecutive.Realize

open Polynomial Real
open Consecutive.Flat (mass mass_add mass_sub mass_mul mass_C mass_X mass_sum mass_pow)
open Consecutive.Fibre (coeffNorm coeffNorm_nonneg)

variable {L J ℓ s d N M T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ}

theorem mass_le_floor {Q : ℤ[X]} (h : log⁺ (coeffNorm Q) ≤ B) :
    mass Q ≤ ⌊exp B⌋₊ := by
  rw [Real.posLog_eq_log_max_one (coeffNorm_nonneg _)] at h
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at he
  apply Nat.le_floor
  rw [Flat.mass_eq_coeffNorm]
  exact (le_max_right _ _).trans he

theorem one_le_floor (h : 0 ≤ B) : 1 ≤ ⌊exp B⌋₊ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp h)

theorem mass_C_nat (a : ℕ) : mass (C (a : ℤ)) = a := by
  rw [mass_C, Int.natAbs_natCast]

section Arithmetic

variable {i j E n m : ℕ}

theorem cost_mono (hM : 0 < M) (h : i ≤ j) : M ^ i * E ≤ M ^ j * E :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM h)

theorem cost_constant (hM : 0 < M) (hE : 0 < E) (hi : 1 ≤ i) :
    M ≤ M ^ i * E :=
  ((pow_one M).symm.le.trans (Nat.pow_le_pow_right hM hi)).trans
    (Nat.le_mul_of_pos_right _ hE)

theorem cost_add (hM : 2 ≤ M) (hn : n ≤ M ^ i * E) (hm : m ≤ M ^ i * E) :
    n + m ≤ M ^ (i + 1) * E := by
  rw [pow_succ', mul_assoc]
  exact (Nat.add_le_add hn hm).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hM))

theorem mass_scalar {Q : ℤ[X]} (hn : n ≤ M ^ i) (hQ : mass Q ≤ E) :
    mass (C (n : ℤ) * Q) ≤ M ^ i * E := by
  apply (mass_mul _ _).trans
  rw [mass_C_nat]
  exact Nat.mul_le_mul hn hQ

end Arithmetic

def entryCost (p : Params) (J : ℕ) :=
  2 * p.l + 1 + (p.b + J * p.Bθ + p.m + 2)

def stringCost (p : Params) (J T : ℕ) := entryCost p J + 2 * T + 2

def labelCost (p : Params) (s J T : ℕ) := 2 * s * stringCost p J T

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

include h in
theorem height_nonneg : 0 ≤ B := Real.posLog_nonneg.trans h.large_spec.size

include h in
theorem prime_le_modulus : ℓ ≤ ℓ ^ (2*s) :=
  (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right h.prime.pos
    (Nat.mul_pos (by decide) h.order))

include h in
theorem sLift_bound (hl : p.l ≤ ℓ) :
    p.sLift (ℓ ^ (2*s)) ≤ (ℓ ^ (2*s)) ^ (2 * p.l + 1) := by
  let M := ℓ ^ (2*s)
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hY : p.yLift M + p.l ≤ M ^ 2 := by
    rw [sq]
    exact (Nat.add_le_add (small_le h.modulus_pos _) (hl.trans h.prime_le_modulus)).trans
      ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hM))
  unfold Params.sLift
  rw [pow_succ', pow_mul _ 2 p.l]
  exact Nat.mul_le_mul (small_le h.modulus_pos _)
    ((Ratio.P_le_pow _ _).trans (Nat.pow_le_pow_left hY _))

theorem rem_mass (i : Cell L J) :
    mass (h.entries (.rem i)) ≤
      (ℓ ^ (2*s)) ^ (p.b + J * p.Bθ + p.m + 2) * ⌊exp B⌋₊ := by
  let M := ℓ ^ (2*s)
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hA : p.dLift M ^ p.b * p.radixLift M ^ (i.2.val * p.Bθ) ≤ M ^ (p.b + J * p.Bθ) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _)
      ((Nat.pow_le_pow_left (small_le h.modulus_pos _) _).trans
        (Nat.pow_le_pow_right h.modulus_pos (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2.isLt))))
  have hT : p.yLift M ^ p.m * p.quotientLift M u i ≤ M ^ (p.m + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _) (small_le h.modulus_pos _)
  rw [entries]
  refine (mass_sub _ _).trans (cost_add hM ?_ ?_)
  · exact (mass_scalar hA (mass_le_floor (h.rows_spec i).size)).trans
      (cost_mono h.modulus_pos (by omega))
  · exact (mass_scalar hT (mass_le_floor h.lead_spec.size)).trans
      (cost_mono h.modulus_pos (by omega))

theorem entry_mass (hl : p.l ≤ ℓ) (e : Entry L J) :
    mass (h.entries e) ≤ (ℓ ^ (2*s)) ^ entryCost p J * ⌊exp B⌋₊ := by
  have hp := h.modulus_pos
  have hE := one_le_floor h.height_nonneg
  have hi : 1 ≤ entryCost p J := by unfold entryCost; omega
  cases e with
  | Y | D | quo =>
    rw [entries, mass_C_nat]
    exact (small_le hp _).trans (cost_constant hp hE hi)
  | R =>
    rw [entries]
    exact mass_scalar ((small_le hp _).trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right hp hi))) (mass_le_floor h.large_spec.size)
  | S =>
    rw [entries, mass_C_nat]
    exact (h.sLift_bound hl).trans ((Nat.pow_le_pow_right hp
      (by unfold entryCost; omega : 2 * p.l + 1 ≤ entryCost p J)).trans
      (Nat.le_mul_of_pos_right _ hE))
  | rem i => exact (h.rem_mass i).trans (cost_mono hp (Nat.le_add_left _ _))

end Lift

end Consecutive.Realize
end
end
end FileRealizeCost

-- Runs.RealizeBounds
section FileRealizeBounds
section
noncomputable section

namespace Consecutive.Realize

open Polynomial Real
open Consecutive.Flat (mass mass_add mass_sub mass_mul mass_C mass_X mass_sum mass_pow)
open Consecutive.Fibre (coeffNorm coeffNorm_nonneg)

variable {L J ℓ s d N M T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ}

theorem read_mass {θ : ℤ[X]} {w : Fin T → ℤ[X]} (hM : 2 ≤ M)
    (hθ : mass θ ≤ M) (hw : ∀ i, mass (w i) ≤ M) :
    mass (read θ w) ≤ M ^ (2 * T) := by
  unfold read
  refine (mass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin T, M ^ T := by
      apply Finset.sum_le_sum
      intro i _
      apply (mass_mul _ _).trans
      apply (Nat.mul_le_mul (hw i) ((mass_pow _ _).trans (Nat.pow_le_pow_left hθ _))).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) i.isLt
    _ = T * M ^ T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hM).le

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem digit_mass (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (e : Entry L J) (i : Fin (len e)) :
    mass (h.digits z e i) ≤ (ℓ ^ (2*s)) ^ stringCost p J T * ⌊exp B⌋₊ := by
  let M := ℓ ^ (2*s)
  let E := ⌊exp B⌋₊
  let c := entryCost p J + 2 * T
  have hp := h.modulus_pos
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hE : 0 < E := one_le_floor h.height_nonneg
  have hw (j : Fin (len e)) : mass (initial M z e j) ≤ M := by
    rw [initial, mass_C_nat]
    exact small_le hp _
  have hθ : mass (C (p.radixLift M : ℤ)) ≤ M := by
    rw [mass_C_nat]
    exact small_le hp _
  have hread : mass (read (C (p.radixLift M : ℤ)) (initial M z e)) ≤ M ^ c * E := by
    refine (read_mass hM hθ hw).trans ?_
    apply (Nat.pow_le_pow_right hp (show 2 * len e ≤ c by have := hlen e; unfold c; omega)).trans
    exact Nat.le_mul_of_pos_right _ hE
  have he : mass (h.entries e) ≤ M ^ c * E :=
    (h.entry_mass hl e).trans (cost_mono hp (Nat.le_add_right _ _))
  rw [digits, correct]
  refine (mass_add _ _).trans (cost_add hM ?_ ?_)
  · exact (hw i).trans (cost_constant hp hE (Nat.succ_pos _))
  split
  · exact (mass_sub _ _).trans (cost_add hM he hread)
  · simp

theorem label_mass (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T) (j : Slot len) :
    mass (h.label z j) ≤ ℓ ^ labelCost p s J T * ⌊exp B⌋₊ := by
  have hp := h.modulus_pos
  have hE := one_le_floor h.height_nonneg
  have hc : 2 ≤ stringCost p J T := by unfold stringCost; omega
  rw [labelCost, pow_mul]
  cases j with
  | x =>
    rw [label, pack]
    apply (mass_add _ _).trans
    rw [mass_X, mass_C]
    have hu := h.shift
    rw [← Int.natCast_natAbs] at hu
    exact (show 1 + u.natAbs ≤ ℓ by omega).trans
      (h.prime_le_modulus.trans (cost_constant hp hE (by omega)))
  | unit =>
    rw [label, pack, mass_C_nat]
    exact (p.unitLift_le _ hp).trans
      ((Nat.pow_le_pow_right hp hc).trans (Nat.le_mul_of_pos_right _ hE))
  | radix =>
    rw [label, pack, mass_C_nat]
    exact (small_le hp _).trans (cost_constant hp hE (by omega))
  | digit e i => exact h.digit_mass hl hlen e i

theorem signed_mass (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    {w : Slot len → ℤ} {c : ℤ} (hw : ∀ j, (w j).natAbs ≤ 1) (hc : c.natAbs ≤ 1) :
    mass (h.signed z w c) ≤ (1 + Fintype.card (Slot len)) *
      (ℓ ^ labelCost p s J T * ⌊exp B⌋₊) := by
  rw [signed, add_mul, one_mul]
  refine (mass_add _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [mass_C]
    exact hc.trans (Nat.mul_pos (pow_pos h.prime.pos _) (one_le_floor h.height_nonneg))
  · refine (mass_sum _ _).trans ?_
    rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    refine (mass_mul _ _).trans ?_
    rw [mass_C]
    exact (Nat.mul_le_mul_right _ (hw j)).trans ((one_mul _).le.trans (h.label_mass hk hl hlen j))

end Lift

theorem log_cost {Q : ℤ[X]} {C k : ℕ} (hℓ : 0 < ℓ) (hC : 0 < C) (hB : 0 ≤ B)
    (h : mass Q ≤ C * (ℓ ^ k * ⌊exp B⌋₊)) :
    log⁺ (coeffNorm Q) ≤ B + (k : ℝ) * log (ℓ : ℝ) + log (C : ℝ) := by
  have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hQ : coeffNorm Q ≤ (C : ℝ) * ((ℓ : ℝ) ^ k * exp B) := by
    rw [← Flat.mass_eq_coeffNorm]
    apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos B).le) (by positivity)) (by positivity)
  have hi := one_le_mul_of_one_le_of_one_le hc
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp (n := k)) (Real.one_le_exp hB))
  rw [Real.posLog_eq_log_max_one (coeffNorm_nonneg _)]
  refine (Real.log_le_log (by positivity) (max_le hi hQ)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp]
  exact le_of_eq (by ring)

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem label_log (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T) (j : Slot len) :
    log⁺ (coeffNorm (h.label z j)) ≤ B + (labelCost p s J T : ℝ) * log (ℓ : ℝ) := by
  simpa using log_cost h.prime.pos (by decide : 0 < 1) h.height_nonneg
    ((h.label_mass (z := z) hk hl hlen j).trans (one_mul _).symm.le)

theorem signed_log (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    {w : Slot len → ℤ} {c : ℤ} (hw : ∀ j, (w j).natAbs ≤ 1) (hc : c.natAbs ≤ 1) :
    log⁺ (coeffNorm (h.signed z w c)) ≤ B + (labelCost p s J T : ℝ) * log (ℓ : ℝ) +
      log (↑(1 + Fintype.card (Slot len)) : ℝ) :=
  log_cost h.prime.pos (by omega) h.height_nonneg (h.signed_mass hk hl hlen hw hc)

end Lift

end Consecutive.Realize
end
end
end FileRealizeBounds

-- Runs.RealizePlaces
section FileRealizePlaces
section
noncomputable section

namespace Consecutive.Realize

open Polynomial NumberField Real
open Consecutive.Fibre (fibrePolynomial)
open Consecutive.Flat (atRoot scaleAt)
open OAI.NumberTheory.Transcendence.Arith (PPlace)

variable {L J ℓ s d N T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {R : Type} [CommRing R]

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

def values (z : Slot len → ℤ) (β : R) (j : Slot len) := atRoot (h.label z j) β

theorem values_x (β : R) : h.values z β .x = β + u := by
  rw [values, ← specialize_eq, label, pack, specialize_shift]

theorem values_unit (β : R) : h.values z β .unit = p.unitLift (ℓ ^ (2*s)) := by
  rw [values, ← specialize_eq, label, pack, specialize_nat]

theorem values_map {S : Type} [CommRing S] (f : R →+* S) (β : R) :
    f ∘ h.values z β = h.values z (f β) := by
  funext j
  exact Flat.map_atRoot f _ _

theorem binomialPoint {β : R} (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    Detect.BinomialPoint p.B₀ N (h.values z β .x) := by
  refine Or.inr ⟨d, β, u, a, h.degree, h.clearing, h.values_x _, ?_⟩
  rwa [atRoot, eval_map, Fibre.eval₂_fibrePolynomial, sub_eq_zero] at hβ

variable [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
  {x r t : ℤ} {α : ℤ_[ℓ]}

theorem realized (hpl : Flat.Place ℓ d s x a r t α)
    (hn : ∀ e, 0 < len e) {β : 𝓞 K} (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    Realized p (h.values z β) (scaleAt (fibrePolynomial ℤ d a) r t ℓ s β) := by
  refine ⟨?_, h.label_encoded hn hβ, ?_⟩
  · rw [h.values_unit]
    exact Nat.cast_ne_zero.mpr (p.unitLift_pos _ h.modulus_pos).ne'
  · intro he
    apply hpl.scale_ne_zero (Flat.atRoot_coe.mpr hβ)
    rw [RingOfIntegers.coe_eq_algebraMap, ← Flat.map_scaleAt, he, map_zero]

theorem group_reduction (hpl : Flat.Place ℓ d s x a r t α) (hx : x = p.x)
    (hz : Target p u z) (j : Slot len) :
    Flat.groupReduction α (2*s) (h.values z hpl.beta j) = (z j : ZMod (ℓ ^ (2*s))) := by
  rw [values, Flat.map_atRoot, hpl.beta_reduction, hpl.reduction, hx, Flat.atRoot_int]
  exact h.residue hz j

theorem raw_congr {v : PPlace K ℓ} (ρ : Flat.Assigned α v)
    (hpl : Flat.Place ℓ d s x a r t α) (hx : x = p.x) (hz : Target p u z) (j : Slot len) :
    v.val.abv ((↑(h.values z (ρ.integers hpl.beta) j) : K) - z j) ≤
      v.val.abv ((ℓ : K) ^ (2*s)) := by
  have he : Flat.groupReduction α (2*s) (h.values z hpl.beta j) =
      Flat.groupReduction α (2*s) (z j : 𝓞 (Flat.GroupField α)) := by
    rw [h.group_reduction hpl hx hz, map_intCast]
  have hh := Flat.Assigned.abv_sub_le ρ he
  rw [values, Flat.map_atRoot, map_intCast, RingOfIntegers.coe_eq_algebraMap (z j : 𝓞 K),
    map_intCast] at hh
  exact hh

theorem projective_congr {v : PPlace K ℓ} (ρ : Flat.Assigned α v)
    (hpl : Flat.Place ℓ d s x a r t α) (hx : x = p.x) (hz : Target p u z) (j : Slot len) :
    let β := ρ.integers hpl.beta
    let μ := scaleAt (fibrePolynomial ℤ d a) r t ℓ s β
    v.val.abv ((↑(μ * h.values z β j) : K) - z j) ≤ v.val.abv ((ℓ : K) ^ (2*s)) := by
  subst x
  exact Flat.Assigned.coordinate_congr ρ hpl (h.divisible hz j)

omit [NumberField K] in
theorem projective_height (hpl : Flat.Place ℓ d s x a r t α)
    (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    {β : 𝓞 K} (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (j : Slot len)
    (v : InfinitePlace K) :
    let μ := scaleAt (fibrePolynomial ℤ d a) r t ℓ s β
    log⁺ (v (↑(μ * h.values z β j) : K)) ≤
      B + (labelCost p s J T : ℝ) * log (ℓ : ℝ) +
      (↑(Flat.scaleCost s + Flat.rootCost s) : ℝ) * d * log (ℓ : ℝ) := by
  exact (hpl.coordinate_height hβ (h.degree_le (z := z) j) v).trans
    (add_le_add_left (h.label_log hk hl hlen j) _)

end Lift

end Consecutive.Realize
end
end
end FileRealizePlaces

-- Runs.RealizeArch
section FileRealizeArch
section
noncomputable section

namespace Consecutive.Realize

open Polynomial Real
open Consecutive.Flat (atRoot mass)
open Consecutive.Fibre (fibrePolynomial Representative coeffNorm)

variable {L J ℓ s d N M E T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {β : ℂ}

theorem value_bound_of_log {x : ℝ} (hx : 0 ≤ x) (h : log⁺ x ≤ B) :
    x ≤ exp B := by
  rw [Real.posLog_eq_log_max_one hx] at h
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at he
  exact (le_max_right _ _).trans he

theorem value_rep {m : ℕ} {v : ℤ} {Q : ℤ[X]}
    (hQ : Representative ℓ (2*s) d N m p.x a v B Q)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖specialize β Q‖ ≤ (↑⌈exp B⌉₊ : ℝ) := by
  rw [atRoot, eval_map, Fibre.eval₂_fibrePolynomial, sub_eq_zero] at hβ
  have he := (hQ.conjugates β hβ).2
  rw [aeval_def, algebraMap_int_eq] at he
  exact (value_bound_of_log (norm_nonneg _) he).trans (Nat.le_ceil _)

theorem value_constant {Q : ℤ[X]} (hq : Q.natDegree ≤ 0) :
    ‖specialize β Q‖ = (mass Q : ℝ) := by
  rw [eq_C_of_natDegree_le_zero hq, Flat.mass_C, specialize, coe_eval₂RingHom, eval₂_C]
  change ‖((Q.coeff 0 : ℤ) : ℂ)‖ = _
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem value_scalar {Q : ℤ[X]} {n i : ℕ} (hn : n ≤ M ^ i)
    (hQ : ‖specialize β Q‖ ≤ (E : ℝ)) :
    ‖specialize β (C (n : ℤ) * Q)‖ ≤ (↑(M ^ i * E) : ℝ) := by
  rw [map_mul, specialize_nat, norm_mul, Complex.norm_natCast, Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hn) hQ (norm_nonneg _) (by positivity)

private theorem lift_cost {x : ℝ} {i j : ℕ} (hM : 0 < M) (h : i ≤ j)
    (hx : x ≤ (↑(M ^ i * E) : ℝ)) : x ≤ (↑(M ^ j * E) : ℝ) :=
  hx.trans (Nat.cast_le.mpr (cost_mono hM h))

private theorem value_add {x y : ℂ} {i : ℕ} (hM : 2 ≤ M)
    (hx : ‖x‖ ≤ (↑(M ^ i * E) : ℝ)) (hy : ‖y‖ ≤ (↑(M ^ i * E) : ℝ)) :
    ‖x + y‖ ≤ (↑(M ^ (i + 1) * E) : ℝ) := by
  refine (norm_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (cost_add hM le_rfl le_rfl)

private theorem value_sub {x y : ℂ} {i : ℕ} (hM : 2 ≤ M)
    (hx : ‖x‖ ≤ (↑(M ^ i * E) : ℝ)) (hy : ‖y‖ ≤ (↑(M ^ i * E) : ℝ)) :
    ‖x - y‖ ≤ (↑(M ^ (i + 1) * E) : ℝ) := by
  rw [sub_eq_add_neg]
  exact value_add hM hx (by rw [norm_neg]; exact hy)

theorem floor_le_ceil (B : ℝ) : ⌊exp B⌋₊ ≤ ⌈exp B⌉₊ :=
  Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (Real.exp_pos _).le).trans (Nat.le_ceil _))

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem rem_value (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (i : Cell L J) :
    ‖specialize β (h.entries (.rem i))‖ ≤
      (↑((ℓ ^ (2*s)) ^ (p.b + J * p.Bθ + p.m + 2) * ⌈exp B⌉₊) : ℝ) := by
  let M := ℓ ^ (2*s)
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hA : p.dLift M ^ p.b * p.radixLift M ^ (i.2.val * p.Bθ) ≤ M ^ (p.b + J * p.Bθ) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _)
      ((Nat.pow_le_pow_left (small_le h.modulus_pos _) _).trans
        (Nat.pow_le_pow_right h.modulus_pos (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2.isLt))))
  have hT : p.yLift M ^ p.m * p.quotientLift M u i ≤ M ^ (p.m + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _) (small_le h.modulus_pos _)
  rw [entries, map_sub]
  refine value_sub hM ?_ ?_
  · exact lift_cost h.modulus_pos (by omega)
      (value_scalar hA (value_rep (p := p) (h.rows_spec i) hβ))
  · exact lift_cost h.modulus_pos (by omega)
      (value_scalar hT (value_rep (p := p) h.lead_spec hβ))

theorem entry_value (hl : p.l ≤ ℓ) (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    (e : Entry L J) :
    ‖specialize β (h.entries e)‖ ≤ (↑((ℓ ^ (2*s)) ^ entryCost p J * ⌈exp B⌉₊) : ℝ) := by
  have hconst (j : Entry L J) (hj : (h.entries j).natDegree ≤ 0) :
      ‖specialize β (h.entries j)‖ ≤ (↑((ℓ ^ (2*s)) ^ entryCost p J * ⌈exp B⌉₊) : ℝ) := by
    rw [value_constant hj]
    exact Nat.cast_le.mpr ((h.entry_mass hl j).trans (Nat.mul_le_mul_left _ (floor_le_ceil B)))
  cases e with
  | Y | D | S | quo => exact hconst _ (by rw [entries, natDegree_C])
  | R =>
    rw [entries]
    exact value_scalar ((small_le h.modulus_pos _).trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right h.modulus_pos (by unfold entryCost; omega))))
      (value_rep (p := p) h.large_spec hβ)
  | rem i =>
    exact lift_cost h.modulus_pos (Nat.le_add_left _ _) (h.rem_value hβ i)

theorem digit_value (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    (e : Entry L J) (i : Fin (len e)) :
    ‖specialize β (h.digits z e i)‖ ≤
      (↑((ℓ ^ (2*s)) ^ stringCost p J T * ⌈exp B⌉₊) : ℝ) := by
  let M := ℓ ^ (2*s)
  let E := ⌈exp B⌉₊
  let c := entryCost p J + 2 * T
  let W := read (C (p.radixLift M : ℤ)) (initial M z e)
  have hp := h.modulus_pos
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hE : 0 < E := (one_le_floor h.height_nonneg).trans (floor_le_ceil B)
  have hw (j : Fin (len e)) : mass (initial M z e j) ≤ M := by
    rw [initial, mass_C_nat]
    exact small_le hp _
  have hθ : mass (C (p.radixLift M : ℤ)) ≤ M := by
    rw [mass_C_nat]
    exact small_le hp _
  have hread : ‖specialize β W‖ ≤ (↑(M ^ c * E) : ℝ) := by
    have hw₀ : W.natDegree ≤ 0 := by unfold W; rw [initial_read, natDegree_C]
    rw [value_constant hw₀]
    apply Nat.cast_le.mpr
    refine (read_mass hM hθ hw).trans ?_
    apply (Nat.pow_le_pow_right hp (show 2 * len e ≤ c by have := hlen e; unfold c; omega)).trans
    exact Nat.le_mul_of_pos_right _ hE
  have he : ‖specialize β (h.entries e)‖ ≤ (↑(M ^ c * E) : ℝ) :=
    lift_cost hp (Nat.le_add_right _ _) (h.entry_value hl hβ e)
  rw [digits, correct, map_add]
  refine value_add hM ?_ ?_
  · rw [value_constant (by rw [initial, natDegree_C])]
    exact Nat.cast_le.mpr ((hw i).trans (cost_constant hp hE (Nat.succ_pos _)))
  split
  · rw [map_sub]
    exact value_sub hM he hread
  · rw [map_zero, norm_zero]
    positivity

theorem value_le (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    {j : Slot len} (hj : j ≠ .x) :
    ‖h.values z β j‖ ≤ (↑(ℓ ^ labelCost p s J T * ⌈exp B⌉₊) : ℝ) := by
  have hp := h.modulus_pos
  have hE := (one_le_floor h.height_nonneg).trans (floor_le_ceil B)
  have hc : 2 ≤ stringCost p J T := by unfold stringCost; omega
  rw [labelCost, pow_mul, values, ← specialize_eq]
  cases j with
  | x => exact (hj rfl).elim
  | unit =>
    rw [label, pack, specialize_nat, Complex.norm_natCast]
    exact Nat.cast_le.mpr ((p.unitLift_le _ hp).trans
      ((Nat.pow_le_pow_right hp hc).trans (Nat.le_mul_of_pos_right _ hE)))
  | radix =>
    rw [label, pack, specialize_nat, Complex.norm_natCast]
    exact Nat.cast_le.mpr ((small_le hp _).trans (cost_constant hp hE (by omega)))
  | digit e i => exact h.digit_value hl hlen hβ e i

theorem hcoord (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0)
    (j : Slot len) (hj : j ≠ .x) :
    ‖h.values z β j‖ + 1 ≤ exp (B + ((labelCost p s J T : ℝ) + 2) * log (ℓ : ℝ)) := by
  let k := labelCost p s J T
  have hp : (2 : ℝ) ≤ ℓ := by exact_mod_cast h.prime.two_le
  have he : 1 ≤ exp B := Real.one_le_exp h.height_nonneg
  have hpow : 1 ≤ (ℓ : ℝ) ^ k := one_le_pow₀ (by linarith)
  have h3 : (3 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have hx := h.value_le (z := z) hl hlen hβ hj
  rw [Nat.cast_mul, Nat.cast_pow] at hx
  rw [Real.exp_add, add_mul, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < (ℓ : ℝ)), ← Nat.cast_ofNat (n := 2), Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < (ℓ : ℝ))]
  calc
    _ ≤ (ℓ : ℝ) ^ k * ((⌈exp B⌉₊ : ℝ) + 1) := by
      rw [mul_add, mul_one]
      exact add_le_add hx hpow
    _ ≤ (ℓ : ℝ) ^ k * (exp B * 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Nat.ceil_lt_add_one (Real.exp_pos B).le]
    _ = exp B * ((ℓ : ℝ) ^ k * 3) := by ring
    _ ≤ _ := by gcongr

end Lift

end Consecutive.Realize
end
end
end FileRealizeArch

-- Runs.RealizeOrdinary
section FileRealizeOrdinary
section
noncomputable section

namespace Consecutive.Realize.Lift

open Real
open Consecutive.Flat (atRoot)
open Consecutive.Fibre (TranslationCost helperCharge helper_translationCost fibrePolynomial)
open Consecutive.Detect (slotWeight)

variable {L J ℓ s d N T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {β : ℂ}
  (h : Lift p u a ℓ s d N L J B)

include h in
theorem one_le_cost (T : ℕ) :
    1 ≤ B + ((labelCost p s J T : ℝ) + 2) * log (ℓ : ℝ) := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast h.prime.two_le
  have hp := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hl
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ ℓ by linarith)
  linarith only [h.height_nonneg, Real.log_two_gt_d9, hp,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (labelCost p s J T)) hn]

theorem translationCost (hd : d ≤ p.k) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (U : ℕ) :
    TranslationCost .x p.B₀ (U * p.k) (h.values z β)
      (slotWeight len 0 (B + ((labelCost p s J T : ℝ) + 2) * log (ℓ : ℝ)))
      (helperCharge p.B₀ U p.k d a) := by
  have hroot := hβ
  rw [atRoot, Polynomial.eval_map, Fibre.eval₂_fibrePolynomial, sub_eq_zero] at hroot
  have hu : ‖u‖ ≤ (p.k : ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast h.shift
  refine helper_translationCost h.valid.clearing h.degree hd hroot (h.values_x _) hu rfl ?_ U
  intro j hj
  cases j <;> first | exact (hj rfl).elim | exact h.hcoord hl hlen hβ _ hj

end Consecutive.Realize.Lift
end
end
end FileRealizeOrdinary
