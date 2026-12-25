import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M08bPadGlobal
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.ShaFiniteness.Twist.Hull
  - OAI.NumberTheory.ShaFiniteness.Adelic.Modulus
  - OAI.NumberTheory.ShaFiniteness.Adelic.CRT
  - OAI.NumberTheory.ShaFiniteness.Spec.Uniform
  - OAI.NumberTheory.ShaFiniteness.Spec.Trinomial
  - OAI.NumberTheory.ShaFiniteness.Spec.Theta
  - OAI.NumberTheory.ShaFiniteness.Spec.Closure

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.ShaFiniteness.Twist.Hull -/

/-!
# Normal closure in the ambient field
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open IntermediateField

def hull (K : Amb) : Amb := normalClosure ℚ K ℂ

lemma le_hull (K : Amb) : K ≤ hull K := le_normalClosure _

variable (K : Amb) [NumberField K]

instance : NumberField (hull K) := by
  unfold hull
  exact NumberField.of_module_finite ℚ _

instance : IsGalois ℚ (hull K) := by
  have hn : IsNormalClosure ℚ K (hull K) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ => IsAlgClosed.splits _
  have : Normal ℚ (hull K) := hn.normal
  exact .mk

lemma hull_le {L : Amb} :
    hull K ≤ L ↔ ∀ g : AutC, ∀ x ∈ K, g x ∈ L := by
  rw [hull, normalClosure_le_iff]
  refine ⟨fun h g x hx => h (embC K g) ⟨⟨x,hx⟩,rfl⟩, fun h j => ?_⟩
  obtain ⟨g,rfl⟩ := embC_surjective K j
  rintro _ ⟨x,rfl⟩
  exact h g _ x.property

lemma fixes_hull {g : AutC} :
    Fixes g (hull K) ↔ ∀ h : AutC, ∀ x ∈ K, g (h x) = h x := by
  simp [fixes_iff_le, hull_le, mem_invariants]


lemma isGalois_of_stable (h : ∀ g : AutC, ∀ x ∈ K, g x ∈ K) : IsGalois ℚ K := by
  rw [show K = hull K from (le_hull _).antisymm ((hull_le _).mpr h)]
  infer_instance

lemma isGalois_of_conj (h : ∀ g f : AutC, Fixes f K → Fixes (g⁻¹ * f * g) K) :
    IsGalois ℚ K := by
  apply isGalois_of_stable
  intro g x hx
  apply mem_iff_fixed.mpr
  intro f hf
  exact (g.apply_symm_apply (f (g x))).symm.trans (congrArg g (h g f hf x hx))

omit [NumberField K] in
lemma map_mem_galois [IsGalois ℚ K] (g : AutC) {x} (hx : x ∈ K) : g x ∈ K := by
  have : Normal ℚ K := inferInstance
  rw [← @AlgHom.fieldRange_of_normal _ _ _ _ _ K this (embC K g)]
  exact ⟨⟨x,hx⟩,rfl⟩

lemma hull_min {L : Amb} [IsGalois ℚ L] (h : K ≤ L) :
    hull K ≤ L :=
  (hull_le _).mpr fun g _ hx => map_mem_galois L g (h hx)

end Conjectures.Bsd.ShaAvBridgeV1.SF


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Adelic.Modulus -/

/-!
# A finite modulus
-/

section

noncomputable section

open Conjectures.Bsd.ShaAvBridgeV1.RC Real Module

namespace Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open Divisor

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset Nat.Primes) (n : Nat.Primes → ℕ)

/-- Log integral modulus as a divisor. -/
def modulus : Divisor K :=
  ∑ p ∈ S, n p • (arch (log p.val) - prin (p.val : K))

theorem modulus_deg :
    (modulus K S n).deg = ∑ p ∈ S, n p * log p.val := by
  simp only [modulus, deg_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Divisor.degree_apply, map_nsmul, Divisor.degree_apply, deg_sub, deg_arch, deg_prin,
    sub_zero, nsmul_eq_mul]

theorem modulus_arch (σ : Arch K) :
    modulus K S n (.arch σ) = 0 := by
  simp only [modulus, Divisor.sum_apply, nsmul_apply, Divisor.sub_apply,
    arch_arch, prin_apply, place_arch_abs, map_natCast, Complex.norm_natCast,
    sub_self, nsmul_zero, Finset.sum_const_zero]

theorem modulus_fin {p : Nat.Primes} (e : FinEmb K p) :
    modulus K S n (.fin ⟨p,e⟩) = if p ∈ S then n p * log p.val else 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  simp only [modulus, Divisor.sum_apply, nsmul_apply, Divisor.sub_apply, arch_fin,
    prin_apply, place_fin_abs,
    map_natCast, zero_sub, nsmul_eq_mul]
  have h (q : Nat.Primes) :
      ↑(n q) * (-log ‖(q.val : Cp p)‖) = if q = p then n p * log p.val else 0 := by
    split
    · subst q
      rw [cp_norm_p, log_inv, neg_neg]
    · rename_i hn
      rw [cp_norm_nat_unit.mpr, log_one, neg_zero, mul_zero]
      intro hd
      exact hn (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd).symm)
  simp_rw [h]
  simp

end Conjectures.Bsd.ShaAvBridgeV1.SF


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Adelic.CRT -/

/-!
# Adelic approximation

One may prescribe local scalars at one representative `Pad` at each finite
place over the primes in a finite set, with explicit archimedean cost.
-/

section

noncomputable section

open Conjectures.Bsd.ShaAvBridgeV1.RC Real Module
open Filter
namespace Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

variable {p : Nat.Primes}

abbrev padV (K : Amb) (e : Pad p) : AbsoluteValue K ℝ :=
  padAV (padRes K e)

/-- Select one representative per absolute value. -/
def IsRep (K : Amb) (e : Pad p) : Prop :=
  ∃ v : Set.range (padV K (p := p)), e = Classical.choose v.property

theorem exists_rep (K : Amb) (e : Pad p) :
    ∃ e' : Pad p, IsRep K e' ∧ ∀ z ∈ K, ‖e z‖ = ‖e' z‖ := by
  let v : Set.range (padV K (p := p)) := ⟨_, e, rfl⟩
  refine ⟨_, ⟨v, rfl⟩, fun z hz => ?_⟩
  exact congrArg (fun a : AbsoluteValue K ℝ => a ⟨z,hz⟩) (Classical.choose_spec v.property).symm

theorem IsRep.unique {K : Amb} {e e' : Pad p} (he : IsRep K e) (he' : IsRep K e')
    (h : padV K e = padV K e') : e = e' := by
  obtain ⟨v,rfl⟩ := he
  obtain ⟨w,rfl⟩ := he'
  rw [Classical.choose_spec v.property, Classical.choose_spec w.property] at h
  cases Subtype.ext h
  rfl

private lemma cp_norm_add_le_max_p {p : Nat.Primes} (x y : Cp p) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact IsUltrametricDist.norm_add_le_max x y

private lemma cp_norm_nat_unit_p {p : Nat.Primes} {n : ℕ} (hn : ¬ p.val ∣ n) :
    ‖(n : Cp p)‖ = 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact cp_norm_nat_unit.mpr hn

theorem adelic_target (K : Amb) [NumberField K] (S : Finset Nat.Primes)
    (n : Nat.Primes → ℕ) (f : ∀ p : Nat.Primes, Pad p → ℂ)
    (hf : ∀ p ∈ S, ∀ e, IsRep K e → f p e ∈ K ⊔ padQ e) :
    ∃ x : K,
      (∀ p ∈ S, ∀ e : Pad p, IsRep K e →
        ‖e (x - f p e)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p)) ∧
      (∀ p ∉ S, ∀ v : FinEmb K p, ‖v x‖ ≤ 1) ∧
      (∀ σ : Arch K, ‖σ x‖ ≤ exp (adelicCost K + ∑ p ∈ S, n p * log p.val)) := by
  classical
  have exists_y (p : Nat.Primes) (v : AbsoluteValue K ℝ) :
      ∃ y : K, p ∈ S → ∀ e : Pad p, IsRep K e → padV K e = v →
        ‖e (y - f p e)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p) := by
    by_cases hp : p ∈ S
    · by_cases he : ∃ e : Pad p, IsRep K e ∧ padV K e = v
      · obtain ⟨e,her,hev⟩ := he
        have ht : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
        obtain ⟨y,hy⟩ := padApprox K e (hf p hp e her)
          (show 0 < (p.val : ℝ)⁻¹ ^ (n p) by positivity)
        refine ⟨y,fun _ d hdr hdv => ?_⟩
        rw [hdr.unique her (hdv.trans hev.symm)]
        exact hy.le
      · exact ⟨0, fun _ d hdr hdv => (he ⟨d,hdr,hdv⟩).elim⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose y hy using exists_y
  let b : Place K → K := fun
    | .arch _ => 0
    | .fin ⟨p,v⟩ => if p ∈ S then y p (padAV v) else 0
  have hb : ∀ᶠ v in cofinite, b v = 0 := by
    rw [cofinite_place, cofinite_finPlace]
    have hs : ∀ᶠ p in cofinite, p ∉ S := by
      simp [eventually_cofinite]
    filter_upwards [hs] with p hp
    exact fun _ => ite_eq_right hp
  have hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    rintro (σ|⟨p,v⟩) (τ|⟨q,w⟩) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · have h' : p = q := finPlace_prime_eq (v := ⟨p,v⟩) (w := ⟨q,w⟩)
        (by rw [show finPlaceAv ⟨p,v⟩ = finPlaceAv ⟨q,w⟩ from h]; exact fun _ _ => Iff.rfl)
      subst q
      change padAV v = padAV w at h
      simp only [b, h]
  let D : Divisor K := Divisor.arch (adelicCost K + ∑ p ∈ S, n p * log p.val) - modulus K S n
  have hD : adelicCost K ≤ D.deg := by
    have : D.deg = adelicCost K + ∑ p ∈ S, n p * log p.val - ∑ p ∈ S, n p * log p.val := by
      rw [← Divisor.degree_apply, map_sub, Divisor.degree_apply, Divisor.degree_apply,
        Divisor.deg_arch, modulus_deg]
    linarith
  have := placeAPI
  obtain ⟨x, _, hx⟩ := PlaceAPI.approx D hD b hb hb'
  refine ⟨x, fun p hp e he => ?_, fun p hp v => ?_, fun σ => ?_⟩
  · rw [← sub_add_sub_cancel (x : ℂ) (y p (padV K e)) (f p e), map_add]
    refine (cp_norm_add_le_max_p _ _).trans
      (max_le ?_ (hy p _ hp e he rfl))
    have hxp := hx (.fin ⟨p, padRes K e⟩)
    change ‖padRes K e (x - b (.fin ⟨p, padRes K e⟩))‖ ≤
      exp (D (.fin ⟨p, padRes K e⟩)) at hxp
    simp only [b, D, Divisor.sub_apply, Divisor.arch_fin, modulus_fin,
      if_pos hp, zero_sub] at hxp
    rw [exp_neg, exp_nat_mul, exp_log (Nat.cast_pos.mpr p.property.pos), ← inv_pow] at hxp
    exact hxp
  · have hxp := hx (.fin ⟨p, v⟩)
    have hb0 : b (.fin ⟨p, v⟩) = 0 := by simp only [b, if_neg hp]
    have hD0 : D (.fin ⟨p, v⟩) = 0 := by
      simp only [D, Divisor.sub_apply, Divisor.arch_fin, modulus_fin, if_neg hp, sub_zero]
    rw [hb0, sub_zero, hD0, exp_zero] at hxp
    exact hxp
  · have hxp := hx (.arch σ)
    have hb0 : b (.arch σ) = 0 := rfl
    have hD0 : D (.arch σ) = adelicCost K + ∑ p ∈ S, n p * log p.val := by
      simp only [D, Divisor.sub_apply, Divisor.arch_arch, modulus_arch, sub_zero]
    rw [hb0, sub_zero, hD0] at hxp
    exact hxp

end Conjectures.Bsd.ShaAvBridgeV1.SF


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Spec.Uniform -/

/-!
# Uniformizer at all the protected primes
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Spec
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvBridgeV1.RC Ram NumberField

variable (K : Amb) [NumberField K] [hG : IsGalois ℚ K]

lemma rad_eq {p} (e : Pad p) : rad K e = padRadius K p := by
  apply le_antisymm
  · obtain ⟨x,hx⟩ := exists_uniform K e
    rw [← hx.norm]
    exact le_padRadius (padRes K e) (hx.norm.trans_lt rad_lt)
  · obtain ⟨x,hx⟩ := exists_uniform_int (padRes K e)
    rw [← hx]
    exact le_rad (le_loc (x : K).property) (hx.trans_lt padRadius_lt)

lemma simultaneous (S : Finset Nat.Primes) :
    ∃ (w : ℂ) (C : ℝ), w ∈ K ∧
      (∀ p (e : Pad p), ‖e w‖ ≤ 1) ∧
      (∀ p ∈ S, ∀ e : Pad p, ‖e w‖ = padRadius K p) ∧
      ∀ g : AutC, ‖g w‖ ≤ C := by
  choose x hx using exists_uniform_all K
  choose n hn using fun p : Nat.Primes =>
    exists_pow_lt_of_lt_one (padRadius_pos (K:=K) (p:=p)) <|
      inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt : (1:ℝ) < p.val)
  obtain ⟨w, hw, hy, hz⟩ := adelic_target K S n (fun p _ => x p)
    (fun p _ e _ => (le_sup_left : K ≤ K ⊔ padQ e) (x p : K).property)
  have h (p) (hp : p ∈ S) (e : Pad p) : ‖e w‖ = padRadius K p := by
    obtain ⟨d,hd,H⟩ := exists_rep K e
    rw [H w w.property, ← hx p (padRes K d)]
    refine cp_norm_eq_of_sub_lt ?_
    rw [hx]
    change ‖d w - d (x p)‖ < _
    rw [← map_sub]
    exact (hw p hp d hd).trans_lt (hn p)
  refine ⟨w, _, w.property, ?_, h, fun g => hz (embC K g).toRingHom⟩
  intro p e
  by_cases hp : p ∈ S
  · exact ((h p hp e).trans_lt padRadius_lt).le
  · exact hy p hp (padRes K e)

end Conjectures.Bsd.ShaAvBridgeV1.SF.Spec


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Spec.Trinomial -/

/-!
# The small unit trinomial
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Spec
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvBridgeV1.RC Real Polynomial

/-- A root of Xⁿ − (w X + 1). -/
def Root {R : Type*} [CommRing R] (n : ℕ) (w x : R) : Prop :=
  x ^ n = w * x + 1

lemma Root.eq {R : Type*} [CommRing R] {n} {w x : R} (h : Root n w x) :
    x ^ n - 1 = w * x := sub_eq_iff_eq_add.mpr h

lemma Root.map {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    {n} {w x : R} (h : Root n w x) (f : F) :
    Root n (f w) (f x) := by rw [Root, ← map_pow, h, map_add, map_mul, map_one]

variable {n : ℕ} {p : Nat.Primes}

lemma exists_root {w : ℂ} (hw : w ∈ alg) (hn : 1 < n) :
    ∃ x ∈ alg, Root n w x := by
  let a : alg := ⟨w,hw⟩
  have : IsAlgClosed alg := by unfold alg; exact (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X ^ n - (C a * X + 1)) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    · omega
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (by compute_degree!) hn)
  have h : Root n a x := by simpa [Root, IsRoot, sub_eq_zero] using hx
  exact ⟨x,x.property,h.map alg.val⟩

lemma Root.arch {w x : ℂ} (h : Root n w x) (hn : 1 < n) (hw : ‖w‖ + 1 ≤ exp 1 ^ (n-1)) :
    ‖x‖ ≤ exp 1 := by
  by_contra! H
  have hx := (one_lt_exp_iff.mpr zero_lt_one).trans H
  have : ‖x‖ ^ n < ‖x‖ ^ n :=
    calc
      _ ≤ ‖w‖ * ‖x‖ + 1 := by
        rw [← norm_pow, h, ← norm_mul, ← norm_one (α:=ℂ)]
        exact norm_add_le ..
      _ < (‖w‖ + 1) * ‖x‖ := by simpa [add_mul] using hx
      _ ≤ ‖x‖ ^ (n-1) * ‖x‖ := by gcongr; exact hw.trans (by gcongr)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hn.le]
  exact this.false

open IsUltrametricDist
variable {w x y : Cp p}

lemma Root.unit (h : Root n w x) (hn : 1 < n) (hw : ‖w‖ ≤ 1) : ‖x‖ = 1 := by
  have le : ‖w * x‖ ≤ ‖x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hw
  rcases lt_trichotomy 1 ‖x‖ with lo|eq|hi
  · have lt : ‖x‖ < ‖x ^ n‖ := by simpa using pow_lt_pow_right₀ lo hn
    rw [h] at lt
    exact (lt.not_ge ((norm_add_le_max ..).trans (max_le le (by simpa using lo.le)))).elim
  · exact eq.symm
  · have one : ‖x ^ n‖ = ‖(1 : Cp p)‖ :=
      cp_norm_eq_of_sub_lt (by rw [h.eq, norm_one]; exact le.trans_lt hi)
    rw [norm_pow, norm_one] at one
    exact ((pow_lt_one₀ (norm_nonneg _) hi (by omega)).ne one).elim

private lemma geometric (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) (k : ℕ) :
    ∃ z, (x ^ k - y ^ k) * y = z * (x-y) ∧ ‖z - k * y ^ k‖ < 1 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,lt⟩ := ih
    refine ⟨z*x + y^k*y, ?_, ?_⟩
    · rw [pow_succ, pow_succ]
      linear_combination x * hz
    rw [show _ - ((k+1 : ℕ) : Cp p) * y^(k+1) =
        (z - k*y^k) * x + (k*y^k) * (x-y) by push_cast; ring]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rwa [norm_mul, hx, mul_one]
    · rw [norm_mul, norm_mul, norm_pow, hy, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (natCast_mem (cpInt p) k)) h

lemma cp_pow_diff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) (hn : ¬ p.val ∣ n) :
    ‖x ^ n - y ^ n‖ = ‖x-y‖ := by
  obtain ⟨z,hz,lt⟩ := geometric hx hy h n
  have one : ‖(n : Cp p) * y ^ n‖ = 1 := by simp [hy, cp_norm_nat_unit_p hn]
  have norm := (cp_norm_eq_of_sub_lt (lt.trans_eq one.symm)).trans one
  simpa [hy,norm] using congrArg Norm.norm hz

lemma Root.unique (hx : Root n w x) (hy : Root n w y) (h : ‖x-y‖ < 1)
    (hw : ‖w‖ < 1) (hn : 1 < n) (hp : ¬ p.val ∣ n) :
    x = y := by
  by_contra ne
  have eq := cp_pow_diff (hx.unit hn hw.le) (hy.unit hn hw.le) h hp
  rw [hx, hy, add_sub_add_right_eq_sub, ← mul_sub, norm_mul] at eq
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) hw).ne eq

end Conjectures.Bsd.ShaAvBridgeV1.SF.Spec


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Spec.Theta -/

/-!
# Adjoining the unit

We package the quadratic + radical trick by using the trinomial
`Xⁿ − w X − 1`, with n sufficiently large for the house bound, and
coprime to any given primes. At those primes, `w` is a uniformizer,
so the trinomial reduces to Xⁿ−1 and we recover another uniformizer
`w θ = θⁿ−1`.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Spec
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1


open Conjectures.Bsd.ShaAvBridgeV1.RC Ram Real IntermediateField

/-- We can recover a uniformizer. -/
def Opens (K : Amb) (p : Nat.Primes) (θ : ℂ) : Prop :=
  ∃ n : ℕ, ∀ (e : Pad p) (g : AutC), Uniform K e (g θ ^ n - 1)

/-- The extension from K to L does not change the ramification. -/
structure Calm (K L : Amb) (p : Nat.Primes) : Prop where
  le : K ≤ L
  fix : ∀ (e : Pad p), ∀ g ∈ inertia e, Fixes g K → Fixes g L

variable {K L : Amb} {p : Nat.Primes}


lemma Calm.rad_eq (h : Calm K L p) (e : Pad p) : rad L e = rad K e := by
  have H : stab L e = stab K e :=
    (stab_anti h.le).antisymm (fun g => h.fix e g g.property)
  rw [rad,idx,H]; rfl

lemma Calm.opens (h : Calm K L p) {θ} (hθ : Opens K p θ) : Opens L p θ := by
  obtain ⟨n,hn⟩ := hθ
  exact ⟨n, fun e g => ⟨loc_mono h.le (hn e g).mem, (hn e g).norm.trans (h.rad_eq e).symm⟩⟩

lemma Calm.unram (h : Calm K L p) [NumberField K] [NumberField L] : Unram K p → Unram L p := by
  have : Pads := pads
  exact Pads.unram_le (fun e => Pads.localDiff_le (h.fix e))

lemma Calm.cost (h : Calm K L p) [NumberField K] [NumberField L] :
    diffLog L p ≤ diffLog K p := by
  have : Pads := pads
  simpa using diffLog_le (c:=0) (fun e => by simpa using Pads.localDiff_le (h.fix e))

private lemma exponent (S : Finset Nat.Primes) (C : ℝ) :
    ∃ n : ℕ, 1 < n ∧ (∀ p ∈ S, ¬ p.val ∣ n) ∧ C + 1 ≤ exp 1 ^ (n-1) := by
  have he : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C+1) he
  obtain ⟨n,hn,hp⟩ := Nat.exists_infinite_primes (S.sup (fun p => p.val) + N + 1)
  refine ⟨n,hp.one_lt,fun p hs h => ?_, hN.le.trans (pow_le_pow_right₀ he.le (by omega))⟩
  have hb : p.val ≤ S.sup (fun q => q.val) := Finset.le_sup (f := fun q : Nat.Primes => q.val) hs
  have := (Nat.prime_dvd_prime_iff_eq p.property hp).mp h
  omega


lemma fixes_conj {g z : AutC} :
    Fixes (z⁻¹ * g * z) K ↔ ∀ x ∈ K, g (z x) = z x :=
  forall₂_congr (fun _ _ => z.symm_apply_eq)

lemma fixes_hull_iff [NumberField K] {g : AutC} :
    Fixes g (hull K) ↔ ∀ z : AutC, Fixes (z⁻¹ * g * z) K := by
  simp only [fixes_hull, fixes_conj]


lemma theta (K : Amb) [NumberField K] [IsGalois ℚ K] (S : Finset Nat.Primes) :
    ∃ (L : Amb) (_ : NumberField L) (_ : IsGalois ℚ L) (θ : ℂ), K ≤ L ∧ θ ∈ L ∧
      (∀ q (e : Pad q), ‖e θ‖ = 1) ∧ (∀ g : AutC, ‖g θ‖ ≤ exp 1) ∧
      ∀ p ∈ S, Calm K L p ∧ Opens L p θ := by
  have : Pads := pads
  obtain ⟨w,C,hw,hi,hu,hC⟩ := simultaneous K S
  obtain ⟨n,hn,hp,harch⟩ := exponent S C
  obtain ⟨θ,ha,hr⟩ := exists_root (le_alg K hw) hn
  let L := hull (K ⊔ ℚ⟮θ⟯)
  have : NumberField ℚ⟮θ⟯ := numberField_adjoin (Set.finite_singleton _) (by simpa using ha)
  have hKL : K ≤ L := le_sup_left.trans (le_hull _)
  have hθ : θ ∈ L := adjoin_simple_le_iff.mp (le_sup_right.trans (le_hull _))
  have norm (q) (e : Pad q) : ‖e θ‖ = 1 := (hr.map e).unit hn (hi q e)
  refine ⟨L,inferInstance,inferInstance,θ,hKL,hθ,norm,fun g =>
    (hr.map g).arch hn ((add_le_add_left (hC g) _).trans harch), ?_⟩
  intro p hs
  have calm : Calm K L p := by
    refine ⟨hKL,fun e g hg hf => fixes_hull_iff.mpr fun z => ?_⟩
    rw [fixes_sup, fixes_conj, fixes_adjoin]
    refine ⟨fun _ hx => hf _ (map_mem_galois K z hx), ?_⟩
    rintro x (rfl : x = θ)
    refine z.symm_apply_eq.mpr (e.injective ?_)
    refine Root.unique ?_ ((hr.map z).map e) ?_
      ((hu p hs (z.trans e)).trans_lt padRadius_lt) hn (hp p hs)
    · have h := (hr.map z).map g
      rw [hf _ (map_mem_galois K z hw)] at h
      exact h.map e
    · rw [← map_sub]
      exact Pads.residue hg (alg_le_padAlg e ((map_mem_alg z).mpr ha)) (norm p (z.trans e)).le
  refine ⟨calm,n,fun e g =>
    ⟨le_loc (L.sub_mem (L.pow_mem (map_mem_galois L g hθ) n) L.one_mem), ?_⟩⟩
  have h : ‖e (g θ)‖ = 1 := norm p (g.trans e)
  rw [(hr.map g).eq, map_mul, norm_mul, h, mul_one, calm.rad_eq e, rad_eq]
  exact hu p hs (g.trans e)

end Conjectures.Bsd.ShaAvBridgeV1.SF.Spec


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Spec.Closure -/

/-!
# Normal closure of the whole request list
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Spec
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvBridgeV1.RC Ram Real IntermediateField

variable {ι : Type} [Finite ι]
  (F : Amb) [NumberField F] (L : ι → Amb) [∀ i, NumberField (L i)]

def batch : Amb := hull (F ⊔ ⨆ i, L i)

instance : NumberField (batch F L) := by unfold batch; infer_instance
instance : IsGalois ℚ (batch F L) := by unfold batch; infer_instance

omit [Finite ι] [NumberField F] [∀ i, NumberField (L i)] in
lemma base_le : F ≤ batch F L := le_sup_left.trans (le_hull _)

omit [Finite ι] [NumberField F] [∀ i, NumberField (L i)] in
lemma batch_le (i) : L i ≤ batch F L :=
  (le_iSup L i).trans (le_sup_right.trans (le_hull _))

variable {q : Nat.Primes}

lemma batch_bound {r : ℝ} (hF : ∀ e : Pad q, localDiff F e ≤ r)
    (h : ∀ i (e : Pad q), localDiff (L i) e ≤ r) :
    diffLog (batch F L) q ≤ 2*r := by
  obtain ⟨e, _⟩ := padRes_surjective (⊥ : Amb) q
    ((algebraMap ℚ (Cp q)).comp (IntermediateField.botEquiv ℚ ℂ).toRingHom)
  rw [← localDiff_galois _ e]
  have hr := (diff_nonneg ..).trans (hF e)
  by_contra! hbad
  obtain ⟨g,_,hg,hmax⟩ := last_break ((mul_nonneg (by norm_num) hr).trans_lt hbad).ne'
  apply hg
  rw [batch, fixes_hull_iff]
  intro z
  have aux (K : Amb) [NumberField K] (hK : K ≤ batch F L)
      (hk : ∀ d : Pad q, localDiff K d ≤ r) : Fixes (z⁻¹ * g * z) K := by
    have le : K.map z.toRingHom.toRatAlgHom ≤ batch F L := by
      rintro _ ⟨x,hx,rfl⟩
      exact map_mem_galois _ z (hK hx)
    have fix : Fixes g (K.map z.toRingHom.toRatAlgHom) := by
      by_contra nf
      have cost := hmax _ le nf
      rw [localDiff_map] at cost
      exact hbad.not_ge (cost.trans (by gcongr; exact hk _))
    exact fixes_conj.mpr fun x hx => fix _ ⟨x,hx,rfl⟩
  refine fixes_sup.mpr ⟨aux F (base_le ..) hF, fixes_iff_le.mpr (iSup_le fun i => ?_)⟩
  exact fixes_iff_le.mp (aux (L i) (batch_le ..) (h i))

lemma batch_unram (hF : Unram F q) (h : ∀ i, Unram (L i) q) :
    Unram (batch F L) q := by
  have : Pads := pads
  have b := batch_bound F L (fun e => (Pads.unram_iff.mp hF e).le)
    (fun i e => (Pads.unram_iff.mp (h i) e).le)
  rw [mul_zero] at b
  exact Pads.unram_iff.mpr fun e =>
    ((localDiff_galois _ e).le.trans b).antisymm (diff_nonneg ..)

end Conjectures.Bsd.ShaAvBridgeV1.SF.Spec

