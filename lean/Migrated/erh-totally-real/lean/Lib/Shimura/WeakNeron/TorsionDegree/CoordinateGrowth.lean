import Lib.Shimura.WeakNeron.ProperTorsion.FiniteKernel
import Mathlib.RingTheory.NoetherNormalization

/-! # Polynomial growth of functions on a smooth affine chart

Noether normalization in dimension `g` embeds the coordinate algebra as a finite
module over a polynomial subalgebra in `g` variables. Multiplication by each given
coordinate raises the degrees in a fixed finite generating family by a bounded amount.
This is the upper estimate in the degree argument for multiplication on a proper group.
-/

noncomputable section
namespace New.WeakNeron.TorsionDegree

namespace DegreeGrowth

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

def boxSpan (K : Type) {B : Type} [Field K] [CommRing B] [Algebra K B] {s n : ℕ}
    (y : Fin s → B) (b : Fin n → B) (D : ℕ) : Submodule K B :=
  Submodule.span K (Set.range fun al : (Fin s → Fin (D + 1)) × Fin n =>
    (∏ i, y i ^ (al.1 i : ℕ)) * b al.2)

theorem mem_boxSpan {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D : ℕ) (a : Fin s → ℕ)
    (ha : ∀ i, a i ≤ D) (l : Fin n) : (∏ i, y i ^ a i) * b l ∈ boxSpan K y b D :=
  Submodule.subset_span ⟨(fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, l), rfl⟩

theorem finrank_boxSpan_le {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D : ℕ) :
    Module.finrank K (boxSpan K y b D) ≤ (D + 1) ^ s * n := by
  have := finrank_range_le_card (R := K) (fun al : (Fin s → Fin (D + 1)) × Fin n =>
    (∏ i, y i ^ (al.1 i : ℕ)) * b al.2)
  refine le_trans this ?_
  simp

instance finite_boxSpan {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D : ℕ) :
    Module.Finite K (boxSpan K y b D) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

theorem monomial_mul_mem {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D d : ℕ) (a : Fin s → ℕ)
    (ha : ∀ i, a i ≤ d) {x : B} (hx : x ∈ boxSpan K y b D) :
    (∏ i, y i ^ a i) * x ∈ boxSpan K y b (D + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c, l⟩, rfl⟩ := hx
    have h := mem_boxSpan (K := K) y b (D + d) (fun i => (c i : ℕ) + a i)
      (fun i => add_le_add (Nat.le_of_lt_succ (c i).2) (ha i)) l
    simp only [pow_add, Finset.prod_mul_distrib] at h
    convert h using 1
    ring
  | zero => simp
  | add x z _ _ hx hz => rw [mul_add]; exact add_mem hx hz
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem boxSpan_mono {s n : ℕ} (y : Fin s → B) (b : Fin n → B) {D E : ℕ} (h : D ≤ E) :
    boxSpan K y b D ≤ boxSpan K y b E := by
  intro x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using monomial_mul_mem y b D d (fun _ => 0) (fun _ => Nat.zero_le _) hx

theorem exists_aeval_mul_mem {s n : ℕ} (y : Fin s → B) (b : Fin n → B)
    (p : MvPolynomial (Fin s) K) {x : B} (hx : ∃ D, x ∈ boxSpan K y b D) :
    ∃ D, MvPolynomial.aeval y p * x ∈ boxSpan K y b D := by
  induction p using MvPolynomial.induction_on'' with
  | C a =>
    obtain ⟨D, hD⟩ := hx
    refine ⟨D, ?_⟩
    rw [MvPolynomial.aeval_C, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hD
  | monomial_add a c f _ _ h1' h2 =>
    obtain ⟨D1, h1⟩ := h2
    obtain ⟨D2, h2⟩ := h1'
    refine ⟨max D1 D2, ?_⟩
    rw [map_add (f := _), add_mul]
    exact add_mem (boxSpan_mono y b (le_max_left _ _) h1) (boxSpan_mono y b (le_max_right _ _) h2)
  | mul_X p i h =>
    obtain ⟨D, hD⟩ := h
    refine ⟨D + 1, ?_⟩
    have := monomial_mul_mem y b D 1 (Pi.single i 1)
      (fun j => by by_cases hj : j = i <;> simp [hj]) hD
    have e : ∏ j, y j ^ (Pi.single i 1 : Fin s → ℕ) j = y i := by
      rw [Finset.prod_eq_single i] <;> simp +contextual
    rw [e] at this
    rw [map_mul, MvPolynomial.aeval_X]
    convert this using 1
    ring

theorem mul_mem_boxSpan {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D d : ℕ) (z : B)
    (hz : ∀ l, z * b l ∈ boxSpan K y b d) {x : B} (hx : x ∈ boxSpan K y b D) :
    z * x ∈ boxSpan K y b (d + D) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c, l⟩, rfl⟩ := hx
    have h := monomial_mul_mem y b d D (fun i => (c i : ℕ))
      (fun i => Nat.le_of_lt_succ (c i).2) (hz l)
    convert h using 1
    ring
  | zero => simp
  | add x z _ _ hx hz => rw [mul_add]; exact add_mem hx hz
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem pow_mul_mem_boxSpan {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D d : ℕ) (z : B)
    (hz : ∀ l, z * b l ∈ boxSpan K y b d) (k : ℕ) {x : B} (hx : x ∈ boxSpan K y b D) :
    z ^ k * x ∈ boxSpan K y b (k * d + D) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := mul_mem_boxSpan y b _ d z hz ih
    rw [show (k + 1) * d + D = d + (k * d + D) by ring, show z ^ (k + 1) * x = z * (z ^ k * x) by ring]
    exact this

theorem prod_mul_mem_boxSpan {s n : ℕ} (y : Fin s → B) (b : Fin n → B) (D d : ℕ) {I : Type}
    (r : I → B) (hr : ∀ i l, r i * b l ∈ boxSpan K y b d) (S : Finset I) (a : I → ℕ) {x : B}
    (hx : x ∈ boxSpan K y b D) :
    (∏ i ∈ S, r i ^ a i) * x ∈ boxSpan K y b ((∑ i ∈ S, a i) * d + D) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hx
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, _root_.mul_assoc, add_mul, add_assoc]
    exact pow_mul_mem_boxSpan y b _ d (r i) (hr i) (a i) ih

theorem upper {s n m : ℕ} (y : Fin s → B) (b : Fin n → B)
    (hall : ∀ x : B, ∃ D, x ∈ boxSpan K y b D) (r : Fin m → B) :
    ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t →
      Module.finrank K ((MvPolynomial.restrictTotalDegree (Fin m) K t).map
        (MvPolynomial.aeval r : MvPolynomial (Fin m) K →ₐ[K] B).toLinearMap) ≤ C * t ^ s := by
  choose f hf using hall
  obtain ⟨d, hd⟩ : ∃ d, ∀ il : Fin m × Fin n, f (r il.1 * b il.2) ≤ d :=
    (Set.finite_range fun il : Fin m × Fin n => f (r il.1 * b il.2)).bddAbove.imp
      fun d hd il => hd ⟨il, rfl⟩
  have hr : ∀ i l, r i * b l ∈ boxSpan K y b d := fun i l =>
    boxSpan_mono y b (hd (i, l)) (hf _)
  refine ⟨n * (d + f 1 + 1) ^ s, fun t ht => ?_⟩
  have hle : (MvPolynomial.restrictTotalDegree (Fin m) K t).map
        (MvPolynomial.aeval r : MvPolynomial (Fin m) K →ₐ[K] B).toLinearMap ≤
        boxSpan K y b (t * d + f 1) := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p.totalDegree ≤ t := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp
    set_option synthInstance.maxHeartbeats 100000 in
      rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := prod_mul_mem_boxSpan y b (f 1) d r hr a.support a (hf 1)
    have h2 : ∑ i ∈ a.support, a i ≤ t := (MvPolynomial.le_totalDegree ha).trans hp'
    rw [AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    rw [_root_.mul_one] at h1
    exact boxSpan_mono y b (by gcongr) h1
  refine (Submodule.finrank_mono hle).trans ((finrank_boxSpan_le y b _).trans ?_)
  rw [mul_comm, _root_.mul_assoc, ← mul_pow]
  gcongr
  nlinarith

end DegreeGrowth

/-- The space of polynomials of degree at most `t` on a finite-type affine domain
of transcendence degree `g` has dimension bounded by a constant times `t ^ g`. -/
theorem polynomial_growth_upper (K B : Type) [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    (m g : ℕ) (r : Fin m → B)
    (hr : Function.Surjective (MvPolynomial.aeval r : MvPolynomial (Fin m) K →ₐ[K] B))
    (hg : Algebra.trdeg K B = g) : ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t →
      Module.finrank K ((MvPolynomial.restrictTotalDegree (Fin m) K t).map
        (MvPolynomial.aeval r : MvPolynomial (Fin m) K →ₐ[K] B).toLinearMap) ≤ C * t ^ g := by
  have : Algebra.FiniteType K B := Algebra.FiniteType.of_surjective _ hr
  obtain ⟨s, φ, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg K B
  let : Algebra (MvPolynomial (Fin s) K) B := φ.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin s) K) B :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite (MvPolynomial (Fin s) K) B := hfin
  have : FaithfulSMul (MvPolynomial (Fin s) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s = g := by
    have h := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := B)
    rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, hg] at h
    simpa using h
  subst hs
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) K) (M := B)
  have hall : ∀ x : B, ∃ D, x ∈ DegreeGrowth.boxSpan K (fun i => φ (MvPolynomial.X i)) b D := by
    intro x
    have hx : x ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range b) := hb ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact ⟨0, by simpa using DegreeGrowth.mem_boxSpan (K := K) (fun i => φ (MvPolynomial.X i)) b 0 (fun _ => 0) (fun _ => le_rfl) l⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x z _ _ h1 h2 =>
      obtain ⟨D1, h1⟩ := h1
      obtain ⟨D2, h2⟩ := h2
      exact ⟨max D1 D2, add_mem (DegreeGrowth.boxSpan_mono _ b (le_max_left _ _) h1)
        (DegreeGrowth.boxSpan_mono _ b (le_max_right _ _) h2)⟩
    | smul p x _ hx =>
      have h := DegreeGrowth.exists_aeval_mul_mem _ b p hx
      have e : MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) = φ :=
        (MvPolynomial.aeval_unique φ).symm
      rwa [e] at h
  exact DegreeGrowth.upper _ b hall r

end New.WeakNeron.TorsionDegree
