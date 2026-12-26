import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Certificate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.TailSplit
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Decode
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Group
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.GroupDefs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Packet
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.PacketStrong
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Polar.Statement
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Scale
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Core
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.EvenFibers
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Match
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.Matrix
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Vec
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Weight
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Statements
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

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

-- OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
section FileBelyiPolynomial
open Polynomial

namespace OAI.NumberTheory.Vojta.Unbounded

namespace Belyi

variable {K : Type*} [Field K] [CharZero K]

private def Solves (S : Set K) : Prop :=
  ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 →
    aeval x f = 0 ∨ aeval x f = 1

private lemma compose {S T : Set K} {f : ℚ[X]} (h : Solves T)
    (hf : 0 < f.natDegree)
    (hs : ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 → aeval x f ∈ T) :
    Solves S := by
  obtain ⟨g, hg, maps⟩ := h
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos hg hf, fun x hx => ?_⟩
  rw [aeval_comp]
  apply maps
  rcases hx with hx | hx
  · exact .inl (hs x (.inl hx))
  rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hx
  exact hx.imp_left fun h => hs x (.inr h)

private lemma exists_exponents {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  let r := (c - a) / (b - c)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_pos.ne'
  have hr : 0 < r.num := Rat.num_pos.mpr (div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨(r.num - 1).toNat, by omega⟩
  have hr' := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne')
    (sub_pos.mpr hcb).ne').mp (show (r.num : ℚ) / r.den = (c - a) / (b - c) from r.num_div_den)
  rw [hn, hm] at hr'
  push_cast at hr'
  exact ⟨m, n, by linear_combination -hr'⟩

variable (K) in

private lemma merge {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ aeval a f = 0 ∧ aeval b f = 0 ∧ aeval c f = 1 ∧
      ∀ x : K, aeval x (derivative f) = 0 →
        x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  obtain ⟨m, n, hmn⟩ := exists_exponents hac hcb
  let d := (c - a) ^ (m + 1) * (c - b) ^ (n + 1)
  have hd : d ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let f := C d⁻¹ * ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1))
  have ha : aeval a f = 0 := by simp [f]
  have hb : aeval b f = 0 := by simp [f]
  have hc : aeval c f = 1 := by simpa [f] using inv_mul_cancel₀ hd
  refine ⟨f, Nat.pos_of_ne_zero (fun h => ?_), ha, hb, hc,
    fun x hx => ?_⟩
  · apply zero_ne_one (α := ℚ)
    rw [← ha, ← hc, eq_C_of_natDegree_eq_zero h, aeval_C, aeval_C]
  · have hlin :
        C ((m : ℚ) + 1) * (X - C b) + C ((n : ℚ) + 1) * (X - C a) =
        C ((m : ℚ) + 1 + (n + 1)) * (X - C c) := by
      have := congrArg C hmn
      simp only [map_mul, map_sub, map_add, map_zero] at this ⊢
      linear_combination this
    have hderiv : derivative f =
        C d⁻¹ * ((C ((m : ℚ) + 1 + (n + 1)) * (X - C c)) *
          ((X - C a) ^ m * (X - C b) ^ n)) := by
      rw [← hlin]
      dsimp only [f]
      rw [derivative_C_mul, derivative_mul, derivative_pow_succ, derivative_pow_succ,
        derivative_X_sub_C, derivative_X_sub_C, pow_succ _ m, pow_succ _ n]
      generalize X - C a = A
      generalize X - C b = B
      ring
    by_contra! h
    refine (show aeval x (derivative f) ≠ 0 from ?_) hx
    rw [hderiv]
    simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
    exact mul_ne_zero (by simpa only [ne_eq, map_eq_zero] using inv_ne_zero hd)
      (mul_ne_zero (mul_ne_zero (by rw [ne_eq, map_eq_zero]; positivity)
        (sub_ne_zero.mpr h.2.2)) (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.1))
          (pow_ne_zero _ (sub_ne_zero.mpr h.2.1))))

private lemma rational_step (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    Solves (algebraMap ℚ K '' S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hbase : ∀ x ∈ S, x = 0 ∨ x = 1
    · refine ⟨X, by simp, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · rcases hbase y hy with rfl | rfl <;> simp
      · simp at hx
    obtain ⟨a, ha, b, hb, c, hc, hac, hcb⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
      push Not at hbase
      obtain ⟨x, hx, hx₀, hx₁⟩ := hbase
      rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
      · exact ⟨_, hx, _, h₁, _, h₀, hx₀, zero_lt_one⟩
      rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
      · exact ⟨_, h₀, _, h₁, _, hx, hx₀, hx₁⟩
      · exact ⟨_, h₀, _, hx, _, h₁, zero_lt_one, hx₁⟩
    obtain ⟨f, hf, hfa, hfb, hfc, crit⟩ := merge K hac hcb
    let T := S.image fun x => aeval x f
    have hcard : T.card < S.card :=
      lt_of_le_of_ne Finset.card_image_le (fun he =>
        (hac.trans hcb).ne (Finset.card_image_iff.mp he ha hb (hfa.trans hfb.symm)))
    have ht : Solves (algebraMap ℚ K '' T) :=
      ih _ (hn ▸ hcard) T (Finset.mem_image.mpr ⟨_, ha, hfa⟩)
        (Finset.mem_image.mpr ⟨_, hc, hfc⟩) rfl
    apply compose ht hf
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, algebraMap ℚ K y = x := by
      rcases hx with hx | hx
      · exact hx
      rcases crit x hx with rfl | rfl | rfl
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hc, rfl⟩
    exact ⟨aeval y f, Finset.mem_image.mpr ⟨_, hy, rfl⟩,
      (aeval_algebraMap_apply K y f).symm⟩

private lemma Solves.mono {S T : Set K} (h : Solves T) (hST : S ⊆ T) :
    Solves S := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x hx => h x (hx.imp_left fun hs => hST hs)⟩

private lemma rational (S : Finset ℚ) : Solves (algebraMap ℚ K '' S) :=
  (rational_step (insert 0 (insert 1 S)) (by simp) (by simp)).mono
    (Set.image_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

variable (K) in

private lemma cover_images {p : ℚ[X]} (hp : p ≠ 0) (f : ℚ[X]) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly ℚ y, minpoly.ne_zero (IsIntegral.of_finite ℚ y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
    have h : g y = aeval x f := rfl
    rw [← h, aeval_algHom_apply, minpoly.aeval, map_zero]

private lemma algebraic_step (S : Finset ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    Solves ((algebraMap ℚ K '' S) ∪ {x | aeval x p = 0}) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing S p with
  | ind n ih =>
    by_cases h : p.natDegree = 0
    · apply (rational S).mono
      rintro x (hx | hx)
      · exact hx
      change aeval x p = 0 at hx
      rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hx
      exact (hp (by rw [eq_C_of_natDegree_eq_zero h, hx, map_zero])).elim
    obtain ⟨q, hq, hqd, hcrit⟩ := cover_images K (derivative_ne_zero.mpr h) p
    let T := insert 0 (S.image fun x => aeval x p)
    have hqd' : q.natDegree < n := hn ▸ hqd.trans_lt (natDegree_derivative_lt h)
    apply compose (ih _ hqd' T q hq rfl) (Nat.pos_of_ne_zero h)
    rintro x ((⟨y, hy, rfl⟩ | hx) | hx)
    · exact .inl ⟨aeval y p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
        (aeval_algebraMap_apply K y p).symm⟩
    · exact .inl ⟨0, Finset.mem_insert_self .., (map_zero _).trans (Eq.symm hx)⟩
    · exact .inr (hcrit x hx)

private lemma algebraic [IsAlgClosure ℚ K] (S : Finset K) :
    Solves (S : Set K) := by
  let p := ∏ x ∈ S, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  apply (algebraic_step ∅ p hp).mono
  intro x hx
  right
  change aeval x (∏ y ∈ S, minpoly ℚ y) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)

private lemma dvd_of_dvd_derivative [IsAlgClosed K] {P d : K[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x, d.IsRoot x → P.IsRoot x) : d ∣ P := by
  classical
  have hder := derivative_ne_zero.mpr hP.ne'
  rw [IsAlgClosed.dvd_iff_roots_le_roots (ne_zero_of_dvd_ne_zero hder hd)
    (ne_zero_of_natDegree_gt hP), Multiset.le_iff_count]
  intro x
  rw [count_roots, count_roots]
  by_cases hxd : d.IsRoot x
  · refine (rootMultiplicity_le_rootMultiplicity_of_dvd hder hd x).trans ?_
    rw [derivative_rootMultiplicity_of_root (h x hxd)]
    exact Nat.sub_le ..
  · rw [rootMultiplicity_eq_zero hxd]
    exact Nat.zero_le _

private lemma dvd_support_pow [IsAlgClosed K] {P E : K[X]}
    (hP : P ≠ 0) (hE : E ≠ 0) (h : P ∣ derivative P * E) :
    P ∣ E ^ P.natDegree := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hP (pow_ne_zero _ hE), Multiset.le_iff_count]
  intro x
  by_cases hx : P.IsRoot x
  · have hx' := (isRoot_of_isRoot_iff_dvd_derivative_mul hP).mpr h x hx
    refine ((Multiset.count_le_card x _).trans (card_roots' P)).trans ?_
    rw [count_roots, le_rootMultiplicity_iff (pow_ne_zero _ hE)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx') _
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

private lemma quotient [IsAlgClosed K] {P d : ℚ[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x : K, aeval x d = 0 → aeval x P = 0) :
    ∃ E : ℚ[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  have hdP : d ∣ P := by
    apply (map_dvd_map' (algebraMap ℚ K)).mp
    apply dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot, eval_map, ← aeval_def]
  obtain ⟨E, hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 : E ≠ 0 := right_ne_zero_of_mul (hE ▸ hP0)
  have hPE : P ∣ derivative P * E := dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E)
  refine ⟨E, hE, (map_dvd_map' (algebraMap ℚ K)).mp ?_⟩
  rw [Polynomial.map_pow, ← natDegree_map (algebraMap ℚ K)]
  apply dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map, ← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hPE

end Belyi

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosure ℚ K]

theorem exists_belyi (S : Finset K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      (∀ x ∈ S, aeval x E = 0) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R, hR, h⟩ := Belyi.algebraic S
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ aeval x (derivative R) = 0) :
      aeval x P = 0 := by
    rcases h x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [natDegree_mul (ne_zero_of_natDegree_gt hR)
      (ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : derivative R ∣ derivative P := by
    unfold P
    rw [derivative_mul, derivative_sub, derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := Belyi.quotient hP hd (fun x hx => hroot x (.inr hx))
  refine ⟨R, E, hR, ?_, hE, hdiv, fun x hx => ?_⟩
  · have hnz := mul_ne_zero_iff.mp (hE ▸ ne_zero_of_natDegree_gt hP)
    rw [hE, natDegree_mul hnz.1 hnz.2, natDegree_derivative] at hPdeg
    omega
  · have := map_dvd (aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hx => pow_ne_zero _ hx this

theorem exists_belyi_small (S : Finset K) :
    ∃ f : K[X], 0 < f.natDegree ∧ ∃ T : Finset K, S ⊆ T ∧
      T.card ≤ f.natDegree + 1 ∧ ∀ x, x ∈ T ↔ f.eval x = 0 ∨ f.eval x = 1 := by
  classical
  obtain ⟨R, E, hR, hE, heq, hdvd, hS⟩ := exists_belyi S
  let T := (E.map (algebraMap ℚ K)).roots.toFinset
  have hT (x) : x ∈ T ↔ aeval x E = 0 := by
    rw [Multiset.mem_toFinset, mem_roots (ne_zero_of_natDegree_gt
      (by rw [natDegree_map, hE]; exact Nat.succ_pos _)), IsRoot, eval_map, ← aeval_def]
  refine ⟨R.map (algebraMap ℚ K), by rwa [natDegree_map], T,
    fun x hx => (hT x).mpr (hS x hx), ?_, fun x => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_map, natDegree_map, hE]
  · rw [hT, eval_map, ← aeval_def, ← sub_eq_zero (b := 1), ← mul_eq_zero,
      ← map_one (aeval (R := ℚ) x), ← map_sub, ← map_mul]
    constructor
    · intro h
      rw [heq, map_mul, h, mul_zero]
    · intro h
      have := map_dvd (aeval x) hdvd
      rw [h, map_pow, zero_dvd_iff] at this
      exact of_not_not fun hx => pow_ne_zero _ hx this

end OAI.NumberTheory.Vojta.Unbounded
end FileBelyiPolynomial

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
section FileTransport
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder

structure Shape (d s : ℕ) where
  wt : Fin (d+1) → Fin (s+1)
  mono : Monotone wt
  onto : Function.Surjective wt

variable {d s : ℕ}

def Shape.jump (S : Shape d s) (r : Root d) : ℕ :=
  (S.wt r.j).val - (S.wt r.i).val

structure Horizontal {R : Type} [CommRing R] (S : Shape d s)
    (g : G d (Polynomial R)) (D : ℕ) : Prop where
  pos : 0 < D
  deg (r : Root d) : (entry g r).natDegree ≤ D
  dvd {A : Type} [CommRing A] (f : R →+* A) (x z : A) (r : Root d) :
    z ^ S.jump r ∣
      entry ((Unitriangular.map (eval₂RingHom f x) g)⁻¹ * Unitriangular.map (eval₂RingHom f (x+z)) g) r

abbrev Reduct (d s p : ℕ) [Fact p.Prime] :=
  G d (W p s (ZMod p))

abbrev Families (d s : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], Packet (G d (W p s (ZMod p))) p

def Families.onInt (P : Families d s) : PacketSys (G d ℤ) :=
  fun p _ => { P p with
    F := fun g => (P p).F (Unitriangular.map (Int.castRingHom _) g)
    left_inv := fun _ => (P p).left_inv _ }

variable [NeZero s]

structure Supports {p : ℕ} [Fact p.Prime] (S : Shape d s)
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (d : ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * d^2 * q * p^d + 1)^(d^3)
  curve : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (d : ℝ)^3) → (d : ℝ)^3 ≤ σ * q →
    ∃ B : Reduct d s p → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (d : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ g D, Horizontal S g D → ∀ (t : W p s (ZMod p)) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
          (∀ v, (w v).eval (W.base t) = P.F (Unitriangular.map (evalRingHom t) g) v b) ∧
          ∀ x (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (W.base x) (w v)).coeff h) ∈ B (Unitriangular.map (evalRingHom x) g)

def Families.Strong (S : Shape d s) (P : Families d s) (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Supports S (P p) a q

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end FileTransport

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
section FileBasic
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (EvenFibers discrepancy)

variable {d s : ℕ} {ι κ : Type}

abbrev Family (d s : ℕ) := HorizontalPacket.Families d s

def Leaks [Fintype ι] {p : ℕ} [Fact p.Prime] {V : Type} (P : Packet V p)
    (x y : ι → V) (M : Matrix ι ι (ZMod p)) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) M)

variable (K : Type) [Field K] [NumberField K]

def RowCost [Fintype κ] (M : Matrix ι κ (𝓞 K)) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (i : ι), ∑ j, v (M i j) ≤ Real.exp h

variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]

abbrev residue {p : ℕ} [Fact p.Prime] (φ : R →+* W p s (ZMod p)) :=
  (W.base.comp φ).comp (algebraMap (𝓞 K) R)

structure Good (P : Family d s) (x y : ι → G d R)
    (M : Matrix ι ι (𝓞 K)) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : M.det ≠ 0
  row : RowCost K M h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p s (ZMod p))
    (g : G d (W p s (ZMod p))),
    Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
      (M.map (residue K φ)) ℓ

def Trip (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop :=
  ∃ M, Good K P x y M h ℓ

structure Ride (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop where
  forward : Trip K P x y h ℓ
  backward : Trip K P y x h ℓ

structure Shuttle (P : Family d s) (x : ι → G d R) (y : κ → G d R) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride K P (x ∘ f) (y ∘ g) h ℓ

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end FileBasic

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
section FileRowCost
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

open Matrix NumberField

variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}

theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)

theorem one [DecidableEq κ] : RowCost K (1 : Matrix κ κ (𝓞 K)) 0 := by
  intro v i
  simp [Matrix.one_apply, apply_ite]

theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost K R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost K (R.submatrix f g) h := by
  intro v t
  exact le_trans (g.sum_comp (fun j => v (R (f t) j))).le (hR v (f t))

theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ (𝓞 K)}
    (hQ : ∀ t, RowCost K (Q t) h) : RowCost K (blockDiagonal Q) h := by
  rintro v ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t v i

theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      simp only [Matrix.mul_apply, map_sum, map_mul (algebraMap (𝓞 K) K), ← map_mul v]
      exact Finset.sum_le_sum fun _ _ => v.1.sum_le _ _
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end
end FileRowCost

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
section FileComposition
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Leaks.reindex {p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : ι → V} {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (t : Leaks P x y M ℓ)
    (e f : κ ≃ ι) :
    Leaks P (x ∘ e) (y ∘ f) (M.submatrix f e) ℓ := by
  have eq :
      discrepancy (P.F ∘ (x ∘ e)) (P.F ∘ (y ∘ f)) (M.submatrix f e) =
        (discrepancy (P.F ∘ x) (P.F ∘ y) M).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [Leaks, Fintype.card_congr e, eq]
  exact LowRank.submatrix t _ _

namespace Good

section

variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}

theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost K R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p))
      (g : G d (W p s (ZMod p))),
      Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
        (R.map (residue K φ)) ℓ) :
    Good K P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd

theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem trans (t : Good K P x y R h ℓ) (u : Good K P y z S h' ℓ') :
    Good K P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ φ g
  unfold Leaks
  rw [Matrix.map_mul, discrepancy_mul _ ((P p).F ∘ (fun i => g * Unitriangular.map φ (y i))), add_mul, add_mul]
  exact (LowRank.mul_left (ht φ g) _).add (LowRank.mul_right (hu φ g) _)

theorem reindex (t : Good K P x y R h ℓ) (e f : κ ≃ ι) :
    Good K P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · change (Matrix.reindex f.symm e.symm R).det ≠ 0
    rw [det_reindex]
    apply mul_ne_zero _ t.det_ne
    exact ((Units.isUnit _).map (Int.castRingHom _)).ne_zero
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ φ g
  exact (ht φ g).reindex e f

theorem blockDiagonal [DecidableEq κ] {B : κ → Matrix ι ι (𝓞 K)}
    {x y : ι × κ → G d A}
    (t : ∀ k, Good K P (fun i => x (i, k)) (fun i => y (i, k)) (B k) h ℓ) :
    Good K P x y (blockDiagonal B) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ φ g
  unfold Leaks
  rw [blockDiagonal_map _ _ (map_zero _), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k φ g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem one [DecidableEq ι] (P : Family d s)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good K P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ φ g
  unfold Leaks
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)

end

theorem leftTranslate {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) (g : G d A) :
    Good K P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ φ a
  simpa only [mul_assoc, map_mul] using ht φ (a * Unitriangular.map φ g)

theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1

end Good

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end FileComposition

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List
section FileList
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}

section

variable {P : Family d s}

namespace Trip

theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩

theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩

theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩

theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

end Trip

namespace Ride

theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩

theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩

theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward

theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩

theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e

theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩

theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩

theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩

end Ride

end

section Translation

variable {P : Family d s}

theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩

theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩

end Translation

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end FileList

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing
section FileReindexing
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}

section

variable {P : Family d s}

theorem Ride.pullback {x y : ι → G d A} (t : Ride K P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride K P (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : Ride K P (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    Ride.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact u.reindex (e.trans (.prodComm _ _))

namespace Shuttle

variable {x : ι → G d A} {y : κ → G d A}

theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride K P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle K P x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact (t.pullback ha).reindex₂ e d

theorem of_ride_self [Nonempty ι] {w : ι → G d A} (t : Ride K P x w h ℓ) :
    Shuttle K P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

theorem of_match [Nonempty ι] (P : Family d s) {w : ι → G d A}
    (hm : Match x w ℓ) :
    Shuttle K P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)

theorem refl [Nonempty ι] (P : Family d s) (x : ι → G d A) :
    Shuttle K P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)

theorem symm (t : Shuttle K P x y h ℓ D) : Shuttle K P y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => (t.ride hd hg hf).symm⟩

theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩

theorem enlarge (t : Shuttle K P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle K P x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩

theorem trans_same {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' D) :
    Shuttle K P x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact (t.ride hd hf ha).trans (u.ride hd ha hg)

theorem trans {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' E) :
    Shuttle K P x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))

end Shuttle

end

theorem Shuttle.leftTranslate {P : Family d s} {x : ι → G d A} {y : κ → G d A}
    (t : Shuttle K P x y h ℓ D) (a : G d A) :
    Shuttle K P (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).leftTranslate a⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end FileReindexing

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
section FileCoefficients
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Witt Filter NumberField

theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩

variable {K : Type*} [Field K]

theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)

theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end FileCoefficients

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
section FileChangeOfRings
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra

variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}

section Integer

variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}

theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z

theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩

theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩

theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩

end Integer

section Localization

variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]

include hu

theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g

theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩

theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩

theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩

end Localization

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end FileChangeOfRings

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
section FileCurves
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {d s : ℕ}

namespace Shape

variable (S : Shape d s)

include S in
lemma le : s ≤ d :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_surjective _ S.onto)

lemma jump_le (r : Root d) : S.jump r ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (S.wt r.j).isLt)

lemma jump_add (r : Root d) (k : r.Mid) :
    S.jump (r.left k) + S.jump (r.right k) = S.jump r := by
  have := S.mono k.property.1.le
  have := S.mono k.property.2.le
  simp only [jump, Root.left_i, Root.left_j, Root.right_i, Root.right_j]
  omega

@[simp] lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega

lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega

end Shape

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}

lemma eval₂_map_curve (g : G d (Polynomial R)) (f : R →+* T) (h : T →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom h x) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map (eval₂RingHom (h.comp f) x) g :=
  entry_ext fun _ => eval₂_map f h x

lemma eval_map_curve (g : G d (Polynomial R)) (f : R →+* T) (x : R) :
    Unitriangular.map (evalRingHom (f x)) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map f (Unitriangular.map (evalRingHom x) g) :=
  entry_ext fun r => by simp

lemma Horizontal.map (hg : Horizontal S g D) (f : R →+* T) :
    Horizontal S (Unitriangular.map (mapRingHom f) g) D where
  pos := hg.pos
  deg r := natDegree_map_le.trans (hg.deg r)
  dvd h x z r := by
    rw [eval₂_map_curve, eval₂_map_curve]
    exact hg.dvd _ _ _ _

lemma eval₂_taylor_curve (g : G d (Polynomial R)) (f : R →+* A) (t : R) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (eval₂RingHom f (x + f t)) g :=
  entry_ext fun _ => by simp [taylor_apply, eval₂_comp]

lemma eval_taylor_curve (g : G d (Polynomial R)) (t x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (evalRingHom (x + t)) g :=
  eval₂_taylor_curve _ _ _ _

lemma Horizontal.translate (hg : Horizontal S g D) (t : R) :
    Horizontal S (Unitriangular.map (taylorAlgHom t).toRingHom g) D where
  pos := hg.pos
  deg r := (natDegree_taylor _ t).trans_le (hg.deg r)
  dvd f x z r := by
    rw [eval₂_taylor_curve, eval₂_taylor_curve, add_right_comm x z]
    exact hg.dvd _ _ _ _

lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp

lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x

lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _

lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end FileCurves

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
section FileLines
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt

theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end FileLines

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.TwoStageTransport
section FileTwoStageTransport
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K]

structure NetworkData (σ : Scale) (N : ℕ) (H : Fin N → ℝ)
    (y : Fin N → Fin σ.n → 𝓞 K) (P : Families d s) (q : ℕ) where
  D : Type
  [fin : Fintype D]
  [side : Nonempty D]
  Minus : Type
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ σ.B
  plus_log : log (Fintype.card Plus) ≤ σ.cmask * σ.B
  start : Minus → G d (𝓞 K)
  hub : Plus → G d (𝓞 K)
  via : Matrix D D (𝓞 K)
  leg : Fin N → Fin σ.n → Matrix D D (𝓞 K)
  feeStart : ℝ
  feeHub : Fin N → ℝ
  via_good : AlgebraicTransport.Good (d := d) (s := s) (R := 𝓞 K) K P (start ∘ minus) (hub ∘ plus) via feeStart (exp (-σ.lam * σ.B))
  leg_good (i : Fin N) (j : Fin σ.n) : AlgebraicTransport.Good (d := d) (s := s) (R := 𝓞 K) K P (hub ∘ plus) (fun x => hub (plus x) * central d (y i j))
    (leg i j) (feeHub i) (exp (-σ.kappa * σ.B))
  cheap (i : Fin N) : feeHub i + feeStart ≤ σ.zeta * σ.gamma / 4 * q * H i

abbrev Network (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (P : Families d s) (q : ℕ) :=
  NetworkData σ σ.N H y P q

instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (a : Network σ H y P q) : Fintype a.D := a.fin
instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (a : Network σ H y P q) : Nonempty a.D := a.side
instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (a : Network σ H y P q) : Fintype a.Minus := a.finMinus
instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (a : Network σ H y P q) : Fintype a.Plus := a.finPlus
instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (a : Network σ H y P q) : Nonempty a.Minus := a.sideMinus
instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (a : Network σ H y P q) : Nonempty a.Plus := a.sidePlus

def Connected (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (shape : Shape d s) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape σ.a q →
    ∃ n : Network σ H y P q, Fintype.card n.D ≤ q ^ e

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end FileTwoStageTransport

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds
section FileErrorBounds
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Cost NumberField HorizontalPacket AlgebraicTransport Filter
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_mul)
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

theorem split_of_leaks {ι I G' : Type} [Fintype ι] {p n : ℕ} [Fact p.Prime]
    {lam κ B : ℝ} {P : Packet G' p}
    {x y : ι → G'} {z : I → Fin n → ι → G'}
    {R : Matrix ι ι (ZMod p)} {S : I → Fin n → Matrix ι ι (ZMod p)}
    (h : Leaks P x y R (Real.exp (-lam * B)))
    (k : ∀ i j, Leaks P y (z i j) (S i j) (Real.exp (-κ * B))) :
    HasSplit lam κ B (fun i j => discrepancy (P.F ∘ x) (P.F ∘ z i j) (S i j * R)) := by
  intro j
  let δ := discrepancy (P.F ∘ x) (P.F ∘ y) R
  let δ' (i : I) := discrepancy (P.F ∘ y) (P.F ∘ z i j) (S i j)
  let L (i : I) := S i j ⊗ₖ (1 : Matrix P.V P.V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (R ⊗ₖ (1 : Matrix P.B P.B (ZMod p)))),
    fun i => discrepancy_mul _ (P.F ∘ y) _ _ _, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left h _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (k i j) _

variable {d s q : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K] {σ : Scale}
    {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}

theorem Network.split (net : Network σ H y P q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => Unitriangular.map red (net.start (net.minus x))))
          ((P p).F ∘ (fun x => Unitriangular.map red (net.hub (net.plus x) * central d (y i j))))
          ((net.leg i j * net.via).map (W.base.comp red))) := by
  filter_upwards [net.via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst red
  have h := hv red
  have k := fun i j => hl i j red
  simp only [Matrix.map_mul]
  exact split_of_leaks h k

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end FileErrorBounds

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
section FileRobustness
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.ABC.Decoder Filter

def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))

def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end FileRobustness

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates
section FileCoordinates
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (Root)

variable {d s : ℕ} {B : Shape d s}

structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq

theorem Slot.ext {x y : Slot B} (h₁ : x.root = y.root) (h₂ : x.idx = y.idx) : x = y := by
  cases x; cases y; simp_all

instance : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩

def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val

def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v

abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}

abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end FileCoordinates

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
section FileNormalForm
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}

def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)

structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where

  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)

  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0

  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B

  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end FileNormalForm

-- OAI.NumberTheory.Vojta.Unbounded.FieldTerms
section FileFieldTerms
section
noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Vojta.Unbounded

def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
end
end
end FileFieldTerms
