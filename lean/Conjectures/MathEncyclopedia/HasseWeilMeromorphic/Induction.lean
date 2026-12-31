import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Products
import GaussianModel.Corollaries.Primes.ExplicitFormula
-- SPDX-License-Identifier: Apache-2.0

/-! Induction to the rational ground field.

The cycle computation adapts GaussianModel.Corollaries.Primes.ExplicitFormula
from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451, anonymous,
Apache-2.0. Here the input to induction is a global meromorphic continuation
for the induced representation on the ambient group.
-/
noncomputable section
namespace HWContinuation
open GaussianFoundations GaussianFoundations.Zeros Filter LanglandsGroupTheory LanglandsGroupTheory.Forms Matrix
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)
open Automorphic (ind)
open Automorphic.Curve (real_mem)
open ModelCorollaries.Statement
variable {Z : Flow} {E : Type} [Field E] [NumberField E] {L : Lin} [World L]
  {Θ : Integers.Theta L} {K : Integers.Cover Θ Z} {Λ : Labels K E}
  {d : ℕ} {α : Place E → Multiset ℂ}

def rationalFamily (θ : Nat.Primes → Z) (σ : URep Z) : EulerFamily := fun p s =>
  (Forms.euler (σ.hom (θ p)).charpoly.roots ((p : ℂ) ^ (-s)))⁻¹

def OverRationals (θ : Nat.Primes → Z) : Prop := ∀ σ : URep Z, Continues (rationalFamily θ σ)

variable [Integers.Large L]

theorem induction (A : OverRationals (frob K)) {ρ : Rep Λ.group d}
    (h : Corresponds Λ ρ α) (flow : ∀ t, ρ ⟨_, real_mem Λ.isOpen t⟩ = 1) :
    Continues (packet α) := by
  obtain ⟨σ, -, (char : σ.char = ind fun g => (ρ g).1.trace), -⟩ := Automorphic.Curve.exists_induced Λ.isOpen (mat ρ) (continuous_subtype_val.comp ρ.2)
    (mat_inv ρ) fun t => congrArg Subtype.val (flow t)
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  refine (A σ).congr ?_
  filter_upwards [Λ.cycles, eventually_primesAbove.2 h] with p cycles h
  funext s
  unfold rationalFamily packet
  have fr := isFrobenius_frob K p
  generalize frob K p = θ at fr ⊢
  obtain ⟨g, bij, u⟩ := cycles θ fr
  choose u val cls using u
  have pow v : ((g v)⁻¹ * θ * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := θ)
  have sums v (j : ℕ) : (ρ (u v ^ j)).1.trace = powerSum (α v) j :=
    (h v v.2).2 _ ⟨cls v, p, _, v.2, by simpa using fr.conj (g v)⁻¹, (pow v).symm⟩ ▸ Forms.trace_pow (mat ρ) (u v) j
  choose t sum prod using fun v => exists_roots (primeDegree_pos v) (α v)
  have trace (j : ℕ) : σ.char (θ ^ j) = ∑ v ∈ primesAbove E p, powerSum (t v) j := by
    rw [char, Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => primeDegree_pos _) pow
      (by rintro w _ rfl; exact ⟨w.2, rfl⟩) (isChar_mat ρ).map_conj (j := j) (u := θ ^ j) (.refl _), ← (primesAbove E p).sum_coe_sort]
    simp only [sums, sum]
  have roots : (σ.hom θ).charpoly.roots = ∑ v ∈ primesAbove E p, t v := Motives.Arithmetic.eq_of_power_sums fun j =>
    (Forms.trace_pow σ.hom θ j).symm.trans ((trace j).trans (map_sum (AddMonoidHom.mk' (powerSum · j) (powerSum_add · · j)) t _).symm)
  rw [roots]
  have split (s : Finset (Place E)) x : Forms.euler (∑ v ∈ s, t v) x = ∏ v ∈ s, Forms.euler (t v) x := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, euler_add, ih]
  rw [split, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v k => ?_
  rw [prod, factor, show v.asIdeal.absNorm = _ from pnorm_eq_pow k, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
    Multiset.prod_map_inv]; rfl

end HWContinuation
