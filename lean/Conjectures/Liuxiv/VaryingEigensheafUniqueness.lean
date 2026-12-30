import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hecke eigensheaf uniqueness for varying `D₄` and `E₆` in characteristic zero (Part 4, §13–20, Theorem 20.3)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Part 4 (*Hecke eigensheaves for varying `D₄` and `E₆` in characteristic
zero*), Set-up 13.1 (pp. 165–166), Proposition 16.3 Step 1 (p. 235), Corollary 16.6 (pp. 240–242),
Proposition 19.16 Steps 4 & 6 (pp. 292–294), Proposition 20.2 Steps 7–8 (pp. 301–302), and
**Theorem 20.3(1)–(2)** (p. 303).

This module opens the formalization of Part 4 (used directly in Part 5 §23–24 to construct
Frobenius-equivariant eigensheaves for varying `²E₆`, `³D₄`, `⁶D₄`), establishing:

1. **Varying center-monodromy acyclicity & Hitchin dimension (Set-up 13.1 eq. (13.1) &
   Prop. 16.3 Step 1, pp. 166, 235)**:
   - `e6CenterAct` on `Z(E₆) ≃ ZMod 3` (`ς(x) = -x`, order 2): `ς - 1 = id` is bijective,
     giving trivial invariants (`H⁰(C, Z) = 0`) and trivial coinvariants (`H²(C, Z) = 0`).
   - `d4CenterAct` on `Z(D₄) ≃ ZMod 2 × ZMod 2` (`ς(a, b) = (b, a + b)`, order 3):
     `1 + ς + ς² = 0`, `ς - 1 = ς²` is bijective, acting transitively on the 3 nonzero classes
     `ϖ₁^∨, ϖ₃^∨, ϖ₄^∨`, giving `H⁰(C, Z) = H²(C, Z) = 0`.
   - `prop16_3_step1_D4_order2_has_invariant`: the order-2 swap `(a, b) ↦ (b, a)` fixes `(1, 1) ≠ 0`,
     explaining why `(D₄, C₂)` fails acyclicity and why Theorem 20.3 restricts to `(E₆, C₂)`,
     `(D₄, C₃)`, `(D₄, S₃)` (`VaryingGroupType`).
   - `hitchinDimFormula` & `setup13_1_hitchin_dim_D4_E6`: exact verification of eq. (13.1)
     `dim Hit = ∑ (2j + 1)(g - 1) rank C_j = (g - 1) dim G` (`dim D₄ = 28`, `dim E₆ = 78`).
2. **Exact faithful 1-dimensional vanishing cycles functor `µ` → simplicity & scalar
   endomorphisms (Corollary 16.6, pp. 240–242)**:
   - `cor16_6_one_dim_end_is_scalar`: every `k`-linear endomorphism of a 1-dimensional `k`-vector
     space `V ≃ₗ[k] k` is scalar multiplication by a unique `c : k`.
   - `ExactFaithfulMuData`: genuine exactness/conservativity on monomorphisms (`IsMono ι →
     Function.Injective (muMap ι)` and `Function.Surjective (muMap ι) → IsIso ι`), with NO
     dimension restriction on objects (explicitly tested in `sample_part4_concrete_checks` on
     `k ↪ k²` inside finite-dimensional `ℚ`-vector spaces with `µ = id`).
   - `cor16_6_simple_and_scalar_end`: using `hdim1 : muObj F ≃ₗ[k] k` to establish the
     1-dimensional dichotomy, proves (i) `F` is simple (every monomorphism `ι : F' ↪ F` has
     either `IsZeroObj F'` or `ι` invertible), (ii) every endomorphism of `F` is a unique scalar
     `c • id_F`, and (iii) any two isomorphisms `F' ≃ F` differ by a unique nonzero scalar `c : kˣ`.
3. **Minuscule tensor generation (`2a + 3b = m`) & chain-of-curves oper flag equivalence
   (Prop. 19.16 Steps 4 & 6, pp. 293–294)**:
   - `prop19_16_step4_trivial_in_all_ge_two`: every `m ≥ 2` is of the form `2a + 3b`.
   - `prop19_16_step6_all_oper_flags_iso`: transitivity of `Relation.ReflTransGen` along smooth
     projective curve families (`Prop. 18.2`).
4. **Betti–étale orthogonal vanishing & Theorem 20.3(1)–(2) assembly (Prop. 20.2 Step 8 &
   Thm. 20.3, pp. 301–303)**:
   - `prop20_2_step8_orthogonal_vanishes`: finite étale test skyscrapers kill the orthogonal
     component `F⊥`.
   - `Thm203Data` & `thm20_3_existence_uniqueness_and_equivariance`: complete assembly of both
     Theorem 20.3(1) and Theorem 20.3(2).
-/

namespace Liuxiv.VaryingEigensheafUniqueness

universe u v u₁ u₂

section CenterMonodromyAndHitchin

/-- The three varying `(G, ∆)` pairs of Theorem 20.3 (v2, p. 303):
`(E₆, C₂)`, `(D₄, C₃)`, and `(D₄, S₃)`. -/
inductive VaryingGroupType where
  | E6_C2
  | D4_C3
  | D4_S3
  deriving DecidableEq

/-- Order-2 opposition action `ς(x) = -x` on the center `Z(E₆) ≃ ZMod 3`
(v2 Prop. 16.3 Step 1, p. 235). -/
def e6CenterAct : Equiv.Perm (ZMod 3) where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x

/-- Prop. 16.3 Step 1 for `(E₆, C₂)` (v2, p. 235): `ς` has order 2, `ς - 1 = id` on `ZMod 3`
(since `-2 = 1`), hence `ς - 1` is bijective, yielding trivial invariants (`H⁰(C, Z) = 0`) and
trivial coinvariants (`H²(C, Z) = 0`). -/
theorem prop16_3_step1_E6_center_acyclic :
    (∀ x : ZMod 3, e6CenterAct (e6CenterAct x) = x) ∧
    e6CenterAct ≠ 1 ∧
    (∀ x : ZMod 3, e6CenterAct x - x = x) ∧
    Function.Bijective (fun x : ZMod 3 => e6CenterAct x - x) ∧
    (∀ x : ZMod 3, e6CenterAct x = x → x = 0) ∧
    (∀ y : ZMod 3, ∃ x : ZMod 3, e6CenterAct x - x = y) := by
  have hsub : ∀ x : ZMod 3, e6CenterAct x - x = x := by
    decide
  refine ⟨fun x => neg_neg x, ?_, hsub, ?_, ?_, ?_⟩
  · intro h
    have h1 : e6CenterAct (1 : ZMod 3) = (1 : ZMod 3) :=
      congrFun (congrArg DFunLike.coe h) (1 : ZMod 3)
    exact absurd h1 (by decide)
  · have heq : (fun x : ZMod 3 => e6CenterAct x - x) = id := funext hsub
    rw [heq]
    exact Function.bijective_id
  · decide
  · intro y
    exact ⟨y, hsub y⟩

/-- Order-3 triality action `ς(a, b) = (b, a + b)` on the center `Z(D₄) ≃ ZMod 2 × ZMod 2`
cyclically permuting `(1, 0) ↦ (0, 1) ↦ (1, 1) ↦ (1, 0)` (v2 Prop. 16.3 Step 1, p. 235). -/
def d4CenterAct : Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

/-- Prop. 16.3 Step 1 for `(D₄, C₃)` and `(D₄, S₃)` (v2, p. 235): `ς` has order 3, satisfies
`x + ς(x) + ς²(x) = 0` and `ς(x) - x = ς²(x)`, acts transitively on the three nonzero elements
`(1, 0), (0, 1), (1, 1)`, and `ς - 1` is bijective, yielding `H⁰(C, Z) = H²(C, Z) = 0`. -/
theorem prop16_3_step1_D4_center_acyclic :
    (∀ x : ZMod 2 × ZMod 2, d4CenterAct (d4CenterAct (d4CenterAct x)) = x) ∧
    d4CenterAct ≠ 1 ∧
    (∀ x : ZMod 2 × ZMod 2, x + d4CenterAct x + d4CenterAct (d4CenterAct x) = 0) ∧
    (∀ x : ZMod 2 × ZMod 2, d4CenterAct x - x = d4CenterAct (d4CenterAct x)) ∧
    Function.Bijective (fun x : ZMod 2 × ZMod 2 => d4CenterAct x - x) ∧
    (∀ x : ZMod 2 × ZMod 2, d4CenterAct x = x → x = 0) ∧
    (∀ y : ZMod 2 × ZMod 2, ∃ x : ZMod 2 × ZMod 2, d4CenterAct x - x = y) := by
  have hord : ∀ x : ZMod 2 × ZMod 2, d4CenterAct (d4CenterAct (d4CenterAct x)) = x := by
    decide
  have hsum : ∀ x : ZMod 2 × ZMod 2, x + d4CenterAct x + d4CenterAct (d4CenterAct x) = 0 := by
    decide
  have hsub : ∀ x : ZMod 2 × ZMod 2, d4CenterAct x - x = d4CenterAct (d4CenterAct x) := by
    decide
  have hne : d4CenterAct ≠ 1 := by
    intro h
    have h1 : d4CenterAct ((1, 0) : ZMod 2 × ZMod 2) = ((1, 0) : ZMod 2 × ZMod 2) :=
      congrFun (congrArg DFunLike.coe h) ((1, 0) : ZMod 2 × ZMod 2)
    exact absurd h1 (by decide)
  have hbij : Function.Bijective (fun x : ZMod 2 × ZMod 2 => d4CenterAct x - x) := by
    have heq : (fun x : ZMod 2 × ZMod 2 => d4CenterAct x - x) =
        fun x => d4CenterAct (d4CenterAct x) := funext hsub
    rw [heq]
    exact d4CenterAct.bijective.comp d4CenterAct.bijective
  refine ⟨hord, hne, hsum, hsub, hbij, ?_, ?_⟩
  · decide
  · intro y
    exact ⟨d4CenterAct y, by rw [hsub, hord]⟩

/-- Counterexample showing why `(D₄, C₂)` is excluded from Theorem 20.3 (v2 Prop. 16.3 Step 1,
p. 235): the order-2 swap `(a, b) ↦ (b, a)` on `Z(D₄) ≃ ZMod 2 × ZMod 2` has the nonzero
fixed point `(1, 1) ≠ 0`, so `H⁰(C, Z) ≠ 0`. -/
theorem prop16_3_step1_D4_order2_has_invariant :
    let swap : Equiv.Perm (ZMod 2 × ZMod 2) :=
      { toFun := fun p => (p.2, p.1)
        invFun := fun p => (p.2, p.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    ∃ x : ZMod 2 × ZMod 2, x ≠ 0 ∧ swap x = x :=
  ⟨(1, 1), by decide, rfl⟩

/-- Hitchin base dimension formula `∑_j (2j + 1)(g - 1) · rank C_j` from Set-up 13.1(b)(ix),
eq. (13.1) (v2, p. 166). -/
def hitchinDimFormula (g : ℕ) (exps : List (ℕ × ℕ)) : ℕ :=
  (exps.map fun p => (2 * p.1 + 1) * (g - 1) * p.2).sum

/-- Set-up 13.1 eq. (13.1) for `D₄` (exponents `1, 3, 3, 5`, `dim D₄ = 28`) and `E₆`
(exponents `1, 4, 5, 7, 8, 11`, `dim E₆ = 78`) for every genus `g` (v2, p. 166). -/
theorem setup13_1_hitchin_dim_D4_E6 (g : ℕ) :
    hitchinDimFormula g [(1, 1), (3, 2), (5, 1)] = (g - 1) * 28 ∧
    hitchinDimFormula g [(1, 1), (4, 1), (5, 1), (7, 1), (8, 1), (11, 1)] = (g - 1) * 78 := by
  constructor <;> (simp [hitchinDimFormula]; ring)

end CenterMonodromyAndHitchin

section ExactFaithfulVanishingCycles

/-- Corollary 16.6 linear-algebra core (v2, pp. 240–242): every `k`-linear endomorphism of a
1-dimensional `k`-vector space `V ≃ₗ[k] k` is scalar multiplication by a unique `c : k`. -/
theorem cor16_6_one_dim_end_is_scalar {k : Type u} {V : Type v}
    [Field k] [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] k) (φ : V →ₗ[k] V) :
    ∃! c : k, ∀ v : V, φ v = c • v := by
  let c : k := e (φ (e.symm 1))
  refine ⟨c, ?_, ?_⟩
  · intro v
    have hv : v = (e v) • e.symm 1 := by
      have h1 : e ((e v) • e.symm 1) = e v := by
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
      exact (e.injective h1).symm
    conv_lhs => rw [hv]
    rw [map_smul]
    have hphi : φ (e.symm 1) = c • e.symm 1 := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    rw [hphi, smul_comm, ← hv]
  · intro c' hc'
    have h1 := hc' (e.symm 1)
    have h2 : e (φ (e.symm 1)) = e (c' • e.symm 1) := congrArg e h1
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one] at h2
    exact h2.symm

/-- Exact faithful `k`-linear vanishing cycles functor `µ` on an eigensheaf category,
abstracting Corollary 16.6 (v2, pp. 240–242) with no dimension restriction on objects:
for any monomorphism `ι : A ↪ B`, `µ(ι)` is injective (`exactness`), and if `µ(ι)` is also
surjective then `ι` is an isomorphism (`conservativity` / vanishing of cokernel). -/
structure ExactFaithfulMuData (k : Type u) (Obj : Type u₁) (Hom : Obj → Obj → Type u₂)
    (muObj : Obj → Type v)
    [Field k]
    [∀ A B, AddCommGroup (Hom A B)] [∀ A B, Module k (Hom A B)]
    [∀ A, AddCommGroup (muObj A)] [∀ A, Module k (muObj A)] where
  idHom : ∀ A : Obj, Hom A A
  compHom : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  comp_id : ∀ {A B : Obj} (f : Hom A B), compHom f (idHom A) = f
  id_comp : ∀ {A B : Obj} (f : Hom A B), compHom (idHom B) f = f
  comp_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    compHom (compHom h g) f = compHom h (compHom g f)
  comp_smul_left : ∀ {A B C : Obj} (c : k) (g : Hom B C) (f : Hom A B),
    compHom (c • g) f = c • compHom g f
  muMap : ∀ {A B : Obj}, Hom A B → (muObj A →ₗ[k] muObj B)
  muMap_id : ∀ A : Obj, muMap (idHom A) = LinearMap.id
  muMap_smul : ∀ {A B : Obj} (c : k) (f : Hom A B), muMap (c • f) = c • muMap f
  muMap_faithful : ∀ {A B : Obj} (f g : Hom A B), muMap f = muMap g → f = g
  IsZeroObj : Obj → Prop
  mu_detects_zero : ∀ A : Obj, (∀ v : muObj A, v = 0) → IsZeroObj A
  IsMono : ∀ {A B : Obj}, Hom A B → Prop
  mu_mono_injective : ∀ {A B : Obj} (ι : Hom A B), IsMono ι → Function.Injective (muMap ι)
  mu_mono_iso_of_surjective : ∀ {A B : Obj} (ι : Hom A B), IsMono ι →
    Function.Surjective (muMap ι) →
    ∃ ιInv : Hom B A, compHom ι ιInv = idHom B ∧ compHom ιInv ι = idHom A

/-- Corollary 16.6(1)–(2) (v2, pp. 240–242): if `µ` is exact and faithful and `µ(F) ≃ₗ[k] k`
is 1-dimensional, then:
(1) `F` is simple: for every monomorphism `ι : F' ↪ F`, either `IsZeroObj F'` or `ι` is an
    isomorphism (derived genuinely from the 1-dimensional dichotomy on `µ(F) ≃ₗ[k] k`);
(2) every endomorphism `φ : Hom F F` is a unique scalar multiple `c • idHom F`;
(3) for any object `F'` and any two isomorphisms `α, β : F' ≃ F`,
    there exists a unique `c : kˣ` such that `β = (c : k) • α`. -/
theorem cor16_6_simple_and_scalar_end
    {k : Type u} {Obj : Type u₁} {Hom : Obj → Obj → Type u₂} {muObj : Obj → Type v}
    [Field k]
    [∀ A B, AddCommGroup (Hom A B)] [∀ A B, Module k (Hom A B)]
    [∀ A, AddCommGroup (muObj A)] [∀ A, Module k (muObj A)]
    (D : ExactFaithfulMuData k Obj Hom muObj)
    (F : Obj) (hdim1 : muObj F ≃ₗ[k] k) :
    (∀ {F' : Obj} (ι : Hom F' F), D.IsMono ι →
      D.IsZeroObj F' ∨
        ∃ ιInv : Hom F F', D.compHom ι ιInv = D.idHom F ∧ D.compHom ιInv ι = D.idHom F') ∧
    (∀ φ : Hom F F, ∃! c : k, φ = c • D.idHom F) ∧
    (∀ {F' : Obj} (α β : Hom F' F) (αInv βInv : Hom F F'),
      D.compHom α αInv = D.idHom F →
      D.compHom αInv α = D.idHom F' →
      D.compHom β βInv = D.idHom F →
      D.compHom βInv β = D.idHom F' →
      ∃! c : kˣ, β = (c : k) • α) := by
  have hsimple : ∀ {F' : Obj} (ι : Hom F' F), D.IsMono ι →
      D.IsZeroObj F' ∨
        ∃ ιInv : Hom F F', D.compHom ι ιInv = D.idHom F ∧ D.compHom ιInv ι = D.idHom F' := by
    intro F' ι hmono
    have hinj : Function.Injective (D.muMap ι) := D.mu_mono_injective ι hmono
    by_cases hall : ∀ v : muObj F', hdim1 (D.muMap ι v) = 0
    · left
      apply D.mu_detects_zero F'
      intro v
      have h0 : D.muMap ι v = 0 := by
        apply hdim1.injective
        rw [hall v, map_zero]
      exact hinj (h0.trans (map_zero (D.muMap ι)).symm)
    · right
      obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      apply D.mu_mono_iso_of_surjective ι hmono
      intro w
      refine ⟨(hdim1 w * (hdim1 (D.muMap ι v₀))⁻¹) • v₀, ?_⟩
      apply hdim1.injective
      rw [map_smul, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  have hscalar : ∀ φ : Hom F F, ∃! c : k, φ = c • D.idHom F := by
    intro φ
    obtain ⟨c, hc, huniq⟩ := cor16_6_one_dim_end_is_scalar hdim1 (D.muMap φ)
    refine ⟨c, ?_, ?_⟩
    · apply D.muMap_faithful
      rw [D.muMap_smul, D.muMap_id]
      ext v
      exact hc v
    · intro c' hc'
      apply huniq
      intro v
      have hm : D.muMap φ = c' • LinearMap.id := by
        rw [hc', D.muMap_smul, D.muMap_id]
      exact congrArg (fun L : muObj F →ₗ[k] muObj F => L v) hm
  refine ⟨hsimple, hscalar, ?_⟩
  intro F' α β αInv βInv hα1 hα2 hβ1 hβ2
  obtain ⟨c, hc, hc_uniq⟩ := hscalar (D.compHom β αInv)
  obtain ⟨d, hd, _⟩ := hscalar (D.compHom α βInv)
  have hcd_eq : D.compHom (D.compHom β αInv) (D.compHom α βInv) = D.idHom F := by
    calc D.compHom (D.compHom β αInv) (D.compHom α βInv)
        = D.compHom β (D.compHom αInv (D.compHom α βInv)) := D.comp_assoc _ _ _
      _ = D.compHom β (D.compHom (D.compHom αInv α) βInv) :=
          congrArg (D.compHom β) (D.comp_assoc αInv α βInv).symm
      _ = D.compHom β (D.compHom (D.idHom F') βInv) := by rw [hα2]
      _ = D.compHom β βInv := by rw [D.id_comp]
      _ = D.idHom F := hβ1
  have hcd_one : c * d = 1 := by
    have h1 : (c * d) • D.idHom F = D.idHom F := by
      calc (c * d) • D.idHom F
          = c • (d • D.idHom F) := mul_smul c d _
        _ = c • D.compHom (D.idHom F) (d • D.idHom F) := by rw [D.id_comp]
        _ = D.compHom (c • D.idHom F) (d • D.idHom F) := (D.comp_smul_left _ _ _).symm
        _ = D.compHom (D.compHom β αInv) (D.compHom α βInv) := by rw [← hc, ← hd]
        _ = D.idHom F := hcd_eq
    have h2 : (1 : k) • D.idHom F = D.idHom F := one_smul k _
    obtain ⟨_, _, hu_uniq⟩ := hscalar (D.idHom F)
    exact (hu_uniq (c * d) h1.symm).trans (hu_uniq 1 h2.symm).symm
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcd_one
    exact zero_ne_one hcd_one
  let cu : kˣ := Units.mk0 c hc_ne
  have hβ_eq : β = (cu : k) • α := by
    calc β = D.compHom β (D.idHom F') := (D.comp_id β).symm
      _ = D.compHom β (D.compHom αInv α) := by rw [hα2]
      _ = D.compHom (D.compHom β αInv) α := (D.comp_assoc β αInv α).symm
      _ = D.compHom (c • D.idHom F) α := by rw [hc]
      _ = c • D.compHom (D.idHom F) α := D.comp_smul_left c (D.idHom F) α
      _ = (cu : k) • α := by rw [D.id_comp]; rfl
  refine ⟨cu, hβ_eq, ?_⟩
  intro c' hc'
  apply Units.ext
  apply hc_uniq
  calc D.compHom β αInv = D.compHom ((c' : k) • α) αInv := by rw [hc']
    _ = (c' : k) • D.compHom α αInv := D.comp_smul_left (c' : k) α αInv
    _ = (c' : k) • D.idHom F := by rw [hα1]

end ExactFaithfulVanishingCycles

section OperFlagConnectivityAndBettiEtale

/-- Proposition 19.16 Step 4 (v2, p. 294): every integer `m ≥ 2` can be written as `2a + 3b`,
so the trivial representation occurs in `V_{λ_1} ⊗ ··· ⊗ V_{λ_m}` for minuscule weights `λ_i`
whenever it occurs for `m = 2` (duality) and `m = 3` (the invariant cubic form on the 27-dim
representation of `E₆`, and the invariant trilinear form on the three 8-dim representations of
`Spin₈`). -/
theorem prop19_16_step4_trivial_in_all_ge_two (m : ℕ) (hm : 2 ≤ m) :
    ∃ a b : ℕ, 2 * a + 3 * b = m := by
  by_cases he : m % 2 = 0
  · exact ⟨m / 2, 0, by omega⟩
  · exact ⟨(m - 3) / 2, 1, by omega⟩

/-- Proposition 19.16 Step 6 (v2, p. 294): if any two generic oper flags linked by a smooth
connected projective curve family (`Prop. 18.2`) yield isomorphic perverse eigensheaves, and
any two generic oper flags on `E` are joined by a finite chain of such curve families
(`Prop. 19.14(2)` & `Prop. 19.16(2)`), then any two generic oper flags on `E` yield isomorphic
perverse eigensheaves. -/
theorem prop19_16_step6_all_oper_flags_iso
    {OperFlag : Type u₁} {Obj : Type u₂}
    (attach : OperFlag → Obj)
    (Iso : Obj → Obj → Prop)
    (hIso_refl : ∀ X : Obj, Iso X X)
    (hIso_trans : ∀ {X Y Z : Obj}, Iso X Y → Iso Y Z → Iso X Z)
    (CurveStep : OperFlag → OperFlag → Prop)
    (hprop18_2 : ∀ {f₁ f₂ : OperFlag}, CurveStep f₁ f₂ → Iso (attach f₁) (attach f₂))
    (hprop19_14 : ∀ f₁ f₂ : OperFlag, Relation.ReflTransGen CurveStep f₁ f₂) :
    ∀ f₁ f₂ : OperFlag, Iso (attach f₁) (attach f₂) := by
  intro f₁ f₂
  have hchain := hprop19_14 f₁ f₂
  induction hchain with
  | refl => exact hIso_refl (attach f₁)
  | tail _ hstep ih => exact hIso_trans ih (hprop18_2 hstep)

/-- Proposition 20.2 Step 8 (v2, pp. 301–302): on a smooth affine chart `Y`, if `F⊥` is
orthogonal to all étale sheaves (`Hom(T, F⊥[m]) = 0` for all étale `T`), the finitely many test
skyscrapers `i_j! C` are étale, and vanishing of all `Hom(i_j! C, F⊥[m])` detects `F⊥ = 0`
(via `[AGK+20, §16.2.1]` for nilpotent singular support `SS(F⊥) ⊂ N`), then `F⊥ = 0`. -/
theorem prop20_2_step8_orthogonal_vanishes
    {Shv : Type u₁} {Idx : Type u₂}
    (IsEtale : Shv → Prop)
    (IsZero : Shv → Prop)
    (HomZero : Shv → Shv → Prop)
    (testSkyscraper : Idx → Shv)
    (htest_etale : ∀ j : Idx, IsEtale (testSkyscraper j))
    (Fperp : Shv)
    (horth : ∀ T : Shv, IsEtale T → HomZero T Fperp)
    (hdetect : (∀ j : Idx, HomZero (testSkyscraper j) Fperp) → IsZero Fperp) :
    IsZero Fperp :=
  hdetect (fun j => horth (testSkyscraper j) (htest_etale j))

end OperFlagConnectivityAndBettiEtale

section Theorem203Assembly

/-- Complete Part 4 assembly data for **Theorem 20.3(1)–(2)** (v2, p. 303), explicitly collecting
the Betti-to-étale equivalence (Prop. 20.2), exact faithful vanishing cycles `µ` (Cor. 16.6),
oper-flag existence (Prop. 15.12), oper-flag generation (Prop. 17.10), projective-curve chain
connectivity (Prop. 18.2 + Prop. 19.16), and automorphism pullback `u^* F`. -/
structure Thm203Data (k : Type u) (Obj : Type u₁) (Hom : Obj → Obj → Type u₂)
    (muObj : Obj → Type v) (OperFlag : Type u₁)
    [Field k]
    [∀ A B, AddCommGroup (Hom A B)] [∀ A B, Module k (Hom A B)]
    [∀ A, AddCommGroup (muObj A)] [∀ A, Module k (muObj A)] where
  groupType : VaryingGroupType
  muData : ExactFaithfulMuData k Obj Hom muObj
  IsSimpleEigensheaf : Obj → Prop
  HasNilpotentSS : Obj → Prop
  attach : OperFlag → Obj
  CurveStep : OperFlag → OperFlag → Prop
  F0 : Obj
  F0_dim1 : muObj F0 ≃ₗ[k] k
  F0_simple : (∀ {F' : Obj} (ι : Hom F' F0), muData.IsMono ι →
    muData.IsZeroObj F' ∨
      ∃ ιInv : Hom F0 F', muData.compHom ι ιInv = muData.idHom F0 ∧
        muData.compHom ιInv ι = muData.idHom F') →
    IsSimpleEigensheaf F0
  simple_nilpotent_SS : ∀ F : Obj, IsSimpleEigensheaf F → HasNilpotentSS F
  prop17_10_from_oper : ∀ F : Obj, IsSimpleEigensheaf F →
    ∃ f : OperFlag, ∃ (α : Hom F (attach f)) (αInv : Hom (attach f) F),
      muData.compHom α αInv = muData.idHom (attach f) ∧
      muData.compHom αInv α = muData.idHom F
  prop18_2_curve_iso : ∀ {f₁ f₂ : OperFlag}, CurveStep f₁ f₂ →
    ∃ (α : Hom (attach f₁) (attach f₂)) (αInv : Hom (attach f₂) (attach f₁)),
      muData.compHom α αInv = muData.idHom (attach f₂) ∧
      muData.compHom αInv α = muData.idHom (attach f₁)
  prop19_16_connected : ∀ f₁ f₂ : OperFlag, Relation.ReflTransGen CurveStep f₁ f₂
  pullbackObj : Obj → Obj
  pullback_simple : ∀ F : Obj, IsSimpleEigensheaf F → IsSimpleEigensheaf (pullbackObj F)

/-- **Theorem 20.3(1)–(2)** (v2 Part 4, p. 303):
For `(G, ∆) ∈ {(E₆, C₂), (D₄, C₃), (D₄, S₃)}`, actively invoking `cor16_6_simple_and_scalar_end`
and `prop19_16_step6_all_oper_flags_iso`:
1. `F0` is a simple perverse étale eigensheaf at `ρ` with `HasNilpotentSS F0` and 1-dimensional
   `µ(F0)`, and EVERY simple perverse eigensheaf `F` at `ρ` is isomorphic to `F0`, with the
   isomorphism unique up to a unique nonzero scalar `c : kˣ`.
2. For any curve automorphism pullback `u^* F0`, `u^* F0` is a simple perverse eigensheaf at `ρ`,
   and there exists an isomorphism `F0 ≃ u^* F0` unique up to a unique nonzero scalar `c : kˣ`. -/
theorem thm20_3_existence_uniqueness_and_equivariance
    {k : Type u} {Obj : Type u₁} {Hom : Obj → Obj → Type u₂}
    {muObj : Obj → Type v} {OperFlag : Type u₁}
    [Field k]
    [∀ A B, AddCommGroup (Hom A B)] [∀ A B, Module k (Hom A B)]
    [∀ A, AddCommGroup (muObj A)] [∀ A, Module k (muObj A)]
    (ctx : Thm203Data k Obj Hom muObj OperFlag) :
    ctx.IsSimpleEigensheaf ctx.F0 ∧
    ctx.HasNilpotentSS ctx.F0 ∧
    (∀ F : Obj, ctx.IsSimpleEigensheaf F →
      ∃ (α : Hom F ctx.F0) (αInv : Hom ctx.F0 F),
        ctx.muData.compHom α αInv = ctx.muData.idHom ctx.F0 ∧
        ctx.muData.compHom αInv α = ctx.muData.idHom F ∧
        ∀ (β : Hom F ctx.F0) (βInv : Hom ctx.F0 F),
          ctx.muData.compHom β βInv = ctx.muData.idHom ctx.F0 →
          ctx.muData.compHom βInv β = ctx.muData.idHom F →
          ∃! c : kˣ, β = (c : k) • α) ∧
    (ctx.IsSimpleEigensheaf (ctx.pullbackObj ctx.F0) ∧
      ∃ (γ : Hom (ctx.pullbackObj ctx.F0) ctx.F0) (γInv : Hom ctx.F0 (ctx.pullbackObj ctx.F0)),
        ctx.muData.compHom γ γInv = ctx.muData.idHom ctx.F0 ∧
        ctx.muData.compHom γInv γ = ctx.muData.idHom (ctx.pullbackObj ctx.F0) ∧
        ∀ (δ : Hom (ctx.pullbackObj ctx.F0) ctx.F0) (δInv : Hom ctx.F0 (ctx.pullbackObj ctx.F0)),
          ctx.muData.compHom δ δInv = ctx.muData.idHom ctx.F0 →
          ctx.muData.compHom δInv δ = ctx.muData.idHom (ctx.pullbackObj ctx.F0) →
          ∃! c : kˣ, δ = (c : k) • γ) := by
  have hcor := cor16_6_simple_and_scalar_end ctx.muData ctx.F0 ctx.F0_dim1
  have hF0_simple : ctx.IsSimpleEigensheaf ctx.F0 := ctx.F0_simple hcor.1
  have hF0_ss : ctx.HasNilpotentSS ctx.F0 := ctx.simple_nilpotent_SS ctx.F0 hF0_simple
  let Iso : Obj → Obj → Prop := fun X Y =>
    ∃ (α : Hom X Y) (αInv : Hom Y X),
      ctx.muData.compHom α αInv = ctx.muData.idHom Y ∧
      ctx.muData.compHom αInv α = ctx.muData.idHom X
  have hIso_refl : ∀ X : Obj, Iso X X := fun X =>
    ⟨ctx.muData.idHom X, ctx.muData.idHom X, ctx.muData.comp_id _, ctx.muData.comp_id _⟩
  have hIso_symm : ∀ {X Y : Obj}, Iso X Y → Iso Y X := by
    rintro X Y ⟨α, αInv, h1, h2⟩
    exact ⟨αInv, α, h2, h1⟩
  have hIso_trans : ∀ {X Y Z : Obj}, Iso X Y → Iso Y Z → Iso X Z := by
    rintro X Y Z ⟨α, αInv, hα1, hα2⟩ ⟨β, βInv, hβ1, hβ2⟩
    refine ⟨ctx.muData.compHom β α, ctx.muData.compHom αInv βInv, ?_, ?_⟩
    · calc ctx.muData.compHom (ctx.muData.compHom β α) (ctx.muData.compHom αInv βInv)
          = ctx.muData.compHom β (ctx.muData.compHom α (ctx.muData.compHom αInv βInv)) :=
            ctx.muData.comp_assoc _ _ _
        _ = ctx.muData.compHom β (ctx.muData.compHom (ctx.muData.compHom α αInv) βInv) :=
            congrArg (ctx.muData.compHom β) (ctx.muData.comp_assoc α αInv βInv).symm
        _ = ctx.muData.compHom β (ctx.muData.compHom (ctx.muData.idHom Y) βInv) := by rw [hα1]
        _ = ctx.muData.compHom β βInv := by rw [ctx.muData.id_comp]
        _ = ctx.muData.idHom Z := hβ1
    · calc ctx.muData.compHom (ctx.muData.compHom αInv βInv) (ctx.muData.compHom β α)
          = ctx.muData.compHom αInv (ctx.muData.compHom βInv (ctx.muData.compHom β α)) :=
            ctx.muData.comp_assoc _ _ _
        _ = ctx.muData.compHom αInv (ctx.muData.compHom (ctx.muData.compHom βInv β) α) :=
            congrArg (ctx.muData.compHom αInv) (ctx.muData.comp_assoc βInv β α).symm
        _ = ctx.muData.compHom αInv (ctx.muData.compHom (ctx.muData.idHom Y) α) := by rw [hβ2]
        _ = ctx.muData.compHom αInv α := by rw [ctx.muData.id_comp]
        _ = ctx.muData.idHom X := hα2
  have hall_flags : ∀ f₁ f₂ : OperFlag, Iso (ctx.attach f₁) (ctx.attach f₂) :=
    prop19_16_step6_all_oper_flags_iso ctx.attach Iso hIso_refl hIso_trans
      ctx.CurveStep ctx.prop18_2_curve_iso ctx.prop19_16_connected
  obtain ⟨f0, α0, α0Inv, hα01, hα02⟩ := ctx.prop17_10_from_oper ctx.F0 hF0_simple
  have huniq_all : ∀ F : Obj, ctx.IsSimpleEigensheaf F →
      ∃ (α : Hom F ctx.F0) (αInv : Hom ctx.F0 F),
        ctx.muData.compHom α αInv = ctx.muData.idHom ctx.F0 ∧
        ctx.muData.compHom αInv α = ctx.muData.idHom F ∧
        ∀ (β : Hom F ctx.F0) (βInv : Hom ctx.F0 F),
          ctx.muData.compHom β βInv = ctx.muData.idHom ctx.F0 →
          ctx.muData.compHom βInv β = ctx.muData.idHom F →
          ∃! c : kˣ, β = (c : k) • α := by
    intro F hF
    obtain ⟨f, αf, αfInv, hαf1, hαf2⟩ := ctx.prop17_10_from_oper F hF
    have hIsoF : Iso F ctx.F0 :=
      hIso_trans ⟨αf, αfInv, hαf1, hαf2⟩
        (hIso_trans (hall_flags f f0) (hIso_symm ⟨α0, α0Inv, hα01, hα02⟩))
    obtain ⟨α, αInv, hα1, hα2⟩ := hIsoF
    refine ⟨α, αInv, hα1, hα2, fun β βInv hβ1 hβ2 =>
      hcor.2.2 α β αInv βInv hα1 hα2 hβ1 hβ2⟩
  have hpull_simple : ctx.IsSimpleEigensheaf (ctx.pullbackObj ctx.F0) :=
    ctx.pullback_simple ctx.F0 hF0_simple
  exact ⟨hF0_simple, hF0_ss, huniq_all, hpull_simple, huniq_all _ hpull_simple⟩

/-- Concrete verification of Part 4 algebraic invariants:
(1) genus `g = 2` Hitchin base dimensions `28` (`D₄`) and `78` (`E₆`);
(2) `2a + 3b = 7` and center-monodromy acyclicity on `Z(E₆)` and `Z(D₄)`;
(3) non-vacuity of `ExactFaithfulMuData` on finite-dimensional `k`-vector spaces with `µ = id`:
    the coordinate inclusion `k ↪ k²` is a genuine proper monomorphism (`IsMono ι`,
    `¬ IsZeroObj`, and `ι` is not invertible), confirming that simplicity is not pre-baked
    into `ExactFaithfulMuData`. -/
theorem sample_part4_concrete_checks :
    hitchinDimFormula 2 [(1, 1), (3, 2), (5, 1)] = 28 ∧
    hitchinDimFormula 2 [(1, 1), (4, 1), (5, 1), (7, 1), (8, 1), (11, 1)] = 78 ∧
    (∃ a b : ℕ, 2 * a + 3 * b = 7) ∧
    (e6CenterAct 1 = 2 ∧ d4CenterAct (1, 0) = (0, 1) ∧
      d4CenterAct (0, 1) = (1, 1) ∧ d4CenterAct (1, 1) = (1, 0)) ∧
    (∃ (D : ExactFaithfulMuData ℚ ℕ (fun m n => (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (fun n => Fin n → ℚ))
       (ι : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      D.IsMono ι ∧ ¬ D.IsZeroObj 1 ∧
      ¬ ∃ ιInv : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ),
          D.compHom ι ιInv = D.idHom 2 ∧ D.compHom ιInv ι = D.idHom 1) := by
  refine ⟨by decide, by decide, prop19_16_step4_trivial_in_all_ge_two 7 (by decide),
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  let D : ExactFaithfulMuData ℚ ℕ (fun m n => (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (fun n => Fin n → ℚ) :=
    { idHom := fun _ => LinearMap.id
      compHom := fun g f => g.comp f
      comp_id := fun f => LinearMap.comp_id f
      id_comp := fun f => LinearMap.id_comp f
      comp_assoc := fun h g f => (LinearMap.comp_assoc f g h).symm
      comp_smul_left := fun c g f => LinearMap.smul_comp c g f
      muMap := fun f => f
      muMap_id := fun _ => rfl
      muMap_smul := fun _ _ => rfl
      muMap_faithful := fun _ _ h => h
      IsZeroObj := fun n => ∀ v : Fin n → ℚ, v = 0
      mu_detects_zero := fun _ h => h
      IsMono := fun ι => Function.Injective ι
      mu_mono_injective := fun _ h => h
      mu_mono_iso_of_surjective := fun ι hinj hsurj => by
        let e := Equiv.ofBijective ι ⟨hinj, hsurj⟩
        have he_apply : ∀ u, ι u = e u := fun _ => rfl
        let ιInv : (Fin _ → ℚ) →ₗ[ℚ] (Fin _ → ℚ) :=
          { toFun := e.symm
            map_add' := fun x y => hinj (by
              rw [ι.map_add, he_apply, he_apply, he_apply,
                e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])
            map_smul' := fun c x => hinj (by
              change ι (e.symm (c • x)) = ι (c • e.symm x)
              rw [ι.map_smul, he_apply, he_apply,
                e.apply_symm_apply, e.apply_symm_apply]) }
        refine ⟨ιInv, ?_, ?_⟩
        · exact LinearMap.ext fun x => e.apply_symm_apply x
        · exact LinearMap.ext fun x => e.symm_apply_apply x }
  let ι : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 0, 0]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp }
  refine ⟨D, ι, ?_, ?_, ?_⟩
  · intro u v huv
    ext i
    fin_cases i
    have h0 := congrFun huv 0
    simpa [ι] using h0
  · intro h0
    have h1 := congrFun (h0 (fun _ => (1 : ℚ))) 0
    exact one_ne_zero h1
  · rintro ⟨ιInv, h1, _⟩
    have hval := congrArg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![0, 1] 1) h1
    change (ι (ιInv ![0, 1])) 1 = (![0, 1] : Fin 2 → ℚ) 1 at hval
    simp [ι] at hval

end Theorem203Assembly

end Liuxiv.VaryingEigensheafUniqueness
