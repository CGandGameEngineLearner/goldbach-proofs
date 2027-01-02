import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.PolynomialAveraging
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Forms
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Instability

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/ReductiveGroups.lean bdef374ed18a79114a8bdc1a6431f5936e9dfb414e12dfbcb7d2e875d2f46a2d
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section PINorm

/-!
A finite-kernel descent argument for polynomial averaging.
Products over a fibre are taken before taking Frobenius powers. This does
not use division by the kernel order, which can vanish in the field.
-/

noncomputable section
namespace PIIntegral100.Norm
open MvPolynomial
open scoped Classical

variable {K : Type} [Field K] {G L : Type} {I J : Type}

def window (c : G → I → K) (s : Finset (MvPolynomial I K)) : Submodule K (G → K) :=
  Submodule.span K ((fun p g => eval (c g) p) '' (s : Set _))

lemma regular {c : G → I → K} {s : Finset (MvPolynomial I K)} {f : G → K}
    (hf : f ∈ window c s) : RegOn c f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨p,_,rfl⟩ := h
    exact ⟨p,fun _ => rfl⟩
  | zero => exact ⟨0, fun _ => (map_zero _).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun x => by rw [Pi.add_apply,hp,hq,map_add]⟩
  | smul t a _ ha =>
    obtain ⟨p,hp⟩ := ha
    exact ⟨C t*p,fun x => by rw [Pi.smul_apply,smul_eq_mul,hp,map_mul,eval_C]⟩

lemma bind_eval (x : I → K) (h : J → MvPolynomial I K) (q : MvPolynomial J K) :
    eval x (bind₁ h q) = eval (fun j => eval x (h j)) q := by
  simpa only [aeval_eq_eval] using aeval_bind₁ x h q

lemma left_regular {n : ℕ} {H : Subgroup (MatG n K)}
    {f : H → K} (hf : RegOn (fun h : H => coord h.val) f) (u : H) :
    RegOn (fun h : H => coord h.val) (fun h => f (u*h)) := by
  obtain ⟨q,hq⟩ := hf
  let A : Slot n → MvPolynomial (Slot n) K := fun i =>
    if i.1 then ∑ j, C (u.val.val i.2.1 j) * X (true,j,i.2.2)
    else ∑ j, X (false,i.2.1,j) * C ((u.val⁻¹).val j i.2.2)
  refine ⟨bind₁ A q, fun h => ?_⟩
  change f (u*h) = eval (coord h.val) (bind₁ A q)
  rw [hq, bind_eval]
  have hx : (fun j => eval (coord h.val) (A j)) = coord (u*h).val := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b <;> simp [A,coord,mul_inv_rev,Matrix.mul_apply]
  rw [hx]

variable [Group G] [Group L] (ρ : G →* L) [Fintype ρ.ker]

def norm (f : G → K) (x : G) : K := ∏ k : ρ.ker, f (k.val * x)

lemma norm_fiber (f : G → K) (x y : G) (he : ρ x = ρ y) : norm ρ f x = norm ρ f y := by
  let a : ρ.ker := ⟨x*y⁻¹, by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]⟩
  have h := Equiv.prod_comp (Equiv.mulRight a) (fun k : ρ.ker => f (k.val * y))
  simp only [Equiv.coe_mulRight,Subgroup.coe_mul,a,mul_assoc,inv_mul_cancel,mul_one] at h
  exact h

lemma norm_regular {c : G → I → K} (f : G → K)
    (h : ∀ u, RegOn c (fun x => f (u*x))) : RegOn c (norm ρ f) := by
  choose P hP using h
  refine ⟨∏ k : ρ.ker, P k.val,fun x => ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ => hP _ _

lemma norm_fg (V : Submodule K (G → K)) (hV : V.FG) :
    (Submodule.span K ((norm ρ) '' (V : Set (G → K)))).FG := by
  let T (u : ρ.ker) := LinearMap.funLeft K K (fun x : G => u.val * x)
  let B (u : ρ.ker) := V.map (T u)
  have h (s : Finset ρ.ker) : (∏ k ∈ s, B k).FG ∧
      ∀ f ∈ V, (∏ k ∈ s, T k f) ∈ ∏ k ∈ s, B k := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact ⟨Submodule.fg_of_isUnit isUnit_one,fun _ _ => by
        rw [Finset.prod_empty]; exact Submodule.one_le.mp le_rfl⟩
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk]
      refine ⟨(hV.map (T k)).mul ih.1,fun f hf => ?_⟩
      rw [Finset.prod_insert hk]
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hf) (ih.2 f hf)
  apply (h Finset.univ).1.of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  have he : norm ρ f = ∏ k, T k f := by
    funext x
    rw [Finset.prod_apply]
    rfl
  rw [he]
  exact (h Finset.univ).2 f hf

variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Group G] in
lemma uniform (d : G → J → K) (s : Set (G → K)) (hs : (Submodule.span K s).FG)
    (hd : ∀ f ∈ s, ∃ r : ℕ, RegOn d (fun x => f x ^ (p^r))) :
    ∃ (r : ℕ) (t : Finset (MvPolynomial J K)), ∀ f ∈ s,
      (fun x => f x ^ (p^r)) ∈ window d t := by
  obtain ⟨u,hu,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp hs
  choose r q hq using fun a : u => hd a.val (hu a.property)
  let N := Finset.univ.sup r
  let P (a : u) := q a ^ (p ^ (N - r a))
  let t := Finset.univ.image P
  refine ⟨N,t,?_⟩
  intro f hf
  have hf' : f ∈ Submodule.span K (u : Set (G → K)) := by
    rw [← hspan]
    exact Submodule.subset_span hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem f h =>
    let a : u := ⟨f,h⟩
    apply Submodule.subset_span
    refine ⟨P a, Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩,?_⟩
    funext x
    have he : r a ≤ N := Finset.le_sup (f := r) (Finset.mem_univ a)
    change eval (d x) (P a) = (a.val x) ^ (p ^ N)
    unfold P
    rw [map_pow,← hq,← pow_mul,← pow_add,Nat.add_sub_of_le he]
  | zero =>
    have e : (fun x => (0 : G → K) x ^ (p ^ N)) = 0 := by
      funext x
      exact zero_pow (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
    rw [e]
    exact Submodule.zero_mem _
  | add f g _ _ h k =>
    have e : (fun x => (f+g) x ^ (p ^ N)) =
        (fun x => f x ^ (p ^ N)) + (fun x => g x ^ (p ^ N)) :=
      funext fun x => add_pow_char_pow (f x) (g x) p N
    rw [e]
    exact Submodule.add_mem _ h k
  | smul a f _ h =>
    have e : (fun x => (a • f) x ^ (p ^ N)) = a^(p^N) • (fun x => f x ^ (p ^ N)) :=
      funext fun x => mul_pow a (f x) _
    rw [e]
    exact Submodule.smul_mem _ _ h

theorem lift_norm {c : G → I → K} {d : G → J → K}
    (hd : PLift d)
    (hdesc : ∀ f : G → K, RegOn c f →
      (∀ x y, ρ x = ρ y → f x = f y) → ∃ r : ℕ, RegOn d (fun x => f x ^ (p ^ r)))
    (hl : ∀ f : G → K, RegOn c f → ∀ u : G, RegOn c (fun x => f (u*x))) :
    PLift c := by
  intro s
  let V := window c s
  have hV : V.FG := Submodule.fg_span (s.finite_toSet.image _)
  have hdesc' : ∀ f ∈ (norm ρ) '' (V : Set (G → K)),
      ∃ r : ℕ, RegOn d (fun x => f x ^ (p ^ r)) := by
    rintro _ ⟨f,hf,rfl⟩
    exact hdesc _ (norm_regular ρ f (hl f (regular hf))) (norm_fiber ρ f)
  obtain ⟨N,t,ht⟩ := uniform p d _ (norm_fg ρ V hV) hdesc'
  obtain ⟨P,h0,h1,hP⟩ := hd t
  let A (x : G) : MvPolynomial G K := (∏ k : ρ.ker, X (k.val*x)) ^ (p ^ N)
  have hv (f : G → K) : eval f (bind₁ A P) = eval (fun x => norm ρ f x ^ (p ^ N)) P := by
    simp only [bind_eval,A,map_pow,map_prod,eval_X,norm]
  refine ⟨bind₁ A P,?_,?_,?_⟩
  · rw [hv]
    have hne : p ^ N ≠ 0 := pow_ne_zero N (Fact.out : p.Prime).ne_zero
    simpa [norm, zero_pow hne] using h0
  · rw [hv]
    simpa [norm] using h1
  intro f hf h
  rw [hv,hv]
  have hm := hP _ (ht _ ⟨f,hf,rfl⟩) h
  simpa only [norm,mul_assoc] using hm

end PIIntegral100.Norm
end

end PINorm

section SSInsepAlgebra

/-! Descent along a morphism of affine varieties whose fibres are separated
by a given family of functions. The tensor square measures the difference
of the two pullbacks. -/
noncomputable section
namespace PIIntegral100.SS

open scoped TensorProduct

section Nullstellensatz

variable {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A]

theorem nilpotent_of_vanishes (x : A) (h : ∀ φ : A →ₐ[K] K, φ x = 0) :
    IsNilpotent x := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ Ideal.radical (⊥ : Ideal A) := by
    rw [Ideal.radical_eq_jacobson]
    refine Ideal.mem_sInf.mpr ?_
    rintro m ⟨_, hm⟩
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
    let φ : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply φ.injective
    rw [map_zero]
    exact h (φ.comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, Ideal.mem_bot.mp hn⟩

end Nullstellensatz

section Fraction

variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    [IsDomain B] [IsDomain A] [FaithfulSMul B A]

/-- An element whose two pullbacks agree is rational over the smaller
domain. Apply a linear retraction to the second tensor factor. -/
theorem denominator_of_tensor (x : A)
    (h : x ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] x) :
    ∃ b : B, b ≠ 0 ∧ ∃ c : B, x * algebraMap B A b = algebraMap B A c := by
  have : FaithfulSMul B (FractionRing A) := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq B A (FractionRing A)]
    exact (IsFractionRing.injective A _).comp (FaithfulSMul.algebraMap_injective B A)
  let : Algebra (FractionRing B) (FractionRing A) := FractionRing.liftAlgebra B _
  have : IsScalarTower B (FractionRing B) (FractionRing A) :=
    FractionRing.isScalarTower_liftAlgebra B _
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one (FractionRing B)
    (one_ne_zero : (1 : FractionRing A) ≠ 0)
  let u := (IsScalarTower.toAlgHom B A (FractionRing A)).toLinearMap
  let v := (IsScalarTower.toAlgHom B (FractionRing B) (FractionRing A)).toLinearMap
  let w := v.comp ((π.restrictScalars B).comp u)
  have hx := congrArg ((LinearMap.mul' B (FractionRing A)).comp (TensorProduct.map u w)) h
  change algebraMap A (FractionRing A) x *
      algebraMap (FractionRing B) (FractionRing A) (π (algebraMap A (FractionRing A) 1)) =
    algebraMap A (FractionRing A) 1 *
      algebraMap (FractionRing B) (FractionRing A) (π (algebraMap A (FractionRing A) x)) at hx
  rw [map_one, hπ, map_one, mul_one, one_mul] at hx
  obtain ⟨c, b, hb, hcb⟩ := IsFractionRing.div_surjective B (π (algebraMap A (FractionRing A) x))
  refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, c, ?_⟩
  have hb' := map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective B (FractionRing B)) hb
  have hc := congrArg (algebraMap (FractionRing B) (FractionRing A))
    ((div_eq_iff hb').mp hcb)
  rw [map_mul, ← hx, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at hc
  apply IsFractionRing.injective A (FractionRing A)
  rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact hc.symm

end Fraction

section Descent

variable {K : Type} [Field K] [IsAlgClosed K] {B A : Type} [CommRing B] [CommRing A]
    [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    [Algebra.FiniteType K A] [IsDomain B] [IsDomain A] [FaithfulSMul B A]

theorem rational_power (p : ℕ) [Fact p.Prime] [CharP K p] (x : A)
    (h : ∀ φ ψ : A →ₐ[K] K, (∀ b : B, φ (algebraMap B A b) = ψ (algebraMap B A b)) →
      φ x = ψ x) :
    ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ ∃ c : B, x ^ (p ^ r) * algebraMap B A b = algebraMap B A c := by
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType K B A
  have : IsScalarTower K B (A ⊗[B] A) :=
    IsScalarTower.of_algebraMap_eq fun k => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
        IsScalarTower.algebraMap_apply K B A]
  have : Algebra.FiniteType K (A ⊗[B] A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let u : A →ₐ[K] A ⊗[B] A := Algebra.TensorProduct.includeLeft
  let v : A →ₐ[K] A ⊗[B] A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[B] A ⊗[B] A).restrictScalars K
  have huv (b : B) : u (algebraMap B A b) = v (algebraMap B A b) :=
    Algebra.TensorProduct.algebraMap_apply' b
  have hn : IsNilpotent (u x - v x) := by
    apply nilpotent_of_vanishes (K := K)
    intro φ
    rw [map_sub, sub_eq_zero]
    exact h (φ.comp u) (φ.comp v) fun b => congrArg φ (huv b)
  obtain ⟨m, hm⟩ := hn
  have : Nontrivial (A ⊗[B] A) := (Algebra.TensorProduct.lmul' (S := A) B).toRingHom.domain_nontrivial
  have : CharP (A ⊗[B] A) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have hg : m ≤ p ^ m := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have he := pow_eq_zero_of_le hg hm
  rw [sub_pow_char_pow, sub_eq_zero, ← map_pow, ← map_pow] at he
  exact ⟨m, denominator_of_tensor (B := B) _ he⟩

end Descent

end PIIntegral100.SS
end

end SSInsepAlgebra

section SSInsepPoints

/-! The coordinate algebra of a closed matrix subgroup. Both a matrix
and its inverse are among the coordinates. -/
noncomputable section
namespace PIIntegral100.SS

open MvPolynomial
open ResearchSupport.Defs.Ramanujan

variable {K : Type} [Field K]

section Coordinates

variable {G I J : Type} (c : G → I → K)

def regAlg : Subalgebra K (G → K) :=
  Algebra.adjoin K (Set.range fun i g => c g i)

theorem reg_finite [Finite I] : Algebra.FiniteType K (regAlg c) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

def regGen (i : I) : regAlg c :=
  ⟨fun g => c g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem eval_at (v : I → G → K) (p : MvPolynomial I K) (g : G) :
    aeval v p g = eval (fun i => v i g) p := by
  exact comp_aeval_apply v (Pi.evalAlgHom K (fun _ : G => K) g) p

theorem mem_regAlg (f : G → K) : f ∈ regAlg c ↔ RegOn c f := by
  rw [regAlg, ← aeval_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun g => eval_at _ _ _⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, funext fun g => (eval_at _ p g).trans (hp g).symm⟩

theorem regAlg_le {b : G → J → K} (hb : ∀ j, RegOn c (fun g => b g j)) :
    regAlg b ≤ regAlg c := by
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  exact (mem_regAlg _ _).mpr (hb j)

theorem ev_regGen (p : MvPolynomial I K) (g : G) :
    (aeval (regGen c) p).val g = eval (c g) p := by
  exact comp_aeval_apply (regGen c)
    ((Pi.evalAlgHom K (fun _ : G => K) g).comp (regAlg c).val) p

theorem regAlg_ext {φ ψ : regAlg c →ₐ[K] K}
    (he : ∀ i, φ (regGen c i) = ψ (regGen c i)) : φ = ψ := by
  apply AlgHom.ext
  intro f
  obtain ⟨p, hp⟩ := (mem_regAlg c _).mp f.property
  have hf : f = aeval (regGen c) p :=
    Subtype.ext (funext fun g => (hp g).trans (ev_regGen c p g).symm)
  rw [hf, comp_aeval_apply, comp_aeval_apply, funext he]

end Coordinates

section Matrices

variable {n : ℕ} {H : Subgroup (MatG n K)}

abbrev hcvar (H : Subgroup (MatG n K)) := fun h : H => coord h.val

theorem domain_of_irred (hi : C3Integral100.ZIrreducible H) : IsDomain (regAlg (hcvar H)) := by
  have nz (f : regAlg (hcvar H)) (hf : f ≠ 0) :
      ∃ p : MvPolynomial (Slot n) K, (∀ h : H, f.val h = eval (coord h.val) p) ∧
        ∃ h ∈ H, eval (coord h) p ≠ 0 := by
    obtain ⟨p, hp⟩ := (mem_regAlg (hcvar H) _).mp f.property
    refine ⟨p, hp, ?_⟩
    by_contra! he
    exact hf (Subtype.ext <| funext fun h => (hp h).trans (he _ h.property))
  have : NoZeroDivisors (regAlg (hcvar H)) := by
    constructor
    intro a b hab
    by_contra! hn
    obtain ⟨p, hp, hp'⟩ := nz a hn.1
    obtain ⟨q, hq, hq'⟩ := nz b hn.2
    obtain ⟨g, hg, h₁, h₂⟩ := hi p q hp' hq'
    have hz : a.val ⟨g,hg⟩ * b.val ⟨g,hg⟩ = 0 := congrArg
      (fun z : regAlg (hcvar H) => z.val ⟨g,hg⟩) hab
    rw [hp, hq] at hz
    exact mul_ne_zero h₁ h₂ hz
  exact NoZeroDivisors.to_isDomain _

theorem closed_coordinates (hcl : C3Integral100.ZClosed H) (y : Slot n → K)
    (hy : ∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
      eval y p = 0) :
    ∃ h : H, coord h.val = y := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => y (true,i,j)
  let N : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => y (false,i,j)
  have hMN : M * N = 1 := by
    ext i j
    let p : MvPolynomial (Slot n) K :=
      (∑ k : Fin n, X (true,i,k) * X (false,k,j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have hp (h : H) : eval (coord h.val) p = 0 := by
      simp only [p, map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]
      exact congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j) h.val.val_inv
    have h := hy p hp
    simp only [p, map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at h
    exact h
  let g : MatG n K := Units.mkOfMulEqOne M N hMN
  have he : coord g = y := by
    funext i
    obtain ⟨t,i,j⟩ := i
    cases t <;> rfl
  refine ⟨⟨g,hcl g ?_⟩,he⟩
  intro p hp
  change eval (coord g) p = 0
  rw [he]
  exact hy p fun h => hp _ h.property

theorem closed_point (hcl : C3Integral100.ZClosed H) (φ : regAlg (hcvar H) →ₐ[K] K) :
    ∃ h : H, ∀ f : regAlg (hcvar H), φ f = f.val h := by
  let y := fun i => φ (regGen (hcvar H) i)
  have hy (p : MvPolynomial (Slot n) K) (hp : ∀ h : H, eval (coord h.val) p = 0) :
      eval y p = 0 := by
    have hz : aeval (regGen (hcvar H)) p = 0 :=
      Subtype.ext <| funext fun h => (ev_regGen (hcvar H) p h).trans (hp h)
    change aeval (fun i => φ (regGen (hcvar H) i)) p = 0
    rw [← comp_aeval_apply, hz, map_zero]
  obtain ⟨h, he⟩ := closed_coordinates hcl y hy
  let ψ := (Pi.evalAlgHom K (fun _ : H => K) h).comp (regAlg (hcvar H)).val
  have heq : φ = ψ := regAlg_ext _ fun i => congrFun he.symm i
  exact ⟨h, fun f => DFunLike.congr_fun heq f⟩

theorem blocks_injective {ι : Type} {d : ι → ℕ} {x y : Blocks d K}
    (he : ∀ i, bcoord x i = bcoord y i) : x = y := by
  funext i
  apply Units.ext
  ext j k
  exact he ⟨i,true,j,k⟩

end Matrices

section Translation

open Submodule
open scoped Pointwise

variable {n : ℕ} {H : Subgroup (MatG n K)}

def linearCoords (H : Subgroup (MatG n K)) : Submodule K (H → K) :=
  span K (Set.range fun i h => coord h.val i)

theorem translate_coord (s : Slot n) (x : H) :
    (fun h : H => coord (x * h).val s) ∈ linearCoords H := by
  have hm (i : Slot n) : (fun h : H => coord h.val i) ∈ linearCoords H :=
    subset_span ⟨i, rfl⟩
  obtain ⟨t,i,j⟩ := s
  cases t with
  | true =>
    have he : (fun h : H => coord (x * h).val (true,i,j)) =
        ∑ k : Fin n, x.val.val i k • (fun h : H => coord h.val (true,k,j)) := by
      funext h
      rw [Finset.sum_apply]
      rfl
    rw [he]
    exact sum_mem fun _ _ => smul_mem _ _ (hm _)
  | false =>
    have he : (fun h : H => coord (x * h).val (false,i,j)) =
        ∑ k : Fin n, (x.val⁻¹).val k j • (fun h : H => coord h.val (false,i,k)) := by
      funext h
      simp only [coord, Bool.false_eq_true, ite_false, Subgroup.coe_mul, mul_inv_rev,
        Units.val_mul, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [he]
    exact sum_mem fun _ _ => smul_mem _ _ (hm _)

theorem translate_poly (H : Subgroup (MatG n K)) (p : MvPolynomial (Slot n) K) :
    ∃ W : Submodule K (H → K), W.FG ∧ ∀ x : H,
      (fun h : H => eval (coord (x * h).val) p) ∈ W ∧
      (fun h : H => eval (coord (x * h).val) p) ∈ regAlg (hcvar H) := by
  have hc : linearCoords H ≤ (regAlg (hcvar H)).toSubmodule := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (regGen (hcvar H) i).property
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact ⟨_, fg_span_singleton (R := K) (fun _ : H => a), fun _ =>
      ⟨mem_span_singleton_self _, (regAlg (hcvar H)).algebraMap_mem a⟩⟩
  | add p q hp hq =>
    obtain ⟨U,hu,hu'⟩ := hp
    obtain ⟨V,hv,hv'⟩ := hq
    simp only [map_add]
    exact ⟨_,hu.sup hv,fun x => ⟨mem_sup.mpr ⟨_,(hu' x).1,_,(hv' x).1,rfl⟩,
      (regAlg (hcvar H)).add_mem (hu' x).2 (hv' x).2⟩⟩
  | mul_X p i hp =>
    obtain ⟨U,hu,hu'⟩ := hp
    have hl : (linearCoords H).FG := fg_span (Set.finite_range _)
    simp only [map_mul, eval_X]
    exact ⟨_,hu.mul hl,fun x => ⟨mul_mem_mul (hu' x).1 (translate_coord i x),
      (regAlg (hcvar H)).mul_mem (hu' x).2 (hc (translate_coord i x))⟩⟩

theorem translate_space (f : H → K) (hf : RegOn (hcvar H) f) :
    (span K (Set.range fun x h : H => f (x * h))).FG ∧
      ∀ x : H, RegOn (hcvar H) (fun h => f (x * h)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨W,hw,hr⟩ := translate_poly H p
  simp only [hp]
  constructor
  · apply hw.of_le
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (hr x).1
  · exact fun x => (mem_regAlg _ _).mp (hr x).2

end Translation

end PIIntegral100.SS
end

end SSInsepPoints

section SSInsepUniform

/-! One Frobenius power and one denominator for an entire finite-dimensional
space, obtained from the individual bounds for a spanning set. -/
noncomputable section
namespace PIIntegral100.SS

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (p : ℕ) (B : Subalgebra K A) [IsDomain B]

theorem common_finite (s : Finset A)
    (hs : ∀ x ∈ s, ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ b.val * x ^ (p ^ r) ∈ B) :
    ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ ∀ x ∈ s, b.val * x ^ (p ^ r) ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,1,one_ne_zero,fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert x s _ ih =>
    obtain ⟨r,b,hb,hx⟩ := hs x (Finset.mem_insert_self _ _)
    obtain ⟨t,c,hc,hc'⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    refine ⟨r + t, b ^ (p ^ t) * c ^ (p ^ r),
      mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc), ?_⟩
    intro y hy
    change b.val ^ (p ^ t) * c.val ^ (p ^ r) * y ^ (p ^ (r + t)) ∈ B
    rcases Finset.mem_insert.mp hy with rfl | h
    · rw [pow_add, pow_mul, mul_right_comm, ← mul_pow]
      exact B.mul_mem (B.pow_mem hx _) (B.pow_mem c.property _)
    · rw [Nat.add_comm r t, pow_add, pow_mul, mul_assoc, ← mul_pow]
      exact B.mul_mem (B.pow_mem b.property _) (B.pow_mem (hc' y h) _)

theorem common_span [Fact p.Prime] [CharP A p] (s : Set A)
    (hfg : (Submodule.span K s).FG)
    (hs : ∀ x ∈ s, ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ b.val * x ^ (p ^ r) ∈ B) :
    ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ ∀ x ∈ s, b.val * x ^ (p ^ r) ∈ B := by
  obtain ⟨t,ht,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp hfg
  obtain ⟨r,b,hb,hb'⟩ := common_finite p B t fun x hx => hs x (ht hx)
  refine ⟨r,b,hb,?_⟩
  intro x hx
  have hm : x ∈ Submodule.span K (t : Set A) := hspan ▸ Submodule.subset_span hx
  clear hx
  induction hm using Submodule.span_induction with
  | mem x hx => exact hb' x hx
  | zero =>
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
    exact B.zero_mem
  | add _ _ _ _ ih jh =>
    rw [add_pow_char_pow, mul_add]
    exact B.add_mem ih jh
  | smul a x _ ih =>
    rw [smul_pow, mul_smul_comm]
    exact B.toSubmodule.smul_mem _ ih

end PIIntegral100.SS
end

end SSInsepUniform

section SSInsepBezout

/-! Removing denominators in the coordinate algebra of a group image.

The polynomials clearing the denominator form an ideal. At a hypothetical common
zero y of that ideal, evaluate b(x z⁻¹ y) first in y, then in z. Substituting
the diagonal shows b(x) = 0. The argument also works for a nonclosed image.
-/
noncomputable section
open MvPolynomial
namespace PIIntegral100.SS

variable {K G ι : Type} [Field K] [Group G] {d : ι → ℕ}

private def denominators {I : Type} (c : G → I → K) (f : G → K) :
    Ideal (MvPolynomial I K) :=
  let S : Set (MvPolynomial I K) :=
    {p | ∃ q : MvPolynomial I K, ∀ g, eval (c g) p * f g = eval (c g) q}
  let A : AddSubmonoid (MvPolynomial I K) :=
    ⟨⟨S, by
      rintro a b ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p + q,fun g => by rw [map_add,add_mul,hp,hq,map_add]⟩⟩, ⟨0,fun _ => by simp⟩⟩
  ⟨A, by
    rintro a b ⟨p,hp⟩
    exact ⟨a * p,fun g => by rw [smul_eq_mul,map_mul,mul_assoc,hp,map_mul]⟩⟩

omit [Group G] in
private lemma denominators_vanish {I : Type} (c : G → I → K) (f : G → K)
    (p : MvPolynomial I K) (h : ∀ g, eval (c g) p = 0) :
    p ∈ denominators c f :=
  ⟨0,fun g => by rw [h g,zero_mul,map_zero]⟩

private def triple {R : Type} [CommRing R] (x z y : BSlot d → R) (i : BSlot d) : R :=
  let j := i.1
  let a := i.2.2.1
  let b := i.2.2.2
  if i.2.1 then
    ∑ r, ∑ s, x ⟨j,true,a,s⟩ * z ⟨j,false,s,r⟩ * y ⟨j,true,r,b⟩
  else
    ∑ r, ∑ s, y ⟨j,false,a,s⟩ * z ⟨j,true,s,r⟩ * x ⟨j,false,r,b⟩

private lemma triple_coord (x z y : Blocks d K) :
    triple (bcoord x) (bcoord z) (bcoord y) = bcoord (x * z⁻¹ * y) := by
  funext i
  rcases i with ⟨j,b,a,c⟩
  cases b <;> simp only [triple,bcoord,coord,Bool.false_eq_true,↓reduceIte,
    Pi.mul_apply,Pi.inv_apply,mul_inv_rev,inv_inv,← mul_assoc,Units.val_mul,Matrix.mul_apply,
    Finset.sum_mul]

private def substTriple (x : BSlot d → K) (z y : BSlot d → MvPolynomial (BSlot d) K) :
    MvPolynomial (BSlot d) K →+* MvPolynomial (BSlot d) K :=
  eval₂Hom C (triple (fun i => C (x i)) z y)

private lemma eval_triple (x t : BSlot d → K) (z y : BSlot d → MvPolynomial (BSlot d) K)
    (p : MvPolynomial (BSlot d) K) :
    eval t (substTriple x z y p) =
      eval (triple x (fun i => eval t (z i)) (fun i => eval t (y i))) p := by
  have h : (fun i => eval t (triple (fun a => C (x a)) z y i)) =
      triple x (fun i => eval t (z i)) (fun i => eval t (y i)) := by
    funext i
    rcases i with ⟨j,b,a,c⟩
    cases b <;> simp only [triple,Bool.false_eq_true,↓reduceIte,map_sum,map_mul,eval_C]
  unfold substTriple
  rw [map_eval₂Hom, h, show (eval t).comp (C : K →+* MvPolynomial (BSlot d) K) =
    RingHom.id K from RingHom.ext fun _ => eval_C _]
  rfl

theorem translate_bezout [IsAlgClosed K] [Finite ι] (ρ : G →* Blocks d K) (f b : G → K)
    (hb : RegOn (fun g => bcoord (ρ g)) b) (hbn : b ≠ 0)
    (ht : ∀ x : G, RegOn (fun g => bcoord (ρ g)) (fun g => b g * f (x * g))) :
    RegOn (fun g => bcoord (ρ g)) f := by
  let c := fun g => bcoord (ρ g)
  let I := denominators c f
  suffices ho : (1 : MvPolynomial (BSlot d) K) ∈ I by
    obtain ⟨q,hq⟩ := ho
    exact ⟨q,fun g => by simpa only [map_one,one_mul] using hq g⟩
  by_contra h
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I (fun e => h (by rw [e]; exact Submodule.mem_top))
  obtain ⟨y,hy⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  have hz (r) (hr : r ∈ I) : eval y r = 0 := by
    have h' := hm hr
    rwa [hy,mem_vanishingIdeal_singleton_iff,aeval_eq_eval] at h'
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hbn
  obtain ⟨p,hp⟩ := hb
  have tr (z g : G) : triple (c x) (c z) (c g) = c (x * z⁻¹ * g) := by
    unfold c
    rw [triple_coord,map_mul,map_mul,map_inv]
  let T (z : G) := substTriple (c x) (fun i => C (c z i)) X
  have hev (z g : G) (r) : eval (c g) (T z r) = eval (c (x * z⁻¹ * g)) r := by
    unfold T
    simp only [eval_triple,eval_C,eval_X,tr]
  have hz' (z : G) : eval y (T z p) = 0 := by
    obtain ⟨q,hq⟩ := ht (x * z⁻¹)⁻¹
    apply hz
    refine ⟨T z q,fun g => ?_⟩
    rw [hev,hev]
    have hh := hq (x * z⁻¹ * g)
    dsimp only at hh
    rw [inv_mul_cancel_left,hp] at hh
    exact hh
  have hy' : eval y (substTriple (c x) X (fun i => C (y i)) p) = 0 := by
    apply hz
    apply denominators_vanish
    intro z
    simpa only [T,eval_triple,eval_C,eval_X] using hz' z
  have hdiag : eval y (substTriple (c x) X X p - C (b x)) = 0 := by
    apply hz
    apply denominators_vanish
    intro z
    simp only [map_sub,eval_triple,eval_C,eval_X,tr,inv_mul_cancel_right,sub_eq_zero]
    exact (hp x).symm
  simp only [eval_triple,eval_C,eval_X] at hy'
  simp only [map_sub,eval_triple,eval_C,eval_X,hy',zero_sub,neg_eq_zero] at hdiag
  exact hx hdiag

end PIIntegral100.SS
end

end SSInsepBezout

section SSInsep

/-! Descent of a regular function constant on the fibres of a regular
matrix group homomorphism, after a power of Frobenius. -/
noncomputable section
namespace PIIntegral100.SS

open ResearchSupport.Defs.Ramanujan

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} {H : Subgroup (MatG n K)}

theorem rational_reg (hcl : C3Integral100.ZClosed H) (hir : C3Integral100.ZIrreducible H)
    (B : Subalgebra K (H → K)) (hle : B ≤ regAlg (hcvar H))
    (f : H → K) (hf : RegOn (hcvar H) f)
    (hc : ∀ x y : H, (∀ b : B, b.val x = b.val y) → f x = f y) :
    ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ b.val * f ^ (p ^ r) ∈ B := by
  let A := regAlg (hcvar H)
  have : Algebra.FiniteType K A := reg_finite (hcvar H)
  have : IsDomain A := domain_of_irred hir
  have : IsDomain B := Function.Injective.isDomain _ (Subalgebra.inclusion_injective hle)
  let : Algebra B A := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul B A :=
    (faithfulSMul_iff_algebraMap_injective B A).mpr (Subalgebra.inclusion_injective hle)
  let a : A := ⟨f,(mem_regAlg _ _).mpr hf⟩
  have he (φ ψ : A →ₐ[K] K) (h : ∀ b : B, φ (algebraMap B A b) = ψ (algebraMap B A b)) :
      φ a = ψ a := by
    obtain ⟨x,hx⟩ := closed_point hcl φ
    obtain ⟨y,hy⟩ := closed_point hcl ψ
    rw [hx,hy]
    apply hc
    intro b
    exact (hx _).symm.trans ((h b).trans (hy _))
  obtain ⟨r,b,hb,c,heq⟩ := rational_power (K := K) (B := B) p a he
  refine ⟨r,b,hb,?_⟩
  have he' : f ^ (p ^ r) * b.val = c.val := congrArg (fun z : A => z.val) heq
  rw [mul_comm, he']
  exact c.property

/-- All left translates can be cleared with the same denominator and
Frobenius exponent. Applying the group identity on the diagonal removes
that denominator without any assumption on the kernel. -/
theorem descend (hcl : C3Integral100.ZClosed H) (hir : C3Integral100.ZIrreducible H)
    {ι : Type} [Finite ι] {d : ι → ℕ} (ρ : H →* Blocks d K)
    (hr : ∀ i, RegOn (fun h : H => coord h.val) (fun h => bcoord (ρ h) i))
    (f : H → K) (hf : RegOn (fun h : H => coord h.val) f)
    (hc : ∀ x y, ρ x = ρ y → f x = f y) :
    ∃ r : ℕ, RegOn (fun h => bcoord (ρ h)) (fun h => f h ^ (p ^ r)) := by
  let c := fun g => bcoord (ρ g)
  let B := regAlg c
  have hle : B ≤ regAlg (hcvar H) := regAlg_le _ hr
  have : IsDomain (regAlg (hcvar H)) := domain_of_irred hir
  have : IsDomain B := Function.Injective.isDomain _ (Subalgebra.inclusion_injective hle)
  let s := Set.range fun x h : H => f (x * h)
  obtain ⟨hfg,ht⟩ := translate_space f hf
  have hs : ∀ u ∈ s, ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ b.val * u ^ (p ^ r) ∈ B := by
    rintro _ ⟨x,rfl⟩
    apply rational_reg p hcl hir B hle _ (ht x)
    intro y z hyz
    have he : ρ y = ρ z := blocks_injective fun i => hyz (regGen c i)
    apply hc
    rw [map_mul, map_mul, he]
  obtain ⟨r,b,hb,hbt⟩ := common_span p B s hfg hs
  have hn : b.val ≠ 0 := fun he => hb (Subtype.ext he)
  refine ⟨r,translate_bezout ρ _ b.val ((mem_regAlg c _).mp b.property) hn ?_⟩
  exact fun x => (mem_regAlg c _).mp (hbt _ ⟨x,rfl⟩)

end PIIntegral100.SS
end

end SSInsep

section CQGeneric

/-!
Irreducibility of the full linear group over an infinite field. The adjugate
clears inverse entries, so nonempty basic opens on the group come from nonzero
polynomials on affine matrix space. Their product times the determinant has a
nonvanishing evaluation.
-/

noncomputable section
namespace PIIntegral100.CQ
open ResearchSupport.Defs.Ramanujan MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

private def plain (g : MatG n K) : Fin n × Fin n → K :=
  fun ij => g.val ij.1 ij.2

private theorem eval_generic_det (g : MatG n K) :
    eval (plain g) (Matrix.mvPolynomialX (Fin n) (Fin n) K).det = g.val.det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.mvPolynomialX_mapMatrix_eval g.val)

private theorem clear_coordinate (s : C3Integral100.MatrixSlot n) :
    ∃ q : MvPolynomial (Fin n × Fin n) K, ∀ g : MatG n K,
      eval (plain g) q = g.val.det * C3Integral100.entriesInv g s := by
  rcases s with ⟨b, i, j⟩
  cases b
  · let M := Matrix.mvPolynomialX (Fin n) (Fin n) K
    refine ⟨M.adjugate i j, fun g => ?_⟩
    have hM : (eval (plain g)).mapMatrix M = g.val := Matrix.mvPolynomialX_mapMatrix_eval _
    have hadj : g.val.adjugate = g.val.det • (g⁻¹).val := by
      calc
        _ = g.val.adjugate * g.val * (g⁻¹).val := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    change (eval (plain g)).mapMatrix M.adjugate i j = g.val.det * (g⁻¹).val i j
    rw [RingHom.map_adjugate, hM, hadj, Matrix.smul_apply, smul_eq_mul]
  · refine ⟨(Matrix.mvPolynomialX (Fin n) (Fin n) K).det * X (i,j), fun g => ?_⟩
    rw [map_mul, eval_generic_det, eval_X]
    rfl

private theorem clear_reg (p : C3Integral100.Reg n K) :
    ∃ (d : ℕ) (q : MvPolynomial (Fin n × Fin n) K), ∀ g : MatG n K,
      eval (plain g) q = g.val.det ^ d * eval (C3Integral100.entriesInv g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, P, hP⟩ := hp
    obtain ⟨b, Q, hQ⟩ := hq
    let D := (Matrix.mvPolynomialX (Fin n) (Fin n) K).det
    refine ⟨a+b, P * D^b + D^a * Q, fun g => ?_⟩
    simp only [D, map_add, map_mul, map_pow, eval_generic_det, hP, hQ, pow_add]
    ring
  | mul_X p s hp =>
    obtain ⟨a, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := clear_coordinate (K := K) s
    refine ⟨a+1, P * Q, fun g => ?_⟩
    rw [map_mul, hP, hQ, map_mul, eval_X, pow_succ, mul_mul_mul_comm]

private theorem basic_open {p : C3Integral100.Reg n K} {g : MatG n K}
    (h : eval (C3Integral100.entriesInv g) p ≠ 0) :
    ∃ P : MvPolynomial (Fin n × Fin n) K, P ≠ 0 ∧
      ∀ x : MatG n K, eval (plain x) P ≠ 0 → eval (C3Integral100.entriesInv x) p ≠ 0 := by
  obtain ⟨d, P, hP⟩ := clear_reg p
  refine ⟨P, ?_, fun x hx he => hx (by rw [hP, he, mul_zero])⟩
  intro he
  have hz := hP g
  rw [he, map_zero] at hz
  exact mul_ne_zero (pow_ne_zero d g.det_ne_zero) h hz.symm

/-- All invertible matrices form an irreducible set for regular coordinates. -/
theorem gl_irr [Infinite K] (n : ℕ) : InnerFormsIntegral100.Irr (Set.univ : Set (MatG n K)) := by
  rintro p q ⟨x, _, hx⟩ ⟨y, _, hy⟩
  obtain ⟨P, hP, hP'⟩ := basic_open hx
  obtain ⟨Q, hQ, hQ'⟩ := basic_open hy
  let D := (Matrix.mvPolynomialX (Fin n) (Fin n) K).det
  have hn : D * (P * Q) ≠ 0 :=
    mul_ne_zero (Matrix.det_mvPolynomialX_ne_zero _ _) (mul_ne_zero hP hQ)
  have hex : ∃ z, eval z (D * (P * Q)) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun z => (h z).trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := hex
  rw [map_mul, map_mul] at hz
  have hd : (Matrix.of fun i j => z (i,j)).det ≠ 0 := by
    rw [← Matrix.eval_det_mvPolynomialX]
    exact left_ne_zero_of_mul hz
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  have hpq := right_ne_zero_of_mul hz
  exact ⟨g, Set.mem_univ _, hP' g (left_ne_zero_of_mul hpq), hQ' g (right_ne_zero_of_mul hpq)⟩

/-- The subgroup formulation of irreducibility used by the group model. -/
theorem gl_irreducible [Infinite K] (n : ℕ) :
    C3Integral100.ZIrreducible (⊤ : Subgroup (MatG n K)) :=
  gl_irr n

end PIIntegral100.CQ
end

end CQGeneric

section CQDenominator

/-! A regular function constant on the fibres of a left-stable coordinate
family becomes rational after a Frobenius power, with a denominator
nonvanishing at any prescribed point of the image. -/
noncomputable section
namespace PIIntegral100.CQ

open MvPolynomial
open ResearchSupport.Defs.Ramanujan
open PIIntegral100.SS

variable {K : Type} [Field K]

section Translation

variable {G I : Type} [Group G] [Fintype I]

private theorem translate_reg (q : G → I → K)
    (hst : ∀ a : G, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (a : G) (z : G → K) (hz : z ∈ regAlg q) : RegOn q (fun g => z (a*g)) := by
  let t := fun g => q (a*g)
  have ht (i : I) : RegOn q (fun g => t g i) := by
    obtain ⟨c,hc⟩ := hst a i
    refine ⟨∑ j, C (c j) * X j, fun g => ?_⟩
    simpa only [map_sum, map_mul, eval_C, eval_X] using hc g
  apply (mem_regAlg q _).mp
  apply regAlg_le q (b := t) ht
  apply (mem_regAlg t _).mpr
  obtain ⟨P,hP⟩ := (mem_regAlg q _).mp hz
  exact ⟨P,fun g => hP (a*g)⟩

end Translation

variable [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} {I : Type} [Fintype I]

theorem subgroup_denominator {H : Subgroup (MatG n K)}
    (hcl : C3Integral100.ZClosed H) (hir : C3Integral100.ZIrreducible H)
    (q : H → I → K) (hq : ∀ i, RegOn (hcvar H) (fun g => q g i))
    (hst : ∀ a : H, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (f : H → K) (hf : RegOn (hcvar H) f)
    (hc : ∀ x y, q x = q y → f x = f y) :
    ∃ r : ℕ, ∀ a : H, ∃ R S : MvPolynomial I K, eval (q a) S ≠ 0 ∧
      ∀ g, f g ^ (p ^ r) * eval (q g) S = eval (q g) R := by
  let B := regAlg q
  have hle : B ≤ regAlg (hcvar H) := regAlg_le _ hq
  have : IsDomain (regAlg (hcvar H)) := domain_of_irred hir
  have : IsDomain B := Function.Injective.isDomain _ (Subalgebra.inclusion_injective hle)
  let s := Set.range fun x g : H => f (x*g)
  obtain ⟨hfg,ht⟩ := translate_space f hf
  have hs : ∀ u ∈ s, ∃ r : ℕ, ∃ b : B, b ≠ 0 ∧ b.val * u ^ (p ^ r) ∈ B := by
    rintro _ ⟨x,rfl⟩
    apply rational_reg p hcl hir B hle _ (ht x)
    intro y z hyz
    have he : q y = q z := funext fun i => hyz (regGen q i)
    apply hc
    funext i
    obtain ⟨c,hc'⟩ := hst x i
    rw [hc',hc',he]
  obtain ⟨r,b,hb,hbt⟩ := common_span p B s hfg hs
  have hn : b.val ≠ 0 := fun he => hb (Subtype.ext he)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  refine ⟨r,?_⟩
  intro a
  let t := x * a⁻¹
  obtain ⟨S,hS⟩ := translate_reg q hst t b.val b.property
  obtain ⟨R,hR⟩ := translate_reg q hst t
    (b.val * (fun g => f (t⁻¹ * g)) ^ (p ^ r)) (hbt _ ⟨t⁻¹,rfl⟩)
  refine ⟨R,S,?_,?_⟩
  · rw [← hS]
    change b.val (t * a) ≠ 0
    rw [show t * a = x from inv_mul_cancel_right x a]
    exact hx
  · intro g
    rw [← hS, ← hR]
    change _ = b.val (t*g) * f (t⁻¹ * (t*g)) ^ (p ^ r)
    rw [inv_mul_cancel_left, mul_comm]

/-- The exponent is independent of the selected point. -/
theorem uniform_denominator
    (q : MatG n K → I → K) (hq : ∀ i, RegOn coord (fun g => q g i))
    (hst : ∀ a : MatG n K, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (f : MatG n K → K) (hf : RegOn coord f)
    (hc : ∀ x y, q x = q y → f x = f y) :
    ∃ r : ℕ, ∀ a : MatG n K, ∃ R S : MvPolynomial I K, eval (q a) S ≠ 0 ∧
      ∀ g, f g ^ (p ^ r) * eval (q g) S = eval (q g) R := by
  let H : Subgroup (MatG n K) := ⊤
  have hcl : C3Integral100.ZClosed H := fun _ _ => Subgroup.mem_top _
  have hir : C3Integral100.ZIrreducible H := gl_irreducible n
  have restrict_reg (z : MatG n K → K) (hz : RegOn coord z) :
      RegOn (hcvar H) (fun g => z g.val) := by
    obtain ⟨P,hP⟩ := hz
    exact ⟨P,fun g => hP g.val⟩
  have ht (x : H) (i : I) : ∃ c : I → K, ∀ g : H,
      q (x*g).val i = ∑ j, c j * q g.val j := by
    obtain ⟨c,hc'⟩ := hst x.val i
    exact ⟨c,fun g => hc' g.val⟩
  obtain ⟨r,hr⟩ := subgroup_denominator p hcl hir (fun g => q g.val)
    (fun i => restrict_reg _ (hq i)) ht (fun g => f g.val) (restrict_reg _ hf)
    (fun x y => hc x.val y.val)
  refine ⟨r,?_⟩
  intro a
  obtain ⟨R,S,hn,he⟩ := hr ⟨a,Subgroup.mem_top _⟩
  exact ⟨R,S,hn,fun g => he ⟨g,Subgroup.mem_top _⟩⟩

theorem at_denominator
    (q : MatG n K → I → K) (hq : ∀ i, RegOn coord (fun g => q g i))
    (hst : ∀ a : MatG n K, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (f : MatG n K → K) (hf : RegOn coord f)
    (hc : ∀ x y, q x = q y → f x = f y) (a : MatG n K) :
    ∃ (r : ℕ) (R S : MvPolynomial I K), eval (q a) S ≠ 0 ∧
      ∀ g, f g ^ (p ^ r) * eval (q g) S = eval (q g) R := by
  obtain ⟨r,hr⟩ := uniform_denominator p q hq hst f hf hc
  exact ⟨r,hr a⟩

end PIIntegral100.CQ
end

end CQDenominator

section CQOpen

/-!
A nonempty principal open in the image of a regular map from GL.
Chevalley's theorem is applied on prime spectra. The constructible piece
containing the generic point supplies one principal open, and the
Nullstellensatz turns the resulting lifts of primes into lifts of points.
-/

noncomputable section
namespace PIIntegral100.CQ

section PrimeLift
open PrimeSpectrum Topology

/-- Over a principal open of the closure of the image of an irreducible
closed set, primes lift. For applications to points we enlarge the lifts
to maximal ideals. -/
private theorem principal_prime_lift {R S : Type} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (f : R →+* S) (hf : f.FinitePresentation)
    (J : Ideal S) (hJ : J.IsPrime) :
    ∃ r : R, f r ∉ J ∧ ∀ m : Ideal R, m.IsPrime → J.comap f ≤ m → r ∉ m →
      ∃ M : Ideal S, M.IsMaximal ∧ J ≤ M ∧ m ≤ M.comap f := by
  have hc : IsConstructible (zeroLocus (J : Set S)) := by
    apply IsConstructible.of_compl
    exact (isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian J)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  obtain ⟨T, hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_comap_image hf hc)
  let η : PrimeSpectrum S := ⟨J, hJ⟩
  have hη : comap f η ∈ T.toSet := by
    rw [hT]
    exact ⟨η, (mem_zeroLocus _ _).mpr (Set.Subset.refl _), rfl⟩
  obtain ⟨D, hD, hd⟩ := Set.mem_iUnion₂.mp hη
  rw [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
    mem_zeroLocus, Set.singleton_subset_iff] at hd
  refine ⟨D.f, hd.2, ?_⟩
  intro m hm hle hr
  let z : PrimeSpectrum R := ⟨m, hm⟩
  have hz : z ∈ T.toSet := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨D, hD, ?_⟩
    rw [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
      mem_zeroLocus, Set.singleton_subset_iff]
    exact ⟨fun _ hx => hle (hd.1 hx), hr⟩
  rw [hT] at hz
  obtain ⟨Q, hQ, hq⟩ := hz
  obtain ⟨M, hM, hQM⟩ := Q.asIdeal.exists_le_maximal Q.isPrime.ne_top
  have hqm : Q.asIdeal.comap f = m := congrArg PrimeSpectrum.asIdeal hq
  exact ⟨M, hM, fun _ hx => hQM ((mem_zeroLocus _ _).mp hQ hx),
    hqm.symm.le.trans (Ideal.comap_mono hQM)⟩

end PrimeLift

open MvPolynomial

variable {K : Type} [Field K]

private theorem substitution_presented {I J : Type} [Finite I] [Finite J] (p : I → MvPolynomial J K) :
    (eval₂Hom C p).FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := (C : K →+* MvPolynomial I K))
  rw [show (eval₂Hom C p).comp C = (C : K →+* MvPolynomial J K) from
    RingHom.ext fun x => eval₂Hom_C _ _ x]
  exact (RingHom.finiteType_algebraMap.mpr
    (inferInstance : Algebra.FiniteType K (MvPolynomial J K)))

/-- The image of a regular map from GL contains a nonempty principal open
of its Zariski closure, expressed using only equations and field points. -/
theorem orbit_open [IsAlgClosed K] {n : ℕ} {I : Type} [Fintype I]
    (q : MatG n K → I → K) (hq : ∀ i, RegOn coord (fun g => q g i)) :
    ∃ P : MvPolynomial I K, (∃ g : MatG n K, eval (q g) P ≠ 0) ∧
      ∀ z : I → K, (∀ p : MvPolynomial I K, (∀ g, eval (q g) p = 0) → eval z p = 0) →
        eval z P ≠ 0 → ∃ g, q g = z := by
  choose p hp using hq
  let f := eval₂Hom C p
  let J₀ := InnerFormsIntegral100.zeros (coord '' (Set.univ : Set (MatG n K)))
  have hJ : J₀.IsPrime := InnerFormsIntegral100.irr_prime (gl_irr (K := K) n) (Set.mem_univ _)
  have hj (r : MvPolynomial (Slot n) K) : r ∈ J₀ ↔ ∀ g : MatG n K, eval (coord g) r = 0 := by
    simp only [J₀, InnerFormsIntegral100.zeros_mem, Set.forall_mem_image, Set.mem_univ, forall_const]
  have he (g : MatG n K) (r : MvPolynomial I K) :
      eval (coord g) (f r) = eval (q g) r := by
    unfold f
    rw [map_eval₂Hom, show (eval (coord g)).comp C = RingHom.id K from
      RingHom.ext fun k => eval_C k, show (fun i => eval (coord g) (p i)) = q g from
      funext fun i => (hp i g).symm]
    rfl
  have hker (r : MvPolynomial I K) : f r ∈ J₀ ↔ ∀ g, eval (q g) r = 0 := by
    simp only [hj, he]
  obtain ⟨P, hn, hlift⟩ := principal_prime_lift f (substitution_presented p) J₀ hJ
  refine ⟨P, not_forall.mp (mt (hker P).mpr hn), ?_⟩
  intro z hz hP
  let m := RingHom.ker (eval z)
  have hle : J₀.comap f ≤ m := fun r hr => hz r ((hker r).mp hr)
  obtain ⟨M, hM, hJM, hmM⟩ := hlift m (RingHom.ker_isPrime _) hle hP
  obtain ⟨t, ht⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  have ht' (r : MvPolynomial (Slot n) K) : r ∈ M ↔ eval t r = 0 := by
    rw [ht, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  obtain ⟨g, hg⟩ := InnerFormsIntegral100.recover_entries (n := n) t
    (fun r hr => (ht' r).mp (hJM ((hj r).mpr hr)))
  have hgt : coord g = t := hg
  refine ⟨g, ?_⟩
  funext i
  have hi : X i - C (z i) ∈ m := by
    change eval z (X i - C (z i)) = 0
    simp
  have heq := (ht' _).mp (show f (X i - C (z i)) ∈ M from hmM hi)
  rw [← hgt, he, map_sub, eval_X, eval_C, sub_eq_zero] at heq
  exact heq

end PIIntegral100.CQ
end

end CQOpen

section SSBlockSeries

/-! Finite families of irreducible regular representations detecting
unipotence.  At an invariant proper subspace we use both its restriction
and its quotient; no invariant splitting is assumed. -/
noncomputable section
namespace PIIntegral100.SS

open Module

variable {G I K : Type} [Group G] [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]

def Regular (c : G → I → K) (σ : G →* End K V) : Prop :=
  ∀ (v : V) (ℓ : V →ₗ[K] K),
    RegOn c (fun g => ℓ (σ g v)) ∧ RegOn c (fun g => ℓ (σ g⁻¹ v))

def Stable (σ : G →* End K V) (W : Submodule K V) : Prop :=
  ∀ g : G, ∀ v ∈ W, σ g v ∈ W

variable {c : G → I → K} {σ : G →* End K V} {W : Submodule K V}

def subAction (hs : Stable σ W) : G →* End K W where
  toFun g := (σ g).restrict (hs g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change σ (g * h) x.val = σ g (σ h x.val)
    rw [map_mul]
    rfl

def quotAction (hs : Stable σ W) : G →* End K (V ⧸ W) where
  toFun g := W.mapQ W (σ g) (fun {_} hx => hs g _ hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := W.mkQ_surjective x
    change W.mkQ (σ 1 v) = W.mkQ v
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := W.mkQ_surjective x
    change W.mkQ (σ (g * h) v) = W.mkQ (σ g (σ h v))
    rw [map_mul]
    rfl

lemma Regular.subAction (h : Regular c σ) (hs : Stable σ W) :
    Regular c (SS.subAction hs) := by
  intro v ℓ
  obtain ⟨L, rfl⟩ := ℓ.exists_extend
  exact h v.val L

lemma Regular.quotAction (h : Regular c σ) (hs : Stable σ W) :
    Regular c (SS.quotAction hs) := by
  intro x ℓ
  obtain ⟨v, rfl⟩ := W.mkQ_surjective x
  exact h v (ℓ.comp W.mkQ)

lemma intertwine_pow {V' : Type} [AddCommGroup V'] [Module K V']
    (L : V →ₗ[K] V') (a : End K V) (b : End K V')
    (h : ∀ x, L (a x) = b (L x)) (m : ℕ) (x : V) :
    L ((a ^ m) x) = (b ^ m) (L x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

lemma unipotent_of_sub_quot (hs : Stable σ W) (g : G)
    (hsub : IsNilpotent (subAction hs g - 1))
    (hquot : IsNilpotent (quotAction hs g - 1)) : IsNilpotent (σ g - 1) := by
  obtain ⟨m, hm⟩ := hsub
  obtain ⟨n, hn⟩ := hquot
  refine ⟨m + n, ?_⟩
  rw [pow_add]
  apply LinearMap.ext
  intro x
  have hq := intertwine_pow W.mkQ (σ g - 1) (quotAction hs g - 1)
    (fun v => by rw [LinearMap.sub_apply, map_sub]; rfl) n x
  rw [hn, LinearMap.zero_apply, Submodule.mkQ_apply] at hq
  let y : W := ⟨_, (Submodule.Quotient.mk_eq_zero W).mp hq⟩
  have hy := intertwine_pow W.subtype (subAction hs g - 1) (σ g - 1)
    (fun v => by rw [LinearMap.sub_apply, map_sub]; rfl) m y
  rw [hm, LinearMap.zero_apply, map_zero] at hy
  exact hy.symm

structure Factor (c : G → I → K) where
  d : ℕ
  pos : 0 < d
  rep : G →* MatG d K
  simple : Irred rep
  regular : ∀ j, RegOn c (fun h => coord (rep h) j)

def inBasis {m : ℕ} (b : Basis (Fin m) K V) (σ : G →* End K V) : G →* MatG m K :=
  ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp σ).toHomUnits

lemma inBasis_simple {m : ℕ} (b : Basis (Fin m) K V)
    (hs : ∀ W, Stable σ W → W = ⊥ ∨ W = ⊤) : Irred (inBasis b σ) := by
  intro U hU
  let T := U.comap b.equivFun.toLinearMap
  have hT : Stable σ T := by
    intro g v hv
    have ha := hU g (b.equivFun v) hv
    change (LinearMap.toMatrix b b (σ g)).mulVec (b.equivFun v) ∈ U at ha
    change b.equivFun (σ g v) ∈ U
    rw [Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr] at ha
    exact ha
  rcases hs T hT with h | h
  · left
    apply U.eq_bot_iff.mpr
    intro x hx
    obtain ⟨v, rfl⟩ := b.equivFun.surjective x
    have hv : v ∈ T := hx
    rw [T.eq_bot_iff.mp h v hv, map_zero]
  · right
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨v, rfl⟩ := b.equivFun.surjective x
    exact (Submodule.eq_top_iff'.mp h v)

lemma inBasis_regular {m : ℕ} (b : Basis (Fin m) K V) (h : Regular c σ) :
    ∀ j, RegOn c (fun g => coord (inBasis b σ g) j) := by
  rintro ⟨flag, i, j⟩
  have ha (g : G) : (inBasis b σ g).val i j = b.coord i (σ g (b j)) :=
    LinearMap.toMatrixAlgEquiv_apply b (σ g) i j
  cases flag
  · obtain ⟨p, hp⟩ := (h (b j) (b.coord i)).2
    refine ⟨p, fun g => ?_⟩
    change ((inBasis b σ g)⁻¹).val i j = _
    rw [← map_inv, ha]
    exact hp g
  · obtain ⟨p, hp⟩ := (h (b j) (b.coord i)).1
    refine ⟨p, fun g => ?_⟩
    change (inBasis b σ g).val i j = _
    rw [ha]
    exact hp g

lemma inBasis_kernel {m : ℕ} (b : Basis (Fin m) K V) (g : G)
    (h : inBasis b σ g = 1) : σ g = 1 := by
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_one]
  exact congrArg Units.val h

def Detects (s : Finset (Factor c)) (σ : G →* End K V) : Prop :=
  ∀ g, (∀ i ∈ s, i.rep g = 1) → IsNilpotent (σ g - 1)

theorem exists_factors [FiniteDimensional K V] (h : Regular c σ) :
    ∃ s : Finset (Factor c), Detects s σ := by
  classical
  generalize he : finrank K V = m
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    by_cases hv : Nontrivial V
    · have : Nontrivial V := hv
      by_cases hp : ∀ W, Stable σ W → W = ⊥ ∨ W = ⊤
      · let b := finBasis K V
        let f : Factor c := ⟨_, finrank_pos, inBasis b σ, inBasis_simple b hp,
          inBasis_regular b h⟩
        refine ⟨{f}, fun g hg => ?_⟩
        have hg' := inBasis_kernel b g (σ := σ) (hg f (Finset.mem_singleton_self _))
        exact ⟨1, by rw [hg', sub_self, pow_one]⟩
      obtain ⟨W, hW⟩ := not_forall.mp hp
      obtain ⟨hs, hproper⟩ := Classical.not_imp.mp hW
      obtain ⟨hb, ht⟩ := not_or.mp hproper
      have hw : finrank K W < m := by
        rw [← he]
        exact Submodule.finrank_lt ht
      have hwpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb)
      rw [finrank_bot] at hwpos
      have hq : finrank K (V ⧸ W) < m := by
        have := W.finrank_quotient_add_finrank
        omega
      obtain ⟨s, ds⟩ := ih _ hw (h.subAction hs) rfl
      obtain ⟨t, dt⟩ := ih _ hq (h.quotAction hs) rfl
      refine ⟨s ∪ t, fun g hg => unipotent_of_sub_quot hs g (ds g ?_) (dt g ?_)⟩
      · exact fun i hi => hg i (Finset.mem_union_left _ hi)
      · exact fun i hi => hg i (Finset.mem_union_right _ hi)
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hv
      refine ⟨∅, fun g _ => ⟨1, ?_⟩⟩
      exact Subsingleton.elim _ _

end PIIntegral100.SS
end

end SSBlockSeries

section SSRad

/-! Finiteness of normal unipotent subgroups via the irreducible identity component. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3Integral100 MvPolynomial InnerFormsIntegral100

namespace PIIntegral100.SS
variable {K : Type} [Field K] {n : ℕ}

lemma irr_translate {T : Set (MatG n K)} (hi : Irr T) (l r : MatG n K) :
    Irr ((fun x => l * x * r) '' T) := by
  rintro p q ⟨_,⟨x,hx,rfl⟩,hp⟩ ⟨_,⟨y,hy,rfl⟩,hq⟩
  obtain ⟨z,hz,hp',hq'⟩ := hi (changeVars l r p) (changeVars l r q)
    ⟨x,hx,by rwa [change_ev]⟩ ⟨y,hy,by rwa [change_ev]⟩
  exact ⟨_,⟨z,hz,rfl⟩,by rwa [change_ev] at hp',by rwa [change_ev] at hq'⟩

lemma part_subset (D : Subgroup (MatG n K)) : identityPart D ⊆ D := by
  rintro _ ⟨_,_,h,_,hx⟩
  exact h hx

lemma one_part (D : Subgroup (MatG n K)) : (1 : MatG n K) ∈ identityPart D := by
  refine ⟨{1},?_,Set.singleton_subset_iff.mpr D.one_mem,rfl,rfl⟩
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst x y
  exact ⟨1,rfl,hp,hq⟩

def partGroup (D : Subgroup (MatG n K)) : Subgroup (MatG n K) where
  carrier := identityPart D
  one_mem' := one_part D
  mul_mem' := by
    intro x y hx hy
    refine ⟨_,irr_prod (irr_part D) (irr_part D),?_,⟨1,one_part D,1,one_part D,one_mul _⟩,
      ⟨x,hx,y,hy,rfl⟩⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact D.mul_mem (part_subset D ha) (part_subset D hb)
  inv_mem' := by
    intro x hx
    refine ⟨_,irr_translate (irr_part D) x⁻¹ 1,?_,⟨x,hx,by simp⟩,⟨1,one_part D,by simp⟩⟩
    rintro _ ⟨a,ha,rfl⟩
    exact D.mul_mem (D.mul_mem (D.inv_mem (part_subset D hx)) (part_subset D ha)) D.one_mem

lemma part_closed (D : Subgroup (MatG n K)) (hc : ZClosed D) :
    ZClosed (partGroup D) := by
  intro x hx
  have hd : x ∈ D := hc x fun p hp => hx p fun _ ha => hp _ (part_subset D ha)
  have hw (p : Reg n K) (h : ∃ a ∈ insert x (identityPart D), eval (entriesInv a) p ≠ 0) :
      ∃ a ∈ identityPart D, eval (entriesInv a) p ≠ 0 := by
    obtain ⟨a,ha,hp⟩ := h
    rcases ha with rfl | ha
    · by_contra! h
      exact hp (hx p h)
    exact ⟨a,ha,hp⟩
  refine ⟨insert x (identityPart D),?_,Set.insert_subset hd (part_subset D),
    Set.mem_insert_of_mem _ (one_part D),Set.mem_insert _ _⟩
  intro p q hp hq
  obtain ⟨a,ha,h⟩ := irr_part D _ _ (hw p hp) (hw q hq)
  exact ⟨a,Set.mem_insert_of_mem _ ha,h⟩

lemma part_normal {H D : Subgroup (MatG n K)} (hn : NormalIn D H) :
    NormalIn (partGroup D) H := by
  refine ⟨fun _ hx => hn.1 (part_subset D hx),?_⟩
  intro g hg x hx
  refine ⟨_,irr_translate (irr_part D) g g⁻¹,?_,⟨1,one_part D,by simp⟩,⟨x,hx,rfl⟩⟩
  rintro _ ⟨a,ha,rfl⟩
  exact hn.2 g hg _ (part_subset D ha)

lemma finite_of_discrete (D : Subgroup (MatG n K)) (h : partGroup D = ⊥) : Finite D := by
  have aux (I : Ideal (Reg n K)) : ∀ S : Set (MatG n K), S ⊆ D → van S = I → S.Finite := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro S hs e
      subst I
      by_cases hi : Irr S
      · apply Set.Subsingleton.finite
        intro x hx y hy
        have hm : x⁻¹ * y ∈ partGroup D := by
          refine ⟨_,irr_translate hi x⁻¹ 1,?_,⟨x,hx,by simp⟩,⟨y,hy,mul_one _⟩⟩
          rintro _ ⟨z,hz,rfl⟩
          exact D.mul_mem (D.mul_mem (D.inv_mem (hs hx)) (hs hz)) D.one_mem
        rw [h,Subgroup.mem_bot,inv_mul_eq_one] at hm
        exact hm
      have cut (p : Reg n K) (hp : ∃ x ∈ S, eval (entriesInv x) p ≠ 0) :
          {x ∈ S | eval (entriesInv x) p = 0}.Finite := by
        refine ih (van {x ∈ S | eval (entriesInv x) p = 0}) ?_ _ (fun _ hx => hs hx.1) rfl
        refine lt_of_le_of_ne (fun q hq => mem_van.mpr fun x hx => mem_van.mp hq x hx.1) ?_
        obtain ⟨x,hx,hn⟩ := hp
        intro e
        apply hn
        apply mem_van.mp _ x hx
        rw [e]
        exact mem_van.mpr fun _ hh => hh.2
      unfold Irr at hi
      push Not at hi
      obtain ⟨p,q,hp,hq,hpq⟩ := hi
      apply ((cut p hp).union (cut q hq)).subset
      intro x hx
      by_cases he : eval (entriesInv x) p = 0
      · exact Or.inl ⟨hx,he⟩
      exact Or.inr ⟨hx,hpq x hx he⟩
  exact Set.finite_coe_iff.mpr (aux _ D (Set.Subset.refl _) rfl)

theorem finite_unipotent (H U : Subgroup (MatG n K)) (hr : GeomReductive H)
    (hc : ZClosed U) (hn : NormalIn U H) (hu : AllUnipotent U) : Finite U :=
  finite_of_discrete U (hr.2.2 (partGroup U) (part_closed U hc) (irr_part U) (part_normal hn)
    (fun x hx => hu x (part_subset U hx)))

end PIIntegral100.SS
end

end SSRad

section SSBlock

/-! The simple factors of the tautological representation give a
simultaneous regular homomorphism to a product of general linear groups.
For a geometrically reductive group the joint kernel is finite. -/
noncomputable section
namespace PIIntegral100.SS
open ResearchSupport.Defs.Ramanujan.C3Integral100 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

def standard (H : Subgroup (MatG n K)) : H →* Module.End K (Fin n → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp H.subtype)

lemma linear_matrix_eval (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (ℓ : (Fin n → K) →ₗ[K] K) :
    ℓ (A.mulVec v) = ∑ i, (∑ j, A i j * v j) * ℓ (Pi.single i 1) := by
  let x := A.mulVec v
  have hx : x = ∑ i, x i • Pi.single i (1 : K) := by
    funext j
    simp [Pi.single_apply]
  change ℓ x = _
  rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

lemma standard_regular (H : Subgroup (MatG n K)) :
    Regular (fun h : H => coord h.val) (standard H) := by
  intro v ℓ
  let p (b : Bool) : Reg n K :=
    ∑ i, (∑ j, X (b, i, j) * C (v j)) * C (ℓ (Pi.single i 1))
  constructor
  · refine ⟨p true, fun h => ?_⟩
    change ℓ (h.val.val.mulVec v) = _
    simp only [linear_matrix_eval, p, map_sum, map_mul, eval_X, eval_C]
    rfl
  · refine ⟨p false, fun h => ?_⟩
    change ℓ ((h.val⁻¹).val.mulVec v) = _
    simp only [linear_matrix_eval, p, map_sum, map_mul, eval_X, eval_C]
    rfl

variable {ι : Type} {d : ι → ℕ} {H : Subgroup (MatG n K)}

lemma kernel_closed (hc : ZClosed H) (ρ : H →* Blocks d K)
    (hr : ∀ j, RegOn (fun h : H => coord h.val) (fun h => bcoord (ρ h) j)) :
    ZClosed (ρ.ker.map H.subtype) := by
  intro g hg
  have hgH : g ∈ H := by
    apply hc
    intro p hp
    apply hg
    rintro _ ⟨x, _, rfl⟩
    exact hp x.val x.property
  let y : H := ⟨g, hgH⟩
  refine ⟨y, ?_, rfl⟩
  change ρ y = 1
  funext i
  apply Units.ext
  apply Matrix.ext
  intro a b
  let j : BSlot d := ⟨i, true, a, b⟩
  let z := bcoord (1 : Blocks d K) j
  obtain ⟨p, hp⟩ := hr j
  change ∀ x : H, bcoord (ρ x) j = eval (coord x.val) p at hp
  have he : ∀ k ∈ ρ.ker.map H.subtype, eval (entriesInv k) (p - C z) = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [map_sub, eval_C]
    change eval (coord x.val) p - z = 0
    rw [← hp x, show ρ x = 1 from hx]
    exact sub_self _
  have hh := hg _ he
  rw [map_sub, eval_C] at hh
  change bcoord (ρ y) j = z
  rw [hp y]
  exact sub_eq_zero.mp hh

lemma kernel_normal (ρ : H →* Blocks d K) : NormalIn (ρ.ker.map H.subtype) H := by
  constructor
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro g hg _ ⟨x, hx, rfl⟩
    let a : H := ⟨g, hg⟩
    refine ⟨a * x * a⁻¹, ?_, rfl⟩
    change ρ (a * x * a⁻¹) = 1
    rw [map_mul, map_mul, show ρ x = 1 from hx, map_inv, mul_one, mul_inv_cancel]

lemma kernel_finite (hr : GeomReductive H) (ρ : H →* Blocks d K)
    (hreg : ∀ j, RegOn (fun h : H => coord h.val) (fun h => bcoord (ρ h) j))
    (hu : ∀ x, ρ x = 1 → IsNilpotent (standard H x - 1)) : Finite ρ.ker := by
  have hun : AllUnipotent (ρ.ker.map H.subtype) := by
    rintro _ ⟨x, hx, rfl⟩
    have ht := (hu x hx).map LinearMap.toMatrixAlgEquiv'
    change IsNilpotent (LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' x.val.val - 1)) at ht
    rw [map_sub, map_one, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] at ht
    exact ht
  have := finite_unipotent H _ hr (kernel_closed hr.1 ρ hreg) (kernel_normal ρ) hun
  let f : ρ.ker → ρ.ker.map H.subtype := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
  exact Finite.of_injective f fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ρ.ker.map H.subtype => z.val) he))

theorem exists_blocks (H : Subgroup (MatG n K)) (hr : GeomReductive H) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (ρ : H →* Blocks d K),
      (∀ i, 0 < d i) ∧ Finite ρ.ker ∧
      (∀ i, Irred ((Pi.evalMonoidHom (fun j => MatG (d j) K) i).comp ρ)) ∧
      ∀ j, RegOn (fun h : H => coord h.val) (fun h => bcoord (ρ h) j) := by
  classical
  obtain ⟨s, hs⟩ := exists_factors (standard_regular H)
  let d : s → ℕ := fun i => i.val.d
  let ρ : H →* Blocks d K := MonoidHom.pi (fun i : s => i.val.rep)
  have hreg : ∀ j, RegOn (fun h : H => coord h.val) (fun h => bcoord (ρ h) j) :=
    fun j => j.1.val.regular j.2
  refine ⟨s, inferInstance, d, ρ, fun i => i.val.pos, kernel_finite hr ρ hreg ?_,
    fun i => i.val.simple, hreg⟩
  intro x hx
  exact hs x fun i hi => congrFun hx (⟨i, hi⟩ : s)

end PIIntegral100.SS
end

end SSBlock

section SSBlockLift

/-! Polynomial averaging on a geometrically reductive matrix group.
Products over the finite joint kernel descend to the irreducible
blocks after applying Frobenius. -/
noncomputable section
namespace PIIntegral100.SS
open ResearchSupport.Defs.Ramanujan.C3Integral100

theorem plift {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP K p] (H : Subgroup (MatG n K)) (hr : GeomReductive H) :
    PLift (fun h : H => coord h.val) := by
  classical
  obtain ⟨ι, _, d, ρ, _, _, hir, hreg⟩ := exists_blocks H hr
  let : Fintype ρ.ker := Fintype.ofFinite _
  exact Norm.lift_norm ρ p (BK.plift ρ (BK.invariant (p := p) ρ hir))
    (descend p hr.1 hr.2.1 ρ hreg) (fun _ => Norm.left_regular)

end PIIntegral100.SS
end

end SSBlockLift
