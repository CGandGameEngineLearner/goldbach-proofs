import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/SmoothInductionReciprocity/StandardLevi.lean 2a12d175f66fdca036b4747e8c2ac67d534a48aec96cb055926e7bc60b81de07
lean/Conjectures/GeneralizedRamanujan/NeutralHeckeEmbedding/HeckeEmbedding.lean 07a699bbf3dff97ce7ee2b71f02e745cf3ca86729958edc6b51eaba16e563ee5
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
/-! Matrix presentations of quasi-split connected reductive groups, IV C3Integral100.
Both the matrix and its inverse are coordinates. Geometric reducedness
is imposed by descent of the full vanishing ideal over the algebraic
closure, not by testing equations only on the ground-field points. -/
namespace ResearchSupport.Defs.Ramanujan.C3Integral100
noncomputable section
open MvPolynomial
abbrev MatGroup (n : ℕ) (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin n) F
abbrev MatrixSlot (n : ℕ) := Bool × Fin n × Fin n
abbrev Reg (n : ℕ) (F : Type) [Field F] := MvPolynomial (MatrixSlot n) F

variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}

def entriesInv (x : MatGroup n K) (i : MatrixSlot n) : K :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

def ZClosed (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ x : MatGroup n K, (∀ p : Reg n K, (∀ h ∈ H, eval (entriesInv h) p = 0) →
    eval (entriesInv x) p = 0) → x ∈ H

def ZIrreducible (H : Subgroup (MatGroup n K)) : Prop :=
  ∀ p q : Reg n K, (∃ h ∈ H, eval (entriesInv h) p ≠ 0) →
    (∃ h ∈ H, eval (entriesInv h) q ≠ 0) →
    ∃ h ∈ H, eval (entriesInv h) p ≠ 0 ∧ eval (entriesInv h) q ≠ 0

def NormalIn (U H : Subgroup (MatGroup n K)) : Prop :=
  U ≤ H ∧ ∀ g ∈ H, ∀ x ∈ U, g*x*g⁻¹ ∈ U

def AllUnipotent (U : Subgroup (MatGroup n K)) : Prop :=
  ∀ x ∈ U, IsNilpotent (x.val - 1)

def GeomReductive (H : Subgroup (MatGroup n K)) : Prop :=
  ZClosed H ∧ ZIrreducible H ∧ ∀ U, ZClosed U → ZIrreducible U →
    NormalIn U H → AllUnipotent U → U = ⊥

def IsBorelOf (B H : Subgroup (MatGroup n K)) : Prop :=
  B ≤ H ∧ ZClosed B ∧ ZIrreducible B ∧ Group.IsSolvable B ∧
    ∀ C : Subgroup (MatGroup n K), B ≤ C → C ≤ H → ZClosed C → ZIrreducible C →
      Group.IsSolvable C → C = B

def IsUnipotentRadicalOf (U H : Subgroup (MatGroup n K)) : Prop :=
  ZClosed U ∧ ZIrreducible U ∧ NormalIn U H ∧ AllUnipotent U ∧
    ∀ R, ZClosed R → ZIrreducible R → NormalIn R H → AllUnipotent R → R ≤ U

structure GroupModel (F : Type) [Field F] (n : ℕ) where
  equations : Set (Reg n F)
  points : ∀ (K : Type) [Field K] [Algebra F K], Subgroup (MatGroup n K)
  cut : ∀ (K : Type) [Field K] [Algebra F K] (x : MatGroup n K),
    x ∈ points K ↔ ∀ p ∈ equations, eval₂ (algebraMap F K) (entriesInv x) p = 0
  geometricIdeal : ∀ p : Reg n (AlgebraicClosure F),
    (∀ x ∈ points (AlgebraicClosure F), eval (entriesInv x) p = 0) →
    p ∈ Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' equations)

abbrev GroupModel.geom (H : GroupModel F n) := H.points (AlgebraicClosure F)

structure QuasiSplitModel (F : Type) [Field F] (n : ℕ) where
  group : GroupModel F n
  borel : GroupModel F n
  reductive : GeomReductive group.geom
  definedBorel : IsBorelOf borel.geom group.geom

def IsProperParabolic (G : QuasiSplitModel F n) (P : GroupModel F n) : Prop :=
  P.geom < G.group.geom ∧ ∃ B, IsBorelOf B G.group.geom ∧ B ≤ P.geom

variable [Algebra F K] [Algebra F L]

theorem modelBaseChange (H : GroupModel F n) (f : K →ₐ[F] L) (x : MatGroup n K) :
    Matrix.GeneralLinearGroup.map f.toRingHom x ∈ H.points L ↔ x ∈ H.points K := by
  rw [H.cut,H.cut]
  have eq : entriesInv (Matrix.GeneralLinearGroup.map f.toRingHom x) =
      f.toRingHom ∘ entriesInv x := by
    funext i
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [eq]
  have he : f.toRingHom.comp (algebraMap F K) = algebraMap F L :=
    RingHom.ext fun a => f.commutes a
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [← he,← eval₂_comp_left]
  exact map_eq_zero_iff _ f.injective

theorem modelClosed (H : GroupModel F n) : ZClosed (H.points K) := by
  intro x hx
  rw [H.cut]
  intro p hp
  rw [eval₂_eq_eval_map]
  apply hx
  intro y hy
  rw [← eval₂_eq_eval_map]
  exact (H.cut K y).mp hy p hp

theorem geometricInclusion (H G : GroupModel F n) (h : H.geom ≤ G.geom) :
    H.points K ≤ G.points K := by
  let L := AlgebraicClosure K
  let f : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  intro x hx
  rw [← modelBaseChange G i x]
  let y := Matrix.GeneralLinearGroup.map i.toRingHom x
  have hy : y ∈ H.points L := (modelBaseChange H i x).mpr hx
  let ev := eval₂Hom f.toRingHom (entriesInv y)
  have he (p : Reg n F) : ev (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) =
      eval₂ (algebraMap F L) (entriesInv y) p := by
    unfold ev
    rw [eval₂Hom_map_hom,show f.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F L from RingHom.ext fun a => f.commutes a]
    rfl
  have hi : Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations)
      ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,he]
    exact (H.cut L y).mp hy p hp
  change y ∈ G.points L
  rw [G.cut]
  intro p hp
  rw [← he,← RingHom.mem_ker]
  apply hi
  apply H.geometricIdeal
  intro a ha
  rw [← eval₂_eq_eval_map]
  exact (G.cut _ a).mp (h ha) p hp

end
end ResearchSupport.Defs.Ramanujan.C3Integral100



namespace ResearchSupport.Defs.Ramanujan.C3Integral100
noncomputable section
open Filter
open scoped RestrictedProduct
variable {F K : Type} [Field F] [Field K] {n : ℕ}

def integralGL (v : ValuationSubring K) (n : ℕ) : Subgroup (MatGroup n K) where
  carrier := {x | (∀ i j, x.val i j ∈ v) ∧ (∀ i j, (x⁻¹).val i j ∈ v)}
  one_mem' := by
    have ho : ∀ i j, (1 : Matrix (Fin n) (Fin n) K) i j ∈ v := by
      intro i j
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨ho,by rw [inv_one]; exact ho⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨fun i j => ?_,fun i j => ?_⟩
    · rw [Units.val_mul,Matrix.mul_apply]
      exact v.sum_mem fun k _ => mul_mem (hx.1 i k) (hy.1 k j)
    · rw [mul_inv_rev,Units.val_mul,Matrix.mul_apply]
      exact v.sum_mem fun k _ => mul_mem (hy.2 i k) (hx.2 k j)
  inv_mem' := by
    intro x hx
    exact ⟨hx.2,by rw [inv_inv];exact hx.1⟩

namespace GroupModel
variable (H : GroupModel F n)

def localPoints (v : Ramanujan.Place F) : Subgroup (MatGroup n (LocalField v)) :=
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  H.points (LocalField v)

def level (v : Ramanujan.Place F) : Subgroup (H.localPoints v) :=
  (integralGL (LocalIntegers v) n).comap (H.localPoints v).subtype

abbrev adelic := AdelicGroup H.level

def atLocal (v : Ramanujan.Place F) : H.points F →* H.localPoints v := by
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  let i : F →ₐ[F] LocalField v := Algebra.ofId F (LocalField v)
  exact ((Matrix.GeneralLinearGroup.map i.toRingHom).comp (H.points F).subtype).codRestrict
    (H.localPoints v) (fun x => (modelBaseChange H i x.val).mpr x.property)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
include k in
theorem integralAtAlmostAll (x : H.points F) :
    ∀ᶠ v in cofinite, H.atLocal v x ∈ H.level v := by
  have he (y : MatGroup n F) :
      ∀ᶠ v : Ramanujan.Place F in cofinite, ∀ i j, embedLocal v (y.val i j) ∈ LocalIntegers v := by
    simp only [Filter.eventually_all]
    exact fun i j => integralAlmostEverywhere k _
  filter_upwards [he x.val,he (x.val⁻¹)] with v hv hi
  exact ⟨hv,hi⟩

def diagonal : H.points F →* H.adelic where
  toFun x := ⟨fun v => H.atLocal v x,H.integralAtAlmostAll k x⟩
  map_one' := by apply RestrictedProduct.ext; intro v; exact (H.atLocal v).map_one
  map_mul' x y := by apply RestrictedProduct.ext; intro v; exact (H.atLocal v).map_mul x y

end GroupModel
end
end ResearchSupport.Defs.Ramanujan.C3Integral100

namespace ResearchSupport.Defs.Ramanujan.C3Integral100
noncomputable section
open Field
variable {F : Type} [Field F] {n : ℕ}

def SepEntries (x : MatGroup n (AlgebraicClosure F)) : Prop :=
  ∀ i j, IsSeparable F (x.val i j)

def galMatrix (g : absoluteGaloisGroup F) :=
  Matrix.GeneralLinearGroup.map (n := Fin n) g.toRingEquiv.toRingHom

structure InnerCocycle (H : GroupModel F n) where
  z : absoluteGaloisGroup F → MatGroup n (AlgebraicClosure F)
  inside : ∀ g, z g ∈ H.geom
  separable : ∀ g, SepEntries (z g)
  smooth : IsLocallyConstant z
  cocycle : ∀ g h, z (g*h) = z g * galMatrix g (z h)

variable {H : GroupModel F n}

def Cohomologous (a b : InnerCocycle H) : Prop :=
  ∃ x ∈ H.geom, SepEntries x ∧ ∀ g, b.z g = x⁻¹ * a.z g * galMatrix g x

def InnerCocycle.trivial (H : GroupModel F n) : InnerCocycle H where
  z := fun _ => 1
  inside _ := one_mem _
  separable _ := by
    intro i j
    rw [Units.val_one,Matrix.one_apply]
    split
    · simpa using isSeparable_algebraMap (K := AlgebraicClosure F) (1 : F)
    · simpa using isSeparable_algebraMap (K := AlgebraicClosure F) (0 : F)
  smooth := IsLocallyConstant.const 1
  cocycle _ _ := by simp

def SplitAt (a : InnerCocycle H) (v : Ramanujan.Place F) : Prop :=
  let K := LocalField v
  letI : Algebra F K := (embedLocal v).toAlgebra
  let L := AlgebraicClosure K
  ∃ i : AlgebraicClosure F →ₐ[F] L, ∃ x ∈ H.points L, SepEntries (F := K) x ∧
    ∀ (s : absoluteGaloisGroup K) (g : absoluteGaloisGroup F),
      (∀ y, s.toRingEquiv (i y) = i (g.toRingEquiv y)) →
      Matrix.GeneralLinearGroup.map i.toRingHom (a.z g) = x⁻¹ * galMatrix s x

structure PureInnerIndex (H : GroupModel F n) where
  I : Type
  [finite : Finite I]
  neutral : I
  rep : I → InnerCocycle H
  base : rep neutral = InnerCocycle.trivial H
  locallyTrivial : ∀ i v, SplitAt (rep i) v
  exhaust : ∀ a : InnerCocycle H, (∀ v, SplitAt a v) → ∃ i, Cohomologous (rep i) a
  separated : ∀ i j, Cohomologous (rep i) (rep j) → i = j

end
end ResearchSupport.Defs.Ramanujan.C3Integral100
namespace ResearchSupport.Defs.Ramanujan.C3Integral100
noncomputable section
open GroupModel MeasureTheory Field
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}

/-- A matrix descent of the inner form. At a place the splitting is
x_v = b_v i_v(u) in H, so it trivializes the same cocycle as u. -/
structure InnerPresentation (a : InnerCocycle H) where
  model : GroupModel F n
  u : MatGroup n (AlgebraicClosure F)
  separable : SepEntries (F := F) u
  splits : ∀ g, u⁻¹ * galMatrix g u = a.z g
  descent : ∀ y, y ∈ model.geom ↔ u⁻¹ * y * u ∈ H.geom
  b : ∀ v : Ramanujan.Place F, MatGroup n (LocalField v)
  chart : ∀ v : Ramanujan.Place F,
    let K := LocalField v
    letI : Algebra F K := (embedLocal v).toAlgebra
    ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K,
      Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) (b v) *
        Matrix.GeneralLinearGroup.map i.toRingHom u ∈ H.points (AlgebraicClosure K)
  transfer : model.adelic ≃ₜ* H.adelic
  coordinates : ∀ x v, (transfer x v).val = b v * (x v).val * (b v)⁻¹

def InnerPresentation.identity (H : GroupModel F n) :
    InnerPresentation (InnerCocycle.trivial H) where
  model := H
  u := 1
  separable := (InnerCocycle.trivial H).separable 1
  splits _ := by simp [InnerCocycle.trivial]
  descent _ := by simp
  b _ := 1
  chart v := by
    let K := LocalField v
    let _ : Algebra F K := (embedLocal v).toAlgebra
    exact ⟨IsAlgClosed.lift, by simp⟩
  transfer := ContinuousMulEquiv.refl _
  coordinates _ _ := by simp

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a)

def InnerPresentation.rational : Subgroup H.adelic :=
  (P.model.diagonal k).range.map P.transfer.toMulEquiv.toMonoidHom

theorem identity_rational :
    (InnerPresentation.identity H).rational k = (H.diagonal k).range := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · exact fun h => ⟨x,h,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3Integral100
