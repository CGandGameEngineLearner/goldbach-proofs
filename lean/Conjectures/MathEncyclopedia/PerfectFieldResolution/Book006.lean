import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Trace.Basic
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.LinearAlgebra.Semilinear
section
/-!
# Saturated subspaces for a semilinear system

Let `σ` be an automorphism of a field `k` with finite fixed field, and let
the `C i` be `σ`-semilinear endomorphisms of a finite-dimensional space.
A subspace is saturated if it is stable under every `C i` and the induced
maps on the quotient are jointly injective.

`finite_saturated_subspaces` proves finiteness by induction on dimension.
For a maximal proper stable subspace `U` and a saturated subspace `W`,
the intersection `J = W ∩ U` is saturated in `U`. Either `W = J` or
`W` is the kernel of an equivariant map to `U / J`. Such maps form a
finite set by descent to the fixed field.

`exists_finite_cover_of_chains` treats chains of subspaces, each of which
is an intersection of preimages of other subspaces in the same chain.
-/

section

namespace OAI.LinearAlgebra.Semilinear

open Module

variable {k E F ι : Type*} [Field k] [AddCommGroup E] [AddCommGroup F]
  [Module k E] [Module k F] {σ : k →+* k}

/-- Finiteness of equivariant linear maps between finite-dimensional semilinear
systems with jointly injective target. -/
theorem finite_equivariant_maps [Module.Finite k E] [Module.Finite k F]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) (D : ι → F →ₛₗ[σ] F)
    (hD : ∀ x y : F, (∀ i, D i x = D i y) → x = y) :
    {f : E →ₗ[k] F | ∀ i x, f (C i x) = D i (f x)}.Finite := by
  set S := {f : E →ₗ[k] F | ∀ i x, f (C i x) = D i (f x)}
  -- Pick a k-basis for the span of the equivariant maps from those maps.
  obtain ⟨b, hsub, hspan, hlin⟩ := exists_linearIndependent k S
  have := hlin.finite
  let := Fintype.ofFinite b
  let L : (b → k) → E →ₗ[k] F := fun a ↦ ∑ j : b, a j • j.val
  have hfin : {a : b → k | ∀ j, σ (a j) = a j}.Finite := Set.Finite.pi' (fun _ ↦ hf)
  refine (hfin.image L).subset ?_
  intro f h
  obtain ⟨a, ha⟩ : ∃ a, L a = f := by
    apply (Submodule.mem_span_range_iff_exists_fun k (v := Subtype.val)).mp
    rw [Subtype.range_val, hspan]
    exact Submodule.subset_span h
  -- For f equivariant, its coordinates a are in the fixed field. Indeed,
  -- applying inverse σ to coordinates leaves its composites with every D i unchanged.
  choose c hc using fun j ↦ hs (a j)
  have e : L c = f := by
    ext x
    apply hD
    intro i
    have e' (j : b) : j.val (C i x) = D i (j.val x) := hsub j.property i x
    rw [← h i x, ← ha]
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smulₛₗ,
      hc, e']
  have eca : ∀ j, c j = a j := Fintype.linearIndependent_iffₛ.mp hlin c a (e.trans ha.symm)
  exact ⟨c, fun j ↦ (hc j).trans (eca j).symm, e⟩

-- Project E along W onto U / (W ∩ U).
private lemma exists_projection {U W : Submodule k E} (h : U ⊔ W = ⊤)
    {J : Submodule k U} (hJ : W.comap U.subtype = J) :
    ∃ f : E →ₗ[k] U ⧸ J, ∀ x (y : U), f x = J.mkQ y ↔ x - (y : E) ∈ W := by
  have ex (x : E) : ∃ y : U, x - (y : E) ∈ W := by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ W from h.symm ▸ trivial)
    exact ⟨⟨u, hu⟩, by simpa using hw⟩
  choose u hu using ex
  have e (x : E) (y : U) : J.mkQ (u x) = J.mkQ y ↔ x - (y : E) ∈ W := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hJ]
    change (u x : E) - (y : E) ∈ W ↔ _
    rw [← sub_sub_sub_cancel_left (y : E) (u x : E) x, W.sub_mem_iff_left (hu x)]
  refine ⟨⟨⟨fun x ↦ J.mkQ (u x), ?_⟩, ?_⟩, e⟩
  · intro x y
    rw [← map_add, e, Submodule.coe_add, add_sub_add_comm]
    exact W.add_mem (hu x) (hu y)
  · intro a x
    change J.mkQ (u (a • x)) = a • J.mkQ (u x)
    rw [← map_smul, e, Submodule.coe_smul_of_tower, ← smul_sub]
    exact W.smul_mem a (hu x)

/-- Finiteness of saturated subspaces of a finite-dimensional semilinear system
over a field with finite fixed field. -/
theorem finite_saturated_subspaces [Module.Finite k E]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) :
    {W : Submodule k E | ∀ x, x ∈ W ↔ ∀ i, C i x ∈ W}.Finite := by
  induction h : finrank k E using Nat.strong_induction_on generalizing E with | ind n ih =>
  cases subsingleton_or_nontrivial (Submodule k E)
  · exact Set.Finite.of_subsingleton _
  let stable (U : Submodule k E) := ∀ i, ∀ x ∈ U, C i x ∈ U
  have stbot : stable ⊥ := by simp [stable]
  obtain ⟨U, -, ⟨hproper, hU⟩, hmax⟩ :=
    exists_maximal_ge_of_wellFoundedGT (fun U => U ≠ ⊤ ∧ stable U) ⊥ ⟨bot_ne_top, stbot⟩
  let C' : ι → U →ₛₗ[σ] U := fun i ↦ (C i).restrict (hU i)
  let S := {W : Submodule k E | ∀ x, x ∈ W ↔ ∀ i, C i x ∈ W}
  let r : Submodule k E → Submodule k U := fun W ↦ W.comap U.subtype
  have hsub : r '' S ⊆ {J | ∀ x, x ∈ J ↔ ∀ i, C' i x ∈ J} := by
    rintro _ ⟨W, hW, rfl⟩ x
    exact hW x
  apply Set.Finite.of_finite_fibers r
  · exact (ih _ ((Submodule.finrank_lt hproper).trans_eq h) C' rfl).subset hsub
  intro J hJ
  have hsat := hsub hJ
  -- Taking the quotient of U by J gives a jointly injective system.
  let D : ι → (U ⧸ J) →ₛₗ[σ] U ⧸ J :=
    fun i ↦ J.mapQ J (C' i) (fun x hx ↦ (hsat x).mp hx i)
  have hD : ∀ x y, (∀ i, D i x = D i y) → x = y := by
    intro x y
    obtain ⟨x, rfl⟩ := J.mkQ_surjective x
    obtain ⟨y, rfl⟩ := J.mkQ_surjective y
    intro hxy
    refine (Submodule.Quotient.eq J).mpr ((hsat _).mpr (fun i ↦ ?_))
    rw [map_sub]
    exact (Submodule.Quotient.eq J).mp (hxy i)
  refine (((finite_equivariant_maps hs hf C D hD).image LinearMap.ker).insert
    (J.map U.subtype)).subset ?_
  rintro W ⟨hW, hres : W.comap U.subtype = J⟩
  by_cases hsup : U ⊔ W = ⊤
  · -- W is the kernel of some equivariant linear map E → U / J.
    right
    obtain ⟨f, ef⟩ := exists_projection hsup hres
    refine ⟨f, fun i x ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := J.mkQ_surjective (f x)
      rw [← hy]
      apply (ef _ (C' i y)).mpr
      change C i x - C i y ∈ W
      rw [← map_sub]
      exact (hW _).mp ((ef _ _).mp hy.symm) i
    · ext x
      rw [LinearMap.mem_ker]
      simpa only [map_zero, Submodule.coe_zero, sub_zero] using ef x 0
  · -- W ≤ U, hence W = J as a submodule of E.
    left
    have st : stable (U ⊔ W) := by
      intro i x hx
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr
        ⟨_, hU i _ hu, _, (hW _).mp hw i, (map_add (C i) u w).symm⟩
    have le : W ≤ U := le_sup_right.trans (hmax ⟨hsup, st⟩ le_sup_left)
    rw [← hres, Submodule.map_comap_subtype, inf_eq_right.mpr le]

/-- Finite-state version of `finite_saturated_subspaces`, where each operator is equipped
with an action `j ↦ t j i` on a finite set of states. -/
theorem finite_saturated_families [Module.Finite k E]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) {J : Type*} [Finite J] (t : J → ι → J) :
    {W : J → Submodule k E | ∀ j x, x ∈ W j ↔ ∀ i, C i x ∈ W (t j i)}.Finite := by
  classical
  -- Encode the states in the product space J → E, with one operator per edge
  -- (apply C i to the source coordinate and write to the target coordinate).
  -- Postulated family saturation gives saturation of the product subspace.
  let s := LinearMap.single k (fun _ : J ↦ E)
  let D : J × ι → (J → E) →ₛₗ[σ] J → E :=
    fun ji ↦ (s (t ji.1 ji.2)).comp ((C ji.2).comp (LinearMap.proj ji.1))
  have mem (W : J → Submodule k E) (j : J) (x : E) :
      s j x ∈ Submodule.pi Set.univ W ↔ x ∈ W j := by
    rw [Submodule.mem_pi]
    constructor
    · intro h
      simpa [s] using h j trivial
    · rintro h j' -
      by_cases e : j' = j
      · simpa [e, s] using h
      · simp [s, e]
  apply Set.Finite.of_finite_image (f := Submodule.pi Set.univ)
  · apply (finite_saturated_subspaces hs hf D).subset
    rintro _ ⟨W, hW, rfl⟩ x
    rw [Submodule.mem_pi]
    constructor
    · intro hx ji
      exact (mem _ _ _).mpr ((hW _ _).mp (hx ji.1 trivial) ji.2)
    · intro hx j _
      exact (hW j _).mpr (fun i ↦ (mem _ _ _).mp (hx (j, i)))
  · intro W _ W' _ e
    ext j x
    rw [← mem, ← mem, e]

/-- A finite set contains every chain of subspaces in which each member
is the simultaneous preimage of a tuple in the chain. -/
theorem exists_finite_cover_of_chains [Module.Finite k E] [Finite ι]
    (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    (C : ι → E →ₛₗ[σ] E) :
    ∃ P : Set (Submodule k E), P.Finite ∧
      ∀ S : Set (Submodule k E), IsChain (· ≤ ·) S →
      (∀ w ∈ S, ∃ r : ι → S, ∀ x, x ∈ w ↔ ∀ i, C i x ∈ (r i).val) →
      S ⊆ P := by
  let J := Fin (finrank k E + 1)
  let fam (t : J → ι → J) :=
    {W : J → Submodule k E | ∀ j x, x ∈ W j ↔ ∀ i, C i x ∈ W (t j i)}
  refine ⟨⋃ t, ⋃ W ∈ fam t, Set.range W, Set.finite_iUnion (fun t ↦
    (finite_saturated_families hs hf C t).biUnion (fun W _ ↦ Set.finite_range W)), ?_⟩
  intro S hS hpre w hw
  -- Index the chain by dimension; pad to a family indexed by J.
  let d : S → J := fun u ↦ ⟨_, Nat.lt_succ_of_le u.val.finrank_le⟩
  have hinj : Function.Injective d := by
    intro u v e
    have he := congrArg Fin.val e
    apply Subtype.ext
    rcases hS.total u.property v.property with h | h
    · exact Submodule.eq_of_le_of_finrank_eq h he
    · exact (Submodule.eq_of_le_of_finrank_eq h he.symm).symm
  have : Nonempty S := ⟨⟨w, hw⟩⟩
  let W : J → Submodule k E := fun j ↦ (Function.invFun d j).val
  have hd (u : S) : W (d u) = u.val :=
    congrArg Subtype.val (Function.leftInverse_invFun hinj u)
  choose r hr using fun j ↦ hpre (W j) (Function.invFun d j).property
  let t : J → ι → J := fun j i ↦ d (r j i)
  have hmem : W ∈ fam t := fun j x ↦ by simpa only [t, hd] using hr j x
  exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion₂.mpr ⟨W, hmem, _, hd ⟨w, hw⟩⟩⟩

end OAI.LinearAlgebra.Semilinear
end
-- <<< OAI.LinearAlgebra.Semilinear


-- >>> OAI.LinearAlgebra.Unitriangular.Basic
section
/-!
# Unitriangular matrices

An upper unitriangular matrix is determined by its entries strictly above the diagonal.
We construct the group law by decomposing a matrix into a leading principal block and
the last column. We also describe change of scalars, dilation and block sums.
-/

section

noncomputable section

namespace OAI.LinearAlgebra

/-- Upper unitriangular matrices. -/
structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0

namespace Unitriangular

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}

instance : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩

@[simp] theorem diag_one_apply (x : Unitriangular n R) (i : Fin n) : x.toMatrix i i = 1 := x.diag_one i
@[simp] theorem apply_diag (x : Unitriangular n R) (i : Fin n) : x i i = 1 := x.diag_one i


theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  apply Unitriangular.ext; intro i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']

/-- Strictly upper triangular indices. -/
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Build from upper entries. -/
def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']

theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dite_eq_left h

/-- Identify by upper entries. -/
def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)

@[simp] theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x ij.val.1 ij.val.2 := rfl

instance : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩

theorem one_apply (i j) : (1 : Unitriangular n R) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h

theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl

instance : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }

theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl

theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl

instance : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)

instance : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩

instance : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩

/-- Action on column vectors. -/
def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin

theorem actVec_apply (x : Unitriangular n R) (v) (i) :
    x.actVec v i = ∑ j, x i j * v j := rfl

@[simp] theorem actVec_one (v) : (1 : Unitriangular n R).actVec v = v := by
  simp [actVec, toMatrix_one]

@[simp] theorem actVec_mul (x y : Unitriangular n R) (v) :
    (x * y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]

/-- Restrict to a leading principal submatrix. -/
def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]

theorem leadingBlock_apply (h : m ≤ n) (x : Unitriangular n R) (i j) :
    leadingBlock h x i j = x (i.castLE h) (j.castLE h) := rfl

@[simp] theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl

@[simp] theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl

theorem leadingBlock_succ_apply (x : Unitriangular (n + 1) R) (i j) :
    leadingBlock (Nat.le_succ n) x i j = x i.castSucc j.castSucc := rfl

section Column

/-- Last column, without its final 1. -/
def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)

theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl

@[simp] theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne

theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl

theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h

/-- Append the given last column. -/
def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]

@[simp] theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]

@[simp] theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]

@[simp] theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..

@[simp] theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..

@[simp] theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)

theorem snoc_mul_snoc (x y : Unitriangular n R) (v w) :
    x.snoc v * y.snoc w = (x * y).snoc (x.actVec w + v) := by
  apply ext_lastCol <;> simp [lastCol_mul]

@[simp] theorem snoc_zero : (1 : Unitriangular n R).snoc 0 = 1 := by
  apply ext_lastCol <;> simp

theorem leadingBlock_surjective (h : m ≤ n) :
    Function.Surjective (leadingBlock h : Unitriangular n R → Unitriangular m R) := by
  induction n, h using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ n h ih =>
    intro x
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x.snoc 0, by rw [← leadingBlock_leadingBlock h (Nat.le_succ n), leadingBlock_snoc]⟩

end Column

theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩

instance : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec

theorem lastCol_inv (x : Unitriangular (n + 1) R) :
    x⁻¹.lastCol = -(leadingBlock (Nat.le_succ n) x)⁻¹.actVec x.lastCol := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_inv, ← lastCol_mul, inv_mul_cancel, lastCol_one]

theorem snoc_inv (x : Unitriangular n R) (v) :
    (x.snoc v)⁻¹ = x⁻¹.snoc (-x⁻¹.actVec v) := by
  apply ext_lastCol <;> simp [lastCol_inv]

/-- The kernel of restriction to the leading principal block as a copy of the additive column group. -/
def lastColumnHom : Multiplicative (Fin n → R) →* Unitriangular (n + 1) R where
  toFun v := (1 : Unitriangular n R).snoc v.toAdd
  map_one' := snoc_zero
  map_mul' v w := by rw [snoc_mul_snoc, one_mul, actVec_one, add_comm w.toAdd]; rfl

theorem lastColumnHom_apply (v : Multiplicative (Fin n → R)) :
    lastColumnHom v = (1 : Unitriangular n R).snoc v.toAdd := rfl

theorem lastColumnHom_mul (v) (x : Unitriangular (n + 1) R) :
    lastColumnHom v * x = (leadingBlock (Nat.le_succ n) x).snoc (x.lastCol + v.toAdd) := by
  apply ext_lastCol <;> simp [lastColumnHom_apply, lastCol_mul]

theorem lastColumnHom_injective : Function.Injective (lastColumnHom (n := n) (R := R)) := by
  intro v w e
  have := congrArg lastCol e
  rw [lastColumnHom_apply, lastColumnHom_apply, lastCol_snoc, lastCol_snoc] at this
  exact Multiplicative.toAdd.injective this

theorem lastColumnHom_range (x : Unitriangular (n + 1) R) :
    (∃ v, lastColumnHom v = x) ↔ leadingBlock (Nat.le_succ n) x = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact leadingBlock_snoc ..
  · intro h
    exact ⟨Multiplicative.ofAdd x.lastCol,
      (show (1 : Unitriangular n R).snoc x.lastCol = x by rw [← h, snoc_lastCol])⟩

theorem mul_lastColumnHom (x : Unitriangular (n + 1) R) (v) :
    x * lastColumnHom v = lastColumnHom
      (Multiplicative.ofAdd ((leadingBlock (Nat.le_succ n) x).actVec v.toAdd)) * x := by
  rw [lastColumnHom_mul]
  apply ext_lastCol
  · simp [lastColumnHom_apply]
  · rw [lastCol_mul, lastColumnHom_apply, lastCol_snoc, lastCol_snoc]
    exact add_comm _ _

section Map

/-- Entrywise application of a ring map. -/
def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]

@[simp] theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl

@[simp] theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl

theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl

theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ e => ext fun i j => hf (congrArg (fun z : Unitriangular n S => z i j) e)

theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]

@[simp] theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl

@[simp] theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl

@[simp] theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp

theorem actVec_map (f : R →+* S) (x : Unitriangular n R) (v) :
    (map f x).actVec (f ∘ v) = f ∘ x.actVec v := by
  funext i
  simp [actVec_apply]

theorem upperEquiv_one : upperEquiv (1 : Unitriangular n R) = 0 :=
  funext fun i => one_apply_ne i.property.ne

theorem ofUpper_upperEquiv (g : Unitriangular n R) : ofUpper (upperEquiv g) = g :=
  upperEquiv.symm_apply_apply g

theorem ofUpper_zero : ofUpper (0 : UpperIndex n → R) = 1 := by
  rw [← upperEquiv_one, ofUpper_upperEquiv]

theorem map_ofUpper (φ : R →+* S) (x : UpperIndex n → R) :
    map φ (ofUpper x) = ofUpper (φ ∘ x) :=
  ext_lt fun _ _ hij => by simp [ofUpper_apply _ hij]

theorem upperEquiv_map (φ : R →+* S) (g : Unitriangular n R) :
    upperEquiv (map φ g) = φ ∘ upperEquiv g := rfl

theorem exists_map (f : R →+* S) {g : Unitriangular n S} (hg : ∀ i j, g i j ∈ Set.range f) :
    ∃ g₀ : Unitriangular n R, map f g₀ = g := by
  choose a ha using hg
  refine ⟨ofUpper (fun i => a i.val.1 i.val.2), ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply _ h]
  exact ha i j

variable {σ : Type*} [SetLike σ R] [SubringClass σ R]

theorem exists_subtype (s : σ) {g : Unitriangular n R} (hg : ∀ i j, g i j ∈ s) :
    ∃ g₀ : Unitriangular n s, map (SubringClass.subtype s) g₀ = g :=
  exists_map _ fun i j => ⟨⟨_, hg i j⟩, rfl⟩

end Map

section Scale

/-- Positive-weight dilation. No assumption that the parameter is a unit. -/
def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = _
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]

theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    scale a x i j = a ^ (j.val - i.val) * x i j := rfl

theorem scale_mul (a b : R) (x : Unitriangular n R) : scale (a * b) x = scale a (scale b x) :=
  ext fun i j => by rw [scale_apply, scale_apply, scale_apply, mul_pow, mul_assoc]

@[simp] theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  ext fun i j => by rw [scale_apply, one_pow, one_mul]

@[simp] theorem scale_zero (x : Unitriangular n R) : scale 0 x = 1 :=
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]

theorem leadingBlock_scale (h : m ≤ n) (a : R) (x : Unitriangular n R) :
    leadingBlock h (scale a x) = scale a (leadingBlock h x) := rfl

theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]

end Scale

section Block

/-- Diagonal blocks. -/
def blockDiagonal (x : Unitriangular m R) (y : Unitriangular n R) : Unitriangular (m + n) R where
  toMatrix := Matrix.of fun i j =>
    Fin.addCases
      (fun i => Fin.addCases (x i) (fun _ => 0) j)
      (fun i => Fin.addCases (fun _ => 0) (y i) j) i
  diag_one i := by induction i using Fin.addCases <;> simp
  below_diag_zero {i j} hij := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    · exact x.below_diag_zero hij
    · exact y.below_diag_zero (by simpa using hij)

variable (x : Unitriangular m R) (y : Unitriangular n R)

@[simp] theorem blockDiagonal_left_left (i j : Fin m) :
    blockDiagonal x y (i.castAdd n) (j.castAdd n) = x i j := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_left_right (i : Fin m) (j : Fin n) :
    blockDiagonal x y (i.castAdd n) (j.natAdd m) = 0 := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_right_left (i : Fin n) (j : Fin m) :
    blockDiagonal x y (i.natAdd m) (j.castAdd n) = 0 := by simp [blockDiagonal]

@[simp] theorem blockDiagonal_right_right (i j : Fin n) :
    blockDiagonal x y (i.natAdd m) (j.natAdd m) = y i j := by simp [blockDiagonal]

theorem blockDiagonal_mul (x' : Unitriangular m R) (y' : Unitriangular n R) :
    blockDiagonal (x * x') (y * y') = blockDiagonal x y * blockDiagonal x' y' := by
  apply Unitriangular.ext; intro i j
  rw [mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_apply]

@[simp] theorem blockDiagonal_one : blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R) = 1 := by
  apply mul_left_cancel (a := blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R))
  rw [← blockDiagonal_mul, mul_one, mul_one, mul_one]

theorem map_blockDiagonal (f : R →+* S) : map f (blockDiagonal x y) = blockDiagonal (map f x) (map f y) := by
  apply Unitriangular.ext; intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blockDiagonal_inj {x x' : Unitriangular m R} {y y' : Unitriangular n R} :
    blockDiagonal x y = blockDiagonal x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨ext fun i j => ?_, ext fun i j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← blockDiagonal_left_left x y i j, h, blockDiagonal_left_left]
  · rw [← blockDiagonal_right_right x y i j, h, blockDiagonal_right_right]

theorem leadingBlock_blockDiagonal : leadingBlock (Nat.le_add_right m n) (blockDiagonal x y) = x :=
  ext fun i j => blockDiagonal_left_left x y i j

theorem leadingBlock_blockDiagonal_add (h : k ≤ n) :
    leadingBlock (Nat.add_le_add_left h m) (blockDiagonal x y) = blockDiagonal x (leadingBlock h y) := by
  have hl (i : Fin m) :
      (i.castAdd k).castLE (Nat.add_le_add_left h m) = i.castAdd n := rfl
  have hr (i : Fin k) :
      (i.natAdd m).castLE (Nat.add_le_add_left h m) = (i.castLE h).natAdd m := rfl
  apply Unitriangular.ext; intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingBlock_apply, hl, hr, blockDiagonal_left_left, blockDiagonal_left_right,
      blockDiagonal_right_left, blockDiagonal_right_right]

end Block

end Unitriangular

end OAI.LinearAlgebra
end
-- <<< OAI.LinearAlgebra.Unitriangular.Basic

-- >>> OAI.LinearAlgebra.Unitriangular.Degree
section
/-!
# Polynomial unitriangular matrices of bounded degree

In the `k`th upper diagonal the allowed degree is `k * d`. The bound is
preserved by multiplication and inversion, giving a filtration by subgroups.
-/

section

open Polynomial

namespace OAI.LinearAlgebra.Unitriangular

variable {n d d' : ℕ} {R : Type*} [CommRing R] {g h : Unitriangular n R[X]}

/-- Filtration by subgroups, weighting entries with distance to the diagonal. -/
def WeightedDegreeLE (g : Unitriangular n R[X]) (d : ℕ) : Prop :=
  ∀ i j, (g i j).natDegree ≤ (j.val - i.val) * d

namespace WeightedDegreeLE

theorem of_entry (hg : ∀ i j, (g i j).natDegree ≤ d) :
    g.WeightedDegreeLE d := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hg i j).trans (Nat.le_mul_of_pos_left d (by omega))
  · simp
  · simp [g.below_diag_zero hij]

theorem entry (hg : g.WeightedDegreeLE d) (i j) : (g i j).natDegree ≤ n * d :=
  (hg i j).trans (Nat.mul_le_mul_right d (by omega))

theorem mono (hg : g.WeightedDegreeLE d) (h : d ≤ d') : g.WeightedDegreeLE d' :=
  fun i j => (hg i j).trans (Nat.mul_le_mul_left _ h)

theorem one : (1 : Unitriangular n R[X]).WeightedDegreeLE d :=
  of_entry fun _ _ => by rw [one_apply]; split <;> simp

private theorem term (hg : g.WeightedDegreeLE d) (i k j)
    (hh : i ≤ k → (h k j).natDegree ≤ (j.val - k.val) * d) :
    (g i k * h k j).natDegree ≤ (j.val - i.val) * d := by
  rcases le_or_gt i k with hik | hik
  · rcases le_or_gt k j with hkj | hkj
    · rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, add_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (hg i k) (hh hik))
    · simp [h.below_diag_zero hkj]
  · simp [g.below_diag_zero hik]

theorem mul (hg : g.WeightedDegreeLE d) (hh : h.WeightedDegreeLE d) :
    (g * h).WeightedDegreeLE d := by
  intro i j
  rw [mul_apply]
  apply natDegree_sum_le_of_forall_le
  exact fun k _ => hg.term i k j (fun _ => hh k j)

theorem inv (hg : g.WeightedDegreeLE d) : g⁻¹.WeightedDegreeLE d := by
  intro i j
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have e : g⁻¹ i j = (1 : Unitriangular n R[X]) i j -
        ∑ k ∈ Finset.univ.erase i, g i k * g⁻¹ k j := by
      rw [← mul_inv_cancel g, mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), diag_one, one_mul, add_sub_cancel_right]
    rw [e]
    refine (natDegree_sub_le ..).trans (max_le (one i j) ?_)
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact hg.term i k j fun hik => ih k (lt_of_le_of_ne hik (Ne.symm (Finset.mem_erase.mp hk).1))

theorem div (hg : g.WeightedDegreeLE d) (hh : h.WeightedDegreeLE d) :
    (g / h).WeightedDegreeLE d := by
  rw [div_eq_mul_inv]
  exact hg.mul hh.inv

end WeightedDegreeLE
end OAI.LinearAlgebra.Unitriangular
end
-- <<< OAI.LinearAlgebra.Unitriangular.Degree


-- >>> OAI.LinearAlgebra.Unitriangular.Norm
section
/-!
# Growth bounds on unitriangular matrices

For `r ≥ 1`, the bound `‖g‖ ≤ r` requires `‖g i j‖ ≤ r ^ (j - i)` above
the diagonal. Over a nonarchimedean ring these bounds define a filtration by
subgroups.
-/

section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean

variable {m n : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S]

variable {x y : Unitriangular n R} {r : ℝ}

instance : Norm (Unitriangular n R) where
  norm x := sInf {r : ℝ | 1 ≤ r ∧
    ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val)}

theorem norm_le_iff_upper :
    ‖x‖ ≤ r ↔ 1 ≤ r ∧ ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val) := by
  let s := {r : ℝ | 1 ≤ r ∧ ∀ (i j : Fin n), i < j → ‖x i j‖ ≤ r ^ (j.val - i.val)}
  change sInf s ≤ r ↔ r ∈ s
  have hb : BddBelow s := ⟨1, fun _ h => h.1⟩
  refine ⟨fun h => ?_, csInf_le hb⟩
  have hmem : sInf s ∈ s := by
    refine IsClosed.csInf_mem ?_ ?_ hb
    · simp only [s, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_le continuous_const continuous_id).inter <|
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_id.pow _)
    · obtain ⟨t, ht⟩ := (Set.finite_range fun p : Fin n × Fin n => ‖x p.1 p.2‖).bddAbove
      refine ⟨max 1 t, le_max_left .., fun i j hij => ?_⟩
      have : ‖x i j‖ ≤ max 1 t := (ht ⟨(i, j), rfl⟩).trans (le_max_right ..)
      rw [← pow_one (max 1 t)] at this
      exact this.trans (pow_le_pow_right₀ (le_max_left ..) (by omega))
  exact ⟨hmem.1.trans h, fun i j hij => (hmem.2 i j hij).trans
    (pow_le_pow_left₀ (zero_le_one.trans hmem.1) h _)⟩

theorem one_le_norm (x : Unitriangular n R) : 1 ≤ ‖x‖ :=
  (norm_le_iff_upper.mp le_rfl).1

theorem norm_one : ‖(1 : Unitriangular n R)‖ = 1 := by
  refine le_antisymm (norm_le_iff_upper.mpr ⟨le_rfl, fun i j hij => ?_⟩) (one_le_norm _)
  simp [one_apply_ne hij.ne]

instance : NormOneClass (Unitriangular n R) := ⟨norm_one⟩

theorem norm_map_le (f :ContractiveHom R S) (x : Unitriangular n R) : ‖map f.toRingHom x‖ ≤ ‖x‖ := by
  obtain ⟨h, hh⟩ := norm_le_iff_upper.mp (le_refl ‖x‖)
  exact norm_le_iff_upper.mpr ⟨h, fun i j hij => (f.norm_le _).trans (hh i j hij)⟩

theorem norm_map (f :ContractiveHom R S) (hf : Isometry f) (x : Unitriangular n R) :
    ‖map f.toRingHom x‖ = ‖x‖ := by
  obtain ⟨h, hh⟩ := norm_le_iff_upper.mp (le_refl ‖map f.toRingHom x‖)
  refine le_antisymm (norm_map_le ..) (norm_le_iff_upper.mpr ⟨h, fun i j hij => ?_⟩)
  rw [← hf.norm_map_of_map_zero (map_zero f)]
  exact hh i j hij

theorem norm_leadingBlock_le (h : m ≤ n) (x : Unitriangular n R) : ‖leadingBlock h x‖ ≤ ‖x‖ := by
  obtain ⟨h', hh⟩ := norm_le_iff_upper.mp (le_refl ‖x‖)
  exact norm_le_iff_upper.mpr ⟨h', fun i j hij => hh (i.castLE h) (j.castLE h) hij⟩

section
variable [NormOneLeOne R]

theorem norm_le_iff :
    ‖x‖ ≤ r ↔ 1 ≤ r ∧ ∀ i j, ‖x i j‖ ≤ r ^ (j.val - i.val) := by
  rw [norm_le_iff_upper]
  refine ⟨fun h => ⟨h.1, fun i j => ?_⟩, fun h => ⟨h.1, fun i j _ => h.2 i j⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.2 _ _ hij
  · simpa only [diag_one, Nat.sub_self, pow_zero] using (norm_one_le (R := R))
  · rw [x.below_diag_zero hij, norm_zero]
    exact pow_nonneg (zero_le_one.trans h.1) _

theorem entry_le (h : ‖x‖ ≤ r) (i j : Fin n) : ‖x i j‖ ≤ r ^ (j.val - i.val) :=
  (norm_le_iff.mp h).2 i j

theorem entry_le_pow (h : ‖x‖ ≤ r) (i j : Fin n) : ‖x i j‖ ≤ r ^ n :=
  (entry_le h i j).trans (pow_le_pow_right₀ ((one_le_norm _).trans h) (by omega))

theorem norm_le_one_iff : ‖x‖ ≤ 1 ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  simp only [norm_le_iff, le_refl, true_and, one_pow]

open IsUltrametricDist

private theorem mul_entry_term (hr : 0 ≤ r) (i j k : Fin n)
    (hx : ‖x‖ ≤ r) (hy : i ≤ k → ‖y k j‖ ≤ r ^ (j.val - k.val)) :
    ‖x i k * y k j‖ ≤ r ^ (j.val - i.val) := by
  rcases lt_or_ge k i with hik | hik
  · rw [x.below_diag_zero hik, zero_mul, norm_zero]
    exact pow_nonneg hr _
  rcases lt_or_ge j k with hkj | hkj
  · rw [y.below_diag_zero hkj, mul_zero, norm_zero]
    exact pow_nonneg hr _
  rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add]
  exact (norm_mul_le ..).trans
    (mul_le_mul (entry_le hx i k) (hy hik) (norm_nonneg _) (pow_nonneg hr _))

variable [IsUltrametricDist R]

theorem mul_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  have hr := (one_le_norm x).trans hx
  have hr' := zero_le_one.trans hr
  refine norm_le_iff.mpr ⟨hr, fun i j => ?_⟩
  rw [mul_apply]
  exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr' _) fun k _ =>
    mul_entry_term hr' _ _ _ hx (fun _ => entry_le hy k j)

theorem norm_mul_le_max (x y : Unitriangular n R) : ‖x * y‖ ≤ max ‖x‖ ‖y‖ :=
  mul_le (le_max_left ..) (le_max_right ..)

private theorem le_of_mul_le (hx : ‖x‖ ≤ r) (h : ‖x * y‖ ≤ r) : ‖y‖ ≤ r := by
  have hr := (one_le_norm x).trans hx
  have hr' := zero_le_one.trans hr
  refine norm_le_iff.mpr ⟨hr, fun i j => ?_⟩
  induction i using (measure fun i : Fin n => n - i.val).wf.induction with
  | h i ih =>
    let s := Finset.univ.erase i
    have e : y i j = (x * y) i j - ∑ k ∈ s, x i k * y k j := by
      rw [mul_apply, eq_sub_iff_add_eq, add_comm, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        diag_one, one_mul]
    rw [e, sub_eq_add_neg]
    refine (norm_add_le_max ..).trans <| max_le (entry_le h _ _) ?_
    rw [norm_neg]
    exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr' _) fun k hk =>
      mul_entry_term hr' _ _ _ hx fun hik => ih k (by
        have := (Finset.mem_erase.mp hk).1
        change n - k.val < n - i.val
        omega)

private theorem norm_inv_le (x : Unitriangular n R) : ‖x⁻¹‖ ≤ ‖x‖ := by
  apply le_of_mul_le (le_refl ‖x‖)
  rw [mul_inv_cancel, norm_one]
  exact one_le_norm _

@[simp] theorem norm_inv (x : Unitriangular n R) : ‖x⁻¹‖ = ‖x‖ :=
  (norm_inv_le _).antisymm (by simpa only [inv_inv] using norm_inv_le x⁻¹)

theorem norm_div_symm (x y : Unitriangular n R) : ‖x / y‖ = ‖y / x‖ := by
  rw [← norm_inv, inv_div]

theorem div_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x / y‖ ≤ r := by
  rw [div_eq_mul_inv]
  exact mul_le hx (by rw [norm_inv]; exact hy)

theorem norm_div_le_trans {z : Unitriangular n R} (hxy : ‖x / y‖ ≤ r) (hyz : ‖y / z‖ ≤ r) :
    ‖x / z‖ ≤ r := by
  simpa only [div_mul_div_cancel] using mul_le hxy hyz

theorem norm_div_trans (x y z : Unitriangular n R) : ‖x / z‖ ≤ max ‖x / y‖ ‖y / z‖ :=
  norm_div_le_trans (le_max_left ..) (le_max_right ..)

theorem norm_div_eq_of_le_one (h : ‖x / y‖ ≤ 1) (z : Unitriangular n R) : ‖x / z‖ = ‖y / z‖ := by
  exact le_antisymm
    (norm_div_le_trans (h.trans (one_le_norm _)) le_rfl)
    (norm_div_le_trans ((norm_div_symm y x).trans_le (h.trans (one_le_norm _))) le_rfl)

end

/-- For every `ε > 1`, there is a change of frame over the base whose
right quotient from `y` has weighted norm at most `ε`. -/
def ApproximableOver (f :ContractiveHom R S) (y : Unitriangular n S) : Prop :=
  ∀ ε : ℝ, 1 < ε → ∃ x : Unitriangular n R, ‖y / map f.toRingHom x‖ ≤ ε

section ApproximableOver

variable {R' S' : Type*} [NormedCommRing R'] [NormedCommRing S']
  {f :ContractiveHom R S} {y : Unitriangular n S}

theorem map_normNonincreasing_comp (g :ContractiveHom S S') (f :ContractiveHom R S) (x : Unitriangular n R) :
    map (g.comp f).toRingHom x = map g.toRingHom (map f.toRingHom x) :=
  rfl

theorem map_square {f' :ContractiveHom R' S'}
    {a :ContractiveHom R R'} {b :ContractiveHom S S'} (h : b.comp f = f'.comp a) (x : Unitriangular n R) :
    map b.toRingHom (map f.toRingHom x) = map f'.toRingHom (map a.toRingHom x) := by
  rw [← map_normNonincreasing_comp, ← map_normNonincreasing_comp, h]

theorem ApproximableOver.square (hy : ApproximableOver f y) (f' :ContractiveHom R' S')
    (a :ContractiveHom R R') (b :ContractiveHom S S') (h : b.comp f = f'.comp a) :
    ApproximableOver f' (map b.toRingHom y) := by
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  refine ⟨map a.toRingHom x, ?_⟩
  rw [← map_square h, ← map_div]
  exact (norm_map_le ..).trans hx

theorem ApproximableOver.of_div_le_one [NormOneLeOne S] [IsUltrametricDist S]
    (hy : ApproximableOver f y) {z : Unitriangular n S} (h : ‖z / y‖ ≤ 1) :
    ApproximableOver f z := by
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  exact ⟨x, norm_div_le_trans (h.trans he.le) hx⟩

theorem approximableOver_map (f :ContractiveHom R S) (x : Unitriangular n R) :
    ApproximableOver f (map f.toRingHom x) :=
  fun _ h => ⟨x, by rw [div_self', norm_one]; exact h.le⟩

theorem ApproximableOver.mul_map (hy : ApproximableOver f y) (x : Unitriangular n R) :
    ApproximableOver f (y * map f.toRingHom x) := by
  intro ε he
  obtain ⟨z, hz⟩ := hy ε he
  exact ⟨z * x, by simpa only [map_mul, mul_div_mul_right_eq_div] using hz⟩

/-- Two contractive maps that agree on the base carry an approximable
frame to frames whose ratio is integral. -/
theorem ApproximableOver.norm_div_le_one_of_agree [NormOneLeOne S'] [IsUltrametricDist S']
    (hy : ApproximableOver f y) (a b :ContractiveHom S S') (h : a.comp f = b.comp f) :
    ‖map a.toRingHom y / map b.toRingHom y‖ ≤ 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  obtain ⟨x, hx⟩ := hy ε he
  have aux (c :ContractiveHom S S') :
      ‖map c.toRingHom y / map (c.comp f).toRingHom x‖ ≤ ε := by
    rw [map_normNonincreasing_comp, ← map_div]
    exact (norm_map_le ..).trans hx
  apply norm_div_le_trans (aux a)
  rw [norm_div_symm, h]
  exact aux b

end ApproximableOver

end OAI.LinearAlgebra.Unitriangular
end
-- <<< OAI.LinearAlgebra.Unitriangular.Norm


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.TraceBounds
section
/-!
# Transfer of unit ball bounds by traces

We index the embeddings of a finite separable extension by their values
on a single element. Vandermonde interpolation recovers the bounds for
each embedding from bounds for traces. This transfers compatibility with
Cartier frames across a fixed-field quotient.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding

open OAI.LinearAlgebra Module IsUltrametricDist

variable {Z : Type*}

private theorem list_embeddings {C : Type*} (D : Type*)
    [Field C] [Field D] [Algebra C D] [FiniteDimensional C D] [Algebra.IsSeparable C D]
    [Field Z] [IsAlgClosed Z] (σ : C →+* Z) :
    ∃ e : Fin (finrank C D) → (D →+* Z),
      Function.Injective e ∧
      (∀ τ : D →+* Z, τ ∈ Set.range e ↔ τ.comp (algebraMap C D) = σ) ∧
      ∀ x : D, ∑ i, e i x = σ (Algebra.trace C D x) := by
  let := σ.toAlgebra
  let b := (Fintype.equivFinOfCardEq (AlgHom.card C D Z)).symm
  refine ⟨fun i => (b i).toRingHom, ?_, ?_, ?_⟩
  · intro i j h
    have h' := DFunLike.congr_fun h
    exact b.injective (AlgHom.ext h')
  · intro τ
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨i, rfl⟩
      exact RingHom.ext (b i).commutes
    · obtain ⟨i, hi⟩ := b.surjective { τ with commutes' := DFunLike.congr_fun h }
      exact ⟨i, congrArg AlgHom.toRingHom hi⟩
  · intro x
    exact (b.sum_comp (fun σ => σ x)).trans (trace_eq_sum_embeddings Z).symm

variable [NormedField Z]

/-- If first moments on nodes of mutual distance `1` are bounded, the weights are
bounded, with cost depending on the size of the nodes. -/
private theorem weights_le [IsUltrametricDist Z] {ι : Type*} [Fintype ι]
    (z w : ι → Z) {r : ℝ} (hr : 1 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r)
    (hsep : Pairwise fun i j => ‖z i - z j‖ = 1)
    (hmom : ∀ k < Fintype.card ι, ‖∑ i, z i ^ k * w i‖ ≤ 1)
    (i : ι) : ‖w i‖ ≤ r ^ Fintype.card ι := by
  classical
  let S (s : Finset ι) (k : ℕ) := ∑ i, z i ^ k * w i * ∏ j ∈ s, (z i - z j)
  have aux (s k) (hk : s.card + k < Fintype.card ι) : ‖S s k‖ ≤ r ^ s.card := by
    induction s using Finset.induction_on generalizing k with
    | empty => simpa [S] using hmom k (by simpa using hk)
    | @insert j s hj ih =>
      have heq : S (insert j s) k = S s (k + 1) - z j * S s k := by
        unfold S
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.prod_insert hj, pow_succ]
        ring
      rw [Finset.card_insert_of_notMem hj] at hk ⊢
      rw [heq, sub_eq_add_neg]
      refine (norm_add_le_max ..).trans (max_le ?_ ?_)
      · exact (ih _ (by omega)).trans (pow_le_pow_right₀ hr (by omega))
      · rw [norm_neg, norm_mul, pow_succ']
        exact mul_le_mul (hz _) (ih _ (by omega)) (norm_nonneg _) (zero_le_one.trans hr)
  let s := Finset.univ.erase i
  have hcard : s.card < Fintype.card ι :=
    Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ i))
  have heq : ‖S s 0‖ = ‖w i‖ := by
    unfold S
    rw [Finset.sum_eq_single i]
    · rw [pow_zero, one_mul, norm_mul, norm_prod, Finset.prod_eq_one, mul_one]
      exact fun j hj => hsep (Finset.mem_erase.mp hj).1.symm
    · intro j hj h
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hj⟩) (sub_self _))
    · exact fun h => (h (Finset.mem_univ i)).elim
  rw [← heq]
  exact (aux s 0 hcard).trans (pow_le_pow_right₀ hr hcard.le)

/-- Power sums bound the nodes, even in positive characteristic, if they
are mutually at distance `1`. -/
private theorem nodes_le [IsUltrametricDist Z] {ι : Type*} [Fintype ι] (z : ι → Z)
    (hsep : Pairwise fun i j => ‖z i - z j‖ = 1)
    (hmom : ∀ k ≤ 2 * Fintype.card ι, ‖∑ i, z i ^ k‖ ≤ 1)
    (i : ι) : ‖z i‖ ≤ 1 := by
  by_contra! h
  let m := Fintype.card ι
  have hz (j) : ‖z j‖ ≤ ‖z i‖ := by
    by_cases e : j = i
    · exact e ▸ le_rfl
    simpa only [sub_add_cancel] using (norm_add_le_max (z j - z i) (z i)).trans
      (max_le ((hsep e).le.trans h.le) le_rfl)
  have hw : ‖z i ^ (m + 1)‖ ≤ ‖z i‖ ^ m := by
    apply weights_le z (fun j => z j ^ (m + 1)) h.le hz hsep _ i
    intro k hk
    simp only [← pow_add]
    exact hmom _ (by unfold m; omega)
  rw [norm_pow] at hw
  exact not_lt_of_ge hw (pow_lt_pow_right₀ h (Nat.lt_succ_self m))

variable {C D : Subfield Z} {I J : Type*} [Fintype I] [Fintype J]

/-- `σ` maps the unit ball in the space of coordinates `y` back into the
unit ball (apply `σ` on coefficients only). -/
def PreservesUnitBall (σ : C →+* Z) (y : I → Z) : Prop :=
  ∀ v : I → C, ‖(C.subtype ∘ v) ⬝ᵥ y‖ ≤ 1 → ‖(σ ∘ v) ⬝ᵥ y‖ ≤ 1

namespace PreservesUnitBall

/-- The same expression in coordinates, untwisted and twisted on coefficients. -/
private def Pair (σ : C →+* Z) (y : I → Z) (x x' : Z) : Prop :=
  ∃ v : I → C, (C.subtype ∘ v) ⬝ᵥ y = x ∧ (σ ∘ v) ⬝ᵥ y = x'

variable {σ : C →+* Z} {y : I → Z}

private theorem transfer (ht : PreservesUnitBall σ y) {x x' : Z} (hp : Pair σ y x x')
    (h : ‖x‖ ≤ 1) : ‖x'‖ ≤ 1 := by
  rcases hp with ⟨v, rfl, rfl⟩
  exact ht v h

private theorem Pair.zero : Pair σ y 0 0 :=
  ⟨0, by simp [dotProduct], by simp [dotProduct]⟩

private theorem Pair.add {x x' z z' : Z} (hx : Pair σ y x x') (hz : Pair σ y z z') :
    Pair σ y (x + z) (x' + z') := by
  rcases hx with ⟨v, rfl, rfl⟩
  rcases hz with ⟨w, rfl, rfl⟩
  refine ⟨v + w, ?_, ?_⟩ <;> simp [dotProduct, add_mul, Finset.sum_add_distrib]

private theorem Pair.sum {x x' : J → Z} (h : ∀ i, Pair σ y (x i) (x' i)) :
    Pair σ y (∑ i, x i) (∑ i, x' i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using (Pair.zero (σ := σ) (y := y))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

private theorem Pair.scale (a : C) {x x' : Z} (hx : Pair σ y x x') :
    Pair σ y (a * x) (σ a * x') := by
  rcases hx with ⟨v, rfl, rfl⟩
  refine ⟨fun i => a * v i, ?_, ?_⟩ <;> simp [dotProduct, Finset.mul_sum, mul_assoc]

private theorem Pair.sub {x x' z z' : Z} (hx : Pair σ y x x') (hz : Pair σ y z z') :
    Pair σ y (x - z) (x' - z') := by
  simpa [sub_eq_add_neg] using hx.add (hz.scale (-1))

private theorem span_pair {K : Subring Z} (hK : K ≤ C.toSubring)
    (hfix : ∀ x : C, (x : Z) ∈ K → σ x = x)
    {x : Z} (hx : x ∈ Submodule.span K (Set.range y)) : Pair σ y x x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    classical
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Pi.single i 1, ?_, ?_⟩ <;> simp [dotProduct, Pi.single_apply, apply_ite]
  | zero => exact Pair.zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul a _ _ h =>
    have hh := h.scale (⟨a, hK a.property⟩ : C)
    rw [hfix _ a.property] at hh
    exact hh

/-- Elements of the coordinate span within unit distance of the center stay that close. -/
theorem norm_sub_center_le_one (ht : PreservesUnitBall σ y) {K : Subring Z} (hK : K ≤ C.toSubring)
    (hfix : ∀ x : C, (x : Z) ∈ K → σ x = x) {s : Z} {a : C}
    (hspan : ({1, s} : Set Z) ⊆ Submodule.span K (Set.range y))
    (hs : ‖s - a‖ ≤ 1) : ‖s - σ a‖ ≤ 1 := by
  refine ht.transfer ?_ hs
  refine (span_pair hK hfix (hspan (by simp))).sub ?_
  simpa using (span_pair hK hfix (hspan (show (1 : Z) ∈ _ by simp))).scale a

private theorem moment_pair [Algebra C D]
    {e e' : J → D →+* Z}
    (he : ∀ b, ∑ j, e j b = (Algebra.trace C D b : Z))
    (he' : ∀ b, ∑ j, e' j b = σ (Algebra.trace C D b))
    (s : Z) (a : D) (k : ℕ) (b : D) (x : Z)
    (hx : ∀ l ≤ k, Pair σ y (s ^ l * x) (s ^ l * x)) :
    Pair σ y (∑ j, (s - e j a) ^ k * (e j b * x))
      (∑ j, (s - e' j a) ^ k * (e' j b * x)) := by
  induction k generalizing b x with
  | zero =>
    simp only [pow_zero, one_mul, ← Finset.sum_mul, he, he']
    exact Pair.scale _ (by simpa using hx 0 le_rfl)
  | succ k ih =>
    have step (f : J → D →+* Z) :
        ∑ j, (s - f j a) ^ (k + 1) * (f j b * x)
          = ∑ j, (s - f j a) ^ k * (f j b * (s * x)) -
            ∑ j, (s - f j a) ^ k * (f j (a * b) * x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [map_mul, pow_succ]
      ring
    rw [step e, step e']
    refine (ih _ _ (fun l hl => ?_)).sub (ih _ _ (fun l hl => hx l (by omega)))
    rw [← mul_assoc, ← pow_succ]
    exact hx _ (by omega)

/-- Products of powers of the center through degree `2 * m` with the coordinates
or with `1`. Spanning these products allows transfer via traces for degree `m`. -/
def momentSet (y' : J → Z) (s : Z) (m : ℕ) : Set Z :=
  Set.image2 (fun k x => s ^ k * x) (Set.Iic (2 * m)) (insert 1 (Set.range y'))

theorem momentSet_finite (y' : J → Z) (s : Z) (m : ℕ) :
    (momentSet y' s m).Finite :=
  (Set.finite_Iic _).image2 _ ((Set.finite_range y').insert 1)

omit [Fintype J] in
theorem momentSet_subset {R : Subring Z} {y' : J → Z} {s : Z} {m : ℕ}
    (hy : ∀ j, y' j ∈ R) (hs : s ∈ R) : momentSet y' s m ⊆ R := by
  rintro _ ⟨k, -, x, hx, rfl⟩
  refine R.mul_mem (R.pow_mem hs k) ?_
  rcases hx with rfl | ⟨j, rfl⟩
  · exact R.one_mem
  · exact hy j

/-- Transfer of the ball test.
Let `D/C` have degree `m`. Suppose `s - e(a)` is integral for every `C`-embedding
`e` of `D`, and all such embeddings respect the unit ball for `y'`. To transfer
this property to *twisted* embeddings (i.e., over `σ`), it suffices that the twisted
embeddings stay a unit apart on `a` and that `σ` respects the unit ball for
a family `y` spanning `momentSet y' s m` over a ring fixed by `σ`.

We compare integrality by taking traces of the test expression after multiplying
by powers of `s - e(a)`, up through exponent `2m`. -/
theorem lift [IsUltrametricDist Z] [IsAlgClosed Z]
    [Algebra C D] [FiniteDimensional C D] [Algebra.IsSeparable C D]
    (ht : PreservesUnitBall σ y)
    {y' : J → Z} {a : D} {s : Z}
    (hbase : ∀ e : D →+* Z, e.comp (algebraMap C D) = C.subtype →
      ‖s - e a‖ ≤ 1 ∧ PreservesUnitBall e y')
    (hsep : ∀ e₁ e₂ : D →+* Z, e₁.comp (algebraMap C D) = σ →
      e₂.comp (algebraMap C D) = σ → e₁ ≠ e₂ → ‖e₁ a - e₂ a‖ = 1)
    {K : Subring Z} (hK : K ≤ C.toSubring)
    (hfix : ∀ x : C, (x : Z) ∈ K → σ x = x)
    (hspan : momentSet y' s (finrank C D) ⊆ Submodule.span K (Set.range y))
    (τ : D →+* Z) (hτ : τ.comp (algebraMap C D) = σ) :
    ‖s - τ a‖ ≤ 1 ∧ PreservesUnitBall τ y' := by
  obtain ⟨e, -, he, hte⟩ := list_embeddings D C.subtype
  obtain ⟨f, hf_inj, hf, htf⟩ := list_embeddings D σ
  obtain ⟨i, rfl⟩ := (hf τ).mpr hτ
  let z i := s - f i a
  have hz : Pairwise fun i j => ‖z i - z j‖ = 1 := by
    intro i j hij
    dsimp [z]
    rw [sub_sub_sub_cancel_left]
    exact hsep _ _ ((hf _).mp ⟨_, rfl⟩) ((hf _).mp ⟨_, rfl⟩) (hf_inj.ne hij.symm)
  have heTest j := hbase (e j) ((he _).mp ⟨_, rfl⟩)
  have hp (k) (hk : k ≤ 2 * finrank C D) (b : D) (x : Z) (hx : x ∈ insert 1 (Set.range y')) :=
    moment_pair (y := y) hte htf s a k b x (fun l hl =>
      span_pair hK hfix (hspan ⟨l, hl.trans hk, x, hx, rfl⟩))
  have hzsmall (i) : ‖z i‖ ≤ 1 := by
    apply nodes_le z hz _ i
    intro k hk
    rw [Fintype.card_fin] at hk
    have h := hp k hk 1 1 (by simp)
    simp only [map_one, mul_one] at h
    apply ht.transfer h
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (heTest j).1
  refine ⟨hzsmall i, ?_⟩
  intro v hv
  let w (τ : D →+* Z) := (τ ∘ v) ⬝ᵥ y'
  refine (weights_le z (fun i => w (f i)) le_rfl hzsmall hz ?_ i).trans (one_pow _).le
  intro k hk
  refine ht.transfer (x := ∑ j, (s - e j a) ^ k * w (e j)) ?_ ?_
  · simp only [w, z, dotProduct, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Pair.sum fun j => hp k ?_ (v j) (y' j) (Or.inr ⟨_, rfl⟩)
    rw [Fintype.card_fin] at hk
    omega
  · refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (heTest j).1)).trans
      ((heTest j).2 _ hv)

/-! ### Translation to frame compatibility -/

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.NormedSpace

variable [IsUltrametricDist Z] {n : ℕ}
variable {M : Subfield Z}

private theorem dot_integral {v w : Fin n → Z}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) : ‖v ⬝ᵥ w‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans (hw i)

/-- A compatible frame respects the unit ball. -/
theorem of_frame {y : Fin n → Z} {g : Unitriangular n D}
    (hon : OrthonormalFamily D ((Unitriangular.map D.subtype g).actVec y))
    {σ : D →+* Z} (hσ : Isometry σ)
    (h : ‖Unitriangular.map σ g / Unitriangular.map D.subtype g‖ ≤ 1) : PreservesUnitBall σ y := by
  intro v hv
  let w := Matrix.vecMul v g⁻¹.toMatrix
  have decomp (τ : D →+* Z) :
      (τ ∘ v) ⬝ᵥ y = (τ ∘ w) ⬝ᵥ ((Unitriangular.map τ g).actVec y) := by
    have hw : Matrix.vecMul w g.toMatrix = v := by
      unfold w
      rw [Matrix.vecMul_vecMul, ← Unitriangular.toMatrix_mul, inv_mul_cancel,
        Unitriangular.toMatrix_one, Matrix.vecMul_one]
    have hw' : τ ∘ v = Matrix.vecMul (τ ∘ w) (Unitriangular.map τ g).toMatrix := by
      rw [← hw]
      exact funext (τ.map_vecMul _ _)
    rw [hw', ← Matrix.dotProduct_mulVec]
    rfl
  rw [decomp] at hv ⊢
  apply dot_integral
  · intro i
    rw [Function.comp_apply, hσ.norm_map_of_map_zero (map_zero σ)]
    exact (hon.coeff_le _ w i (Finset.mem_univ _)).trans hv
  · intro i
    rw [← div_mul_cancel (Unitriangular.map σ g) (Unitriangular.map D.subtype g),
      Unitriangular.actVec_mul]
    exact dot_integral (Unitriangular.norm_le_one_iff.mp h i) (fun j => (hon.norm_eq_one j).le)

variable [Algebra D M] [IsScalarTower D M Z] [FiniteDimensional D M] [IsGalois D M]

private theorem bound_of_trace_one {y : Fin n → Z}
    (hon : OrthonormalFamily D y) (r : Fin n → M)
    (hisom : ∀ γ : Gal(M/D), Isometry γ)
    (ht : ∃ t : M, ‖t‖ ≤ 1 ∧ ∑ γ : Gal(M/D), γ t = 1)
    (h : ∀ γ : Gal(M/D), ‖(M.subtype ∘ γ ∘ r) ⬝ᵥ y‖ ≤ 1)
    (j : Fin n) : ‖r j‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨t, ht, ht'⟩ := ht
  let d := t / r j
  let b := fun k => Algebra.trace D M (d * r k)
  have hb : b j = 1 := by
    apply (algebraMap D M).injective
    have hd : d * r j = t := div_mul_cancel₀ _
      (norm_pos_iff.mp (zero_lt_one.trans hn))
    unfold b
    rw [hd, trace_eq_sum_automorphisms, ht', map_one]
  have sum_id : (D.subtype ∘ b) ⬝ᵥ y =
      ∑ γ : Gal(M/D), (γ d : Z) * ((M.subtype ∘ γ ∘ r) ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum, Function.comp_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    change algebraMap D Z (b k) * _ = _
    rw [IsScalarTower.algebraMap_apply D M Z, trace_eq_sum_automorphisms,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [map_mul, map_mul, mul_assoc]
    rfl
  have hd : ‖d‖ < 1 := by
    rw [show d = t / r j from rfl, norm_div]
    exact (div_lt_one (zero_lt_one.trans hn)).mpr (ht.trans_lt hn)
  refine not_le_of_gt hd ?_
  calc
    1 = ‖b j‖ := by rw [hb, norm_one]
    _ ≤ ‖(D.subtype ∘ b) ⬝ᵥ y‖ := hon.coeff_le _ b j (Finset.mem_univ _)
    _ ≤ ‖d‖ := by
      rw [sum_id]
      refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun γ _ => ?_
      rw [norm_mul]
      change ‖γ d‖ * _ ≤ _
      rw [(hisom γ).norm_map_of_map_zero (map_zero _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (h γ)

/-- Conversely, for an unramified target the ball test along with all its
conjugates implies frame compatibility. -/
theorem frame_of_conjugates {y : Fin n → Z} {g : Unitriangular n D}
    (hon : OrthonormalFamily D ((Unitriangular.map D.subtype g).actVec y))
    (hisom : ∀ γ : Gal(M/D), Isometry γ)
    (ht : ∃ t : M, ‖t‖ ≤ 1 ∧ ∑ γ : Gal(M/D), γ t = 1)
    (σ : D →+* M)
    (h : ∀ γ : Gal(M/D), PreservesUnitBall (M.subtype.comp (γ.toAlgHom.toRingHom.comp σ)) y) :
    ‖Unitriangular.map (M.subtype.comp σ) g / Unitriangular.map D.subtype g‖ ≤ 1 := by
  let u := Unitriangular.map σ g / Unitriangular.map (algebraMap D M) g
  have hu (f : M →+* Z) (hf : f.comp (algebraMap D M) = D.subtype) :
      Unitriangular.map f u = Unitriangular.map (f.comp σ) g / Unitriangular.map D.subtype g := by
    rw [← hf, Unitriangular.map_comp, Unitriangular.map_comp, ← map_div]
  have hsub (x : D) : M.subtype (algebraMap D M x) = D.subtype x :=
    (IsScalarTower.algebraMap_apply D M Z x).symm
  rw [← hu _ (RingHom.ext hsub)]
  refine Unitriangular.norm_le_one_iff.mpr ?_
  intro i j
  refine bound_of_trace_one hon (u i) hisom ht ?_ j
  intro γ
  let f := M.subtype.comp γ.toAlgHom.toRingHom
  have hf : f.comp (algebraMap D M) = D.subtype :=
    RingHom.ext fun x => (congrArg _ (γ.commutes x)).trans (hsub x)
  change ‖(Unitriangular.map f u).actVec ((Unitriangular.map D.subtype g).actVec y) i‖ ≤ 1
  rw [← Unitriangular.actVec_mul, hu f hf, div_mul_cancel]
  exact h γ (g i) (hon.norm_eq_one i).le

end PreservesUnitBall
end OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.TraceBounds


-- >>> OAI.LinearAlgebra.Unitriangular.Congruence
section
/-!
# Reduction of integral unitriangular matrices

Every unitriangular matrix over the residue ring lifts to the unit ball.
On this ball, reduction preserves multiplication and inversion. Its kernel
consists of matrices whose entries strictly above the diagonal have norm less
than one. Reduction also commutes with the action on integral column vectors.
-/

section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean Reduction

section Congruence

variable {n : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S]
  {x y : Unitriangular n R}

/-- All entries above the diagonal are small. -/
def CongruentOne (x : Unitriangular n R) : Prop := ∀ i j, i < j → ‖x i j‖ < 1

theorem CongruentOne.norm (h : CongruentOne x) : ‖x‖ ≤ 1 :=
  norm_le_iff_upper.mpr ⟨le_rfl, fun i j hij => by rw [one_pow]; exact (h i j hij).le⟩

theorem congruentOne_one : CongruentOne (1 : Unitriangular n R) :=
  fun _ _ hij => by rw [one_apply_ne hij.ne, norm_zero]; exact zero_lt_one

theorem CongruentOne.map (h : CongruentOne x) (f :ContractiveHom R S) : CongruentOne (map f.toRingHom x) :=
  fun i j hij => (f.norm_le _).trans_lt (h i j hij)

theorem congruentOne_map_iff (f :ContractiveHom R S) (hf : Isometry f) :
    CongruentOne (map f.toRingHom x) ↔ CongruentOne x := by
  refine ⟨fun h i j hij => ?_, fun h => h.map f⟩
  rw [← hf.norm_map_of_map_zero (map_zero f)]
  exact h _ _ hij

variable [IsUltrametricDist R] [NormOneLeOne R]

theorem norm_map_ball_le (x : Unitriangular n (UnitBall R)) : ‖map UnitBall.coe x‖ ≤ 1 :=
  norm_le_one_iff.mpr fun _ _ => UnitBall.norm_le _

/-- Lift to the unit ball. -/
def ball (x : Unitriangular n R) (hx : ‖x‖ ≤ 1) : Unitriangular n (UnitBall R) where
  toMatrix := Matrix.of fun i j => ⟨x i j, norm_le_one_iff.mp hx i j⟩
  diag_one _ := UnitBall.ext (x.diag_one _)
  below_diag_zero h := UnitBall.ext (x.below_diag_zero h)

theorem map_ball (x : Unitriangular n R) (hx) : map UnitBall.coe (ball x hx) = x := rfl

theorem exists_ball (hx : ‖x‖ ≤ 1) :
    ∃ x', map UnitBall.coe x' = x := ⟨_, map_ball _ hx⟩

theorem congruentOne_map_ball_iff (x : Unitriangular n (UnitBall R)) :
    CongruentOne (map UnitBall.coe x) ↔ map ResidueRing.mk x = 1 := by
  refine ⟨fun h => ext_lt fun i j hij => ?_, fun h i j hij => ?_⟩
  · rw [map_apply, one_apply_ne hij.ne]
    exact ResidueRing.mk_eq_zero.mpr (h _ _ hij)
  · change ‖x i j‖ < 1
    rw [← ResidueRing.mk_eq_zero, ← map_apply, h, one_apply_ne hij.ne]

theorem CongruentOne.mul (hx : CongruentOne x) (hy : CongruentOne y) : CongruentOne (x * y) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  obtain ⟨_, rfl⟩ := exists_ball hy.norm
  rw [congruentOne_map_ball_iff] at hx hy
  rw [← map_mul, congruentOne_map_ball_iff, map_mul, hx, hy, one_mul]

theorem CongruentOne.inv (hx : CongruentOne x) : CongruentOne (x⁻¹) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  rw [congruentOne_map_ball_iff] at hx
  rw [← map_inv, congruentOne_map_ball_iff, map_inv, hx, inv_one]

theorem CongruentOne.div (hx : CongruentOne x) (hy : CongruentOne y) : CongruentOne (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem CongruentOne.conj (hx : CongruentOne x) (hy : ‖y‖ ≤ 1) : CongruentOne (y * x * y⁻¹) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  obtain ⟨_, rfl⟩ := exists_ball hy
  rw [congruentOne_map_ball_iff] at hx
  rw [← map_mul, ← map_inv, ← map_mul, congruentOne_map_ball_iff, map_mul, map_mul,
    map_inv, hx, mul_one, mul_inv_cancel]

theorem congruentOne_div_iff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    CongruentOne (x / y) ↔ ∀ i j, i < j → ‖x i j - y i j‖ < 1 := by
  obtain ⟨x, rfl⟩ := exists_ball hx
  obtain ⟨y, rfl⟩ := exists_ball hy
  rw [← map_div, congruentOne_map_ball_iff, map_div, div_eq_one]
  refine ⟨fun h i j hij => ?_, fun h => ext_lt fun i j hij => ResidueRing.mk_eq_mk.mpr (h i j hij)⟩
  change ‖x i j - y i j‖ < 1
  rw [← ResidueRing.mk_eq_mk, ← map_apply, ← map_apply, h]

end Congruence

section Reduction

variable {n : ℕ} {R S : Type*}

variable [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {g h : Unitriangular n R}

/-- Reduce the matrix entrywise (extending reduction by zero). -/
def reduction (g : Unitriangular n R) : Unitriangular n (ResidueRing R) where
  toMatrix := g.toMatrix.map residue
  diag_one _ := by simp
  below_diag_zero h := by rw [Matrix.map_apply, g.below_diag_zero h, residue_zero]

@[simp]
theorem reduction_apply (g : Unitriangular n R) (i j) : g.reduction i j = residue (g i j) := rfl

theorem reduction_ball (x : Unitriangular n (UnitBall R)) :
    (map UnitBall.coe x).reduction = map ResidueRing.mk x :=
  ext fun i j => residue_coe (x i j)

theorem exists_reduction (x : Unitriangular n (ResidueRing R)) :
    ∃ g, ‖g‖ ≤ 1 ∧ reduction g = x := by
  obtain ⟨x, rfl⟩ := map_surjective ResidueRing.mk_surjective x
  exact ⟨_, norm_map_ball_le x, reduction_ball _⟩

@[simp]
theorem reduction_one : reduction (1 : Unitriangular n R) = 1 := by
  simpa only [map_one] using reduction_ball (1 : Unitriangular n (UnitBall R))

theorem reduction_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduction (g * h) = g.reduction * h.reduction := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨h, rfl⟩ := exists_ball hh
  rw [← map_mul, reduction_ball, reduction_ball, reduction_ball, map_mul]

theorem reduction_inv (hg : ‖g‖ ≤ 1) : reduction g⁻¹ = g.reduction⁻¹ := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  rw [← map_inv, reduction_ball, reduction_ball, map_inv]

theorem reduction_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduction (g / h) = g.reduction / h.reduction := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨h, rfl⟩ := exists_ball hh
  rw [← map_div, reduction_ball, reduction_ball, reduction_ball, map_div]

theorem reduction_map (f :ContractiveHom R S) (hg : ‖g‖ ≤ 1) :
    reduction (map f.toRingHom g) = map (ResidueRing.map f) g.reduction :=
  ext fun i j => residue_map f (norm_le_one_iff.mp hg i j)

theorem reduction_eq_one (hg : ‖g‖ ≤ 1) : g.reduction = 1 ↔ g.CongruentOne := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  rw [reduction_ball, congruentOne_map_ball_iff]

theorem reduction_eq_reduction (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    g.reduction = h.reduction ↔ CongruentOne (g / h) := by
  rw [← reduction_eq_one (div_le hg hh), reduction_div hg hh, div_eq_one]

theorem norm_actVec_le_one {v : Fin n → R} (hg : ‖g‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖g.actVec v‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨v, rfl⟩ := exists_ball_comp hv
  rw [actVec_map]
  exact norm_ball_comp _

theorem residue_actVec {v : Fin n → R} (hg : ‖g‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    residue ∘ g.actVec v = g.reduction.actVec (residue ∘ v) := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨v, rfl⟩ := exists_ball_comp hv
  rw [actVec_map, reduction_ball, residue_comp_ball, residue_comp_ball, actVec_map]

end Reduction

end OAI.LinearAlgebra.Unitriangular
end
-- <<< OAI.LinearAlgebra.Unitriangular.Congruence


-- >>> OAI.LinearAlgebra.Unitriangular.Superdiagonal
section
/-!
# Successive approximation along the upper diagonals

* `EntriesIn s g`: matrix over the subring.
* `IntegralThrough d g`: integral through the (d−1)st upper diagonal.

The first `d` diagonals determine products and inverses to the same order.
Once the inner diagonals are integral, correcting the next diagonal reduces
to scalar approximation in the coefficient ring.
-/

section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean

variable {R R' 𝒮 𝒮' : Type*} {n d : ℕ}

section Ring
variable [CommRing R] [CommRing R'] [SetLike 𝒮 R] [SetLike 𝒮' R']

/-- Every entry of the matrix belongs to `s`. -/
def EntriesIn (s : 𝒮) (g : Unitriangular n R) : Prop := ∀ i j, g i j ∈ s

/-- Through upper diagonal `d-1` the entries belong to `s`. -/
def EntriesThrough (s : 𝒮) (d : ℕ) (g : Unitriangular n R) : Prop :=
  ∀ i j, j.val - i.val < d → g i j ∈ s

variable {s : 𝒮} {s' : 𝒮'} {g h : Unitriangular n R}

theorem EntriesIn.entriesThrough (hg : g.EntriesIn s) (d : ℕ) : g.EntriesThrough s d :=
  fun _ _ _ => hg _ _

theorem EntriesThrough.entriesIn (hg : g.EntriesThrough s n) : g.EntriesIn s :=
  fun i j => hg i j (by omega)

theorem EntriesThrough.mono (hg : g.EntriesThrough s d) {d' : ℕ} (hd : d' ≤ d) :
    g.EntriesThrough s d' :=
  fun _ _ hij => hg _ _ (hij.trans_le hd)

theorem EntriesIn.map (hg : g.EntriesIn s) (φ : R →+* R') (hφ : Set.MapsTo φ s s') :
    (map φ g).EntriesIn s' :=
  fun _ _ => hφ (hg _ _)

theorem mul_apply_between (g h : Unitriangular n R) {i j} (hij : i < j) :
    (g * h) i j = g i j + h i j + ∑ k ∈ Finset.Ioo i j, g i k * h k j := by
  rw [add_assoc, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ _⟩),
    diag_one, diag_one, mul_one, one_mul]
  congr 2
  refine Eq.symm (Finset.sum_subset ?_ ?_)
  · intro k hk
    obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hk
    simp [ha.ne', hb.ne]
  intro k hk hk'
  simp only [Finset.mem_erase, Finset.mem_Ioo] at hk hk'
  rcases lt_or_gt_of_ne hk.1 with ha | ha
  · rw [g.below_diag_zero ha, zero_mul]
  rw [h.below_diag_zero (by omega : j < k), mul_zero]

variable [SubringClass 𝒮 R]

theorem entriesIn_one : (1 : Unitriangular n R).EntriesIn s := by
  intro i j
  rw [one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

/-- Entries on the next upper diagonal add modulo the subring. -/
theorem EntriesThrough.mul_sub (hg : g.EntriesThrough s d) (hh : h.EntriesThrough s d)
    {i j : Fin n} (hd : j.val - i.val ≤ d) :
    (g * h) i j - g i j - h i j ∈ s := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [mul_apply_between _ _ hij, sub_sub, add_sub_cancel_left]
    apply sum_mem
    intro k hk
    obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hk
    exact mul_mem (hg _ _ (by omega)) (hh _ _ (by omega))
  · rw [diag_one, diag_one, diag_one]; simpa using neg_mem (one_mem s)
  · rw [below_diag_zero _ hij, below_diag_zero _ hij, below_diag_zero _ hij, sub_self, sub_self]
    exact zero_mem _

theorem EntriesThrough.mul (hg : g.EntriesThrough s d) (hh : h.EntriesThrough s d) :
    (g * h).EntriesThrough s d := by
  intro i j hd
  simpa only [sub_add_cancel] using add_mem (add_mem (hg.mul_sub hh hd.le) (hh i j hd)) (hg i j hd)

theorem EntriesThrough.inv (hg : g.EntriesThrough s d) : g⁻¹.EntriesThrough s d := by
  induction d with
  | zero => exact fun _ _ hd => (Nat.not_lt_zero _ hd).elim
  | succ d ih =>
    intro i j hd
    have hg' := hg.mono (Nat.le_succ d)
    have hm := hg'.mul_sub (ih hg') (Nat.lt_succ_iff.mp hd)
    rw [mul_inv_cancel] at hm
    simpa only [sub_sub_cancel] using sub_mem (sub_mem (entriesIn_one i j) (hg i j hd)) hm

theorem EntriesIn.mul (hg : g.EntriesIn s) (hh : h.EntriesIn s) : (g * h).EntriesIn s :=
  ((hg.entriesThrough n).mul (hh.entriesThrough n)).entriesIn

theorem EntriesIn.inv (hg : g.EntriesIn s) : g⁻¹.EntriesIn s :=
  (hg.entriesThrough n).inv.entriesIn

theorem EntriesIn.div (hg : g.EntriesIn s) (hh : h.EntriesIn s) : (g / h).EntriesIn s :=
  div_eq_mul_inv g h ▸ hg.mul hh.inv

end Ring

section Norm

variable [NormedCommRing R] [NormedCommRing R'] {g h : Unitriangular n R}

/-- Integrality through the (d−1)st upper diagonal. -/
def IntegralThrough (d : ℕ) (g : Unitriangular n R) : Prop :=
  ∀ i j, j.val - i.val < d → ‖g i j‖ ≤ 1

theorem IntegralThrough.map (hg : g.IntegralThrough d) (φ : R →+* R')
    (hφ : ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1) : (map φ g).IntegralThrough d :=
  fun _ _ hd => hφ _ (hg _ _ hd)

variable [NormOneLeOne R]

theorem integralThrough_of_norm_le_one (hg : ‖g‖ ≤ 1) (d : ℕ) : g.IntegralThrough d :=
  fun _ _ _ => norm_le_one_iff.mp hg _ _

theorem IntegralThrough.norm_le_one (hg : g.IntegralThrough n) : ‖g‖ ≤ 1 :=
  norm_le_one_iff.mpr (fun i j => hg i j (by omega))

variable [IsUltrametricDist R]

theorem IntegralThrough.entriesThrough (hg : g.IntegralThrough d) :
    g.EntriesThrough (UnitBall.subring R) d := hg

theorem IntegralThrough.norm_mul_sub (hg : g.IntegralThrough d) (hh : h.IntegralThrough d)
    {i j : Fin n} (hd : j.val - i.val = d) :
    ‖(g * h) i j - g i j - h i j‖ ≤ 1 :=
  hg.entriesThrough.mul_sub hh.entriesThrough hd.le

theorem IntegralThrough.mul (hg : g.IntegralThrough d)
    (hh : h.IntegralThrough d) : (g * h).IntegralThrough d :=
  hg.entriesThrough.mul hh.entriesThrough

theorem IntegralThrough.inv (hg : g.IntegralThrough d) : g⁻¹.IntegralThrough d :=
  hg.entriesThrough.inv

/-- Find a matrix `h` over one of the given subrings with `g / h` integral.
The hypothesis allows enlarging the subring to approximate one entry of the
ratio when all diagonals closer to the main diagonal are already integral. -/
theorem exists_integral_ratio_of_entries {α : Type*} (s : α → Subring R) (a₀ : α)
    (g : Unitriangular n R)
    (step : ∀ (a : α) (h : Unitriangular n R), h.EntriesIn (s a) →
      ∀ i j : Fin n, i < j → (g / h).IntegralThrough (j.val - i.val) →
        ∃ a', s a ≤ s a' ∧ ∃ x ∈ s a', ‖(g / h) i j - x‖ ≤ 1) :
    ∃ a h, EntriesIn (s a) h ∧ ‖g / h‖ ≤ 1 := by
  classical
  suffices aux : ∀ d, ∃ a h, EntriesIn (s a) h ∧ (g / h).IntegralThrough d by
    obtain ⟨a, h, hh, hl⟩ := aux n
    exact ⟨a, h, hh, hl.norm_le_one⟩
  intro d
  induction d with
  | zero => exact ⟨a₀, 1, entriesIn_one, fun i j hij => by omega⟩
  | succ d ih =>
    obtain ⟨a, h, hh, hl⟩ := ih
    -- Gather simultaneous scalar approximations, enlarging a finite number of times.
    have gather (c : Finset (UpperIndex n)) : ∃ b, h.EntriesIn (s b) ∧
        ∀ ij ∈ c, ∃ x ∈ s b,
          (ij.val.2.val - ij.val.1.val ≤ d →
            ‖(g / h) ij.val.1 ij.val.2 - x‖ ≤ 1) := by
      induction c using Finset.induction_on with
      | empty => exact ⟨a, hh, by simp⟩
      | @insert ij c _ ih =>
        obtain ⟨b, hb, hc⟩ := ih
        rcases ij with ⟨⟨i, j⟩, hij⟩
        obtain ⟨b', hb', hx⟩ : ∃ b', s b ≤ s b' ∧ ∃ x ∈ s b',
            (j.val - i.val ≤ d → ‖(g / h) i j - x‖ ≤ 1) := by
          by_cases hd : j.val - i.val ≤ d
          · obtain ⟨b', hb', x, hx, hnx⟩ := step b h hb i j hij
              (fun _ _ hlt => hl _ _ (hlt.trans_le hd))
            exact ⟨b', hb', x, hx, fun _ => hnx⟩
          · exact ⟨b, le_rfl, 0, zero_mem _, fun hd' => (hd hd').elim⟩
        refine ⟨b', fun _ _ => hb' (hb _ _), fun kl hkl => ?_⟩
        rcases Finset.mem_insert.mp hkl with rfl | hkl
        · exact hx
        obtain ⟨y, hy, hny⟩ := hc kl hkl
        exact ⟨y, hb' hy, hny⟩
    obtain ⟨b, hb, all⟩ := gather Finset.univ
    choose x hx hnx using fun ij => all ij (Finset.mem_univ _)
    let u := ofUpper x
    have hu (i j : Fin n) : u i j ∈ s b ∧
        (j.val - i.val ≤ d → (g / h) i j - u i j ∈ UnitBall.subring R) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [ofUpper_apply _ hij]
        exact ⟨hx _, hnx ⟨(i, j), hij⟩⟩
      · simp
      · simp [below_diag_zero _ hij]
    have hul : u.EntriesThrough (UnitBall.subring R) d := by
      intro i j hd
      simpa only [sub_sub_cancel] using sub_mem (hl.entriesThrough i j hd) ((hu i j).2 hd.le)
    refine ⟨b, u * h, EntriesIn.mul (fun i j => (hu i j).1) hb, ?_⟩
    rw [show g / (u * h) = g / h / u by simp [div_eq_mul_inv, mul_assoc]]
    have hl' : (g / h / u).EntriesThrough (UnitBall.subring R) d := hl.entriesThrough.mul hul.inv
    intro i j hd
    have hd' : j.val - i.val ≤ d := Nat.lt_succ_iff.mp hd
    have hm := hl'.mul_sub hul hd'
    rw [div_mul_cancel, sub_right_comm] at hm
    have := sub_mem ((hu i j).2 hd') hm
    rw [sub_sub_cancel] at this
    exact this

end Norm

end OAI.LinearAlgebra.Unitriangular
end
-- <<< OAI.LinearAlgebra.Unitriangular.Superdiagonal


-- >>> OAI.RingTheory.AbsoluteDerivation.Basic
section
/-!
# Absolute derivations into a ring

For a ring homomorphism `f : R →+* S`, the absolute derivations along `f` form an `S`-module.
They identify with lifts of `f` to the dual numbers over `S`. In positive characteristic
these maps automatically differentiate relative to any perfect ground field.

* `AbsoluteDerivation f`: absolute derivations along `f`.
* `AbsoluteDerivation.eval`, `AbsoluteDerivation.evals`: evaluate at an element or a family of elements.
* `AbsoluteDerivation.precomp`, `AbsoluteDerivation.postcomp`: compose with ring homomorphisms.
* `AbsoluteDerivation.dual`, `AbsoluteDerivation.ofDual`: the correspondence with maps to `DualNumber S`.
-/

section

namespace OAI.RingTheory

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Absolute derivations along a ring homomorphism `f : R →+* S`. -/
structure AbsoluteDerivation (f : R →+* S) where
  toFun : R → S
  map_add' (x y : R) : toFun (x + y) = toFun x + toFun y
  leibniz' (x y : R) : toFun (x * y) = f x * toFun y + toFun x * f y

namespace AbsoluteDerivation

variable {f : R →+* S}

instance : FunLike (AbsoluteDerivation f) R S where
  coe := AbsoluteDerivation.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

instance : AddMonoidHomClass (AbsoluteDerivation f) R S where
  map_add := AbsoluteDerivation.map_add'
  map_zero D := by
    apply add_left_cancel (a := D 0)
    rw [add_zero]
    simpa only [add_zero] using! (D.map_add' 0 0).symm

@[simp]
theorem mk_apply (d ha hm x) : (AbsoluteDerivation.mk (f := f) d ha hm) x = d x := rfl


theorem ext {D E : AbsoluteDerivation f} (h : ∀ x, D x = E x) : D = E :=
  DFunLike.ext _ _ h

theorem leibniz (D : AbsoluteDerivation f) (x y : R) : D (x * y) = f x * D y + D x * f y :=
  D.leibniz' x y

@[simp]
theorem map_one_eq_zero (D : AbsoluteDerivation f) : D 1 = 0 := by
  apply add_left_cancel (a := D 1)
  simpa only [add_zero, mul_one, map_one, one_mul] using (D.leibniz 1 1).symm

theorem leibniz_pow (D : AbsoluteDerivation f) (x : R) (n : ℕ) :
    D (x ^ n) = n * f x ^ (n - 1) * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', leibniz, ih, map_pow, Nat.cast_succ, Nat.succ_sub_one, add_mul, one_mul, add_mul]
    congr 1
    · rw [← mul_assoc, mul_left_comm (f x), ← pow_succ']
      cases n with
      | zero => simp
      | succ n => rfl
    · exact mul_comm _ _

/-! ## Pointwise module structure -/

section

instance : Zero (AbsoluteDerivation f) where
  zero := ⟨fun _ => 0, fun _ _ => (zero_add _).symm, fun _ _ => by
    rw [zero_mul, mul_zero, zero_add]⟩

instance : Add (AbsoluteDerivation f) where
  add D E := ⟨fun x => D x + E x,
    fun _ _ => by rw [map_add, map_add, add_add_add_comm],
    fun _ _ => by rw [leibniz, leibniz, mul_add, add_mul, add_add_add_comm]⟩

instance : Neg (AbsoluteDerivation f) where
  neg D := ⟨fun x => -D x,
    fun _ _ => by rw [map_add, neg_add],
    fun _ _ => by rw [leibniz, neg_add, neg_mul, mul_neg]⟩

instance : Sub (AbsoluteDerivation f) where
  sub D E := ⟨fun x => D x - E x,
    fun _ _ => by rw [map_add, map_add, add_sub_add_comm],
    fun _ _ => by rw [leibniz, leibniz, mul_sub, sub_mul, add_sub_add_comm]⟩

/-- Scalar multiplication by the action of a semiring on the codomain. -/
def scale {A : Type*} [Semiring A] [Module A S] [IsScalarTower A S S] (a : A)
    (D : AbsoluteDerivation f) : AbsoluteDerivation f :=
  ⟨fun x => a • D x, fun _ _ => by rw [map_add, smul_add],
   fun x y => by
     rw [leibniz, smul_add, mul_comm (f x) (D y), ← smul_mul_assoc,
       ← smul_mul_assoc, mul_comm _ (f x)]⟩

instance : AddCommGroup (AbsoluteDerivation f) :=
  letI : SMul ℕ (AbsoluteDerivation f) := ⟨scale⟩
  letI : SMul ℤ (AbsoluteDerivation f) := ⟨scale⟩
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module S (AbsoluteDerivation f) :=
  letI : SMul S (AbsoluteDerivation f) := ⟨scale⟩
  let F : AbsoluteDerivation f →+ (R → S) :=
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ => rfl }
  Function.Injective.module S F (by exact DFunLike.coe_injective) (fun _ _ => rfl)

@[simp] theorem zero_apply (x : R) : (0 : AbsoluteDerivation f) x = 0 := rfl

@[simp] theorem add_apply (D E : AbsoluteDerivation f) (x : R) : (D + E) x = D x + E x := rfl

@[simp] theorem neg_apply (D : AbsoluteDerivation f) (x : R) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D E : AbsoluteDerivation f) (x : R) : (D - E) x = D x - E x := rfl

@[simp] theorem smul_apply (a : S) (D : AbsoluteDerivation f) (x : R) : (a • D) x = a • D x := rfl

end

/-! ## Evaluation and composition -/

variable (f)

/-- Evaluation at a fixed ring element, viewed as a linear functional. -/
def eval (x : R) : AbsoluteDerivation f →ₗ[S] S where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate a derivation at a tuple. -/
def evals {ι : Type*} (x : ι → R) : AbsoluteDerivation f →ₗ[S] (ι → S) where
  toFun D i := D (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Precompose a derivation with a ring homomorphism. -/
def precomp (g : T →+* R) : AbsoluteDerivation f →ₗ[S] AbsoluteDerivation (f.comp g) where
  toFun D := ⟨fun x => D (g x), fun x y => by rw [map_add, map_add],
    fun x y => by rw [map_mul, leibniz]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Postcompose a derivation with a ring homomorphism. -/
def postcomp (g : T →+* R) : AbsoluteDerivation g →ₛₗ[f] AbsoluteDerivation (f.comp g) where
  toFun D := ⟨fun x => f (D x), fun x y => by rw [map_add, map_add],
    fun x y => by rw [leibniz, map_add, map_mul, map_mul]; rfl⟩
  map_add' D E := ext fun x => map_add f (D x) (E x)
  map_smul' a D := ext fun x => map_mul f a (D x)

variable {f}

/-- Transport derivations along an equality of ring homomorphisms. -/
protected def congr {g : R →+* S} (h : f = g) : AbsoluteDerivation f ≃ₗ[S] AbsoluteDerivation g where
  toFun D := ⟨D, map_add D, fun x y => by subst g; exact D.leibniz x y⟩
  invFun D := ⟨D, map_add D, fun x y => by subst g; exact D.leibniz x y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_apply (x : R) (D : AbsoluteDerivation f) : eval f x D = D x := rfl

@[simp] theorem evals_apply {ι : Type*} (x : ι → R) (D : AbsoluteDerivation f) (i : ι) :
    evals f x D i = D (x i) := rfl

@[simp] theorem precomp_apply (g : T →+* R) (D : AbsoluteDerivation f) (x : T) :
    precomp f g D x = D (g x) := rfl

@[simp] theorem postcomp_apply (g : T →+* R) (D : AbsoluteDerivation g) (x : T) :
    postcomp f g D x = f (D x) := rfl

@[simp] theorem congr_apply {g : R →+* S} (h : f = g) (D : AbsoluteDerivation f) (x : R) :
    AbsoluteDerivation.congr h D x = D x := rfl

@[simp] theorem congr_symm_apply {g : R →+* S} (h : f = g) (D : AbsoluteDerivation g) (x : R) :
    (AbsoluteDerivation.congr h).symm D x = D x := rfl

@[simp] theorem nsmul_apply (n : ℕ) (D : AbsoluteDerivation f) (x : R) : (n • D) x = n • D x := rfl

@[simp] theorem zsmul_apply (n : ℤ) (D : AbsoluteDerivation f) (x : R) : (n • D) x = n • D x := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (d : ι → AbsoluteDerivation f) (x : R) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x :=
  map_sum (eval f x) d s

/-! ## Constants of a derivation -/

variable (D : AbsoluteDerivation f)

theorem apply_pow_eq_zero_of_cast_eq_zero (p : ℕ) (hp : (p : S) = 0) (x : R) : D (x ^ p) = 0 := by
  rw [leibniz_pow, hp, zero_mul, zero_mul]

theorem apply_pow_charP_eq_zero (p : ℕ) [CharP R p] (x : R) : D (x ^ p) = 0 :=
  D.apply_pow_eq_zero_of_cast_eq_zero p (by rw [← map_natCast f, CharP.cast_eq_zero R p, map_zero]) x

@[simp] theorem map_natCast_eq_zero (n : ℕ) : D n = 0 := by
  rw [← nsmul_one, map_nsmul, map_one_eq_zero, smul_zero]

@[simp] theorem map_intCast_eq_zero (n : ℤ) : D n = 0 := by
  rw [← zsmul_one, map_zsmul, map_one_eq_zero, smul_zero]

@[simp] theorem map_ofNat_eq_zero (n : ℕ) [n.AtLeastTwo] : D ofNat(n) = 0 :=
  D.map_natCast_eq_zero n

/-- Elements annihilated by a derivation, bundled as a subring. -/
def constants : Subring R := {
  carrier := {x | D x = 0}
, add_mem' hx hy := by
    change D (_ + _) = 0
    rw [map_add, show D _ = 0 from hx, show D _ = 0 from hy, add_zero]
  mul_mem' hx hy := by
    change D (_ * _) = 0
    rw [leibniz, show D _ = 0 from hx, show D _ = 0 from hy, zero_mul, mul_zero, add_zero]
  neg_mem' hx := by
    change D (-_) = 0
    rw [map_neg, show D _ = 0 from hx, neg_zero]
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
}

@[simp] theorem mem_constants (x : R) : x ∈ D.constants ↔ D x = 0 := Iff.rfl

/-! ## Dual numbers -/

open TrivSqZeroExt

/-- A derivation along `f` considered as a deformation of `f` over the dual numbers. -/
def dual : R →+* DualNumber S where
  toFun x := (f x, D x)
  map_one' := TrivSqZeroExt.ext (map_one f) D.map_one_eq_zero
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x y) (D.leibniz x y)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero D)
  map_add' x y := TrivSqZeroExt.ext (map_add f x y) (map_add D x y)

@[simp] theorem dual_fst (x : R) : (D.dual x).fst = f x := rfl

@[simp] theorem dual_snd (x : R) : (D.dual x).snd = D x := rfl

theorem dual_injective : Function.Injective (dual (f := f)) := by
  intro D E h
  exact AbsoluteDerivation.ext fun x => by rw [← dual_snd D, h, dual_snd]

theorem dual_precomp (g : T →+* R) : (precomp f g D).dual = D.dual.comp g := rfl

/-- Extract the derivation from a deformation of `f` over the dual numbers. -/
def ofDual (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) : AbsoluteDerivation f :=
  ⟨fun x => (d x).snd, fun x y => by rw [map_add]; rfl,
    fun x y => by rw [map_mul, DualNumber.snd_mul, h, h]⟩

@[simp] theorem ofDual_apply (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) (x : R) :
    ofDual d h x = (d x).snd := rfl

@[simp] theorem ofDual_dual (d : R →+* DualNumber S) (h : ∀ x, (d x).fst = f x) :
    (ofDual d h).dual = d :=
  RingHom.ext fun x => TrivSqZeroExt.ext (h x).symm rfl

end AbsoluteDerivation

end OAI.RingTheory
end
-- <<< OAI.RingTheory.AbsoluteDerivation.Basic


-- >>> OAI.RingTheory.AbsoluteDerivation.Evaluation
section
/-!
# Evaluation and change of rings for absolute derivations

A derivation factors through a quotient precisely when it vanishes on the kernel,
and it extends uniquely along a localization. In positive characteristic it vanishes
on the image of a perfect ground ring.

For a field-valued derivation, the values on a family can be prescribed freely
precisely when the evaluation functionals are linearly independent. Starting with
such a family, `AbsoluteDerivation.extend_evals` selects extra coordinates from
any larger family that determines all derivations. Bijectivity of evaluation
persists under extension of the target field.

For rings essentially of finite type over a perfect ground ring of positive
characteristic, finitely many coordinates determine every derivation.
-/

section

namespace OAI.RingTheory.AbsoluteDerivation

open Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

section
variable (f : B →+* C) (g : A →+* B)

theorem precomp_injective_of_surjective (h : Surjective g) : Injective (precomp f g) := by
  intro D E he
  apply AbsoluteDerivation.ext; intro b
  obtain ⟨a, rfl⟩ := h b
  exact DFunLike.congr_fun he a

/-- The range of precomposition with a surjection consists of the derivations
killing its kernel. -/
theorem mem_range_precomp_of_surjective (h : Surjective g) (D : AbsoluteDerivation (f.comp g)) :
    D ∈ LinearMap.range (precomp f g) ↔ ∀ a, g a = 0 → D a = 0 := by
  constructor
  · rintro ⟨E, rfl⟩ a ha
    rw [precomp_apply, ha, map_zero]
  intro hD
  have hk : RingHom.ker g ≤ RingHom.ker D.dual := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    apply TrivSqZeroExt.ext
    · simp [ha]
    · simp [hD a ha]
  let d := g.liftOfSurjective h ⟨D.dual, hk⟩
  have hd (a) : d (g a) = D.dual a := g.liftOfSurjective_comp_apply ..
  have hfst (b) : (d b).fst = f b := by
    obtain ⟨a, rfl⟩ := h b
    rw [hd, dual_fst, RingHom.comp_apply]
  refine ⟨ofDual d hfst, AbsoluteDerivation.ext fun a => ?_⟩
  rw [precomp_apply, ofDual_apply, hd, dual_snd]

theorem precomp_bijective_of_bijective (h : Bijective g) : Bijective (precomp f g) := by
  refine ⟨precomp_injective_of_surjective f g h.2, fun D => ?_⟩
  apply (mem_range_precomp_of_surjective f g h.2 D).mpr
  intro a ha
  rw [h.1 (ha.trans (map_zero g).symm), map_zero]

theorem postcomp_injective_of_injective (h : Injective f) : Injective (postcomp f g) := by
  intro D E he
  exact AbsoluteDerivation.ext fun a => h (DFunLike.congr_fun he a)

end

theorem mem_range_precomp_quotient (I : Ideal A) (f : A ⧸ I →+* C)
    (D : AbsoluteDerivation (f.comp (Ideal.Quotient.mk I))) :
    D ∈ LinearMap.range (precomp f (Ideal.Quotient.mk I)) ↔ ∀ a ∈ I, D a = 0 := by
  simp only [mem_range_precomp_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem mem_range_precomp_of_span_ker (f : B →+* C) (g : A →+* B)
    (h : Surjective g) (s : Set A) (hs : Ideal.span s = RingHom.ker g)
    (D : AbsoluteDerivation (f.comp g)) :
    D ∈ LinearMap.range (precomp f g) ↔ ∀ a ∈ s, D a = 0 := by
  have he (a) (ha : a ∈ s) : g a = 0 := by
    rw [← RingHom.mem_ker, ← hs]
    exact Ideal.subset_span ha
  rw [mem_range_precomp_of_surjective _ _ h]
  constructor
  · exact fun H a ha => H a (he a ha)
  intro H a ha
  have hk : Ideal.span s ≤ RingHom.ker D.dual := by
    rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    apply TrivSqZeroExt.ext
    · simp [he x hx]
    · simp [H x hx]
  rw [hs] at hk
  exact congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp (hk (RingHom.mem_ker.mpr ha)))

theorem precomp_bijective_of_isLocalization [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (f : B →+* C) :
    Bijective (precomp f (algebraMap A B)) := by
  constructor
  · intro D E h
    exact dual_injective (IsLocalization.ringHom_ext M (congrArg dual h))
  intro D
  have hu (m : M) : IsUnit (D.dual m) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, dual_fst]
    exact (IsLocalization.map_units B m).map f
  let d : B →+* DualNumber C := IsLocalization.lift hu
  have hd (a) : d (algebraMap A B a) = D.dual a := IsLocalization.lift_eq hu a
  have hdf : (TrivSqZeroExt.fstHom C C C).toRingHom.comp d = f := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun a => ?_)
    change (d (algebraMap A B a)).fst = _
    rw [hd, dual_fst]
  have hfst (b) : (d b).fst = f b := DFunLike.congr_fun hdf b
  refine ⟨ofDual d hfst, AbsoluteDerivation.ext fun a => ?_⟩
  rw [precomp_apply, ofDual_apply, hd, dual_snd]

theorem apply_eq_zero_of_perfect (p : ℕ) [PerfectRing A p] [CharP A p] {f : A →+* B}
    (D : AbsoluteDerivation f) (a : A) : D a = 0 := by
  obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective a
  rw [← hb]
  exact D.apply_pow_charP_eq_zero p b

theorem comp_eq_zero_of_perfect {f : B →+* C} (D : AbsoluteDerivation f) (p : ℕ) [PerfectRing A p] [CharP A p]
    (g : A →+* B) (a : A) : D (g a) = 0 :=
  (precomp f g D).apply_eq_zero_of_perfect p a

theorem algebraMap_eq_zero_of_perfect [Algebra A B] {f : B →+* C} (D : AbsoluteDerivation f)
    (p : ℕ) [PerfectRing A p] [CharP A p] (a : A) : D (algebraMap A B a) = 0 :=
  D.comp_eq_zero_of_perfect p (algebraMap A B) a

section
variable {ι : Type*}

/-- Transfer injectivity of tuple-evaluation along a map `g` that induces
injective pullback of derivations (e.g., localization or surjection). -/
theorem evals_injective_of_precomp_injective (f : B →+* C) (g : A →+* B) (x : ι → A)
    (hg : Injective (precomp f g)) (hx : Injective (evals (f.comp g) x)) :
    Injective (evals f (g ∘ x)) :=
  hx.comp hg

theorem evals_injective_iff_of_precomp_bijective (f : B →+* C) (g : A →+* B) (x : ι → A)
    (hg : Bijective (precomp f g)) :
    Injective (evals f (g ∘ x)) ↔ Injective (evals (f.comp g) x) := by
  refine ⟨fun H D E he => ?_, evals_injective_of_precomp_injective f g x hg.1⟩
  obtain ⟨D, rfl⟩ := hg.2 D
  obtain ⟨E, rfl⟩ := hg.2 E
  exact congrArg (precomp f g) (H he)

theorem evals_surjective_iff_of_precomp_surjective (f : B →+* C) (g : A →+* B) (x : ι → A)
    (hg : Surjective (precomp f g)) :
    Surjective (evals f (g ∘ x)) ↔ Surjective (evals (f.comp g) x) := by
  refine ⟨fun H y => ?_, fun H => H.comp hg⟩
  obtain ⟨D, h⟩ := H y
  exact ⟨precomp f g D, h⟩

/-- Extensionality on algebra generators. -/
theorem ext_adjoin [Algebra A B] {f : B →+* C} {D E : AbsoluteDerivation f}
    (s : Set B) (hs : Algebra.adjoin A s = ⊤)
    (hk : ∀ a : A, D (algebraMap A B a) = E (algebraMap A B a))
    (he : ∀ x ∈ s, D x = E x) : D = E := by
  apply AbsoluteDerivation.ext; intro b
  have hb : b ∈ Algebra.adjoin A s := hs.symm ▸ Algebra.mem_top
  exact Algebra.adjoin_induction he hk
    (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun _ _ _ _ hx hy => by rw [leibniz, leibniz, hx, hy]) hb

theorem evals_injective_of_adjoin [Algebra A B] (p : ℕ) [PerfectRing A p] [CharP A p]
    (f : B →+* C) (x : ι → B) (h : Algebra.adjoin A (Set.range x) = ⊤) :
    Injective (evals f x) := by
  intro D E he
  refine ext_adjoin _ h (fun a => (D.algebraMap_eq_zero_of_perfect p a).trans
    (E.algebraMap_eq_zero_of_perfect p a).symm) ?_
  rintro _ ⟨i, rfl⟩
  exact congrFun he i

end

/-! ## Coordinates for derivations -/

variable {ι : Type*}

theorem evals_surjective_of_single [Finite ι] [DecidableEq ι] (f : A →+* B) (x : ι → A)
    (h : ∀ i, ∃ D : AbsoluteDerivation f, ∀ j, D (x j) = if j = i then 1 else 0) :
    Surjective (evals f x) := by
  let := Fintype.ofFinite ι
  choose D hD using h
  intro y
  exact ⟨∑ i, y i • D i, funext fun j => by simp [hD]⟩

/-- Independence (surjectivity of tangent evaluation) ascends along a target change. -/
theorem evals_surjective_postcomp [Finite ι] (f : B →+* C) (g : A →+* B) (x : ι → A)
    (h : Surjective (evals g x)) : Surjective (evals (f.comp g) x) := by
  classical
  apply evals_surjective_of_single
  intro i
  obtain ⟨D, hD⟩ := h (fun j => if j = i then 1 else 0)
  refine ⟨postcomp f g D, fun j => ?_⟩
  have hx : D (x j) = _ := congrFun hD j
  rw [postcomp_apply, hx, apply_ite f, map_one, map_zero]

/-- Test a derivation over an algebra via a linear form. -/
def contract [Algebra B C] (g : A →+* B)
    (D : AbsoluteDerivation ((algebraMap B C).comp g)) (φ : Module.Dual B C) : AbsoluteDerivation g :=
  ⟨fun a => φ (D a), fun _ _ => by rw [map_add, map_add], fun a b => by
    rw [leibniz, map_add, RingHom.comp_apply, RingHom.comp_apply,
      ← Algebra.smul_def, mul_comm (D a), ← Algebra.smul_def,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (g b)]⟩

variable {K : Type*} [Field K]

theorem evals_injective_postcomp (f : K →+* C) (g : A →+* K) (x : ι → A)
    (h : Injective (evals g x)) : Injective (evals (f.comp g) x) := by
  let := f.toAlgebra
  intro D E hDE
  apply AbsoluteDerivation.ext; intro a
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have he : contract g D φ = contract g E φ :=
    h (funext fun i => congrArg φ (congrFun hDE i))
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun he a

section
variable [Nontrivial C]

theorem evals_injective_postcomp_iff (f : K →+* C) (g : A →+* K) (x : ι → A) :
    Injective (evals (f.comp g) x) ↔ Injective (evals g x) := by
  refine ⟨fun H D E h => ?_, evals_injective_postcomp f g x⟩
  exact postcomp_injective_of_injective f g f.injective
    (H (funext fun i => congrArg f (congrFun h i)))

theorem evals_surjective_postcomp_iff [Finite ι] (f : K →+* C) (g : A →+* K) (x : ι → A) :
    Surjective (evals (f.comp g) x) ↔ Surjective (evals g x) := by
  refine ⟨fun H y => ?_, evals_surjective_postcomp f g x⟩
  let := f.toAlgebra
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := C))
  obtain ⟨D, hD⟩ := H fun i => y i • (1 : C)
  refine ⟨contract g D φ, funext fun i => ?_⟩
  have he : D (x i) = _ := congrFun hD i
  change φ (D (x i)) = _
  rw [he, map_smul, hφ, smul_eq_mul, mul_one]

theorem evals_bijective_postcomp_iff [Finite ι] (f : K →+* C) (g : A →+* K) (x : ι → A) :
    Bijective (evals (f.comp g) x) ↔ Bijective (evals g x) :=
  and_congr (evals_injective_postcomp_iff f g x) (evals_surjective_postcomp_iff f g x)

end

theorem eval_add (f : A →+* B) (a b : A) : eval f (a + b) = eval f a + eval f b :=
  LinearMap.ext fun D => map_add D _ _

theorem eval_mul (f : A →+* B) (a b : A) : eval f (a * b) = f a • eval f b + f b • eval f a :=
  LinearMap.ext fun D => by simp only [eval_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, leibniz, mul_comm (D a)]

section Dimension

open Module (finrank)

variable {R : Type*} [CommRing R] [Finite ι] {x : ι → R}

/-- A finite family on which derivations are freely and uniquely specified gives
the dimension of the space of derivations. -/
theorem finrank_of_evals_bijective {f : R →+* K} (hx : Bijective (evals f x)) :
    finrank K (AbsoluteDerivation f) = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [(LinearEquiv.ofBijective _ hx).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- If the family determines derivations, its size bounds their dimension. -/
theorem finrank_le_of_evals_injective {f : R →+* K} (hx : Injective (evals f x)) :
    finrank K (AbsoluteDerivation f) ≤ Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card K]
  exact LinearMap.finrank_le_finrank_of_injective hx

end Dimension

variable (f : A →+* K)

/-- Independence can be tested by specializing a dual vector, since any linear functional
on `(AbsoluteDerivation f)*` defines a derivation by restriction to vectors coming from ring elements. -/
theorem evals_surjective_iff_linearIndependent (x : ι → A) :
    Surjective (evals f x) ↔ LinearIndependent K (fun i => eval f (x i)) := by
  constructor
  · intro h
    refine linearIndependent_iff'.mpr fun s g he i hi => ?_
    classical
    obtain ⟨D, hD⟩ := h (fun j => if j = i then 1 else 0)
    have hx (j) : D (x j) = _ := congrFun hD j
    simpa [LinearMap.sum_apply, hx, hi] using DFunLike.congr_fun he D
  · intro h y
    obtain ⟨φ, hφ⟩ := ((Module.Basis.span h).constr K y).exists_extend
    let D : AbsoluteDerivation f := ⟨fun a => φ (eval f a),
      fun _ _ => by rw [eval_add, map_add],
      fun a b => by rw [eval_mul, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm (f b)]⟩
    refine ⟨D, funext fun i => ?_⟩
    have e := DFunLike.congr_fun hφ (Module.Basis.span h i)
    rw [Module.Basis.constr_basis, Module.Basis.span_apply] at e
    exact e

/-- Select coordinates forming a basis from any generating family. More generally,
one can retain any subfamily on which derivations can be freely prescribed. -/
theorem extend_evals_subtype (x : ι → A) (s : Set ι)
    (hs : Surjective (evals f (fun i : s => x i))) (hx : Injective (evals f x)) :
    ∃ t : Set ι, s ⊆ t ∧ Bijective (evals f (fun i : t => x i)) := by
  let e (i : ι) := eval f (x i)
  rw [evals_surjective_iff_linearIndependent] at hs
  have hs' : LinearIndepOn K e s := hs
  let t := hs'.extend (Set.subset_univ s)
  refine ⟨t, hs'.subset_extend _, ?_, ?_⟩
  · intro D E he
    refine hx (funext fun i => ?_)
    have hi : e i ∈ Submodule.span K (e '' t) :=
      hs'.image_subset_span_image_extend _ (Set.mem_image_of_mem _ (Set.mem_univ i))
    change (e i) D = (e i) E
    generalize e i = u at hi ⊢
    induction hi using Submodule.span_induction with
    | mem _ h => rcases h with ⟨j, hj, rfl⟩; exact congrFun he ⟨j, hj⟩
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    | smul _ _ _ h => rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
  · rw [evals_surjective_iff_linearIndependent]
    exact hs'.linearIndepOn_extend _

theorem exists_evals_subtype (x : ι → A) (hx : Injective (evals f x)) :
    ∃ t : Set ι, Bijective (evals f (fun i : t => x i)) := by
  obtain ⟨t, _, ht⟩ := extend_evals_subtype f x ∅
    (fun _ => ⟨0, funext fun i => isEmptyElim i⟩) hx
  exact ⟨t, ht⟩

/-- Extend the coordinates `x` by a subfamily of `y` so that evaluation is bijective. -/
theorem extend_evals {ι' : Type*} (x : ι → A) (y : ι' → A)
    (hx : Surjective (evals f x)) (hy : Injective (evals f (Sum.elim x y))) :
    ∃ s : Set ι', Bijective (evals f (Sum.elim x (fun i : s => y i))) := by
  let iL : ι → ι ⊕ ι' := Sum.inl
  have hs : Surjective (evals f (fun j : Set.range iL => Sum.elim x y j)) := by
    intro z
    obtain ⟨D, hD⟩ := hx (fun i => z ⟨iL i, i, rfl⟩)
    refine ⟨D, ?_⟩
    funext j; rcases j with ⟨_, i, rfl⟩
    exact congrFun hD i
  obtain ⟨t, ht, hj, hk⟩ := extend_evals_subtype f _ _ hs hy
  let s : Set ι' := Sum.inr ⁻¹' t
  refine ⟨s, ?_, ?_⟩
  · intro D E h
    apply hj
    funext j
    rcases j with ⟨i | i, hi⟩
    · exact congrFun h (.inl i)
    · exact congrFun h (.inr ⟨i, hi⟩)
  · intro z
    let z' : (j : ι ⊕ ι') → j ∈ t → K :=
      Sum.rec (fun i _ => z (.inl i)) (fun i hi => z (.inr ⟨i, hi⟩))
    obtain ⟨D, hD⟩ := hk (fun i => z' i i.prop)
    refine ⟨D, ?_⟩
    funext j
    rcases j with i | ⟨i, hi⟩
    · exact congrFun hD ⟨.inl i, ht ⟨i, rfl⟩⟩
    · exact congrFun hD ⟨.inr i, hi⟩

/-! ## Finiteness over a perfect base -/

open Algebra.EssFiniteType

theorem evals_finset_injective (R : Type*) [CommRing R] [Algebra R A]
    [Algebra.EssFiniteType R A] (p : ℕ) [PerfectRing R p] [CharP R p] (φ : A →+* B) :
    Injective (evals φ (fun i : finset R A => i.1)) := by
  intro D E h
  let := (D.dual.comp (algebraMap R A)).toAlgebra
  let d : A →ₐ[R] DualNumber B := ⟨D.dual, fun _ => rfl⟩
  have he (r) : E.dual (algebraMap R A r) = algebraMap R (DualNumber B) r :=
    TrivSqZeroExt.ext rfl ((E.algebraMap_eq_zero_of_perfect p r).trans (D.algebraMap_eq_zero_of_perfect p r).symm)
  let e : A →ₐ[R] DualNumber B := ⟨E.dual, he⟩
  have de : d = e := Algebra.EssFiniteType.algHom_ext _ d e fun a ha =>
    TrivSqZeroExt.ext rfl (congrFun h ⟨a, ha⟩)
  exact dual_injective (congrArg AlgHom.toRingHom de)

theorem finite_of_essFiniteType (R : Type*) [CommRing R] [Algebra R A] [Algebra.EssFiniteType R A]
    (p : ℕ) [PerfectRing R p] [CharP R p] : Module.Finite K (AbsoluteDerivation f) :=
  Module.Finite.of_injective _ (evals_finset_injective R p f)

end OAI.RingTheory.AbsoluteDerivation
end
-- <<< OAI.RingTheory.AbsoluteDerivation.Evaluation


-- >>> OAI.RingTheory.AbsoluteDerivation.Relative
section
/-!
# Relative derivations and polynomial extensions

An absolute derivation vanishing on the base ring gives a relative
derivation. Over the integers this correspondence is a linear equivalence.
On a polynomial ring we prescribe a derivation on coefficients and values
on the variables, obtaining coefficientwise and part derivatives.
-/

section

noncomputable section

namespace OAI.RingTheory.AbsoluteDerivation

section

variable {A R S : Type*} [CommSemiring A] [CommRing R] [CommRing S] [Algebra R S]
  [Algebra A R]

/-- A relative derivation as an absolute derivation. -/
def ofDerivation [Module A S] (d : Derivation A R S) : AbsoluteDerivation (algebraMap R S) where
  toFun := d
  map_add' := map_add d
  leibniz' x y := by rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, mul_comm (d x)]

@[simp] theorem ofDerivation_apply [Module A S] (d : Derivation A R S) (x : R) :
    (ofDerivation d) x = d x :=
  rfl

section

/-- An absolute derivation killing a base ring as a relative derivation. -/
def relative [Algebra A S] [IsScalarTower A R S] (D : AbsoluteDerivation (algebraMap R S))
    (h : ∀ x, D (algebraMap A R x) = 0) :
    Derivation A R S where
  toFun := D
  map_add' := map_add D
  map_smul' a x := by
    change D (a • x) = a • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, h, zero_mul, add_zero,
      ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' x y := by
    change D (x * y) = x • D y + y • D x
    rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, mul_comm (D x)]

@[simp] theorem relative_apply [Algebra A S] [IsScalarTower A R S]
    (D : AbsoluteDerivation (algebraMap R S)) (h : ∀ x, D (algebraMap A R x) = 0) (y : R) :
    D.relative h y = D y :=
  rfl

/-- An absolute derivation as a `Derivation ℤ`. -/
abbrev asDerivation (D : AbsoluteDerivation (algebraMap R S)) : Derivation ℤ R S :=
  D.relative fun x => by rw [eq_intCast, D.map_intCast_eq_zero]

@[simp] theorem asDerivation_apply (D : AbsoluteDerivation (algebraMap R S)) (y : R) :
    D.asDerivation y = D y :=
  rfl

/-- Linear equivalence between the two notions over the integers. -/
def derivationEquiv : AbsoluteDerivation (algebraMap R S) ≃ₗ[S] Derivation ℤ R S where
  toFun := asDerivation
  invFun := ofDerivation
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

end

/-! ## Absolute derivations on polynomials -/

section

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

section Lift

variable {f : MvPolynomial σ R →+* S}

theorem ext_mvPolynomial {D E : AbsoluteDerivation f} (hC : ∀ x, D (C x) = E (C x))
    (hX : ∀ i, D (X i) = E (X i)) : D = E := by
  apply AbsoluteDerivation.ext; intro p
  induction p using MvPolynomial.induction_on with
  | C => apply hC
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [leibniz, leibniz, hp, hX]

variable (f) (D : AbsoluteDerivation (f.comp C)) (v : σ → S)

/-- Derivation of polynomials along a given ring map. -/
def polynomialLift : AbsoluteDerivation f :=
  ofDual (eval₂Hom D.dual fun i => TrivSqZeroExt.inl (f (X i)) + TrivSqZeroExt.inr (v i)) (by
    intro p
    induction p using MvPolynomial.induction_on with
    | C => simp
    | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.fst_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]; simp)

@[simp] theorem polynomialLift_C (x : R) : polynomialLift f D v (C x) = D x := by
  simp [polynomialLift]

@[simp] theorem polynomialLift_X (i : σ) : polynomialLift f D v (X i) = v i := by
  simp [polynomialLift]

end Lift

section Coeff

variable (D : AbsoluteDerivation (.id R))

/-- Apply a derivation coefficientwise. -/
def polynomialCoeff (σ : Type*) : AbsoluteDerivation (.id (MvPolynomial σ R)) :=
  polynomialLift _ (postcomp C (.id R) D) 0

@[simp] theorem polynomialCoeff_C (x : R) : D.polynomialCoeff σ (C x) = C (D x) :=
  polynomialLift_C ..

@[simp] theorem polynomialCoeff_X (i : σ) : D.polynomialCoeff σ (X i) = 0 :=
  polynomialLift_X ..

@[simp] theorem coeff_polynomialCoeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) :
    (D.polynomialCoeff σ p).coeff m = D (p.coeff m) := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C => rw [polynomialCoeff_C, coeff_C, coeff_C]; split <;> simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq]
  | mul_X p i hp =>
    rw [leibniz, polynomialCoeff_X, mul_zero, zero_add, RingHom.id_apply, coeff_mul_X', coeff_mul_X']
    split
    · exact hp _
    · rw [map_zero]

end Coeff

/-- A polynomial-variable part derivative (definitionally `MvPolynomial.pderiv`). -/
def polynomialPartial (i : σ) : AbsoluteDerivation (.id (MvPolynomial σ R)) where
  toFun := pderiv i
  map_add' := map_add _
  leibniz' p q := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm q]
    rfl

theorem polynomialPartial_apply (i : σ) (p : MvPolynomial σ R) :
    polynomialPartial i p = pderiv i p :=
  rfl

@[simp] theorem polynomialPartial_C (i : σ) (x : R) : polynomialPartial i (C x) = 0 :=
  pderiv_C

@[simp] theorem polynomialPartial_X [DecidableEq σ] (i j : σ) :
    polynomialPartial i (X j : MvPolynomial σ R) = if i = j then 1 else 0 := by
  rw [polynomialPartial_apply, pderiv_X, Pi.single_apply]; simp only [eq_comm]

variable {ι : Type*} (D : ι → AbsoluteDerivation (.id R))

/-- The coefficient derivatives `D` together with all the polynomial-variable derivatives. -/
def polynomialPartials (σ : Type*) : ι ⊕ σ → AbsoluteDerivation (.id (MvPolynomial σ R)) :=
  Sum.elim (fun i => (D i).polynomialCoeff σ) polynomialPartial

@[simp] theorem polynomialPartials_inl (i : ι) : polynomialPartials D σ (.inl i) = (D i).polynomialCoeff σ := rfl

@[simp] theorem polynomialPartials_inr (j : σ) : polynomialPartials D σ (.inr j) = polynomialPartial j := rfl

end

end OAI.RingTheory.AbsoluteDerivation
end
-- <<< OAI.RingTheory.AbsoluteDerivation.Relative

