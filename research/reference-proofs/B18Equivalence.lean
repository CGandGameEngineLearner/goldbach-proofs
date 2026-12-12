import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel

/-
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
Includes the modules labelled below, Schanuel/Ax/Residue, Schanuel/Ax/Tangents,
Schanuel/Discrepancy and Schanuel/Reduction.
The field and Laurent series lemmas use the Goldbach B11 and B12 ports.
Changes for v4.36.0 include selecting only necessary prerequisites, a direct
rank contradiction under Schanuel, the finite-to-global step and both directions
for the exact B18 and B19 statements. Neither statement is assumed as a fact.

Check this file as a standalone reference proof. The adapted field and
series lemmas share declaration names with other ports. The entry point
is GoldbachExpDiscrepancy.b18_iff_b19 at the end of the file.
-/

-- OAI.NumberTheory.Transcendence.Fields.Core
section

section
noncomputable section

universe u v w

open Set Function Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

open IntermediateField

namespace IntermediateField

def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F

section

variable (K s)

theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]

theorem le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left

theorem subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s

@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]

@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]

@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]

theorem map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]

end

theorem adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]

theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩

theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]

section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h

theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)

theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)

theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]

theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff

end

end IntermediateField

theorem AlgebraicIndependent.mono_base {I : Type*} {a : I → E} (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (IntermediateField.inclusion hKL).toRingHom (fun _ => rfl) h

namespace IntermediateField

def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E

end IntermediateField

theorem IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))

namespace IntermediateField

theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩

@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)

theorem acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩

theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)

theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h

theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2

theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]

instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this

theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv

theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))

theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA

theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl

theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩

theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]

theorem mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]

end

section

variable {ι : Type*} {a : ι → E}

theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)

theorem mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))

end

open AlgebraicIndependent

def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))

variable {I : Type u} {a : I → E}

theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure

theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    Cardinal.mk I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)

theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg

theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)

theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]

theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h

theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))

@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)

@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)

theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl

theorem relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]

theorem relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)

@[simp] theorem acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)

theorem relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl

@[simp] theorem relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl

theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))

theorem relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 800000 in
private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl

theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')

theorem relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this

theorem relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))

theorem relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))

theorem le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]

theorem exists_ai_of_le_cRk (h : Cardinal.mk I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩

theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ Cardinal.mk I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le

theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = Cardinal.mk I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))

theorem ai_of_le_trdeg [Finite I] (h : Cardinal.mk I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb

theorem le_relDegree_iff :
    Cardinal.mk I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩

theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ Cardinal.mk I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..

theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = Cardinal.mk I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h

theorem ai_of_le_relDegree [Finite I] (h : Cardinal.mk I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h

theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : Cardinal.mk I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩

theorem relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ Cardinal.mk I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)

theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = Cardinal.mk I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)

theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure

theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s

theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = Cardinal.mk I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩

theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs

theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)

end IntermediateField

variable {I : Type u} {a : I → E}

theorem AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)

theorem AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)

theorem AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩

end
end
end

-- OAI.NumberTheory.Transcendence.Fields.Automorphism
section

section
noncomputable section

open Function Set IntermediateField Cardinal

universe u v

namespace OAI.NumberTheory.Transcendence.Fields

variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}

theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..

theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)

theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩

theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩

theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩

private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm

variable [IsAlgClosed E]

theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩

theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl

theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)

theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩

theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩

variable (F)

theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y

variable {F}

theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩

theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)

end OAI.NumberTheory.Transcendence.Fields

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.FieldDerivation
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

section

variable {F K E : Type*} [Field F] [Field K] [Field E]

def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

end

private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

variable {y : E}

theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))

open IntermediateField

variable {s : Set E} {D D' : Derivation K E E}

omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]

theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy

theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [sub_apply, sub_eq_zero, h x hx]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, ite_eq_right hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, ite_eq_left hj]

theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]

end

end OAI.NumberTheory.Transcendence.FieldDerivation

end
end

-- OAI.NumberTheory.Transcendence.Fields.Kaehler
section

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

section Dual

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}

theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

def dSpan (F : Type*) [Field F] [Algebra F E] (s : Set E) : Submodule E Ω[E⁄F] :=
  Submodule.span E (D F E '' s)

theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)

theorem dSpan_le {S : Submodule E Ω[E⁄F]} : dSpan F s ≤ S ↔ ∀ x ∈ s, D F E x ∈ S := by
  rw [dSpan, Submodule.span_le, image_subset_iff]; rfl

theorem D_mem_dSpan (hx : x ∈ s) : D F E x ∈ dSpan F s :=
  dSpan_le.mp le_rfl x hx

section

variable (F s t a)

@[simp] theorem dSpan_empty : dSpan F (∅ : Set E) = ⊥ := by simp [dSpan]
@[simp] theorem dSpan_univ : dSpan F (univ : Set E) = ⊤ := by
  simp [dSpan, span_range_derivation]

theorem dSpan_range : dSpan F (range a) = Submodule.span E (range (D F E ∘ a)) := by
  rw [dSpan, range_comp]

theorem dSpan_union : dSpan F (s ∪ t) = dSpan F s ⊔ dSpan F t := by
  simp [dSpan, image_union, Submodule.span_union]

end

theorem le_ker_lift {V : Type*} [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] {d : Derivation F E V} :
    dSpan F s ≤ LinearMap.ker d.liftKaehlerDifferential ↔ ∀ x ∈ s, d x = 0 := by
  simp only [dSpan_le, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]

variable [CharZero E]

open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩

open FieldDerivation in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))

theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]

theorem mem_dSpan_field : D F E x ∈ dSpan F (K : Set E) ↔ x ∈ K.acl := by
  rw [mem_dSpan, adjoin_self]

theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl

theorem dSpan_field_le : dSpan F (K : Set E) ≤ dSpan F (L : Set E) ↔ K ≤ L.acl := by
  rw [dSpan_le_iff, adjoin_self]; rfl

section

variable (F s K L)

@[simp] theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))

theorem dSpan_sup :
    dSpan F (↑(K ⊔ L)) = dSpan F (K : Set E) ⊔ dSpan F (L : Set E) := by
  rw [← dSpan_union, ← dSpan_adjoin F (_ ∪ _), adjoin_union, adjoin_self, adjoin_self]

theorem dSpan_adjoinSet :
    dSpan F (K.adjoinSet s : Set E) = dSpan F (K : Set E) ⊔ dSpan F s := by
  rw [adjoinSet_eq, dSpan_sup, dSpan_adjoin]

@[simp] theorem dSpan_acl : dSpan F (K.acl : Set E) = dSpan F (K : Set E) :=
  le_antisymm (dSpan_field_le.mpr le_rfl) (dSpan_mono K.le_acl)

end

theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (adjoin F s).acl = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl

theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]

def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge

@[simp] theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..

variable (F E) in
theorem rank_kaehler : Module.rank E Ω[E⁄F] = Algebra.trdeg F E := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F E
  rw [← ht.cardinalMk_eq_trdeg]
  exact Cardinal.lift_injective (kaehlerBasis ht).mk_eq_rank.symm

variable (F s) in
theorem rank_dSpan : Module.rank E (dSpan F s) = Algebra.trdeg F (adjoin F s) := by
  rw [trdeg_adjoin_eq_cRk]
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid F E).exists_isBasis s
  have he : dSpan F s = dSpan F (range ((↑) : t → E)) := by
    rw [Subtype.range_coe]
    refine le_antisymm ?_ (dSpan_mono ht.subset)
    rw [dSpan_le_iff, ← matroid_closure]
    exact ht.subset_closure
  rw [he, dSpan_range, ← ht.cardinalMk_eq_cRk]
  exact Cardinal.lift_injective (Basis.span (ai_iff_li_differential.mp
    (matroid_indep.mp ht.indep))).mk_eq_rank.symm

theorem relDegree_eq_rank (K L : IntermediateField F E) :
    K.relDegree L = Module.rank E (dSpan K (L : Set E)) :=
  (rank_dSpan ..).symm

section
omit [CharZero E]

variable (K)

abbrev dProj : Ω[E⁄F] →ₗ[E] Ω[E⁄K] := KaehlerDifferential.map F K E E

theorem dProj_D (x : E) : dProj K (D F E x) = D K E x :=
  map_D F K E E x

theorem dProj_surjective : Function.Surjective (dProj K) :=
  KaehlerDifferential.map_surjective F K E

theorem ker_dProj : LinearMap.ker (dProj K) = dSpan F (K : Set E) := by
  refine le_antisymm ?_ (dSpan_le.mpr fun x hx => ?_)
  · have h : (⊤ : Submodule K Ω[K⁄F]) ≤
        ((dSpan F (K : Set E)).restrictScalars K).comap (KaehlerDifferential.map F F K E) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      erw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (x := (x : E)) (s := (K : Set E)) x.2
    rw [dProj, ← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@h y trivial)
  rw [LinearMap.mem_ker, dProj_D]
  exact (D K E).map_algebraMap ⟨x, hx⟩

theorem map_dSpan (s : Set E) : (dSpan F s).map (dProj K) = dSpan K s := by
  rw [dSpan, dSpan, Submodule.map_span, image_image]
  simp only [dProj_D]

theorem comap_dSpan (s : Set E) :
    (dSpan K s).comap (dProj K) = dSpan F s ⊔ dSpan F (K : Set E) := by
  rw [← map_dSpan, Submodule.comap_map_eq, ker_dProj]

theorem li_dProj_iff {v : ι → Ω[E⁄F]} :
    LinearIndependent E (dProj K ∘ v) ↔ LinearIndependent E v ∧
      Disjoint (Submodule.span E (range v)) (dSpan F (K : Set E)) := by
  rw [← ker_dProj]
  exact ⟨fun h => ⟨h.of_comp _, Submodule.range_ker_disjoint h⟩,
    fun ⟨hi, hd⟩ => hi.map hd⟩

end

theorem ai_field_iff :
    AlgebraicIndependent K a ↔ AlgebraicIndependent F a ∧
      Disjoint (dSpan F (range a)) (dSpan F (K : Set E)) := by
  have he : D K E ∘ a = dProj K ∘ (D F E ∘ a) :=
    funext fun i => (dProj_D K (a i)).symm
  rw [ai_iff_li_differential, ai_iff_li_differential, he, li_dProj_iff, dSpan_range]

variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

theorem deriv_ext (ha : IsTranscendenceBasis F a)
    {d d' : Derivation F E V} (h : ∀ i, d (a i) = d' (a i)) : d = d' := by
  have he : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply (kaehlerBasis ha).ext
    simpa only [kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact Derivation.ext fun x => by
    rw [← d.liftKaehlerDifferential_comp_D x, he, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩

theorem extend_derivation {A : Type*} [Field A] [Algebra F A] [Algebra A E] [Module A V]
    [IsScalarTower F A E] [IsScalarTower F A V] [IsScalarTower A E V]
    (d : Derivation F A V) :
    ∃ d' : Derivation F E V, d'.compAlgebraMap A = d := by
  have : CharZero A := CharZero.of_module E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F A
  obtain ⟨d', h⟩ := exists_derivation (hs.1.map' (IsScalarTower.toAlgHom F A E).injective)
    (fun i => d i)
  exact ⟨d', deriv_ext hs h⟩

end OAI.NumberTheory.Transcendence.Fields

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Statement
section

section

namespace OAI.NumberTheory.Transcendence.Schanuel

def Conjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Counterexample
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {ι K : Type} [Field K] [CharZero K]

def disc (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D i := D (z i) - D (y i) / y i
  map_add' D E := by
    funext i
    rw [Pi.add_apply, add_apply, add_apply, add_div, add_sub_add_comm]
  map_smul' c D := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, smul_sub,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

lemma disc_apply (y z : ι → K) (D : Derivation ℚ K K) (i : ι) :
    disc y z D i = D (z i) - D (y i) / y i := rfl

structure Counterexample [Fintype ι] (y z : Option ι → K) (j : K →+* ℂ) : Prop where
  tau : j (z none) = 2 * Real.pi * Complex.I
  exp : ∀ i, Complex.exp (j (z i)) = j (y i)
  li : LinearIndependent ℚ z
  mov : ∃ i, Transcendental ℚ (j (y i))
  generated : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤
  trdeg : Algebra.trdeg ℚ K = (Fintype.card ι : Cardinal)
  finite_der : Module.Finite K (Derivation ℚ K K)
  finrank_der : Module.finrank K (Derivation ℚ K K) = Fintype.card ι
  disc_injective : Function.Injective (disc y z)

  ax {F : Type} [Field F] [CharZero F] (f : K →+* F)
      (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
      (hc : ∀ k i, D (v k i) = 0)
      (hd : disc (f ∘ y) (f ∘ z) D ∈ Submodule.span F (Set.range v))
      (hm : ∃ i, D (f (y i)) ≠ 0) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ Submodule.span F (Set.range v) = ⊤

def NoCounterexample : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K), Counterexample y z K.val.toRingHom → False

variable [Fintype ι] {y z : Option ι → K} {j : K →+* ℂ}

lemma Counterexample.y_ne (h : Counterexample y z j) (i) : y i ≠ 0 := by
  apply (map_ne_zero j).mp
  rw [← h.exp]
  exact Complex.exp_ne_zero _

lemma Counterexample.y_none (h : Counterexample y z j) : y none = 1 :=
  j.injective (by rw [map_one, ← h.exp, h.tau, Complex.exp_two_pi_mul_I])

lemma Counterexample.z_ne (h : Counterexample y z j) (i) : z i ≠ 0 :=
  h.li.ne_zero i

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
section

section
noncomputable section

namespace LaurentSeries
scoped instance (priority := 1200) constantAlgebra {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] :
    Algebra R (HahnSeries ℤ S) := HahnSeries.instAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm

scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]

scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩

scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective

scoped instance [CharZero R] : CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))

scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _

end Algebra

def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop

variable {x y : R⸨X⸩} {m n : ℤ}

lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]

lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) :
    x.coeff i = 0 := hasOrder_iff.mp hx i h

lemma HasOrder.le (hx : HasOrder x n) {i : ℤ} (hi : x.coeff i ≠ 0) :
    n ≤ i := le_of_not_gt fun h => hi (hx.coeff_eq_zero h)

lemma HasOrder.mono (hx : HasOrder x n) (h : m ≤ n) :
    HasOrder x m := (WithTop.coe_le_coe.mpr h).trans hx

lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) :
    HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

lemma hasOrder_order (x : R⸨X⸩) : HasOrder x x.order :=
  hasOrder_iff.mpr fun _ => coeff_eq_zero_of_lt_order

lemma exists_forall_hasOrder {ι : Type*} [Finite ι] (f : ι → R⸨X⸩) :
    ∃ n, ∀ i, HasOrder (f i) n := by
  obtain ⟨n, h⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  exact ⟨n, fun i => (hasOrder_order _).mono (h (Set.mem_range_self i))⟩

lemma eq_zero_of_forall_hasOrder (h : ∀ n, HasOrder x n) : x = 0 := by
  ext i; exact (h (i+1)).coeff_eq_zero (by omega)

@[simp]
lemma hasOrder_zero (n : ℤ) : HasOrder (0 : R⸨X⸩) n := by
  simp [HasOrder]

lemma hasOrder_single (n : ℤ) (r : R) : HasOrder (single n r) n :=
  orderTop_single_le

lemma hasOrder_C (r : R) : HasOrder (C r) 0 :=
  hasOrder_single 0 r

lemma hasOrder_one : HasOrder (1 : R⸨X⸩) 0 :=
  hasOrder_C 1

lemma HasOrder.add (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x+y) n :=
  le_trans (le_min hx hy) min_orderTop_le_orderTop_add

lemma HasOrder.neg (hx : HasOrder x n) : HasOrder (-x) n := by
  rwa [HasOrder, orderTop_neg]

lemma HasOrder.sub (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x-y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma HasOrder.mul (hx : HasOrder x m) (hy : HasOrder y n) :
    HasOrder (x*y) (m+n) := by
  rw [HasOrder, WithTop.coe_add]
  exact (add_le_add hx hy).trans orderTop_add_le_mul

lemma HasOrder.pow (hx : HasOrder x n) (k : ℕ) :
    HasOrder (x ^ k) (k * n) := by
  induction k with
  | zero => simpa using (hasOrder_one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma HasOrder.smul {α : Type*} [SMulZeroClass α R]
    (hx : HasOrder x n) (r : α) : HasOrder (r • x) n :=
  le_trans hx (orderTop_le_orderTop_smul ..)

lemma hasOrder_sum {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩}
    (h : ∀ i ∈ s, HasOrder (f i) n) : HasOrder (∑ i ∈ s, f i) n :=
  Finset.sum_induction f (HasOrder · n) (fun _ _ hx hy => hx.add hy) (hasOrder_zero _) h

lemma hasOrder_prod {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} {g : ι → ℤ}
    (h : ∀ i ∈ s, HasOrder (f i) (g i)) :
    HasOrder (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasOrder_one (R := R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

lemma HasOrder.coeff_mul (hx : HasOrder x m) (hy : HasOrder y n) (i : ℤ) :
    (x*y).coeff i = ∑ j ∈ Finset.Icc m (i-n), x.coeff j * y.coeff (i-j) := by
  let e : ℤ ↪ (ℤ × ℤ) := ⟨fun j => (j,i-j), fun _ _ h => congrArg Prod.fst h⟩
  rw [HahnSeries.coeff_mul, Finset.sum_subset (s₂ := (Finset.Icc m (i-n)).map e), Finset.sum_map]
  · rfl
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk,he⟩ := Finset.mem_antidiagonal.mp h
    have hk' := hy.le hk
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨hx.le hj, by omega⟩,
      Prod.ext rfl (show i-j = k by omega)⟩
  · intro p hp h
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hp
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, add_sub_cancel ..⟩)

lemma HasOrder.coeff_mul_add (hx : HasOrder x m) (hy : HasOrder y n) :
    (x*y).coeff (m+n) = x.coeff m * y.coeff n := by
  simp [hx.coeff_mul hy]

@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, ite_eq_left hi]

def regularPart (x : R⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n => x.coeff n

@[simp]
lemma coeff_regularPart (x : R⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (regularPart x) = x.coeff n :=
  PowerSeries.coeff_mk ..

@[simp]
lemma constantCoeff_regularPart (x : R⸨X⸩) :
    PowerSeries.constantCoeff (regularPart x) = x.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularPart, Nat.cast_zero]

@[simp]
lemma regularPart_coe (f : R⟦X⟧) : regularPart (f : R⸨X⸩) = f := by
  ext i; rw [coeff_regularPart, coeff_coe_powerSeries]

lemma HasOrder.coe_regularPart (hx : HasOrder x 0) :
    (regularPart x : R⸨X⸩) = x := by
  ext i; rw [PowerSeries.coeff_coe]; split
  · exact (hx.coeff_eq_zero ‹_›).symm
  · rw [coeff_regularPart, Int.natAbs_of_nonneg (by omega)]

lemma hasOrder_zero_iff :
    HasOrder x 0 ↔ ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  ⟨fun h => ⟨_, h.coe_regularPart⟩, by rintro ⟨f,rfl⟩; exact hasOrder_coe _⟩

lemma HasOrder.exists_coe_eq (hx : HasOrder x 0) :
    ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  hasOrder_zero_iff.mp hx

lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)

lemma HasOrder.exists_single_mul_eq (hx : HasOrder x m) :
    ∃ f : R⟦X⟧, single m 1 * (f : R⸨X⸩) = x := by
  obtain ⟨f,h⟩ := (((hasOrder_single (-m) 1).mul hx).mono (m := 0) (by omega)).exists_coe_eq
  exact ⟨f, by rw [h, ← mul_assoc]; simp⟩

lemma isUnit_single_one (m : ℤ) : IsUnit (single m (1:R)) :=
  IsUnit.of_mul_eq_one (single (-m) 1) (by simp)

lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) :
    IsUnit x := by
  obtain ⟨f,rfl⟩ := hx.exists_single_mul_eq
  rw [coeff_single_mul, one_mul, sub_self, ← Nat.cast_zero, coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff] at hu
  exact (isUnit_single_one m).mul ((PowerSeries.isUnit_iff_constantCoeff.mpr hu).map _)

def mkOfBound (a : ℤ → R) (n : ℤ) (h : ∀ i < n, a i = 0) : R⸨X⸩ :=
  ofSuppBddBelow a ⟨n, fun _ hi => le_of_not_gt fun h' => hi (h _ h')⟩

@[simp]
lemma coeff_mkOfBound (a : ℤ → R) (n : ℤ) (h) (i : ℤ) :
    (mkOfBound a n h).coeff i = a i := rfl

lemma hasOrder_mkOfBound (a : ℤ → R) (n : ℤ) (h) :
    HasOrder (mkOfBound a n h) n := hasOrder_iff.mpr h

variable (f : R →+* S)

private lemma hasOrder_map (hx : HasOrder x m) : HasOrder (x.map f) m :=
  hasOrder_iff.mpr fun i hi =>
    show f (x.coeff i) = 0 by rw [hx.coeff_eq_zero hi, map_zero]

def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    change f ((x*y).coeff i) = _
    rw [hx.coeff_mul hy, map_sum, (hasOrder_map f hx).coeff_mul (hasOrder_map f hy)]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _

@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl

@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp

lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..

lemma mapHom_algebraMap (r : R) :
    mapHom f (algebraMap R R⸨X⸩ r) = algebraMap S S⸨X⸩ (f r) :=
  mapHom_C ..

lemma mapHom_coe (g : R⟦X⟧) :
    mapHom f (g : R⸨X⸩) = PowerSeries.map f g := by
  ext; rw [coeff_mapHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split
  · exact map_zero _
  · exact (PowerSeries.coeff_map ..).symm

lemma mapHom_comp (g : S →+* T) (x : R⸨X⸩) :
    mapHom (g.comp f) x = mapHom g (mapHom f x) := rfl

@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl

lemma HasOrder.mapHom (hx : HasOrder x n) : HasOrder (mapHom f x) n :=
  hasOrder_map f hx

variable {f}

lemma mapHom_injective (hf : Function.Injective f) :
    Function.Injective (mapHom f) := by
  intro x y h; ext
  apply hf
  rw [← coeff_mapHom, ← coeff_mapHom, h]

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

lemma HasOrder.exists_mapHom {y : S⸨X⸩} (hy : HasOrder y n)
    (h : ∀ i, y.coeff i ∈ Set.range f) :
    ∃ x, HasOrder x n ∧ LaurentSeries.mapHom f x = y := by
  choose a ha using h
  refine ⟨mkOfBound (fun i => if i < n then 0 else a i) n (fun _ h => ite_eq_left h),
    hasOrder_mkOfBound .., ?_⟩
  ext i
  rw [coeff_mapHom, coeff_mkOfBound]; split
  · rw [map_zero, hy.coeff_eq_zero ‹_›]
  · exact ha i

lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    obtain ⟨x, -, hx⟩ := (hasOrder_order y).exists_mapHom h
    exact ⟨x,hx⟩

lemma mapHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) :=
  fun _ => mem_range_mapHom.mpr fun _ => hf _

def mapAlgHom [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) :
    R⸨X⸩ →ₐ[T] S⸨X⸩ where
  __ := mapHom φ.toRingHom
  commutes' r := (mapHom_C _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))

@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (x : R⸨X⸩) :
    mapAlgHom φ x = mapHom φ.toRingHom x := rfl

def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ))
    (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))

variable (e d : ℕ+)

@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff ((e : ℤ) * i) = x.coeff i := by
  unfold expand; exact embDomain_coeff

lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,h⟩
  exact hi ⟨j,h.symm⟩

lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›

@[simp]
lemma expand_single (i : ℤ) (r : R) :
    expand e (single i r) = single ((e : ℤ)*i) r :=
  embDomain_single

lemma expand_C (r : R) : expand e (C r) = C r :=
  (expand e).commutes r

lemma expand_injective : Function.Injective (expand (R := R) e) :=
  embDomain_injective

lemma orderTop_expand (x : R⸨X⸩) :
    (expand e x).orderTop = WithTop.map ((e : ℤ) * ·) x.orderTop :=
  orderTop_embDomain

lemma order_expand (x : R⸨X⸩) :
    (expand e x).order = (e : ℤ) * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hx', orderTop_expand, ← order_eq_orderTop_of_ne_zero hx,
      WithTop.map_coe]

lemma hasOrder_expand_iff :
    HasOrder (expand e x) ((e : ℤ)*n) ↔ HasOrder x n := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  rw [hasOrder_iff_of_ne_zero hx', hasOrder_iff_of_ne_zero hx, order_expand,
    mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ))]

lemma HasOrder.expand (hx : HasOrder x n) :
    HasOrder (expand e x) ((e : ℤ)*n) :=
  (hasOrder_expand_iff _).mpr hx

@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]

lemma expand_mul (x : R⸨X⸩) : expand (e*d) x = expand e (expand d x) := by
  have h : ((e*d:ℕ+) : ℤ) = (e:ℤ)*(d:ℤ) := by simp
  ext i
  by_cases hi : ((e*d:ℕ+) : ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_expand_mul, h, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ hi]
  by_cases hi' : (e:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi'
    rw [coeff_expand_mul, coeff_expand_of_not_dvd]
    rw [h] at hi
    exact fun hj => hi (mul_dvd_mul_left _ hj)
  · rw [coeff_expand_of_not_dvd _ _ hi']

lemma mapHom_expand (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (expand e x) = expand e (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_expand, coeff_expand]
  split <;> simp

lemma expand_coe (g : R⟦X⟧) :
    expand e (g : R⸨X⸩) = PowerSeries.expand e e.pos.ne' g := by
  ext i
  by_cases hi : i < 0
  · rw [PowerSeries.coeff_coe, ite_eq_left hi]
    exact ((hasOrder_coe g).expand e).coeff_eq_zero (by simpa)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coeff_expand, ← Int.natCast_ediv, coeff_coe_powerSeries, coeff_coe_powerSeries,
      PowerSeries.coeff_expand]
  simp only [Int.natCast_dvd_natCast]

def contract (e : ℕ+) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => x.coeff ((e : ℤ)*i)) (min 0 x.order) (by
    intro i hi
    obtain ⟨hi0,hix⟩ := lt_min_iff.mp hi
    apply coeff_eq_zero_of_lt_order
    have he : 1 ≤ (e : ℤ) := by have := e.pos; omega
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)

@[simp]
lemma coeff_contract (x : R⸨X⸩) (i : ℤ) :
    (contract e x).coeff i = x.coeff ((e : ℤ)*i) := rfl

@[simp]
lemma contract_expand (x : R⸨X⸩) : contract e (expand e x) = x := by
  ext; rw [coeff_contract, coeff_expand_mul]

lemma mem_range_expand :
    x ∈ Set.range (expand e) ↔ ∀ i, ¬ (e : ℤ) ∣ i → x.coeff i = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact coeff_expand_of_not_dvd e x
  · intro h
    refine ⟨contract e x, ?_⟩
    ext i; rw [coeff_expand]
    split
    · rw [coeff_contract, Int.mul_ediv_cancel' ‹_›]
    · exact (h i ‹_›).symm

namespace RescaleAux

def aux (u : Rˣ) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => ↑(u ^ i) * x.coeff i) x.order
    (fun _ h => by rw [coeff_eq_zero_of_lt_order h, mul_zero])

lemma coeff_aux (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (aux u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

lemma hasOrder_aux (u : Rˣ) (hx : HasOrder x n) :
    HasOrder (aux u x) n :=
  hasOrder_iff.mpr fun _ h => by rw [coeff_aux, hx.coeff_eq_zero h, mul_zero]

lemma aux_C (u : Rˣ) (r : R) : aux u (C r) = C r := by
  ext i; rw [coeff_aux, C_apply, coeff_single]
  split <;> simp [*]

end RescaleAux

open RescaleAux in

def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := aux u
  map_zero' := by ext; rw [coeff_aux, coeff_zero, mul_zero]
  map_one' := aux_C u 1
  map_add' _ _ := by ext; simp only [coeff_add, coeff_aux, mul_add]
  commutes' := aux_C u
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    rw [coeff_aux, hx.coeff_mul hy, (hasOrder_aux u hx).coeff_mul (hasOrder_aux u hy),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_aux, coeff_aux, mul_mul_mul_comm _ (x.coeff j), ← Units.val_mul,
      ← zpow_add, add_sub_cancel]

variable (u v : Rˣ)

@[simp]
lemma coeff_rescale (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl

@[simp]
lemma rescale_single (i : ℤ) (r : R) :
    rescale u (single i r) = single i (↑(u ^ i) * r) := by
  ext; rw [coeff_rescale, coeff_single, coeff_single]
  split <;> simp [*]

lemma rescale_C (r : R) : rescale u (C r) = C r :=
  (rescale u).commutes r

@[simp]
lemma hasOrder_rescale_iff : HasOrder (rescale u x) n ↔ HasOrder x n := by
  simp only [hasOrder_iff, coeff_rescale, Units.mul_right_eq_zero]

lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx

@[simp]
lemma rescale_one (x : R⸨X⸩) : rescale 1 x = x := by
  ext; simp

lemma rescale_mul (x : R⸨X⸩) :
    rescale (u*v) x = rescale u (rescale v x) := by
  ext; simp [mul_zpow, mul_assoc]

def rescaleEquiv (u : Rˣ) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := rescale u
  invFun := rescale u⁻¹
  left_inv x := by change rescale u⁻¹ (rescale u x) = x; simp [← rescale_mul]
  right_inv x := by change rescale u (rescale u⁻¹ x) = x; simp [← rescale_mul]

@[simp]
lemma rescaleEquiv_apply (x : R⸨X⸩) :
    rescaleEquiv u x = rescale u x := rfl

@[simp]
lemma rescaleEquiv_symm : (rescaleEquiv u).symm = rescaleEquiv u⁻¹ :=
  AlgEquiv.ext fun _ => rfl

lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective

lemma rescale_coe (g : R⟦X⟧) :
    rescale u (g : R⸨X⸩) = PowerSeries.rescale (u : R) g := by
  ext i
  rw [coeff_rescale, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · rw [mul_zero]
  · rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        Int.natAbs_of_nonneg (by omega)]

lemma rescale_expand (x : R⸨X⸩) :
    rescale u (expand e x) = expand e (rescale (u ^ (e : ℕ)) x) := by
  ext i
  rw [coeff_rescale, coeff_expand, coeff_expand]
  split
  · rw [coeff_rescale, ← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' ‹_›]
  · rw [mul_zero]

lemma mapHom_rescale (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (rescale u x) = rescale (Units.map (f : R →* S) u) (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_rescale, map_mul, coeff_rescale, ← map_zpow]
  rfl

end LaurentSeries

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
open PowerSeries Function
open scoped LaurentSeries

private lemma mulAux {S : Type*} [CommRing S] (a x b y s : S) :
    (a+s*x)*(b+s*y) = a*b + s*(a*y + x*(b+s*y)) := by ring

theorem exists_expansion {k R : Type*} [CommRing k] [CommRing R] (i : k →+* R)
    (r : R →+* k) (hri : ∀ a, r (i a) = a)
    {t : R} (ht : IsLeftRegular t) (hr : ∀ x, r x = 0 ↔ t ∣ x) :
    ∃ f : R →+* k⟦X⟧, (∀ a, f (i a) = C a) ∧ (∀ x, constantCoeff (f x) = r x) ∧ f t = X := by
  have h (x : R) : ∃ y, x = i (r x) + t * y := by
    obtain ⟨y, hy⟩ := (hr (x - i (r x))).mp (by rw [map_sub, hri, sub_self])
    exact ⟨y, by rw [← hy, add_sub_cancel]⟩
  have decomp (x : R) : ∃ a y, x = i a + t * y := ⟨r x, h x⟩
  choose D hD using h
  let f (x : R) := mk fun n => r (D^[n] x)
  have cc (x : R) : constantCoeff (f x) = r x :=
    by rw [← coeff_zero_eq_constantCoeff, coeff_mk, iterate_zero_apply]
  have step (a : k) (x : R) : f (i a + t * x) = C a + X * f x := by
    have rt : r (i a + t * x) = a :=
      by rw [map_add, hri, (hr _).mpr (dvd_mul_right t x), add_zero]
    have d : x = D (i a + t * x) := by
      have := hD (i a + t * x)
      rw [rt] at this
      exact ht (add_left_cancel this)
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff, cc, rt]
    · rw [coeff_mk, iterate_succ_apply, ← d, map_add, coeff_succ_X_mul, coeff_mk, coeff_C,
          ite_eq_right (Nat.succ_ne_zero n), zero_add]
  have add (x y : R) : f (x+y) = f x + f y := by
    ext n; rw [map_add]
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, cc, cc, cc, map_add]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [add_add_add_comm, ← map_add, ← mul_add, step, step, step]
      simpa only [map_add, coeff_succ_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_add]
        using ih x y
  have zero : f 0 = 0 := by simpa using add 0 0
  have const (a : k) : f (i a) = C a := by simpa [zero] using step a 0
  have one : f 1 = 1 := by simpa using const 1
  have mul (x y : R) : f (x*y) = f x * f y := by
    ext n
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, map_mul, cc, cc, cc, map_mul]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [step, step, mulAux, mulAux (C a), ← map_mul, step, map_mul]
      rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, add, map_add, map_add,
          ih, ih, const, step]
  refine ⟨{ toFun := f, map_zero' := zero, map_one' := one, map_add' := add,
            map_mul' := mul }, const, cc, ?_⟩
  change f t = X
  simpa [one] using step 0 1

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_root_unit {u : K⟦X⟧} (hu : IsUnit u) {n : ℕ} (hn : 0 < n) :
    ∃ v, IsUnit v ∧ v ^ n = u := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have ha' : a ≠ 0 := by
    rintro rfl
    exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, ha])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [ha', hn.ne'])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  exact ⟨v, by rw [isUnit_iff_constantCoeff, h']; exact ha'.isUnit,
    by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩

open IsDiscreteValuationRing IsLocalRing in

theorem exists_expansion_dvr {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (i : K →+* D) (r : D →+* K) (hri : ∀ a, r (i a) = a)
    {x : D} (hx0 : x ≠ 0) (hx : r x = 0) :
    ∃ (e : ℕ+) (g : D →+* K⟦X⟧), Injective g ∧ (∀ a, g (i a) = C a) ∧ g x = X ^ (e : ℕ) := by
  have hk := ker_eq_maximalIdeal r (fun a => ⟨_, hri a⟩)
  obtain ⟨t, ht⟩ := exists_irreducible D
  obtain ⟨f, hf, -, hft⟩ := exists_expansion i r hri (t := t)
    (mul_right_injective₀ ht.ne_zero)
    (fun _ => by rw [← RingHom.mem_ker, hk, ht.maximalIdeal_eq, Ideal.mem_span_singleton])
  obtain ⟨e, u, he⟩ := eq_unit_mul_pow_irreducible hx0 ht
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl; rw [he, pow_zero, mul_one] at hx
    exact (u.isUnit.map r).ne_zero hx)
  obtain ⟨v, hv, hve⟩ := exists_root_unit (u.isUnit.map f) he0

  obtain ⟨g, hg, -, hgX⟩ := exists_expansion C constantCoeff constantCoeff_C (t := v * X)
    (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
    (fun _ => by rw [← Ideal.mem_span_singleton, Ideal.span_singleton_mul_left_unit hv,
      Ideal.mem_span_singleton, X_dvd_iff])
  have h : g.comp f x = X ^ e := by
    rw [he, RingHom.comp_apply, map_mul f, map_pow, hft, ← hve, ← mul_pow, map_pow, hgX]
  refine ⟨⟨e, he0⟩, g.comp f, ?_, fun a => by rw [RingHom.comp_apply, hf, hg], h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hkm := eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
  rw [← RingHom.mem_ker, hk, ← hkm, RingHom.mem_ker, h] at hx
  exact pow_ne_zero e X_ne_zero hx

omit [CharZero K] in

theorem extends_point {R : Type*} [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (h : Injective (algebraMap R B)) (f : R →+* K) :
    ∃ g : B →+* K, ∀ x, g (algebraMap R B x) = f x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
    change RingHom.ker _ ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (R ⧸ P) K := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g : (B ⧸ Q) →ₐ[R ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun x => g.commutes (Ideal.Quotient.mk P x)⟩

theorem series_ext {R S : Type*} [CommRing R] [CommRing S] (f g : R⟦X⟧ →+* S⟦X⟧)
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) (hg : X ∣ g X)
    (x : R⟦X⟧) : f x = g x := by
  have h (n : ℕ) : X ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      let a := constantCoeff x
      obtain ⟨y, hy⟩ : X ∣ x - C a := X_dvd_iff.mpr (by simp [a])
      rw [pow_succ', sub_eq_iff_eq_add.mp hy, map_add, map_add, hC, add_sub_add_right_eq_sub,
          map_mul, map_mul, hX, ← mul_sub]
      exact mul_dvd_mul hg (ih y)
  ext n
  have := X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

theorem exists_expansion_integral (B : Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi : Injective (algebraMap K⟦X⟧ B)) :
    ∃ (e : ℕ+) (f : B →+* K⟦X⟧), Injective f ∧
      ∀ x, f (algebraMap K⟦X⟧ B x) = expand e e.pos.ne' x := by
  let i := algebraMap K⟦X⟧ B
  obtain ⟨r, hr⟩ := extends_point B hi constantCoeff
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime _
  have hx0 : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hx : r (i X) = 0 := (hr X).trans constantCoeff_X
  have hp : P ≠ ⊥ := by
    intro h
    have : i X ∈ P := hx
    rw [h] at this; exact hx0 this
  let D := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  let j := algebraMap B D
  have hj : Injective j := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  let s : D →+* K := IsLocalization.lift (g := r)
    (fun y : P.primeCompl => isUnit_iff_ne_zero.mpr y.2)
  have hs (y) : s (j y) = r y := IsLocalization.lift_eq _ _
  obtain ⟨e, g, hg, hC, hX⟩ := exists_expansion_dvr (j.comp (i.comp C)) s
    (fun a => (hs _).trans ((hr _).trans (constantCoeff_C a)))
    ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
  refine ⟨e, g.comp j, hg.comp hj, series_ext ((g.comp j).comp i)
    (expand e e.pos.ne').toRingHom (fun a => (hC a).trans (expand_C ..).symm)
    (hX.trans (expand_X ..).symm) ?_⟩
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X]
  exact dvd_pow_self _ e.pos.ne'

theorem exists_expand_lift (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L] :
    ∃ (e : ℕ+) (φ : L →+* K⸨X⸩), φ.comp (algebraMap K⸨X⸩ L) =
      (LaurentSeries.expand e).toRingHom := by
  let i := algebraMap K⟦X⟧ K⸨X⸩
  let j := algebraMap K⸨X⸩ L
  let : Algebra K⟦X⟧ L := (j.comp i).toAlgebra
  have : IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _ => rfl
  have hi : Injective i := IsFractionRing.injective ..
  let B := integralClosure K⟦X⟧ L
  have := IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
  have hb : Injective (algebraMap K⟦X⟧ B) :=
    fun _ _ h => hi (j.injective (congrArg (algebraMap B L) h))
  obtain ⟨e, g, hg, h⟩ := exists_expansion_integral B hb
  have hg' : Injective (i.comp g) := hi.comp hg
  refine ⟨e, IsFractionRing.lift hg', IsLocalization.ringHom_ext
    (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x => ?_)⟩
  change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x)) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, h]
  exact (LaurentSeries.expand_coe e x).symm

theorem splits (P : Polynomial K⸨X⸩) :
    ∃ e : ℕ+, (P.map (LaurentSeries.expand e).toRingHom).Splits := by
  obtain ⟨e, φ, h⟩ := exists_expand_lift K P.SplittingField
  exact ⟨e, by rw [← h, ← Polynomial.map_map]; exact (Polynomial.SplittingField.splits P).map φ⟩

open Polynomial
open scoped TensorProduct

private theorem equiv_pi {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyUnramified k B]
    {s : Set B} (hs : Algebra.adjoin k s = ⊤) {P : Polynomial k}
    (hp : P ≠ 0) (hsplit : P.Splits) (h : ∀ x ∈ s, aeval x P = 0) :
    ∃ n : ℕ, Nonempty (B ≃ₐ[k] (Fin n → k)) := by
  have := Algebra.FormallyUnramified.isReduced_of_field k B
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have surj (i : MaximalSpectrum B) : Surjective (algebraMap k (B ⧸ i.asIdeal)) := by
    let q := Ideal.Quotient.mkₐ k i.asIdeal
    have hc : Algebra.adjoin k s ≤ (⊥ : Subalgebra k (B ⧸ i.asIdeal)).comap q := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      change q x ∈ (algebraMap k _).range
      apply hsplit.mem_range_of_isRoot hp
      rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, h x hx, map_zero]
    rw [hs] at hc
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hc (Algebra.mem_top (x := x))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum B)
  let g (i : MaximalSpectrum B) :=
    (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ i.asIdeal))
      ⟨(algebraMap k _).injective, surj i⟩).symm
  exact ⟨n, ⟨((IsArtinianRing.equivPi B).restrictScalars k).trans <|
    (AlgEquiv.piCongrRight g).trans (AlgEquiv.piCongrLeft' k (fun _ => k) e)⟩⟩

theorem splits_tensor {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.FormallyUnramified R A] (f : R →+* K⸨X⸩) :
    ∃ e : ℕ+,
      letI := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
      ∃ n : ℕ, Nonempty ((K⸨X⸩ ⊗[R] A) ≃ₐ[K⸨X⸩] (Fin n → K⸨X⸩)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have : Nontrivial R := f.domain_nontrivial
  choose p hp hr using fun x : A => Algebra.IsIntegral.isIntegral (R := R) x
  let P := ∏ x ∈ s, p x
  have hm : P.Monic := monic_prod_of_monic _ _ (fun x _ => hp x)
  obtain ⟨e, he⟩ := splits (P.map f)
  refine ⟨e, ?_⟩
  let := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
  rw [map_map] at he
  change (P.map (algebraMap R K⸨X⸩)).Splits at he
  refine equiv_pi (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs)
    (hm.map _).ne_zero he ?_
  rintro _ ⟨x, hx, rfl⟩
  change aeval (Algebra.TensorProduct.includeRight (A := K⸨X⸩) (R := R) x) _ = 0
  rw [aeval_map_algebraMap, aeval_algHom_apply]
  have h : aeval x P = 0 := by
    unfold P; rw [map_prod]
    exact Finset.prod_eq_zero hx (hr x)
  rw [h, map_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.Puiseux

end
end
end

noncomputable section
namespace LaurentSeries
open HahnSeries

variable {R : Type*} [CommRing R]

-- OAI.NumberTheory.Transcendence.Curves.Cover.Different
def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R

theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl

@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp

theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]

theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'

theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring

end LaurentSeries
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Module (finrank)
variable {R K n : Type*} [CommRing R] [Field K] [Fintype n]

-- OAI.NumberTheory.Transcendence.Groups.RSys.RectField
def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)

lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl

section
variable {S T : Submodule R (n → R)}

lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _

lemma dotPerp_anti (h : S ≤ T) : dotPerp T ≤ dotPerp S :=
  fun _ hv => mem_dotPerp.mpr fun _ hw => mem_dotPerp.mp hv _ (h hw)

lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)

lemma le_dotPerp : S ≤ dotPerp T ↔ T ≤ dotPerp S :=
  ⟨le_dotPerp_of_le_dotPerp, le_dotPerp_of_le_dotPerp⟩

lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl

end

lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp, add_comm, finrank_add_finrank_dotPerp]

end OAI.NumberTheory.Transcendence.Groups
end

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open LaurentSeries

variable {k : Type} [Field k]

section Euler

open HahnSeries

private lemma coeff_dlog (s : k⸨X⸩) : (euler s / s).coeff 0 = (s.order : k) := by
  by_cases hs : s = 0
  · simp [hs]
  have eq : s.order + (s⁻¹).order = 0 := by
    rw [← order_mul hs (inv_ne_zero hs), mul_inv_cancel₀ hs, order_one]
  have a := hasOrder_order s
  have b := hasOrder_order (s⁻¹)
  rw [div_eq_mul_inv, ← eq, a.euler.coeff_mul_add b, coeff_euler,
      mul_assoc, ← a.coeff_mul_add b, mul_inv_cancel₀ hs, eq]
  simp

private def eulerDer : Derivation k k⸨X⸩ k⸨X⸩ :=
  Derivation.mk' euler (by
    intro a b
    rw [smul_eq_mul, smul_eq_mul, euler_mul, mul_comm (euler a), add_comm])

private lemma transc [CharZero k] : Transcendental k (single (1 : ℤ) (1 : k)) := by
  intro h
  have res := coeff_dlog (single (1 : ℤ) (1 : k))
  rw [show euler _ = 0 from FieldDerivation.deriv_zero_of_isAlgebraic eulerDer h,
    order_single one_ne_zero] at res
  simp at res

end Euler

variable {F E L : Type} [Field F] [Field E] [Field L]

private lemma extend [Algebra F E] [Algebra.IsAlgebraic F E] [IsAlgClosed L]
    (φ : F →+* L) :
    ∃ g : E →+* L, ∀ a, g (algebraMap F E a) = φ a :=
  letI := φ.toAlgebra
  let g : E →ₐ[F] L := IsAlgClosed.lift
  ⟨g.toRingHom, g.commutes⟩

section Expand

open HahnSeries

variable [CharZero k] [IsAlgClosed k]
  [Algebra k⸨X⸩ E] [Algebra.IsAlgebraic k⸨X⸩ E] [IsAlgClosed E]

private lemma expand_in (s : Set E) (hs : s.Finite) :
    ∃ (g : E →+* E) (e : ℕ+),
      (∀ x, g (algebraMap k⸨X⸩ E x) = algebraMap k⸨X⸩ E (expand e x)) ∧
      ∀ a ∈ s, ∃ x, algebraMap k⸨X⸩ E x = g a := by
  let L := IntermediateField.adjoin k⸨X⸩ s
  have := hs.to_subtype
  have : FiniteDimensional k⸨X⸩ L :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨e, φ, hφ⟩ := MumfordTate.Puiseux.exists_expand_lift k L
  obtain ⟨g, hg⟩ := extend (E := E) ((algebraMap k⸨X⸩ E).comp φ)
  refine ⟨g, e, fun x => ?_, fun a ha => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k⸨X⸩ L E x, hg, RingHom.comp_apply]
    exact congrArg _ (DFunLike.congr_fun hφ x)
  · exact ⟨_, (hg ⟨a, IntermediateField.subset_adjoin _ _ ha⟩).symm⟩

private lemma move [Algebra L F] (u : F →+* k)
    {x : F} (hx : Transcendental L x) (s : Set F) (hs : s.Finite) :
    ∃ (f : F →+* E) (e : ℕ+),
      (∀ a : L, f (algebraMap L F a) =
        algebraMap k⸨X⸩ E (C (u (algebraMap L F a)))) ∧
      f x = algebraMap k⸨X⸩ E (single (e : ℤ) 1) ∧
      ∀ a ∈ s, ∃ t, algebraMap k⸨X⸩ E t = f a := by
  let := (u.comp (algebraMap L F)).toAlgebra
  let j := algebraMap k⸨X⸩ E
  let := (j.comp (algebraMap L k⸨X⸩)).toAlgebra
  have : IsScalarTower L k⸨X⸩ E := .of_algebraMap_eq fun _ => rfl
  let ι : F →ₐ[L] E := { j.comp (C.comp u) with commutes' := fun _ => rfl }
  have h1 : Transcendental L (ι x) :=
    fun h => hx ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  have h2 : Transcendental L (j (single 1 1)) :=
    fun h => (transc.restrictScalars (algebraMap L k).injective)
      ((isAlgebraic_algebraMap_iff j.injective).mp h)
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_transcendental h1 h2
  let h := σ.toAlgHom.comp ι
  obtain ⟨g, e, hg, hgs⟩ := expand_in (k := k) (h '' s) (hs.image h)
  refine ⟨g.comp h.toRingHom, e, fun a => ?_, ?_, fun a ha => hgs _ ⟨a, ha, rfl⟩⟩
  · change g (h _) = _
    rw [h.commutes]
    exact (hg (C (u (algebraMap L F a)))).trans (congrArg _ (expand_C _ _))
  · change g (σ (ι x)) = _
    rw [hσ, show j = algebraMap _ _ from rfl, hg, expand_single, mul_one]

end Expand

section Projection

variable {ι : Type} [CharZero F] [CharZero E]

section

variable [Algebra F E]

lemma project (y z : ι → F) (D : Derivation ℚ E E) (p : E →ₗ[F] F) :
    ∃ D' : Derivation ℚ F F,
      (∀ a, D' a = p (D (algebraMap F E a))) ∧
      ∀ i, p (disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D i) = disc y z D' i := by
  let d := p.restrictScalars ℚ ∘ₗ D.toLinearMap ∘ₗ (Algebra.linearMap F E).restrictScalars ℚ
  let D' := Derivation.mk' d (by
    intro a b
    change p (D (algebraMap F E _)) = _
    rw [map_mul, Derivation.leibniz, map_add, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, map_smul, map_smul]
    rfl)
  refine ⟨D', fun _ => rfl, fun i => ?_⟩
  rw [disc_apply, Function.comp_apply, Function.comp_apply, map_sub, div_eq_inv_mul,
    ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, ← div_eq_inv_mul]
  rfl
end

private lemma project_dot [Fintype ι] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (D : Derivation ℚ E E)
    (h : ∀ d : Derivation ℚ F F, (∀ x ∈ L, d x = 0) → c ⬝ᵥ disc y z d = 0)
    (hD : ∀ x ∈ L, D (f x) = 0) :
    (f ∘ c) ⬝ᵥ disc (f ∘ y) (f ∘ z) D = 0 := by
  let := f.toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro p
  obtain ⟨d, hd, hd'⟩ := project y z D p
  change p (((algebraMap F E) ∘ c) ⬝ᵥ
    disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D) = 0
  simp_rw [dotProduct, map_sum, Function.comp_apply, ← Algebra.smul_def, map_smul, hd']
  apply h d
  intro x hx
  rw [hd, show D (algebraMap F E x) = 0 from hD x hx, map_zero]
end Projection

variable [CharZero F] [CharZero E]

lemma prolong (d : Derivation ℚ F F) (f : F →+* E) :
    ∃ D : Derivation ℚ E E, ∀ x, D (f x) = f (d x) := by
  let := f.toAlgebra
  obtain ⟨D, h, -⟩ := FieldDerivation.extend_derivation (E := E) algebraicIndependent_empty d 0
  exact ⟨D, h⟩

variable {ι : Type} [Fintype ι]

open HahnSeries

section Residue
variable [CharZero k]

private lemma laurent_relation [Algebra k⸨X⸩ E] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (u : F →+* k)
    (hf : ∀ a ∈ L, f a = algebraMap k⸨X⸩ E (C (u a)))
    (Y Z : ι → k⸨X⸩)
    (hY : ∀ i, algebraMap k⸨X⸩ E (Y i) = f (y i))
    (hZ : ∀ i, algebraMap k⸨X⸩ E (Z i) = f (z i))
    (hc : ∀ i, c i ∈ L)
    (hw : ∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) :
    c ⬝ᵥ (fun i => ((Y i).order : F)) = 0 := by
  obtain ⟨D, hD⟩ := prolong (eulerDer.restrictScalars ℚ) (algebraMap k⸨X⸩ E)
  change ∀ t, D _ = algebraMap _ _ (euler t) at hD
  have h : ∑ i, C (u (c i)) * (euler (Z i) - euler (Y i) / Y i) = 0 := by
    apply (algebraMap k⸨X⸩ E).injective
    have hc' i := (hf _ (hc i)).symm
    simp_rw [map_zero, map_sum, map_mul, hc', map_sub, map_div₀, ← hD, hY, hZ]
    exact project_dot L y z c f D hw fun a ha => by rw [hf a ha, hD, euler_C, map_zero]
  have r := congrArg (fun t => t.coeff 0) h
  apply u.injective
  simpa [coeff_sum, coeff_dlog, dotProduct] using r

theorem residue
    (L : IntermediateField ℚ F)
    (y z : ι → F) (i : ι) (hi : Transcendental L (y i)) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      ∀ c : ι → F, (∀ j, c j ∈ L) →
      (∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) →
      c ⬝ᵥ (fun j => (m j : F)) = 0 := by
  let k := AlgebraicClosure F
  let u := algebraMap F k
  let E := AlgebraicClosure k⸨X⸩
  obtain ⟨f, e, hf, hi, hm⟩ := move (E := E) u hi _
    ((Set.finite_range y).union (Set.finite_range z))
  choose Y hY using fun j => hm (y j) (.inl ⟨j, rfl⟩)
  choose Z hZ using fun j => hm (z j) (.inr ⟨j, rfl⟩)
  have hyi := (algebraMap k⸨X⸩ E).injective ((hY i).trans hi)
  refine ⟨fun j => (Y j).order, ?_, fun j hj => ?_, fun c =>
    laurent_relation L y z c f u (fun a ha => hf ⟨a, ha⟩) Y Z hY hZ⟩
  all_goals dsimp only
  · rw [hyi, order_single one_ne_zero]
    positivity
  · have h : Y j = 1 := (algebraMap k⸨X⸩ E).injective (by rw [hY, hj, map_one, map_one])
    rw [h, order_one]

end Residue

end OAI.NumberTheory.Transcendence.Schanuel.Ax

end
end

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open OAI.NumberTheory.Transcendence.Groups

variable {ι F : Type} [Field F] [CharZero F]

private theorem diff_dot [Fintype ι] (D : Derivation ℚ F F) (c x : ι → F) :
    D (c ⬝ᵥ x) = c ⬝ᵥ (D ∘ x) + (D ∘ c) ⬝ᵥ x := by
  simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, Function.comp_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x i)]

private theorem descend [Fintype ι] (D : Derivation ℚ F F)
    (S : Submodule F (ι → F)) (hS : ∀ x ∈ S, D ∘ x ∈ S)
    (m : ι → F) (hm : D ∘ m = 0)
    (h : ∀ c ∈ dotPerp S, (∀ i, D (c i) = 0) → c ⬝ᵥ m = 0) :
    m ∈ S := by
  classical
  rw [← dotPerp_dotPerp S, mem_dotPerp]
  intro b hb
  rw [dotProduct_comm]
  by_contra he
  let support (c : ι → F) := Finset.univ.filter (fun i => c i ≠ 0)
  have ex : ∃ n, ∃ c ∈ dotPerp S, c ⬝ᵥ m = 1 ∧ (support c).card = n :=
    ⟨_, _, (dotPerp S).smul_mem ((b ⬝ᵥ m)⁻¹) hb,
      by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ he], rfl⟩
  obtain ⟨c, hc, hc1, hcs⟩ := Nat.find_spec ex
  refine one_ne_zero (hc1.symm.trans (h c hc ?_))
  have hd : D ∘ c ∈ dotPerp S := by
    rw [mem_dotPerp]
    intro x hx
    have := diff_dot D c x
    rw [mem_dotPerp.mp hc _ hx, mem_dotPerp.mp hc _ (hS x hx), map_zero, zero_add] at this
    exact this.symm
  have hd0 : (D ∘ c) ⬝ᵥ m = 0 := by
    simpa [hm, hc1] using (diff_dot D c m).symm
  intro i
  by_contra hi
  let c' := c - (c i / D (c i)) • (D ∘ c)
  have lt : (support c').card < Nat.find ex := by
    rw [← hcs]
    apply Finset.card_lt_card
    constructor
    · intro j
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hj hzero
      exact hj (by simp [c', hzero])
    · have hci : c i ≠ 0 := fun z => hi (by rw [z, map_zero])
      exact fun h => by simpa [support, c', hi] using h (show i ∈ support c by simpa [support])
  exact Nat.find_min ex lt ⟨c', sub_mem hc ((dotPerp S).smul_mem _ hd),
    by dsimp only [c']; rw [sub_dotProduct, hc1, smul_dotProduct, hd0, smul_zero, sub_zero],
    rfl⟩

private theorem closed (y z : ι → F) (D E : Derivation ℚ F F) :
    D ∘ disc y z E = disc y z ⁅D, E⁆ + E ∘ disc y z D := by
  funext i

  simp only [Function.comp_apply, Pi.add_apply, disc_apply, map_sub, div_eq_mul_inv,
    Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

private theorem stable (D : Derivation ℚ F F)
    {s : Set (ι → F)} (h : ∀ x ∈ s, D ∘ x ∈ Submodule.span F s) :
    ∀ x ∈ Submodule.span F s, D ∘ x ∈ Submodule.span F s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [show D ∘ (0 : ι → F) = 0 from funext fun _ => map_zero D]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [show D ∘ (x + y) = D ∘ x + D ∘ y from funext fun _ => map_add ..]
    exact add_mem hx hy
  | smul c x hx h =>
    rw [show D ∘ (c • x) = c • (D ∘ x) + (D c) • x by
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
        Pi.add_apply]
      rw [mul_comm (D c)]]
    exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)

private theorem integral_vector [Fintype ι] (y z : ι → F)
    (D : Derivation ℚ F F) {J : Type} (v : J → ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (i : ι) (hi : D (y i) ≠ 0) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      (fun j => (m j : F)) ∈ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
  let C := {a | D a = 0}
  let L := IntermediateField.adjoin ℚ C
  obtain ⟨m, hmi, hm0, hm⟩ := residue L y z i (fun h =>
    hi (FieldDerivation.deriv_zero_of_isAlgebraic_adjoin h (fun _ ha => ha)))
  refine ⟨m, hmi, hm0, ?_⟩
  let r := {E : Derivation ℚ F F | ∀ a ∈ C, E a = 0}
  let S := Submodule.span F (disc y z '' r ∪ Set.range v)
  have hrel E (hE : E ∈ r) : disc y z E ∈ S := Submodule.subset_span (.inl ⟨E, hE, rfl⟩)
  have hp : Submodule.span F (Set.range v) ≤ S := Submodule.span_mono Set.subset_union_right
  have leS : S ≤ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
    unfold S
    rw [Submodule.span_union]
    apply sup_le_sup ?_ le_rfl
    exact Submodule.span_le.mpr (Set.image_subset_range ..)
  apply leS
  apply descend D
  ·
    apply stable
    rintro _ (⟨E, hE, rfl⟩ | ⟨k, rfl⟩)
    · rw [closed]
      apply add_mem
      · apply hrel
        intro a ha
        rw [Derivation.commutator_apply, hE a ha, show D a = 0 from ha, map_zero, map_zero,
          sub_self]
      · apply hp
        refine stable E ?_ _ hd
        rintro _ ⟨k, rfl⟩
        rw [show E ∘ v k = 0 from funext fun j => hE _ (hc k j)]
        exact zero_mem _
    · rw [show D ∘ v k = 0 from funext fun j => hc k j]
      exact zero_mem _
  · ext
    simp
  ·
    intro c hc hc'
    apply hm c (fun j => IntermediateField.subset_adjoin ℚ C (hc' j))
    intro E hE
    apply mem_dotPerp.mp hc
    exact hrel E (fun a ha => hE a (IntermediateField.subset_adjoin ℚ C ha))

variable {E : Type} [Field E] [CharZero E]

theorem disc_cover_map_iff [Finite ι] {J : Type} [Finite J]
    (y z : ι → F) (v : J → ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
          Submodule.span E (Set.range (fun j => f ∘ v j)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  classical
  let := Fintype.ofFinite J
  constructor
  · intro h
    apply top_unique
    intro x _
    have : f ∘ x ∈ _ := h.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨D, rfl⟩, _, hs, hx⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    let := f.toAlgebra
    obtain ⟨p, hp⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr f.injective)
    obtain ⟨d, -, hd⟩ := project y z D p
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨d, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨p ∘ c, rfl⟩, ?_⟩
    funext i
    have hx' : p (f (x i)) = x i := DFunLike.congr_fun hp _
    rw [← hx', ← Function.comp_apply (f := f), ← hx, Pi.add_apply, Pi.add_apply, map_add,
      ← hd]
    apply congrArg (_ + ·)
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p (c j) * v j i = p (c j * algebraMap F E (v j i))
    rw [mul_comm (c j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro h
    apply top_unique
    rw [← (Pi.basisFun E ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply, show (Pi.single i 1 : ι → E) = f ∘ Pi.single i 1 by
      ext; simp [Pi.single_apply, apply_ite f]]
    have : Pi.single i 1 ∈ _ := h.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨d, rfl⟩, _, hs, hx⟩ := Submodule.mem_sup.mp this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hs
    obtain ⟨D, hD⟩ := prolong d f
    apply Submodule.mem_sup.mpr
    refine ⟨_, ⟨D, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨f ∘ c, rfl⟩, ?_⟩
    rw [← hx]
    ext
    simp [disc_apply, hD, Finset.sum_apply]

theorem disc_range_map_iff [Finite ι]
    (y z : ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) = ⊤ ↔
      LinearMap.range (disc y z) = ⊤ := by
  simpa using disc_cover_map_iff y z (J := Unit) (fun _ => 0) f

section

structure Primitive (y z : Option ι → F) : Prop where
  one : y none = 1
  bad : LinearMap.range (disc y z) ≠ ⊤
  fills (m : Option ι → ℤ) (hz : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤

end

theorem primitive_map_iff [Finite ι]
    (y z : Option ι → F) (f : F →+* E) :
    Primitive (f ∘ y) (f ∘ z) ↔ Primitive y z := by
  have ho : (f ∘ y) none = 1 ↔ y none = 1 := by
    rw [Function.comp_apply, ← f.injective.eq_iff, map_one]
  have hb := not_congr (disc_range_map_iff y z f)
  have hf (m : Option ι → ℤ) :
      LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ E ∙ (fun i => (m i : E)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤ := by
    simpa [Function.comp_def] using
      disc_cover_map_iff y z (fun _ : Unit => fun i => (m i : F)) f
  exact ⟨fun h => ⟨ho.mp h.one, hb.mp h.bad, fun m h₀ h₁ => (hf m).mp (h.fills m h₀ h₁)⟩,
    fun h => ⟨ho.mpr h.one, hb.mpr h.bad, fun m h₀ h₁ => (hf m).mpr (h.fills m h₀ h₁)⟩⟩

namespace Primitive

variable [Fintype ι] {y z : Option ι → F}

theorem ax (h : Primitive y z)
    (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (hm : ∃ i, D (y i) ≠ 0) :
    LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨m, hmi, hm0, hm⟩ := integral_vector y z D v hc hd i hi
  apply top_unique
  rw [← h.fills m (hm0 _ h.one) (fun e => hmi (congrFun e i))]
  exact sup_le le_sup_left (Submodule.span_singleton_le_iff_mem .. |>.mpr hm)

theorem injective (h : Primitive y z)
    (hgen : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Function.Injective (disc y z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  have hy (i) : D (y i) = 0 := by
    by_contra hi
    apply h.bad
    simpa using h.ax D (fun _ : Unit => 0) (by simp) (by rw [hD]; exact zero_mem _) ⟨i, hi⟩
  ext a
  apply FieldDerivation.deriv_zero_of_isAlgebraic_adjoin (s := Set.range y ∪ Set.range z)
  · rw [hgen]
    exact isAlgebraic_algebraMap (A := F) (R := (⊤ : IntermediateField ℚ F)) ⟨a, trivial⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hy i
    · simpa [disc_apply, hy] using congrFun hD i

theorem finrank (h : Primitive y z) :
    Module.finrank F (LinearMap.range (disc y z)) = Fintype.card ι := by
  classical
  have upper := Submodule.finrank_lt h.bad
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at upper
  refine le_antisymm (by omega) ?_
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr hι =>
    obtain ⟨i⟩ := hι
    let m : Option ι → ℤ := Pi.single (some i) 1
    have hm : m ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (disc y z)) (F ∙ fun j => (m j : F))
    have hv : (fun j => (m j : F)) ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    rw [h.fills m (by simp [m]) hm, finrank_span_singleton hv,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hd
    omega

end Primitive

end OAI.NumberTheory.Transcendence.Schanuel.Ax

end
end

namespace GoldbachExpDiscrepancy

noncomputable section

open Complex KaehlerDifferential Module

section Dual
variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {x : ι → V}

theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

/-- Arbitrary discrepancy values can be prescribed on a finite rationally independent family. -/
def FiniteInterpolation : Prop :=
  ∀ {ι : Type} [Finite ι] (z : ι → ℂ), LinearIndependent ℚ z →
    ∀ y : ι → ℂ, ∃ δ : Derivation ℚ ℂ ℂ,
      ∀ i, δ (z i) - δ (exp (z i)) / exp (z i) = y i

def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (exp z)⁻¹ • D ℚ ℂ (exp z)

def discrepancyLinear : ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ] :=
  AddMonoidHom.toRatLinearMap {
    toFun := discrepancy
    map_zero' := by simp [discrepancy]
    map_add' x y := by
      have hx := exp_ne_zero x
      have hy := exp_ne_zero y
      have ex : (exp x * exp y)⁻¹ * exp x = (exp y)⁻¹ := by field_simp
      have ey : (exp x * exp y)⁻¹ * exp y = (exp x)⁻¹ := by field_simp
      rw [discrepancy, discrepancy, discrepancy, map_add, exp_add, Derivation.leibniz,
        smul_add, smul_smul, smul_smul, ex, ey]
      abel
  }

theorem linearIndependent_discrepancy (I : FiniteInterpolation) {ι : Type} [Finite ι] (z : ι → ℂ)
    (hz : LinearIndependent ℚ z) : LinearIndependent ℂ (discrepancy ∘ z) := by
  apply li_iff_dual.mpr
  intro y
  obtain ⟨δ, hδ⟩ := I z hz y
  refine ⟨δ.liftKaehlerDifferential, fun i => ?_⟩
  rw [Function.comp_apply, discrepancy, map_sub, map_smul, smul_eq_mul, ← div_eq_inv_mul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
  exact hδ i

/-- Extend prescribed values from a rational basis using the universal differential. -/
theorem global_of_finite (I : FiniteInterpolation) : (by
  classical
  exact
    ∀ (f : ℂ →+ ℂ), ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z) := by
  intro f
  let b := Module.Free.chooseBasis ℚ ℂ
  have li : LinearIndependent ℂ (discrepancy ∘ b) :=
    linearIndependent_iff_finset_linearIndependent.mpr fun s =>
      linearIndependent_discrepancy I _
        (linearIndependent_iff_finset_linearIndependent.mp b.linearIndependent s)
  obtain ⟨g, hg⟩ := exists_linearMap li (f ∘ b)
  have hg' : (g.restrictScalars ℚ).comp discrepancyLinear = f.toRatLinearMap := b.ext hg
  refine ⟨linearMapEquivDerivation ℚ ℂ g, fun z => ?_⟩
  have hz : g (discrepancy z) = f z := DFunLike.congr_fun hg' z
  rw [← hz, discrepancy, map_sub, map_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

end

end GoldbachExpDiscrepancy

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Ax

open KaehlerDifferential

variable {ι : Type}

private theorem rank {F : Type} [Field F] [CharZero F] [Finite ι] (y z : ι → F)
    (hg : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Module.Finite F (Derivation ℚ F F) ∧
      Algebra.trdeg ℚ F = (Module.finrank F (Derivation ℚ F F) : Cardinal) := by
  let s := Set.range y ∪ Set.range z
  have fs : s.Finite := (Set.finite_range y).union (Set.finite_range z)
  have gen : Fields.dSpan ℚ s = ⊤ :=
    Fields.dSpan_eq_top.mpr (top_unique (hg ▸ IntermediateField.le_acl _))
  have : Module.Finite F Ω[F⁄ℚ] := by
    constructor
    rw [← gen]
    exact Submodule.fg_span (fs.image _)
  let e : Module.Dual F Ω[F⁄ℚ] ≃ₗ[F] Derivation ℚ F F :=
    linearMapEquivDerivation ℚ F
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_eq_rank, Fields.rank_kaehler]

private theorem lift (y z : ι → ℂ) (K : IntermediateField ℚ ℂ)
    (hK : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = K) :
    ∃ y' z' : ι → K, y = K.val ∘ y' ∧ z = K.val ∘ z' ∧
      IntermediateField.adjoin ℚ (Set.range y' ∪ Set.range z') = ⊤ := by
  subst K
  let K := IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z)
  refine ⟨fun i => ⟨_, IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩, rfl, rfl, ?_⟩
  apply IntermediateField.map_injective K.val
  erw [IntermediateField.adjoin_map, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  change K = _
  ext a
  exact ⟨fun h => ⟨⟨a, h⟩, trivial, rfl⟩, by rintro ⟨b, -, rfl⟩; exact b.2⟩

/-- Surjectivity forces a lower bound on the transcendence degree of the generated field. -/
theorem trdeg_of_full_range [Fintype ι] (y z : ι → ℂ)
    (h : LinearMap.range (disc y z) = ⊤) :
    (Fintype.card ι : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range y)) := by
  generalize hK : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range y) = K
  rw [Set.union_comm] at hK
  obtain ⟨y', z', hy', hz', gen⟩ := lift y z K hK
  obtain ⟨fin, rk⟩ := rank y' z' gen
  rw [hy', hz'] at h
  rw [rk, ← Module.finrank_fintype_fun_eq_card (R := K)]
  exact Nat.cast_le.mpr <| LinearMap.finrank_le_finrank_of_surjective
    (LinearMap.range_eq_top.mp ((disc_range_map_iff y' z' K.val.toRingHom).mp h))

-- The extra coordinate forces a strict dimension contradiction.
private theorem not_primitive [Fintype ι] (hSC : Conjecture)
    (z : Option ι → ℂ) (hli : LinearIndependent ℚ z) :
    ¬ Primitive (Complex.exp ∘ z) z := by
  intro bad
  let e := (Fintype.equivFin (Option ι)).symm
  have lower := hSC _ (z ∘ e) ((linearIndependent_equiv e).mpr hli)
  let deg := fun L : IntermediateField ℚ ℂ => Algebra.trdeg ℚ L
  change (Fintype.card (Option ι) : Cardinal) ≤ deg (IntermediateField.adjoin ℚ
    (Set.range (z ∘ e) ∪ Set.range ((Complex.exp ∘ z) ∘ e))) at lower
  rw [e.surjective.range_comp z, e.surjective.range_comp (Complex.exp ∘ z)] at lower
  obtain ⟨K, hK⟩ : ∃ K, IntermediateField.adjoin ℚ
      (Set.range (Complex.exp ∘ z) ∪ Set.range z) = K := ⟨_, rfl⟩
  rw [Set.union_comm, hK] at lower
  obtain ⟨y', z', hy', hz', gen⟩ := lift (Complex.exp ∘ z) z K hK
  rw [hy', hz'] at bad
  have b := (primitive_map_iff y' z' K.val.toRingHom).mp bad
  have fr := (LinearMap.finrank_range_of_inj (b.injective gen)).symm.trans b.finrank
  obtain ⟨_, rk⟩ := rank y' z' gen
  unfold deg at lower
  rw [rk, fr, Fintype.card_option] at lower
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp lower)

private def delta (D : Derivation ℚ ℂ ℂ) : ℂ →ₗ[ℚ] ℂ :=
  let s : ℂ →+ ℂ := {
    toFun z := D z - D (Complex.exp z) / Complex.exp z
    map_zero' := by simp
    map_add' z w := by
      rw [map_add, Complex.exp_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
  }
  { s with map_smul' := map_rat_smul s }

private theorem basis (V : Submodule ℚ ℂ) (h : (2 * Real.pi * Complex.I : ℂ) ∈ V) :
    ∃ (ι : Type) (b : Module.Basis (Option ι) ℚ V), (b none : ℂ) = (2 * Real.pi * Complex.I : ℂ) := by
  classical
  let x : V := ⟨(2 * Real.pi * Complex.I : ℂ), h⟩
  have hs : LinearIndepOn ℚ id {x} := by
    rw [linearIndepOn_singleton_iff, id_eq]
    have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    exact fun e => this (congrArg Subtype.val e)
  let i : hs.extend (Set.subset_univ _) := ⟨x, hs.subset_extend _ (Set.mem_singleton x)⟩
  refine ⟨_, (Module.Basis.extend hs).reindex (Equiv.optionSubtypeNe i).symm, ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.optionSubtypeNe_none,
    Module.Basis.extend_apply_self]

private def Good (V : Submodule ℚ ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ] ℂ, ∃ D, ∀ x ∈ V, delta D x = f x

private theorem fill (V : Submodule ℚ ℂ) (hτ : (2 * Real.pi * Complex.I : ℂ) ∈ V)
    (ih : ∀ U, U < V → (2 * Real.pi * Complex.I : ℂ) ∈ U → Good U)
    (z : Option ι → ℂ) (hli : LinearIndependent ℚ z) (hz : ∀ i, z i ∈ V) (ht : z none = (2 * Real.pi * Complex.I : ℂ))
    (m : Option ι → ℤ) (hm₀ : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc (Complex.exp ∘ z) z) ⊔ ℂ ∙ (fun i => (m i : ℂ)) = ⊤ := by
  obtain ⟨p, hp⟩ := Fields.exists_linearMap hli (fun i => (m i : ℚ))
  obtain ⟨t, htV, ht1⟩ : ∃ t ∈ V, p t = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! he
      exact hm (funext he)
    exact ⟨_, V.smul_mem (m j : ℚ)⁻¹ (hz j), by simp [hp, hj]⟩
  have good : Good (V ⊓ LinearMap.ker p) :=
    ih _ (lt_of_le_not_ge inf_le_left (fun h => one_ne_zero <|
      ht1.symm.trans (LinearMap.mem_ker.mp ((h htV).2))))
      ⟨hτ, LinearMap.mem_ker.mpr (by rw [← ht, hp, hm₀, Int.cast_zero])⟩
  apply top_unique
  intro w _
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hli w
  obtain ⟨D, hD⟩ := good f
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨D, rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨f t - delta D t, rfl⟩, ?_⟩
  funext i
  have h := hD (z i - (m i : ℚ) • t)
    ⟨sub_mem (hz i) (V.smul_mem _ htV), LinearMap.mem_ker.mpr (by simp [hp, ht1])⟩
  rw [map_sub, map_sub, hf, map_smul, map_smul, Rat.smul_def, Rat.smul_def,
    Rat.cast_intCast] at h
  change delta D (z i) + (f t - delta D t) * m i = w i
  linear_combination h

private theorem on_basis {I : Type} {V : Submodule ℚ ℂ} (b : Module.Basis I ℚ V)
    (g f : ℂ →ₗ[ℚ] ℂ) (h : ∀ i, g (b i) = f (b i)) : ∀ x ∈ V, g x = f x := by
  have he : g.comp V.subtype = f.comp V.subtype := b.ext h
  intro x hx
  have q := LinearMap.congr_fun he (⟨x, hx⟩ : V)
  exact q

/-- Induct on the dimension after adjoining the distinguished period to the span. -/
private theorem achieve (hSC : Conjecture)
    (V : Submodule ℚ ℂ) [Module.Finite ℚ V] (hτ : (2 * Real.pi * Complex.I : ℂ) ∈ V) :
    Good V := by
  induction hn : Module.finrank ℚ V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    obtain ⟨ι, b, hb⟩ := basis V hτ
    have : Finite (Option ι) := Module.Finite.finite_basis b
    have := Finite.of_injective some (Option.some_injective ι)
    let := Fintype.ofFinite ι
    let z := V.subtype ∘ b
    change z none = (2 * Real.pi * Complex.I : ℂ) at hb
    have hli : LinearIndependent ℚ z :=
      b.linearIndependent.map' V.subtype V.ker_subtype
    have surj : LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
      by_contra bad

      refine not_primitive hSC z hli
        ⟨by rw [Function.comp_apply, hb, Complex.exp_two_pi_mul_I], bad,
          fill V hτ ?_ z hli (fun i => (b i).2) hb⟩
      intro U hU hτU
      have := Submodule.finiteDimensional_of_le hU.le
      exact ih _ ((Submodule.finrank_lt_finrank_of_lt hU).trans_eq hn) U hτU rfl
    intro f
    obtain ⟨D, hD⟩ := LinearMap.range_eq_top.mp surj (f ∘ z)
    refine ⟨D, on_basis b (delta D) f ?_⟩
    intro i
    have hi := congrFun hD i
    rw [disc_apply, Function.comp_apply, Function.comp_apply] at hi
    exact hi

theorem disc_of_schanuel [Finite ι] (hSC : Conjecture)
    (z : ι → ℂ) (hz : LinearIndependent ℚ z) :
    LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
  let V := Submodule.span ℚ (insert (2 * Real.pi * Complex.I : ℂ) (Set.range z))
  have : Module.Finite ℚ V :=
    Module.Finite.span_of_finite _ ((Set.finite_range z).insert (2 * Real.pi * Complex.I : ℂ))
  apply LinearMap.range_eq_top.mpr
  intro w
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hz w
  obtain ⟨D, hD⟩ := achieve hSC V (Submodule.subset_span (.inl rfl)) f
  exact ⟨D, funext fun i =>
    (hD _ (Submodule.subset_span (.inr ⟨i, rfl⟩))).trans (hf i)⟩

end Ax

end OAI.NumberTheory.Transcendence.Schanuel
end
end

namespace GoldbachExpDiscrepancy
open OAI.NumberTheory.Transcendence.Schanuel

def FullDiscrepancy : Prop :=
  ∀ (f : ℂ →+ ℂ), ∃ δ : Derivation ℚ ℂ ℂ,
    ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z

theorem finite_of_schanuel (hSC : Conjecture) : FiniteInterpolation := by
  intro ι _ z hz y
  obtain ⟨δ, hδ⟩ := LinearMap.range_eq_top.mp (Ax.disc_of_schanuel hSC z hz) y
  exact ⟨δ, fun i => congrFun hδ i⟩

theorem finite_of_global (h : FullDiscrepancy) : FiniteInterpolation := by
  intro ι _ z hz y
  obtain ⟨f, hf⟩ := exists_linearMap hz y
  obtain ⟨D, hd⟩ := h f.toAddMonoidHom
  exact ⟨D, fun i => (hd (z i)).trans (hf i)⟩

theorem schanuel_of_finite (h : FiniteInterpolation) : Conjecture := by
  intro n z hz
  have hr : LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨D, hD⟩ := h z hz y
    exact ⟨D, funext hD⟩
  simpa using Ax.trdeg_of_full_range _ _ hr

theorem discrepancy_iff_schanuel : FullDiscrepancy ↔ Conjecture :=
  ⟨fun h => schanuel_of_finite (finite_of_global h),
    fun h => global_of_finite (finite_of_schanuel h)⟩

end GoldbachExpDiscrepancy

/-- Exact equivalence of the two challenge statements. -/
theorem GoldbachExpDiscrepancy.b18_iff_b19 : (by
  classical
  exact
    ∀ (f : ℂ →+ ℂ), ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z) ↔ (by
  classical
  exact
    ∀ (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z), (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :=
  GoldbachExpDiscrepancy.discrepancy_iff_schanuel
