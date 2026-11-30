
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Instances.Matrix

/-!
# `GL n F` is dense in `GL n A` when `F` is dense in a ring `A` with open units

Let `A` be a commutative topological ring whose units are open with continuous inverse
(`IsOpenUnits A`: a finite product of topological fields, for instance), and `e : F →+* A` a ring
homomorphism with dense range from a field. Then `GL n F → GL n A` has dense range
(`denseRange_map_GL`), for the topology of `GL n A` as a group of units.

With `A` the product of the completions of a number field `F` at finitely many places and weak
approximation for `F`, this is the density of `GL₂(F)` in `∏_{v ∈ S ∪ ∞} GL₂(F_v)` used in the
proof of Yuan–Zhang, Lemma 6.1.
-/

noncomputable section

namespace ERH.Colmez

open Matrix Topology Filter

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [IsOpenUnits A]

omit [IsTopologicalRing A] in
/-- In a ring with open units, `Ring.inverse` is continuous at every unit. -/
lemma continuousAt_ringInverse_of_isUnit {a : A} (ha : IsUnit a) :
    ContinuousAt Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  have hemb : IsOpenEmbedding (Units.val : Aˣ → A) := IsOpenUnits.isOpenEmbedding_unitsVal
  rw [← hemb.continuousAt_iff]
  have h : (Ring.inverse ∘ (Units.val : Aˣ → A)) = fun u : Aˣ ↦ ((u⁻¹ : Aˣ) : A) :=
    funext fun u ↦ Ring.inverse_unit u
  rw [h]
  exact Units.continuous_coe_inv.continuousAt

/-- A neighbourhood of `h` in `GL n A` contains every invertible matrix close enough to `h` in
the space of matrices. -/
lemma setOf_exists_unit_mem_nhds (h : GL n A) {W : Set (GL n A)} (hW : W ∈ 𝓝 h) :
    {m : Matrix n n A | ∃ u : GL n A, (u : Matrix n n A) = m ∧ u ∈ W} ∈
      𝓝 (h : Matrix n n A) := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at hW
  obtain ⟨P, hP, hPW⟩ := Filter.mem_comap.1 hW
  have hdet : IsUnit (h : Matrix n n A).det := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
  have hinv : ContinuousAt (Inv.inv : Matrix n n A → Matrix n n A) (h : Matrix n n A) :=
    continuousAt_matrix_inv _ (continuousAt_ringInverse_of_isUnit hdet)
  have hΨ : ContinuousAt (fun m : Matrix n n A ↦ (m, MulOpposite.op m⁻¹)) (h : Matrix n n A) :=
    continuousAt_id.prodMk (MulOpposite.continuous_op.continuousAt.comp hinv)
  have hΨ_unit (u : GL n A) :
      ((u : Matrix n n A), MulOpposite.op (u : Matrix n n A)⁻¹) = Units.embedProduct _ u := by
    rw [← Matrix.coe_units_inv]
    rfl
  have h1 : (fun m : Matrix n n A ↦ (m, MulOpposite.op m⁻¹)) ⁻¹' P ∈ 𝓝 (h : Matrix n n A) :=
    hΨ.preimage_mem_nhds (by rw [hΨ_unit]; exact hP)
  have hopen : IsOpen {a : A | IsUnit a} := by
    have hemb : IsOpenEmbedding (Units.val : Aˣ → A) := IsOpenUnits.isOpenEmbedding_unitsVal
    have hrange : {a : A | IsUnit a} = Set.range (Units.val : Aˣ → A) := by
      ext a
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu⟩⟩
    rw [hrange]
    exact hemb.isOpen_range
  have h2 : {m : Matrix n n A | IsUnit m.det} ∈ 𝓝 (h : Matrix n n A) :=
    (continuous_id.matrix_det.continuousAt (x := (h : Matrix n n A))).preimage_mem_nhds
      (hopen.mem_nhds hdet)
  filter_upwards [h1, h2] with m hm1 hm2
  refine ⟨Matrix.nonsingInvUnit m hm2, rfl, hPW ?_⟩
  change Units.embedProduct _ (Matrix.nonsingInvUnit m hm2) ∈ P
  rw [← hΨ_unit]
  exact hm1

/-- **Density of `GL n F` in `GL n A`** for a ring homomorphism `e : F →+* A` with dense range from
a field `F` to a nontrivial commutative topological ring `A` with open units. -/
theorem denseRange_map_GL {F : Type*} [Field F] [Nontrivial A] (e : F →+* A)
    (he : DenseRange e) :
    DenseRange (Matrix.GeneralLinearGroup.map (n := n) e) := by
  intro h
  rw [mem_closure_iff_nhds]
  intro W hW
  have hO := setOf_exists_unit_mem_nhds h hW
  have hdense : DenseRange (fun m : Matrix n n F ↦ m.map e) :=
    DenseRange.piMap fun _ : n ↦ DenseRange.piMap fun _ : n ↦ he
  obtain ⟨m, u, hu, huW⟩ := hdense.mem_nhds hO
  have hdet : m.det ≠ 0 := by
    intro h0
    have hunit : IsUnit (m.map e).det := by
      rw [← hu]
      exact (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at hunit
    exact not_isUnit_zero hunit
  refine ⟨u, huW, Matrix.GeneralLinearGroup.mkOfDetNeZero m hdet, ?_⟩
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, hu]
  rfl

end ERH.Colmez
