import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace Conjectures.CenterManuscripts.PlaneHighAux

variable (R S : Type*) [CommRing R] [CommRing S]
variable {F : Type*} [Field F] [Algebra R F] [Algebra S F]

def decomposes (z : F) : Prop :=
  ∃ a b : F, IsIntegral R a ∧ IsIntegral S b ∧ z = a + b

def independentClasses (K : Type*) [Field K] [Algebra K F] (z w : F) : Prop :=
  ∀ c d : K, decomposes R S (c • z + d • w) → c = 0 ∧ d = 0

variable {M : Type*} [Field M] [Algebra F M]
variable [Algebra R M] [Algebra S M] [IsScalarTower R F M] [IsScalarTower S F M]

theorem decomposes_map {z : F} (h : decomposes R S z) :
    decomposes R S (algebraMap F M z) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨_, _, ha.algebraMap, hb.algebraMap, map_add _ _ _⟩

variable [FiniteDimensional F M]

theorem decomposes_trace {z : M} (h : decomposes R S z) :
    decomposes R S (Algebra.trace F M z) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨_, _, Algebra.isIntegral_trace ha, Algebra.isIntegral_trace hb, map_add _ _ _⟩

variable (K : Type*) [Field K] [CharZero K] [Algebra K F] [Algebra K M] [IsScalarTower K F M]

theorem independentClasses_map {z w : F} (h : independentClasses R S K z w) :
    independentClasses R S K (algebraMap F M z) (algebraMap F M w) := by
  intro c d hcd
  have hm : decomposes R S (algebraMap F M (c • z + d • w)) := by
    let f := IsScalarTower.toAlgHom K F M
    change decomposes R S (f (c • z + d • w))
    rw [map_add, map_smul, map_smul]
    exact hcd
  have ht := decomposes_trace R S (F := F) hm
  rw [Algebra.trace_algebraMap, smul_add, ← smul_assoc, ← smul_assoc,
    nsmul_eq_mul, nsmul_eq_mul] at ht
  have hn : (Module.finrank F M : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  obtain ⟨hc, hd⟩ := h _ _ ht
  exact ⟨(mul_eq_zero.mp hc).resolve_left hn, (mul_eq_zero.mp hd).resolve_left hn⟩

end Conjectures.CenterManuscripts.PlaneHighAux
