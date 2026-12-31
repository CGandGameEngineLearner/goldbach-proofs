import Conjectures.LanglandsBridges.Assembly.Core.OmittedDirection
open Module
open Conjectures.LanglandsBridges
noncomputable section
namespace LiuAssembly.ProperLevi
variable {k M N I Δ Λ : Type} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [Group Δ] [Fintype Δ]
  {P : RootPairing I k M N} (b : P.Base) (J : Set I)
  (δ : Representation k Δ N) [Group Λ] {d : ℕ}
  (U A : MatParam k Λ d)

theorem strict_growth (hj : J ⊂ (b.support : Set I)) (hd : Stable b J δ)
    (e : N →ₗ[k] (Fin d → k)) (he : Function.Injective e)
    (small : ∀ x ∈ invariantSpace U, ∃ y, FixedCenter (b.support : Set I) δ P y ∧ e y = x)
    (large : ∀ y, FixedCenter J δ P y → e y ∈ invariantSpace A) :
    finrank k (invariantSpace U) < finrank k (invariantSpace A) := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · intro x hx
    obtain ⟨y,h,rfl⟩ := small x hx
    exact large _ ⟨h.1,fun i hi => h.2 _ (hj.1 hi)⟩
  · intro h
    obtain ⟨x,hx,hn⟩ := omitted_direction b J δ hj hd
    obtain ⟨y,hy,e'⟩ := small _ (h (large _ hx))
    exact hn ((he e') ▸ hy)

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [TopologicalSpace Λ]

theorem trace_bound {Y : Type} (F : Y → Λ) (hu : Continuous U) (ha : Continuous A)
    (su : CompletelyReducible U) (sa : CompletelyReducible A)
    (hd : Dense {x : Λ | ∃ (v : Y) (g : Λ), x = g * F v * g⁻¹})
    (tr : ∀ v, (U (F v)).trace = (A (F v)).trace) :
    finrank k (invariantSpace A) ≤ finrank k (invariantSpace U) := by
  have eq : (fun x => (U x).trace) = (fun x => (A x).trace) := by
    refine Continuous.ext_on hd hu.matrix_trace ha.matrix_trace ?_
    rintro _ ⟨v,g,rfl⟩
    simp only [map_mul]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (A g) (A (F v)) (A g⁻¹),
      ← map_mul U g⁻¹ g, ← map_mul A g⁻¹ g, inv_mul_cancel, map_one, map_one, one_mul, one_mul,tr]
  obtain ⟨R,hR,h⟩ := CuspidalSteps.matrix_equiv CuspidalSteps.trace_equiv U A su sa
    (fun g => congrFun eq g)
  exact fixed_le R hR h

theorem trace_separates {Y : Type} (F : Y → Λ) (hu : Continuous U) (ha : Continuous A)
    (su : CompletelyReducible U) (sa : CompletelyReducible A)
    (dense : Dense {x : Λ | ∃ (v : Y) (g : Λ), x = g * F v * g⁻¹})
    (hj : J ⊂ (b.support : Set I)) (hd : Stable b J δ)
    (e : N →ₗ[k] (Fin d → k)) (he : Function.Injective e)
    (small : ∀ x ∈ invariantSpace U, ∃ y, FixedCenter (b.support : Set I) δ P y ∧ e y = x)
    (large : ∀ y, FixedCenter J δ P y → e y ∈ invariantSpace A) :
    ∃ v, (U (F v)).trace ≠ (A (F v)).trace := by
  by_contra! h
  exact (strict_growth b J δ U A hj hd e he small large).not_ge (trace_bound U A F hu ha su sa dense h)
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.trace_separates
