import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

/- Adapted from openai/math, lean/OAI/NumberTheory/ShaFiniteness/Twist/Fixer.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0.
   Modified for the verified seed definitions. Only the restriction fibers,
   finite orbit polynomial and subgroup recovery argument are used. -/
open OAI.NumberTheory.ShaFiniteness Polynomial
namespace OrbitFixerAux
variable {K : Amb} {g h : AutC}
lemma mem_fixer_iff : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

lemma embC_apply (x : K) : embC K g x = g x := rfl

lemma embC_eq : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC_apply, Subtype.forall]


lemma eval_rootsPoly (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = ∏ x ∈ S, (z - x) := by
  simp [rootsPoly, eval_prod]

lemma eval_rootsPoly_eq_zero (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = 0 ↔ z ∈ S := by
  simp [eval_rootsPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma map_rootsPoly {S T : Finset ℂ} {g : AutC}
    (h : ∀ z, z ∈ S ↔ g z ∈ T) :
    (rootsPoly S).map g.toRingHom = rootsPoly T := by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z => (h z).mp)
    (fun z hz => (h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _)
    (fun z _ => ?_)
  simp

lemma rootsPoly_coeff_mem (H : Subgroup AutC) (S : Finset ℂ)
    (hs : ∀ g ∈ H, ∀ z ∈ S, g z ∈ S) (i : ℕ) :
    (rootsPoly S).coeff i ∈ invariants H := by
  intro g hg
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z, fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P => P.coeff i) e

lemma le_fixer_invariants (H : Subgroup AutC) : H ≤ fixer (invariants H) :=
  fun _ hg _ hz => hz _ hg


end OrbitFixerAux
open OrbitFixerAux

theorem Conjectures.Bsd.ClosureShaFixerInvariants : (∀ (H : Subgroup OAI.NumberTheory.ShaFiniteness.AutC) (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K], OAI.NumberTheory.ShaFiniteness.fixer K ≤ H → OAI.NumberTheory.ShaFiniteness.fixer (OAI.NumberTheory.ShaFiniteness.invariants (H : Set OAI.NumberTheory.ShaFiniteness.AutC)) = H) := by
  intro H K _ h
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x : ℂ := pb.gen
  let s := {y | ∃ τ ∈ H, τ x = y}
  have hs : s.Finite := by
    apply (Set.finite_range (fun f : K →ₐ[ℚ] ℂ => f pb.gen)).subset
    rintro _ ⟨τ,_,rfl⟩
    exact ⟨embC K τ,rfl⟩
  let S := hs.toFinset
  have hc : ∀ τ ∈ H, ∀ z ∈ S, τ z ∈ S := by
    intro τ hτ z hz
    obtain ⟨σ,hσ,rfl⟩ := hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ*σ,H.mul_mem hτ hσ,rfl⟩
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx : g.toRingHom x ∈ S := by
    rw [← eval_rootsPoly_eq_zero, ← e, eval_map_apply, map_eq_zero,
      eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1,H.one_mem,rfl⟩
  obtain ⟨τ,hτ,eq⟩ := hs.mem_toFinset.mp hx
  have efg : embC K τ = embC K g := pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))
