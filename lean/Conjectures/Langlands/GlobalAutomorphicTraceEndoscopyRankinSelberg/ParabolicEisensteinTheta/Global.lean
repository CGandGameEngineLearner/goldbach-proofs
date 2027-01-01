
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.SpecialHaar



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open MeasureTheory.Measure
open scoped Classical NNReal
namespace Haar
variable {G ι : Type} [Group G] [TopologicalSpace G]
  {L : ι → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {K : Subgroup G} {U : ∀ v, Subgroup (L v)}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Restricted product data. Single-place lifts need not be canonical. -/
structure Restricted (K : Subgroup G) (U : ∀ v, Subgroup (L v)) where
  level : Level K
  localLevel : ∀ v, Level (U v)
  loc : ∀ v, G →* L v
  integral : ∀ x, x ∈ K ↔ ∀ v, loc v x ∈ U v
  support : ∀ x, {v | loc v x ∉ U v}.Finite
  single : ∀ v, L v → G
  here : ∀ v x, loc v (single v x) = x
  away : ∀ v x w, w ≠ v → loc w (single v x) = 1

namespace Restricted
variable (R : Restricted K U)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem onto (v : ι) : K.map (R.loc v) = U v := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩; exact (R.integral p).mp hp v
  intro h
  refine ⟨R.single v x,(R.integral _).mpr ?_,R.here v x⟩
  intro w
  by_cases e : w = v
  · subst w; rw [R.here]; exact h
  rw [R.away v x w e]; exact (U w).one_mem

variable [∀ v, IsTopologicalGroup (L v)] [∀ v, LocallyCompactSpace (L v)]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def component (v : ι) : G →* ℝ≥0 := modularCharacter.comp (R.loc v)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem finite (p : G) : Function.HasFiniteMulSupport (fun v => R.component v p) :=
  (R.support p).subset (fun v h t => h (on_level (R.localLevel v) t))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def globalModulus : G →* ℝ≥0 where
  toFun p := ∏ᶠ v, R.component v p
  map_one' := finprod_eq_one_of_forall_eq_one fun v => map_one (R.component v)
  map_mul' p r := Eq.trans (finprod_congr fun v => map_mul (R.component v) p r)
    (finprod_mul_distrib (R.finite p) (R.finite r))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem at_single (v : ι) (x : L v) : R.globalModulus (R.single v x) = modularCharacter x := by
  change (∏ᶠ w, modularCharacter (R.loc w (R.single v x))) = _
  rw [finprod_eq_single _ v (fun w h => by rw [R.away _ _ _ h,map_one]),R.here]

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem singleton (v : ι) (x : L v) : modularCharacter (R.single v x) = modularCharacter x := by
  let a := R.single v x
  let J := conjugate K a
  let V := conjugate (U v) x
  have test (p : G) : p ∈ J ↔ R.loc v p ∈ V ∧ ∀ w, w ≠ v → R.loc w p ∈ U w := by
    rw [mem_conj,R.integral,mem_conj]
    simp only [map_mul,map_inv]
    constructor
    · intro h
      exact ⟨by simpa only [a,R.here] using h v,fun w e => by
        simpa only [a,R.away v x w e,inv_one,one_mul,mul_one] using h w⟩
    rintro ⟨h,t⟩ w
    by_cases e : w = v
    · subst w; simpa only [a,R.here] using h
    simpa only [a,R.away v x w e,inv_one,one_mul,mul_one] using t w e
  have j : J.map (R.loc v) = V := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ((test _).mp hp).1
    intro h
    refine ⟨R.single v y,(test _).mpr ⟨by rwa [R.here],?_⟩,R.here v y⟩
    intro w e; rw [R.away v y w e]; exact (U w).one_mem
  have e₁ : J ⊓ K = V.comap (R.loc v) ⊓ K := by
    ext p
    rw [Subgroup.mem_inf,test,Subgroup.mem_inf,Subgroup.mem_comap,R.integral]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,fun w _ => z.2 w⟩,z.2⟩⟩
  have e₂ : K ⊓ J = (U v).comap (R.loc v) ⊓ J := by
    ext p
    rw [Subgroup.mem_inf,test,Subgroup.mem_inf,Subgroup.mem_comap,R.integral,test]
    refine ⟨fun z => ⟨z.1 v,z.2⟩,fun z => ⟨fun w => ?_,z.2⟩⟩
    by_cases e : w = v
    · subst w; exact z.1
    exact z.2.2 w e
  have t := ratio R.level a
  rw [← Subgroup.inf_relIndex_right J K,e₁,Subgroup.inf_relIndex_right,
    Subgroup.relIndex_comap,R.onto,← Subgroup.inf_relIndex_right K J,e₂,
    Subgroup.inf_relIndex_right,Subgroup.relIndex_comap,j] at t
  exact mul_right_cancel₀ (show (V.relIndex (U v) : ℝ≥0) ≠ 0 by
    exact_mod_cast ((R.localLevel v).index_pos ((R.localLevel v).conj x)).ne')
    (t.trans (ratio (R.localLevel v) x).symm)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem multiplicative (p : G) : modularCharacter p = R.globalModulus p := by
  suffices ∀ s : Finset ι, ∀ x : G, (∀ v ∉ s, R.loc v x ∈ U v) →
      modularCharacter x = R.globalModulus x from
    this (R.support p).toFinset p (fun v h => by simpa using h)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x h
    have t (v) := h v (Finset.notMem_empty v)
    rw [on_level R.level ((R.integral _).mpr t)]
    exact (finprod_eq_one_of_forall_eq_one (f := fun v => R.component v x)
      (fun v => on_level (R.localLevel v) (t v))).symm
  | @insert v s _ ih =>
    intro x h
    let z := R.single v (R.loc v x)
    have sub : ∀ w ∉ s, R.loc w (z⁻¹*x) ∈ U w := by
      intro w t
      rw [map_mul,map_inv]
      by_cases e : w = v
      · subst w; rw [show R.loc v z = _ from R.here v _,inv_mul_cancel]; exact (U v).one_mem
      rw [show R.loc w z = 1 from R.away v _ w e,inv_one,one_mul]
      exact h w (by simp [e,t])
    calc
      modularCharacter x = modularCharacter (z*(z⁻¹*x)) := by rw [mul_inv_cancel_left]
      _ = R.globalModulus x := by
        rw [map_mul,ih _ sub,show modularCharacter z = R.globalModulus z from
          (R.singleton v _).trans (R.at_single v _).symm,← map_mul,mul_inv_cancel_left]

variable {n k : ℕ} (b : Shape n k) {F : ι → Type} [∀ v, Field (F v)]
  (ab : ∀ v, F v →*₀ ℝ≥0) (m : ∀ v, L v →* std b (F v))
  (localLaw : ∀ v (x : L v), modularCharacter x = productLaw b (ab v) (m v x))

include localLaw in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem global_formula (p : G) :
    Function.HasFiniteMulSupport (fun v => productLaw b (ab v) (m v (R.loc v p))) ∧
    modularCharacter p = ∏ᶠ v, productLaw b (ab v) (m v (R.loc v p)) := by
  simp_rw [← localLaw]
  exact ⟨R.finite p,R.multiplicative p⟩

include localLaw in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem half_formula (p : G) : (half modularCharacter p : ℂ) =
    Real.sqrt ((∏ᶠ v, productLaw b (ab v) (m v (R.loc v p)) : ℝ≥0) : ℝ) := by
  rw [half_eq,(R.global_formula b ab m localLaw p).2]

end Restricted
end Haar

end LFInfra.ParabolicEisensteinTheta
end
