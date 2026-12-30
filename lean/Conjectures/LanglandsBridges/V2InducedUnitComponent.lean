import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.V2InducedUnitComponent : (by
  classical
  exact
    ∀ (k D V W : Type) [Field k] [Group D] [Finite D]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (r : Representation k D V) (s : Representation k D W)
      (E : (D → V) ≃ₗ[k] (D → W)),
      (∀ a : D → k, ∀ f, E (fun i => a i • f i) = fun i => a i • E f i) →
      (∀ g f, E (fun i => r g (f (g⁻¹*i))) = fun i => s g (E f (g⁻¹*i))) →
      ∃! u : V ≃ₗ[k] W, ∀ f i, E f i = s i (u (r i⁻¹ (f i)))) := by
  classical
  intro k D V W _ _ _ _ _ _ _ r s E hm hg
  let u : V →ₗ[k] W := {
    toFun := fun v => E (fun _ => v) 1
    map_add' := fun v w => congrFun (E.map_add (fun _ => v) (fun _ => w)) 1
    map_smul' := fun c v => congrFun (E.map_smul c (fun _ => v)) 1 }
  have dep (f : D → V) (i : D) : E f i = E (fun _ => f i) i := by
    let a (j : D) : k := if j = i then 1 else 0
    have e : (fun j => a j • f j) = (fun j => a j • f i) := by
      funext j
      by_cases hj : j = i <;> simp [a,hj]
    have h := congrFun (congrArg E e) i
    rw [hm,hm] at h
    simpa [a] using h
  have hu (f : D → V) (i : D) : E f i = s i (u (r i⁻¹ (f i))) := by
    have h := congrFun (hg i (fun _ => r i⁻¹ (f i))) i
    rw [dep]
    change _ = s i (E (fun _ => r i⁻¹ (f i)) 1)
    simpa only [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,inv_mul_cancel] using h
  have bu : Function.Bijective u := by
    constructor
    · intro v w h
      have e : E (fun j => r j v) = E (fun j => r j w) := by
        funext i
        rw [hu,hu]
        simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,one_apply_eq_self,h]
      simpa using congrFun (E.injective e) 1
    · intro w
      obtain ⟨f,hf⟩ := E.surjective (fun _ => w)
      exact ⟨f 1,(dep f 1).symm.trans (congrFun hf 1)⟩
  refine ⟨LinearEquiv.ofBijective u bu,hu,?_⟩
  intro v hv
  ext x
  have h := hv (fun _ => x) 1
  simpa [u] using h.symm
