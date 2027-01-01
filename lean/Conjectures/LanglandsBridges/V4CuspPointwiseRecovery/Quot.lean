import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
import Conjectures.LanglandsBridges.BridgeV2CuspidalQuotientSection
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.QuotSimple

namespace CPR
open HFD.Cyclic

private theorem enumSum {A M : Type} [AddCommMonoid M] (R : Finset A) (F : A → M) :
    (∑ j, F (((Fintype.equivFin ↥R).symm j).val)) = ∑ g∈R, F g :=
  (Fintype.sum_equiv (Fintype.equivFin ↥R).symm _ (fun g => F g.val)
    (fun j => rfl)).trans (Finset.sum_coe_sort R F)

set_option maxHeartbeats 400000 in
theorem quot (A I : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (f : A → ℂ) (D : Subgroup A) (R : I → Finset A) (c : I → ℂ)
    (P : Z f →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (Z f)) (a : A → ℝ)
    (hn : f ≠ 0) (hf : ∀ g∈D, T g f = f) (he : ∀ i, ∑ g∈R i, T g f = c i • f)
    (hsm : ∀ h∈Z f, ∃ L : Subgroup A, IsOpen (L : Set A) ∧ IsCompact (L : Set A) ∧ ∀ g∈L, T g h = h)
    (hfd : ∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
      ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧ ∀ h, h∈V ↔ h∈Z f ∧ ∀ g∈L, T g h = h)
    (hp : ∀ x, x ≠ 0 → 0 < (P x x).re) (hs : ∀ x y, P x y = star (P y x))
    (ha : ∀ g, 0 < a g) (hb : ∀ g (x y u z : Z f), u.val = T g x.val → z.val = T g y.val →
      P u z = (a g : ℂ) * P x y) :
    ∃ h∈Z f, h ≠ 0 ∧ (∀ g∈D, T g h = h) ∧ (∀ i, ∑ g∈R i, T g h = c i • h) ∧
      ∀ v∈Z h, v ≠ 0 → Z v = Z h := by
  classical
  let ρ : Representation ℂ A (Z f) :=
    { toFun := fun g =>
        { toFun := fun h => ⟨T g h.val, stable f _ h.property g⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext
        intro x
        exact Subtype.ext (Tone x.val)
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        exact Subtype.ext (Tmul g h x.val) }
  let u : Z f := ⟨f,memZ f⟩
  have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hg : Submodule.span ℂ (Set.range fun g => ρ g u) = ⊤ := by
    apply Submodule.map_injective_of_injective (Z f).injective_subtype
    rw [Submodule.map_span, Submodule.map_top,Submodule.range_subtype, ← Set.range_comp]
    rfl
  obtain ⟨W,hW,hM,π,q,hq,hπ,hv,hir⟩ := simpleQuot ρ u hu hg
  have eq (g : A) (x y : Z f) (hy : y.val = T g x.val) : q y = π g (q x) := by
    rw [show y = ρ g x from Subtype.ext hy,hπ]
  have hj (g : A) (h : g ∈ D) : π g (q u) = q u := by
    rw [← hπ,show ρ g u = u from Subtype.ext (hf g h)]
  let n := fun i => Fintype.card ↥(R i)
  let p := fun i (j : Fin (n i)) => ((Fintype.equivFin ↥(R i)).symm j).val
  have hc (i : I) : ∑ j, π (p i j) (q u) = c i • q u := by
    rw [enumSum (R i) (fun g => π g (q u))]
    simp only [← hπ, ← map_sum, ← map_smul]
    apply congrArg q
    apply (Z f).injective_subtype
    rw [map_sum,map_smul]
    exact he i
  obtain ⟨s,_,_,_,_,_,hcyc,hne,hfix,heig⟩ :=
    Conjectures.LanglandsBridges.BridgeV2CuspidalQuotientSection A W I π
      (Z f) (Z f) q P a (q u) D n p c le_rfl
      (fun g h hh => stable f h hh g) hsm hfd hp hs ha hb hq eq hir hv hj hc
  let w := (s (q u)).val
  let Y := LinearMap.range ((Z f).subtype.comp s)
  have hw : w ∈ Y := ⟨q u,rfl⟩
  have hY : Z w = Y := hcyc w hw hne
  refine ⟨w,(s (q u)).property,hne,hfix,?_,?_⟩
  · intro i
    exact (enumSum (R i) (fun g => T g w)).symm.trans (heig i)
  · intro v hV hnV
    rw [hY] at hV ⊢
    exact hcyc v hV hnV

end CPR