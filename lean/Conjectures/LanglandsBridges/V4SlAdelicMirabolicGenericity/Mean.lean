import Mathlib

namespace MG

theorem mean (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (r : ℕ) :
    ∃ μ : ((Fin r → A) → ℂ) →ₗ[ℂ] ℂ, μ (fun _ => 1) = 1 ∧
      ∀ a f, μ (fun x => f (x+a)) = μ f := by
  classical
  letI : Algebra (ZMod p) A := ZMod.algebra _ _
  let X := Fin r → A
  let d := fun (t : X × (X → ℂ)) (x : X) => t.2 (x+t.1) - t.2 x
  let W := Submodule.span ℂ (Set.range d)
  have hn : (fun _ : X => (1 : ℂ)) ∉ W := by
    intro h
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    let Y := Submodule.span (ZMod p) (Prod.fst '' (c.support : Set (X × (X → ℂ))))
    haveI : Module.Finite (ZMod p) Y :=
      Module.Finite.span_of_finite _ (c.support.finite_toSet.image _)
    haveI : Finite Y := Module.finite_of_finite (ZMod p)
    letI := Fintype.ofFinite Y
    have hsum : (∑ x : Y, (1 : ℂ)) = 0 := by
      calc
        _ = ∑ x : Y, ∑ t ∈ c.support, c t * d t x.val := by
          apply Finset.sum_congr rfl
          intro x _
          simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            (congrFun hc x.val).symm
        _ = 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro t ht
          let a : Y := ⟨t.1, Submodule.subset_span ⟨t,ht,rfl⟩⟩
          simp only [← Finset.mul_sum, d, Finset.sum_sub_distrib]
          exact mul_eq_zero_of_right _ (sub_eq_zero.mpr <|
            Equiv.sum_comp (Equiv.addRight a) (fun x : Y => t.2 x.val))
    simpa using hsum
  obtain ⟨μ,hμ,h1⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℂ] ℂ) hn 1
  refine ⟨μ,h1,?_⟩
  intro a f
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact DFunLike.congr_fun hμ (⟨d (a,f),Submodule.subset_span ⟨(a,f),rfl⟩⟩ : W)

end MG
