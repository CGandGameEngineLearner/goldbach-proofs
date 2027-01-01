import Mathlib
namespace RF
theorem loc {D k : Type} [TopologicalSpace D] [Field k] [TopologicalSpace k] [T2Space k]
    (m : ℕ) (hm : 0 < m) (f : D → kˣ) (hf : ∀ g, f g ^ m = 1)
    (h : Continuous (fun g => (f g : k))) : IsLocallyConstant f := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let A := Set.range (fun z : rootsOfUnity m k => (z.val : k))
  have hA : A.Finite := Set.finite_range _
  have mem (g : D) : (f g : k) ∈ A := ⟨⟨f g,hf g⟩,rfl⟩
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun z => ?_
  have ho := ((hA.diff : (A \ {z.val}).Finite).isClosed.preimage h).isOpen_compl
  convert ho using 1
  ext x
  simp [Set.mem_diff,mem x,Units.ext_iff]

theorem descent {D L k : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CommGroup L] [TopologicalSpace L] [T2Space L] [Field k]
    (I : Subgroup D) [CompactSpace I] (u : I →* L) (hu : Continuous u) (hs : Function.Surjective u)
    (hc : ∀ i : I, u i = 1 → i.val ∈ (commutator D).topologicalClosure)
    (χ : D →* kˣ) (hl : IsLocallyConstant χ) :
    ∃ η : L →* kˣ, IsLocallyConstant η ∧ ∀ i : I, η (u i) = χ i.val := by
  have hk : (commutator D).topologicalClosure ≤ χ.ker :=
    closure_minimal (Group.Abelianization.commutator_le_ker χ) (hl.isClosed_fiber 1)
  have eq (i j : I) (h : u i = u j) : χ i.val = χ j.val := by
    apply div_eq_one.mp
    rw [← map_div]
    exact hk (hc (i/j) (by rw [map_div]; exact div_eq_one.mpr h))
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hu
  choose f hf using hs
  let η : L →* kˣ :=
    { toFun := fun x => χ (f x).val
      map_one' := hk (hc _ (hf 1))
      map_mul' := by
        intro x y
        rw [← map_mul]
        exact eq _ (f x * f y) (by rw [hf,map_mul,hf,hf]) }
  have hh (i : I) : η (u i) = χ i.val := eq _ _ (hf _)
  refine ⟨η,?_,hh⟩
  intro S
  rw [← hq.isOpen_preimage]
  rw [← Set.preimage_comp,show (η ∘ u) = fun i : I => χ i.val from funext hh]
  exact (hl S).preimage continuous_subtype_val
end RF