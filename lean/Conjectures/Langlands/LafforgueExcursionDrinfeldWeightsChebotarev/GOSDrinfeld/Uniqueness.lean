
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Factor

/-! # Uniqueness of the factors by slicing an intertwiner -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module TensorProduct
variable {k G H U V X Y : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

def slice (X : Type*) [AddCommGroup X] [Module k X] (d : Dual k Y) :
    X ⊗[k] Y →ₗ[k] X := (TensorProduct.rid k X).toLinearMap.comp (d.lTensor X)

@[simp] theorem slice_tmul (d : Dual k Y) (x : X) (y : Y) :
    slice X d (x ⊗ₜ[k] y) = d y • x := rfl

theorem slice_detects [FiniteDimensional k X] [FiniteDimensional k Y]
    (t : X ⊗[k] Y) (ht : t ≠ 0) : ∃ d : Dual k Y, slice X d t ≠ 0 := by
  by_contra! h
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k ht
  obtain ⟨z, rfl⟩ := (dualDistribEquiv k X Y).surjective f
  suffices hz : dualDistribEquiv k X Y z t = 0 from zero_ne_one (hz.symm.trans hf)
  clear hf
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul l d =>
    have he : dualDistribEquiv k X Y (l ⊗ₜ[k] d) = l.comp (slice X d) := by
      ext x y
      change dualDistribEquiv k X Y (l ⊗ₜ[k] d) (x ⊗ₜ[k] y) = l.comp (slice X d) (x ⊗ₜ[k] y)
      rw [dualDistribEquiv_tmul_tmul, LinearMap.comp_apply, slice_tmul, map_smul,
        smul_eq_mul]
    rw [he, LinearMap.comp_apply, h, map_zero]

variable {ρ : Representation k G U} {σ : Representation k H V}
  {α : Representation k G X} {β : Representation k H Y}

theorem slice_action (d : Dual k Y) (g : G) (t : X ⊗[k] Y) :
    slice X d (box α β (g, 1) t) = α g (slice X d t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]

def slicedMap (e : (box ρ σ).Equiv (box α β)) (d : Dual k Y) (v : V) :
    IntertwiningMap ρ α where
  toLinearMap := (slice X d).comp
    (e.toLinearMap.comp ((TensorProduct.mk k U V).flip v))
  isIntertwining' g := by
    apply LinearMap.ext
    intro u
    have h := IntertwiningMap.isIntertwining (box ρ σ) (box α β) e.toIntertwiningMap (g, 1) (u ⊗ₜ[k] v)
    simp only [box_apply, map_one, one_apply_eq_self] at h
    exact (congrArg (slice X d) h).trans (slice_action d g _)

theorem left_unique [FiniteDimensional k X] [FiniteDimensional k Y]
    [IsIrreducible ρ] [IsIrreducible σ] [IsIrreducible α]
    (e : (box ρ σ).Equiv (box α β)) : Nonempty (ρ.Equiv α) := by
  have := irred_nontrivial ρ
  have := irred_nontrivial σ
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hn : u ⊗ₜ[k] v ≠ 0 := by
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one k hv
    intro h
    apply hu
    simpa [hl] using congrArg (slice U l) h
  obtain ⟨d, hd⟩ := slice_detects _ ((map_ne_zero_iff e.toLinearEquiv
    e.toLinearEquiv.injective).mpr hn)
  have hne : slicedMap e d v ≠ 0 := fun h => hd (DFunLike.congr_fun h u)
  exact ⟨(slicedMap e d v).ofBijective
    ((IsIrreducible.bijective_or_eq_zero _).resolve_right hne)⟩

def swapIso (e : (box ρ σ).Equiv (box α β)) : (box σ ρ).Equiv (box β α) :=
  Representation.Equiv.mk
    (((TensorProduct.comm k V U).trans e.toLinearEquiv).trans (TensorProduct.comm k X Y))
    (fun g => LinearMap.ext fun t => by
      change TensorProduct.comm k X Y (e.toIntertwiningMap
        (TensorProduct.comm k V U (box σ ρ g t))) =
        box β α g (TensorProduct.comm k X Y (e.toIntertwiningMap (TensorProduct.comm k V U t)))
      rw [box_swap, IntertwiningMap.isIntertwining, box_swap, Prod.swap_swap])

theorem unique_factors [FiniteDimensional k X] [FiniteDimensional k Y]
    [IsIrreducible ρ] [IsIrreducible σ] [IsIrreducible α] [IsIrreducible β]
    (e : (box ρ σ).Equiv (box α β)) :
    Nonempty (ρ.Equiv α) ∧ Nonempty (σ.Equiv β) :=
  ⟨left_unique e, left_unique (swapIso e)⟩

def boxIso (e : ρ.Equiv α) (f : σ.Equiv β) : (box ρ σ).Equiv (box α β) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv)
    (fun g => by
      ext u v
      change e.toIntertwiningMap (ρ g.1 u) ⊗ₜ[k] f.toIntertwiningMap (σ g.2 v) =
        α g.1 (e.toIntertwiningMap u) ⊗ₜ[k] β g.2 (f.toIntertwiningMap v)
      rw [IntertwiningMap.isIntertwining, IntertwiningMap.isIntertwining])

end LanglandsGaloisGeo.GOSDrinfeld
