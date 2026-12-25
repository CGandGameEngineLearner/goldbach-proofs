import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

open Conjectures.Bsd.UpperAirMidV1.SquareLensRect

private lemma rankOn {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (q : V →ₗ[K] W) (U : Submodule K V) :
    Module.finrank K (U.map q) + Module.finrank K (U ⊓ LinearMap.ker q : Submodule K V) =
      Module.finrank K U := by
  have h := (q.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← U.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

theorem Conjectures.Bsd.UpperAmLensProjectorSized : (Conjectures.Bsd.UpperAirMidV1.SquareLensRect.AmLensProjectorSized) := by
  unfold AmLensProjectorSized
  constructor
  · intro K V _ _ _ _ p U W hp
    let q : V →ₗ[K] V := LinearMap.id - p
    have e (x : V) : p (p x) = p x := DFunLike.congr_fun hp x
    have mem (x : V) : x ∈ LinearMap.range p ↔ p x = x := by
      constructor
      · rintro ⟨a,rfl⟩
        exact e a
      · exact fun h => ⟨x,h⟩
    have inc : U ⊓ LinearMap.range p ≤ U.map p :=
      fun x hx => ⟨x,hx.1,(mem x).mp hx.2⟩
    have eq : U ⊓ U.map p = U ⊓ LinearMap.range p :=
      le_antisymm (inf_le_inf_left _ LinearMap.map_le_range) (le_inf inf_le_left inc)
    have pq (x : V) : p (q x) = 0 := by simp [q,e]
    have image : LinearMap.range q = LinearMap.ker p := by
      ext x
      rw [LinearMap.mem_ker]
      exact ⟨by rintro ⟨a,rfl⟩; exact pq a,fun h => ⟨x,by simp [q,h]⟩⟩
    have kernel : LinearMap.ker q = LinearMap.range p := by
      ext x
      rw [LinearMap.mem_ker,mem]
      change x - p x = 0 ↔ _
      rw [sub_eq_zero,eq_comm]
    refine ⟨e,mem,inc,eq,?_,?_,image,kernel,?_,?_,?_⟩
    · intro h
      apply le_antisymm
      · rintro _ ⟨x,hx,rfl⟩
        rwa [(mem x).mp (h hx)]
      · exact fun x hx => ⟨x,hx,(mem x).mp (h hx)⟩
    · change q.comp q = q
      apply LinearMap.ext
      intro x
      change q x - p (q x) = q x
      rw [pq,sub_zero]
    · have rank := rankOn q U
      rw [kernel,← eq] at rank
      have h := Submodule.finrank_mono (show U ⊓ U.map p ≤ U.map p from inf_le_right)
      dsimp [q] at rank
      omega
    · intro x hx
      refine Submodule.mem_sup.mpr ⟨p x,⟨x,hx,rfl⟩,q x,⟨x,hx,rfl⟩,?_⟩
      change p x + (x - p x) = x
      abel
    · apply eq_bot_iff.mpr
      intro x hx
      have h1 := (mem x).mp (LinearMap.map_le_range hx.1)
      have h2 : x ∈ LinearMap.range q := LinearMap.map_le_range hx.2
      rw [image, LinearMap.mem_ker] at h2
      rw [h1.symm.trans h2]
      exact Submodule.zero_mem _
  · intro K V W _ _ _ _ _ _ _ a b μ k j P Q U
    constructor
    · intro l r hl h hr
      rw [LinearMap.range_prodMap,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,
        Nat.cast_add,P.rank_eq _ _ hl h hr,Q.rank_eq _ _ hl h hr,add_mul]
    · intro l r hl h hr
      rw [← P.rank_eq l r hl h hr]
      exact_mod_cast Submodule.finrank_mono (LinearMap.map_le_range (p := U) (f := P.slice l r))
