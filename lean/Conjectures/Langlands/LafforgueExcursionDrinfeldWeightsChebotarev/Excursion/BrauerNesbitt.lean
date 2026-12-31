
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Character
open Module LinearMap
open scoped MonoidAlgebra

noncomputable section
namespace LFInfra.Excursion

namespace Brauer
variable {K R M N : Type*} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section
variable [IsSemisimpleModule R M] [IsSemisimpleModule R N]

private lemma prod_ss : IsSemisimpleModule R (M × N) := by
  let p : Bool → Submodule R (M × N) := fun i =>
    if i then range (inl R M N) else range (inr R M N)
  apply isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p)
  · intro i
    cases i <;> exact IsSemisimpleModule.range _
  · rw [iSup_bool_eq, eq_top_iff]
    rintro ⟨x,y⟩ _
    exact Submodule.mem_sup.mpr ⟨(x,0), ⟨x,rfl⟩, (0,y), ⟨y,rfl⟩, by simp⟩

/-- A nonzero map exhibits a common nonzero direct summand. -/
private lemma common (f : M →ₗ[R] N) (hf : f ≠ 0) :
    ∃ (P U : Submodule R M) (Q V : Submodule R N),
      IsCompl P U ∧ IsCompl Q V ∧ Nontrivial P ∧ Nonempty (P ≃ₗ[R] Q) := by
  obtain ⟨P,hP⟩ := exists_isCompl (ker f)
  obtain ⟨V,hV⟩ := exists_isCompl (range f)
  let e := (Submodule.quotientEquivOfIsCompl _ P hP).symm.trans f.quotKerEquivRange
  have : Nontrivial (range f) := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => hf (range_eq_bot.mp h))
  exact ⟨P, ker f, range f, V, hP.symm, hV, e.symm.injective.nontrivial, ⟨e⟩⟩
end

variable (K) [Module K M] [Module K N] [IsScalarTower K R M] [IsScalarTower K R N]

def character (M : Type*) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    (r : R) : K := trace K M (Module.toModuleEnd K (S := R) M r)

private lemma iso_char (e : M ≃ₗ[R] N) (r : R) : character K M r = character K N r := by
  unfold character
  rw [← trace_conj' _ (e.restrictScalars K)]
  congr 1
  ext x
  change e (r • e.symm x) = r • x
  rw [map_smul, e.apply_symm_apply]

variable [Module.Finite K M] [Module.Finite K N]

private lemma prod_char (r : R) :
    character K (M × N) r = character K M r + character K N r :=
  trace_prodMap' (Module.toModuleEnd K M r) (Module.toModuleEnd K N r)

private lemma separate [IsSemisimpleModule R M] [IsSemisimpleModule R N] (h : ∀ f : M →ₗ[R] N, f = 0) (k : ∀ f : N →ₗ[R] M, f = 0) :
    ∃ r : R, Module.toModuleEnd K M r = 1 ∧ Module.toModuleEnd K N r = 0 := by
  let : IsSemisimpleModule R (M × N) := prod_ss
  let : Module.Finite (End R (M × N)) (M × N) :=
    Module.Finite.of_restrictScalars_finite K _ _
  let p : End (End R (M × N)) (M × N) := {
    toFun := fun z => (z.1, 0)
    map_add' := by simp
    map_smul' := by
      intro f z
      have a := LinearMap.congr_fun (h ((snd R M N) ∘ₗ f ∘ₗ inl R M N)) z.1
      have b := LinearMap.congr_fun (k ((fst R M N) ∘ₗ f ∘ₗ inr R M N)) z.2
      change (f (z.1, 0)).2 = 0 at a
      change (f (0, z.2)).1 = 0 at b
      change ((f z).1, 0) = f (z.1, 0)
      have d : f z = f (z.1,0) + f (0,z.2) := by rw [← map_add]; simp
      rw [d]
      exact Prod.ext (by simp [b]) a.symm }
  obtain ⟨r,hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) p
  exact ⟨r, LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun hr (x,0)),
    LinearMap.ext fun y => congrArg Prod.snd (LinearMap.congr_fun hr (0,y))⟩


variable [CharZero K]

private lemma dim_eq (h : ∀ r : R, character K M r = character K N r) :
    finrank K M = finrank K N := by
  specialize h 1
  rw [character, character, map_one (Module.toModuleEnd K (S := R) M), map_one (Module.toModuleEnd K (S := R) N), trace_one, trace_one] at h
  exact_mod_cast h

variable [IsSemisimpleModule R M] [IsSemisimpleModule R N]

/-- Density separates disjoint constituents. Cancel a common summand and iterate. -/
theorem iso_of_character (h : ∀ r : R, character K M r = character K N r) :
    Nonempty (M ≃ₗ[R] N) := by
  generalize hd : finrank K M = n
  induction n using Nat.strong_induction_on generalizing M N with
  | ind n ih =>
    by_cases hm : finrank K M = 0
    · have := finrank_zero_iff.mp hm
      have := finrank_zero_iff.mp ((dim_eq K h).symm.trans hm)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    have aux : ∃ (P U : Submodule R M) (Q V : Submodule R N),
        IsCompl P U ∧ IsCompl Q V ∧ Nontrivial P ∧ Nonempty (P ≃ₗ[R] Q) := by
      by_cases a : ∀ f : M →ₗ[R] N, f = 0
      · by_cases b : ∀ f : N →ₗ[R] M, f = 0
        · obtain ⟨r,hr,hs⟩ := separate K a b
          specialize h r
          simp [character, hr, hs, hm] at h
        · push Not at b
          obtain ⟨f,hf⟩ := b
          obtain ⟨Q,V,P,U,hq,hp,nt,⟨e⟩⟩ := common f hf
          exact ⟨P,U,Q,V,hp,hq,e.injective.nontrivial,⟨e.symm⟩⟩
      · push Not at a
        obtain ⟨f,hf⟩ := a
        exact common f hf
    obtain ⟨P,U,Q,V,hp,hq,nt,⟨e⟩⟩ := aux
    have : Module.Finite K P := inferInstanceAs (Module.Finite K (P.restrictScalars K))
    have : Module.Finite K U := inferInstanceAs (Module.Finite K (U.restrictScalars K))
    have : Module.Finite K Q := inferInstanceAs (Module.Finite K (Q.restrictScalars K))
    have : Module.Finite K V := inferInstanceAs (Module.Finite K (V.restrictScalars K))
    let m := P.prodEquivOfIsCompl U hp
    let l := Q.prodEquivOfIsCompl V hq
    have hlt : finrank K U < n := by
      rw [← hd, ← (m.restrictScalars K).finrank_eq, finrank_prod]
      exact Nat.lt_add_of_pos_left (finrank_pos (R := K) (M := P))
    have ht (r : R) : character K U r = character K V r := by
      have H := h r
      rw [← iso_char K m, ← iso_char K l, prod_char, prod_char, iso_char K e] at H
      exact add_left_cancel H
    obtain ⟨u⟩ := ih _ hlt ht rfl
    exact ⟨m.symm.trans ((e.prodCongr u).trans l)⟩

end Brauer

variable {K G V W : Type*} [Field K] [CharZero K] [Monoid G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- Brauer–Nesbitt over any characteristic-zero field, for arbitrary monoids. -/
theorem brauerNesbitt (ρ : Representation K G V) (σ : Representation K G W)
    [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    (h : ∀ g, ρ.character g = σ.character g) : Nonempty (ρ.Equiv σ) := by
  have hv := ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  have hw := σ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  have ht (r : K[G]) : trace K V (ρ.asAlgebraHom r) = trace K W (σ.asAlgebraHom r) := by
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]; exact h g
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  let : Module K[G] V := Module.compHom V ρ.asAlgebraHom.toRingHom
  let : Module K[G] W := Module.compHom W σ.asAlgebraHom.toRingHom
  have : IsSemisimpleModule K[G] V := hv
  have : IsSemisimpleModule K[G] W := hw
  have : IsScalarTower K K[G] V := ⟨fun a b x => by
    change ρ.asAlgebraHom (a • b) x = a • ρ.asAlgebraHom b x
    rw [map_smul]; rfl⟩
  have : IsScalarTower K K[G] W := ⟨fun a b x => by
    change σ.asAlgebraHom (a • b) x = a • σ.asAlgebraHom b x
    rw [map_smul]; rfl⟩
  obtain ⟨e⟩ := Brauer.iso_of_character K (M := V) (N := W) (R := K[G]) ht
  refine ⟨.mk (e.restrictScalars K) fun g => LinearMap.ext fun x => ?_⟩
  have H := e.map_smul (MonoidAlgebra.of K G g) x
  change e (ρ.asAlgebraHom _ x) = σ.asAlgebraHom _ (e x) at H
  rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of] at H
  exact H

/-- In particular the multiplicity spaces for every split simple test agree. -/
theorem multiplicitySpaces {U : Type*} [AddCommGroup U] [Module K U]
    (τ : Representation K G U) (ρ : Representation K G V) (σ : Representation K G W)
    [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    (h : ∀ g, ρ.character g = σ.character g) :
    Nonempty (τ.IntertwiningMap ρ ≃ₗ[K] τ.IntertwiningMap σ) := by
  obtain ⟨e⟩ := brauerNesbitt ρ σ h
  exact ⟨{
    toFun := fun f => e.toIntertwiningMap.comp f
    invFun := fun f => e.symm.toIntertwiningMap.comp f
    left_inv := fun f => by
      ext x
      exact e.toLinearEquiv.symm_apply_apply (f x)
    right_inv := fun f => by
      ext x
      exact e.toLinearEquiv.apply_symm_apply (f x)
    map_add' := fun f g => by
      ext x
      exact e.toLinearEquiv.map_add (f x) (g x)
    map_smul' := fun c f => by
      ext x
      exact e.toLinearEquiv.map_smul c (f x) }⟩

end LFInfra.Excursion
