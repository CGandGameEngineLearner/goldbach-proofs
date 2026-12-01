import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Order.Extension.Well
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# A submodule of a free module over a principal ideal domain is free (any rank)

Mathlib has this for modules of finite rank (`Submodule.nonempty_basis_of_pid`); the unit groups
`H_T^×` of a number field that occur in the Selmer module of Burns–Kurihara–Sano are subgroups of
free abelian groups of infinite rank (divisors). For the odd-prime Brumer–Stark statement
(Dasgupta–Kakde, *Ann. of Math.* 197 (2023), §3).

* `New.Submodule.free_of_finsupp`: a submodule of `ι →₀ R` is free;
* `New.Submodule.free_of_pid`: a submodule of a free module is free;
* `New.Module.free_of_injective`: a module that embeds in a free module is free;
* `New.exists_int_lift_of_free`: every homomorphism from a free abelian group to `ℤ/n` lifts
  to `ℤ`;
* `New.exists_int_lift_of_ker_of_range`: the same for an abelian group `D` with a homomorphism
  `f` to a free abelian group such that homomorphisms from `ker f` lift.

The proof is the classical one. Well-order `ι`. For `i : ι` let `a i` generate the ideal of the
`i`-th coefficients of the elements of `N` supported on `{j ≤ i}`, and let `p i` be such an
element with `i`-th coefficient `a i`. The `p i` with `a i ≠ 0` form a basis of `N`: they are
independent because the matrix of their coefficients is triangular with nonzero diagonal, and
they span by induction on the largest index of the support.
-/

namespace New

open Finsupp

section

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- The elements of `N` supported on `{j ≤ i}`. -/
def lowerSub [LinearOrder ι] (N : Submodule R (ι →₀ R)) (i : ι) : Submodule R (ι →₀ R) where
  carrier := {f | f ∈ N ∧ ∀ j, i < j → f j = 0}
  zero_mem' := ⟨N.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨N.add_mem hf.1 hg.1, fun j hj ↦ by
    rw [Finsupp.add_apply, hf.2 j hj, hg.2 j hj, add_zero]⟩
  smul_mem' := fun c f hf ↦ ⟨N.smul_mem c hf.1, fun j hj ↦ by
    rw [Finsupp.smul_apply, hf.2 j hj, smul_zero]⟩

/-- **A submodule of `ι →₀ R` is free**, `R` a principal ideal domain. -/
theorem Submodule.free_of_finsupp (N : Submodule R (ι →₀ R)) : Module.Free R N := by
  classical
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  have hwf : WellFounded ((· < ·) : ι → ι → Prop) := WellOrderingRel.isWellOrder.wf
  -- the ideal of leading coefficients at `i`, its generator and an element realising it
  let I : ι → Ideal R := fun i ↦ (lowerSub N i).map (Finsupp.lapply i)
  let a : ι → R := fun i ↦ Submodule.IsPrincipal.generator (I i)
  have hex : ∀ i, ∃ p : ι →₀ R, p ∈ lowerSub N i ∧ p i = a i := fun i ↦ by
    have h := Submodule.IsPrincipal.generator_mem (I i)
    obtain ⟨p, hp, hpi⟩ := (Submodule.mem_map).1 h
    exact ⟨p, hp, hpi⟩
  choose p hp hpa using hex
  let J : Type _ := {i : ι // a i ≠ 0}
  let v : J → N := fun i ↦ ⟨p i, (hp i).1⟩
  -- independence
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hne : (s.filter fun j ↦ g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ (fun j : J ↦ (j : ι)) hne
    have hi₀s : i₀ ∈ s := (Finset.mem_filter.1 hi₀).1
    have hg₀ : g i₀ ≠ 0 := (Finset.mem_filter.1 hi₀).2
    have h1 : (∑ j ∈ s, g j • (p j)) (i₀ : ι) = 0 := by
      have h2 := congrArg (fun x : N ↦ (x : ι →₀ R)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at h2
      have h3 : ∑ j ∈ s, g j • (v j : ι →₀ R) = ∑ j ∈ s, g j • p j := rfl
      rw [← h3, h2]
      rfl
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i₀ hi₀s] at h1
    · rw [Finsupp.smul_apply, smul_eq_mul, hpa] at h1
      exact (mul_ne_zero hg₀ i₀.2) h1
    · intro j hj hji
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases hgj : g j = 0
      · rw [hgj, zero_mul]
      · have hle : (j : ι) ≤ i₀ := hmax j (Finset.mem_filter.2 ⟨hj, hgj⟩)
        have hlt : (j : ι) < i₀ := lt_of_le_of_ne hle fun h ↦ hji (Subtype.ext h)
        rw [(hp j).2 _ hlt, mul_zero]
  -- spanning
  have hspan : ∀ i, ∀ f ∈ lowerSub N i, f ∈ Submodule.span R (Set.range fun j : J ↦ p j) := by
    intro i
    induction i using hwf.induction with
    | _ i ih =>
    intro f hf
    -- remove the `i`-th coefficient
    obtain ⟨g, hg, hgi, hfg⟩ : ∃ g ∈ lowerSub N i, g i = 0 ∧
        f - g ∈ Submodule.span R (Set.range fun j : J ↦ p j) := by
      by_cases hai : a i = 0
      · refine ⟨f, hf, ?_, by simp⟩
        have hmem : f i ∈ I i := Submodule.mem_map.2 ⟨f, hf, rfl⟩
        obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator (I i)).1 hmem
        rw [hk]
        change k • a i = 0
        rw [hai, smul_zero]
      · have hmem : f i ∈ I i := Submodule.mem_map.2 ⟨f, hf, rfl⟩
        obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator (I i)).1 hmem
        refine ⟨f - k • p i, (lowerSub N i).sub_mem hf ((lowerSub N i).smul_mem k (hp i)), ?_, ?_⟩
        · rw [Finsupp.sub_apply, Finsupp.smul_apply, hpa, hk]
          exact sub_self _
        · rw [sub_sub_cancel]
          exact Submodule.smul_mem _ k (Submodule.subset_span ⟨⟨i, hai⟩, rfl⟩)
    have hgspan : g ∈ Submodule.span R (Set.range fun j : J ↦ p j) := by
      by_cases hg0 : g = 0
      · rw [hg0]
        exact Submodule.zero_mem _
      · have hsupp : g.support.Nonempty := Finsupp.support_nonempty_iff.2 hg0
        set j := g.support.max' hsupp with hj
        have hjmem : j ∈ g.support := Finset.max'_mem _ _
        have hji : j < i := by
          rcases lt_trichotomy j i with h | h | h
          · exact h
          · rw [h] at hjmem
            exact absurd hgi (Finsupp.mem_support_iff.1 hjmem)
          · exact absurd (hg.2 j h) (Finsupp.mem_support_iff.1 hjmem)
        refine ih j hji g ⟨hg.1, fun l hl ↦ ?_⟩
        by_contra hgl
        exact absurd (Finset.le_max' _ l (Finsupp.mem_support_iff.2 hgl)) (not_le.2 hl)
    have : f = (f - g) + g := by abel
    rw [this]
    exact Submodule.add_mem _ hfg hgspan
  have hall : ∀ f ∈ N, f ∈ Submodule.span R (Set.range fun j : J ↦ p j) := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [hf0]
      exact Submodule.zero_mem _
    · have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.2 hf0
      refine hspan (f.support.max' hsupp) f ⟨hf, fun l hl ↦ ?_⟩
      by_contra hfl
      exact absurd (Finset.le_max' _ l (Finsupp.mem_support_iff.2 hfl)) (not_le.2 hl)
  have htop : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro ⟨f, hf⟩ -
    have h1 := hall f hf
    have h2 : Submodule.span R (Set.range fun j : J ↦ p j) =
        (Submodule.span R (Set.range v)).map N.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h2] at h1
    obtain ⟨x, hx, hxf⟩ := Submodule.mem_map.1 h1
    have : x = ⟨f, hf⟩ := Subtype.ext hxf
    rwa [this] at hx
  exact Module.Free.of_basis (Module.Basis.mk hli htop)

/-- **A module that embeds in a free module over a principal ideal domain is free.** -/
theorem Module.free_of_injective {M F : Type*} [AddCommGroup M] [Module R M] [AddCommGroup F]
    [Module R F] [Module.Free R F] (f : M →ₗ[R] F) (hf : Function.Injective f) :
    Module.Free R M := by
  let b := Module.Free.chooseBasis R F
  let e : M →ₗ[R] (Module.Free.ChooseBasisIndex R F →₀ R) := b.repr.toLinearMap.comp f
  have he : Function.Injective e := b.repr.injective.comp hf
  have := Submodule.free_of_finsupp (LinearMap.range e)
  exact Module.Free.of_equiv (LinearEquiv.ofInjective e he).symm

/-- **A submodule of a free module over a principal ideal domain is free.** -/
theorem Submodule.free_of_pid {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    (N : Submodule R F) : Module.Free R N :=
  Module.free_of_injective N.subtype N.injective_subtype

end

/-! ### Lifting homomorphisms to `ℤ/n` -/

/-- Every homomorphism from a free abelian group to `ℤ/n` lifts to `ℤ`. -/
theorem exists_int_lift_of_free {D : Type*} [AddCommGroup D] [Module.Free ℤ D] {n : ℕ} [NeZero n]
    (χ : D →+ ZMod n) : ∃ ψ : D →+ ℤ, ∀ d : D, ((ψ d : ℤ) : ZMod n) = χ d := by
  let b := Module.Free.chooseBasis ℤ D
  let ψ : D →ₗ[ℤ] ℤ := b.constr ℤ fun i ↦ ((χ (b i)).val : ℤ)
  have h : ((Int.castAddHom (ZMod n)).toIntLinearMap.comp ψ) = χ.toIntLinearMap := by
    refine b.ext fun i ↦ ?_
    simp [ψ]
  exact ⟨ψ.toAddMonoidHom, fun d ↦ congrArg (fun f : D →ₗ[ℤ] ZMod n ↦ f d) h⟩

/-- Lifting along an extension: if `f : D → F` has free image and the homomorphisms from `ker f`
to `ℤ/n` lift to `ℤ`, then so do those from `D`. -/
theorem exists_int_lift_of_ker_of_range {D F : Type*} [AddCommGroup D] [AddCommGroup F]
    [Module.Free ℤ F] (f : D →+ F) {n : ℕ} [NeZero n]
    (hker : ∀ χ : f.ker →+ ZMod n, ∃ ψ : f.ker →+ ℤ, ∀ d, ((ψ d : ℤ) : ZMod n) = χ d)
    (χ : D →+ ZMod n) : ∃ ψ : D →+ ℤ, ∀ d : D, ((ψ d : ℤ) : ZMod n) = χ d := by
  let fl : D →ₗ[ℤ] F := f.toIntLinearMap
  have hfree : Module.Free ℤ (LinearMap.range fl) := Submodule.free_of_pid _
  -- a section of `D → range f`
  obtain ⟨s, hs⟩ := Module.projective_lifting_property fl.rangeRestrict
    (LinearMap.id : LinearMap.range fl →ₗ[ℤ] LinearMap.range fl) fl.surjective_rangeRestrict
  have hsf : ∀ q : LinearMap.range fl, f (s q) = q := fun q ↦ by
    have := congrArg (fun g : LinearMap.range fl →ₗ[ℤ] LinearMap.range fl ↦ (g q : F)) hs
    exact this
  -- the retraction onto the kernel
  let r : D →+ f.ker :=
    { toFun := fun d ↦ ⟨d - s (fl.rangeRestrict d), by
        rw [AddMonoidHom.mem_ker, map_sub, hsf]
        exact sub_self _⟩
      map_zero' := by
        refine Subtype.ext ?_
        simp
      map_add' := fun d e ↦ by
        refine Subtype.ext ?_
        simp only [map_add, AddSubgroup.coe_add]
        abel }
  obtain ⟨ψ₁, hψ₁⟩ := hker (χ.comp f.ker.subtype)
  obtain ⟨ψ₂, hψ₂⟩ := exists_int_lift_of_free (D := LinearMap.range fl)
    (χ.comp s.toAddMonoidHom)
  refine ⟨ψ₁.comp r + ψ₂.comp fl.rangeRestrict.toAddMonoidHom, fun d ↦ ?_⟩
  rw [AddMonoidHom.add_apply, Int.cast_add]
  change ((ψ₁ (r d) : ℤ) : ZMod n) + ((ψ₂ (fl.rangeRestrict d) : ℤ) : ZMod n) = χ d
  rw [hψ₁, hψ₂]
  change χ (d - s (fl.rangeRestrict d)) + χ (s (fl.rangeRestrict d)) = χ d
  rw [← map_add, sub_add_cancel]

end New
