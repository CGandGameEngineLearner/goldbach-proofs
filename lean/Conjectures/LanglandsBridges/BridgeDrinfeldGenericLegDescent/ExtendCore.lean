import Mathlib

namespace GD
open Polynomial

theorem transfer {k L D R : Type} [Field k] [Field L] [Field D] [CommRing R]
    [Nontrivial R] [Algebra k L] [Algebra k D] [Algebra k R] [Algebra D R]
    [IsScalarTower k D R] (χ : L →ₐ[k] R) {t a : L}
    (ha : IsAlgebraic (Algebra.adjoin k {t}) a) :
    IsAlgebraic (Algebra.adjoin D {χ t}) (χ a) := by
  let A := Algebra.adjoin k ({t} : Set L)
  let B := Algebra.adjoin D ({χ t} : Set R)
  have hm : A ≤ (B.restrictScalars k).comap χ := by
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    exact Algebra.subset_adjoin (s := ({χ t} : Set R)) (Set.mem_singleton _)
  let f : A →+* B := ((χ.comp A.val).codRestrict (B.restrictScalars k)
    (fun x => hm x.property)).toRingHom
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (χ.injective (congrArg (fun b : B => b.val) h))
  exact ha.ringHom_of_comp_eq f χ.toRingHom hf rfl

theorem inj {D R Ω : Type} [Field D] [CommRing R] [IsDomain R] [Field Ω]
    [Algebra D R] [Algebra D Ω] (f : R →ₐ[D] Ω) (t : R)
    (ht : Transcendental D (f t)) (ha : ∀ x : R, IsAlgebraic (Algebra.adjoin D {t}) x) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra h
  obtain ⟨a,ha',b,hb⟩ := (ha x).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero h)
  have hz : f a.val = 0 := by
    change f (algebraMap (Algebra.adjoin D {t}) R a) = 0
    rw [hb,map_mul,hx,zero_mul]
  have hm := (le_of_eq (Algebra.adjoin_singleton_eq_range_aeval D t)) a.property
  obtain ⟨p,hp⟩ := hm
  change aeval t p = a.val at hp
  have hp' : aeval (f t) p = 0 := by
    rw [aeval_algHom_apply,hp,hz]
  have hp0 : p = 0 := (transcendental_iff_injective.mp ht) (hp'.trans (map_zero _).symm)
  exact ha' (Subtype.ext (hp.symm.trans (by rw [hp0,map_zero] <;> rfl)))

theorem extend_map {D R Ω : Type} [Field D] [CommRing R] [IsDomain R] [Field Ω]
    [Algebra D R] [Algebra D Ω] [IsAlgClosed Ω] (f : R →ₐ[D] Ω)
    (hf : Function.Injective f) (ha : ∀ z : Ω, IsAlgebraic f.range z)
    (v : R ≃ₐ[D] R) :
    ∃ g : Ω ≃ₐ[D] Ω, ∀ a, g (f a) = f (v a) := by
  let e := AlgEquiv.ofInjective f hf
  let w := e.symm.trans (v.trans e)
  haveI : IsAlgClosure f.range Ω := ⟨inferInstance,⟨ha⟩⟩
  let γ := IsAlgClosure.equivOfEquiv Ω Ω w.toRingEquiv
  have hγ (a : f.range) : γ a.val = (w a).val :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω w.toRingEquiv a
  have hD (d : D) : γ (algebraMap D Ω d) = algebraMap D Ω d := by
    have hh := hγ (algebraMap D f.range d)
    rw [w.commutes] at hh
    exact hh
  refine ⟨{ γ with commutes' := hD },fun a => ?_⟩
  have hh := hγ (e a)
  simp only [w, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at hh
  exact hh

end GD


namespace GD

open scoped TensorProduct

set_option maxHeartbeats 400000 in
theorem lift_one {C D L Ω : Type} [Field C] [Field D] [Field L] [Field Ω]
    [Algebra C D] [Algebra C L] [Algebra C Ω] [Algebra D Ω] [IsScalarTower C D Ω]
    [IsAlgClosed Ω] [IsDomain (D ⊗[C] L)] (u : L →ₐ[C] Ω) (t : L)
    (hL : ∀ a : L, IsAlgebraic (Algebra.adjoin C {t}) a)
    (ht : Transcendental D (u t)) (hΩ : ∀ z : Ω, IsAlgebraic (Algebra.adjoin D {u t}) z)
    (v : L ≃ₐ[C] L) : ∃ g : Ω ≃ₐ[D] Ω, ∀ z : L, g (u z) = u (v z) := by
  let χ : L →ₐ[C] D ⊗[C] L := Algebra.TensorProduct.includeRight
  let f : D ⊗[C] L →ₐ[D] Ω := AlgHom.liftEquiv C D L Ω u
  have he (a : L) : f (χ a) = u a := by
    change (1 : D) • u a = _
    rw [one_smul]
  let A := Algebra.adjoin D ({χ t} : Set (D ⊗[C] L))
  have hf : Function.Injective f := by
    refine inj f (χ t) (by rwa [he]) ?_
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact isAlgebraic_zero
    | add _ _ hp hq => exact hp.add hq
    | tmul d a =>
      let d' : A := ⟨algebraMap D (D ⊗[C] L) d, A.algebraMap_mem d⟩
      have hd : (d ⊗ₜ[C] a) = algebraMap A (D ⊗[C] L) d' * χ a := by
        change (d ⊗ₜ[C] a) = (d ⊗ₜ[C] (1 : L)) * ((1 : D) ⊗ₜ[C] a)
        simp
      rw [hd]
      exact (isAlgebraic_algebraMap d').mul (transfer χ (D := D) (hL a))
  have hr : Algebra.adjoin D ({u t} : Set Ω) ≤ f.range := by
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr ⟨χ t, he t⟩
  let w : (D ⊗[C] L) ≃ₐ[D] D ⊗[C] L :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) v
  obtain ⟨g,hg⟩ := extend_map f hf (fun z => (hΩ z).tower_top_of_subalgebra_le hr) w
  refine ⟨g,fun z => ?_⟩
  have hw : w (χ z) = χ (v z) := rfl
  rw [← he z, hg, hw, he]

end GD
