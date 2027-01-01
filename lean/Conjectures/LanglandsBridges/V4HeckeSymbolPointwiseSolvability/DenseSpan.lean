import Mathlib

namespace HSS.Density

set_option maxHeartbeats 400000 in
theorem jacobi (M : Type) [AddCommGroup M] [Module ℂ M]
    (R : Type) [Ring R] [Algebra ℂ R] [Module R M] [IsScalarTower ℂ R M] [IsSimpleModule R M]
    (v : M) (hv : v ≠ 0)
    (U : Submodule ℂ M) [FiniteDimensional ℂ U]
    (hu : ∀ e : Module.End R M, e v ∈ U)
    (T : Module.End ℂ M) (s : Finset M) :
    ∃ r : R, ∀ m ∈ s, T m = r • m := by
  classical
  let eval : Module.End R M →ₗ[ℂ] M :=
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective (eval.codRestrict U hu) := by
    intro a b h
    have e : a v = b v := congrArg Subtype.val h
    ext x
    obtain ⟨r, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hv x
    change a (r • v) = b (r • v)
    rw [map_smul, map_smul, e]
  letI : Module.Finite ℂ (Module.End R M) := Module.Finite.of_injective _ hi
  have surj : Function.Surjective (algebraMap ℂ (Module.End R M)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
  let t : Module.End (Module.End R M) M :=
    { toFun := T
      map_add' := fun _ _ => map_add T _ _
      map_smul' := by
        intro r x
        obtain ⟨c,rfl⟩ := surj r
        change T (c • x) = c • T x
        exact map_smul T c x }
  exact jacobson_density t s
end HSS.Density



namespace HSS.Density

theorem uniform {A W H : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (T : A → W) (L : H →ₗ[ℂ] W)
    (h : ∀ φ, L φ ∈ Submodule.span ℂ (Set.range T)) :
    ∃ (m : ℕ) (b : Fin m → A), ∀ φ : H, ∃ z : Fin m → ℂ,
      ∑ j, z j • T (b j) = L φ := by
  classical
  have hl : LinearMap.range L ≤ Submodule.span ℂ (Set.range T) := by
    rintro _ ⟨φ,rfl⟩
    exact h φ
  rw [Submodule.span_range_eq_iSup] at hl
  have hc := (Submodule.fg_iff_compact (LinearMap.range L)).mp Submodule.FG.of_finite
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (fun i => Submodule.span ℂ {T i}) hl
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun j => (e j).val, fun φ => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  apply le_trans hs _ (LinearMap.mem_range_self L φ)
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  rw [Submodule.span_singleton_le_iff_mem]
  apply Submodule.subset_span
  exact ⟨e.symm ⟨i,hi⟩, by simp⟩

end HSS.Density




namespace HSS.Density

set_option maxHeartbeats 400000 in
theorem denseSpan {M V A : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [Group A] (ρ : A →* Module.End ℂ M)
    (h : M) (hne : h ≠ 0) (U : Submodule ℂ M) [FiniteDimensional ℂ U]
    (hs : ∀ e : Module.End ℂ M, (∀ a v, ρ a (e v) = e (ρ a v)) → e h ∈ U)
    (hir : ∀ v : M, v ≠ 0 → ∀ w : M, w ∈ Submodule.span ℂ (Set.range fun a => ρ a v))
    (j : V →ₗ[ℂ] M) (hj : Function.Injective j) :
    ∃ (m : ℕ) (b : Fin m → A), ∀ φ : V →ₗ[ℂ] ℂ, ∃ z : Fin m → ℂ,
      ∀ v, (∑ i, z i • ρ (b i) (j v)) = φ v • h := by
  classical
  let R := Algebra.adjoin ℂ (Set.range ρ)
  have hρ : ∀ a : A, ρ a ∈ R := fun a => Algebra.subset_adjoin (Set.mem_range_self a)
  letI : IsSimpleModule R M := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨⟨⟨h,0,hne⟩⟩,?_⟩
    intro v hv w
    let ev : R →ₗ[ℂ] M :=
      { toFun := fun x => x.val v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw : w ∈ LinearMap.range ev := by
      refine (Submodule.span_le.mpr ?_) (hir v hv w)
      rintro _ ⟨a,rfl⟩
      exact ⟨⟨ρ a,hρ a⟩,rfl⟩
    exact hw
  have hu : ∀ e : Module.End R M, e h ∈ U := by
    intro e
    apply hs (e.restrictScalars ℂ)
    intro a v
    exact (map_smul e (⟨ρ a,hρ a⟩ : R) v).symm
  let L : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] M) :=
    { toFun := fun φ => φ.smulRight h
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [mul_smul] }
  let f := fun a => (ρ a).comp j
  have hL : ∀ φ, L φ ∈ Submodule.span ℂ (Set.range f) := by
    intro φ
    obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
    let T := (L φ).comp p
    obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℂ) (M := V)
    obtain ⟨r,hr⟩ := jacobi M R h hne U hu T (s.image j)
    have heq : L φ = r.val.comp j := by
      apply LinearMap.ext
      intro v
      have hm : v ∈ Submodule.span ℂ (s : Set V) := by rw [hs]; trivial
      induction hm using Submodule.span_induction with
      | mem v hv =>
        have eq := hr (j v) (Finset.mem_image_of_mem _ hv)
        change L φ (p (j v)) = _ at eq
        rw [show p (j v) = v from LinearMap.congr_fun hp v] at eq
        exact eq
      | zero => simp
      | add _ _ _ _ a b => rw [map_add, map_add, a, b]
      | smul _ _ _ a => rw [map_smul,map_smul,a]
    rw [heq]
    let P : Submonoid (Module.End ℂ M) :=
      { carrier := Set.range ρ
        one_mem' := ⟨1, map_one ρ⟩
        mul_mem' := by
          rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
          exact ⟨a*b,map_mul ρ a b⟩ }
    have hr' : r.val ∈ (Algebra.adjoin ℂ (P : Set _)).toSubmodule := r.property
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hr'
    let res : Module.End ℂ M →ₗ[ℂ] (V →ₗ[ℂ] M) :=
      { toFun := fun x => x.comp j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrr := Submodule.mem_map_of_mem (f := res) hr'
    rw [Submodule.map_span] at hrr
    change _ ∈ Submodule.span ℂ (res '' Set.range ρ) at hrr
    rw [← Set.range_comp] at hrr
    exact hrr
  obtain ⟨m,b,hb⟩ := uniform f L hL
  refine ⟨m,b,fun φ => ?_⟩
  obtain ⟨z,hz⟩ := hb φ
  refine ⟨z,fun v => ?_⟩
  have eq := LinearMap.congr_fun hz v
  rw [LinearMap.sum_apply] at eq
  exact eq
end HSS.Density

