import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.DenseBase
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.DenseFinite

namespace CPR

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
end CPR