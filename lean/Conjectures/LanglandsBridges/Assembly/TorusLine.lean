import Mathlib
namespace LiuGlobalTransfer
open scoped Topology
theorem torusLine {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (f : A → ℂ) (mul : ∀ x y, f (x*y) = f x * f y) (one : f 1 = 1)
    (J : Subgroup A) (oj : IsOpen (J : Set A)) (fix : ∀ a ∈ J, f a = 1) :
    let tr := fun (a : A) (g : A → ℂ) (x : A) => g (x*a)
    let span := fun g => Submodule.span ℂ (Set.range fun a => tr a g)
    f ∉ (⊥ : Submodule ℂ (A → ℂ)) ∧
    (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ (⊥ : Submodule ℂ (A → ℂ)) → span g ⊔ ⊥ = span f)) ∧
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈L, tr j g=g) → g∈Y) := by
  classical
  intro tr span
  have ne : f ≠ 0 := fun hf => by simpa [hf] using one
  have sm (a) : tr a f = f a • f := by
    ext x
    exact (mul x a).trans (mul_comm _ _)
  have self (g : A → ℂ) : g ∈ span g := by
    apply Submodule.subset_span
    exact ⟨1,by ext x; simp [tr]⟩
  have bound (z : ℂ) : span (z • f) ≤ Submodule.span ℂ {f} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change z • tr a f ∈ _
    rw [sm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton f)))
  have eq : span f = Submodule.span ℂ {f} :=
    le_antisymm (by simpa using bound 1) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (self f)))
  refine ⟨by simpa using ne,?_,fun _ _ => ⟨Submodule.span ℂ {f},inferInstance,fun g hg _ => eq ▸ hg⟩⟩
  intro g hg
  rw [eq] at hg
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hg
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h : ∀ᶠ y in 𝓝 x, x⁻¹*y ∈ J :=
      (continuous_const.mul continuous_id).continuousAt.eventually (oj.eventually_mem (by simp : x⁻¹*x ∈ J))
    filter_upwards [h] with y hy
    have ef := mul x (x⁻¹*y)
    rw [mul_inv_cancel_left,fix _ hy,mul_one] at ef
    change z • tr y f = z • tr x f
    rw [sm,sm,ef]
  · intro hn
    have nz : z ≠ 0 := by intro hz; apply hn; simp [hz]
    rw [sup_bot_eq,eq]
    refine le_antisymm (bound z) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    simpa [smul_smul,nz] using (span (z • f)).smul_mem z⁻¹ (self (z • f))
#print axioms torusLine
end LiuGlobalTransfer
