import Mathlib

namespace V4ELDU
noncomputable section

open scoped BigOperators Classical

/-- Multiplication by a character `ψ : A →* ℂˣ` as a ℂ-linear equivalence on `A → ℂ`. -/
def mulBy {A : Type*} [MulOneClass A] (ψ : A →* ℂˣ) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) where
  toFun f x := (ψ x).val * f x
  invFun f x := (ψ x)⁻¹.val * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring
  left_inv f := by
    ext x
    simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv f := by
    ext x
    simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

lemma mulBy_apply {A : Type*} [MulOneClass A] (ψ : A →* ℂˣ) (f : A → ℂ) (x : A) :
    mulBy ψ f x = (ψ x).val * f x := rfl

lemma mulBy_symm_apply {A : Type*} [MulOneClass A] (ψ : A →* ℂˣ) (f : A → ℂ) (x : A) :
    (mulBy ψ).symm f x = (ψ x)⁻¹.val * f x := rfl

lemma tr_mulBy {A : Type*} [Group A] (ψ : A →* ℂˣ) (a : A) (f : A → ℂ) :
    (fun x => mulBy ψ f (x * a)) = (ψ a).val • mulBy ψ (fun x => f (x * a)) := by
  ext x
  simp only [mulBy_apply, Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mul]
  ring

lemma span_mulBy {A : Type*} [Group A] (ψ : A →* ℂˣ) (f : A → ℂ) :
    Submodule.span ℂ (Set.range fun a : A => fun x => mulBy ψ f (x * a)) =
      (Submodule.span ℂ (Set.range fun a : A => fun x => f (x * a))).map
        (mulBy ψ).toLinearMap := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change (fun x => mulBy ψ f (x * a)) ∈ _
    rw [tr_mulBy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    change mulBy ψ (fun x => f (x * a)) ∈ _
    have h : mulBy ψ (fun x => f (x * a)) =
        (ψ a)⁻¹.val • (fun x => mulBy ψ f (x * a)) := by
      rw [tr_mulBy, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma isLocallyConstant_tr_mulBy {A : Type*} [Group A] [TopologicalSpace A]
    (ψ : A →* ℂˣ) (hψ : IsLocallyConstant ψ) (g : A → ℂ)
    (hg : IsLocallyConstant (fun a : A => fun x => g (x * a))) :
    IsLocallyConstant (fun a : A => fun x => mulBy ψ g (x * a)) := by
  rw [IsLocallyConstant.iff_eventually_eq] at hψ hg ⊢
  intro a
  filter_upwards [hψ a, hg a] with b hb hg'
  ext x
  have hgx := congrFun hg' x
  simp only [mulBy_apply, map_mul, hb, hgx]

lemma open_ker_inter {A : Type*} [Group A] [TopologicalSpace A]
    (ψ : A →* ℂˣ) (hψ : IsLocallyConstant ψ) (J : Subgroup A) (hJ : IsOpen (J : Set A)) :
    IsOpen ((J ⊓ ψ.ker : Subgroup A) : Set A) := by
  have hker : IsOpen (ψ.ker : Set A) := hψ {1}
  exact hJ.inter hker

/-- Transfer all automorphic module properties (irreducibility, admissibility, invariance,
local constancy, and cuspidality) from `f'` to `mulBy ψ f'`. -/
theorem twist_automorphic_properties
    {A : Type*} [Group A] [TopologicalSpace A]
    {X : Type*} {P : Type*}
    (U : Set P) (H : ∀ _v : P, Type*) [∀ v, Group (H v)]
    (K : ∀ v : P, Subgroup (H v))
    (eval : A → ∀ v : P, H v)
    (rat : A → Prop) (rad : X → A → Prop) (fix : X → Prop) (hasRoot : X → Prop)
    (ψ : A →* ℂˣ)
    (hψ_lc : IsLocallyConstant ψ)
    (hψ_rat : ∀ x, rat x → ψ x = 1)
    (hψ_K : ∀ a : A, (∀ v, eval a v ∈ K v) → ψ a = 1)
    (hψ_rad : ∀ b x, rad b x → ψ x = 1)
    (f' : A → ℂ) (N' : Submodule ℂ (A → ℂ))
    (tr : A → (A → ℂ) → (A → ℂ))
    (htr : ∀ a g x, tr a g x = g (x * a))
    (hN'_le : N' ≤ Submodule.span ℂ (Set.range fun a => tr a f'))
    (hf'_not : f' ∉ N')
    (hN'_tr : ∀ g ∈ N', ∀ a, tr a g ∈ N')
    (hf'_rat : ∀ b, rat b → ∀ x, f' (b * x) = f' x)
    (hf'_KU : ∀ a : A, (∀ v ∈ U, eval a v ∈ K v) → (∀ v ∉ U, eval a v = 1) → tr a f' = f')
    (hf'_irred : ∀ g ∈ Submodule.span ℂ (Set.range fun a => tr a f'),
      IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ N' → Submodule.span ℂ (Set.range fun a => tr a g) ⊔ N' =
        Submodule.span ℂ (Set.range fun a => tr a f')))
    (hf'_adm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ Submodule.span ℂ (Set.range fun a => tr a f'),
          (∀ j ∈ J, tr j g = g) → g ∈ Y)
    {cusp : Prop}
    (hf'_cusp : cusp → N' = ⊥ ∧
      ∀ b, fix b → hasRoot b → ∀ x : A, ∃ R : Finset A,
        R.Nonempty ∧ (∀ y ∈ R, rad b y) ∧ ∀ z, rad b z → (∑ y ∈ R, f' (y * z * x)) = 0) :
    let f := mulBy ψ f'
    let N := N'.map (mulBy ψ).toLinearMap
    let span := fun g => Submodule.span ℂ (Set.range fun a => tr a g)
    N ≤ span f ∧ f ∉ N ∧ (∀ g ∈ N, ∀ a, tr a g ∈ N) ∧
    (∀ b, rat b → ∀ x, f (b * x) = f x) ∧
    (∀ a : A, (∀ v ∈ U, eval a v ∈ K v) → (∀ v ∉ U, eval a v = 1) → tr a f = f) ∧
    (∀ g ∈ span f, IsLocallyConstant (fun a => tr a g) ∧
      (g ∉ N → span g ⊔ N = span f)) ∧
    (∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ span f, (∀ j ∈ J, tr j g = g) → g ∈ Y) ∧
    (cusp → N = ⊥ ∧
      ∀ b, fix b → hasRoot b → ∀ x : A, ∃ R : Finset A,
        R.Nonempty ∧ (∀ y ∈ R, rad b y) ∧ ∀ z, rad b z → (∑ y ∈ R, f (y * z * x)) = 0) := by
  intro f N span
  have htr_eq : ∀ g, (Set.range fun a => tr a g) = Set.range fun a => fun x => g (x * a) := by
    intro g; ext h; simp only [Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha]; ext x; exact (htr a g x).symm⟩,
      fun ⟨a, ha⟩ => ⟨a, by rw [← ha]; ext x; exact htr a g x⟩⟩
  have hspan_eq : ∀ g, span (mulBy ψ g) = (span g).map (mulBy ψ).toLinearMap := by
    intro g
    change Submodule.span ℂ (Set.range fun a => tr a (mulBy ψ g)) =
      (Submodule.span ℂ (Set.range fun a => tr a g)).map (mulBy ψ).toLinearMap
    rw [htr_eq, htr_eq]
    exact span_mulBy ψ g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hspan_eq]
    exact Submodule.map_mono hN'_le
  · rintro ⟨g, hg, hgf⟩
    exact hf'_not (((mulBy ψ).injective hgf) ▸ hg)
  · rintro _ ⟨g, hg, rfl⟩ a
    have h1 : tr a (mulBy ψ g) = (ψ a).val • mulBy ψ (tr a g) := by
      ext x; rw [htr, mulBy_apply, Pi.smul_apply, smul_eq_mul, mulBy_apply, htr, map_mul,
        Units.val_mul]; ring
    change tr a (mulBy ψ g) ∈ N
    rw [h1]
    exact Submodule.smul_mem _ _ ⟨tr a g, hN'_tr g hg a, rfl⟩
  · intro b hb x
    simp only [f, mulBy_apply, map_mul, hψ_rat b hb, one_mul, hf'_rat b hb x]
  · intro a hU hnotU
    have hK_all : ∀ v, eval a v ∈ K v := fun v => by
      by_cases hv : v ∈ U
      · exact hU v hv
      · rw [hnotU v hv]; exact (K v).one_mem
    ext x
    rw [htr]
    dsimp only [f]
    rw [mulBy_apply, mulBy_apply, map_mul, hψ_K a hK_all, mul_one]
    have h := congrFun (hf'_KU a hU hnotU) x
    rw [htr] at h
    rw [h]
  · intro g hg
    rw [hspan_eq] at hg
    rcases hg with ⟨g', hg', rfl⟩
    obtain ⟨hlc, hirr⟩ := hf'_irred g' hg'
    constructor
    · have hlc' : IsLocallyConstant (fun a : A => fun x => g' (x * a)) := by
        rw [IsLocallyConstant.iff_eventually_eq] at hlc ⊢
        intro a; filter_upwards [hlc a] with b hb; ext x
        have := congrFun hb x; rwa [htr, htr] at this
      have hres := isLocallyConstant_tr_mulBy ψ hψ_lc g' hlc'
      rw [IsLocallyConstant.iff_eventually_eq] at hres ⊢
      intro a; filter_upwards [hres a] with b hb; ext x
      have := congrFun hb x; rw [htr, htr]; exact this
    · intro hnot
      have hg'_not : g' ∉ N' := fun h => hnot ⟨g', h, rfl⟩
      change span (mulBy ψ g') ⊔ N = span (mulBy ψ f')
      rw [hspan_eq, hspan_eq, ← Submodule.map_sup, hirr hg'_not]
  · intro J hJ
    obtain ⟨Y', hY'_fd, hY'⟩ := hf'_adm (J ⊓ ψ.ker) (open_ker_inter ψ hψ_lc J hJ)
    refine ⟨Y'.map (mulBy ψ).toLinearMap, Module.Finite.map Y' (mulBy ψ).toLinearMap, ?_⟩
    intro g hg hfix
    rw [hspan_eq] at hg
    rcases hg with ⟨g', hg', rfl⟩
    refine ⟨g', hY' g' hg' (fun j hj => ?_), rfl⟩
    have hj_eq := hfix j hj.1
    have hj1 : ψ j = 1 := hj.2
    ext x
    have hx := congrFun hj_eq x
    rw [htr] at hx
    change mulBy ψ g' (x * j) = mulBy ψ g' x at hx
    rw [mulBy_apply, mulBy_apply, map_mul, hj1, mul_one] at hx
    rw [htr]
    exact mul_left_cancel₀ (ψ x).ne_zero hx
  · intro hcusp
    obtain ⟨hbot, hsum⟩ := hf'_cusp hcusp
    refine ⟨by simp [N, hbot], fun b hfix hr x => ?_⟩
    obtain ⟨R, hRne, hRrad, hR0⟩ := hsum b hfix hr x
    refine ⟨R, hRne, hRrad, fun z hz => ?_⟩
    have hpull : (∑ y ∈ R, f (y * z * x)) = (ψ x).val * ∑ y ∈ R, f' (y * z * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [f, mulBy_apply, map_mul, hψ_rad b y (hRrad y hy), hψ_rad b z hz, one_mul]
    rw [hpull, hR0 z hz, mul_zero]

end
end V4ELDU
