import Conjectures.LanglandsBridges.CountableResolventObstruction

namespace HFD

private theorem fieldPoint (L : Type) [Field L] [Algebra ℂ L]
    (hs : ∃ s : ℕ → L, Submodule.span ℂ (Set.range s) = ⊤) : Nonempty (L →ₐ[ℂ] ℂ) := by
  classical
  have sur : Function.Surjective (algebraMap ℂ L) := by
    intro x
    let T := LinearMap.mul ℂ L x
    letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
    obtain ⟨a,ha⟩ := (Conjectures.LanglandsBridges.CountableResolventObstruction ℂ L T hs).2
    refine ⟨a,?_⟩
    by_contra h
    have hn : x - algebraMap ℂ L a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    apply ha
    change Function.Bijective (fun y : L => x * y - a • y)
    simp only [Algebra.smul_def,← sub_mul]
    exact ⟨fun _ _ e => mul_left_cancel₀ hn e,fun z => ⟨_,mul_inv_cancel_left₀ hn z⟩⟩
  let f : ℂ →ₐ[ℂ] L := Algebra.ofId ℂ L
  exact ⟨(AlgEquiv.ofBijective f ⟨(algebraMap ℂ L).injective,sur⟩).symm.toAlgHom⟩

theorem adjoinPoint {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R]
    (ι : Type) [Countable ι] (x : ι → R) :
    Nonempty (Algebra.adjoin ℂ (Set.range x) →ₐ[ℂ] ℂ) := by
  classical
  let A := Algebra.adjoin ℂ (Set.range x)
  let u (i : ι) : A := ⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let t (l : List ι) := (l.map u).prod
  have hs : Submodule.span ℂ (Set.range t) = ⊤ := by
    apply Submodule.map_injective_of_injective A.toSubmodule.injective_subtype
    rw [Submodule.map_subtype_top,Submodule.map_span]
    change _ = A.toSubmodule
    unfold A
    conv_rhs => rw [Algebra.adjoin_eq_span]
    apply le_antisymm
    · exact Submodule.span_le.mpr (by
        rintro _ ⟨y,hy,rfl⟩
        rw [← Algebra.adjoin_eq_span]
        exact y.property)
    · apply Submodule.span_mono
      intro z hz
      change z ∈ Submonoid.closure (Set.range x) at hz
      have : ∃ l : List ι, (t l).val = z := by
        induction hz using Submonoid.closure_induction with
        | one => exact ⟨[], rfl⟩
        | mem a ha =>
          obtain ⟨i,rfl⟩ := ha
          exact ⟨[i],by simp [t,u]⟩
        | mul a b _ _ ha hb =>
          obtain ⟨l,rfl⟩ := ha
          obtain ⟨m,rfl⟩ := hb
          exact ⟨l ++ m,by simp [t]⟩
      obtain ⟨l,rfl⟩ := this
      exact ⟨t l,Set.mem_range_self l,rfl⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ ℂ m
  obtain ⟨g,hg⟩ := exists_surjective_nat (List ι)
  have hs' : Submodule.span ℂ (Set.range (q ∘ t ∘ g)) = ⊤ := by
    have he : Set.range (q ∘ t ∘ g) = q.toLinearMap '' Set.range t := by
      rw [Set.range_comp,Set.range_comp,hg.range_eq,Set.image_univ]
      rfl
    rw [he,← Submodule.map_span,hs,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Ideal.Quotient.mk_surjective)
  obtain ⟨f⟩ := fieldPoint (A ⧸ m) ⟨_,hs'⟩
  exact ⟨f.comp q⟩
end HFD
