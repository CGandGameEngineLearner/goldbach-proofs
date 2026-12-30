import Mathlib

theorem Conjectures.LanglandsBridges.AdelicUniformBadLevel : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] (K : ∀ i, Subgroup (G i))
      (U : Set I) (V : Type) [AddCommGroup V] [Module ℂ V],
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      ∀ ρ : Representation ℂ A V,
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (Uᶜ).Finite →
      (∀ x : V, IsLocallyConstant (fun a => ρ a x)) →
      (∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
          ∀ x, Iff (x ∈ E) (∀ a ∈ L, ρ a x = x)) →
      ∀ J : ∀ i, Subgroup (G i), (∀ i ∈ U, J i = K i) →
      (∀ i ∉ U, IsOpen (J i : Set (G i)) ∧ IsCompact (J i : Set (G i))) →
      ∃ L : Subgroup A, IsOpen (L : Set A) ∧ IsCompact (L : Set A) ∧
        (∀ a : A, Iff (a ∈ L) (∀ i, a i ∈ J i)) ∧
        ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
          ∀ x, Iff (x ∈ E) (∀ i, ∀ g ∈ J i, ρ (RestrictedProduct.mulSingle K i g) x = x)) := by
  classical
  intro I G _ _ _ _ K U V _ _ A ρ hk hu hc had J hj hb
  let D := fun i => (K i : Set (G i))
  let L : Subgroup A :=
    { carrier := {a : A | ∀ i, a i ∈ J i}
      one_mem' := fun i => (J i).one_mem
      mul_mem' := fun ha hb i => (J i).mul_mem (ha i) (hb i)
      inv_mem' := fun ha i => (J i).inv_mem (ha i) }
  have ho : IsOpen (L : Set A) := by
    have hh : IsOpen {a : A | ∀ i ∈ U, a i ∈ K i} :=
      RestrictedProduct.isOpen_forall_imp_mem (A := D) (fun i => (hk i).1)
    have hh' : IsOpen ((fun a : A => (fun i => a i)) ⁻¹'
        (Uᶜ.pi (fun i => (J i : Set (G i))))) :=
      (isOpen_set_pi hu (fun i hi => (hb i hi).1)).preimage RestrictedProduct.continuous_coe
    convert hh.inter hh' using 1
    ext a
    change (∀ i, a i ∈ J i) ↔ (∀ i ∈ U, a i ∈ K i) ∧ ∀ i ∈ Uᶜ, a i ∈ J i
    constructor
    · exact fun ha => ⟨fun i hi => hj i hi ▸ ha i, fun i _ => ha i⟩
    · rintro ⟨h1,h2⟩ i
      by_cases hi : i ∈ U
      · rw [hj i hi]
        exact h1 i hi
      · exact h2 i hi
  let B := ∀ i, ↥(J i)
  let v : B → RestrictedProduct G D (Filter.principal U) :=
    fun b => ⟨fun i => b i, fun i hi => by
      change (b i).val ∈ K i
      rw [← hj i hi]
      exact (b i).property⟩
  have hv : Continuous v := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  have hU : Filter.cofinite ≤ Filter.principal U := Filter.le_principal_iff.mpr hu
  let j : B → A := RestrictedProduct.inclusion G D hU ∘ v
  have hjc : Continuous j := (RestrictedProduct.continuous_inclusion hU).comp hv
  have hr : Set.range j = (L : Set A) := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact fun i => (b i).property
    · intro ha
      exact ⟨fun i => ⟨a i, ha i⟩, rfl⟩
  have hcp : IsCompact (L : Set A) := by
    have hcp' (i) : IsCompact (J i : Set (G i)) := by
      by_cases hi : i ∈ U
      · rw [hj i hi]
        exact (hk i).2
      · exact (hb i hi).2
    let _ : ∀ i, CompactSpace ↥(J i) := fun i => isCompact_iff_compactSpace.mp (hcp' i)
    rw [← hr]
    exact isCompact_range hjc
  obtain ⟨E,hE,he⟩ := had L ho hcp
  refine ⟨L, ho, hcp, fun _ => Iff.rfl, E, hE, ?_⟩
  have hsing (i) (g : G i) (hg : g ∈ J i) : RestrictedProduct.mulSingle K i g ∈ L := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [RestrictedProduct.mulSingle_eq_same]
      exact hg
    · rw [RestrictedProduct.mulSingle_eq_of_ne K g hki]
      exact (J k).one_mem
  intro x
  rw [he]
  refine ⟨fun h i g hg => h _ (hsing i g hg), ?_⟩
  intro h a ha
  obtain ⟨b, rfl⟩ := (show a ∈ Set.range j by rw [hr]; exact ha)
  have hh : ∀ᶠ z in nhds b, ρ (j z) x = ρ (j b) x :=
    (hjc.continuousAt (x := b)).eventually ((hc x).eventually_eq (j b))
  rw [nhds_pi] at hh
  obtain ⟨S,t,ht,hs⟩ := Filter.mem_pi'.mp hh
  have approx (F : Finset I) : ∃ y ∈ L, ρ y x = x ∧ ∀ i ∈ F, y i = (j b) i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, L.one_mem, by simp, by simp⟩
    | @insert i F hi ih =>
      obtain ⟨y,hy,hx,hy'⟩ := ih
      let g := (j b) i * (y i)⁻¹
      have hg : g ∈ J i := (J i).mul_mem (ha i) ((J i).inv_mem (hy i))
      refine ⟨RestrictedProduct.mulSingle K i g * y, L.mul_mem (hsing i g hg) hy, ?_, ?_⟩
      · rw [map_mul, Module.End.mul_apply, hx]
        exact h i g hg
      · intro k hk'
        rcases Finset.mem_insert.mp hk' with rfl | hF
        · rw [RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_same]
          simp [g]
        · have hki : k ≠ i := by rintro rfl; contradiction
          rw [RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_of_ne K g hki,
            one_mul, hy' k hF]
  obtain ⟨y,hy,hx,hy'⟩ := approx S
  obtain ⟨z, rfl⟩ := (show y ∈ Set.range j by rw [hr]; exact hy)
  have hm : z ∈ Set.pi (↑S) t := by
    intro i hi
    have hh' : z i = b i := Subtype.ext (hy' i hi)
    rw [hh']
    exact mem_of_mem_nhds (ht i)
  exact (show ρ (j z) x = ρ (j b) x from hs hm).symm.trans hx

