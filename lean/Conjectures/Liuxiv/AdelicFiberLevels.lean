import Conjectures.Liuxiv.RestrictedProductLevelSplit

noncomputable section
namespace Liuxiv.AdelicFiberLevels
open Liuxiv.RestrictedProductLevelSplit MeasureTheory
open scoped RestrictedProduct Classical

variable {V W : Type} {G : V → Type} {H : W → Type}
    [∀ v, Group (G v)] [∀ w, Group (H w)]
    [∀ v, TopologicalSpace (G v)] [∀ w, TopologicalSpace (H w)]
    [∀ v, IsTopologicalGroup (G v)] [∀ w, IsTopologicalGroup (H w)]
    (K : ∀ v, Subgroup (G v)) (L : ∀ w, Subgroup (H w))
    [Fact (∀ v, IsOpen (K v : Set (G v)))] [Fact (∀ w, IsOpen (L w : Set (H w)))]
    (f : W → V) (S : Finset V) (T : Finset W)

abbrev Down := Πʳ v, [G v, K v]
abbrev Up := Πʳ w, [H w, L w]

def normalized {X : Type} [Group X] [TopologicalSpace X] (U : Subgroup X) (m : @Measure X (borel X)) : Prop :=
  letI : MeasurableSpace X := borel X
  m.IsHaarMeasure ∧ m (U : Set X) = 1

open Filter
open scoped Filter

section Stages

private theorem forward_tail (finite : ∀ v, Set.Finite {w | f w = v})
    (A : Set V) (ha : cofinite ≤ 𝓟 A) : ∀ᶠ w in cofinite, f w ∈ A ∧ f w ∉ S := by
  have h : ((Aᶜ ∪ (S : Set V)) : Set V).Finite :=
    (show Aᶜ.Finite from le_principal_iff.mp ha).union S.finite_toSet
  exact eventually_cofinite.mpr ((h.preimage' (f := f) (fun v _ => finite v)).subset
    fun w hw => by simpa only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq, Finset.mem_coe, not_and_or, not_not] using hw)

private theorem backward_tail (B : Set W) (hb : cofinite ≤ 𝓟 B) :
    ∀ᶠ v in cofinite, v ∉ S ∧ ∀ w : {w // f w = v}, w.val ∈ B := by
  have h : (Bᶜ : Set W).Finite := le_principal_iff.mp hb
  apply eventually_cofinite.mpr
  apply (S.finite_toSet.union (h.image f)).subset
  intro v hv
  by_cases hs : v ∈ S
  · exact Or.inl hs
  · by_contra hn
    exact hv ⟨hs, fun w => by_contra fun hw => hn (Or.inr ⟨w.val, hw, w.property⟩)⟩

omit [∀ v, IsTopologicalGroup (G v)] [Fact (∀ v, IsOpen (K v : Set (G v)))] in
private theorem uniform {X : Type} [TopologicalSpace X] (g : X → Down K)
    (hc : ∀ v, Continuous fun x => g x v)
    (ht : ∀ᶠ v in cofinite, ∀ x, g x v ∈ K v) : Continuous g := by
  let A := {v | ∀ x, g x v ∈ K v}
  have ha : cofinite ≤ 𝓟 A := le_principal_iff.mpr ht
  let u : X → Πʳ v, [G v, K v]_[𝓟 A] :=
    fun x => ⟨fun v => g x v, eventually_principal.mpr fun _ hv => hv x⟩
  have hu : Continuous u := RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr hc
  exact (RestrictedProduct.continuous_inclusion ha).comp hu

end Stages

section Construction
variable (finite : ∀ v, Set.Finite {w | f w = v}) (above : ∀ w, w ∈ T ↔ f w ∈ S)
    (e : ∀ v, G v ≃ₜ* ((w : {w // f w = v}) → H w.val))
    (good : ∀ v, v ∉ S → ∀ g, g ∈ K v ↔ ∀ w, e v g w ∈ L w.val)

include finite good in
omit [∀ v, IsTopologicalGroup (G v)] [∀ w, IsTopologicalGroup (H w)]
    [Fact (∀ v, IsOpen (K v : Set (G v)))] [Fact (∀ w, IsOpen (L w : Set (H w)))] in
private theorem full_equiv : ∃ E : Down K ≃ₜ* Up L,
    ∀ x w, E x w = e (f w) (x (f w)) ⟨w,rfl⟩ := by
  let a : Down K → Up L := fun x => ⟨fun w => e (f w) (x (f w)) ⟨w,rfl⟩, by
    have ha := forward_tail f S finite _ (le_principal_iff.mpr x.property)
    filter_upwards [ha] with w hw
    exact (good _ hw.2 _).mp hw.1 ⟨w,rfl⟩⟩
  let b : Up L → Down K := fun y => ⟨fun v => (e v).symm (fun w => y w.val), by
    have hb := backward_tail f S _ (le_principal_iff.mpr y.property)
    filter_upwards [hb] with v hv
    apply (good v hv.1 _).mpr
    rw [(e v).apply_symm_apply]
    exact hv.2⟩
  have comp (x : Down K) (v) (w : {w // f w = v}) : a x w.val = e v (x v) w := by
    rcases w with ⟨w,rfl⟩
    rfl
  have left : Function.LeftInverse b a := by
    intro x
    apply RestrictedProduct.ext
    intro v
    change (e v).symm (fun w => a x w.val) = x v
    rw [show (fun w : {w // f w = v} => a x w.val) = e v (x v) from funext (comp x v)]
    exact (e v).symm_apply_apply _
  have right : Function.RightInverse b a := by
    intro y
    apply RestrictedProduct.ext
    intro w
    exact congrFun ((e (f w)).apply_symm_apply (fun t => y t.val)) ⟨w,rfl⟩
  have hm (x y : Down K) : a (x*y) = a x * a y := by
    apply RestrictedProduct.ext
    intro w
    exact congrFun (map_mul (e (f w)) (x (f w)) (y (f w))) ⟨w,rfl⟩
  have ca : Continuous a := by
    apply RestrictedProduct.continuous_dom.mpr
    intro A hA
    apply uniform
    · intro w
      exact (continuous_apply (⟨w,rfl⟩ : {t // f t = f w})).comp
        ((e (f w)).continuous.comp (RestrictedProduct.continuous_eval (f w)))
    · filter_upwards [forward_tail f S finite A hA] with w hw
      intro x
      exact (good _ hw.2 _).mp (eventually_principal.mp x.property _ hw.1) ⟨w,rfl⟩
  have cb : Continuous b := by
    apply RestrictedProduct.continuous_dom.mpr
    intro B hB
    apply uniform
    · intro v
      exact (e v).symm.continuous.comp (continuous_pi fun w => RestrictedProduct.continuous_eval w.val)
    · filter_upwards [backward_tail f S B hB] with v hv
      intro y
      apply (good v hv.1 _).mpr
      change ∀ w, e v ((e v).symm (fun t => y t.val)) w ∈ L w.val
      rw [(e v).apply_symm_apply]
      exact fun w => eventually_principal.mp y.property _ (hv.2 w)
  exact ⟨{ toFun := a, invFun := b, left_inv := left, right_inv := right, map_mul' := hm, continuous_toFun := ca, continuous_invFun := cb }, fun _ _ => rfl⟩

include above in
omit [∀ v, IsTopologicalGroup (G v)] [∀ w, IsTopologicalGroup (H w)] in
private theorem block_equiv :
    ∃ D : ((v : S) → G v.val) ≃ₜ* ((w : T) → H w.val),
      ∀ x (w : T), D x w = e (f w.val)
        (x ⟨f w.val, (above w.val).mp w.property⟩) ⟨w.val, rfl⟩ := by
  let i : T → S := fun w => ⟨f w.val, (above w.val).mp w.property⟩
  let j := fun (v : S) (w : {w // f w = v.val}) =>
    (⟨w.val, (above _).mpr (w.property.symm ▸ v.property)⟩ : T)
  let a := fun (x : ∀ v : S, G v.val) (w : T) => e (f w.val) (x (i w)) ⟨w.val,rfl⟩
  let b := fun (y : ∀ w : T, H w.val) (v : S) => (e v.val).symm (fun w => y (j v w))
  have left : Function.LeftInverse b a := by
    intro x
    funext v
    have he : (fun w => a x (j v w)) = e v.val (x v) := by
      funext w
      rcases v with ⟨v,hv⟩
      rcases w with ⟨w,hw⟩
      change f w = v at hw
      subst v
      rfl
    unfold b
    rw [he, (e v.val).symm_apply_apply]
  have right : Function.RightInverse b a := by
    intro y
    funext w
    exact congrFun ((e (f w.val)).apply_symm_apply (fun t => y (j (i w) t))) ⟨w.val,rfl⟩
  refine ⟨{ toFun := a, invFun := b, left_inv := left, right_inv := right, map_mul' := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ _ => rfl⟩
  · exact fun x y => funext fun w => congrFun (map_mul (e _) (x (i w)) (y (i w))) _
  · exact continuous_pi fun w => (continuous_apply _).comp
      ((e (f w.val)).continuous.comp (continuous_apply (i w)))
  · exact continuous_pi fun v => (e v.val).symm.continuous.comp
      (continuous_pi fun w => continuous_apply (j v w))

end Construction

section Haar

private theorem transport {A B : Type} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [SecondCountableTopology A] [SecondCountableTopology B] [T2Space A] [T2Space B]
    (E : A ≃ₜ* B) (P : Subgroup A) (Q : Subgroup B)
    (he : ∀ x, x ∈ P ↔ E x ∈ Q) (ho : IsOpen (Q : Set B)) (hc : IsCompact (Q : Set B))
    (μ : @Measure A (borel A)) (ν : @Measure B (borel B))
    (hm : normalized P μ) (hn : normalized Q ν) (U : Set B) (hu : MeasurableSet[borel B] U) :
    μ (E ⁻¹' U) = ν U := by
  let := borel A
  let := borel B
  have : BorelSpace A := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  have : μ.IsHaarMeasure := hm.1
  have : ν.IsHaarMeasure := hn.1
  have : (μ.map E).IsHaarMeasure :=
    MulEquiv.isHaarMeasure_map μ E.toMulEquiv E.continuous E.symm.continuous
  have : LocallyCompactSpace B := hc.locallyCompactSpace_of_mem_nhds_of_group
    (ho.mem_nhds Q.one_mem)
  let C : TopologicalSpace.PositiveCompacts B :=
    ⟨⟨Q, hc⟩, ⟨1, mem_interior_iff_mem_nhds.mpr (ho.mem_nhds Q.one_mem)⟩⟩
  have hpre : E ⁻¹' (Q : Set B) = (P : Set A) := Set.ext fun x => (he x).symm
  have hmass : μ.map E (C : Set B) = ν (C : Set B) := by
    change μ.map E (Q : Set B) = ν (Q : Set B)
    rw [Measure.map_apply (show Measurable E from E.continuous.measurable) ho.measurableSet, hpre, hm.2, hn.2]
  have eq : μ.map E = ν := (Measure.haarMeasure_unique (μ.map E) C).trans
    ((congrArg (fun a : ENNReal => a • Measure.haarMeasure C) hmass).trans
      (Measure.haarMeasure_unique ν C).symm)
  rw [← Measure.map_apply (show Measurable E from E.continuous.measurable) hu, eq]

end Haar

theorem regroup (finite : ∀ v, Set.Finite {w | f w = v})
    (above : ∀ w, w ∈ T ↔ f w ∈ S)
    (compact : ∀ v, IsCompact (K v : Set (G v)))
    (compact' : ∀ w, IsCompact (L w : Set (H w)))
    (e : ∀ v, G v ≃ₜ* ((w : {w // f w = v}) → H w.val))
    (good : ∀ v, v ∉ S → ∀ g, g ∈ K v ↔ ∀ w, e v g w ∈ L w.val) :
    ∃ (E : Down K ≃ₜ* Up L)
      (D : ((v : S) → G v.val) ≃ₜ* ((w : T) → H w.val)),
      (∀ x w, E x w = e (f w) (x (f w)) ⟨w, rfl⟩) ∧
      (∀ x (w : T), D x w = e (f w.val)
        (x ⟨f w.val, (above w.val).mp w.property⟩) ⟨w.val, rfl⟩) ∧
      (∀ x, x ∈ tailLevel K S ↔ E x ∈ tailLevel L T) ∧
      (∀ J : Subgroup ((v : S) → G v.val), ∀ x,
        x ∈ productLevel K S J ↔ E x ∈ productLevel L T (J.map D.toMonoidHom)) ∧
      (∀ (Γ : Subgroup (Down K)) (x y : Down K),
        (∃ γ ∈ Γ, ∃ k ∈ tailLevel K S, y = γ * x * k) ↔
        ∃ δ ∈ Γ.map E.toMonoidHom, ∃ l ∈ tailLevel L T, E y = δ * E x * l) ∧
      ∀ [SecondCountableTopology (Down K)] [SecondCountableTopology (Up L)]
        [T2Space (Down K)] [T2Space (Up L)]
        (J : Subgroup ((v : S) → G v.val)),
        IsOpen (J : Set ((v : S) → G v.val)) →
        IsCompact (J : Set ((v : S) → G v.val)) →
        ∀ (μ : @Measure (Down K) (borel (Down K))) (ν : @Measure (Up L) (borel (Up L))),
          normalized (productLevel K S J) μ →
          normalized (productLevel L T (J.map D.toMonoidHom)) ν →
          ∀ U : Set (Up L), MeasurableSet[borel (Up L)] U → μ (E ⁻¹' U) = ν U := by
  obtain ⟨E, he⟩ := full_equiv K L f S finite e good
  obtain ⟨D, hd⟩ := block_equiv f S T above e
  have hp (J : Subgroup ((v : S) → G v.val)) (x : Down K) :
      x ∈ productLevel K S J ↔ E x ∈ productLevel L T (J.map D.toMonoidHom) := by
    have hD : D (fun v : S => x v.val) = fun w : T => E x w.val := by
      funext w
      rw [hd, he]
    rw [mem_productLevel, mem_productLevel, ← hD]
    constructor
    · rintro ⟨hx, ht⟩
      refine ⟨⟨_,hx,rfl⟩, ?_⟩
      intro w hw
      have hz := mt (above w).mpr hw
      rw [he]
      exact (good _ hz _).mp (ht _ hz) ⟨w,rfl⟩
    · rintro ⟨⟨y,hy,hey⟩,ht⟩
      refine ⟨D.injective hey ▸ hy, ?_⟩
      intro v hv
      apply (good v hv _).mpr
      rintro ⟨w,rfl⟩
      rw [← he]
      exact ht w (mt (above w).mp hv)
  have ht (x : Down K) : x ∈ tailLevel K S ↔ E x ∈ tailLevel L T := by
    have h := hp ⊥ x
    rw [Subgroup.map_bot] at h
    exact h
  refine ⟨E,D,he,hd,ht,hp,?_,?_⟩
  · intro Γ x y
    constructor
    · rintro ⟨γ,hγ,k,hk,rfl⟩
      exact ⟨E γ, ⟨γ,hγ,rfl⟩, E k, (ht k).mp hk, by rw [map_mul,map_mul]⟩
    · rintro ⟨_,⟨γ,hγ,rfl⟩,l,hl,hy⟩
      obtain ⟨k,rfl⟩ := E.surjective l
      exact ⟨γ,hγ,k,(ht k).mpr hl,E.injective (by rw [map_mul,map_mul]; exact hy)⟩
  · intro _ _ _ _ J ho hc μ ν hm hn U hu
    have _hc := isCompact_productLevel K S J hc (fun v _ => compact v)
    have hop : IsOpen (J.map D.toMonoidHom : Set ((w : T) → H w.val)) :=
      D.toHomeomorph.isOpenMap _ ho
    have hcp : IsCompact (J.map D.toMonoidHom : Set ((w : T) → H w.val)) := hc.image D.continuous
    exact transport E _ _ (hp J) (isOpen_productLevel L T _ hop)
      (isCompact_productLevel L T _ hcp (fun w _ => compact' w)) μ ν hm hn U hu

end Liuxiv.AdelicFiberLevels
end
