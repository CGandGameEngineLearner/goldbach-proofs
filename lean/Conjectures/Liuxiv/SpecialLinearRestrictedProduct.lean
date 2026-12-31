import Conjectures.Liuxiv.RestrictedProductLevelSplit

/-!
# Special linear restricted products

Liu, 2612.0205v1, p. 63, Type A in the proof of Theorem 4.11.
The determinant condition at every place cuts out exactly the restricted
product of the special linear groups. Pullback of an integral general
linear group gives the corresponding integral special linear group.
-/

noncomputable section
namespace Liuxiv.SpecialLinearRestrictedProduct

open Matrix RestrictedProduct Filter RestrictedProductLevelSplit
open scoped RestrictedProduct Topology

section Integral

variable {m R F : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing F]
    (f : R →+* F)

theorem commute_map (a : SpecialLinearGroup m R) :
    GeneralLinearGroup.map f (SpecialLinearGroup.toGL a) =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map f a) := by
  apply Units.ext
  rfl

theorem reflect_det (hf : Function.Injective f) (a : GeneralLinearGroup m R) :
    GeneralLinearGroup.det (GeneralLinearGroup.map f a) = 1 ↔
      GeneralLinearGroup.det a = 1 := by
  rw [GeneralLinearGroup.map_det]
  refine ⟨fun h => Units.ext (hf ?_), fun h => by rw [h, map_one]⟩
  change f (GeneralLinearGroup.det a : R) = f (1 : R)
  rw [map_one]
  exact congrArg Units.val h

theorem integral_pullback (hf : Function.Injective f) :
    (GeneralLinearGroup.map (n := m) f).range.comap SpecialLinearGroup.toGL =
      (SpecialLinearGroup.map f).range := by
  apply le_antisymm
  · intro a ha
    obtain ⟨x,hx⟩ := ha
    have hdet : GeneralLinearGroup.det x = 1 := by
      rw [← reflect_det f hf, hx]
      exact SpecialLinearGroup.coeToGL_det a
    have hr : x ∈ SpecialLinearGroup.toGL.range := by
      rw [SpecialLinearGroup.range_toGL_eq_ker_det]
      exact hdet
    obtain ⟨b,rfl⟩ := hr
    exact ⟨b, SpecialLinearGroup.toGL_injective ((commute_map f b).symm.trans hx)⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨SpecialLinearGroup.toGL a, commute_map f a⟩

end Integral

section Product

variable {ι m : Type*} [Fintype m] [DecidableEq m] {R : ι → Type*}
    [∀ i, CommRing (R i)] (K : ∀ i, Subgroup (GeneralLinearGroup m (R i)))

def pull (i : ι) : Subgroup (SpecialLinearGroup m (R i)) :=
  (K i).comap SpecialLinearGroup.toGL

def incl : (Πʳ i, [SpecialLinearGroup m (R i), pull K i]) →*
    Πʳ i, [GeneralLinearGroup m (R i), K i] where
  toFun x := ⟨fun i => SpecialLinearGroup.toGL (x i), x.property⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro i
    exact map_one SpecialLinearGroup.toGL
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro i
    exact map_mul SpecialLinearGroup.toGL (x i) (y i)

theorem incl_apply (x : Πʳ i, [SpecialLinearGroup m (R i), pull K i]) (i : ι) :
    incl K x i = SpecialLinearGroup.toGL (x i) := rfl

theorem injective : Function.Injective (incl K) := by
  intro x y h
  exact RestrictedProduct.ext _ _ fun i =>
    SpecialLinearGroup.toGL_injective (congrArg (fun z => z i) h)

theorem determinant (x : Πʳ i, [SpecialLinearGroup m (R i), pull K i]) (i : ι) :
    GeneralLinearGroup.det (incl K x i) = 1 :=
  SpecialLinearGroup.coeToGL_det _

theorem mem_range (g : Πʳ i, [GeneralLinearGroup m (R i), K i]) :
    g ∈ (incl K).range ↔ ∀ i, GeneralLinearGroup.det (g i) = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact determinant K x
  · intro h
    have hr (i : ι) : g i ∈ SpecialLinearGroup.toGL.range := by
      rw [SpecialLinearGroup.range_toGL_eq_ker_det]
      exact h i
    choose a ha using hr
    have he : ∀ᶠ i in cofinite, a i ∈ pull K i := by
      filter_upwards [g.property] with i hi
      exact show SpecialLinearGroup.toGL (a i) ∈ K i from (ha i).symm ▸ hi
    exact ⟨⟨a,he⟩, RestrictedProduct.ext _ _ ha⟩


def onto : (Πʳ i, [SpecialLinearGroup m (R i), pull K i]) ≃* (incl K).range :=
  MonoidHom.ofInjective (injective K)

theorem onto_apply (x : Πʳ i, [SpecialLinearGroup m (R i), pull K i]) :
    (onto K x).val = incl K x := rfl

theorem onto_symm (g : (incl K).range) : incl K ((onto K).symm g) = g.val :=
  congrArg Subtype.val ((onto K).apply_symm_apply g)

theorem comap_full :
    (fullLevel K).comap (incl K) = fullLevel (pull K) := by
  ext x
  rw [Subgroup.mem_comap, mem_fullLevel, mem_fullLevel]
  rfl

def block (S : Finset ι) : (∀ i : S, SpecialLinearGroup m (R i.val)) →*
    ∀ i : S, GeneralLinearGroup m (R i.val) where
  toFun x i := SpecialLinearGroup.toGL (x i)
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun i => map_mul _ (x i) (y i)

theorem block_apply (S : Finset ι) (x : ∀ i : S, SpecialLinearGroup m (R i.val)) (i : S) :
    block S x i = SpecialLinearGroup.toGL (x i) := rfl

theorem comap_product (S : Finset ι) (J : Subgroup (∀ i : S, GeneralLinearGroup m (R i.val))) :
    (productLevel K S J).comap (incl K) = productLevel (pull K) S (J.comap (block S)) := by
  ext x
  rw [Subgroup.mem_comap, mem_productLevel, mem_productLevel]
  rfl

theorem comap_tail (S : Finset ι) :
    (tailLevel K S).comap (incl K) = tailLevel (pull K) S := by
  have hb : (⊥ : Subgroup (∀ i : S, GeneralLinearGroup m (R i.val))).comap (block S) = ⊥ := by
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_bot]
    refine ⟨fun h => funext fun i => SpecialLinearGroup.toGL_injective ?_, fun h => by rw [h,map_one]⟩
    rw [Pi.one_apply, map_one]
    exact congrFun h i
  rw [tailLevel, tailLevel, comap_product, hb]

theorem single [DecidableEq ι] (i : ι) (x : SpecialLinearGroup m (R i)) :
    incl K (mulSingleMonoidHom (pull K) i x) =
      mulSingleMonoidHom K i (SpecialLinearGroup.toGL x) := by
  apply RestrictedProduct.ext
  intro j
  change SpecialLinearGroup.toGL (mulSingle (pull K) i x j) =
    mulSingle K i (SpecialLinearGroup.toGL x) j
  by_cases hj : j = i
  · subst j
    rw [mulSingle_eq_same, mulSingle_eq_same]
  rw [mulSingle_eq_of_ne _ _ hj, mulSingle_eq_of_ne _ _ hj, map_one]

variable {G : Type*} [Group G] (u : G →* Πʳ i, [GeneralLinearGroup m (R i), K i])
    (hu : ∀ a i, GeneralLinearGroup.det (u a i) = 1)

def factor : G →* Πʳ i, [SpecialLinearGroup m (R i), pull K i] :=
  (onto K).symm.toMonoidHom.comp
    (u.codRestrict (incl K).range fun a => (mem_range K _).mpr (hu a))

theorem incl_factor (a : G) : incl K (factor K u hu a) = u a := onto_symm K _

theorem factor_unique (v : G →* Πʳ i, [SpecialLinearGroup m (R i), pull K i])
    (hv : (incl K).comp v = u) : v = factor K u hu := by
  apply MonoidHom.ext
  intro a
  apply injective K
  rw [incl_factor]
  exact DFunLike.congr_fun hv a

variable [∀ i, TopologicalSpace (R i)] [∀ i, IsTopologicalRing (R i)]

theorem open_pull (i : ι) (ho : IsOpen (K i : Set (GeneralLinearGroup m (R i)))) :
    IsOpen (pull K i : Set (SpecialLinearGroup m (R i))) :=
  ho.preimage SpecialLinearGroup.continuous_toGL

theorem compact_pull (i : ι) [T0Space (R i)]
    (hc : IsCompact (K i : Set (GeneralLinearGroup m (R i)))) :
    IsCompact (pull K i : Set (SpecialLinearGroup m (R i))) :=
  SpecialLinearGroup.isClosedEmbedding_toGL.isCompact_preimage hc

theorem continuous_incl : Continuous (incl K) :=
  mapAlong_continuous (fun i => SpecialLinearGroup m (R i))
    (fun i => GeneralLinearGroup m (R i)) (A₁ := fun i => pull K i) (A₂ := fun i => K i)
    id (tendsto_id (x := cofinite)) (fun _ => SpecialLinearGroup.toGL)
    (Eventually.of_forall fun _ _ hx => hx) (fun _ => SpecialLinearGroup.continuous_toGL)


theorem closed_range [∀ i, T0Space (R i)] :
    IsClosed ((incl K).range : Set (Πʳ i, [GeneralLinearGroup m (R i), K i])) := by
  have hc (i : ι) : IsClosed {g : Πʳ j, [GeneralLinearGroup m (R j), K j] |
      GeneralLinearGroup.det (g i) = 1} := by
    apply isClosed_eq _ continuous_const
    have he : Continuous (fun g : Πʳ j, [GeneralLinearGroup m (R j), K j] => g i) :=
      continuous_eval i
    fun_prop
  rw [show ((incl K).range : Set (Πʳ i, [GeneralLinearGroup m (R i), K i])) =
    ⋂ i, {g | GeneralLinearGroup.det (g i) = 1} by
      ext g
      rw [Set.mem_iInter]
      exact mem_range K g]
  exact isClosed_iInter hc

variable [hK : Fact (∀ i, IsOpen (K i : Set (GeneralLinearGroup m (R i))))]

include hK in
theorem tendsto_one {X : Type*} {l : Filter X}
    (a : X → Πʳ i, [SpecialLinearGroup m (R i), pull K i]) :
    Tendsto (incl K ∘ a) l (𝓝 1) ↔ Tendsto a l (𝓝 1) := by
  classical
  constructor
  · intro h
    have ht : ∀ᶠ x in l, ∀ i, a x i ∈ pull K i :=
      h.eventually ((isOpen_forall_mem hK.out).eventually_mem
        (show ∀ i, (1 : Πʳ j, [GeneralLinearGroup m (R j), K j]) i ∈ K i from
          fun i => (K i).one_mem))
    let b : X → ∀ i, pull K i := fun x =>
      if h : ∀ i, a x i ∈ pull K i then fun i => ⟨a x i,h i⟩ else 1
    have hb : Tendsto b l (𝓝 1) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
      apply SpecialLinearGroup.isInducing_toGL.tendsto_nhds_iff.mpr
      change Tendsto (fun x => SpecialLinearGroup.toGL (b x i).val) l
        (𝓝 (SpecialLinearGroup.toGL (1 : SpecialLinearGroup m (R i))))
      rw [map_one]
      have hi := ((continuous_eval i).tendsto _).comp h
      refine hi.congr' ?_
      filter_upwards [ht] with x hx
      simp only [b, dite_eq_left hx]
      rfl
    let c := structureMap (fun i => SpecialLinearGroup m (R i)) (fun i => pull K i) cofinite
    have hc : Continuous c := isEmbedding_structureMap.continuous
    refine ((hc.tendsto _).comp hb).congr' ?_
    filter_upwards [ht] with x hx
    simp only [Function.comp_apply, b, dite_eq_left hx]
    rfl
  · intro h
    have ht := (continuous_incl K).tendsto 1
    rw [map_one] at ht
    exact ht.comp h

include hK in
theorem embedding : Topology.IsEmbedding (incl K) := by
  let _ : Fact (∀ i, IsOpen (pull K i : Set (SpecialLinearGroup m (R i)))) :=
    ⟨fun i => open_pull K i (hK.out i)⟩
  refine ⟨IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_, injective K⟩
  apply le_antisymm
  · rw [← map_le_iff_le_comap]
    exact (tendsto_one K id).mpr tendsto_id
  · exact tendsto_id'.mp ((tendsto_one K id).mp tendsto_comap)

include hK in
theorem closed_embedding [∀ i, T0Space (R i)] : Topology.IsClosedEmbedding (incl K) :=
  ⟨embedding K, closed_range K⟩

include hK in
def homeo : (Πʳ i, [SpecialLinearGroup m (R i), pull K i]) ≃ₜ (incl K).range where
  toEquiv := (onto K).toEquiv
  continuous_toFun := (continuous_incl K).subtype_mk _
  continuous_invFun := by
    apply (embedding K).isInducing.continuous_iff.mpr
    exact continuous_subtype_val.congr fun g => (onto_symm K g).symm

include hK in
theorem homeo_apply (x : Πʳ i, [SpecialLinearGroup m (R i), pull K i]) :
    homeo K x = onto K x := rfl

include hK in
theorem continuous_factor [TopologicalSpace G] :
    Continuous (factor K u hu) ↔ Continuous u := by
  rw [(embedding K).isInducing.continuous_iff]
  exact Iff.of_eq (congrArg Continuous (funext (incl_factor K u hu)))

end Product
end Liuxiv.SpecialLinearRestrictedProduct
end
