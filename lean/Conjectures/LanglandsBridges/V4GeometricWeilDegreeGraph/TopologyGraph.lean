import Mathlib

namespace DG

set_option maxHeartbeats 400000 in
theorem topologyGraph {A G : Type} [Group A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalGroup A] [Group G] [TopologicalSpace G] [CompactSpace G]
    (res : G →* A) (hbij : Function.Bijective res) (hcont : Continuous res)
    (weil geomKer : Set G) (hdense : Dense weil) (hclosed : IsClosed geomKer)
    (W : Subgroup (A × Multiplicative ℤ)) :
    let i := (MonoidHom.fst A (Multiplicative ℤ)).comp W.subtype
    let d := (MonoidHom.snd A (Multiplicative ℤ)).comp W.subtype
    let D := fun w => (d w).toAdd
    (∀ g : G, g ∈ weil ↔ ∃ w : W, i w = res g) →
    (∀ g : G, g ∈ geomKer ↔ ∃ w : W, i w = res g ∧ D w = 0) →
    Function.Injective i →
    (∀ w : W, ∃! g : G, i w = res g) ∧ Continuous i ∧ DenseRange i ∧
    IsOpen (d.ker : Set W) ∧ IsCompact (d.ker : Set W) ∧
    ∀ r : W → G, (∀ w, i w = res (r w)) →
      (∀ x y : W, r (x*y) = r x * r y) ∧ Continuous r ∧
      ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : G → H),
        (∀ g ∈ weil, ∀ h ∈ weil, a (g*h) = a g * a h) →
        (Continuous (fun w => a (r w)) ↔ ContinuousOn a geomKer) := by
  classical
  intro i d D hw hk hi
  have hc : Continuous i := continuous_fst.comp continuous_subtype_val
  have hd : Continuous d := continuous_snd.comp continuous_subtype_val
  have ho : IsOpen (d.ker : Set W) :=
    (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage hd
  have hsub (x : geomKer) : (res x.val, (1 : Multiplicative ℤ)) ∈ W := by
    obtain ⟨w,h1,h2⟩ := (hk x.val).mp x.property
    have hw' : w.val = (res x.val, (1 : Multiplicative ℤ)) :=
      Prod.ext h1 (congrArg Multiplicative.ofAdd h2)
    rw [← hw']
    exact w.property
  let f : geomKer → W := fun x => ⟨(res x.val,1),hsub x⟩
  have hf : Continuous f :=
    ((hcont.comp continuous_subtype_val).prodMk continuous_const).subtype_mk hsub
  have hfg (x : geomKer) : i (f x) = res x.val := rfl
  refine ⟨?_,hc,?_,ho,?_,?_⟩
  · intro w
    obtain ⟨g,hg⟩ := hbij.2 (i w)
    exact ⟨g,hg.symm,fun g' hg' => hbij.1 (hg'.symm.trans hg.symm)⟩
  · apply (hbij.2.denseRange.dense_image hcont hdense).mono
    rintro _ ⟨g,hg,rfl⟩
    exact (hw g).mp hg
  · have hfr : Set.range f = (d.ker : Set W) := by
      ext w
      constructor
      · rintro ⟨x,rfl⟩
        exact MonoidHom.mem_ker.mpr rfl
      · intro h
        obtain ⟨g,hg⟩ := hbij.2 (i w)
        have hg' : g ∈ geomKer := (hk g).mpr
          ⟨w,hg.symm,congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp h)⟩
        exact ⟨⟨g,hg'⟩,hi hg⟩
    have : CompactSpace geomKer := isCompact_iff_compactSpace.mp hclosed.isCompact
    rw [← hfr]
    exact isCompact_range hf
  intro r hr
  have hm (x y : W) : r (x*y) = r x * r y := by
    apply hbij.1
    rw [← hr, map_mul, map_mul, ← hr, ← hr]
  have hrc : Continuous r := by
    let e : G ≃ A := Equiv.ofBijective res hbij
    have he : Continuous e := hcont
    have heq : r = e.symm ∘ i := by
      funext w
      rw [Function.comp_apply,hr]
      exact (e.symm_apply_apply _).symm
    rw [heq]
    exact he.continuous_symm_of_equiv_compact_to_t2.comp hc
  refine ⟨hm,hrc,?_⟩
  intro H _ _ _ a ha
  have hw' (w : W) : r w ∈ weil := (hw _).mpr ⟨w,hr w⟩
  constructor
  · intro h
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hrf (x : geomKer) : r (f x) = x.val :=
      hbij.1 ((hr _).symm.trans (hfg x))
    change Continuous (fun x : geomKer => a x.val)
    simpa only [Function.comp_def,hrf] using h.comp hf
  · intro h
    let b : W →* H := MonoidHom.mk' (fun w => a (r w)) (fun x y => by
      rw [hm]
      exact ha _ (hw' x) _ (hw' y))
    apply continuous_of_continuousAt_one b
    have hmap : Set.MapsTo r (d.ker : Set W) geomKer := fun w hmem =>
      (hk _).mpr ⟨w,hr w,congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hmem)⟩
    exact (h.comp hrc.continuousOn hmap).continuousAt (ho.mem_nhds d.ker.one_mem)

end DG
