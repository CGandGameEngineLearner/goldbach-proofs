import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Glue
open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WRT
variable {X Y : Scheme.{0}} (u : Y ⟶ X) [IsFinite u] [Flat u] [LocallyOfFinitePresentation u]

set_option maxHeartbeats 400000 in
theorem freeChart {T : Scheme.{0}} (g : T ⟶ X) (x : T) :
    ∃ (R : Type) (_ : CommRing R) (v : Spec (.of R) ⟶ T) (_ : IsOpenImmersion v),
      x ∈ Set.range v ∧ ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S)
        (_ : Module.Free R S) (_ : Module.Finite R S) (s : Spec (.of S) ⟶ Y),
          IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) s (v ≫ g) u := by
  obtain ⟨R,v,hv,y,rfl⟩ := Scheme.exists_Spec_apply_eq x
  let g' := v ≫ g
  let Z := pullback g' u
  let f := pullback.fst g' u
  haveI : IsAffine Z := isAffine_of_isAffineHom f
  let S := CommRingCat.of Γ(Z, ⊤)
  let e : Spec S ≅ Z := Z.isoSpec.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e.hom ≫ f)
  have hf : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have hfl : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have hp : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; infer_instance
  rw [IsFinite.SpecMap_iff] at hf
  rw [Flat.SpecMap_iff] at hfl
  rw [LocallyOfFinitePresentation.SpecMap_iff] at hp
  algebraize [φ.hom]
  have : Module.FinitePresentation R S :=
    Module.FinitePresentation.of_finite_of_finitePresentation R S
  let p : PrimeSpectrum R := y
  have : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl S) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r,hr,hfree,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl S)
    (Localization.AtPrime p.asIdeal)
  let L := Localization.Away r
  let w := Spec.map (CommRingCat.ofHom (algebraMap R L))
  haveI : IsOpenImmersion w := IsOpenImmersion.of_isLocalization r
  have hy : y ∈ Set.range w := by
    change p ∈ Set.range (PrimeSpectrum.comap (algebraMap R L))
    rw [PrimeSpectrum.localization_away_comap_range _ r]
    exact hr
  haveI : Module.Free L (L ⊗[R] S) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers r) S)
  let s := e.hom ≫ pullback.snd g' u
  have hb : IsPullback (Spec.map φ) s g' u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e hφ.symm rfl
    rw [hφ]
    simp only [s, f, Category.assoc, pullback.condition]
  have hc := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R L S)
  refine ⟨L,_,w ≫ v,inferInstance,?_,L ⊗[R] S,_,_,inferInstance,inferInstance,
    Spec.map (CommRingCat.ofHom (S := L ⊗[R] S) Algebra.TensorProduct.includeRight.toRingHom) ≫ s,?_⟩
  · obtain ⟨z,hz⟩ := hy
    exact ⟨z,by rw [Scheme.Hom.comp_apply,hz]⟩
  · rw [Category.assoc]
    exact hc.paste_vert hb

theorem affineLocal (P : Ps Y)
    (h : ∀ (R : Type) [CommRing R] (g : Spec (.of R) ⟶ X)
       (S : Type) [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
       (s : Spec (.of S) ⟶ Y), IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) s g u →
       ∃ H : Sieve (Over.mk g), H ∈ J X (Over.mk g) ∧ ∀ (W : Over X) (f : W ⟶ Over.mk g),
         H f → Nonempty ((F u ⋙ P).obj (op W))) : Local (J X) (F u ⋙ P) := by
  classical
  intro T
  let R : Sieve T := {
    arrows W _ := Nonempty ((F u ⋙ P).obj (op W))
    downward_closed := fun h g => h.map ((F u ⋙ P).map g.op) }
  refine ⟨R, ?_,fun _ _ hf => hf⟩
  apply ((J X).close_eq_top_iff_mem R).mp
  rw [← (J X).close_close R, (J X).close_eq_top_iff_mem]
  rw [J, GrothendieckTopology.mem_over_iff]
  apply Scheme.zariskiTopology_le_fpqcTopology
  choose A c v hv hx hspec using freeChart u T.hom
  change _ ∈ (Scheme.precoverage @IsOpenImmersion).toGrothendieck _
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  refine ⟨Presieve.ofArrows (fun x => Spec (.of (A x))) v, ?_, ?_⟩
  · exact (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun x => ⟨x,hx x⟩, hv⟩
  · rintro _ _ ⟨x⟩
    apply (Sieve.overEquiv_iff _ _).mpr
    obtain ⟨S,d,al,fr,fi,s,hs⟩ := hspec x
    obtain ⟨H,hH,hsec⟩ := h (A x) (v x ≫ T.hom) S s hs
    change (R.pullback (Over.homMk (v x) : Over.mk (v x ≫ T.hom) ⟶ T)) ∈ (J X) _
    exact (J X).superset_covering (fun W f hf => hsec W f hf) hH

end WRT
