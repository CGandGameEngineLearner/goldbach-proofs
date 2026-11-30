import Lib.CM.Colmez.SectionFibreBaseChange
import Lib.ClassField.Places.InertiaFieldDVR
import Lib.ClassField.Places.InertiaFieldHensel
import Lib.ClassField.Places.InertiaFieldResidue
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.Shimura.AbelianScheme.CMModuliDescent
import Lib.Shimura.AbelianScheme.CMTypeSpecialization
import Lib.Shimura.AbelianScheme.GenericOverlap
import Lib.Shimura.Uniformisation.DivisionPointDescent
import Lib.Shimura.WeakNeron.HomExtension.OrderAction

/-!
# Global CM Sections and Néron Fibre Identification (`z^* 𝒜 ≅ T`) over Number Fields

Constructs actual global integral sections and actual integral fibre identifications `z^* 𝒜 ≅ T`
for a given integral abelian scheme `T / Spec (𝓞 L)` without ever reselecting `T`:

1. **§1. Global valuative section extension over a Dedekind domain (`existsUnique_section_of_isProper_dedekind`,
   `existsUnique_section_of_isProper_numberField`):**
   for ANY proper morphism `q : X ⟶ S` (not requiring `S` affine), ANY Dedekind domain `R` with
   fraction field `K`, ANY base map `b : Spec (of R) ⟶ S`, and ANY rational point
   `z_η : Spec (of K) ⟶ X` over `specMap (algebraMap R K) ≫ b`, there exists a UNIQUE global
   integral section `z : Spec (of R) ⟶ X` with `z ≫ q = b` and `specMap (algebraMap R K) ≫ z = z_η`.
2. **§2. Global Néron mapping property & `D`-linear isomorphism extension over `Spec (of (𝓞 L))`
   (`existsUnique_abelian_hom_numberField`, `existsUnique_abelian_linearHom_numberField`,
   `existsUnique_abelian_linearIso_numberField`):**
   combines strictly Henselian inertia-field DVR extension (`WeakNeron.existsUnique_abelian_hom`),
   fpqc descent along `Spec V ⟶ Spec R_𝔭`, local spreading, and Zariski gluing to extend any
   additive or `D`-linear generic-fibre morphism/isomorphism between abelian schemes over
   `Spec (of (𝓞 L))` uniquely across ALL of `Spec (of (𝓞 L))`.
3. **§3. End-to-end CM section & fibre identification `z^* 𝒜 ≅ T` without reselecting `T`
   (`exists_cmSection_and_fibreIso_of_genericIso`, `exists_numberField_linearIso_of_complexIso`,
   `exists_cmSection_and_fibreIso_of_numberField_point`,
   `exists_cmSection_and_fibreIso_of_countable_orbit`):**
   descends a complex-fibre `D`-linear isomorphism to a finite number field `L'` preserving the
   exact complex fibre (via torsion-point descent, `ℚ̄`-fixed Nullstellensatz specialization, and
   uniformisation rigidity), extends the rational CM point to a global integral section
   `z : Spec (of (𝓞 L')) ⟶ X`, and extends the generic-fibre isomorphism via the global Néron
   property to an actual `D`-linear fibre identification `IsGroupBaseChange (R := D) z p` for
   `T' = (Over.pullback (intBaseHom φ)).obj T`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat NumberField
open New.ModelDescent

/-! ## Section 1: Global Valuative Section Extension over a Dedekind Domain -/

section DedekindValuativeSection

variable {R K : Type} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every localization subalgebra `R_𝔭 ⊆ K` of a Dedekind domain at a prime ideal `𝔭` is a
valuation ring (equal to `K` when `𝔭 = ⊥`, a DVR when `𝔭 ≠ ⊥`). -/
private lemma valuationRing_subalgebraAtPrime (𝔭 : PrimeSpectrum R) :
    let hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors R := fun _ hx ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
    ValuationRing (Localization.subalgebra K 𝔭.asIdeal.primeCompl hle) := by
  intro hle
  let U := Localization.subalgebra K 𝔭.asIdeal.primeCompl hle
  by_cases hbot : 𝔭.asIdeal = ⊥
  · rw [ValuationRing.iff_dvd_total]
    refine ⟨fun a b ↦ ?_⟩
    by_cases ha : a = 0
    · exact Or.inr (ha ▸ dvd_zero b)
    · left
      have haK : (a : K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
      have hinv : (a : K)⁻¹ ∈ U := by
        obtain ⟨⟨x, ⟨y, hy⟩⟩, hxy⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl a
        have hx0 : x ≠ 0 := fun hx0 ↦ haK (by
          have h1 : (a : K) * algebraMap R K y = algebraMap R K x := congrArg Subtype.val hxy
          rw [hx0, map_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right
            (fun h0 ↦ hy (IsFractionRing.injective R K (h0.trans (map_zero _).symm) ▸ 𝔭.asIdeal.zero_mem)))
        have hx_mem : x ∈ 𝔭.asIdeal.primeCompl := by
          change x ∉ 𝔭.asIdeal; rw [hbot, Ideal.mem_bot]; exact hx0
        have hxK : algebraMap R K x ≠ 0 := fun h0 ↦ hx0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
        have heq : (a : K)⁻¹ = algebraMap R K y * (algebraMap R K x)⁻¹ := by
          have h1 : (a : K) * algebraMap R K y = algebraMap R K x := congrArg Subtype.val hxy
          field_simp [haK, hxK]
          exact h1.symm
        rw [heq]
        refine ⟨y, x, hx_mem, ?_⟩
        symm
        rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, inv_mul_cancel₀ hxK, mul_one]
      exact ⟨⟨(a : K)⁻¹, hinv⟩ * b, Subtype.ext (by simp [haK])⟩
  · have : IsDiscreteValuationRing U :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hbot U
    infer_instance

/-- Local spreading step: over any prime `𝔭` of a Dedekind domain `R`, a generic point of a
proper `R`-scheme `Y ⟶ Spec (of R)` extends to a section on some basic open `D(r)` with `r ∉ 𝔭`. -/
private lemma exists_away_section_at_prime {Y : Scheme.{0}} (p : Y ⟶ Spec (of R)) [IsProper p]
    (z_η : Spec (of K) ⟶ Y) (hz : z_η ≫ p = specMap (algebraMap R K)) (𝔭 : PrimeSpectrum R) :
    ∃ (r : R) (hr : r ∈ 𝔭.asIdeal.primeCompl),
      let U_r := Localization.subalgebra K (Submonoid.powers r)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr (h0 ▸ 𝔭.asIdeal.zero_mem)))
      ∃ z_r : Spec (of U_r) ⟶ Y,
        z_r ≫ p = specMap (algebraMap R U_r) ∧
        specMap U_r.val.toRingHom ≫ z_r = z_η := by
  classical
  have hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors R := fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
  let U_p := Localization.subalgebra K 𝔭.asIdeal.primeCompl hle
  have : ValuationRing U_p := valuationRing_subalgebraAtPrime (K := K) 𝔭
  have : IsFractionRing U_p K :=
    { map_units := fun y ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
      surj := fun z ↦ by
        obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
        refine ⟨⟨algebraMap R U_p a, ⟨algebraMap R U_p d,
          mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero d.2
            (IsFractionRing.injective R K ((congrArg Subtype.val h0).trans (map_zero _).symm))⟩⟩, hz⟩
      exists_of_eq := fun {x y} hxy ↦ ⟨1, by simpa using Subtype.ext hxy⟩ }
  obtain ⟨z_p, hz_p, hz_p_gen⟩ := New.WeakNeron.HomExtension.lift_point p z_η
    (specMap (algebraMap R U_p)) (by rw [hz]; exact (spMap_comp_eq U_p.val.comp_algebraMap).symm)
  have : LocallyOfFinitePresentation p := inferInstance
  obtain ⟨s, hs⟩ := ModelDescent.exists_hom_descent (algebraMap R U_p) (algebraMap R U_p)
    (𝟙 (Spec (of U_p))) (𝟙 (Spec (of R))) p (specMap (algebraMap R U_p)) z_p
    (IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩)
    (by rw [hz_p, Category.id_comp])
  -- Clear denominators of the finite set `s ⊆ U_p` with one element `r ∈ 𝔭.asIdeal.primeCompl`.
  have hrep (x : U_p) : ∃ (a : R) (d : 𝔭.asIdeal.primeCompl),
      (x : K) * algebraMap R K d = algebraMap R K a := by
    obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
    exact ⟨a, d, congrArg Subtype.val hx⟩
  choose a d hd using hrep
  let r : R := ∏ x ∈ s, (d x : R)
  have hr : r ∈ 𝔭.asIdeal.primeCompl :=
    Submonoid.prod_mem 𝔭.asIdeal.primeCompl fun x _ ↦ (d x).2
  have hr_ne : r ≠ 0 := fun h0 ↦ hr (h0 ▸ 𝔭.asIdeal.zero_mem)
  let U_r := Localization.subalgebra K (Submonoid.powers r)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr_ne))
  have hU_le : U_r ≤ U_p := by
    rintro y ⟨num, pow, ⟨n, rfl⟩, rfl⟩
    exact ⟨num, r ^ n, Submonoid.pow_mem _ hr n, rfl⟩
  let incl : U_r →+* U_p := (Subalgebra.inclusion hU_le).toRingHom
  have hincl_inj : Function.Injective incl := Subalgebra.inclusion_injective hU_le
  have hincl_comp : incl.comp (algebraMap R U_r) = algebraMap R U_p := rfl
  have hs_mem : ∀ x ∈ s, x ∈ incl.range := by
    intro x hx
    let q : R := ∏ y ∈ s.erase x, (d y : R)
    have hqr : (d x : R) * q = r := Finset.mul_prod_erase s (fun y ↦ (d y : R)) hx
    have hx_mem : (x : K) ∈ U_r := by
      refine ⟨a x * q, r, Submonoid.mem_powers r, ?_⟩
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      change algebraMap R K (a x * q) = (x : K) * algebraMap R K r
      rw [← hqr, map_mul, map_mul, ← mul_assoc, hd x]
    exact ⟨⟨(x : K), hx_mem⟩, Subtype.ext rfl⟩
  obtain ⟨z_r, hz_r_p, hz_r_hom⟩ := hs U_r incl (algebraMap R U_r) (algebraMap R U_r)
    hincl_inj hincl_comp hincl_comp hs_mem (Spec (of U_r)) (𝟙 (Spec (of U_r)))
    (specMap (algebraMap R U_r)) (specMap incl)
    (by rw [Category.comp_id, Category.id_comp])
    (spMap_comp_eq hincl_comp)
    (by rw [Category.comp_id, Category.id_comp])
  refine ⟨r, hr, z_r, by simpa using hz_r_hom, ?_⟩
  have hcomp : U_p.val.toRingHom.comp incl = U_r.val.toRingHom := rfl
  calc specMap U_r.val.toRingHom ≫ z_r
      = (specMap U_p.val.toRingHom ≫ specMap incl) ≫ z_r := by rw [spMap_comp_eq hcomp]
    _ = specMap U_p.val.toRingHom ≫ (specMap incl ≫ z_r) := Category.assoc _ _ _
    _ = specMap U_p.val.toRingHom ≫ z_p := by rw [hz_r_p]
    _ = z_η := hz_p_gen

/-- **Global valuative section extension over a Dedekind domain (`Spec (of R)`):**
for ANY proper morphism `q : X ⟶ S` (no affineness assumption on `S`), ANY Dedekind domain `R`
with fraction field `K`, ANY base morphism `b : Spec (of R) ⟶ S`, and ANY rational point
`z_η : Spec (of K) ⟶ X` with `z_η ≫ q = specMap (algebraMap R K) ≫ b`, there exists a **UNIQUE**
global integral section `z : Spec (of R) ⟶ X` satisfying `z ≫ q = b` and
`specMap (algebraMap R K) ≫ z = z_η`. -/
theorem existsUnique_section_of_isProper_dedekind {X S : Scheme.{0}} (q : X ⟶ S) [IsProper q]
    (b : Spec (of R) ⟶ S) (z_η : Spec (of K) ⟶ X)
    (hz : z_η ≫ q = specMap (algebraMap R K) ≫ b) :
    ∃! z : Spec (of R) ⟶ X, z ≫ q = b ∧ specMap (algebraMap R K) ≫ z = z_η := by
  let Y : Scheme.{0} := pullback q b
  let p : Y ⟶ Spec (of R) := pullback.snd q b
  have : IsProper p := inferInstance
  let z_ηY : Spec (of K) ⟶ Y := pullback.lift z_η (specMap (algebraMap R K)) hz
  have hz_ηY_fst : z_ηY ≫ pullback.fst q b = z_η := pullback.lift_fst _ _ _
  have hz_ηY_snd : z_ηY ≫ p = specMap (algebraMap R K) := pullback.lift_snd _ _ _
  choose r hr z_r hz_r_hom hz_r_gen using fun 𝔭 : PrimeSpectrum R ↦
    exists_away_section_at_prime (K := K) p z_ηY hz_ηY_snd 𝔭
  let U_sub (𝔭 : PrimeSpectrum R) := Localization.subalgebra K (Submonoid.powers (r 𝔭))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr 𝔭 (h0 ▸ 𝔭.asIdeal.zero_mem)))
  let π (𝔭 : PrimeSpectrum R) : Spec (of (U_sub 𝔭)) ⟶ Spec (of R) :=
    specMap (algebraMap R (U_sub 𝔭))
  have hπ_open (𝔭 : PrimeSpectrum R) : IsOpenImmersion (π 𝔭) :=
    IsOpenImmersion.of_isLocalization (r 𝔭)
  have hπ_range (𝔭 : PrimeSpectrum R) : (π 𝔭).opensRange = PrimeSpectrum.basicOpen (r 𝔭) := by
    have : IsOpenImmersion (π 𝔭) := hπ_open 𝔭
    apply SetLike.ext'
    exact PrimeSpectrum.localization_away_comap_range (U_sub 𝔭) (r 𝔭)
  let U : PrimeSpectrum R → (Spec (of R)).Opens := fun 𝔭 ↦
    have : IsOpenImmersion (π 𝔭) := hπ_open 𝔭
    (π 𝔭).opensRange
  have hU_cover : ⨆ 𝔭 : PrimeSpectrum R, U 𝔭 = ⊤ := by
    apply top_unique
    intro 𝔭 _
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨𝔭, ?_⟩
    have : IsOpenImmersion (π 𝔭) := hπ_open 𝔭
    change 𝔭 ∈ (π 𝔭).opensRange
    rw [hπ_range 𝔭]
    exact hr 𝔭
  let 𝒰 : (Spec (of R)).OpenCover := New.opensOpenCover U hU_cover
  let sU (𝔭 : PrimeSpectrum R) : (U 𝔭 : Scheme.{0}) ⟶ Y :=
    have : IsOpenImmersion (π 𝔭) := hπ_open 𝔭
    (π 𝔭).isoOpensRange.inv ≫ z_r 𝔭
  have hsU_p (𝔭 : PrimeSpectrum R) : sU 𝔭 ≫ p = (U 𝔭).ι := by
    have : IsOpenImmersion (π 𝔭) := hπ_open 𝔭
    dsimp [sU]
    rw [Category.assoc, hz_r_hom, Scheme.Hom.isoOpensRange_inv_comp]
  have hgen_lift (𝔭 : PrimeSpectrum R) :
      ∃ η_𝔭 : Spec (of K) ⟶ (U 𝔭 : Scheme.{0}),
        η_𝔭 ≫ (U 𝔭).ι = specMap (algebraMap R K) ∧ η_𝔭 ≫ sU 𝔭 = z_ηY := by
    have : IsOpenImmersion (π 𝔭) := hπ_open 𝔭
    refine ⟨specMap (U_sub 𝔭).val.toRingHom ≫ (π 𝔭).isoOpensRange.hom, ?_, ?_⟩
    · rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      exact spMap_comp_eq (U_sub 𝔭).val.comp_algebraMap
    · dsimp [sU]
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact hz_r_gen 𝔭
  have hcompat (𝔭 𝔮 : PrimeSpectrum R) :
      pullback.fst (U 𝔭).ι (U 𝔮).ι ≫ sU 𝔭 = pullback.snd (U 𝔭).ι (U 𝔮).ι ≫ sU 𝔮 := by
    obtain ⟨η_𝔭, hη_𝔭_ι, hη_𝔭_s⟩ := hgen_lift 𝔭
    obtain ⟨η_𝔮, hη_𝔮_ι, hη_𝔮_s⟩ := hgen_lift 𝔮
    let η_pq : Spec (of K) ⟶ pullback (U 𝔭).ι (U 𝔮).ι :=
      pullback.lift η_𝔭 η_𝔮 (hη_𝔭_ι.trans hη_𝔮_ι.symm)
    have hη_dom : IsSchemeTheoreticallyDominant η_pq := by
      have : IsSchemeTheoreticallyDominant (specMap (algebraMap R K)) :=
        isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R K)
      let m : pullback (U 𝔭).ι (U 𝔮).ι ⟶ Spec (of R) := pullback.fst (U 𝔭).ι (U 𝔮).ι ≫ (U 𝔭).ι
      have hm_eq : η_pq ≫ m = specMap (algebraMap R K) := by
        rw [← Category.assoc, pullback.lift_fst, hη_𝔭_ι]
      have hpb : IsPullback (𝟙 (Spec (of K))) η_pq (specMap (algebraMap R K)) m :=
        { w := by rw [Category.id_comp, hm_eq]
          isLimit' := ⟨PullbackCone.IsLimit.mk _
            (fun s ↦ s.fst)
            (fun _ ↦ Category.comp_id _)
            (fun s ↦ (cancel_mono m).1 (by rw [Category.assoc, hm_eq, s.condition]))
            (fun _ _ h₁ _ ↦ (Category.comp_id _).symm.trans h₁)⟩ }
      exact IsSchemeTheoreticallyDominant.of_isPullback hpb
    refine hom_ext_of_dominant p ?_ η_pq ?_
    · rw [Category.assoc, hsU_p, Category.assoc, hsU_p, pullback.condition]
    · rw [← Category.assoc, pullback.lift_fst, hη_𝔭_s, ← Category.assoc, pullback.lift_snd, hη_𝔮_s]
  let z_Y : Spec (of R) ⟶ Y := 𝒰.glueMorphisms sU hcompat
  have hz_Y_ι (𝔭 : PrimeSpectrum R) : (U 𝔭).ι ≫ z_Y = sU 𝔭 := 𝒰.ι_glueMorphisms sU hcompat 𝔭
  have hz_Y_p : z_Y ≫ p = 𝟙 (Spec (of R)) := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun (𝔭 : PrimeSpectrum R) ↦ ?_
    change (U 𝔭).ι ≫ z_Y ≫ p = (U 𝔭).ι ≫ 𝟙 (Spec (of R))
    rw [← Category.assoc, hz_Y_ι 𝔭, hsU_p 𝔭, Category.comp_id]
  have hz_Y_gen : specMap (algebraMap R K) ≫ z_Y = z_ηY := by
    obtain ⟨η_0, hη_0_ι, hη_0_s⟩ := hgen_lift ⟨⊥, Ideal.isPrime_bot⟩
    rw [← hη_0_ι, Category.assoc, hz_Y_ι, hη_0_s]
  refine ⟨z_Y ≫ pullback.fst q b, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hz_Y_p, Category.id_comp]
  · rw [← Category.assoc, hz_Y_gen, hz_ηY_fst]
  · intro z' ⟨hz'_q, hz'_gen⟩
    let z'_Y : Spec (of R) ⟶ Y := pullback.lift z' (𝟙 _) (by rw [hz'_q, Category.id_comp])
    have hz'_eq : z'_Y = z_Y := by
      have : IsSchemeTheoreticallyDominant (specMap (algebraMap R K)) :=
        isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R K)
      refine hom_ext_of_dominant p ?_ (specMap (algebraMap R K)) ?_
      · rw [pullback.lift_snd, hz_Y_p]
      · rw [hz_Y_gen]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hz'_gen, hz_ηY_fst]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, hz_ηY_snd]
    calc z' = z'_Y ≫ pullback.fst q b := (pullback.lift_fst _ _ _).symm
      _ = z_Y ≫ pullback.fst q b := by rw [hz'_eq]

/-- **Number-field specialization of `existsUnique_section_of_isProper_dedekind`:**
any rational point `z_η : Spec (of L) ⟶ X` of a proper scheme `q : X ⟶ S` lying over
`genericBase L ≫ b` extends uniquely to an integral section `z : Spec (of (𝓞 L)) ⟶ X` with
`z ≫ q = b` and `genericBase L ≫ z = z_η`. -/
theorem existsUnique_section_of_isProper_numberField {L : Type} [Field L] [NumberField L]
    {X S : Scheme.{0}} (q : X ⟶ S) [IsProper q]
    (b : Spec (of (𝓞 L)) ⟶ S) (z_η : Spec (of L) ⟶ X)
    (hz : z_η ≫ q = genericBase L ≫ b) :
    ∃! z : Spec (of (𝓞 L)) ⟶ X, z ≫ q = b ∧ genericBase L ≫ z = z_η :=
  existsUnique_section_of_isProper_dedekind (R := 𝓞 L) (K := L) q b z_η hz

end DedekindValuativeSection

/-! ## Section 2: Global Néron Extension of Abelian-Scheme Homomorphisms over `Spec (of (𝓞 L))` -/

section GlobalNeronExtension

open GrothendieckTopology Sheaf Precoverage

/-- **FPQC descent of a morphism between abelian schemes over a Dedekind ring `R₀`:**
given a faithfully flat injective extension `ι : R₀ →+* V` (`Flat` automatic from torsion-free,
`Surjective (specMap ι)`) compatible with `j : K₀ →+* F` on fraction fields, any morphism
`g_V : A_V ⟶ B_V` over `Spec (of V)` whose restriction to `Spec (of F)` matches a generic-fibre
morphism `f : X ⟶ Y` descends uniquely to `g : A ⟶ B` over `Spec (of R₀)` extending `f`. -/
private lemma descend_hom_of_fpqc_dedekind
    {R₀ K₀ V F : Type} [CommRing R₀] [IsDedekindDomain R₀]
    [Field K₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
    [CommRing V] [IsDomain V] [Field F] [Algebra V F] [IsFractionRing V F]
    (ι : R₀ →+* V) (j : K₀ →+* F) (hι_inj : Function.Injective ι)
    (hsq : (algebraMap V F).comp ι = j.comp (algebraMap R₀ K₀))
    (hsurj : Surjective (specMap ι))
    {A B : Over (Spec (of R₀))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of K₀))} [AddObj X] [AddObj Y]
    {p : (Over.map (specMap (algebraMap R₀ K₀))).obj X ⟶ A}
    {q : (Over.map (specMap (algebraMap R₀ K₀))).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (specMap (algebraMap R₀ K₀)) p)
    (_hq : IsGroupBaseChange (R := ℤ) (specMap (algebraMap R₀ K₀)) q)
    (f : X ⟶ Y)
    (g_V : (Over.pullback (specMap ι)).obj A ⟶ (Over.pullback (specMap ι)).obj B)
    (hcompat_F : ∀ {Z : Scheme.{0}}
      (a : Z ⟶ ((Over.pullback (specMap ι)).obj A).left) (aX : Z ⟶ X.left) (c : Z ⟶ Spec (of F)),
      a ≫ pullback.fst A.hom (specMap ι) = aX ≫ p.left →
      a ≫ pullback.snd A.hom (specMap ι) = c ≫ specMap (algebraMap V F) →
      aX ≫ X.hom = c ≫ specMap j →
      a ≫ g_V.left ≫ pullback.fst B.hom (specMap ι) = aX ≫ f.left ≫ q.left) :
    ∃ g : A ⟶ B, p ≫ g = (Over.map (specMap (algebraMap R₀ K₀))).map f ≫ q := by
  let _ : Algebra R₀ V := ι.toAlgebra
  have hι_alg : algebraMap R₀ V = ι := rfl
  have : Module.IsTorsionFree R₀ V :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hι_inj
  have : Module.Flat R₀ V := inferInstance
  have hflat_ι : Flat (specMap ι) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 ‹Module.Flat R₀ V›
  let q_V : Spec (of V) ⟶ Spec (of R₀) := specMap ι
  let A_V := (Over.pullback q_V).obj A
  let B_V := (Over.pullback q_V).obj B
  let π_A : A_V.left ⟶ A.left := pullback.fst A.hom q_V
  let π_B : B_V.left ⟶ B.left := pullback.fst B.hom q_V
  have hpb_A : IsPullback π_A A_V.hom A.hom q_V := IsPullback.of_hasPullback A.hom q_V
  have : Flat π_A := MorphismProperty.of_isPullback (P := @Flat) hpb_A.flip hflat_ι
  have : Surjective π_A := MorphismProperty.of_isPullback (P := @Surjective) hpb_A.flip hsurj
  have : QuasiCompact π_A := MorphismProperty.of_isPullback (P := @QuasiCompact) hpb_A.flip inferInstance
  let h_V : A_V.left ⟶ B.left := g_V.left ≫ π_B
  have hh_V_hom : h_V ≫ B.hom = π_A ≫ A.hom := by
    dsimp [h_V, π_B, π_A]
    have hgV_w : g_V.left ≫ pullback.snd B.hom q_V = pullback.snd A.hom q_V := g_V.w
    rw [Category.assoc, pullback.condition, ← Category.assoc, hgV_w, ← pullback.condition]
  -- Step 1: Verify the descent cocycle `pullback.fst π_A π_A ≫ h_V = pullback.snd π_A π_A ≫ h_V`
  -- by pulling back to `Spec (of (TensorProduct R₀ F F))` where `V ⊗_{R₀} V → F ⊗_{R₀} F` is injective.
  have hcocycle : pullback.fst π_A π_A ≫ h_V = pullback.snd π_A π_A ≫ h_V := by
    let _ : Algebra K₀ F := j.toAlgebra
    let _ : Algebra R₀ F := (j.comp (algebraMap R₀ K₀)).toAlgebra
    have : IsScalarTower R₀ V F := IsScalarTower.of_algebraMap_eq' hsq.symm
    have : IsScalarTower R₀ K₀ F := IsScalarTower.of_algebraMap_eq' rfl
    have hF_inj : Function.Injective (algebraMap R₀ F) :=
      j.injective.comp (IsFractionRing.injective R₀ K₀)
    have : Module.IsTorsionFree R₀ F :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr hF_inj
    have : Module.Flat R₀ F := inferInstance
    let W := TensorProduct R₀ V V
    let W_F := TensorProduct R₀ F F
    let φVF : V →ₐ[R₀] F := IsScalarTower.toAlgHom R₀ V F
    let θ : W →ₐ[R₀] W_F := Algebra.TensorProduct.map φVF φVF
    have hθ_inj : Function.Injective θ := by
      have hinjVF : Function.Injective φVF.toLinearMap := IsFractionRing.injective V F
      have h1 : Function.Injective (φVF.toLinearMap.lTensor V) :=
        Module.Flat.lTensor_preserves_injective_linearMap φVF.toLinearMap hinjVF
      have h2 : Function.Injective (φVF.toLinearMap.rTensor F) :=
        Module.Flat.rTensor_preserves_injective_linearMap φVF.toLinearMap hinjVF
      have hcomp : (θ : W → W_F) = (φVF.toLinearMap.rTensor F) ∘ (φVF.toLinearMap.lTensor V) := by
        have hlin : θ.toLinearMap = (φVF.toLinearMap.rTensor F).comp (φVF.toLinearMap.lTensor V) := by
          ext x y; rfl
        exact congrArg DFunLike.coe hlin
      rw [hcomp]
      exact h2.comp h1
    -- Both `inl ∘ j` and `inr ∘ j : K₀ →+* W_F` coincide (since `R₀ → K₀` is an epimorphism).
    let inlF : F →+* W_F := Algebra.TensorProduct.includeLeftRingHom
    let inrF : F →+* W_F := (Algebra.TensorProduct.includeRight (R := R₀) (A := F) (B := F)).toRingHom
    have hlr_eq : inlF.comp j = inrF.comp j := by
      ext x
      obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R₀) x
      have hd0 : j (algebraMap R₀ K₀ d) ≠ 0 :=
        fun h0 ↦ nonZeroDivisors.ne_zero d.2 (hF_inj (h0.trans (map_zero _).symm))
      have hdu : IsUnit (inlF (j (algebraMap R₀ K₀ d))) := (isUnit_iff_ne_zero.mpr hd0).map inlF
      apply hdu.mul_left_cancel
      have hmul : j (algebraMap R₀ K₀ d) * j x = j (algebraMap R₀ K₀ a) := by
        rw [← map_mul, mul_comm, hx]
      have hl : inlF (j (algebraMap R₀ K₀ d)) * inlF (j x) = inlF (j (algebraMap R₀ K₀ a)) := by
        rw [← map_mul, hmul]
      have hr : inlF (j (algebraMap R₀ K₀ d)) * inrF (j x) = inlF (j (algebraMap R₀ K₀ a)) := by
        have hstep : inlF (j (algebraMap R₀ K₀ d)) * inrF (j x) =
            inrF (j (algebraMap R₀ K₀ d) * j x) := by
          change (algebraMap R₀ F d ⊗ₜ[R₀] (1 : F)) * ((1 : F) ⊗ₜ[R₀] j x) =
            (1 : F) ⊗ₜ[R₀] (algebraMap R₀ F d * j x)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          calc algebraMap R₀ F (d : R₀) ⊗ₜ[R₀] j x
              = ((d : R₀) • (1 : F)) ⊗ₜ[R₀] j x := by rw [Algebra.smul_def, mul_one]
            _ = (1 : F) ⊗ₜ[R₀] ((d : R₀) • j x) := TensorProduct.smul_tmul _ _ _
            _ = (1 : F) ⊗ₜ[R₀] (algebraMap R₀ F (d : R₀) * j x) := by rw [Algebra.smul_def]
        rw [hstep, hmul]
        change (1 : F) ⊗ₜ[R₀] algebraMap R₀ F a = algebraMap R₀ F a ⊗ₜ[R₀] (1 : F)
        calc (1 : F) ⊗ₜ[R₀] algebraMap R₀ F a
            = (1 : F) ⊗ₜ[R₀] (a • (1 : F)) := by rw [Algebra.smul_def, mul_one]
          _ = (a • (1 : F)) ⊗ₜ[R₀] (1 : F) := (TensorProduct.smul_tmul _ _ _).symm
          _ = algebraMap R₀ F a ⊗ₜ[R₀] (1 : F) := by rw [Algebra.smul_def, mul_one]
      exact hl.trans hr.symm
    -- Pull back `A` to `Spec (of W)` (identifying with `pullback π_A π_A`) and `Spec (of W_F)`.
    let inlV : V →+* W := Algebra.TensorProduct.includeLeftRingHom
    let inrV : V →+* W := (Algebra.TensorProduct.includeRight (R := R₀) (A := V) (B := V)).toRingHom
    let q_W : Spec (of W) ⟶ Spec (of R₀) := specMap (algebraMap R₀ W)
    let q_WF : Spec (of W_F) ⟶ Spec (of R₀) := specMap (algebraMap R₀ W_F)
    have hq_W_l : specMap inlV ≫ q_V = q_W := spMap_comp_eq rfl
    have hq_W_r : specMap inrV ≫ q_V = q_W :=
      spMap_comp_eq (Algebra.TensorProduct.includeRight (R := R₀) (A := V) (B := V)).comp_algebraMap
    have hsq_l : θ.toRingHom.comp inlV = inlF.comp (algebraMap V F) := by
      ext v
      change θ (v ⊗ₜ[R₀] (1 : V)) = algebraMap V F v ⊗ₜ[R₀] (1 : F)
      rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
    have hsq_r : θ.toRingHom.comp inrV = inrF.comp (algebraMap V F) := by
      ext v
      change θ ((1 : V) ⊗ₜ[R₀] v) = (1 : F) ⊗ₜ[R₀] algebraMap V F v
      rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
    have hq_WF : specMap θ.toRingHom ≫ q_W = q_WF := spMap_comp_eq θ.comp_algebraMap
    -- Construct the scheme-theoretically dominant map `dom : A_{W_F} ⟶ pullback π_A π_A`.
    let A_W := pullback A.hom q_W
    let A_WF := pullback A.hom q_WF
    let lift_l : A_W ⟶ A_V.left := pullback.lift (pullback.fst A.hom q_W)
      (pullback.snd A.hom q_W ≫ specMap inlV)
      (by rw [Category.assoc, hq_W_l, pullback.condition])
    let lift_r : A_W ⟶ A_V.left := pullback.lift (pullback.fst A.hom q_W)
      (pullback.snd A.hom q_W ≫ specMap inrV)
      (by rw [Category.assoc, hq_W_r, pullback.condition])
    have hlift_eq : lift_l ≫ π_A = lift_r ≫ π_A := by
      dsimp [lift_l, lift_r, π_A]
      rw [pullback.lift_fst, pullback.lift_fst]
    let e_W : A_W ⟶ pullback π_A π_A := pullback.lift lift_l lift_r hlift_eq
    have he_W_iso : IsIso e_W := by
      let isoSpec := pullbackSpecIso (of R₀) (of V) (of V)
      have hfst_l : isoSpec.inv ≫ pullback.fst q_V q_V = specMap inlV :=
        pullbackSpecIso_inv_fst (of R₀) (of V) (of V)
      have hsnd_r : isoSpec.inv ≫ pullback.snd q_V q_V = specMap inrV :=
        pullbackSpecIso_inv_snd (of R₀) (of V) (of V)
      have hhom_l : isoSpec.hom ≫ specMap inlV = pullback.fst q_V q_V := by
        rw [← hfst_l, Iso.hom_inv_id_assoc]
      have hhom_r : isoSpec.hom ≫ specMap inrV = pullback.snd q_V q_V := by
        rw [← hsnd_r, Iso.hom_inv_id_assoc]
      have hAV_w : pullback.fst π_A π_A ≫ A_V.hom ≫ q_V = pullback.snd π_A π_A ≫ A_V.hom ≫ q_V := by
        have hcA : A_V.hom ≫ q_V = π_A ≫ A.hom := (pullback.condition (f := A.hom) (g := q_V)).symm
        rw [hcA, ← Category.assoc, pullback.condition, Category.assoc]
      let inv_s : pullback π_A π_A ⟶ Spec (of W) :=
        pullback.lift (pullback.fst π_A π_A ≫ A_V.hom) (pullback.snd π_A π_A ≫ A_V.hom)
          (by simpa [Category.assoc] using hAV_w) ≫ isoSpec.hom
      have hinv_cond : (pullback.fst π_A π_A ≫ π_A) ≫ A.hom = inv_s ≫ q_W := by
        calc (pullback.fst π_A π_A ≫ π_A) ≫ A.hom
            = pullback.fst π_A π_A ≫ (A_V.hom ≫ q_V) := by
                rw [Category.assoc]
                exact congrArg (pullback.fst π_A π_A ≫ ·) (pullback.condition (f := A.hom) (g := q_V))
          _ = (pullback.lift (pullback.fst π_A π_A ≫ A_V.hom) (pullback.snd π_A π_A ≫ A_V.hom)
                (by simpa [Category.assoc] using hAV_w) ≫ pullback.fst q_V q_V) ≫ q_V := by
                rw [pullback.lift_fst, Category.assoc]
          _ = inv_s ≫ q_W := by
                have h1 : isoSpec.hom ≫ q_W = pullback.fst q_V q_V ≫ q_V := by
                  rw [← hq_W_l, ← Category.assoc, hhom_l]
                let L_s : pullback π_A π_A ⟶ pullback q_V q_V :=
                  pullback.lift (pullback.fst π_A π_A ≫ A_V.hom) (pullback.snd π_A π_A ≫ A_V.hom)
                    (by simpa [Category.assoc] using hAV_w)
                exact (Category.assoc L_s (pullback.fst q_V q_V) q_V).trans
                  ((congrArg (L_s ≫ ·) h1.symm).trans (Category.assoc L_s isoSpec.hom q_W).symm)
      let inv_W : pullback π_A π_A ⟶ A_W := pullback.lift (pullback.fst π_A π_A ≫ π_A) inv_s hinv_cond
      refine ⟨⟨inv_W, ?_, ?_⟩⟩
      · apply pullback.hom_ext
        · simp [e_W, inv_W, lift_l, π_A]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          dsimp only [inv_s]
          rw [← cancel_mono isoSpec.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
          apply pullback.hom_ext
          · calc (e_W ≫ pullback.lift (pullback.fst π_A π_A ≫ A_V.hom)
                    (pullback.snd π_A π_A ≫ A_V.hom) _) ≫ pullback.fst q_V q_V
                = e_W ≫ pullback.fst π_A π_A ≫ A_V.hom := by rw [Category.assoc, pullback.lift_fst]
              _ = lift_l ≫ A_V.hom := by rw [← Category.assoc, pullback.lift_fst]
              _ = pullback.snd A.hom q_W ≫ specMap inlV := pullback.lift_snd _ _ _
              _ = (pullback.snd A.hom q_W ≫ isoSpec.inv) ≫ pullback.fst q_V q_V := by
                    rw [Category.assoc, hfst_l]
          · calc (e_W ≫ pullback.lift (pullback.fst π_A π_A ≫ A_V.hom)
                    (pullback.snd π_A π_A ≫ A_V.hom) _) ≫ pullback.snd q_V q_V
                = e_W ≫ pullback.snd π_A π_A ≫ A_V.hom := by rw [Category.assoc, pullback.lift_snd]
              _ = lift_r ≫ A_V.hom := by rw [← Category.assoc, pullback.lift_snd]
              _ = pullback.snd A.hom q_W ≫ specMap inrV := pullback.lift_snd _ _ _
              _ = (pullback.snd A.hom q_W ≫ isoSpec.inv) ≫ pullback.snd q_V q_V := by
                    rw [Category.assoc, hsnd_r]
      · apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp [e_W, inv_W, lift_l, π_A]
          · calc ((inv_W ≫ e_W) ≫ pullback.fst π_A π_A) ≫ pullback.snd A.hom q_V
                = inv_W ≫ lift_l ≫ pullback.snd A.hom q_V := by
                    rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc]
              _ = (inv_W ≫ pullback.snd A.hom q_W) ≫ specMap inlV := by
                    rw [pullback.lift_snd, Category.assoc]
              _ = inv_s ≫ specMap inlV := by rw [pullback.lift_snd]
              _ = pullback.fst π_A π_A ≫ A_V.hom := by
                    dsimp only [inv_s]; rw [Category.assoc, hhom_l, pullback.lift_fst]
              _ = (𝟙 (pullback π_A π_A) ≫ pullback.fst π_A π_A) ≫ pullback.snd A.hom q_V := by
                    rw [Category.id_comp]; rfl
        · apply pullback.hom_ext
          · simp [e_W, inv_W, lift_r, π_A, pullback.condition]
          · calc ((inv_W ≫ e_W) ≫ pullback.snd π_A π_A) ≫ pullback.snd A.hom q_V
                = inv_W ≫ lift_r ≫ pullback.snd A.hom q_V := by
                    rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc]
              _ = (inv_W ≫ pullback.snd A.hom q_W) ≫ specMap inrV := by
                    rw [pullback.lift_snd, Category.assoc]
              _ = inv_s ≫ specMap inrV := by rw [pullback.lift_snd]
              _ = pullback.snd π_A π_A ≫ A_V.hom := by
                    dsimp only [inv_s]; rw [Category.assoc, hhom_r, pullback.lift_snd]
              _ = (𝟙 (pullback π_A π_A) ≫ pullback.snd π_A π_A) ≫ pullback.snd A.hom q_V := by
                    rw [Category.id_comp]; rfl
    let lift_F : A_WF ⟶ A_W := pullback.lift (pullback.fst A.hom q_WF)
      (pullback.snd A.hom q_WF ≫ specMap θ.toRingHom)
      (by rw [Category.assoc, hq_WF, pullback.condition])
    have hpb_F : IsPullback lift_F (pullback.snd A.hom q_WF) (pullback.snd A.hom q_W) (specMap θ.toRingHom) := by
      have htot : IsPullback (lift_F ≫ pullback.fst A.hom q_W) (pullback.snd A.hom q_WF)
          A.hom (specMap θ.toRingHom ≫ q_W) := by
        rw [pullback.lift_fst, hq_WF]
        exact IsPullback.of_hasPullback A.hom q_WF
      exact IsPullback.of_right htot (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A.hom q_W)
    have : IsSchemeTheoreticallyDominant (specMap θ.toRingHom) :=
      isSchemeTheoreticallyDominant_specMap _ hθ_inj
    have : Flat (pullback.snd A.hom q_W) := inferInstance
    have : IsSchemeTheoreticallyDominant lift_F := IsSchemeTheoreticallyDominant.of_isPullback hpb_F.flip
    have : IsSchemeTheoreticallyDominant (lift_F ≫ e_W) := inferInstance
    -- On `A_WF`, both legs factor through `X` via the SAME `aX : A_WF ⟶ X.left`!
    let c_l : A_WF ⟶ Spec (of F) := pullback.snd A.hom q_WF ≫ specMap inlF
    let c_r : A_WF ⟶ Spec (of F) := pullback.snd A.hom q_WF ≫ specMap inrF
    have hK_eq : c_l ≫ specMap j = c_r ≫ specMap j := by
      dsimp [c_l, c_r]
      rw [Category.assoc, Category.assoc, spMap_comp_eq rfl, spMap_comp_eq rfl, hlr_eq]
    have hAX_w : pullback.fst A.hom q_WF ≫ A.hom =
        (c_l ≫ specMap j) ≫ specMap (algebraMap R₀ K₀) := by
      rw [pullback.condition, Category.assoc, Category.assoc]
      dsimp [c_l, q_WF]
      rw [spMap_comp_eq (show (j.comp (algebraMap R₀ K₀)) = algebraMap R₀ F from rfl),
        spMap_comp_eq (Algebra.TensorProduct.includeLeft.comp_algebraMap)]
    let aX : A_WF ⟶ X.left := hp.isPullback.lift (pullback.fst A.hom q_WF) (c_l ≫ specMap j) hAX_w
    have haX_p : aX ≫ p.left = pullback.fst A.hom q_WF := hp.isPullback.lift_fst _ _ _
    have haX_hom : aX ≫ X.hom = c_l ≫ specMap j := hp.isPullback.lift_snd _ _ _
    have ha1_eq : (lift_F ≫ e_W) ≫ pullback.fst π_A π_A ≫ h_V = aX ≫ f.left ≫ q.left := by
      rw [← Category.assoc, Category.assoc lift_F, pullback.lift_fst]
      refine hcompat_F (lift_F ≫ lift_l) aX c_l ?_ ?_ haX_hom
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, haX_p]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
          spMap_comp_eq hsq_l, ← spMap_comp_eq (show inlF.comp (algebraMap V F) = _ from rfl),
          ← Category.assoc]
    have ha2_eq : (lift_F ≫ e_W) ≫ pullback.snd π_A π_A ≫ h_V = aX ≫ f.left ≫ q.left := by
      rw [← Category.assoc, Category.assoc lift_F, pullback.lift_snd]
      refine hcompat_F (lift_F ≫ lift_r) aX c_r ?_ ?_ (haX_hom.trans hK_eq)
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, haX_p]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
          spMap_comp_eq hsq_r, ← spMap_comp_eq (show inrF.comp (algebraMap V F) = _ from rfl),
          ← Category.assoc]
    refine hom_ext_of_dominant B.hom ?_ (lift_F ≫ e_W) (ha1_eq.trans ha2_eq.symm)
    rw [Category.assoc, hh_V_hom, Category.assoc, hh_V_hom, ← Category.assoc, pullback.condition,
      Category.assoc]
  -- Step 2: Descend `h_V : A_V.left ⟶ B.left` along the fpqc cover `π_A : A_V.left ⟶ A.left`.
  have hP_fpqc : Presieve.singleton π_A ∈ Scheme.fpqcPrecoverage A.left := by simp
  let D : Sieve A.left := Sieve.generate (Presieve.singleton π_A)
  have hD_fpqc : D ∈ Scheme.fpqcTopology A.left :=
    mem_toGrothendieck_iff_of_isStableUnderComposition.2
      ⟨Presieve.singleton π_A, hP_fpqc, fun Z g hg ↦ ⟨Z, 𝟙 Z, g, hg, Category.id_comp g⟩⟩
  have hD : D ∈ canonicalTopology Scheme A.left := le_canonical _ _ hD_fpqc
  have hsame {Z : Scheme.{0}} (a₁ a₂ : Z ⟶ A_V.left) (heq : a₁ ≫ π_A = a₂ ≫ π_A) :
      a₁ ≫ h_V = a₂ ≫ h_V := by
    let u : Z ⟶ pullback π_A π_A := pullback.lift a₁ a₂ heq
    calc a₁ ≫ h_V = (u ≫ pullback.fst π_A π_A) ≫ h_V := by rw [pullback.lift_fst]
      _ = u ≫ pullback.fst π_A π_A ≫ h_V := Category.assoc _ _ _
      _ = u ≫ pullback.snd π_A π_A ≫ h_V := by rw [hcocycle]
      _ = (u ≫ pullback.snd π_A π_A) ≫ h_V := (Category.assoc _ _ _).symm
      _ = a₂ ≫ h_V := by rw [pullback.lift_snd]
  let values : Presieve.FamilyOfElements (yoneda.obj B.left) D.arrows := fun Z y hy ↦
    let a : Z ⟶ A_V.left := by
      have : ∃ a : Z ⟶ A_V.left, a ≫ π_A = y := by
        obtain ⟨_, a, _, ⟨⟩, rfl⟩ := hy
        exact ⟨a, rfl⟩
      exact this.choose
    a ≫ h_V
  have hval_spec {Z : Scheme.{0}} {y : Z ⟶ A.left} (hy : D.arrows y) (a : Z ⟶ A_V.left)
      (ha : a ≫ π_A = y) : values y hy = a ≫ h_V := by
    have hex : ∃ a' : Z ⟶ A_V.left, a' ≫ π_A = y := ⟨a, ha⟩
    exact hsame hex.choose a (hex.choose_spec.trans ha.symm)
  have hval_compat : values.Compatible := fun Z₁ Z₂ U u₁ u₂ y₁ y₂ hy₁ hy₂ heq ↦ by
    have ⟨_, a₁, _, ⟨⟩, ha₁⟩ := hy₁
    have ⟨_, a₂, _, ⟨⟩, ha₂⟩ := hy₂
    rw [hval_spec hy₁ a₁ ha₁, hval_spec hy₂ a₂ ha₂]
    change u₁ ≫ a₁ ≫ h_V = u₂ ≫ a₂ ≫ h_V
    rw [← Category.assoc, ← Category.assoc]
    exact hsame (u₁ ≫ a₁) (u₂ ≫ a₂) (by
      rw [Category.assoc, Category.assoc, ha₁, ha₂]
      exact heq)
  obtain ⟨g₀, hg₀⟩ := (isSheaf_yoneda_obj B.left D hD values hval_compat).exists
  have hg₀_π : π_A ≫ g₀ = h_V := by
    have hmem : D.arrows π_A := ⟨A_V.left, 𝟙 A_V.left, π_A, Presieve.singleton.mk, Category.id_comp _⟩
    have h1 := hg₀ π_A hmem
    change π_A ≫ g₀ = values π_A hmem at h1
    rw [h1, hval_spec hmem (𝟙 A_V.left) (Category.id_comp _), Category.id_comp]
  have hg₀_hom : g₀ ≫ B.hom = A.hom := by
    refine ((isSheaf_yoneda_obj (Spec (of R₀))).isSeparated D hD).ext fun Z y hy ↦ ?_
    obtain ⟨_, a, _, ⟨⟩, rfl⟩ := hy
    change (a ≫ π_A) ≫ g₀ ≫ B.hom = (a ≫ π_A) ≫ A.hom
    rw [Category.assoc, ← Category.assoc π_A, hg₀_π, hh_V_hom, Category.assoc]
  let g : A ⟶ B := Over.homMk g₀ hg₀_hom
  -- Step 3: Verify `p ≫ g = (Over.map _).map f ≫ q` by base-changing along `Spec F ⟶ Spec K₀`.
  refine ⟨g, Over.OverMorphism.ext ?_⟩
  change p.left ≫ g₀ = f.left ≫ q.left
  let X_F := pullback X.hom (specMap j)
  have hpb_XF : IsPullback (pullback.fst X.hom (specMap j)) (pullback.snd X.hom (specMap j))
      X.hom (specMap j) := IsPullback.of_hasPullback X.hom (specMap j)
  have : IsSchemeTheoreticallyDominant (specMap j) :=
    isSchemeTheoreticallyDominant_specMap _ j.injective
  have : Flat X.hom := MorphismProperty.of_isPullback (P := @Flat) hp.isPullback inferInstance
  have : IsSchemeTheoreticallyDominant (pullback.fst X.hom (specMap j)) :=
    IsSchemeTheoreticallyDominant.of_isPullback hpb_XF.flip
  refine hom_ext_of_dominant B.hom ?_ (pullback.fst X.hom (specMap j)) ?_
  · have hp_w : p.left ≫ A.hom = X.hom ≫ specMap (algebraMap R₀ K₀) := p.w
    have hq_w : q.left ≫ B.hom = Y.hom ≫ specMap (algebraMap R₀ K₀) := q.w
    rw [Category.assoc, hg₀_hom, hp_w, Category.assoc, hq_w, ← Category.assoc, Over.w]
  · have hp_w : p.left ≫ A.hom = X.hom ≫ specMap (algebraMap R₀ K₀) := p.w
    let a_F : X_F ⟶ A_V.left := pullback.lift (pullback.fst X.hom (specMap j) ≫ p.left)
      (pullback.snd X.hom (specMap j) ≫ specMap (algebraMap V F)) (by
        rw [Category.assoc, hp_w, ← Category.assoc, pullback.condition, Category.assoc,
          Category.assoc, spMap_comp_eq hsq, spMap_comp_eq rfl])
    have ha_F_π : a_F ≫ π_A = pullback.fst X.hom (specMap j) ≫ p.left := pullback.lift_fst _ _ _
    have ha_F_snd : a_F ≫ pullback.snd A.hom q_V =
        pullback.snd X.hom (specMap j) ≫ specMap (algebraMap V F) := pullback.lift_snd _ _ _
    calc pullback.fst X.hom (specMap j) ≫ p.left ≫ g₀
        = (a_F ≫ π_A) ≫ g₀ := by rw [← Category.assoc, ha_F_π]
      _ = a_F ≫ h_V := by rw [Category.assoc, hg₀_π]
      _ = pullback.fst X.hom (specMap j) ≫ f.left ≫ q.left :=
          hcompat_F a_F (pullback.fst X.hom (specMap j)) (pullback.snd X.hom (specMap j))
            ha_F_π ha_F_snd pullback.condition

/-- **Local Néron extension over the localization `U_p ⊆ L` at any prime `𝔭` of `Spec (of (𝓞 L))`:**
for any two abelian schemes `A_p, B_p / Spec (of U_p)` and any additive generic-fibre morphism
`f : X ⟶ Y` over `Spec (of L)`, there exists `g_p : A_p ⟶ B_p` extending `f`. -/
theorem exists_abelian_hom_at_prime_dvr {L : Type} [Field L] [NumberField L]
    (𝔭 : PrimeSpectrum (𝓞 L))
    {A_p B_p : Over (Spec (of (Localization.subalgebra L 𝔭.asIdeal.primeCompl
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)))))}
    [IsAbelianScheme A_p] [IsAbelianScheme B_p]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p_p : (Over.map (specMap (Localization.subalgebra L 𝔭.asIdeal.primeCompl
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem))).val.toRingHom)).obj X ⟶ A_p}
    {q_p : (Over.map (specMap (Localization.subalgebra L 𝔭.asIdeal.primeCompl
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem))).val.toRingHom)).obj Y ⟶ B_p}
    (hp_p : IsGroupBaseChange (R := ℤ) _ p_p)
    (hq_p : IsGroupBaseChange (R := ℤ) _ q_p)
    (f : X ⟶ Y) [IsAdditive f] :
    ∃ g_p : A_p ⟶ B_p,
      p_p ≫ g_p = (Over.map (specMap (Localization.subalgebra L 𝔭.asIdeal.primeCompl
        (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem))).val.toRingHom)).map f ≫ q_p := by
  let hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun _ hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
  let U_p := Localization.subalgebra L 𝔭.asIdeal.primeCompl hle
  by_cases hbot : 𝔭.asIdeal = ⊥
  · -- At `⊥`, `U_p = L`, so `specMap U_p.val.toRingHom` is an isomorphism!
    have hval_bij : Function.Bijective U_p.val.toRingHom := by
      refine ⟨Subtype.val_injective, fun z ↦ ?_⟩
      obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) z
      have hd_mem : (d : 𝓞 L) ∈ 𝔭.asIdeal.primeCompl := by
        change (d : 𝓞 L) ∉ 𝔭.asIdeal
        rw [hbot, Ideal.mem_bot]
        exact nonZeroDivisors.ne_zero d.2
      refine ⟨⟨z, ⟨a, d, hd_mem, ?_⟩⟩, rfl⟩
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      exact hz.symm
    let eR : U_p ≃+* L := RingEquiv.ofBijective U_p.val.toRingHom hval_bij
    have he_iso : IsIso (specMap U_p.val.toRingHom) :=
      ⟨⟨specMap eR.symm.toRingHom,
        (spMap_comp_eq (RingHom.ext fun x ↦ eR.apply_symm_apply x)).trans (Spec.map_id _),
        (spMap_comp_eq (RingHom.ext fun x ↦ eR.symm_apply_apply x)).trans (Spec.map_id _)⟩⟩
    have hp_iso : IsIso p_p.left :=
      MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) hp_p.isPullback.flip he_iso
    have hp_p_w : p_p.left ≫ A_p.hom = X.hom ≫ specMap U_p.val.toRingHom := p_p.w
    have hq_p_w : q_p.left ≫ B_p.hom = Y.hom ≫ specMap U_p.val.toRingHom := q_p.w
    let g_p : A_p ⟶ B_p := Over.homMk (inv p_p.left ≫ f.left ≫ q_p.left) (by
      rw [← cancel_epi p_p.left, Category.assoc, ← Category.assoc p_p.left, IsIso.hom_inv_id,
        Category.id_comp, Category.assoc, hq_p_w, ← Category.assoc, Over.w, hp_p_w])
    refine ⟨g_p, Over.OverMorphism.ext ?_⟩
    change p_p.left ≫ inv p_p.left ≫ f.left ≫ q_p.left = f.left ≫ q_p.left
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  · -- At a nonzero prime `𝔭`, use the strictly Henselian inertia field `(F, V)` of `placeOver v`.
    have : IsDiscreteValuationRing U_p :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hbot U_p
    have : IsFractionRing U_p L :=
      { map_units := fun y ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
          nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
        surj := fun z ↦ by
          obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) z
          refine ⟨⟨algebraMap (𝓞 L) U_p a, ⟨algebraMap (𝓞 L) U_p d,
            mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero d.2
              (IsFractionRing.injective (𝓞 L) L ((congrArg Subtype.val h0).trans (map_zero _).symm))⟩⟩, hz⟩
        exists_of_eq := fun {x y} hxy ↦ ⟨1, by simpa using Subtype.ext hxy⟩ }
    let v : FinPlace L := ⟨𝔭.asIdeal, 𝔭.isPrime, hbot⟩
    let φ_Ω : L →+* New.Ω := (IsAlgClosed.lift (M := New.Ω) (R := ℚ) (S := L)).toRingHom
    let _ : Algebra L New.Ω := φ_Ω.toAlgebra
    have : IsScalarTower ℚ L New.Ω := IsScalarTower.of_algebraMap_eq fun q ↦ by
      change algebraMap ℚ New.Ω q = (IsAlgClosed.lift (M := New.Ω) (R := ℚ) (S := L)) (algebraMap ℚ L q)
      rw [AlgHom.commutes]
    have : IsAlgClosure L New.Ω :=
      { isAlgClosed := inferInstance
        isAlgebraic := ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top L⟩ }
    have : IsGalois L New.Ω := {}
    let A_v : ClosurePlace := placeOver v
    have hv : IsPlaceOver A_v v := FinPlace.isPlaceOver_placeOver v
    let F := IntermediateField.fixedField (inertiaGroup Gal(New.Ω/L) A_v)
    let V := A_v.comap F.val.toRingHom
    have hSH : WeakNeron.SH V F :=
      ⟨hv.isDiscreteValuationRing_inertiaField, henselianLocalRing_inertiaField (K := L) A_v,
        hv.isAlgClosed_residue_inertiaField, inferInstance⟩
    -- Build the local injective homomorphism `ι : U_p →+* V` lying over `algebraMap L F`.
    have hmem_V (x : U_p) : algebraMap L F (x : L) ∈ V := by
      obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
      have hxL : (x : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := congrArg Subtype.val hx
      have ha_le : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) ≤ 1 :=
        A_v.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem (K := L) (Ω := New.Ω) A_v a⟩
      have hd_eq : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) = 1 := by
        have hd_le : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) ≤ 1 :=
          A_v.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem (K := L) (Ω := New.Ω) A_v d⟩
        exact le_antisymm hd_le (not_lt.mp fun hlt ↦ d.2 ((hv d).1 hlt))
      rw [ValuationSubring.mem_comap, ← A_v.valuation_le_one_iff]
      have hval_mul : A_v.valuation (F.val (algebraMap L F (x : L))) *
          A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) =
          A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) := by
        rw [← map_mul, show F.val (algebraMap L F (x : L)) = algebraMap L New.Ω (x : L) from rfl,
          ← map_mul, hxL]
      rw [hd_eq, mul_one] at hval_mul
      exact hval_mul ▸ ha_le
    let ι : U_p →+* V := ((algebraMap L F).comp U_p.val.toRingHom).codRestrict V.toSubring hmem_V
    have hι_inj : Function.Injective ι := fun u v huv ↦
      Subtype.ext ((algebraMap L F).injective (congrArg Subtype.val huv))
    have hsq : (algebraMap V F).comp ι = (algebraMap L F).comp (algebraMap U_p L) := rfl
    have hloc_ι : IsLocalHom ι := by
      constructor
      intro x hx_unit
      by_contra hx_nonunit
      have hx_max : x ∈ IsLocalRing.maximalIdeal U_p :=
        (IsLocalRing.mem_maximalIdeal x).2 hx_nonunit
      obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
      have ha_mem : a ∈ 𝔭.asIdeal := by
        have h1 : algebraMap (𝓞 L) U_p a ∈ IsLocalRing.maximalIdeal U_p := by
          rw [← hx]; exact Ideal.mul_mem_right _ _ hx_max
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff U_p 𝔭.asIdeal a).1 h1
      have ha_lt : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) < 1 :=
        (hv a).2 ha_mem
      have hd_eq : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) = 1 :=
        le_antisymm
          (A_v.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem (K := L) (Ω := New.Ω) A_v d⟩)
          (not_lt.mp fun hlt ↦ d.2 ((hv d).1 hlt))
      have hxL : (x : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := congrArg Subtype.val hx
      have hval_lt : A_v.valuation (F.val (ι x : F)) < 1 := by
        have hmul : A_v.valuation (F.val (ι x : F)) *
            A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) =
            A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) := by
          rw [← map_mul, show F.val (ι x : F) = algebraMap L New.Ω (x : L) from rfl,
            ← map_mul, hxL]
        rw [hd_eq, mul_one] at hmul
        exact hmul ▸ ha_lt
      have hval_one : A_v.valuation (F.val (ι x : F)) = 1 := by
        obtain ⟨u, hu⟩ := hx_unit
        have h1 : A_v.valuation (F.val (ι x : F)) * A_v.valuation (F.val ((u⁻¹ : Vˣ) : F)) = 1 := by
          rw [← map_mul, ← map_mul, ← hu, show ((u : V) : F) * (((u⁻¹ : Vˣ) : V) : F) = 1 from by
            exact_mod_cast Units.mul_inv u, map_one, map_one]
        have hle1 : A_v.valuation (F.val (ι x : F)) ≤ 1 := (A_v.valuation_le_one_iff _).mpr (ι x).2
        have hle2 : A_v.valuation (F.val ((u⁻¹ : Vˣ) : F)) ≤ 1 :=
          (A_v.valuation_le_one_iff _).mpr ((u⁻¹ : Vˣ) : V).2
        by_contra hne
        have hlt : A_v.valuation (F.val (ι x : F)) < 1 := lt_of_le_of_ne hle1 hne
        have hlt1 : A_v.valuation (F.val (ι x : F)) * A_v.valuation (F.val ((u⁻¹ : Vˣ) : F)) < 1 :=
          lt_of_le_of_lt (mul_le_mul' le_rfl hle2) (by simpa using hlt)
        exact hlt1.ne h1
      exact hval_lt.ne hval_one
    have hsurj_ι : Surjective (specMap ι) := ⟨fun Q ↦ by
      by_cases hQ : Q.asIdeal = ⊥
      · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
        change Ideal.comap ι ⊥ = Q.asIdeal
        rw [hQ, Ideal.comap_bot_of_injective ι hι_inj]
      · have hQ_eq : Q.asIdeal = IsLocalRing.maximalIdeal U_p :=
          IsLocalRing.eq_maximalIdeal (Q.isPrime.isMaximal hQ)
        refine ⟨IsLocalRing.closedPoint V, PrimeSpectrum.ext ?_⟩
        change Ideal.comap ι (IsLocalRing.maximalIdeal V) = Q.asIdeal
        rw [hQ_eq]
        ext y
        simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact ⟨fun h hu ↦ h (hu.map ι), fun h hu ↦ h (hloc_ι.map_nonunit y hu)⟩⟩
    -- Apply `WeakNeron.existsUnique_abelian_hom` over the strictly Henselian DVR `V`.
    let q_V : Spec (of V) ⟶ Spec (of U_p) := specMap ι
    let A_V := (Over.pullback q_V).obj A_p
    let B_V := (Over.pullback q_V).obj B_p
    let X_F := (Over.pullback (specMap (algebraMap L F))).obj X
    let Y_F := (Over.pullback (specMap (algebraMap L F))).obj Y
    let f_F : X_F ⟶ Y_F := (Over.pullback (specMap (algebraMap L F))).map f
    have : IsAdditive f_F := by
      have hcX := Variety.isGroupBaseChange_counit (O := ℤ) (A := X) (specMap (algebraMap L F))
      have hcY := Variety.isGroupBaseChange_counit (O := ℤ) (A := Y) (specMap (algebraMap L F))
      have hcomp {Z : Over (Spec (of F))} (u : Z ⟶ X_F) :
          hcY.pointEquiv (u ≫ f_F) = hcX.pointEquiv u ≫ f := by
        ext1
        simp [IsGroupBaseChange.pointEquiv, f_F, Over.pullback]
      apply isAdditive_of_universal
      apply hcY.pointEquiv.injective
      change hcY.pointEquiv ((_ + _) ≫ f_F) = hcY.pointEquiv ((_ ≫ f_F) + (_ ≫ f_F))
      rw [hcomp, hcX.pointEquiv.map_add, hcY.pointEquiv.map_add, hcomp, hcomp, add_comp]
    have hsq_sp : specMap (algebraMap L F) ≫ specMap U_p.val.toRingHom =
        specMap (algebraMap V F) ≫ q_V :=
      (spMap_comp_eq rfl).trans (spMap_comp_eq hsq).symm
    obtain ⟨_, hXF, hXF_fst⟩ := compose_linear_base_changes hsq_sp
      (Variety.isGroupBaseChange_counit (O := ℤ) (A := X) (specMap (algebraMap L F))) hp_p
    obtain ⟨_, hYF, hYF_fst⟩ := compose_linear_base_changes hsq_sp
      (Variety.isGroupBaseChange_counit (O := ℤ) (A := Y) (specMap (algebraMap L F))) hq_p
    obtain ⟨p_V, hp_V, hp_V_fst⟩ := factor_linear_base_change (specMap (algebraMap V F)) q_V rfl hXF
    obtain ⟨q_V_m, hq_V_m, hq_V_fst⟩ := factor_linear_base_change (specMap (algebraMap V F)) q_V rfl hYF
    obtain ⟨g_V, ⟨_, hg_V⟩, -⟩ := New.WeakNeron.existsUnique_abelian_hom hSH
      (AdditiveModelChange.of_linear hp_V) (AdditiveModelChange.of_linear hq_V_m) f_F
    -- Descend `g_V` along the fpqc cover `specMap ι : Spec (of V) ⟶ Spec (of U_p)`.
    obtain ⟨g_p, hg_p⟩ := descend_hom_of_fpqc_dedekind (R₀ := U_p) (K₀ := L) (V := V) (F := F)
      ι (algebraMap L F) hι_inj hsq hsurj_ι hp_p hq_p f g_V fun {Z} a aX c ha_fst ha_snd haX_hom ↦ by
        let u : Z ⟶ X_F.left := pullback.lift aX c haX_hom
        have hpV_w : p_V.left ≫ pullback.snd A_p.hom q_V = X_F.hom ≫ specMap (algebraMap V F) := p_V.w
        have hu_pV : u ≫ p_V.left = a := by
          apply pullback.hom_ext
          · rw [Category.assoc, hp_V_fst, hXF_fst, ← Category.assoc]
            change (u ≫ pullback.fst X.hom (specMap (algebraMap L F))) ≫ p_p.left = _
            rw [pullback.lift_fst, ha_fst]
          · rw [Category.assoc, hpV_w, ← Category.assoc]
            change (u ≫ pullback.snd X.hom (specMap (algebraMap L F))) ≫ specMap (algebraMap V F) = _
            rw [pullback.lift_snd, ha_snd]
        have hg_left : p_V.left ≫ g_V.left = f_F.left ≫ q_V_m.left :=
          congrArg CommaMorphism.left hg_V
        calc a ≫ g_V.left ≫ pullback.fst B_p.hom q_V
            = u ≫ (p_V.left ≫ g_V.left) ≫ pullback.fst B_p.hom q_V := by
                rw [← hu_pV, Category.assoc, Category.assoc]
          _ = u ≫ f_F.left ≫ (q_V_m.left ≫ pullback.fst B_p.hom q_V) := by
                rw [hg_left, Category.assoc]
          _ = u ≫ (f_F.left ≫ pullback.fst Y.hom (specMap (algebraMap L F))) ≫ q_p.left := by
                rw [hq_V_fst, hYF_fst, Category.assoc]; rfl
          _ = (u ≫ pullback.fst X.hom (specMap (algebraMap L F))) ≫ f.left ≫ q_p.left := by
                simp only [f_F, Over.pullback_map_left, pullback.lift_fst, Category.assoc]
          _ = aX ≫ f.left ≫ q_p.left := by rw [pullback.lift_fst]
    exact ⟨g_p, hg_p⟩

private lemma exists_abelian_hom_at_prime {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase L) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase L) q)
    (f : X ⟶ Y) [IsAdditive f] (𝔭 : PrimeSpectrum (𝓞 L)) :
    let hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun _ hx ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
    let U_p := Localization.subalgebra L 𝔭.asIdeal.primeCompl hle
    let b_p : Spec (of U_p) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_p)
    ∃ g_p : (Over.pullback b_p).obj A ⟶ (Over.pullback b_p).obj B,
      ∃ (p_p : (Over.map (specMap U_p.val.toRingHom)).obj X ⟶ (Over.pullback b_p).obj A)
        (q_p : (Over.map (specMap U_p.val.toRingHom)).obj Y ⟶ (Over.pullback b_p).obj B),
        p_p.left ≫ pullback.fst A.hom b_p = p.left ∧
        q_p.left ≫ pullback.fst B.hom b_p = q.left ∧
        p_p ≫ g_p = (Over.map (specMap U_p.val.toRingHom)).map f ≫ q_p := by
  intro hle U_p b_p
  obtain ⟨p_p, hp_p, hp_p_fst⟩ :=
    factor_linear_base_change (specMap U_p.val.toRingHom) b_p
      (spMap_comp_eq U_p.val.comp_algebraMap) hp
  obtain ⟨q_p, hq_p, hq_p_fst⟩ :=
    factor_linear_base_change (specMap U_p.val.toRingHom) b_p
      (spMap_comp_eq U_p.val.comp_algebraMap) hq
  have hp_pZ : @IsGroupBaseChange _ _ (specMap U_p.val.toRingHom) ((Over.pullback b_p).obj A) _ ℤ _
      New.instModuleObjInt X _ New.instModuleObjInt p_p :=
    IsGroupBaseChange.forgetAction inferInstance inferInstance hp_p
  have hq_pZ : @IsGroupBaseChange _ _ (specMap U_p.val.toRingHom) ((Over.pullback b_p).obj B) _ ℤ _
      New.instModuleObjInt Y _ New.instModuleObjInt q_p :=
    IsGroupBaseChange.forgetAction inferInstance inferInstance hq_p
  obtain ⟨g_p, hg_p⟩ := exists_abelian_hom_at_prime_dvr 𝔭 hp_pZ hq_pZ f
  exact ⟨g_p, p_p, q_p, hp_p_fst, hq_p_fst, hg_p⟩

/-- **Global Néron mapping property for abelian schemes over `Spec (of (𝓞 L))`:**
for ANY number field `L`, ANY two abelian schemes `A, B : Over (Spec (of (𝓞 L)))`, and ANY
additive morphism `f : X ⟶ Y` between their generic fibres over `Spec (of L)`, there exists a
**UNIQUE** global additive morphism `g : A ⟶ B` over ALL of `Spec (of (𝓞 L))` extending `f`. -/
theorem existsUnique_abelian_hom_numberField {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase L) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase L) q)
    (f : X ⟶ Y) [IsAdditive f] :
    ∃! g : A ⟶ B, IsAdditive g ∧ p ≫ g = (Over.map (genericBase L)).map f ≫ q := by
  classical
  -- Step 1: At each prime `𝔭`, extend to `U_p` and spread to a basic open `D(r 𝔭)` via `comparison_map`.
  have hspread (𝔭 : PrimeSpectrum (𝓞 L)) :
      ∃ (r : 𝓞 L) (hr : r ∈ 𝔭.asIdeal.primeCompl),
        let U_r := Localization.subalgebra L (Submonoid.powers r)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr (h0 ▸ 𝔭.asIdeal.zero_mem)))
        let b_r : Spec (of U_r) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_r)
        ∃ g_r : (Over.pullback b_r).obj A ⟶ (Over.pullback b_r).obj B,
          ∃ (p_r : (Over.map (specMap U_r.val.toRingHom)).obj X ⟶ (Over.pullback b_r).obj A)
            (q_r : (Over.map (specMap U_r.val.toRingHom)).obj Y ⟶ (Over.pullback b_r).obj B),
            p_r.left ≫ pullback.fst A.hom b_r = p.left ∧
            q_r.left ≫ pullback.fst B.hom b_r = q.left ∧
            p_r.left ≫ g_r.left = f.left ≫ q_r.left := by
    have hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun _ hx ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
    let U_p := Localization.subalgebra L 𝔭.asIdeal.primeCompl hle
    let b_p : Spec (of U_p) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_p)
    obtain ⟨g_p, p_p, q_p, hp_p_fst, hq_p_fst, hg_p⟩ := exists_abelian_hom_at_prime hp hq f 𝔭
    have hgp_w : g_p.left ≫ pullback.snd B.hom b_p = pullback.snd A.hom b_p := g_p.w
    obtain ⟨s, hs⟩ := ModelDescent.comparison_map A B ((Over.pullback b_p).obj A)
      (pullback.fst A.hom b_p) (g_p.left ≫ pullback.fst B.hom b_p)
      (IsPullback.of_hasPullback A.hom b_p) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hgp_w]; rfl)
    have hrep (x : U_p) : ∃ (a : 𝓞 L) (d : 𝔭.asIdeal.primeCompl),
        (x : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := by
      obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
      exact ⟨a, d, congrArg Subtype.val hx⟩
    choose a d hd using hrep
    let r : 𝓞 L := ∏ x ∈ s, (d x : 𝓞 L)
    have hr : r ∈ 𝔭.asIdeal.primeCompl :=
      Submonoid.prod_mem 𝔭.asIdeal.primeCompl fun x _ ↦ (d x).2
    have hr_ne : r ≠ 0 := fun h0 ↦ hr (h0 ▸ 𝔭.asIdeal.zero_mem)
    let U_r := Localization.subalgebra L (Submonoid.powers r)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hr_ne))
    have hU_le : U_r ≤ U_p := by
      rintro y ⟨num, pow, ⟨n, rfl⟩, rfl⟩
      exact ⟨num, r ^ n, Submonoid.pow_mem _ hr n, rfl⟩
    let incl : U_r →+* U_p := (Subalgebra.inclusion hU_le).toRingHom
    have hs_mem : ∀ x ∈ s, x ∈ incl.range := by
      intro x hx
      let q_el : 𝓞 L := ∏ y ∈ s.erase x, (d y : 𝓞 L)
      have hqr : (d x : 𝓞 L) * q_el = r := Finset.mul_prod_erase s (fun y ↦ (d y : 𝓞 L)) hx
      have hx_mem : (x : L) ∈ U_r := by
        refine ⟨a x * q_el, r, Submonoid.mem_powers r, ?_⟩
        symm
        rw [IsLocalization.mk'_eq_iff_eq_mul]
        change algebraMap (𝓞 L) L (a x * q_el) = (x : L) * algebraMap (𝓞 L) L r
        rw [← hqr, map_mul, map_mul, ← mul_assoc, hd x]
      exact ⟨⟨(x : L), hx_mem⟩, Subtype.ext rfl⟩
    let b_r : Spec (of U_r) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_r)
    have hb_comp : specMap incl ≫ b_r = b_p := spMap_comp_eq rfl
    let u_A : ((Over.pullback b_p).obj A).left ⟶ ((Over.pullback b_r).obj A).left :=
      pullback.lift (pullback.fst A.hom b_p) (pullback.snd A.hom b_p ≫ specMap incl)
        (by rw [Category.assoc, hb_comp, pullback.condition])
    let v_B : ((Over.pullback b_p).obj A).left ⟶ ((Over.pullback b_r).obj B).left :=
      pullback.lift (g_p.left ≫ pullback.fst B.hom b_p) (pullback.snd A.hom b_p ≫ specMap incl)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, hgp_w, Category.assoc, hb_comp])
    obtain ⟨g_r, hg_r⟩ := hs U_r incl (algebraMap (𝓞 L) U_r) (algebraMap (𝓞 L) U_r)
      (Subalgebra.inclusion_injective hU_le) rfl rfl hs_mem
      ((Over.pullback b_r).obj A) ((Over.pullback b_r).obj B)
      (pullback.fst A.hom b_r) (pullback.fst B.hom b_r) u_A v_B
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
    obtain ⟨p_r, hp_r, hp_r_fst⟩ :=
      factor_linear_base_change (specMap U_r.val.toRingHom) b_r
        (spMap_comp_eq U_r.val.comp_algebraMap) hp
    obtain ⟨q_r, hq_r, hq_r_fst⟩ :=
      factor_linear_base_change (specMap U_r.val.toRingHom) b_r
        (spMap_comp_eq U_r.val.comp_algebraMap) hq
    have hpp_w : p_p.left ≫ pullback.snd A.hom b_p = X.hom ≫ specMap U_p.val.toRingHom := p_p.w
    have hpr_w : p_r.left ≫ pullback.snd A.hom b_r = X.hom ≫ specMap U_r.val.toRingHom := p_r.w
    have hval_comp : specMap U_p.val.toRingHom ≫ specMap incl = specMap U_r.val.toRingHom :=
      spMap_comp_eq (show U_p.val.toRingHom.comp incl = U_r.val.toRingHom from rfl)
    have hp_eq : p_p.left ≫ u_A = p_r.left := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hp_p_fst, hp_r_fst]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hpp_w, Category.assoc,
          hval_comp, hpr_w]
    have hgr_w : g_r.left ≫ pullback.snd B.hom b_r = pullback.snd A.hom b_r := g_r.w
    have hqr_w : q_r.left ≫ pullback.snd B.hom b_r = Y.hom ≫ specMap U_r.val.toRingHom := q_r.w
    refine ⟨r, hr, g_r, p_r, q_r, hp_r_fst, hq_r_fst, ?_⟩
    apply pullback.hom_ext
    · have hg_p_l : p_p.left ≫ g_p.left = f.left ≫ q_p.left := congrArg CommaMorphism.left hg_p
      calc (p_r.left ≫ g_r.left) ≫ pullback.fst B.hom b_r
          = p_p.left ≫ (u_A ≫ g_r.left) ≫ pullback.fst B.hom b_r := by
              simp only [← hp_eq, Category.assoc]
        _ = p_p.left ≫ v_B ≫ pullback.fst B.hom b_r := by rw [hg_r]
        _ = (p_p.left ≫ g_p.left) ≫ pullback.fst B.hom b_p := by
              rw [pullback.lift_fst, Category.assoc]
        _ = f.left ≫ q_p.left ≫ pullback.fst B.hom b_p := by rw [hg_p_l, Category.assoc]
        _ = (f.left ≫ q_r.left) ≫ pullback.fst B.hom b_r := by
              rw [hq_p_fst, Category.assoc, hq_r_fst]
    · rw [Category.assoc, hgr_w, hpr_w, Category.assoc, hqr_w, ← Category.assoc, Over.w]
  -- Step 2: Transport each `g_r 𝔭` to `U 𝔭 = opensRange (b_r 𝔭)` and glue via `New.glueOverMorphisms`.
  choose r hr g_r p_r q_r hp_r_fst hq_r_fst hg_r_gen using hspread
  let U_sub (𝔭 : PrimeSpectrum (𝓞 L)) := Localization.subalgebra L (Submonoid.powers (r 𝔭))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr 𝔭 (h0 ▸ 𝔭.asIdeal.zero_mem)))
  let b_r (𝔭 : PrimeSpectrum (𝓞 L)) : Spec (of (U_sub 𝔭)) ⟶ Spec (of (𝓞 L)) :=
    specMap (algebraMap (𝓞 L) (U_sub 𝔭))
  have hb_open (𝔭 : PrimeSpectrum (𝓞 L)) : IsOpenImmersion (b_r 𝔭) :=
    IsOpenImmersion.of_isLocalization (r 𝔭)
  have hb_range (𝔭 : PrimeSpectrum (𝓞 L)) :
      have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
      (b_r 𝔭).opensRange = PrimeSpectrum.basicOpen (r 𝔭) := by
    have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
    apply SetLike.ext'
    exact PrimeSpectrum.localization_away_comap_range (U_sub 𝔭) (r 𝔭)
  let U : PrimeSpectrum (𝓞 L) → (Spec (of (𝓞 L))).Opens := fun 𝔭 ↦
    have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
    (b_r 𝔭).opensRange
  have hU_cover : ⨆ 𝔭 : PrimeSpectrum (𝓞 L), U 𝔭 = ⊤ := by
    apply top_unique
    intro 𝔭 _
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨𝔭, ?_⟩
    have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
    change 𝔭 ∈ (b_r 𝔭).opensRange
    rw [hb_range 𝔭]
    exact hr 𝔭
  -- Iso `(Over.pullback (U 𝔭).ι).obj C ≅ (Over.pullback (b_r 𝔭)).obj C` via `(b_r 𝔭).isoOpensRange`.
  let pullIso (𝔭 : PrimeSpectrum (𝓞 L)) (C : Over (Spec (of (𝓞 L)))) :
      ((Over.pullback (U 𝔭).ι).obj C).left ≅ ((Over.pullback (b_r 𝔭)).obj C).left :=
    have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
    { hom := pullback.lift (pullback.fst C.hom (U 𝔭).ι)
        (pullback.snd C.hom (U 𝔭).ι ≫ (b_r 𝔭).isoOpensRange.inv)
        (by rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, pullback.condition])
      inv := pullback.lift (pullback.fst C.hom (b_r 𝔭))
        (pullback.snd C.hom (b_r 𝔭) ≫ (b_r 𝔭).isoOpensRange.hom)
        (by rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let gU (𝔭 : PrimeSpectrum (𝓞 L)) :
      (Over.pullback (U 𝔭).ι).obj A ⟶ (Over.pullback (U 𝔭).ι).obj B :=
    have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
    Over.homMk ((pullIso 𝔭 A).hom ≫ (g_r 𝔭).left ≫ (pullIso 𝔭 B).inv) (by
      have hgr_w : (g_r 𝔭).left ≫ pullback.snd B.hom (b_r 𝔭) = pullback.snd A.hom (b_r 𝔭) := (g_r 𝔭).w
      change (pullIso 𝔭 A).hom ≫ (g_r 𝔭).left ≫ (pullIso 𝔭 B).inv ≫ pullback.snd B.hom (U 𝔭).ι = _
      simp only [pullIso, pullback.lift_snd, ← Category.assoc]
      rw [Category.assoc _ (g_r 𝔭).left, hgr_w]
      change ((pullIso 𝔭 A).hom ≫ pullback.snd A.hom (b_r 𝔭)) ≫ (b_r 𝔭).isoOpensRange.hom = _
      simp [pullIso])
  have hgU_gen (𝔭 : PrimeSpectrum (𝓞 L)) :
      ∃ η_𝔭 : X.left ⟶ ((Over.pullback (U 𝔭).ι).obj A).left,
        η_𝔭 ≫ pullback.fst A.hom (U 𝔭).ι = p.left ∧
        η_𝔭 ≫ (gU 𝔭).left ≫ pullback.fst B.hom (U 𝔭).ι = f.left ≫ q.left := by
    have : IsOpenImmersion (b_r 𝔭) := hb_open 𝔭
    refine ⟨(p_r 𝔭).left ≫ (pullIso 𝔭 A).inv, ?_, ?_⟩
    · rw [Category.assoc]
      change (p_r 𝔭).left ≫ (pullback.lift _ _ _ ≫ pullback.fst A.hom (U 𝔭).ι) = p.left
      rw [pullback.lift_fst, hp_r_fst]
    · have hgU_l : (gU 𝔭).left = (pullIso 𝔭 A).hom ≫ (g_r 𝔭).left ≫ (pullIso 𝔭 B).inv := rfl
      rw [hgU_l, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (p_r 𝔭).left,
        ← Category.assoc (p_r 𝔭).left, hg_r_gen, Category.assoc]
      change f.left ≫ (q_r 𝔭).left ≫ (pullback.lift _ _ _ ≫ pullback.fst B.hom (U 𝔭).ι) = _
      rw [pullback.lift_fst, hq_r_fst]
  have hcompat (𝔭 𝔮 : PrimeSpectrum (𝓞 L)) :
      pullback.fst (pullback.fst A.hom (U 𝔭).ι) (pullback.fst A.hom (U 𝔮).ι) ≫
        (gU 𝔭).left ≫ pullback.fst B.hom (U 𝔭).ι =
      pullback.snd (pullback.fst A.hom (U 𝔭).ι) (pullback.fst A.hom (U 𝔮).ι) ≫
        (gU 𝔮).left ≫ pullback.fst B.hom (U 𝔮).ι := by
    obtain ⟨η_𝔭, hη_𝔭_fst, hη_𝔭_g⟩ := hgU_gen 𝔭
    obtain ⟨η_𝔮, hη_𝔮_fst, hη_𝔮_g⟩ := hgU_gen 𝔮
    let η_pq : X.left ⟶ pullback (pullback.fst A.hom (U 𝔭).ι) (pullback.fst A.hom (U 𝔮).ι) :=
      pullback.lift η_𝔭 η_𝔮 (hη_𝔭_fst.trans hη_𝔮_fst.symm)
    have hη_dom : IsSchemeTheoreticallyDominant η_pq := by
      have : IsSchemeTheoreticallyDominant (genericBase L) :=
        isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
      have : IsSchemeTheoreticallyDominant p.left :=
        IsSchemeTheoreticallyDominant.of_isPullback hp.isPullback.flip
      have : QuasiCompact p.left :=
        MorphismProperty.of_isPullback (P := @QuasiCompact) hp.isPullback.flip inferInstance
      let m : pullback (pullback.fst A.hom (U 𝔭).ι) (pullback.fst A.hom (U 𝔮).ι) ⟶ A.left :=
        pullback.fst _ _ ≫ pullback.fst A.hom (U 𝔭).ι
      have : IsOpenImmersion (pullback.fst A.hom (U 𝔭).ι) := inferInstance
      have : IsOpenImmersion (pullback.fst A.hom (U 𝔮).ι) := inferInstance
      have : IsOpenImmersion m := inferInstance
      have hm_eq : η_pq ≫ m = p.left := by
        rw [← Category.assoc, pullback.lift_fst, hη_𝔭_fst]
      have hpb : IsPullback (𝟙 X.left) η_pq p.left m :=
        { w := by rw [Category.id_comp, hm_eq]
          isLimit' := ⟨PullbackCone.IsLimit.mk _
            (fun s ↦ s.fst)
            (fun _ ↦ Category.comp_id _)
            (fun s ↦ (cancel_mono m).1 (by rw [Category.assoc, hm_eq, s.condition]))
            (fun _ _ h₁ _ ↦ (Category.comp_id _).symm.trans h₁)⟩ }
      exact IsSchemeTheoreticallyDominant.of_isPullback hpb
    refine hom_ext_of_dominant B.hom ?_ η_pq ?_
    · have hgp_w : (gU 𝔭).left ≫ pullback.snd B.hom (U 𝔭).ι = pullback.snd A.hom (U 𝔭).ι := (gU 𝔭).w
      have hgq_w : (gU 𝔮).left ≫ pullback.snd B.hom (U 𝔮).ι = pullback.snd A.hom (U 𝔮).ι := (gU 𝔮).w
      have hl : (gU 𝔭).left ≫ pullback.fst B.hom (U 𝔭).ι ≫ B.hom = pullback.fst A.hom (U 𝔭).ι ≫ A.hom := by
        rw [pullback.condition, ← Category.assoc, hgp_w, ← pullback.condition]
      have hr : (gU 𝔮).left ≫ pullback.fst B.hom (U 𝔮).ι ≫ B.hom = pullback.fst A.hom (U 𝔮).ι ≫ A.hom := by
        rw [pullback.condition, ← Category.assoc, hgq_w, ← pullback.condition]
      rw [Category.assoc, Category.assoc, hl, Category.assoc, Category.assoc, hr,
        ← Category.assoc, ← Category.assoc, pullback.condition]
    · rw [← Category.assoc, pullback.lift_fst, hη_𝔭_g, ← Category.assoc, pullback.lift_snd, hη_𝔮_g]
  let g : A ⟶ B := New.glueOverMorphisms U hU_cover gU hcompat
  have hg_gen : p ≫ g = (Over.map (genericBase L)).map f ≫ q := by
    obtain ⟨η_0, hη_0_fst, hη_0_g⟩ := hgU_gen ⟨⊥, Ideal.isPrime_bot⟩
    have hpb_g : ((Over.pullback (U ⟨⊥, Ideal.isPrime_bot⟩).ι).map g).left =
        (gU ⟨⊥, Ideal.isPrime_bot⟩).left :=
      congrArg CommaMorphism.left (New.pullback_map_glueOverMorphisms U hU_cover gU hcompat ⟨⊥, Ideal.isPrime_bot⟩)
    apply Over.OverMorphism.ext
    change p.left ≫ g.left = f.left ≫ q.left
    calc p.left ≫ g.left
        = η_0 ≫ pullback.fst A.hom (U ⟨⊥, Ideal.isPrime_bot⟩).ι ≫ g.left := by
            rw [← Category.assoc, hη_0_fst]
      _ = η_0 ≫ ((Over.pullback (U ⟨⊥, Ideal.isPrime_bot⟩).ι).map g).left ≫
            pullback.fst B.hom (U ⟨⊥, Ideal.isPrime_bot⟩).ι := by
            simp [Over.pullback]
      _ = η_0 ≫ (gU ⟨⊥, Ideal.isPrime_bot⟩).left ≫
            pullback.fst B.hom (U ⟨⊥, Ideal.isPrime_bot⟩).ι := by rw [hpb_g]
      _ = f.left ≫ q.left := hη_0_g
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  have : IsLinear (R := ℤ) f := ⟨fun n ↦ by simp [AddGrpObj.zsmul_comp]⟩
  have hg_lin : IsLinear (R := ℤ) g := ModelDescent.isLinear_of_fibre_map hp hq f g hg_gen
  refine ⟨g, ⟨hg_lin.toIsAddMonHom, hg_gen⟩, fun g' ⟨_, hg'_gen⟩ ↦ ?_⟩
  have : IsSchemeTheoreticallyDominant p.left :=
    IsSchemeTheoreticallyDominant.of_isPullback hp.isPullback.flip
  exact Over.OverMorphism.ext (hom_ext_of_dominant B.hom (g'.w.trans g.w.symm) p.left
    ((congrArg CommaMorphism.left hg'_gen).trans (congrArg CommaMorphism.left hg_gen).symm))

/-- **Global Néron mapping property for `D`-linear homomorphisms over `Spec (of (𝓞 L))`:**
for any shared ring `D` (e.g. `D = 𝓞 k`) acting on `A` and `B`, a `D`-linear generic-fibre
morphism `f : X ⟶ Y` extends uniquely to a global `D`-linear morphism `g : A ⟶ B`. -/
theorem existsUnique_abelian_linearHom_numberField {L D : Type} [Field L] [NumberField L] [Ring D]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj D A] [ModuleObj D B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y] [ModuleObj D X] [ModuleObj D Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := D) (genericBase L) p)
    (hq : IsGroupBaseChange (R := D) (genericBase L) q)
    (f : X ⟶ Y) [IsLinear (R := D) f] :
    ∃! g : A ⟶ B, IsLinear (R := D) g ∧ p ≫ g = (Over.map (genericBase L)).map f ≫ q := by
  have hpZ : @IsGroupBaseChange _ _ (genericBase L) A _ ℤ _ New.instModuleObjInt X _ New.instModuleObjInt p :=
    IsGroupBaseChange.forgetAction inferInstance inferInstance hp
  have hqZ : @IsGroupBaseChange _ _ (genericBase L) B _ ℤ _ New.instModuleObjInt Y _ New.instModuleObjInt q :=
    IsGroupBaseChange.forgetAction inferInstance inferInstance hq
  obtain ⟨g, ⟨_, hg_gen⟩, huniq⟩ :=
    @existsUnique_abelian_hom_numberField L _ _ A B _ _ X Y _ _ p q hpZ hqZ f inferInstance
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  have hg_lin : IsLinear (R := D) g := ModelDescent.isLinear_of_fibre_map hp hq f g hg_gen
  refine ⟨g, ⟨hg_lin, hg_gen⟩, fun g' ⟨hg'_lin, hg'_gen⟩ ↦
    huniq g' ⟨hg'_lin.toIsAddMonHom, hg'_gen⟩⟩

/-- **Global Néron isomorphism extension over `Spec (of (𝓞 L))` (`D`-linear, ZERO reselection):**
if two abelian schemes `A, B / Spec (of (𝓞 L))` have a `D`-linear generic-fibre isomorphism
`e_η : X ≅ Y`, then `e_η` extends **UNIQUELY** to a global `D`-linear isomorphism `e : A ≅ B`
over ALL of `Spec (of (𝓞 L))`. -/
theorem existsUnique_abelian_linearIso_numberField {L D : Type} [Field L] [NumberField L] [Ring D]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj D A] [ModuleObj D B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y] [ModuleObj D X] [ModuleObj D Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := D) (genericBase L) p)
    (hq : IsGroupBaseChange (R := D) (genericBase L) q)
    (e_η : X ≅ Y) [IsLinear (R := D) e_η.hom] :
    ∃ e : A ≅ B, IsLinear (R := D) e.hom ∧ IsLinear (R := D) e.inv ∧
      p ≫ e.hom = (Over.map (genericBase L)).map e_η.hom ≫ q ∧
      q ≫ e.inv = (Over.map (genericBase L)).map e_η.inv ≫ p := by
  have he_inv : IsLinear (R := D) e_η.inv := by
    have hadd : IsAdditive e_η.inv := isAdditive_of_universal (by
      apply (cancel_mono e_η.hom).mp
      simp [add_comp, Category.assoc])
    refine { toIsAddMonHom := hadd, smul_id_comp := fun c ↦ ?_ }
    apply (cancel_mono e_η.hom).mp
    rw [Category.assoc, e_η.inv_hom_id, Category.comp_id, IsLinear.smul_comp, e_η.inv_hom_id]
  obtain ⟨g, ⟨hg_lin, hg_gen⟩, -⟩ := existsUnique_abelian_linearHom_numberField hp hq e_η.hom
  obtain ⟨g', ⟨hg'_lin, hg'_gen⟩, -⟩ := existsUnique_abelian_linearHom_numberField hq hp e_η.inv
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  have : IsSchemeTheoreticallyDominant p.left :=
    IsSchemeTheoreticallyDominant.of_isPullback hp.isPullback.flip
  have : IsSchemeTheoreticallyDominant q.left :=
    IsSchemeTheoreticallyDominant.of_isPullback hq.isPullback.flip
  have hg_l : p.left ≫ g.left = e_η.hom.left ≫ q.left := congrArg CommaMorphism.left hg_gen
  have hg'_l : q.left ≫ g'.left = e_η.inv.left ≫ p.left := congrArg CommaMorphism.left hg'_gen
  have hgg' : g ≫ g' = 𝟙 A := by
    apply Over.OverMorphism.ext
    refine hom_ext_of_dominant A.hom ((Over.w (g ≫ g')).trans (Over.w (𝟙 A)).symm) p.left ?_
    have hid : e_η.hom.left ≫ e_η.inv.left = 𝟙 X.left := congrArg CommaMorphism.left e_η.hom_inv_id
    change p.left ≫ g.left ≫ g'.left = p.left ≫ 𝟙 A.left
    rw [← Category.assoc, hg_l, Category.assoc, hg'_l, ← Category.assoc, hid]
    exact (Category.id_comp p.left).trans (Category.comp_id p.left).symm
  have hg'g : g' ≫ g = 𝟙 B := by
    apply Over.OverMorphism.ext
    refine hom_ext_of_dominant B.hom ((Over.w (g' ≫ g)).trans (Over.w (𝟙 B)).symm) q.left ?_
    have hid : e_η.inv.left ≫ e_η.hom.left = 𝟙 Y.left := congrArg CommaMorphism.left e_η.inv_hom_id
    change q.left ≫ g'.left ≫ g.left = q.left ≫ 𝟙 B.left
    rw [← Category.assoc, hg'_l, Category.assoc, hg_l, ← Category.assoc, hid]
    exact (Category.id_comp q.left).trans (Category.comp_id q.left).symm
  exact ⟨⟨g, g', hgg', hg'g⟩, hg_lin, hg'_lin, hg_gen, hg'_gen⟩

end GlobalNeronExtension

/-! ## Section 3: Actual CM Section & Fibre Identification (`z^* 𝒜 ≅ T`) Without Reselecting `T` -/

section CMSectionAndFibreIdentification

open scoped MonoidalCategory

/-- **Exact-field CM section & fibre identification from a generic-fibre `D`-linear isomorphism
(ZERO field extension, ZERO reselection of `T`):**
given a proper morphism `q : X ⟶ S`, an abelian scheme `𝒜 / X` with `D`-action, a rational point
`z_η : Spec (of L) ⟶ X` over `genericBase L ≫ b`, a GIVEN integral abelian scheme
`T / Spec (of (𝓞 L))`, and a `D`-linear generic-fibre isomorphism
`e_η : (Over.pullback (genericBase L)).obj T ≅ (Over.pullback z_η).obj 𝒜`:
1. `z_η` extends uniquely to a global integral section `z : Spec (of (𝓞 L)) ⟶ X` (`z ≫ q = b`,
   `genericBase L ≫ z = z_η`);
2. `e_η` extends uniquely via the Global Néron Mapping Property to an actual `D`-linear fibre
   identification `p : (Over.map z).obj T ⟶ 𝒜` (`IsGroupBaseChange (R := D) z p`) whose generic
   fibre over `Spec (of L)` recovers `e_η`. -/
theorem exists_cmSection_and_fibreIso_of_genericIso {L D : Type} [Field L] [NumberField L] [Ring D]
    {X S : Scheme.{0}} (q : X ⟶ S) [IsProper q]
    (𝒜 : Over X) [IsAbelianScheme 𝒜] [ModuleObj D 𝒜]
    (b : Spec (of (𝓞 L)) ⟶ S) (z_η : Spec (of L) ⟶ X)
    (hz : z_η ≫ q = genericBase L ≫ b)
    (T : Over (Spec (of (𝓞 L)))) [IsAbelianScheme T] [ModuleObj D T]
    (e_η : (Over.pullback (genericBase L)).obj T ≅ (Over.pullback z_η).obj 𝒜)
    [IsLinear (R := D) e_η.hom] :
    ∃ (z : Spec (of (𝓞 L)) ⟶ X) (p : (Over.map z).obj T ⟶ 𝒜),
      z ≫ q = b ∧ genericBase L ≫ z = z_η ∧
      IsGroupBaseChange (R := D) z p ∧
      pullback.fst T.hom (genericBase L) ≫ p.left = e_η.hom.left ≫ pullback.fst 𝒜.hom z_η := by
  obtain ⟨z, ⟨hz_q, hz_gen⟩, -⟩ := existsUnique_section_of_isProper_numberField q b z_η hz
  let B := (Over.pullback z).obj 𝒜
  have hcT := Variety.isGroupBaseChange_counit (O := D) (A := T) (genericBase L)
  have hc𝒜 := Variety.isGroupBaseChange_counit (O := D) (A := 𝒜) z_η
  obtain ⟨qB, hqB, hqB_fst⟩ := factor_linear_base_change (genericBase L) z hz_gen hc𝒜
  obtain ⟨e, he_lin, _, he_gen, -⟩ :=
    existsUnique_abelian_linearIso_numberField hcT hqB e_η
  have : IsLinear (R := D) e.hom := he_lin
  obtain ⟨p, hp, hp_left⟩ := isGroupBaseChange_of_pullback_linearIso z e
  refine ⟨z, p, hz_q, hz_gen, hp, ?_⟩
  have he_l : pullback.fst T.hom (genericBase L) ≫ e.hom.left = e_η.hom.left ≫ qB.left :=
    congrArg CommaMorphism.left he_gen
  rw [hp_left, ← Category.assoc, he_l, Category.assoc, hqB_fst]; rfl

/-- **Complex-torus rigidity lemma:** an additive endomorphism `h : F₀ ⟶ F₀` of a uniformised
complex abelian variety `(F₀, u : Uniformisation F₀ V)` that fixes every torsion point (`m • q = 0`
for all `m ≠ 0`) is the identity `𝟙 F₀`. -/
private lemma eq_id_of_fixes_torsion {F₀ : Over (Spec (of ℂ))} [IsAbelianScheme F₀]
    {V : Type} [FinComplexSpace V] (u : Uniformisation F₀ V)
    (h : F₀ ⟶ F₀) [IsAdditive h]
    (htors : ∀ (m : ℕ), m ≠ 0 → ∀ q : ComplexPoint F₀, m • q = 0 → q ≫ h = q) :
    h = 𝟙 F₀ := by
  let δ : F₀ ⟶ F₀ := h - 𝟙 F₀
  have : IsAdditive δ := isAdditive_of_universal (by
    simp only [δ, AddGrpObj.comp_sub, AddMonObj.add_comp, Category.comp_id]
    abel_nf)
  have hδ_tors (m : ℕ) (hm : m ≠ 0) (q : ComplexPoint F₀) (hq : m • q = 0) : q ≫ δ = 0 := by
    change q ≫ (h - 𝟙 F₀) = 0
    rw [AddGrpObj.comp_sub, htors m hm q hq, Category.comp_id, sub_self]
  let γ : V →+ ComplexPoint F₀ :=
    { toFun := fun v ↦ u.expMap v ≫ δ
      map_zero' := by rw [map_zero, AddMonObj.zero_comp]
      map_add' := fun x y ↦ by rw [map_add, add_comp] }
  have hγ_hol : HolomorphicAt (atGeneric γ) 0 := (u.immersive 0).1.comp_hom δ.left
  obtain ⟨Δ, hΔ⟩ := u.universal γ hγ_hol
  have hΔ_lat (v₀ : V) (hv₀ : v₀ ∈ u.lattice) : Δ v₀ = 0 := by
    -- For every `n : ℕ`, `(1 / (n + 1) : ℂ) • Δ v₀ ∈ u.lattice` since `(n + 1) • expMap ((1/(n+1)) v₀) = 0`.
    have hdiv (n : ℕ) : (((n + 1 : ℕ) : ℂ)⁻¹ • Δ v₀) ∈ u.lattice := by
      have hm : n + 1 ≠ 0 := Nat.succ_ne_zero n
      let v : V := ((n + 1 : ℕ) : ℂ)⁻¹ • v₀
      have hv_tors : (n + 1) • u.expMap v = 0 := by
        rw [← map_nsmul, ← u.eq_zero_iff]
        have hns : (n + 1) • v = v₀ := by
          dsimp [v]
          rw [← Nat.cast_smul_eq_nsmul ℂ (n + 1), smul_smul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]
        rwa [hns]
      have h0 : u.expMap (Δ v) = 0 := (hΔ v).trans (hδ_tors (n + 1) hm (u.expMap v) hv_tors)
      have hmem : Δ v ∈ u.lattice := (u.eq_zero_iff _).2 h0
      simpa only [v, map_smul] using hmem
    -- As `n → ∞`, `((n + 1 : ℕ) : ℂ)⁻¹ • Δ v₀ → 0` in the discrete lattice `u.lattice`.
    have htend : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ)⁻¹ • Δ v₀)) Filter.atTop (nhds 0) := by
      have hinvR : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      have hinvC : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
        have h := (Complex.continuous_ofReal.tendsto 0).comp hinvR
        simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
          Complex.ofReal_zero] using h
      simpa using hinvC.smul_const (Δ v₀)
    have hzero_open : IsOpen ({(0 : u.lattice)} : Set u.lattice) := isOpen_discrete _
    rw [isOpen_induced_iff] at hzero_open
    obtain ⟨U, hU_open, hU_eq⟩ := hzero_open
    have h0U : (0 : V) ∈ U := by
      have : (0 : u.lattice) ∈ ((Subtype.val : u.lattice → V) ⁻¹' U) := by
        rw [hU_eq]; exact Set.mem_singleton _
      exact this
    obtain ⟨n, hn⟩ := (htend.eventually (hU_open.mem_nhds h0U)).exists
    have hmemU : (⟨(((n + 1 : ℕ) : ℂ)⁻¹ • Δ v₀), hdiv n⟩ : u.lattice) ∈
        ((Subtype.val : u.lattice → V) ⁻¹' U) := hn
    rw [hU_eq, Set.mem_singleton_iff, Subtype.ext_iff] at hmemU
    change (((n + 1 : ℕ) : ℂ)⁻¹ • Δ v₀) = 0 at hmemU
    exact (smul_eq_zero.1 hmemU).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  have hΔ_zero : Δ = 0 := by
    have hΔ_eq (v : V) : Δ v = 0 := by
      have hv : v ∈ Submodule.span ℝ (u.lattice : Set V) := by
        rw [IsZLattice.span_top (K := ℝ) (L := u.lattice)]; trivial
      refine Submodule.span_induction (fun x hx ↦ hΔ_lat x hx) (map_zero Δ)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by
          rw [show r • x = (r : ℂ) • x from (Complex.coe_smul r x).symm, map_smul, hx, smul_zero]) hv
    ext v
    exact hΔ_eq v
  have hδ_zero : ∀ v : V, u.expMap v ≫ δ = 0 := fun v ↦ by
    change γ v = 0
    rw [← hΔ v, hΔ_zero]
    exact map_zero u.expMap
  have hsep : IsSeparatingFamily fun v : V ↦ (u.expMap v).left := by
    have hred : IsReduced F₀.left := by
      have : ∀ x : F₀.left, _root_.IsReduced (F₀.left.presheaf.stalk x) := fun x ↦ by
        have := RegularLocal.isRegularLocalRing_stalk_of_smooth F₀.hom x
        have := RegularLocal.IsRegularLocalRing.isDomain (R := F₀.left.presheaf.stalk x)
        infer_instance
      exact isReduced_of_isReduced_stalk F₀.left
    refine ⟨hred, ?_⟩
    have hbase : IsDenseFamily (fun _ : Unit ↦ 𝟙 (Spec (of ℂ))) := by
      rw [IsDenseFamily, DenseRange, dense_iff_closure_eq]
      exact Set.eq_univ_of_forall fun x ↦ subset_closure ⟨(), Subsingleton.elim _ x⟩
    refine hbase.of_fibres F₀.hom fun _ y hy ↦ ?_
    obtain ⟨v, hv⟩ := u.surjective (Over.homMk y hy)
    exact ⟨v, congrArg CommaMorphism.left hv⟩
  exact hsep.hom_ext (e := fun v ↦ u.expMap v) fun v ↦ by
    have hv := hδ_zero v
    change u.expMap v ≫ (h - 𝟙 F₀) = 0 at hv
    rw [AddGrpObj.comp_sub, sub_eq_zero] at hv
    exact hv

/-- **Exact complex-fibre-preserving number-field descent of a `D`-linear isomorphism between
abelian varieties:**
given two abelian varieties `A_L, B_L / Spec (of L)` (`L` a number field with `i : L →+* ℂ`) and
a common uniformised complex fibre `(F₀, u, y_A, y_B)` (`IsGroupBaseChange (R := D)` along
`specMap i`), there exist a finite number field `L' : IntermediateField ℚ ℂ` (`[NumberField L']`),
`φ : L →+* L'` with `L'.val.toRingHom.comp φ = i`, and a `D`-linear isomorphism
`e : (Over.pullback (specMap φ)).obj A_L ≅ (Over.pullback (specMap φ)).obj B_L` over `Spec (of L')`
whose pullback to `Spec (of ℂ)` **LITERALLY** sends `y_A` to `y_B` (no change to the complex
fibre identification or period lattice!). -/
theorem exists_numberField_linearIso_of_complexIso {L D : Type} [Field L] [NumberField L] [Ring D]
    (i : L →+* ℂ)
    (A_L B_L : Over (Spec (of L))) [IsAbelianScheme A_L] [IsAbelianScheme B_L]
    [ModuleObj D A_L] [ModuleObj D B_L]
    (F₀ : Over (Spec (of ℂ))) [IsAbelianScheme F₀] [ModuleObj D F₀]
    {V : Type} [FinComplexSpace V] (u : Uniformisation F₀ V)
    {y_A : (Over.map (specMap i)).obj F₀ ⟶ A_L}
    {y_B : (Over.map (specMap i)).obj F₀ ⟶ B_L}
    (hy_A : IsGroupBaseChange (R := D) (specMap i) y_A)
    (hy_B : IsGroupBaseChange (R := D) (specMap i) y_B) :
    ∃ (L' : IntermediateField ℚ ℂ) (_ : NumberField L') (φ : L →+* L'),
      L'.val.toRingHom.comp φ = i ∧
      ∃ e : (Over.pullback (specMap φ)).obj A_L ≅ (Over.pullback (specMap φ)).obj B_L,
        IsLinear (R := D) e.hom ∧ IsLinear (R := D) e.inv ∧
        ∃ (y_A' : (Over.map (specMap L'.val.toRingHom)).obj F₀ ⟶ (Over.pullback (specMap φ)).obj A_L)
          (y_B' : (Over.map (specMap L'.val.toRingHom)).obj F₀ ⟶ (Over.pullback (specMap φ)).obj B_L),
          IsGroupBaseChange (R := D) (specMap L'.val.toRingHom) y_A' ∧
          IsGroupBaseChange (R := D) (specMap L'.val.toRingHom) y_B' ∧
          y_A'.left ≫ pullback.fst A_L.hom (specMap φ) = y_A.left ∧
          y_B'.left ≫ pullback.fst B_L.hom (specMap φ) = y_B.left ∧
          y_A' ≫ e.hom = y_B' := by
  classical
  -- Step 1: Spread the complex-fibre `D`-linear isomorphism to `B = Algebra.adjoin F_alg s ⊆ ℂ`
  -- where `F_alg = algebraicClosure ℚ ℂ` contains ALL number fields inside `ℂ`.
  obtain ⟨s, hs⟩ := exists_linear_comparison_coefficients i i A_L B_L hy_A hy_B
  let F_alg : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ
  have : IsAlgClosed F_alg := IsAlgClosure.isAlgClosed ℚ
  let B : Subalgebra F_alg ℂ := Algebra.adjoin F_alg (s : Set ℂ)
  have hB_fg : B.FG := ⟨s, by simp [B]⟩
  have : Algebra.FiniteType F_alg B := (Subalgebra.fg_iff_finiteType B).mp hB_fg
  let i_alg : L →ₐ[ℚ] ℂ := { i with commutes' := fun q ↦ RingHom.map_rat_algebraMap i q }
  have hi_alg (c : L) : IsAlgebraic ℚ (i c) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) c).map i_alg).isAlgebraic
  have hi_mem (c : L) : i c ∈ B := by
    let c' : F_alg := ⟨i c, mem_algebraicClosure_iff.mpr (hi_alg c)⟩
    exact B.algebraMap_mem c'
  let aB : L →+* B := i.codRestrict B.toSubring hi_mem
  have haB_comp : B.val.toRingHom.comp aB = i := rfl
  obtain ⟨eB, heB_lin, uB, huB, huB_A, huB_B⟩ :=
    hs B B.val.toRingHom aB aB Subtype.val_injective haB_comp haB_comp fun x hx ↦
      ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  have : IsLinear (R := D) eB.hom := heB_lin
  -- Step 2: Specialize `B` via a `F_alg`-algebra map `p_alg : B →ₐ[F_alg] F_alg` (fixing ALL of `ℚ̄`!).
  obtain ⟨p_alg, _⟩ := New.nullstellensatz_exists_le_ker (k := F_alg) (A := B) (J := ⊥) bot_ne_top
  -- Extract ONE finite number field `L' ⊆ F_alg ⊆ ℂ` containing `i(L)` and `p_alg(s)`.
  let L_i : IntermediateField ℚ ℂ := i_alg.fieldRange
  have hLi_fin : FiniteDimensional ℚ L_i :=
    (AlgEquiv.ofBijective i_alg.rangeRestrict
      ⟨fun x y h ↦ i.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).toLinearEquiv.finiteDimensional
  let L' : IntermediateField ℚ ℂ :=
    L_i ⊔ IntermediateField.adjoin ℚ ((s.attach.image fun x ↦ (p_alg ⟨x.1, Algebra.subset_adjoin x.2⟩ : ℂ)) : Set ℂ)
  have hL'_fin : FiniteDimensional ℚ L' := by
    have h2 : FiniteDimensional ℚ
        (IntermediateField.adjoin ℚ ((s.attach.image fun x ↦ (p_alg ⟨x.1, Algebra.subset_adjoin x.2⟩ : ℂ)) : Set ℂ)) := by
      refine IntermediateField.finiteDimensional_adjoin fun y hy ↦ ?_
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨x, -, rfl⟩
      exact (mem_algebraicClosure_iff.mp (p_alg ⟨x.1, Algebra.subset_adjoin x.2⟩).2).isIntegral
    exact IntermediateField.finiteDimensional_sup L_i _
  have : NumberField L' := ⟨⟩
  -- Restrict `eB` from `B` to `R_s = Algebra.adjoin L_i s ⊆ B`, then map `R_s →+* L'` via `p_alg`.
  let R_s : Subalgebra L_i ℂ := Algebra.adjoin L_i (s : Set ℂ)
  have hRs_le_B : (R_s : Set ℂ) ⊆ (B : Set ℂ) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap c =>
      obtain ⟨l, hl⟩ := c.2
      change (c : ℂ) ∈ B
      rw [← hl]
      exact hi_mem l
    | add _ _ _ _ hx hy => exact B.add_mem hx hy
    | mul _ _ _ _ hx hy => exact B.mul_mem hx hy
  let incl_Rs : R_s →+* B :=
    { toFun := fun x ↦ ⟨x.1, hRs_le_B x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hp_mem_L' : ∀ x : R_s, (p_alg (incl_Rs x) : ℂ) ∈ L' := by
    rintro ⟨y, hy⟩
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      exact (le_sup_right : _ ≤ L') (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)))
    | algebraMap c =>
      have halg : IsAlgebraic ℚ (c : ℂ) := by
        obtain ⟨l, hl⟩ := c.2
        rw [← hl]
        exact hi_alg l
      let c_alg : F_alg := ⟨(c : ℂ), mem_algebraicClosure_iff.mpr halg⟩
      have heq : incl_Rs ⟨algebraMap L_i ℂ c, R_s.algebraMap_mem c⟩ = algebraMap F_alg B c_alg :=
        Subtype.ext rfl
      rw [heq, p_alg.commutes]
      exact (le_sup_left : L_i ≤ L') c.2
    | add u v hu hv h1 h2 =>
      change (p_alg (incl_Rs (⟨u, hu⟩ + ⟨v, hv⟩)) : ℂ) ∈ L'
      rw [map_add, map_add, IntermediateField.coe_add]
      exact L'.add_mem h1 h2
    | mul u v hu hv h1 h2 =>
      change (p_alg (incl_Rs (⟨u, hu⟩ * ⟨v, hv⟩)) : ℂ) ∈ L'
      rw [map_mul, map_mul, IntermediateField.coe_mul]
      exact L'.mul_mem h1 h2
  let σ : R_s →+* L' := ((algebraMap F_alg ℂ).comp (p_alg.toRingHom.comp incl_Rs)).codRestrict L'.toSubring hp_mem_L'
  let aRs : L →+* R_s := i.codRestrict R_s.toSubring fun c ↦ R_s.algebraMap_mem ⟨i c, ⟨c, rfl⟩⟩
  let φ : L →+* L' := σ.comp aRs
  have hφ_comp : L'.val.toRingHom.comp φ = i := by
    ext c
    change (p_alg (incl_Rs (aRs c)) : ℂ) = i c
    let c_alg : F_alg := ⟨i c, mem_algebraicClosure_iff.mpr (hi_alg c)⟩
    have heq : incl_Rs (aRs c) = algebraMap F_alg B c_alg := Subtype.ext rfl
    rw [heq, p_alg.commutes]
    rfl
  -- Step 3: Instantiate `hs` on `R_s` and pull along `σ : R_s →+* L'` to get `e : A_{L'} ≅ B_{L'}`!
  obtain ⟨eRs', heRs'_lin, uRs, huRs, huRs_A, huRs_B⟩ :=
    hs R_s R_s.val.toRingHom aRs aRs Subtype.val_injective rfl rfl fun x hx ↦
      ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  have : IsLinear (R := D) eRs'.hom := heRs'_lin
  -- Pull `eRs'` along `σ : R_s →+* L'` to get `e : A_{L'} ≅ B_{L'}`!
  let A_L' := (Over.pullback (specMap φ)).obj A_L
  let B_L' := (Over.pullback (specMap φ)).obj B_L
  have hcA_Rs := Variety.isGroupBaseChange_counit (O := D) (A := A_L) (specMap aRs)
  have hcB_Rs := Variety.isGroupBaseChange_counit (O := D) (A := B_L) (specMap aRs)
  have hcA_L' := Variety.isGroupBaseChange_counit (O := D) (A := A_L) (specMap φ)
  have hcB_L' := Variety.isGroupBaseChange_counit (O := D) (A := B_L) (specMap φ)
  obtain ⟨rA, hrA, hrA_fst⟩ := factor_linear_base_change (specMap σ) (specMap aRs) (spMap_comp_eq rfl) hcA_L'
  obtain ⟨rB, hrB, hrB_fst⟩ := factor_linear_base_change (specMap σ) (specMap aRs) (spMap_comp_eq rfl) hcB_L'
  -- Pull back `eRs'.hom` and `eRs'.inv` along `specMap σ`.
  let e_hom : A_L' ⟶ B_L' := hrB.pointEquiv.symm (rA ≫ eRs'.hom)
  let e_inv : B_L' ⟶ A_L' := hrA.pointEquiv.symm (rB ≫ eRs'.inv)
  have he_hom_spec : (Over.map (specMap σ)).map e_hom ≫ rB = rA ≫ eRs'.hom :=
    hrB.pointEquiv.apply_symm_apply _
  have he_inv_spec : (Over.map (specMap σ)).map e_inv ≫ rA = rB ≫ eRs'.inv :=
    hrA.pointEquiv.apply_symm_apply _
  have he_hom_inv : e_hom ≫ e_inv = 𝟙 A_L' := by
    apply hrA.pointEquiv.injective
    simp only [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      he_inv_spec]
    rw [← Category.assoc, he_hom_spec, Category.assoc, eRs'.hom_inv_id, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have he_inv_hom : e_inv ≫ e_hom = 𝟙 B_L' := by
    apply hrB.pointEquiv.injective
    simp only [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      he_hom_spec]
    rw [← Category.assoc, he_inv_spec, Category.assoc, eRs'.inv_hom_id, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  let e : A_L' ≅ B_L' := ⟨e_hom, e_inv, he_hom_inv, he_inv_hom⟩
  have he_lin : IsLinear (R := D) e.hom := by
    have hadd : IsAdditive e.hom := isAdditive_of_universal (by
      apply hrB.pointEquiv.injective
      change hrB.pointEquiv ((_ + _) ≫ e_hom) = hrB.pointEquiv ((_ ≫ e_hom) + (_ ≫ e_hom))
      have hnat {U : Over (Spec (of L'))} (x : U ⟶ A_L') :
          hrB.pointEquiv (x ≫ e_hom) = hrA.pointEquiv x ≫ eRs'.hom := by
        simp only [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp,
          Category.assoc, he_hom_spec]
      rw [hnat, hrA.pointEquiv.map_add, add_comp, hrB.pointEquiv.map_add, hnat, hnat])
    refine { toIsAddMonHom := hadd, smul_id_comp := fun c ↦ ?_ }
    apply hrB.pointEquiv.injective
    have hnat {U : Over (Spec (of L'))} (x : U ⟶ A_L') :
        hrB.pointEquiv (x ≫ e_hom) = hrA.pointEquiv x ≫ eRs'.hom := by
      simp only [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp,
        Category.assoc, he_hom_spec]
    rw [hnat, hrA.pointEquiv.map_smul, IsLinear.smul_comp, hrB.pointEquiv.map_smul,
      show hrA.pointEquiv (𝟙 A_L') ≫ eRs'.hom = hrB.pointEquiv e_hom from (hnat (𝟙 A_L')).symm.trans (by simp)]
  have he_inv_lin : IsLinear (R := D) e.inv := by
    have : IsLinear (R := D) e.hom := he_lin
    have : IsIso e.hom := Iso.isIso_hom e
    have hadd : IsAdditive e.inv := isAdditive_of_universal (by
      apply (cancel_mono e.hom).mp; simp [add_comp, Category.assoc])
    refine { toIsAddMonHom := hadd, smul_id_comp := fun c ↦ ?_ }
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsLinear.smul_comp, e.inv_hom_id]
  -- Step 4: Factor `y_A, y_B` through `L'` and prove `y_A' ≫ e.hom = y_B'` via torsion rigidity!
  obtain ⟨y_A', hy_A', hy_A'_fst⟩ :=
    factor_linear_base_change (specMap L'.val.toRingHom) (specMap φ) (spMap_comp_eq hφ_comp) hy_A
  obtain ⟨y_B', hy_B', hy_B'_fst⟩ :=
    factor_linear_base_change (specMap L'.val.toRingHom) (specMap φ) (spMap_comp_eq hφ_comp) hy_B
  have hcomp_eq : y_A' ≫ e.hom = y_B' := by
    -- Induce `h : F₀ ⟶ F₀` with `(Over.map _).map h ≫ y_B' = y_A' ≫ e.hom`; prove `h = 𝟙 F₀`!
    let h : F₀ ⟶ F₀ := hy_B'.pointEquiv.symm (y_A' ≫ e.hom)
    have hh_spec : (Over.map (specMap L'.val.toRingHom)).map h ≫ y_B' = y_A' ≫ e.hom :=
      hy_B'.pointEquiv.apply_symm_apply _
    have hh_add : IsAdditive h := by
      have : IsLinear (R := D) e.hom := he_lin
      apply isAdditive_of_universal
      apply hy_B'.pointEquiv.injective
      have hnat {U : Over (Spec (of ℂ))} (x : U ⟶ F₀) :
          hy_B'.pointEquiv (x ≫ h) = hy_A'.pointEquiv x ≫ e.hom := by
        simp only [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp,
          Category.assoc, hh_spec]
      rw [hnat, hy_A'.pointEquiv.map_add, add_comp, hy_B'.pointEquiv.map_add, hnat, hnat]
    suffices hh_id : h = 𝟙 F₀ by
      rw [← hh_spec, hh_id, CategoryTheory.Functor.map_id, Category.id_comp]
    refine eq_id_of_fixes_torsion u h fun m hm pt hpt ↦ ?_
    -- Descend `pt ≫ y_A` and `pt ≫ y_B` to number fields `M_A, M_B ⊆ F_alg`, hence to `Spec F_alg`!
    let i_equiv : L ≃+* L_i := RingEquiv.ofBijective
      (i.codRestrict L_i.toSubring fun c ↦ ⟨c, rfl⟩)
      ⟨fun x y h ↦ i.injective (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
    have hi_eq : L_i.val.toRingHom.comp i_equiv.toRingHom = i := rfl
    obtain ⟨yA_Li, hyA_Li, hyA_Li_fst⟩ :=
      factor_linear_base_change (specMap L_i.val.toRingHom) (specMap i_equiv.toRingHom)
        (spMap_comp_eq hi_eq) hy_A
    obtain ⟨yB_Li, hyB_Li, hyB_Li_fst⟩ :=
      factor_linear_base_change (specMap L_i.val.toRingHom) (specMap i_equiv.toRingHom)
        (spMap_comp_eq hi_eq) hy_B
    have : NumberField L_i := ⟨⟩
    obtain ⟨M_A, hLi_MA, _, rA_M, hrA_M_hom, hrA_M_eq⟩ :=
      New.Uniformisation.exists_numberField_point_of_division hyA_Li u hm pt hpt
    obtain ⟨M_B, hLi_MB, _, rB_M, hrB_M_hom, hrB_M_eq⟩ :=
      New.Uniformisation.exists_numberField_point_of_division hyB_Li u hm pt hpt
    -- Lift `rA_M, rB_M` to `Spec F_alg ⟶ A_L, B_L`!
    have hMA_alg : M_A ≤ F_alg := fun x hx ↦
      mem_algebraicClosure_iff.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : M_A)).map M_A.val).isAlgebraic
    have hMB_alg : M_B ≤ F_alg := fun x hx ↦
      mem_algebraicClosure_iff.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : M_B)).map M_B.val).isAlgebraic
    let qA_alg : Spec (of F_alg) ⟶ A_L.left :=
      specMap (IntermediateField.inclusion hMA_alg).toRingHom ≫ rA_M ≫ pullback.fst A_L.hom _
    let qB_alg : Spec (of F_alg) ⟶ B_L.left :=
      specMap (IntermediateField.inclusion hMB_alg).toRingHom ≫ rB_M ≫ pullback.fst B_L.hom _
    have hqA_ℂ : specMap F_alg.val.toRingHom ≫ qA_alg = pt.left ≫ y_A.left := by
      dsimp only [qA_alg]
      rw [← Category.assoc, ← Category.assoc,
        spMap_comp_eq (show F_alg.val.toRingHom.comp (IntermediateField.inclusion hMA_alg).toRingHom = M_A.val.toRingHom from rfl),
        hrA_M_eq, Category.assoc, hyA_Li_fst]
    have hqB_ℂ : specMap F_alg.val.toRingHom ≫ qB_alg = pt.left ≫ y_B.left := by
      dsimp only [qB_alg]
      rw [← Category.assoc, ← Category.assoc,
        spMap_comp_eq (show F_alg.val.toRingHom.comp (IntermediateField.inclusion hMB_alg).toRingHom = M_B.val.toRingHom from rfl),
        hrB_M_eq, Category.assoc, hyB_Li_fst]
    have hi_Falg_mem (c : L) : i c ∈ F_alg := mem_algebraicClosure_iff.mpr (hi_alg c)
    let aFalg : L →+* F_alg := i.codRestrict F_alg.toSubring hi_Falg_mem
    have hqA_hom : qA_alg ≫ A_L.hom = specMap aFalg := by
      have hrA_hom' : rA_M ≫ pullback.snd A_L.hom (specMap i_equiv.toRingHom) =
          specMap (IntermediateField.inclusion hLi_MA).toRingHom := hrA_M_hom
      dsimp only [qA_alg]
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc rA_M, hrA_hom',
        ← Category.assoc, spMap_comp_eq rfl]
      exact spMap_comp_eq rfl
    have hqB_hom : qB_alg ≫ B_L.hom = specMap aFalg := by
      have hrB_hom' : rB_M ≫ pullback.snd B_L.hom (specMap i_equiv.toRingHom) =
          specMap (IntermediateField.inclusion hLi_MB).toRingHom := hrB_M_hom
      dsimp only [qB_alg]
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc rB_M, hrB_hom',
        ← Category.assoc, spMap_comp_eq rfl]
      exact spMap_comp_eq rfl
    -- Lift `qA_alg` to `Spec B ⟶ A_{R_s}` via `specMap incl_Rs` and compare with `qB_alg` over `Spec B`!
    have hB_Rs_eq : (algebraMap F_alg B).comp aFalg = incl_Rs.comp aRs := rfl
    let qA_B : Spec (of B) ⟶ ((Over.pullback (specMap aRs)).obj A_L).left :=
      pullback.lift (specMap (algebraMap F_alg B) ≫ qA_alg) (specMap incl_Rs) (by
        rw [Category.assoc, hqA_hom, spMap_comp_eq hB_Rs_eq, spMap_comp_eq rfl])
    -- On `Spec ℂ ⟶ Spec B` (dominant!), `qA_B ≫ eRs'.hom.left ≫ pullback.fst = specMap (algebraMap F_alg B) ≫ qB_alg`!
    have hB_eq : qA_B ≫ eRs'.hom.left ≫ pullback.fst B_L.hom (specMap aRs) =
        specMap (algebraMap F_alg B) ≫ qB_alg := by
      have : IsSchemeTheoreticallyDominant (specMap B.val.toRingHom) :=
        isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
      refine hom_ext_of_dominant B_L.hom ?_ (specMap B.val.toRingHom) ?_
      · have heRs_w : eRs'.hom.left ≫ pullback.snd B_L.hom (specMap aRs) =
            pullback.snd A_L.hom (specMap aRs) := eRs'.hom.w
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eRs'.hom.left,
          heRs_w, ← Category.assoc qA_B, pullback.lift_snd, Category.assoc, hqB_hom,
          spMap_comp_eq hB_Rs_eq, spMap_comp_eq rfl]
      · have huRs_w : uRs.left ≫ pullback.snd A_L.hom (specMap aRs) =
            F₀.hom ≫ specMap R_s.val.toRingHom := uRs.w
        have hpt_w : pt.left ≫ F₀.hom = 𝟙 (Spec (of ℂ)) := Over.w pt
        have hqA_B_ℂ : specMap B.val.toRingHom ≫ qA_B = pt.left ≫ uRs.left := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
              spMap_comp_eq (show B.val.toRingHom.comp (algebraMap F_alg B) = F_alg.val.toRingHom from rfl),
              hqA_ℂ, Category.assoc, huRs_A]
          · rw [Category.assoc, pullback.lift_snd, Category.assoc, huRs_w,
              ← Category.assoc pt.left, hpt_w]
            exact (spMap_comp_eq (show B.val.toRingHom.comp incl_Rs = R_s.val.toRingHom from rfl)).trans
              (Category.id_comp (specMap R_s.val.toRingHom)).symm
        rw [← Category.assoc, hqA_B_ℂ, Category.assoc, huRs_B, ← Category.assoc,
          spMap_comp_eq (show B.val.toRingHom.comp (algebraMap F_alg B) = F_alg.val.toRingHom from rfl),
          hqB_ℂ]
    -- Now specialize `hB_eq` along `p_alg : B →ₐ[F_alg] F_alg` (fixing `F_alg` pointwise!), then pull to `Spec ℂ`!
    have hL'_le_Falg : L' ≤ F_alg := fun x hx ↦
      mem_algebraicClosure_iff.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : L')).map L'.val).isAlgebraic
    have hp_σ : p_alg.toRingHom.comp incl_Rs = (IntermediateField.inclusion hL'_le_Falg).toRingHom.comp σ :=
      RingHom.ext fun _ ↦ rfl
    have hp_id : specMap p_alg.toRingHom ≫ specMap (algebraMap F_alg B) = 𝟙 (Spec (of F_alg)) :=
      (spMap_comp_eq p_alg.comp_algebraMap).trans (Spec.map_id _)
    have hrA_fst' : rA.left ≫ pullback.fst A_L.hom (specMap aRs) = pullback.fst A_L.hom (specMap φ) := hrA_fst
    have hrB_fst' : rB.left ≫ pullback.fst B_L.hom (specMap aRs) = pullback.fst B_L.hom (specMap φ) := hrB_fst
    have hspec_A : specMap F_alg.val.toRingHom ≫ specMap p_alg.toRingHom ≫ qA_B =
        pt.left ≫ y_A'.left ≫ rA.left := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc (specMap p_alg.toRingHom),
          hp_id, Category.id_comp, hqA_ℂ, Category.assoc, Category.assoc, hrA_fst', hy_A'_fst]
      · have hrA_w : rA.left ≫ pullback.snd A_L.hom (specMap aRs) = A_L'.hom ≫ specMap σ := rA.w
        have hyA'_w : y_A'.left ≫ A_L'.hom = F₀.hom ≫ specMap L'.val.toRingHom := y_A'.w
        have hpt_w : pt.left ≫ F₀.hom = 𝟙 (Spec (of ℂ)) := Over.w pt
        rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
          hrA_w, ← Category.assoc y_A'.left, hyA'_w, ← Category.assoc pt.left, ← Category.assoc pt.left,
          hpt_w, Category.id_comp (specMap L'.val.toRingHom), spMap_comp_eq rfl,
          spMap_comp_eq (show F_alg.val.toRingHom.comp (p_alg.toRingHom.comp incl_Rs) =
            L'.val.toRingHom.comp σ from by rw [hp_σ]; rfl)]
        exact (spMap_comp_eq rfl).symm
    have hspec_B : specMap F_alg.val.toRingHom ≫ specMap p_alg.toRingHom ≫
        (qA_B ≫ eRs'.hom.left ≫ pullback.fst B_L.hom (specMap aRs)) = pt.left ≫ y_B.left := by
      rw [hB_eq, ← Category.assoc (specMap p_alg.toRingHom), hp_id, Category.id_comp, hqB_ℂ]
    have hpt_h_yB : (pt ≫ h).left ≫ y_B.left = pt.left ≫ y_B.left := by
      have he_l : e_hom.left ≫ rB.left = rA.left ≫ eRs'.hom.left := congrArg CommaMorphism.left he_hom_spec
      have hh_l : h.left ≫ y_B'.left = y_A'.left ≫ e_hom.left := congrArg CommaMorphism.left hh_spec
      calc (pt ≫ h).left ≫ y_B.left
          = pt.left ≫ (h.left ≫ y_B'.left) ≫ pullback.fst B_L.hom (specMap φ) := by
              rw [Over.comp_left, Category.assoc, Category.assoc, hy_B'_fst]
        _ = pt.left ≫ (y_A'.left ≫ e_hom.left) ≫ (rB.left ≫ pullback.fst B_L.hom (specMap aRs)) := by
              rw [hh_l, ← hrB_fst']
        _ = (pt.left ≫ y_A'.left ≫ rA.left) ≫ eRs'.hom.left ≫ pullback.fst B_L.hom (specMap aRs) := by
              rw [Category.assoc, Category.assoc, ← Category.assoc e_hom.left, he_l, Category.assoc,
                Category.assoc]
        _ = specMap F_alg.val.toRingHom ≫ specMap p_alg.toRingHom ≫
              (qA_B ≫ eRs'.hom.left ≫ pullback.fst B_L.hom (specMap aRs)) := by
              rw [← hspec_A, Category.assoc, Category.assoc]
        _ = pt.left ≫ y_B.left := hspec_B
    exact hy_B.pointEquiv.injective (Over.OverMorphism.ext hpt_h_yB)
  exact ⟨L', inferInstance, φ, hφ_comp, e, he_lin, he_inv_lin, y_A', y_B', hy_A', hy_B',
    hy_A'_fst, hy_B'_fst, hcomp_eq⟩

/-- **End-to-end CM section & Néron fibre identification from a rational CM point (ZERO
reselection of `T`, preserving actual integral fibre, saturated lattice, and period datum/metric):**
given a proper scheme `q : X ⟶ S` (e.g. an integral Shimura curve `X_U / Spec (𝓞 K₀)`), an
abelian scheme `𝒜 / X` with `D`-action (`D = 𝓞 k` or `ℤ`), a rational point `z_η : Spec (of L) ⟶ X`
over `genericBase L ≫ b` (`i : L →+* ℂ`), a GIVEN integral abelian scheme `T / Spec (of (𝓞 L))`,
and a common uniformised complex fibre `(F₀, u, y_T, y_𝒜)` at `complexBase i` / `specMap i ≫ z_η`:
produces a finite number-field extension `(L', φ : L →+* L', i' : L' →+* ℂ)` with `i'.comp φ = i`,
a **global integral CM section `z : Spec (of (𝓞 L')) ⟶ X`** (`z ≫ q = intBaseHom φ ≫ b`,
`genericBase L' ≫ z = specMap φ ≫ z_η`, `complexBase i' ≫ z = specMap i ≫ z_η`), AND a
**`D`-linear fibre identification `p : (Over.map z).obj T' ⟶ 𝒜`** (`IsGroupBaseChange (R := D) z p`,
for the exact base change `T' = (Over.pullback (intBaseHom φ)).obj T`) whose complex fibre at `i'`
recovers `(y_T, y_𝒜)` literally! -/
theorem exists_cmSection_and_fibreIso_of_numberField_point {L D : Type} [Field L] [NumberField L]
    [Ring D] (i : L →+* ℂ) {X S : Scheme.{0}} (q : X ⟶ S) [IsProper q]
    (𝒜 : Over X) [IsAbelianScheme 𝒜] [ModuleObj D 𝒜]
    (b : Spec (of (𝓞 L)) ⟶ S) (z_η : Spec (of L) ⟶ X)
    (hz : z_η ≫ q = genericBase L ≫ b)
    (T : Over (Spec (of (𝓞 L)))) [IsAbelianScheme T] [ModuleObj D T]
    (F₀ : Over (Spec (of ℂ))) [IsAbelianScheme F₀] [ModuleObj D F₀]
    {V : Type} [FinComplexSpace V] (u : Uniformisation F₀ V)
    {y_T : (Over.map (complexBase i)).obj F₀ ⟶ T}
    {y_𝒜 : (Over.map (specMap i ≫ z_η)).obj F₀ ⟶ 𝒜}
    (hy_T : IsGroupBaseChange (R := D) (complexBase i) y_T)
    (hy_𝒜 : IsGroupBaseChange (R := D) (specMap i ≫ z_η) y_𝒜) :
    ∃ (L' : IntermediateField ℚ ℂ) (_ : NumberField L') (φ : L →+* L'),
      L'.val.toRingHom.comp φ = i ∧
      let T' := (Over.pullback (intBaseHom φ)).obj T
      ∃ (z : Spec (of (𝓞 L')) ⟶ X) (p : (Over.map z).obj T' ⟶ 𝒜),
        z ≫ q = intBaseHom φ ≫ b ∧
        genericBase L' ≫ z = specMap φ ≫ z_η ∧
        complexBase L'.val.toRingHom ≫ z = specMap i ≫ z_η ∧
        IsGroupBaseChange (R := D) z p ∧
        ∃ y_T' : (Over.map (complexBase L'.val.toRingHom)).obj F₀ ⟶ T',
          IsGroupBaseChange (R := D) (complexBase L'.val.toRingHom) y_T' ∧
          y_T'.left ≫ pullback.fst T.hom (intBaseHom φ) = y_T.left ∧
          y_T'.left ≫ p.left = y_𝒜.left := by
  let T_L := (Over.pullback (genericBase L)).obj T
  let A_L := (Over.pullback z_η).obj 𝒜
  have hcT := Variety.isGroupBaseChange_counit (O := D) (A := T) (genericBase L)
  have hcA := Variety.isGroupBaseChange_counit (O := D) (A := 𝒜) z_η
  have hcb_eq : specMap i ≫ genericBase L = complexBase i := spMap_comp_eq rfl
  obtain ⟨y_TL, hy_TL, hy_TL_fst⟩ := factor_linear_base_change (specMap i) (genericBase L) hcb_eq hy_T
  obtain ⟨y_AL, hy_AL, hy_AL_fst⟩ := factor_linear_base_change (specMap i) z_η rfl hy_𝒜
  -- Step 1: Descend the complex-fibre `D`-linear iso to a finite number field `L' / L`.
  obtain ⟨L', _, φ, hφ_comp, e_L', he_lin, _, y_TL', y_AL', hy_TL', hy_AL', hy_TL'_fst, hy_AL'_fst,
    hy_eq⟩ :=
    exists_numberField_linearIso_of_complexIso i T_L A_L F₀ u hy_TL hy_AL
  -- Step 2: Re-express `(Over.pullback (specMap φ)).obj T_L ≅ (Over.pullback (genericBase L')).obj T'`
  -- and `(Over.pullback (specMap φ)).obj A_L ≅ (Over.pullback (specMap φ ≫ z_η)).obj 𝒜`.
  let T' := (Over.pullback (intBaseHom φ)).obj T
  have hgen_int : genericBase L' ≫ intBaseHom φ = specMap φ ≫ genericBase L :=
    (spMap_comp_eq (show (algebraMap (𝓞 L') L').comp (ringHomInt φ) = φ.comp (algebraMap (𝓞 L) L) from
      RingHom.ext fun _ ↦ rfl)).trans (spMap_comp_eq rfl).symm
  have hcT'_gen := Variety.isGroupBaseChange_counit (O := D) (A := T') (genericBase L')
  obtain ⟨_, hT'_L, hT'_L_fst⟩ := compose_linear_base_changes hgen_int hcT'_gen
    (Variety.isGroupBaseChange_counit (O := D) (A := T) (intBaseHom φ))
  obtain ⟨_, hTL_φ, hTL_φ_fst⟩ := compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := D) (A := T_L) (specMap φ)) hcT
  obtain ⟨isoT, hisoT_lin, hisoT_eq⟩ := exists_linearIso_over_model hT'_L hTL_φ
  have hc𝒜_zη' := Variety.isGroupBaseChange_counit (O := D) (A := 𝒜) (specMap φ ≫ z_η)
  obtain ⟨_, hAL_φ, hAL_φ_fst⟩ := compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := D) (A := A_L) (specMap φ)) hcA
  obtain ⟨isoA, hisoA_lin, hisoA_eq⟩ := exists_linearIso_over_model hAL_φ hc𝒜_zη'
  let e_η : (Over.pullback (genericBase L')).obj T' ≅ (Over.pullback (specMap φ ≫ z_η)).obj 𝒜 :=
    isoT.trans (e_L'.trans isoA)
  have he_η_lin : IsLinear (R := D) e_η.hom := by
    have : IsLinear (R := D) isoT.hom := hisoT_lin
    have : IsLinear (R := D) e_L'.hom := he_lin
    have : IsLinear (R := D) isoA.hom := hisoA_lin
    refine { toIsAddMonHom := isAdditive_of_universal (by simp [e_η, add_comp]),
             smul_id_comp := fun c ↦ by simp [e_η, ← Category.assoc, IsLinear.smul_comp] }
  -- Step 3: Apply Theorem 3.1 (`exists_cmSection_and_fibreIso_of_genericIso`) over `L'`!
  have hz' : (specMap φ ≫ z_η) ≫ q = genericBase L' ≫ (intBaseHom φ ≫ b) := by
    rw [Category.assoc, hz, ← Category.assoc, ← hgen_int, Category.assoc]
  obtain ⟨z, p, hz_q, hz_gen, hp, hp_gen⟩ :=
    exists_cmSection_and_fibreIso_of_genericIso q 𝒜 (intBaseHom φ ≫ b) (specMap φ ≫ z_η) hz' T' e_η
  have hz_ℂ : complexBase L'.val.toRingHom ≫ z = specMap i ≫ z_η := by
    calc complexBase L'.val.toRingHom ≫ z
        = (specMap L'.val.toRingHom ≫ genericBase L') ≫ z := by rw [spMap_comp_eq rfl]
      _ = specMap L'.val.toRingHom ≫ specMap φ ≫ z_η := by rw [Category.assoc, hz_gen]
      _ = specMap i ≫ z_η := by rw [← Category.assoc, spMap_comp_eq hφ_comp]
  -- Step 4: Verify exact complex-fibre preservation `y_T'.left ≫ p.left = y_𝒜.left`!
  have hcb_int : complexBase L'.val.toRingHom ≫ intBaseHom φ = complexBase i := by
    rw [complexBase_comp_intBaseHom, hφ_comp]
  obtain ⟨y_T', hy_T', hy_T'_fst⟩ :=
    factor_linear_base_change (complexBase L'.val.toRingHom) (intBaseHom φ) hcb_int hy_T
  refine ⟨L', inferInstance, φ, hφ_comp, z, p, hz_q, hz_gen, hz_ℂ, hp, y_T', hy_T', hy_T'_fst, ?_⟩
  have hcb_gen : specMap L'.val.toRingHom ≫ genericBase L' = complexBase L'.val.toRingHom :=
    spMap_comp_eq rfl
  obtain ⟨y_T'_gen, hy_T'_gen, hy_T'_gen_fst⟩ :=
    factor_linear_base_change (specMap L'.val.toRingHom) (genericBase L') hcb_gen hy_T'
  have hisoT_y : y_T'_gen.left ≫ isoT.hom.left = y_TL'.left := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · calc y_T'_gen.left ≫ isoT.hom.left ≫ pullback.fst T_L.hom (specMap φ) ≫ pullback.fst T.hom (genericBase L)
            = y_T'_gen.left ≫ (isoT.hom.left ≫ (pullback.fst T_L.hom (specMap φ) ≫ pullback.fst T.hom (genericBase L))) := rfl
          _ = y_T'_gen.left ≫ (pullback.fst T'.hom (genericBase L') ≫ pullback.fst T.hom (intBaseHom φ)) := by
              have h1 := congrArg CommaMorphism.left hisoT_eq
              simpa [hT'_L_fst, hTL_φ_fst, Category.assoc] using congrArg (y_T'_gen.left ≫ ·) h1
          _ = y_T.left := by rw [← Category.assoc, hy_T'_gen_fst, hy_T'_fst]
          _ = y_TL'.left ≫ pullback.fst T_L.hom (specMap φ) ≫ pullback.fst T.hom (genericBase L) := by
              rw [← Category.assoc, hy_TL'_fst, hy_TL_fst]
      · have hisoT_w : isoT.hom.left ≫ pullback.snd T_L.hom (specMap φ) =
            ((Over.pullback (genericBase L')).obj T').hom := isoT.hom.w
        have h1 : y_T'_gen.left ≫ isoT.hom.left ≫ pullback.fst T_L.hom (specMap φ) ≫ T_L.hom =
            F₀.hom ≫ specMap i := by
          rw [pullback.condition, ← Category.assoc isoT.hom.left, hisoT_w, ← Category.assoc,
            y_T'_gen.w,
            show ((Over.map (specMap L'.val.toRingHom)).obj F₀).hom = F₀.hom ≫ specMap L'.val.toRingHom from rfl,
            Category.assoc, spMap_comp_eq hφ_comp]
        have h2 : y_TL'.left ≫ pullback.fst T_L.hom (specMap φ) ≫ T_L.hom = F₀.hom ≫ specMap i := by
          rw [← Category.assoc, hy_TL'_fst, y_TL.w]; rfl
        exact h1.trans h2.symm
    · have hisoT_w : isoT.hom.left ≫ pullback.snd T_L.hom (specMap φ) =
          ((Over.pullback (genericBase L')).obj T').hom := isoT.hom.w
      have h1 : y_T'_gen.left ≫ isoT.hom.left ≫ pullback.snd T_L.hom (specMap φ) =
          F₀.hom ≫ specMap L'.val.toRingHom := by
        rw [hisoT_w, y_T'_gen.w]; rfl
      have h2 : y_TL'.left ≫ pullback.snd T_L.hom (specMap φ) = F₀.hom ≫ specMap L'.val.toRingHom :=
        y_TL'.w
      exact h1.trans h2.symm
  have hisoA_l : isoA.hom.left ≫ pullback.fst 𝒜.hom (specMap φ ≫ z_η) =
      pullback.fst A_L.hom (specMap φ) ≫ pullback.fst 𝒜.hom z_η := by
    have h1 := congrArg CommaMorphism.left hisoA_eq
    simpa [hAL_φ_fst, Category.assoc] using h1
  have hy_eq_l : y_TL'.left ≫ e_L'.hom.left = y_AL'.left := congrArg CommaMorphism.left hy_eq
  calc y_T'.left ≫ p.left
      = y_T'_gen.left ≫ pullback.fst T'.hom (genericBase L') ≫ p.left := by
          rw [← Category.assoc, hy_T'_gen_fst]
    _ = y_T'_gen.left ≫ e_η.hom.left ≫ pullback.fst 𝒜.hom (specMap φ ≫ z_η) := by rw [hp_gen]
    _ = (y_T'_gen.left ≫ isoT.hom.left) ≫ e_L'.hom.left ≫ isoA.hom.left ≫
          pullback.fst 𝒜.hom (specMap φ ≫ z_η) := by
          simp [e_η, Category.assoc]
    _ = (y_TL'.left ≫ e_L'.hom.left) ≫ pullback.fst A_L.hom (specMap φ) ≫ pullback.fst 𝒜.hom z_η := by
          rw [hisoT_y, hisoA_l, Category.assoc]
    _ = (y_AL'.left ≫ pullback.fst A_L.hom (specMap φ)) ≫ pullback.fst 𝒜.hom z_η := by
          rw [hy_eq_l, Category.assoc]
    _ = y_𝒜.left := by rw [hy_AL'_fst, hy_AL_fst]

/-- **End-to-end CM section & Néron fibre identification from a complex CM point with countable
`Aut(ℂ/K₀)`-orbit (ZERO reselection of `T`):**
combines `ERH.CMReduction.exists_numberField_point_of_countable_orbit` with
`exists_cmSection_and_fibreIso_of_numberField_point` so that ANY complex CM point `x_ℂ` on a
proper scheme `q : X ⟶ Spec (of (𝓞 K₀))` with countable `Aut(ℂ/K₀)`-orbit and matching uniformised
complex fibre `(F₀, u, y_T, y_𝒜)` descends to a finite number field `L'` with an actual global
integral CM section `z : Spec (of (𝓞 L')) ⟶ X` (`complexBase i' ≫ z = x_ℂ`) and actual `D`-linear
fibre identification `z^* 𝒜 ≅ T'`! -/
theorem exists_cmSection_and_fibreIso_of_countable_orbit
    {K₀ L D : Type} [Field K₀] [NumberField K₀] [Field L] [NumberField L] [Ring D]
    (φ₀ : K₀ →+* L) (i : L →+* ℂ)
    {X : Scheme.{0}} (q : X ⟶ Spec (of (𝓞 K₀))) [IsProper q]
    (𝒜 : Over X) [IsAbelianScheme 𝒜] [ModuleObj D 𝒜]
    (x_ℂ : Spec (of ℂ) ⟶ X) (hx_ℂ : x_ℂ ≫ q = complexBase (i.comp φ₀))
    (hcnt : (Set.range fun σ : ℂ ≃ₐ[({ i.comp φ₀ with commutes' := fun q ↦ RingHom.map_rat_algebraMap _ q } : K₀ →ₐ[ℚ] ℂ).fieldRange] ℂ ↦
      specMap σ.toRingEquiv.toRingHom ≫ x_ℂ).Countable)
    (T : Over (Spec (of (𝓞 L)))) [IsAbelianScheme T] [ModuleObj D T]
    (F₀ : Over (Spec (of ℂ))) [IsAbelianScheme F₀] [ModuleObj D F₀]
    {V : Type} [FinComplexSpace V] (u : Uniformisation F₀ V)
    {y_T : (Over.map (complexBase i)).obj F₀ ⟶ T}
    {y_𝒜 : (Over.map x_ℂ).obj F₀ ⟶ 𝒜}
    (hy_T : IsGroupBaseChange (R := D) (complexBase i) y_T)
    (hy_𝒜 : IsGroupBaseChange (R := D) x_ℂ y_𝒜) :
    ∃ (L' : IntermediateField ℚ ℂ) (_ : NumberField L') (φ : L →+* L'),
      L'.val.toRingHom.comp φ = i ∧
      let T' := (Over.pullback (intBaseHom φ)).obj T
      ∃ (z : Spec (of (𝓞 L')) ⟶ X) (p : (Over.map z).obj T' ⟶ 𝒜),
        z ≫ q = intBaseHom (φ.comp φ₀) ∧
        complexBase L'.val.toRingHom ≫ z = x_ℂ ∧
        IsGroupBaseChange (R := D) z p ∧
        ∃ y_T' : (Over.map (complexBase L'.val.toRingHom)).obj F₀ ⟶ T',
          IsGroupBaseChange (R := D) (complexBase L'.val.toRingHom) y_T' ∧
          y_T'.left ≫ pullback.fst T.hom (intBaseHom φ) = y_T.left ∧
          y_T'.left ≫ p.left = y_𝒜.left := by
  -- Step 1: Pull `X` back to the generic fibre `Spec (of K₀_ℂ)` (`K₀_ℂ = (i ∘ φ₀).fieldRange ⊆ ℂ`)
  -- and apply `exists_numberField_point_of_countable_orbit` to descend `x_ℂ` to a number field `K₁`.
  let i₀ : K₀ →+* ℂ := i.comp φ₀
  let i₀_alg : K₀ →ₐ[ℚ] ℂ := { i₀ with commutes' := fun q ↦ RingHom.map_rat_algebraMap i₀ q }
  let K₀_ℂ : IntermediateField ℚ ℂ := i₀_alg.fieldRange
  have hK₀_fin : FiniteDimensional ℚ K₀_ℂ :=
    (AlgEquiv.ofBijective i₀_alg.rangeRestrict
      ⟨fun x y h ↦ i₀.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).toLinearEquiv.finiteDimensional
  let eK₀ : K₀ ≃+* K₀_ℂ := RingEquiv.ofBijective (i₀.codRestrict K₀_ℂ.toSubring fun c ↦ ⟨c, rfl⟩)
    ⟨fun x y h ↦ i₀.injective (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  let g₀ : Spec (of K₀_ℂ) ⟶ Spec (of (𝓞 K₀)) := specMap eK₀.toRingHom ≫ genericBase K₀
  have hg₀_ℂ : specMap K₀_ℂ.val.toRingHom ≫ g₀ = complexBase i₀ := by
    dsimp only [g₀]
    rw [← Category.assoc, spMap_comp_eq (show K₀_ℂ.val.toRingHom.comp eK₀.toRingHom = i₀ from rfl)]
    exact spMap_comp_eq rfl
  let X_η := pullback q g₀
  let q_η : X_η ⟶ Spec (of K₀_ℂ) := pullback.snd q g₀
  have : LocallyOfFiniteType q_η := inferInstance
  let x_η : Spec (of ℂ) ⟶ X_η := pullback.lift x_ℂ (specMap K₀_ℂ.val.toRingHom) (hx_ℂ.trans hg₀_ℂ.symm)
  have hx_η_fst : x_η ≫ pullback.fst q g₀ = x_ℂ := pullback.lift_fst _ _ _
  have hx_η_snd : x_η ≫ q_η = specMap K₀_ℂ.val.toRingHom := pullback.lift_snd _ _ _
  have hcnt_η : (Set.range fun σ : ℂ ≃ₐ[K₀_ℂ] ℂ ↦ specMap σ.toRingEquiv.toRingHom ≫ x_η).Countable := by
    have hq_σ (σ : ℂ ≃ₐ[K₀_ℂ] ℂ) : (specMap σ.toRingEquiv.toRingHom ≫ x_η) ≫ q_η =
        specMap K₀_ℂ.val.toRingHom := by
      rw [Category.assoc, hx_η_snd]
      exact spMap_comp_eq (RingHom.ext fun c ↦ σ.commutes c)
    have hinj : Set.InjOn (fun f : Spec (of ℂ) ⟶ X_η ↦ f ≫ pullback.fst q g₀)
        (Set.range fun σ : ℂ ≃ₐ[K₀_ℂ] ℂ ↦ specMap σ.toRingEquiv.toRingHom ≫ x_η) := by
      rintro _ ⟨σ₁, rfl⟩ _ ⟨σ₂, rfl⟩ heq
      exact pullback.hom_ext heq ((hq_σ σ₁).trans (hq_σ σ₂).symm)
    have hmaps : Set.MapsTo (fun f : Spec (of ℂ) ⟶ X_η ↦ f ≫ pullback.fst q g₀)
        (Set.range fun σ : ℂ ≃ₐ[K₀_ℂ] ℂ ↦ specMap σ.toRingEquiv.toRingHom ≫ x_η)
        (Set.range fun σ : ℂ ≃ₐ[K₀_ℂ] ℂ ↦ specMap σ.toRingEquiv.toRingHom ≫ x_ℂ) := by
      rintro _ ⟨σ, rfl⟩
      exact ⟨σ, by dsimp only; rw [Category.assoc, hx_η_fst]⟩
    obtain ⟨g, hg⟩ := Set.countable_iff_exists_injective.mp hcnt
    refine Set.countable_iff_exists_injective.mpr
      ⟨fun z ↦ g ⟨z.1 ≫ pullback.fst q g₀, hmaps z.2⟩, fun z₁ z₂ heq ↦ ?_⟩
    exact Subtype.ext (hinj z₁.2 z₂.2 (congrArg Subtype.val (hg heq)))
  obtain ⟨K₁, hK₀_K₁, z₁, hK₁_fin, hz₁_hom, hz₁_ℂ⟩ :=
    ERH.CMReduction.exists_numberField_point_of_countable_orbit K₀_ℂ q_η x_η hx_η_snd hcnt_η
  -- Step 2: Form the compositum `L₁ = i.fieldRange ⊔ K₁` (a finite number field inside `ℂ`).
  let i_alg : L →ₐ[ℚ] ℂ := { i with commutes' := fun q ↦ RingHom.map_rat_algebraMap i q }
  let L_i : IntermediateField ℚ ℂ := i_alg.fieldRange
  have hLi_fin : FiniteDimensional ℚ L_i :=
    (AlgEquiv.ofBijective i_alg.rangeRestrict
      ⟨fun x y h ↦ i.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).toLinearEquiv.finiteDimensional
  let L₁ : IntermediateField ℚ ℂ := L_i ⊔ K₁
  have hL₁_fin : FiniteDimensional ℚ L₁ := IntermediateField.finiteDimensional_sup _ _
  have : NumberField L₁ := ⟨⟩
  let φ₁ : L →+* L₁ := i.codRestrict L₁.toSubring fun c ↦ (le_sup_left : L_i ≤ L₁) ⟨c, rfl⟩
  have hφ₁_comp : L₁.val.toRingHom.comp φ₁ = i := rfl
  let z_η₁ : Spec (of L₁) ⟶ X :=
    specMap (IntermediateField.inclusion (le_sup_right : K₁ ≤ L₁)).toRingHom ≫ z₁ ≫ pullback.fst q g₀
  have hz_η₁_ℂ : specMap L₁.val.toRingHom ≫ z_η₁ = x_ℂ := by
    dsimp only [z_η₁]
    rw [← Category.assoc, ← Category.assoc,
      spMap_comp_eq (show L₁.val.toRingHom.comp (IntermediateField.inclusion (le_sup_right : K₁ ≤ L₁)).toRingHom =
        K₁.val.toRingHom from rfl)]
    have hz₁_ℂ' : specMap K₁.val.toRingHom ≫ z₁ = x_η := hz₁_ℂ
    rw [hz₁_ℂ', hx_η_fst]
  have hz_η₁_q : z_η₁ ≫ q = genericBase L₁ ≫ intBaseHom (φ₁.comp φ₀) := by
    dsimp only [z_η₁]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc z₁, hz₁_hom,
      ← Category.assoc]
    change (specMap (IntermediateField.inclusion (le_sup_right : K₁ ≤ L₁)).toRingHom ≫
        specMap (IntermediateField.inclusion hK₀_K₁).toRingHom) ≫ g₀ = _
    dsimp only [g₀]
    rw [← Category.assoc, spMap_comp_eq rfl, spMap_comp_eq rfl]
    have hring : ((IntermediateField.inclusion (le_sup_right : K₁ ≤ L₁)).toRingHom.comp
        ((IntermediateField.inclusion hK₀_K₁).toRingHom.comp eK₀.toRingHom)).comp
        (algebraMap (𝓞 K₀) K₀) = (algebraMap (𝓞 L₁) L₁).comp (ringHomInt (φ₁.comp φ₀)) :=
      RingHom.ext fun _ ↦ L₁.val.injective rfl
    exact (spMap_comp_eq hring).trans (spMap_comp_eq rfl).symm
  -- Step 3: Pull `T` to `L₁`, apply `exists_cmSection_and_fibreIso_of_numberField_point`, and compose!
  let T₁ := (Over.pullback (intBaseHom φ₁)).obj T
  have hcb₁ : complexBase L₁.val.toRingHom ≫ intBaseHom φ₁ = complexBase i := by
    rw [complexBase_comp_intBaseHom, hφ₁_comp]
  obtain ⟨y_T₁, hy_T₁, hy_T₁_fst⟩ :=
    factor_linear_base_change (complexBase L₁.val.toRingHom) (intBaseHom φ₁) hcb₁ hy_T
  let y_𝒜₁ : (Over.map (specMap L₁.val.toRingHom ≫ z_η₁)).obj F₀ ⟶ 𝒜 :=
    Over.homMk y_𝒜.left (by rw [y_𝒜.w, ← hz_η₁_ℂ])
  have hy_𝒜₁ : IsGroupBaseChange (R := D) (specMap L₁.val.toRingHom ≫ z_η₁) y_𝒜₁ := by
    have hcast : ∀ {b₁ b₂ : Spec (of ℂ) ⟶ X} (hb : b₁ = b₂)
        {y : (Over.map b₁).obj F₀ ⟶ 𝒜} (_ : IsGroupBaseChange (R := D) b₁ y),
        IsGroupBaseChange (R := D) b₂ (Over.homMk y.left (by rw [← hb]; exact y.w)) := by
      intro b₁ b₂ hb y hy; subst hb; exact hy
    exact hcast hz_η₁_ℂ.symm hy_𝒜
  obtain ⟨L', _, φ₂, hφ₂_comp, z, p₂, hz_q, _, hz_ℂ, hp₂, y_T₂, hy_T₂, hy_T₂_fst, hy_T₂_p⟩ :=
    exists_cmSection_and_fibreIso_of_numberField_point L₁.val.toRingHom q 𝒜
      (intBaseHom (φ₁.comp φ₀)) z_η₁ hz_η₁_q T₁ F₀ u hy_T₁ hy_𝒜₁
  let φ : L →+* L' := φ₂.comp φ₁
  have hφ_comp : L'.val.toRingHom.comp φ = i := by
    rw [← RingHom.comp_assoc, hφ₂_comp, hφ₁_comp]
  have hint_comp : intBaseHom φ₂ ≫ intBaseHom φ₁ = intBaseHom φ := spMap_comp_eq rfl
  have hint_comp₀ : intBaseHom φ₂ ≫ intBaseHom (φ₁.comp φ₀) = intBaseHom (φ.comp φ₀) :=
    spMap_comp_eq rfl
  -- Identify `T' = (Over.pullback (intBaseHom φ)).obj T ≅ (Over.pullback (intBaseHom φ₂)).obj T₁`.
  let T' := (Over.pullback (intBaseHom φ)).obj T
  obtain ⟨_, hT₂_T, hT₂_T_fst⟩ := compose_linear_base_changes hint_comp
    (Variety.isGroupBaseChange_counit (O := D) (A := T₁) (intBaseHom φ₂))
    (Variety.isGroupBaseChange_counit (O := D) (A := T) (intBaseHom φ₁))
  obtain ⟨isoT', hisoT'_lin, hisoT'_eq⟩ :=
    exists_linearIso_over_model (Variety.isGroupBaseChange_counit (O := D) (A := T) (intBaseHom φ)) hT₂_T
  have : IsLinear (R := D) isoT'.hom := hisoT'_lin
  let p : (Over.map z).obj T' ⟶ 𝒜 := (Over.map z).map isoT'.hom ≫ p₂
  have hp : IsGroupBaseChange (R := D) z p := by
    obtain ⟨p', hp', hp'_l⟩ := compose_linear_base_changes (Category.id_comp z)
      (isGroupBaseChange_of_linearIso isoT') hp₂
    have hp_eq : p' = p := Over.OverMorphism.ext hp'_l
    exact hp_eq ▸ hp'
  have hcb_φ : complexBase L'.val.toRingHom ≫ intBaseHom φ = complexBase i := by
    rw [complexBase_comp_intBaseHom, hφ_comp]
  obtain ⟨y_T', hy_T', hy_T'_fst⟩ :=
    factor_linear_base_change (complexBase L'.val.toRingHom) (intBaseHom φ) hcb_φ hy_T
  refine ⟨L', inferInstance, φ, hφ_comp, z, p, hz_q.trans hint_comp₀, hz_ℂ.trans hz_η₁_ℂ, hp,
    y_T', hy_T', hy_T'_fst, ?_⟩
  have hy_iso : y_T'.left ≫ isoT'.hom.left = y_T₂.left := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · have h1 := congrArg CommaMorphism.left hisoT'_eq
        calc y_T'.left ≫ isoT'.hom.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫
                pullback.fst T.hom (intBaseHom φ₁)
            = y_T'.left ≫ pullback.fst T.hom (intBaseHom φ) := by
                simpa [hT₂_T_fst, Category.assoc] using congrArg (y_T'.left ≫ ·) h1
          _ = y_T.left := hy_T'_fst
          _ = y_T₂.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫
                pullback.fst T.hom (intBaseHom φ₁) := by
                rw [← Category.assoc, hy_T₂_fst, hy_T₁_fst]
      · have hisoT'_w : isoT'.hom.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) = T'.hom := isoT'.hom.w
        have h1 : y_T'.left ≫ isoT'.hom.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫ T₁.hom =
            F₀.hom ≫ complexBase L₁.val.toRingHom := by
          rw [pullback.condition, ← Category.assoc isoT'.hom.left, hisoT'_w, ← Category.assoc,
            y_T'.w,
            show ((Over.map (complexBase L'.val.toRingHom)).obj F₀).hom =
              F₀.hom ≫ complexBase L'.val.toRingHom from rfl,
            Category.assoc, complexBase_comp_intBaseHom, hφ₂_comp]
        have h2 : y_T₂.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫ T₁.hom =
            F₀.hom ≫ complexBase L₁.val.toRingHom := by
          rw [← Category.assoc, hy_T₂_fst, y_T₁.w]; rfl
        exact h1.trans h2.symm
    · have hisoT'_w : isoT'.hom.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) = T'.hom := isoT'.hom.w
      have h1 : y_T'.left ≫ isoT'.hom.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) =
          F₀.hom ≫ complexBase L'.val.toRingHom := by
        rw [hisoT'_w, y_T'.w]; rfl
      have h2 : y_T₂.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) =
          F₀.hom ≫ complexBase L'.val.toRingHom := y_T₂.w
      exact h1.trans h2.symm
  calc y_T'.left ≫ p.left
      = (y_T'.left ≫ isoT'.hom.left) ≫ p₂.left := by simp [p, Category.assoc]
    _ = y_T₂.left ≫ p₂.left := by rw [hy_iso]
    _ = y_𝒜.left := hy_T₂_p

/-- **Paired CM section & dual-family Néron fibre identification from a rational CM point
(exact `(z, p, p')` binder triple for `erh-14`'s `ofLineBundle_relativeMarkedBlockLine_pair_height_eq_hodgePairedDegree`):**
given a proper scheme `q : X ⟶ S`, a pair of abelian schemes `(𝒜, 𝒜')` over `X` with `D`-actions,
a rational CM point `z_η : Spec (of L) ⟶ X` (`i : L →+* ℂ`), `erh-1`'s GIVEN integral abelian
pair `(T, T_dual)` over `Spec (of (𝓞 L))`, and matching uniformised complex fibres
`(F₀, u, y_T, y_𝒜)` and `(F₀', u', y_{T_dual}, y_{𝒜'})`, produces ONE common finite number field
`L' : IntermediateField ℚ ℂ` (`φ : L →+* L'`, `L'.val.toRingHom.comp φ = i`), ONE common global
integral CM section `z : Spec (of (𝓞 L')) ⟶ X`, and BOTH `D`-linear fibre identifications
`p : (Over.map z).obj T' ⟶ 𝒜` and `p' : (Over.map z).obj T_dual' ⟶ 𝒜'` (NEVER reselecting `T`
or `T_dual`, preserving both complex fibres literally!). -/
theorem exists_cmSection_and_pairedFibreIso_of_numberField_point
    {L D : Type} [Field L] [NumberField L] [Ring D] (i : L →+* ℂ)
    {X S : Scheme.{0}} (q : X ⟶ S) [IsProper q]
    (𝒜 𝒜' : Over X) [IsAbelianScheme 𝒜] [IsAbelianScheme 𝒜'] [ModuleObj D 𝒜] [ModuleObj D 𝒜']
    (b : Spec (of (𝓞 L)) ⟶ S) (z_η : Spec (of L) ⟶ X)
    (hz : z_η ≫ q = genericBase L ≫ b)
    (T T_dual : Over (Spec (of (𝓞 L)))) [IsAbelianScheme T] [IsAbelianScheme T_dual]
    [ModuleObj D T] [ModuleObj D T_dual]
    (F₀ F₀' : Over (Spec (of ℂ))) [IsAbelianScheme F₀] [IsAbelianScheme F₀']
    [ModuleObj D F₀] [ModuleObj D F₀']
    {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
    (u : Uniformisation F₀ V) (u' : Uniformisation F₀' V')
    {y_T : (Over.map (complexBase i)).obj F₀ ⟶ T}
    {y_𝒜 : (Over.map (specMap i ≫ z_η)).obj F₀ ⟶ 𝒜}
    {y_Td : (Over.map (complexBase i)).obj F₀' ⟶ T_dual}
    {y_𝒜' : (Over.map (specMap i ≫ z_η)).obj F₀' ⟶ 𝒜'}
    (hy_T : IsGroupBaseChange (R := D) (complexBase i) y_T)
    (hy_𝒜 : IsGroupBaseChange (R := D) (specMap i ≫ z_η) y_𝒜)
    (hy_Td : IsGroupBaseChange (R := D) (complexBase i) y_Td)
    (hy_𝒜' : IsGroupBaseChange (R := D) (specMap i ≫ z_η) y_𝒜') :
    ∃ (L' : IntermediateField ℚ ℂ) (_ : NumberField L') (φ : L →+* L'),
      L'.val.toRingHom.comp φ = i ∧
      let T' := (Over.pullback (intBaseHom φ)).obj T
      let Td' := (Over.pullback (intBaseHom φ)).obj T_dual
      ∃ (z : Spec (of (𝓞 L')) ⟶ X)
        (p : (Over.map z).obj T' ⟶ 𝒜) (p' : (Over.map z).obj Td' ⟶ 𝒜'),
        z ≫ q = intBaseHom φ ≫ b ∧
        genericBase L' ≫ z = specMap φ ≫ z_η ∧
        complexBase L'.val.toRingHom ≫ z = specMap i ≫ z_η ∧
        IsGroupBaseChange (R := D) z p ∧
        IsGroupBaseChange (R := D) z p' ∧
        (∃ y_T' : (Over.map (complexBase L'.val.toRingHom)).obj F₀ ⟶ T',
          IsGroupBaseChange (R := D) (complexBase L'.val.toRingHom) y_T' ∧
          y_T'.left ≫ pullback.fst T.hom (intBaseHom φ) = y_T.left ∧
          y_T'.left ≫ p.left = y_𝒜.left) ∧
        (∃ y_Td' : (Over.map (complexBase L'.val.toRingHom)).obj F₀' ⟶ Td',
          IsGroupBaseChange (R := D) (complexBase L'.val.toRingHom) y_Td' ∧
          y_Td'.left ≫ pullback.fst T_dual.hom (intBaseHom φ) = y_Td.left ∧
          y_Td'.left ≫ p'.left = y_𝒜'.left) := by
  -- Step 1: Resolve `(𝒜, T)` over a first finite extension `L₁ / L` with section `z₁` and `p₁`.
  obtain ⟨L₁, _, φ₁, hφ₁_comp, z₁, p₁, hz₁_q, hz₁_gen, _, hp₁, y_T₁, hy_T₁, hy_T₁_fst, hy_T₁_p₁⟩ :=
    exists_cmSection_and_fibreIso_of_numberField_point i q 𝒜 b z_η hz T F₀ u hy_T hy_𝒜
  -- Step 2: Pull `(𝒜', T_dual)` to `L₁` and resolve over a second finite extension `L' / L₁`.
  let T₁ := (Over.pullback (intBaseHom φ₁)).obj T
  let Td₁ := (Over.pullback (intBaseHom φ₁)).obj T_dual
  have hgen₁ : genericBase L₁ ≫ intBaseHom φ₁ = specMap φ₁ ≫ genericBase L :=
    (spMap_comp_eq (show (algebraMap (𝓞 L₁) L₁).comp (ringHomInt φ₁) =
      φ₁.comp (algebraMap (𝓞 L) L) from RingHom.ext fun _ ↦ rfl)).trans (spMap_comp_eq rfl).symm
  have hz₁' : (specMap φ₁ ≫ z_η) ≫ q = genericBase L₁ ≫ (intBaseHom φ₁ ≫ b) := by
    rw [Category.assoc, hz, ← Category.assoc, ← hgen₁, Category.assoc]
  have hcb₁ : complexBase L₁.val.toRingHom ≫ intBaseHom φ₁ = complexBase i := by
    rw [complexBase_comp_intBaseHom, hφ₁_comp]
  obtain ⟨y_Td₁, hy_Td₁, hy_Td₁_fst⟩ :=
    factor_linear_base_change (complexBase L₁.val.toRingHom) (intBaseHom φ₁) hcb₁ hy_Td
  have hz_η₁_ℂ : specMap L₁.val.toRingHom ≫ (specMap φ₁ ≫ z_η) = specMap i ≫ z_η := by
    rw [← Category.assoc, spMap_comp_eq hφ₁_comp]
  let y_𝒜'₁ : (Over.map (specMap L₁.val.toRingHom ≫ (specMap φ₁ ≫ z_η))).obj F₀' ⟶ 𝒜' :=
    Over.homMk y_𝒜'.left (by rw [y_𝒜'.w, ← hz_η₁_ℂ])
  have hy_𝒜'₁ : IsGroupBaseChange (R := D) (specMap L₁.val.toRingHom ≫ (specMap φ₁ ≫ z_η)) y_𝒜'₁ := by
    have hcast : ∀ {b₁ b₂ : Spec (of ℂ) ⟶ X} (hb : b₁ = b₂)
        {y : (Over.map b₁).obj F₀' ⟶ 𝒜'} (_ : IsGroupBaseChange (R := D) b₁ y),
        IsGroupBaseChange (R := D) b₂ (Over.homMk y.left (by rw [← hb]; exact y.w)) := by
      intro b₁ b₂ hb y hy; subst hb; exact hy
    exact hcast hz_η₁_ℂ.symm hy_𝒜'
  obtain ⟨L', _, φ₂, hφ₂_comp, z, p₂', hz_q, hz_gen, hz_ℂ, hp₂', y_Td₂, hy_Td₂, hy_Td₂_fst, hy_Td₂_p₂'⟩ :=
    exists_cmSection_and_fibreIso_of_numberField_point L₁.val.toRingHom q 𝒜'
      (intBaseHom φ₁ ≫ b) (specMap φ₁ ≫ z_η) hz₁' Td₁ F₀' u' hy_Td₁ hy_𝒜'₁
  -- Step 3: Uniqueness of valuative section extension forces `z = intBaseHom φ₂ ≫ z₁`!
  let φ : L →+* L' := φ₂.comp φ₁
  have hφ_comp : L'.val.toRingHom.comp φ = i := by
    rw [← RingHom.comp_assoc, hφ₂_comp, hφ₁_comp]
  have hint_comp : intBaseHom φ₂ ≫ intBaseHom φ₁ = intBaseHom φ := spMap_comp_eq rfl
  have hgen₂ : genericBase L' ≫ intBaseHom φ₂ = specMap φ₂ ≫ genericBase L₁ :=
    (spMap_comp_eq (show (algebraMap (𝓞 L') L').comp (ringHomInt φ₂) =
      φ₂.comp (algebraMap (𝓞 L₁) L₁) from RingHom.ext fun _ ↦ rfl)).trans (spMap_comp_eq rfl).symm
  have hz_eq : intBaseHom φ₂ ≫ z₁ = z := by
    refine (existsUnique_section_of_isProper_numberField q (intBaseHom φ₂ ≫ intBaseHom φ₁ ≫ b)
      (specMap φ₂ ≫ specMap φ₁ ≫ z_η) (by
        rw [Category.assoc, hz₁', ← Category.assoc, ← hgen₂, Category.assoc])).unique
      ⟨?_, ?_⟩ ⟨hz_q, hz_gen⟩
    · rw [Category.assoc, hz₁_q]
    · rw [← Category.assoc, hgen₂, Category.assoc, hz₁_gen]
  -- Step 4: Transport BOTH `p₁` (along `intBaseHom φ₂`) and `p₂'` to `T'` and `Td'` over `z`!
  let T' := (Over.pullback (intBaseHom φ)).obj T
  let Td' := (Over.pullback (intBaseHom φ)).obj T_dual
  obtain ⟨_, hT₂_T, hT₂_T_fst⟩ := compose_linear_base_changes hint_comp
    (Variety.isGroupBaseChange_counit (O := D) (A := T₁) (intBaseHom φ₂))
    (Variety.isGroupBaseChange_counit (O := D) (A := T) (intBaseHom φ₁))
  obtain ⟨isoT', hisoT'_lin, hisoT'_eq⟩ :=
    exists_linearIso_over_model (Variety.isGroupBaseChange_counit (O := D) (A := T) (intBaseHom φ)) hT₂_T
  obtain ⟨_, hTd₂_T, hTd₂_T_fst⟩ := compose_linear_base_changes hint_comp
    (Variety.isGroupBaseChange_counit (O := D) (A := Td₁) (intBaseHom φ₂))
    (Variety.isGroupBaseChange_counit (O := D) (A := T_dual) (intBaseHom φ₁))
  obtain ⟨isoTd', hisoTd'_lin, hisoTd'_eq⟩ :=
    exists_linearIso_over_model (Variety.isGroupBaseChange_counit (O := D) (A := T_dual) (intBaseHom φ)) hTd₂_T
  have : IsLinear (R := D) isoT'.hom := hisoT'_lin
  have : IsLinear (R := D) isoTd'.hom := hisoTd'_lin
  obtain ⟨p₁_base, hp₁_base, hp₁_base_l⟩ := compose_linear_base_changes hz_eq
    (Variety.isGroupBaseChange_counit (O := D) (A := T₁) (intBaseHom φ₂)) hp₁
  obtain ⟨p, hp, hp_l⟩ := compose_linear_base_changes (Category.id_comp z)
    (isGroupBaseChange_of_linearIso isoT') hp₁_base
  obtain ⟨p', hp', hp'_l⟩ := compose_linear_base_changes (Category.id_comp z)
    (isGroupBaseChange_of_linearIso isoTd') hp₂'
  -- Step 5: Verify exact complex-fibre preservation for BOTH `(y_T', p)` and `(y_Td', p')`!
  have hcb_φ : complexBase L'.val.toRingHom ≫ intBaseHom φ = complexBase i := by
    rw [complexBase_comp_intBaseHom, hφ_comp]
  obtain ⟨y_T', hy_T', hy_T'_fst⟩ :=
    factor_linear_base_change (complexBase L'.val.toRingHom) (intBaseHom φ) hcb_φ hy_T
  obtain ⟨y_Td', hy_Td', hy_Td'_fst⟩ :=
    factor_linear_base_change (complexBase L'.val.toRingHom) (intBaseHom φ) hcb_φ hy_Td
  have hcb₂ : complexBase L'.val.toRingHom ≫ intBaseHom φ₂ = complexBase L₁.val.toRingHom := by
    rw [complexBase_comp_intBaseHom, hφ₂_comp]
  obtain ⟨y_T₂, hy_T₂, hy_T₂_fst⟩ :=
    factor_linear_base_change (complexBase L'.val.toRingHom) (intBaseHom φ₂) hcb₂ hy_T₁
  have hy_T_iso : y_T'.left ≫ isoT'.hom.left = y_T₂.left := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · have h1 := congrArg CommaMorphism.left hisoT'_eq
        calc y_T'.left ≫ isoT'.hom.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫
                pullback.fst T.hom (intBaseHom φ₁)
            = y_T'.left ≫ pullback.fst T.hom (intBaseHom φ) := by
                simpa [hT₂_T_fst, Category.assoc] using congrArg (y_T'.left ≫ ·) h1
          _ = y_T.left := hy_T'_fst
          _ = y_T₂.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫
                pullback.fst T.hom (intBaseHom φ₁) := by
                rw [← Category.assoc, hy_T₂_fst, hy_T₁_fst]
      · have hw : isoT'.hom.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) = T'.hom := isoT'.hom.w
        have h1 : y_T'.left ≫ isoT'.hom.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫ T₁.hom =
            F₀.hom ≫ complexBase L₁.val.toRingHom := by
          rw [pullback.condition, ← Category.assoc isoT'.hom.left, hw, ← Category.assoc, y_T'.w,
            show ((Over.map (complexBase L'.val.toRingHom)).obj F₀).hom =
              F₀.hom ≫ complexBase L'.val.toRingHom from rfl,
            Category.assoc, hcb₂]
        have h2 : y_T₂.left ≫ pullback.fst T₁.hom (intBaseHom φ₂) ≫ T₁.hom =
            F₀.hom ≫ complexBase L₁.val.toRingHom := by
          rw [← Category.assoc, hy_T₂_fst, y_T₁.w]; rfl
        exact h1.trans h2.symm
    · have hw : isoT'.hom.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) = T'.hom := isoT'.hom.w
      have h1 : y_T'.left ≫ isoT'.hom.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) =
          F₀.hom ≫ complexBase L'.val.toRingHom := by
        rw [hw, y_T'.w]; rfl
      have h2 : y_T₂.left ≫ pullback.snd T₁.hom (intBaseHom φ₂) =
          F₀.hom ≫ complexBase L'.val.toRingHom := y_T₂.w
      exact h1.trans h2.symm
  have hy_Td_iso : y_Td'.left ≫ isoTd'.hom.left = y_Td₂.left := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · have h1 := congrArg CommaMorphism.left hisoTd'_eq
        calc y_Td'.left ≫ isoTd'.hom.left ≫ pullback.fst Td₁.hom (intBaseHom φ₂) ≫
                pullback.fst T_dual.hom (intBaseHom φ₁)
            = y_Td'.left ≫ pullback.fst T_dual.hom (intBaseHom φ) := by
                simpa [hTd₂_T_fst, Category.assoc] using congrArg (y_Td'.left ≫ ·) h1
          _ = y_Td.left := hy_Td'_fst
          _ = y_Td₂.left ≫ pullback.fst Td₁.hom (intBaseHom φ₂) ≫
                pullback.fst T_dual.hom (intBaseHom φ₁) := by
                rw [← Category.assoc, hy_Td₂_fst, hy_Td₁_fst]
      · have hw : isoTd'.hom.left ≫ pullback.snd Td₁.hom (intBaseHom φ₂) = Td'.hom := isoTd'.hom.w
        have h1 : y_Td'.left ≫ isoTd'.hom.left ≫ pullback.fst Td₁.hom (intBaseHom φ₂) ≫ Td₁.hom =
            F₀'.hom ≫ complexBase L₁.val.toRingHom := by
          rw [pullback.condition, ← Category.assoc isoTd'.hom.left, hw, ← Category.assoc, y_Td'.w,
            show ((Over.map (complexBase L'.val.toRingHom)).obj F₀').hom =
              F₀'.hom ≫ complexBase L'.val.toRingHom from rfl,
            Category.assoc, hcb₂]
        have h2 : y_Td₂.left ≫ pullback.fst Td₁.hom (intBaseHom φ₂) ≫ Td₁.hom =
            F₀'.hom ≫ complexBase L₁.val.toRingHom := by
          rw [← Category.assoc, hy_Td₂_fst, y_Td₁.w]; rfl
        exact h1.trans h2.symm
    · have hw : isoTd'.hom.left ≫ pullback.snd Td₁.hom (intBaseHom φ₂) = Td'.hom := isoTd'.hom.w
      have h1 : y_Td'.left ≫ isoTd'.hom.left ≫ pullback.snd Td₁.hom (intBaseHom φ₂) =
          F₀'.hom ≫ complexBase L'.val.toRingHom := by
        rw [hw, y_Td'.w]; rfl
      have h2 : y_Td₂.left ≫ pullback.snd Td₁.hom (intBaseHom φ₂) =
          F₀'.hom ≫ complexBase L'.val.toRingHom := y_Td₂.w
      exact h1.trans h2.symm
  refine ⟨L', inferInstance, φ, hφ_comp, z, p, p',
    by rw [hz_q, ← Category.assoc, hint_comp],
    by rw [hz_gen, ← Category.assoc, spMap_comp_eq rfl],
    hz_ℂ.trans hz_η₁_ℂ, hp, hp',
    ⟨y_T', hy_T', hy_T'_fst, ?_⟩, ⟨y_Td', hy_Td', hy_Td'_fst, ?_⟩⟩
  · calc y_T'.left ≫ p.left
        = (y_T'.left ≫ isoT'.hom.left) ≫ p₁_base.left := by rw [hp_l, ← Category.assoc]; rfl
      _ = (y_T₂.left ≫ pullback.fst T₁.hom (intBaseHom φ₂)) ≫ p₁.left := by
            rw [hy_T_iso, hp₁_base_l, ← Category.assoc]; rfl
      _ = y_T₁.left ≫ p₁.left := by rw [hy_T₂_fst]
      _ = y_𝒜.left := hy_T₁_p₁
  · calc y_Td'.left ≫ p'.left
        = (y_Td'.left ≫ isoTd'.hom.left) ≫ p₂'.left := by rw [hp'_l, ← Category.assoc]; rfl
      _ = y_Td₂.left ≫ p₂'.left := by rw [hy_Td_iso]
      _ = y_𝒜'.left := hy_Td₂_p₂'

end CMSectionAndFibreIdentification

end New.Arakelov
