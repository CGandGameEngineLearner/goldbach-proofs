import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-! # The integral generator of a principal theta line

After principalizing the pushforward of the rigidified symmetric theta line,
choose an integral generator. It survives on every geometric special fibre.
The proof uses flatness of the abelian scheme over its Dedekind base. If the
generator vanished on a fibre at m, its local coefficients would belong to m.
A scalar in m⁻¹ outside the base ring would then multiply it into another
integral section, contradicting its being a basis.

The geometric input for the signed theta variety is existence of the symmetric
rigidified good model after finite extension, with principalized pushforward.
See Pazuki, *Theta height and Faltings height*, §3.1, and Moret–Bailly,
*Pinceaux de variétés abéliennes*, Astérisque 129, for cubist extensions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New
open ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent

/-- The integral abelian scheme and rigidified line after principalizing the
rank-one pushforward. The chosen integral basis fixes the scalar at all places. -/
structure PrincipalThetaModel (K : Type) [Field K] [NumberField K] where
  group : Over (Spec (CommRingCat.of (𝓞 K)))
  [abelian : IsAbelianScheme group]
  chart : Type
  line : New.LineBundle group.left chart
  rigidification : chart → PointFn (Spec (CommRingCat.of (𝓞 K)))
  rigidified : (line.pull (0 : Over.mk (𝟙 _) ⟶ group).left).IsFrame rigidification
  symmetric : (line.pull (-𝟙 group).left).IsIsomorphic line
  basis : Module.Basis Unit (𝓞 K) (line.H0 (𝓞 K))

attribute [instance] PrincipalThetaModel.abelian

namespace PrincipalThetaModel

variable {K : Type} [Field K] [NumberField K] (D : PrincipalThetaModel K)

/-- Integral cubical frames on the chosen rigidified line. -/
def model (par : D.line.picClass.ParallelogramLaw) :
    CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))) :=
  CubicalFibreModel.ofParallelogram D.group D.line D.rigidification D.rigidified par

/-- The local coefficients of the single integral generator. -/
def «section» : D.chart → PointFn D.group.left := (D.basis ()).val

theorem isSection : D.line.IsSection D.section := (D.basis ()).property.1

private abbrev residueMap (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    𝓞 K →+* IsLocalRing.ResidueField (embValRing (p := p)) :=
  (Spec.preimage (residueBase σ p)).hom

private abbrev closedGroup (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :=
  (Over.pullback (residueBase σ p)).obj D.group

private abbrev projection (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (D.closedGroup σ p).left ⟶ D.group.left := pullback.fst _ _

private theorem exists_coefficients_of_prime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ht : m ≠ ⊤) :
    ∃ d a : 𝓞 K, d ≠ 0 ∧ ¬ d ∣ a ∧
      ∀ (B : CommRingCat.{0}) (b : 𝓞 K →+* B) (v : B), v ∈ m.map b → b d ∣ b a * v := by
  obtain ⟨n, hn, d, hd⟩ := New.exists_ideal_pow_eq_span_singleton m
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨a, ha, hnot⟩ := m.exists_mem_pow_notMem_pow_succ hm ht j
  have hd0 : d ≠ 0 := by
    intro h
    exact pow_ne_zero _ hm (by simpa [h] using hd)
  refine ⟨d, a, hd0, fun h ↦ hnot (hd ▸ Ideal.mem_span_singleton.mpr h), fun B b v hv ↦ ?_⟩
  have hb := Ideal.mul_mem_mul (Ideal.mem_map_of_mem b ha) hv
  rw [← Ideal.map_mul, ← pow_succ, hd, Ideal.map_span, Set.image_singleton] at hb
  exact Ideal.mem_span_singleton.mp hb

/-- A coefficient killed after a field extension of the closed base belongs to the
extended prime ideal in every affine test algebra, including nonreduced algebras. -/
private theorem mem_extended_kernel {R F : Type} [CommRing R] [Field F] (ρ : R →+* F)
    [hmax : (RingHom.ker ρ).IsMaximal] (B : CommRingCat.{0}) (b : R →+* B) (v : B)
    (hv : ∀ (C : CommRingCat.{0}) (f : B →+* C) (g : F →+* C), f.comp b = g.comp ρ → f v = 0) :
    v ∈ (RingHom.ker ρ).map b := by
  let m := RingHom.ker ρ
  let k := R ⧸ m
  let := Ideal.Quotient.field m
  let J := m.map b
  let A := B ⧸ J
  let kA : k →+* A := Ideal.quotientMap J b (Ideal.le_comap_map)
  let kF : k →+* F := Ideal.Quotient.lift m ρ (fun _ h ↦ h)
  let := kA.toAlgebra
  let := kF.toAlgebra
  let C := TensorProduct k A F
  let u : A →+* C := (Algebra.TensorProduct.includeLeft : A →ₐ[k] C).toRingHom
  let w : F →+* C := (Algebra.TensorProduct.includeRight : F →ₐ[k] C).toRingHom
  have agree : (u.comp (Ideal.Quotient.mk J)).comp b = w.comp ρ := by
    ext r
    change u (algebraMap k A (Ideal.Quotient.mk m r)) = w (algebraMap k F (Ideal.Quotient.mk m r))
    simp only [u, w, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have hi : Function.Injective u := Algebra.TensorProduct.includeLeft_injective (S := k) kF.injective
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hi ((hv (.of C) _ w agree).trans (map_zero u).symm))

private theorem coeff_mem_of_reduced_zero (σ : K →+* ℂ) (par : D.line.picClass.ParallelogramLaw)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] [hmax : (RingHom.ker (residueMap σ p)).IsMaximal]
    (hz : reducedPowerSection (M := D.model par) (σ := σ) (p := p) (N := 1) D.isSection = 0)
    (i : D.chart) (B : CommRingCat.{0}) (x : Spec B ⟶ D.group.left) (hx : LandsIn x (D.line.opens i)) :
    D.section i B x ∈ (RingHom.ker (residueMap σ p)).map (Spec.preimage (x ≫ D.group.hom)).hom := by
  classical
  apply mem_extended_kernel
  intro C f g hfg
  let u := Spec.map (CommRingCat.ofHom f) ≫ x
  have hu : u ≫ D.group.hom = specMap g ≫ residueBase σ p := by
    rw [← Spec.map_preimage (residueBase σ p)]
    change (specMap f ≫ x) ≫ _ = _
    rw [Category.assoc, ← Spec.map_preimage (x ≫ D.group.hom), ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun h ↦ specMap h) hfg
  let t := pullback.lift u (specMap g) hu
  have he : t ≫ D.projection σ p = u := pullback.lift_fst ..
  let M := D.model par
  have hi : LandsIn t ((fibrePower σ M p 1).opens (fun _ ↦ i)) := by
    apply (landsIn_iInf _).mpr
    intro _
    apply landsIn_preimage.mpr
    change LandsIn (t ≫ D.projection σ p) _
    rw [he]
    exact hx.comp _
  have h := congrArg (fun v : (fibrePower σ M p 1).H0 _ ↦ v.val (fun _ ↦ i) C t) hz
  change (if LandsIn t ((fibrePower σ M p 1).opens (fun _ ↦ i)) then
    ∏ _ : Fin 1, D.section i C (t ≫ D.projection σ p) else 0) = 0 at h
  rw [ite_eq_left hi, Fin.prod_univ_one, he, show u = Spec.map (CommRingCat.ofHom f) ≫ x from rfl, D.isSection.1 i _ x hx] at h
  exact h

private abbrev valueMap {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R))
    {B : CommRingCat} (x : Spec B ⟶ X) : R →+* B := (Spec.preimage (x ≫ π)).hom

private theorem valueMap_comp {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R))
    {B C : CommRingCat} (x : Spec B ⟶ X) (f : B ⟶ C) (r : R) :
    valueMap π (Spec.map f ≫ x) r = f (valueMap π x r) := by
  simp [valueMap, Category.assoc, Spec.preimage_comp]

/-- Over the generic fibre a nonzero coefficient is invertible. Flatness of X
over the integers then permits cancellation between regular functions on any open. -/
private theorem cancel_on_open {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (𝓞 K))) [Flat π]
    {d : 𝓞 K} (hd : d ≠ 0) {U : X.Opens} {r s : PointFn X}
    (hr : r.IsRegularOn U) (hs : s.IsRegularOn U)
    (eq : ∀ (B : CommRingCat) (x : Spec B ⟶ X), LandsIn x U →
      valueMap π x d * r B x = valueMap π x d * s B x)
    (B : CommRingCat) (x : Spec B ⟶ X) (hx : LandsIn x U) : r B x = s B x := by
  let j := specMap (algebraMap (𝓞 K) K)
  have : IsDominant j := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (by
      change RingHom.ker (algebraMap (𝓞 K) K) ≤ _
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective (𝓞 K) K)]
      exact bot_le)⟩
  have : IsSchemeTheoreticallyDominant j := .of_isDominant _
  let f := pullback.fst π j
  apply hr.ext_of_dominant_of_isOpenCover f hs isOpenCover_top _ B x hx
  intro _ C y hy _
  have e : (y ≫ f) ≫ π = (y ≫ pullback.snd π j) ≫ j := by
    simp only [f, Category.assoc, pullback.condition]
  have hu : IsUnit (valueMap π (y ≫ f) d) := by
    simp only [valueMap, e, Spec.preimage_comp, j, specMap, Spec.preimage_map, CommRingCat.hom_comp,
      RingHom.comp_apply, CommRingCat.hom_ofHom]
    exact (isUnit_iff_ne_zero.mpr (IsFractionRing.injective (𝓞 K) K |>.ne hd)).map
      (Spec.preimage (y ≫ pullback.snd π j)).hom
  exact hu.mul_left_cancel (eq C (y ≫ f) hy)

private lemma scalar_regular {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R)) (a : R) :
    PointFn.IsRegularOn (X := X) (fun _ x ↦ valueMap π x a) ⊤ :=
  fun _ _ f x _ ↦ valueMap_comp π x f a

/-- Local divisibility on all affine points glues to an actual regular quotient
on the entire trivializing open. This works for nonaffine opens as well. -/
private theorem divide_regular {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (𝓞 K))) [Flat π]
    {U : X.Opens} {s : PointFn X} (hs : s.IsRegularOn U) {d a : 𝓞 K} (hd : d ≠ 0)
    (div : ∀ (B : CommRingCat) (x : Spec B ⟶ X), LandsIn x U →
      valueMap π x d ∣ valueMap π x a * s B x) :
    ∃ v : Γ(X, U), ∀ (B : CommRingCat) (x : Spec B ⟶ X), LandsIn x U →
      valueMap π x d * PointFn.ofSection v B x = valueMap π x a * s B x := by
  classical
  let Y := U.toScheme
  let q := U.ι ≫ π
  let c (V : Y.affineOpens) := V.2.fromSpec
  choose v hv using fun V : Y.affineOpens ↦ div _ (c V ≫ U.ι) landsIn_comp_incl
  let F (V : Y.affineOpens) : PointFn Y := PointFn.ofSection (v V)
  have loc (V : Y.affineOpens) (B : CommRingCat) (y : Spec B ⟶ Y) (hy : LandsIn y V.val) :
      valueMap q y d * F V B y = valueMap q y a * s B (y ≫ U.ι) := by
    let g := PointFn.evalSection y hy
    have e : Spec.map g ≫ c V = y := PointFn.map_evalSection_fromSpec V.2 hy
    have h := congrArg (fun b ↦ g b) (hv V).symm
    rw [map_mul, map_mul] at h
    rw [← e]
    rw [valueMap_comp, valueMap_comp,
      show F V B (Spec.map g ≫ c V) = g (v V) from PointFn.ofSection_map_fromSpec V.2 _ g,
      Category.assoc, hs g (c V ≫ U.ι) landsIn_comp_incl]
    simpa only [valueMap, q, Category.assoc] using h
  obtain ⟨w, hw⟩ := PointFn.exists_ofSection_glue (U := ⊤) (𝟙 Y) (iSup_affineOpens_eq_top Y) F
    (fun V ↦ (PointFn.isRegularOn_ofSection (v V)).mono inf_le_right) (by
      intro V W B y z eq _ hy hz
      have e : y = z := by simpa using eq
      subst z
      apply cancel_on_open q hd ((PointFn.isRegularOn_ofSection (v V)).mono inf_le_left)
        ((PointFn.isRegularOn_ofSection (v W)).mono inf_le_right) _ B y (landsIn_inf.mpr ⟨hy, hz⟩)
      intro C t ht
      exact (loc V C t (landsIn_inf.mp ht).1).trans (loc W C t (landsIn_inf.mp ht).2).symm)
  refine ⟨U.topIso.hom w, fun B x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : Spec B ⟶ Y, y ≫ U.ι = x :=
    ⟨_, IsOpenImmersion.lift_fac U.ι x (by simpa [Set.range_subset_iff] using fun z ↦ hx (TopologicalSpace.Opens.mem_top z))⟩
  rw [PointFn.ofSection_topIso_hom,
    show valueMap π (y ≫ U.ι) = valueMap q y by simp only [valueMap, q, Category.assoc]]
  have hl := ((scalar_regular q d).mul (PointFn.isRegularOn_ofSection w)).mono (show (⊤ : Y.Opens) ≤ ⊤ ⊓ ⊤ from le_inf le_rfl le_rfl)
  have hr := ((scalar_regular q a).mul (hs.pull U.ι)).mono (show (⊤ : Y.Opens) ≤ ⊤ ⊓ U.ι ⁻¹ᵁ U by simp)
  apply hl.ext_of_dominant_of_isOpenCover (𝟙 Y) hr (iSup_affineOpens_eq_top Y) _ B y landsIn_top
  intro V C t _ ht
  have he : PointFn.ofSection w C t = F V C t := by simpa using hw V C t landsIn_top ht
  change valueMap q (t ≫ 𝟙 _) d * PointFn.ofSection w C (t ≫ 𝟙 _) =
    valueMap q (t ≫ 𝟙 _) a * s C ((t ≫ 𝟙 _) ≫ U.ι)
  simpa only [Category.comp_id, he] using loc V C t ht

/-- Divide an integral section by a scalar by gluing the regular local quotients. -/
private theorem exists_divided_section {d a : 𝓞 K} (hd : d ≠ 0)
    (hdiv : ∀ (i : D.chart) (B : CommRingCat) (x : Spec B ⟶ D.group.left), LandsIn x (D.line.opens i) →
      valueMap D.group.hom x d ∣ valueMap D.group.hom x a * D.section i B x) :
    ∃ w : D.line.H0 (𝓞 K), d • w = a • D.basis () := by
  classical
  choose v lift using fun i ↦ divide_regular D.group.hom (D.isSection.1 i) hd (hdiv i)
  let t (i : D.chart) : PointFn D.group.left := PointFn.ofSection (v i)
  have hsec : D.line.IsSection t := by
    refine ⟨fun i ↦ PointFn.isRegularOn_ofSection _, fun i j B x hi hj ↦ ?_⟩
    let U := D.line.opens i ⊓ D.line.opens j
    have hreg : (D.line.transition i j * t j).IsRegularOn U :=
      ((D.line.regular i j).mul (PointFn.isRegularOn_ofSection (v j))).mono (le_inf le_rfl inf_le_right)
    apply cancel_on_open D.group.hom hd ((PointFn.isRegularOn_ofSection (v i)).mono inf_le_left) hreg _ B x
      (landsIn_inf.mpr ⟨hi, hj⟩)
    intro C y hy
    obtain ⟨hyi, hyj⟩ := landsIn_inf.mp hy
    change _ = _ * (D.line.transition i j C y * t j C y)
    rw [lift i _ _ hyi, D.isSection.2 _ _ _ _ hyi hyj, mul_left_comm, ← lift j _ _ hyj, mul_left_comm]
  let w : D.line.H0 (𝓞 K) := ⟨t, hsec, fun i _ _ h ↦ PointFn.ofSection_eq_zero h _⟩
  exact ⟨w, Variety.H0_ext fun _ _ B x hx ↦ lift _ B x hx⟩

/-- The integral generator survives in degree one at every geometric finite place. -/
theorem reduced_ne_zero (σ : K →+* ℂ) (par : D.line.picClass.ParallelogramLaw)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    reducedPowerSection (M := D.model par) (σ := σ) (p := p) (N := 1) D.isSection ≠ 0 := by
  let ρ := residueMap σ p
  let m := RingHom.ker ρ
  have hp : (p : 𝓞 K) ∈ m := by
    change (Spec.preimage (specMap (IsLocalRing.residue (embValRing (p := p))) ≫ integralBase σ p)).hom p = 0
    rw [Spec.preimage_comp, Spec.preimage_map]
    change IsLocalRing.residue _ ((Spec.preimage (integralBase σ p)).hom p) = 0
    rw [map_natCast, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    change ‖ιₚ (p : ℂ)‖ < 1
    simpa using norm_p_lt_one (p := p)
  have hm : m ≠ ⊥ := fun he ↦ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 K) ≠ 0)
    (by simpa [he] using hp)
  have : m.IsMaximal := (RingHom.ker_isPrime ρ).isMaximal hm
  obtain ⟨d, a, hd, hnot, hall⟩ := exists_coefficients_of_prime m hm (RingHom.ker_isPrime ρ).ne_top
  intro hz
  obtain ⟨w, hw⟩ := D.exists_divided_section hd fun i B x hx ↦
    hall B _ _ (D.coeff_mem_of_reduced_zero σ par p hz i B x hx)
  apply hnot
  refine ⟨D.basis.repr w (), ?_⟩
  simpa using (congrArg (fun t ↦ D.basis.repr t ()) hw).symm

end PrincipalThetaModel

end ERH.VacuumDescent
