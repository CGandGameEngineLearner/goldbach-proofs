import Lib.ClassField.GaloisCohomology.FiniteCohomology
import Lib.ClassField.Local.ArtinMap

/-!
# Local fundamental class at finite places

For a finite Galois extension `L / K` of number fields and a finite place `w : FinPlace L`
lying over `v = w.below K`, this file builds the finite-place local Galois cohomology and
fundamental class directly on `New.LocField w = w.adicCompletion L` (the finite-place factor of
`NumberField.IdeleGroup (𝓞 L) L`):

* `New.finDecompGal K w`: the decomposition subgroup `{σ ∈ Gal(L/K) | w.comap σ = w}`, of
  cardinality `e * f` (`New.card_finDecompGal_eq`).
* `New.finCompletionHom K σ`: the continuous valuation-preserving ring automorphism of
  `LocField w` induced by `σ ∈ finDecompGal K w` via `New.locMap`.
* `New.finCompletionUnitsModule K w`: the discrete `finDecompGal K w`-module
  `DiscreteUnits (LocField w)` (`Additive (LocField w)ˣ`).
* `New.finCompletionIntUnitsModule K w`: the discrete `finDecompGal K w`-module of local integral
  units `Additive (LocInt w)ˣ`.
* `New.isTrivialH1_finCompletionUnitsModule K w`: finite-place local Hilbert 90
  (`H¹(G_w, L_wˣ) = 0`).
* `New.localFinInv K w`: the canonical injective local invariant homomorphism
  `H²(G_w, L_wˣ) →+ ℚ/ℤ` (`New.localFinInv_injective`), whose range is `{r : QZ | #G_w • r = 0}`
  (`New.mem_range_localFinInv_iff`).
* `New.localFinFundamentalClass K w`: the canonical local fundamental class `u_{w/v} ∈ H²(G_w, L_wˣ)`
  of exact invariant `1 / #G_w` (`New.localFinInv_localFinFundamentalClass`).
-/

noncomputable section

namespace New

open NumberField IsDedekindDomain Function Subgroup Cohomology DiscreteModule QZChar
open scoped Pointwise

section FinitePlaceDecomp

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [NumberField L] in
private lemma finPlace_comap_id (w : FinPlace L) : w.comap (RingHom.id L) = w := by
  ext1
  change w.asIdeal.comap (RingHom.id (𝓞 L)) = w.asIdeal
  exact Ideal.comap_id _

omit [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] in
private lemma finPlace_comap_comp {M : Type} [Field M] [NumberField M]
    (f : L →+* M) (g : K →+* L) (w : FinPlace M) :
    w.comap (f.comp g) = (w.comap f).comap g := by
  ext1
  change w.asIdeal.comap (RingOfIntegers.mapRingHom (f.comp g)) =
    (w.asIdeal.comap (RingOfIntegers.mapRingHom f)).comap (RingOfIntegers.mapRingHom g)
  have hcomp : RingOfIntegers.mapRingHom (f.comp g) =
      (RingOfIntegers.mapRingHom f).comp (RingOfIntegers.mapRingHom g) := by
    ext x; rfl
  rw [hcomp, Ideal.comap_comap]

/-- The decomposition subgroup of a finite place `w` of `L` in `Gal(L / K)`: the automorphisms
`σ` such that `w.comap σ = w`. -/
def finDecompGal (w : FinPlace L) : Subgroup Gal(L/K) where
  carrier := {σ : Gal(L/K) | w.comap σ.toRingHom = w}
  mul_mem' {σ τ} hσ hτ := by
    change w.comap (σ.toRingHom.comp τ.toRingHom) = w
    rw [finPlace_comap_comp (K := L), hσ, hτ]
  one_mem' := finPlace_comap_id w
  inv_mem' {σ} hσ := by
    have hcomp : σ.toRingHom.comp σ⁻¹.toRingHom = RingHom.id L := by
      ext x; simp
    calc w.comap σ⁻¹.toRingHom
        = (w.comap σ.toRingHom).comap σ⁻¹.toRingHom := by rw [hσ]
      _ = w.comap (σ.toRingHom.comp σ⁻¹.toRingHom) := (finPlace_comap_comp (K := L) ..).symm
      _ = w := by rw [hcomp, finPlace_comap_id]

/-- Continuous valuation-preserving ring automorphism of `LocField w` induced by
`σ ∈ finDecompGal K w`. -/
def finCompletionHom {w : FinPlace L} (σ : finDecompGal K w) : LocField w →+* LocField w :=
  locMap σ.1.toRingHom σ.2

omit [NumberField K] [IsGalois K L] in
@[fun_prop]
lemma continuous_finCompletionHom {w : FinPlace L} (σ : finDecompGal K w) :
    Continuous (finCompletionHom K σ) :=
  continuous_locMap σ.1.toRingHom σ.2

omit [NumberField K] [IsGalois K L] in
@[simp]
lemma finCompletionHom_algebraMap {w : FinPlace L} (σ : finDecompGal K w) (x : L) :
    finCompletionHom K σ (algebraMap L (LocField w) x) =
      algebraMap L (LocField w) (σ.1 x) :=
  locMap_algebraMap σ.1.toRingHom σ.2 x

omit [NumberField K] [IsGalois K L] in
lemma finCompletionHom_one {w : FinPlace L} :
    finCompletionHom K (w := w) 1 = RingHom.id _ :=
  RingHom.ext <| (w.denseRange_algebraMap L).eq (fun x ↦ by simp)
    (continuous_finCompletionHom K 1) continuous_id

omit [NumberField K] [IsGalois K L] in
lemma finCompletionHom_mul {w : FinPlace L} (σ τ : finDecompGal K w) :
    finCompletionHom K (σ * τ) = (finCompletionHom K σ).comp (finCompletionHom K τ) :=
  RingHom.ext <| (w.denseRange_algebraMap L).eq (fun x ↦ by simp)
    (continuous_finCompletionHom K (σ * τ))
    ((continuous_finCompletionHom K σ).comp (continuous_finCompletionHom K τ))

omit [NumberField K] [IsGalois K L] in
@[simp]
lemma v_finCompletionHom {w : FinPlace L} (σ : finDecompGal K w) (x : LocField w) :
    Valued.v (finCompletionHom K σ x) = Valued.v x :=
  v_locMap_eq_of_surjective σ.1.toRingHom σ.2 σ.1.surjective x

omit [IsGalois K L] in
/-- `finCompletionHom K σ` fixes the image of `LocField (w.below K)` pointwise. -/
lemma finCompletionHom_locMap {w : FinPlace L} (σ : finDecompGal K w)
    (x : LocField (w.below K)) :
    finCompletionHom K σ (locMap (algebraMap K L) rfl x) =
      locMap (algebraMap K L) rfl x := by
  refine ((w.below K).denseRange_algebraMap K).eq (fun r ↦ ?_)
    ((continuous_finCompletionHom K σ).comp (continuous_locMap (algebraMap K L) rfl))
    (continuous_locMap (algebraMap K L) rfl) x
  dsimp only [Function.comp_apply]
  simp [locMap_algebraMap, σ.1.commutes]

/-- The discrete `finDecompGal K w`-module `DiscreteUnits (LocField w)`
(`Additive (LocField w)ˣ`). -/
def finCompletionUnitsModule (w : FinPlace L) : DiscreteModule ℤ (finDecompGal K w) :=
  DiscreteModule.of
    { toFun := fun σ ↦ (Units.map (finCompletionHom K σ).toMonoidHom).toAdditive.toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := (LocField w)ˣ)).injective
        apply Units.ext
        change finCompletionHom K 1 (Additive.toMul x).val = (Additive.toMul x).val
        rw [finCompletionHom_one]
        rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := (LocField w)ˣ)).injective
        apply Units.ext
        change finCompletionHom K (σ * τ) (Additive.toMul x).val =
          finCompletionHom K σ (finCompletionHom K τ (Additive.toMul x).val)
        rw [finCompletionHom_mul]
        rfl }
    continuous_of_discreteTopology

/-- The local integral units `(LocInt w)ˣ`, written additively with discrete topology. -/
abbrev DiscreteIntUnits {L : Type} [Field L] [NumberField L] (w : FinPlace L) : Type :=
  Additive (LocInt w)ˣ

instance {L : Type} [Field L] [NumberField L] (w : FinPlace L) :
    TopologicalSpace (DiscreteIntUnits w) := ⊥

instance {L : Type} [Field L] [NumberField L] (w : FinPlace L) :
    DiscreteTopology (DiscreteIntUnits w) := ⟨rfl⟩

/-- Ring endomorphism of `LocInt w` induced by `σ ∈ finDecompGal K w`. -/
def finCompletionIntHom {w : FinPlace L} (σ : finDecompGal K w) : LocInt w →+* LocInt w :=
  ((finCompletionHom K σ).comp (LocInt w).subtype).codRestrict (LocInt w) fun x ↦ by
    change Valued.v (finCompletionHom K σ x.1) ≤ 1
    rw [v_finCompletionHom]
    exact x.2

/-- The discrete `finDecompGal K w`-module of local integral units `Additive (LocInt w)ˣ`. -/
def finCompletionIntUnitsModule (w : FinPlace L) : DiscreteModule ℤ (finDecompGal K w) :=
  DiscreteModule.of
    { toFun := fun σ ↦ (Units.map (finCompletionIntHom K σ).toMonoidHom).toAdditive.toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := (LocInt w)ˣ)).injective
        apply Units.ext
        apply Subtype.ext
        change finCompletionHom K 1 (Additive.toMul x).val.val = (Additive.toMul x).val.val
        rw [finCompletionHom_one]
        rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := (LocInt w)ˣ)).injective
        apply Units.ext
        apply Subtype.ext
        change finCompletionHom K (σ * τ) (Additive.toMul x).val.val =
          finCompletionHom K σ (finCompletionHom K τ (Additive.toMul x).val.val)
        rw [finCompletionHom_mul]
        rfl }
    continuous_of_discreteTopology

end FinitePlaceDecomp

/-! ### Bridge to `IsCompletionEmb` and `IsLocalGalois` on `ℚ̄_p` -/

section CompletionBridge

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Any ring endomorphism of `PadicAlgCl p` preserving `intQpBar p` is continuous. -/
private lemma continuous_of_mapsTo_intQpBar {p : ℕ} [hp : Fact p.Prime]
    (f : PadicAlgCl p →+* PadicAlgCl p) (hf : ∀ z : PadicAlgCl p, z ∈ intQpBar p → f z ∈ intQpBar p) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hp_lt : ‖(p : PadicAlgCl p)‖ < 1 := norm_p_lt_one
  have hp_pos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp_lt
  refine ⟨‖(p : PadicAlgCl p)‖ ^ n, pow_pos hp_pos n, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz
  change dist (f z) (f 0) < ε
  rw [map_zero, dist_zero_right]
  have hdiv : z / (p : PadicAlgCl p) ^ n ∈ intQpBar p := by
    change ‖z / (p : PadicAlgCl p) ^ n‖ ≤ 1
    rw [norm_div, norm_pow]
    exact (div_le_one (pow_pos hp_pos n)).2 hz.le
  have hfdiv : f (z / (p : PadicAlgCl p) ^ n) ∈ intQpBar p := hf _ hdiv
  have hfeq : f (z / (p : PadicAlgCl p) ^ n) = f z / (p : PadicAlgCl p) ^ n := by
    rw [map_div₀, map_pow, map_natCast]
  rw [hfeq] at hfdiv
  have hnorm : ‖f z / (p : PadicAlgCl p) ^ n‖ ≤ 1 := hfdiv
  rw [norm_div, norm_pow, div_le_one (pow_pos hp_pos n)] at hnorm
  exact hnorm.trans_lt hn

/-- Packaged local-to-absolute bridge at a finite place `w` of `L` lying over `v = w.below K`,
using a fixed embedding `K ⊆ L ⊆ Ω`, a place `A` of `Ω` above `w`, and an embedding
`j : Ω →+* ℚ̄_p` giving `IsCompletionEmb` for `v`. -/
private structure FinBridge (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (w : FinPlace L) (A : ClosurePlace) (p : ℕ) [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] (j : Ω →+* PadicAlgCl p) where
  embV : IsCompletionEmb (w.below K) p Gal(Ω/K) A j
  res : Gal(Ω/K) →ₜ* Gal(L/K)
  hres : ∀ (g : Gal(Ω/K)) (x : L), algebraMap L Ω (res g x) = g • algebraMap L Ω x
  resD : decompGroup Gal(Ω/K) A →ₜ* finDecompGal K w
  resD_val : ∀ g : decompGroup Gal(Ω/K) A, (resD g).1 = res g.1
  resD_surj : Surjective resD
  ιW : LocField w →+* PadicAlgCl p
  ιW_cont : Continuous ιW
  ιW_val : (NormedField.valuation.comap ιW).IsEquiv Valued.v
  ιW_alg : ∀ x : L, ιW (algebraMap L (LocField w) x) = j (algebraMap L Ω x)
  ιW_locMap : ∀ x : LocField (w.below K),
    ιW (locMap (algebraMap K L) rfl x) = algebraMap (LocField (w.below K)) (PadicAlgCl p) x
  ιW_equiv : ∀ (g : decompGroup Gal(Ω/K) A) (x : LocField w),
    letI := embV.toMulSemiringAction
    g • ιW x = ιW (finCompletionHom K (resD g) x)
  ιW_fixed : ∀ y : PadicAlgCl p,
    letI := embV.toMulSemiringAction
    (∀ g : decompGroup Gal(Ω/K) A, resD g = 1 → g • y = y) ↔ y ∈ Set.range ιW

private lemma exists_finBridge [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (w : FinPlace L) {A : ClosurePlace} (hw : IsPlaceOver A w)
    {p : ℕ} [hp : Fact p.Prime] [Algebra (LocField (w.below K)) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (embV : IsCompletionEmb (w.below K) p Gal(Ω/K) A j) :
    Nonempty (FinBridge K w A p j) := by
  let : MulSemiringAction (decompGroup Gal(Ω/K) A) (PadicAlgCl p) := embV.toMulSemiringAction
  let : IsLocalGalois (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p) :=
    embV.toIsLocalGalois
  -- Restriction `res : Gal(Ω/K) →ₜ* Gal(L/K)`.
  obtain ⟨res, hres⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
      ∀ (g : Gal(Ω/K)) (x : L), algebraMap L Ω (φ g • x) = g • algebraMap L Ω x :=
    exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hres' (g : Gal(Ω/K)) (x : L) : algebraMap L Ω (res g x) = g • algebraMap L Ω x :=
    hres g x
  -- `res` is surjective onto `Gal(L/K)`.
  have hres_surj : Surjective res := fun σ ↦ by
    let g : Gal(Ω/K) := σ.liftNormal Ω
    refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap L Ω).injective ?_⟩
    rw [hres' g x]
    exact AlgEquiv.liftNormal_commutes σ Ω x
  -- `ker res` acts as `IsProGalois (ker res) L Ω`.
  have hker_eq : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) =
      (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) := by
    ext g
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hres' g x, (algebraMap L Ω).injective.eq_iff]
    rfl
  have hker_closed : IsClosed ((res.toMonoidHom.ker : Subgroup Gal(Ω/K)) : Set Gal(Ω/K)) :=
    (isClosed_discrete ({(1 : Gal(L/K))} : Set Gal(L/K))).preimage res.continuous_toFun
  have hproL : IsProGalois (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) L Ω :=
    IsProGalois.of_fixingSubgroup_eq (K := K) hker_eq
  -- Every `g ∈ decompGroup Gal(Ω/K) A` maps `w` to `w`.
  have hmem (g : decompGroup Gal(Ω/K) A) : res g.1 ∈ finDecompGal K w := by
    change w.comap (res g.1).toRingHom = w
    have hw_g : IsPlaceOver A (w.comap (res g.1).toRingHom) := fun y ↦ by
      have h1 := hw (RingOfIntegers.mapRingHom (res g.1).toRingHom y)
      change A.valuation (algebraMap L Ω (res g.1 (y : L))) < 1 ↔
        RingOfIntegers.mapRingHom (res g.1).toRingHom y ∈ w.asIdeal at h1
      rw [hres' g.1 y] at h1
      have hlt : A.valuation (g.1 • algebraMap L Ω (y : L)) < 1 ↔
          A.valuation (algebraMap L Ω (y : L)) < 1 := by
        have hsmul := smul_apply_smul_lt_one_iff (A := A) g.1 (x := algebraMap L Ω (y : L))
        have hgA : g.1 • A = A := g.2
        rw [hgA] at hsmul
        exact hsmul
      exact hlt.symm.trans h1
    exact (hw.unique hw_g).symm
  let resD : decompGroup Gal(Ω/K) A →ₜ* finDecompGal K w :=
    { toFun := fun g ↦ ⟨res g.1, hmem g⟩
      map_one' := Subtype.ext (map_one res)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul res g₁.1 g₂.1)
      continuous_toFun := (res.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  -- Surjectivity of `resD`.
  have hresD_surj : Surjective resD := fun σ ↦ by
    obtain ⟨g₀, hg₀⟩ := hres_surj σ.1
    have hw_g₀ : IsPlaceOver (g₀⁻¹ • A) w := fun y ↦ by
      have h1 : (g₀⁻¹ • A).valuation (algebraMap L Ω (y : L)) < 1 ↔
          A.valuation (g₀ • algebraMap L Ω (y : L)) < 1 := by
        have hsmul := smul_apply_smul_lt_one_iff (A := g₀⁻¹ • A) g₀ (x := algebraMap L Ω (y : L))
        rw [smul_inv_smul] at hsmul
        exact hsmul.symm
      rw [h1, ← hres' g₀ y, hg₀]
      have h2 := hw (RingOfIntegers.mapRingHom σ.1.toRingHom y)
      change A.valuation (algebraMap L Ω (σ.1 (y : L))) < 1 ↔
        RingOfIntegers.mapRingHom σ.1.toRingHom y ∈ w.asIdeal at h2
      have h3 : RingOfIntegers.mapRingHom σ.1.toRingHom y ∈ w.asIdeal ↔ y ∈ w.asIdeal := by
        have hσ : (w.comap σ.1.toRingHom).asIdeal = w.asIdeal :=
          congrArg HeightOneSpectrum.asIdeal σ.2
        conv_rhs => rw [← hσ]
        rfl
      exact h2.trans h3
    obtain ⟨h, hh⟩ : ∃ h : res.toMonoidHom.ker, h • (g₀⁻¹ • A) = A :=
      hw_g₀.exists_smul (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) hw
    have hh' : h.1 • (g₀⁻¹ • A) = A := hh
    have hmemA : g₀ * h.1⁻¹ ∈ decompGroup Gal(Ω/K) A := by
      change (g₀ * h.1⁻¹) • A = A
      have hmul := congrArg ((g₀ * h.1⁻¹) • ·) hh'
      simpa [mul_smul] using hmul.symm
    refine ⟨⟨g₀ * h.1⁻¹, hmemA⟩, Subtype.ext ?_⟩
    change res (g₀ * h.1⁻¹) = σ.1
    rw [map_mul, map_inv, show res h.1 = 1 from h.2, inv_one, mul_one, hg₀]
  -- Continuous extension `ιW : LocField w →+* PadicAlgCl p` of `j ∘ algebraMap L Ω`.
  have hplace : placeOfEmb (j.comp (algebraMap L Ω)) = w := by
    have h1 : IsPlaceOver ((intQpBar p).comap j) (placeOfEmb (j.comp (algebraMap L Ω))) :=
      isPlaceOver_placeOfEmb (K := L) j
    rw [embV.comap_eq] at h1
    exact h1.unique hw
  obtain ⟨ιW₀, hιW₀_cont, hιW₀_alg, -, hιW₀_val⟩ :=
    exists_placeOfEmb_extension (j.comp (algebraMap L Ω))
  let ιW : LocField w →+* PadicAlgCl p := hplace ▸ ιW₀
  have hιW_cont : Continuous ιW := by subst hplace; exact hιW₀_cont
  have hιW_alg (x : L) : ιW (algebraMap L (LocField w) x) = j (algebraMap L Ω x) := by
    subst hplace; exact hιW₀_alg x
  have hιW_val : (NormedField.valuation.comap ιW).IsEquiv Valued.v := by
    subst hplace; exact hιW₀_val
  have hιW_locMap (x : LocField (w.below K)) :
      ιW (locMap (algebraMap K L) rfl x) = algebraMap (LocField (w.below K)) (PadicAlgCl p) x := by
    refine ((w.below K).denseRange_algebraMap K).eq (fun r ↦ ?_)
      (hιW_cont.comp (continuous_locMap (algebraMap K L) rfl)) embV.continuous x
    dsimp only [Function.comp_apply]
    rw [locMap_algebraMap, hιW_alg, ← IsScalarTower.algebraMap_apply K L Ω, embV.map_algebraMap]
  have hcont_smulV (g : decompGroup Gal(Ω/K) A) : Continuous (fun z : PadicAlgCl p ↦ g • z) :=
    continuous_of_mapsTo_intQpBar (MulSemiringAction.toRingHom _ _ g) fun z hz ↦ by
      have hg : g ∈ decompGroup (decompGroup Gal(Ω/K) A) (intQpBar p) :=
        embV.toIsLocalGalois.mem_decompGroup g
      have hmem_smul : g • z ∈ g • intQpBar p := Set.smul_mem_smul_set hz
      have hfix : g • intQpBar p = intQpBar p := hg
      rwa [hfix] at hmem_smul
  have hιW_equiv (g : decompGroup Gal(Ω/K) A) (x : LocField w) :
      g • ιW x = ιW (finCompletionHom K (resD g) x) := by
    refine (w.denseRange_algebraMap L).eq (fun y ↦ ?_)
      ((hcont_smulV g).comp hιW_cont) (hιW_cont.comp (continuous_finCompletionHom K (resD g))) x
    dsimp only [Function.comp_apply]
    rw [hιW_alg, finCompletionHom_algebraMap, hιW_alg, ← embV.equivariant g (algebraMap L Ω y)]
    congr 1
    exact (hres' g.1 y).symm
  -- Identify the fixed field of `resD.ker` in `PadicAlgCl p` with `Set.range ιW` using
  -- `nonempty_isCompletionEmb_of_isPadicAt` on `ker res`.
  let : Algebra (LocField w) (PadicAlgCl p) := ιW.toAlgebra
  have hvalRingW : valRingBelow (LocField w) (intQpBar p) = LocInt w := by
    ext x
    simpa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      RingHom.algebraMap_toAlgebra] using hιW_val x 1
  have hpadicW : IsPadicAt w p A j := ⟨hιW_cont, hvalRingW, embV.comap_eq, fun x ↦ (hιW_alg x).symm⟩
  obtain ⟨embW⟩ :=
    nonempty_isCompletionEmb_of_isPadicAt (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) j hpadicW
  have hιW_fixed (y : PadicAlgCl p) :
      (∀ g : decompGroup Gal(Ω/K) A, resD g = 1 → g • y = y) ↔ y ∈ Set.range ιW := by
    constructor
    · intro hy
      have hact_eq (u : decompGroup (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) A)
          (z : PadicAlgCl p) :
          (letI := embW.toMulSemiringAction; u • z) =
            (⟨u.1.1, u.2⟩ : decompGroup Gal(Ω/K) A) • z := by
        have hcontW : Continuous (fun t : PadicAlgCl p ↦
            letI := embW.toMulSemiringAction; u • t) := by
          let := embW.toMulSemiringAction
          exact continuous_of_mapsTo_intQpBar (MulSemiringAction.toRingHom _ _ u) fun t ht ↦ by
            have hu : u ∈ decompGroup _ (intQpBar p) := embW.toIsLocalGalois.mem_decompGroup u
            have hmem_smul : u • t ∈ u • intQpBar p := Set.smul_mem_smul_set ht
            have hfix : u • intQpBar p = intQpBar p := hu
            rwa [hfix] at hmem_smul
        refine (denseRange_emb_padicAlgCl j).eq (fun x ↦ ?_) hcontW (hcont_smulV ⟨u.1.1, u.2⟩) z
        have h1 : (letI := embW.toMulSemiringAction; u • j x) = j (u.1.1 • x) :=
          (embW.equivariant u x).symm
        have h2 : (⟨u.1.1, u.2⟩ : decompGroup Gal(Ω/K) A) • j x = j (u.1.1 • x) :=
          (embV.equivariant ⟨u.1.1, u.2⟩ x).symm
        exact h1.trans h2.symm
      have hfixW : ∀ u : decompGroup (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) A,
          (letI := embW.toMulSemiringAction; u • y) = y := fun u ↦ by
        rw [hact_eq]
        exact hy ⟨u.1.1, u.2⟩ (Subtype.ext u.1.2)
      let := embW.toMulSemiringAction
      let := embW.toIsLocalGalois
      exact IsGaloisGroup.isInvariant.isInvariant y hfixW
    · rintro ⟨x, rfl⟩ g hg
      rw [hιW_equiv g x, hg, finCompletionHom_one]
      rfl
  exact ⟨⟨embV, res, hres', resD, fun _ ↦ rfl, hresD_surj, ιW, hιW_cont, hιW_val, hιW_alg,
    hιW_locMap, hιW_equiv, hιW_fixed⟩⟩

/-- Canonical inflation `H²(finDecompGal K w, (LocField w)ˣ) →+ H²(D_v, (ℚ̄_p)ˣ)` from a
`FinBridge`. -/
private def FinBridge.infH2 [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) :
    letI := B.embV.toMulSemiringAction
    letI := B.embV.toIsLocalGalois
    letI := B.embV.toIsLocalGalois.toIsProGalois
    (finCompletionUnitsModule K w).H2 →+
      (unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)).H2 :=
  letI := B.embV.toMulSemiringAction
  letI := B.embV.toIsLocalGalois
  letI := B.embV.toIsLocalGalois.toIsProGalois
  pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (unitsModule _ (Ω := PadicAlgCl p)).ρ)
    B.resD (Units.map B.ιW.toMonoidHom).toAdditive.toIntLinearMap fun g x ↦ by
      apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
      apply Units.ext
      exact (B.ιW_equiv g (Additive.toMul x).val).symm

private lemma FinBridge.infH2_injective_and_range [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) :
    letI := B.embV.toMulSemiringAction
    letI := B.embV.toIsLocalGalois
    letI := B.embV.toIsLocalGalois.toIsProGalois
    let U : OpenSubgroup (decompGroup Gal(Ω/K) A) :=
      ⟨B.resD.toMonoidHom.ker,
        (isOpen_discrete ({(1 : finDecompGal K w)} : Set (finDecompGal K w))).preimage
          B.resD.continuous_toFun⟩
    Injective B.infH2 ∧
      ∀ α : (unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)).H2,
        α ∈ B.infH2.range ↔
          (unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)).resH2 U α = 0 := by
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  let U : OpenNormalSubgroup (decompGroup Gal(Ω/K) A) :=
    ⟨⟨B.resD.toMonoidHom.ker,
      (isOpen_discrete ({(1 : finDecompGal K w)} : Set (finDecompGal K w))).preimage
        B.resD.continuous_toFun⟩,
      MonoidHom.normal_ker B.resD.toMonoidHom⟩
  have hU_open : Fact (U.toSubgroup : Subgroup (decompGroup Gal(Ω/K) A)).IsOpen := ⟨U.isOpen⟩
  -- `H¹(U, (PadicAlgCl p)ˣ) = 0` by Hilbert 90 on the open subgroup `U`.
  have hH1_U : IsTrivialH1 ((unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)).restrictTo
      U.toOpenSubgroup).ρ := by
    have hU_ext := B.embV.toIsLocalGalois.of_finite U.toOpenSubgroup
    let : IsLocalGalois U.toSubgroup (fixedFieldOf U.toSubgroup) (intQpBar p) := hU_ext.isLocalGalois
    let : IsProGalois U.toSubgroup (fixedFieldOf U.toSubgroup) (PadicAlgCl p) :=
      hU_ext.isLocalGalois.toIsProGalois
    intro f
    exact hilbert90_unitsRep (Γ := U.toSubgroup) (K := fixedFieldOf U.toSubgroup) (Ω := PadicAlgCl p) f
  let qEquiv : (decompGroup Gal(Ω/K) A ⧸ U.toSubgroup) ≃* finDecompGal K w :=
    QuotientGroup.quotientKerEquivOfSurjective B.resD.toMonoidHom B.resD_surj
  have hdiscQ : DiscreteTopology (decompGroup Gal(Ω/K) A ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  let qHomeo : (decompGroup Gal(Ω/K) A ⧸ U.toSubgroup) →ₜ* finDecompGal K w :=
    ⟨qEquiv.toMonoidHom, continuous_of_discreteTopology⟩
  let qHomeoInv : finDecompGal K w →ₜ* (decompGroup Gal(Ω/K) A ⧸ U.toSubgroup) :=
    ⟨qEquiv.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let M := unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)
  let N := fixedModule M U
  let fMap : (finCompletionUnitsModule K w).V →ₗ[ℤ] N.V :=
    ((Units.map B.ιW.toMonoidHom).toAdditive.toIntLinearMap).codRestrict _ fun x u ↦ by
      apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
      apply Units.ext
      exact ((B.ιW_fixed (B.ιW (Additive.toMul x).val)).2 ⟨_, rfl⟩) u.1 u.2
  have hf_bij : Bijective fMap := by
    constructor
    · intro x₁ x₂ h
      apply (Additive.toMul (α := (LocField w)ˣ)).injective
      apply Units.ext
      apply B.ιW.injective
      exact congrArg (fun z : N.V ↦ (Additive.toMul z.1).val) h
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := (B.ιW_fixed (Additive.toMul y).val).1 fun g hg ↦ by
        have h1 := congrArg (fun z : DiscreteUnits (PadicAlgCl p) ↦ (Additive.toMul z).val)
          (hy ⟨g, hg⟩)
        exact h1
      have hx0 : x ≠ 0 := fun h0 ↦
        (Additive.toMul y).ne_zero (hx.symm.trans (h0 ▸ map_zero B.ιW))
      refine ⟨Additive.ofMul (Units.mk0 x hx0), Subtype.ext ?_⟩
      apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
      apply Units.ext
      exact hx
  let fEquiv : (finCompletionUnitsModule K w).V ≃ₗ[ℤ] N.V := LinearEquiv.ofBijective fMap hf_bij
  let isoH2 : (finCompletionUnitsModule K w).H2 →+ N.H2 :=
    pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := N.ρ) qHomeo fEquiv.toLinearMap
      fun q x ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        apply Subtype.ext
        apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
        apply Units.ext
        exact (B.ιW_equiv g (Additive.toMul x).val).symm
  have hcomp_eq : ∀ α : (finCompletionUnitsModule K w).H2,
      B.infH2 α = DiscreteModule.infH2 M U (isoH2 α) := by
    intro α
    induction α using QuotientAddGroup.induction_on with | H z =>
    rfl
  let isoH2Inv : N.H2 →+ (finCompletionUnitsModule K w).H2 :=
    pairMapH2 (ρ := N.ρ) (ρ' := (finCompletionUnitsModule K w).ρ) qHomeoInv fEquiv.symm.toLinearMap
      fun σ y ↦ by
        apply fEquiv.injective
        change fEquiv (fEquiv.symm (N.ρ (qHomeoInv σ) y)) = _
        rw [fEquiv.apply_symm_apply]
        obtain ⟨g, hg⟩ := B.resD_surj σ
        have hq : qHomeoInv σ = QuotientGroup.mk g := by
          apply qEquiv.injective
          change qEquiv (qEquiv.symm σ) = qEquiv (QuotientGroup.mk g)
          rw [MulEquiv.apply_symm_apply]
          exact hg.symm
        rw [hq]
        apply Subtype.ext
        apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
        apply Units.ext
        have h1 : B.ιW (finCompletionHom K σ (Additive.toMul (fEquiv.symm y)).val) =
            g • B.ιW (Additive.toMul (fEquiv.symm y)).val := by
          rw [← hg]; exact (B.ιW_equiv g _).symm
        have h2 : B.ιW (Additive.toMul (fEquiv.symm y)).val = (Additive.toMul y.1).val :=
          congrArg (fun z : N.V ↦ (Additive.toMul z.1).val) (fEquiv.apply_symm_apply y)
        exact (h1.trans (h2 ▸ rfl)).symm
  have hiso_left : LeftInverse isoH2Inv isoH2 := fun α ↦ by
    induction α using QuotientAddGroup.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext ⟨g₁, g₂⟩
    change fEquiv.symm (fEquiv (z.1 (qEquiv (qEquiv.symm g₁), qEquiv (qEquiv.symm g₂)))) =
      z.1 (g₁, g₂)
    simp
  have hiso_right : RightInverse isoH2Inv isoH2 := fun β ↦ by
    induction β using QuotientAddGroup.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext ⟨q₁, q₂⟩
    change fEquiv (fEquiv.symm (z.1 (qEquiv.symm (qEquiv q₁), qEquiv.symm (qEquiv q₂)))) =
      z.1 (q₁, q₂)
    simp
  have hinf_inj : Injective (DiscreteModule.infH2 M U) :=
    DiscreteModule.infH2_injective_of_isTrivialH1 M U hH1_U
  have hinf_exact : Exact (DiscreteModule.infH2 M U) (M.resH2 U.toOpenSubgroup) :=
    DiscreteModule.exact_infH2_resH2_of_isTrivialH1 M U hH1_U
  refine ⟨fun a b hab ↦ ?_, fun α ↦ ?_⟩
  · rw [hcomp_eq, hcomp_eq] at hab
    exact hiso_left.injective (hinf_inj hab)
  · constructor
    · rintro ⟨β, rfl⟩
      rw [hcomp_eq]
      exact (hinf_exact _).2 ⟨isoH2 β, rfl⟩
    · intro hα
      obtain ⟨γ, rfl⟩ := (hinf_exact α).1 hα
      exact ⟨isoH2Inv γ, by rw [hcomp_eq, hiso_right γ]⟩

/-- The cardinality of `finDecompGal K w` equals `e * f`. -/
theorem card_finDecompGal_eq (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    Nat.card (finDecompGal K w) =
      w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) := by
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  have hw : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  have hv : IsPlaceOver (placeOver w) (w.below K) := hw.isPlaceOver_below
  obtain ⟨p, hp, algV, j, ⟨embV⟩⟩ := hv.exists_isCompletionEmb Gal(Ω/K)
  obtain ⟨B⟩ := exists_finBridge (K := K) w hw embV
  let U : Subgroup (decompGroup Gal(Ω/K) (placeOver w)) := B.resD.toMonoidHom.ker
  have hcard : Nat.card (finDecompGal K w) = U.index := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective B.resD.toMonoidHom B.resD_surj).toEquiv]
    rfl
  rw [hcard]
  have hU_eq : U = (B.res.toMonoidHom.ker : Subgroup Gal(Ω/K)).subgroupOf
      (decompGroup Gal(Ω/K) (placeOver w)) := by
    ext g
    change B.resD g = 1 ↔ B.res g.1 = 1
    rw [Subtype.ext_iff, B.resD_val]
    rfl
  have hker_eq : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) =
      (B.res.toMonoidHom.ker : Subgroup Gal(Ω/K)) := by
    ext g
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← B.hres g x, (algebraMap L Ω).injective.eq_iff]
    rfl
  have hker_closed : IsClosed ((B.res.toMonoidHom.ker : Subgroup Gal(Ω/K)) : Set Gal(Ω/K)) :=
    (isClosed_discrete ({(1 : Gal(L/K))} : Set Gal(L/K))).preimage B.res.continuous_toFun
  have hproL : IsProGalois (B.res.toMonoidHom.ker : Subgroup Gal(Ω/K)) L Ω :=
    IsProGalois.of_fixingSubgroup_eq (K := K) hker_eq
  have hopen : Fact (B.res.toMonoidHom.ker : Subgroup Gal(Ω/K)).IsOpen :=
    ⟨(isOpen_discrete ({(1 : Gal(L/K))} : Set Gal(L/K))).preimage B.res.continuous_toFun⟩
  rw [hU_eq]
  exact hv.relIndex_decompGroup_eq (B.res.toMonoidHom.ker : Subgroup Gal(Ω/K)) hw

/-- **Finite-place local Hilbert 90:** `H¹(finDecompGal K w, (LocField w)ˣ) = 0`. -/
theorem isTrivialH1_finCompletionUnitsModule (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    IsTrivialH1 (finCompletionUnitsModule K w).ρ := by
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  have hw : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  have hv : IsPlaceOver (placeOver w) (w.below K) := hw.isPlaceOver_below
  obtain ⟨p, hp, algV, j, ⟨embV⟩⟩ := hv.exists_isCompletionEmb Gal(Ω/K)
  obtain ⟨B⟩ := exists_finBridge (K := K) w hw embV
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  intro f
  let ιWAdd : (finCompletionUnitsModule K w).V →ₗ[ℤ] DiscreteUnits (PadicAlgCl p) :=
    (Units.map B.ιW.toMonoidHom).toAdditive.toIntLinearMap
  let fFun : decompGroup Gal(Ω/K) (placeOver w) → DiscreteUnits (PadicAlgCl p) := fun g ↦
    ιWAdd (f.1 (B.resD g))
  let F : Z1 (unitsRep (Γ := decompGroup Gal(Ω/K) (placeOver w)) (Ω := PadicAlgCl p)) :=
    ⟨fFun,
      (continuous_of_discreteTopology (α := finDecompGal K w)
        (f := fun σ ↦ ιWAdd (f.1 σ))).comp B.resD.continuous_toFun,
      fun g₁ g₂ ↦ by
        dsimp only [fFun]
        rw [map_mul, f.2.2, map_add]
        congr 1
        apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
        apply Units.ext
        exact (B.ιW_equiv g₁ (Additive.toMul (f.1 (B.resD g₂) : Additive (LocField w)ˣ)).val).symm⟩
  obtain ⟨m, hm⟩ := hilbert90_unitsRep (Γ := decompGroup Gal(Ω/K) (placeOver w))
    (K := LocField (w.below K)) (Ω := PadicAlgCl p) F
  have hm_fix : ∀ g : decompGroup Gal(Ω/K) (placeOver w), B.resD g = 1 →
      g • (Additive.toMul m).val = (Additive.toMul m).val := fun g hg ↦ by
    have hf1 : f.1 1 = 0 := by
      have h1 := f.2.2 1 1; simp at h1; exact h1
    have hFg : F.1 g = 0 := by
      change ιWAdd (f.1 (B.resD g)) = 0
      rw [hg, hf1, map_zero]
    have hsub : unitsRep g m - m = 0 := (hm g).symm.trans hFg
    have heq : unitsRep g m = m := sub_eq_zero.1 hsub
    exact congrArg (fun z : DiscreteUnits (PadicAlgCl p) ↦ (Additive.toMul z).val) heq
  obtain ⟨x, hx⟩ := (B.ιW_fixed (Additive.toMul m).val).1 hm_fix
  have hx0 : x ≠ 0 := fun h0 ↦ (Additive.toMul m).ne_zero (hx.symm.trans (h0 ▸ map_zero B.ιW))
  refine ⟨Additive.ofMul (Units.mk0 x hx0), fun σ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := B.resD_surj σ
  apply (Additive.toMul (α := (LocField w)ˣ)).injective
  apply Units.ext
  apply B.ιW.injective
  have h1 := congrArg (fun z : DiscreteUnits (PadicAlgCl p) ↦ (Additive.toMul z).val) (hm g)
  have h1' : B.ιW (Additive.toMul (f.1 (B.resD g) : Additive (LocField w)ˣ)).val =
      (g • (Additive.toMul m).val) / (Additive.toMul m).val := by
    have hL : (Additive.toMul (F.1 g)).val =
        B.ιW (Additive.toMul (f.1 (B.resD g) : Additive (LocField w)ˣ)).val := rfl
    have hR : (Additive.toMul (unitsRep g m - m)).val =
        (g • (Additive.toMul m).val) / (Additive.toMul m).val := by
      simp [div_eq_mul_inv]
    exact hL.symm.trans (h1.trans hR)
  rw [← hx, B.ιW_equiv g x, ← map_div₀] at h1'
  exact h1'

/-- Bridge-level local invariant `H²(finDecompGal K w, (LocField w)ˣ) →+ ℚ/ℤ`. -/
private def FinBridge.localInv [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) :
    (finCompletionUnitsModule K w).H2 →+ QZ :=
  letI := B.embV.toMulSemiringAction
  letI := B.embV.toIsLocalGalois
  letI := B.embV.toIsLocalGalois.toIsProGalois
  (AddEquiv.ofBijective
      (classOfInvariant (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p))
      IsLocalGalois.classOfInvariant_bijective).symm.toAddMonoidHom.comp B.infH2

private lemma FinBridge.classOfInvariant_localInv [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) (α : (finCompletionUnitsModule K w).H2) :
    letI := B.embV.toMulSemiringAction
    letI := B.embV.toIsLocalGalois
    letI := B.embV.toIsLocalGalois.toIsProGalois
    classOfInvariant (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p)
      (B.localInv α) = B.infH2 α := by
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  exact (AddEquiv.ofBijective
    (classOfInvariant (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p))
    IsLocalGalois.classOfInvariant_bijective).apply_symm_apply (B.infH2 α)

private lemma FinBridge.localInv_injective [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) :
    Injective B.localInv := by
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  exact (AddEquiv.ofBijective _ IsLocalGalois.classOfInvariant_bijective).symm.injective.comp
    B.infH2_injective_and_range.1

private lemma FinBridge.mem_range_localInv_iff [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) (r : QZ) :
    r ∈ B.localInv.range ↔ Nat.card (finDecompGal K w) • r = 0 := by
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  let U : OpenSubgroup (decompGroup Gal(Ω/K) A) :=
    id ⟨B.resD.toMonoidHom.ker,
      (isOpen_discrete ({(1 : finDecompGal K w)} : Set (finDecompGal K w))).preimage
        B.resD.continuous_toFun⟩
  have hU_open : Fact (U.toSubgroup : Subgroup (decompGroup Gal(Ω/K) A)).IsOpen := ⟨U.isOpen⟩
  have hcard : Nat.card (finDecompGal K w) = U.toSubgroup.index := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective B.resD.toMonoidHom B.resD_surj).toEquiv]
    rfl
  rw [hcard]
  have hbij := IsLocalGalois.classOfInvariant_bijective
    (Γ := decompGroup Gal(Ω/K) A) (k := LocField (w.below K)) (A := intQpBar p)
  have hU_ext := B.embV.toIsLocalGalois.of_finite U
  let : IsLocalGalois U.toSubgroup (fixedFieldOf U.toSubgroup) (intQpBar p) := hU_ext.isLocalGalois
  let : IsProGalois U.toSubgroup (fixedFieldOf U.toSubgroup) (PadicAlgCl p) :=
    hU_ext.isLocalGalois.toIsProGalois
  have hbijU := hU_ext.isLocalGalois.classOfInvariant_bijective
  constructor
  · rintro ⟨α, hα⟩
    have h1 : classOfInvariant (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p) r =
        B.infH2 α := by
      rw [← hα]; exact B.classOfInvariant_localInv α
    have hres0 : (unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)).resH2 U
        (classOfInvariant (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p) r) = 0 := by
      rw [h1]
      exact (B.infH2_injective_and_range.2 (B.infH2 α)).1 ⟨α, rfl⟩
    rw [resH2_classOfInvariant U] at hres0
    exact hbijU.1 (hres0.trans (map_zero _).symm)
  · intro hr
    have hres0 : (unitsModule (decompGroup Gal(Ω/K) A) (Ω := PadicAlgCl p)).resH2 U
        (classOfInvariant (decompGroup Gal(Ω/K) A) (LocField (w.below K)) (intQpBar p) r) = 0 :=
      IsLocalGalois.resH2_classOfInvariant_eq_zero U hr
    obtain ⟨α, hα⟩ := (B.infH2_injective_and_range.2 _).2 hres0
    refine ⟨α, hbij.1 ?_⟩
    rw [B.classOfInvariant_localInv, hα]

/-- Evaluation of `B.localInv` on a cyclic class `(χ, locMap x)`: it equals
`-(abelianLift (comap B.resD χ) (localArtin ... x))`. -/
private lemma FinBridge.localInv_cyclicClass [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} (hw : IsPlaceOver A w)
    {p : ℕ} [Fact p.Prime] [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) (χ : QZChar (finDecompGal K w)) (x : (LocField (w.below K))ˣ) :
    let u : (finCompletionUnitsModule K w).H0 :=
      ⟨Additive.ofMul (Units.map (locMap (algebraMap K L) rfl).toMonoidHom x), fun σ ↦ by
        apply (Additive.toMul (α := (LocField w)ˣ)).injective
        apply Units.ext
        exact finCompletionHom_locMap K σ x.val⟩
    B.localInv (cyclicClass (finCompletionUnitsModule K w).ρ χ u) =
      -(abelianLift (QZChar.comap B.resD χ) (localArtin Gal(Ω/K) A (w.below K) x)).toAdd := by
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  intro u
  have hbij := IsLocalGalois.classOfInvariant_bijective
    (Γ := decompGroup Gal(Ω/K) A) (k := LocField (w.below K)) (A := intQpBar p)
  apply hbij.1
  rw [B.classOfInvariant_localInv, map_neg]
  have hArt := (hw.isPlaceOver_below.isLocalArtin_localArtin (Γ := Gal(Ω/K)) B.embV).1
    (QZChar.comap B.resD χ) x
  rw [hArt, neg_neg]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext ⟨g₁, g₂⟩
  let ιWAdd : (finCompletionUnitsModule K w).V →ₗ[ℤ] DiscreteUnits (PadicAlgCl p) :=
    (Units.map B.ιW.toMonoidHom).toAdditive.toIntLinearMap
  change ιWAdd (QZ.carry (χ.1 (B.resD g₁)) (χ.1 (B.resD g₂)) • u.1) =
    QZ.carry (χ.1 (B.resD g₁)) (χ.1 (B.resD g₂)) •
      (DiscreteUnits.ofBase (decompGroup Gal(Ω/K) A) (PadicAlgCl p) (Additive.ofMul x)).1
  rw [map_zsmul]
  congr 1
  apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
  apply Units.ext
  exact B.ιW_locMap x.val

/-- Non-dependent package of a chosen `FinBridge` for any finite Galois extension `L / K` and
finite place `w` of `L`. -/
private structure AnyFinBridge (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) where
  algL : Algebra L Ω
  algK : Algebra K Ω
  tower : letI := algL; letI := algK; IsScalarTower K L Ω
  A : ClosurePlace
  hw : letI := algL; IsPlaceOver A w
  p : ℕ
  hp : Fact p.Prime
  algV : Algebra (LocField (w.below K)) (PadicAlgCl p)
  j : Ω →+* PadicAlgCl p
  bridge : letI := algK; letI := algL; letI := tower; letI := hp; letI := algV
    FinBridge K w A p j

private lemma nonempty_anyFinBridge (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    Nonempty (AnyFinBridge K w) := by
  let algL : Algebra L Ω := (Ω.fieldEmb L).toAlgebra
  let algK : Algebra K Ω := ((Ω.fieldEmb L).comp (algebraMap K L)).toAlgebra
  let tower : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hw : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  have hv : IsPlaceOver (placeOver w) (w.below K) := hw.isPlaceOver_below
  obtain ⟨p, hp, algV, j, ⟨embV⟩⟩ := hv.exists_isCompletionEmb Gal(Ω/K)
  obtain ⟨B⟩ := exists_finBridge (K := K) w hw embV
  exact ⟨⟨algL, algK, tower, placeOver w, hw, p, hp, algV, j, B⟩⟩

private def chosenAnyFinBridge (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    AnyFinBridge K w :=
  Classical.choice (nonempty_anyFinBridge K w)

/-- **Local finite-place invariant map**
`localFinInv K w : H²(finDecompGal K w, (LocField w)ˣ) →+ ℚ/ℤ`. -/
def localFinInv (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    (finCompletionUnitsModule K w).H2 →+ QZ :=
  let C := chosenAnyFinBridge K w
  letI := C.algL; letI := C.algK; letI := C.tower; letI := C.hp; letI := C.algV
  C.bridge.localInv

/-- `localFinInv K w` is injective for every finite place `w` of `L`. -/
theorem localFinInv_injective (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    Injective (localFinInv K w) := by
  dsimp only [localFinInv]
  set C := chosenAnyFinBridge K w
  let := C.algL; let := C.algK; let := C.tower; let := C.hp; let := C.algV
  exact C.bridge.localInv_injective

/-- The range of `localFinInv K w` is the `#G_w`-torsion subgroup of `ℚ/ℤ`. -/
theorem mem_range_localFinInv_iff (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) (r : QZ) :
    r ∈ (localFinInv K w).range ↔ Nat.card (finDecompGal K w) • r = 0 := by
  dsimp only [localFinInv]
  set C := chosenAnyFinBridge K w
  let := C.algL; let := C.algK; let := C.tower; let := C.hp; let := C.algV
  exact C.bridge.mem_range_localInv_iff r

/-- The canonical local fundamental class `u_{w/v} ∈ H²(finDecompGal K w, (LocField w)ˣ)`
at a finite place `w` of `L`, uniquely characterized by having invariant `1 / #G_w ∈ ℚ/ℤ`. -/
def localFinFundamentalClass (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    (finCompletionUnitsModule K w).H2 :=
  have hmem : QZ.ofZMod (Nat.card (finDecompGal K w)) 1 ∈ (localFinInv K w).range := by
    rw [mem_range_localFinInv_iff]
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
  Classical.choose hmem

/-- The finite-place local fundamental class has exact invariant `1 / #G_w ∈ ℚ/ℤ`. -/
theorem localFinInv_localFinFundamentalClass (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (w : FinPlace L) :
    localFinInv K w (localFinFundamentalClass K w) =
      QZ.ofZMod (Nat.card (finDecompGal K w)) 1 :=
  Classical.choose_spec ((mem_range_localFinInv_iff K w _).2 (by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]))

end CompletionBridge

/-! ### Vanishing of `H¹` and `H²` for unramified local integral units -/

section UnramifiedIntegralUnits

set_option maxHeartbeats 250000

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private abbrev finUnitVal (w : FinPlace L) (x : (finCompletionUnitsModule K w).V) :
    (LocField w)ˣ :=
  Additive.toMul (α := (LocField w)ˣ) x

private abbrev finIntUnitVal (w : FinPlace L) (x : (finCompletionIntUnitsModule K w).V) :
    (LocInt w)ˣ :=
  Additive.toMul (α := (LocInt w)ˣ) x

omit [IsGalois K L] in
private lemma v_locMap_algebraMap (w : FinPlace L) (x : LocField (w.below K)) :
    Valued.v (locMap (algebraMap K L) rfl x) =
      Valued.v x ^ w.asIdeal.ramificationIdx (𝓞 K) := by
  obtain ⟨e, -, he⟩ := exists_v_locMap_eq_pow (algebraMap K L) (u := w.below K) (w := w) rfl
  have hLies : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩
  obtain ⟨a, ha⟩ := (w.below K).valuation_surjective K (WithZero.exp (-1))
  have h1 : Valued.v (locMap (algebraMap K L) rfl (algebraMap K (LocField (w.below K)) a)) =
      WithZero.exp (-1) ^ e := by
    rw [he, v_algebraMap_eq_valuation, ha]
  have h2 : Valued.v (locMap (algebraMap K L) rfl (algebraMap K (LocField (w.below K)) a)) =
      WithZero.exp (-1) ^ w.asIdeal.ramificationIdx (𝓞 K) := by
    rw [locMap_algebraMap, v_algebraMap_eq_valuation,
      ← HeightOneSpectrum.valuation_liesOver L (w.below K) w a, ha]
  have heq : (WithZero.exp (-1 : ℤ)) ^ e =
      (WithZero.exp (-1 : ℤ)) ^ w.asIdeal.ramificationIdx (𝓞 K) := h1.symm.trans h2
  have hlog := congrArg WithZero.log heq
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp] at hlog
  have he_eq : e = w.asIdeal.ramificationIdx (𝓞 K) := by
    have : (e : ℤ) * (-1) = (w.asIdeal.ramificationIdx (𝓞 K) : ℤ) * (-1) := by
      simpa [nsmul_eq_mul] using hlog
    omega
  rw [← he_eq]
  exact he x

/-- The normalized additive valuation `ordFin w : Additive (LocField w)ˣ →ₗ[ℤ] ℤ` sending a
uniformizer to `1` and integral units to `0`. -/
private def ordFin (w : FinPlace L) : (finCompletionUnitsModule K w).V →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ -(Valued.v (finUnitVal K w x).val).log
      map_zero' := by
        change -(Valued.v (1 : LocField w)).log = 0
        simp
      map_add' := fun x y ↦ by
        let xu := finUnitVal K w x
        let yu := finUnitVal K w y
        change -(Valued.v (xu.val * yu.val)).log = -(Valued.v xu.val).log + -(Valued.v yu.val).log
        have hx0 : Valued.v xu.val ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 xu.ne_zero
        have hy0 : Valued.v yu.val ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 yu.ne_zero
        rw [map_mul, WithZero.log_mul hx0 hy0, neg_add] }

omit [IsGalois K L] in
private lemma ordFin_eq_zero_iff (w : FinPlace L) (x : (finCompletionUnitsModule K w).V) :
    ordFin K w x = 0 ↔ Valued.v (finUnitVal K w x).val = 1 := by
  let xu := finUnitVal K w x
  change -(Valued.v xu.val).log = 0 ↔ Valued.v xu.val = 1
  rw [neg_eq_zero]
  have hne : Valued.v xu.val ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 xu.ne_zero
  constructor
  · intro h
    rw [← WithZero.exp_log hne, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

omit [IsGalois K L] in
private lemma ordFin_invariant (w : FinPlace L) (σ : finDecompGal K w)
    (x : (finCompletionUnitsModule K w).V) :
    ordFin K w ((finCompletionUnitsModule K w).ρ σ x) = ordFin K w x := by
  change -(Valued.v (finCompletionHom K σ (finUnitVal K w x).val)).log =
    -(Valued.v (finUnitVal K w x).val).log
  rw [v_finCompletionHom]

/-- The inclusion `(LocInt w)ˣ →ₗ[ℤ] (LocField w)ˣ` as a map of `finDecompGal K w`-modules. -/
private def intUnitsIncl (w : FinPlace L) :
    (finCompletionIntUnitsModule K w).V →ₗ[ℤ] (finCompletionUnitsModule K w).V :=
  (Units.map (LocInt w).subtype.toMonoidHom).toAdditive.toIntLinearMap

omit [IsGalois K L] in
private lemma intUnitsIncl_injective (w : FinPlace L) : Injective (intUnitsIncl K w) := by
  intro x y h
  apply (Additive.toMul (α := (LocInt w)ˣ)).injective
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun z : (finCompletionUnitsModule K w).V ↦ (finUnitVal K w z).val) h

omit [IsGalois K L] in
private lemma intUnitsIncl_equivariant (w : FinPlace L) (σ : finDecompGal K w)
    (x : (finCompletionIntUnitsModule K w).V) :
    intUnitsIncl K w ((finCompletionIntUnitsModule K w).ρ σ x) =
      (finCompletionUnitsModule K w).ρ σ (intUnitsIncl K w x) :=
  rfl

omit [IsGalois K L] in
private lemma mem_range_intUnitsIncl_iff (w : FinPlace L) (x : (finCompletionUnitsModule K w).V) :
    x ∈ LinearMap.range (intUnitsIncl K w) ↔ ordFin K w x = 0 := by
  rw [ordFin_eq_zero_iff]
  constructor
  · rintro ⟨u, rfl⟩
    let uu := finIntUnitVal K w u
    have hle : Valued.v uu.val.val ≤ 1 := uu.val.2
    have hinv_le : Valued.v uu.inv.val ≤ 1 := uu.inv.2
    have hmul : Valued.v uu.val.val * Valued.v uu.inv.val = 1 := by
      rw [← map_mul]
      have h1 : uu.val.val * uu.inv.val = 1 := congrArg Subtype.val uu.val_inv
      rw [h1, map_one]
    have hge : 1 ≤ Valued.v uu.val.val := by
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v uu.val.val * Valued.v uu.inv.val := hmul.symm
        _ ≤ Valued.v uu.val.val * 1 := by gcongr
        _ = Valued.v uu.val.val := mul_one _
    exact le_antisymm hle hge
  · intro hx
    let xu := finUnitVal K w x
    have hmem : xu.val ∈ LocInt w := hx.le
    have hmem_inv : (xu⁻¹).val ∈ LocInt w := by
      change Valued.v (xu⁻¹).val ≤ 1
      rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]
    let u : (LocInt w)ˣ :=
      { val := ⟨xu.val, hmem⟩
        inv := ⟨(xu⁻¹).val, hmem_inv⟩
        val_inv := Subtype.ext xu.val_inv
        inv_val := Subtype.ext xu.inv_val }
    refine ⟨Additive.ofMul u, ?_⟩
    apply (Additive.toMul (α := (LocField w)ˣ)).injective
    apply Units.ext
    rfl

private def locUniformizer (w : FinPlace L) : (finCompletionUnitsModule K w).V :=
  Additive.ofMul (Units.map (locMap (algebraMap K L) rfl).toMonoidHom (uniformizer (w.below K)))

omit [IsGalois K L] in
private lemma locUniformizer_fixed (w : FinPlace L) (σ : finDecompGal K w) :
    (finCompletionUnitsModule K w).ρ σ (locUniformizer K w) = locUniformizer K w := by
  apply (Additive.toMul (α := (LocField w)ˣ)).injective
  apply Units.ext
  exact finCompletionHom_locMap K σ (uniformizer (w.below K)).val

omit [IsGalois K L] in
private lemma ordFin_locUniformizer (w : FinPlace L) :
    ordFin K w (locUniformizer K w) = w.asIdeal.ramificationIdx (𝓞 K) := by
  change -(Valued.v (locMap (algebraMap K L) rfl (uniformizer (w.below K)).val)).log = _
  rw [v_locMap_algebraMap, v_uniformizer, ← WithZero.exp_nsmul, WithZero.log_exp]
  simp

/-- **Unramified local integral units `H¹ = 0`:** if `w` is unramified over `K`, then
`H¹(finDecompGal K w, (LocInt w)ˣ) = 0`. -/
theorem isTrivialH1_finCompletionIntUnitsModule {w : FinPlace L}
    (hunram : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    IsTrivialH1 (finCompletionIntUnitsModule K w).ρ := by
  intro f
  let F : Z1 (finCompletionUnitsModule K w).ρ :=
    ⟨fun σ ↦ intUnitsIncl K w (f.1 σ), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
      dsimp only
      rw [f.2.2, map_add, intUnitsIncl_equivariant]⟩
  obtain ⟨m, hm⟩ := isTrivialH1_finCompletionUnitsModule K w F
  let m' : (finCompletionUnitsModule K w).V := m - ordFin K w m • locUniformizer K w
  have hord : ordFin K w m' = 0 := by
    simp [m', ordFin_locUniformizer, hunram]
  obtain ⟨m₀, hm₀⟩ := (mem_range_intUnitsIncl_iff K w m').2 hord
  refine ⟨m₀, fun σ ↦ intUnitsIncl_injective K w ?_⟩
  rw [map_sub, intUnitsIncl_equivariant, hm₀]
  have hfix : (finCompletionUnitsModule K w).ρ σ (ordFin K w m • locUniformizer K w) =
      ordFin K w m • locUniformizer K w := by
    rw [map_zsmul, locUniformizer_fixed]
  have hsub : (finCompletionUnitsModule K w).ρ σ m' - m' =
      (finCompletionUnitsModule K w).ρ σ m - m := by
    dsimp only [m']
    rw [map_sub, hfix]
    abel
  rw [hsub]
  exact hm σ

/-- The trivial `finDecompGal K w`-module `ℤ` (with discrete topology). -/
private def trivialIntModule (w : FinPlace L) : DiscreteModule ℤ (finDecompGal K w) :=
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  DiscreteModule.of (Representation.trivial ℤ (finDecompGal K w) ℤ) continuous_of_discreteTopology

omit [IsGalois K L] in
/-- The inclusion `H²(G_w, (LocInt w)ˣ) →+ H²(G_w, (LocField w)ˣ)` is always injective. -/
private lemma mapH2_intUnitsIncl_injective (w : FinPlace L) :
    Injective (pairMapH2 (ρ := (finCompletionIntUnitsModule K w).ρ)
      (ρ' := (finCompletionUnitsModule K w).ρ) (.id _) (intUnitsIncl K w)
      (fun σ x ↦ (intUnitsIncl_equivariant K w σ x).symm)) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  induction α using QuotientAddGroup.induction_on with | H z =>
  obtain ⟨c, -, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hα
  have hhom (g₁ g₂ : finDecompGal K w) :
      ordFin K w (c (g₁ * g₂)) = ordFin K w (c g₁) + ordFin K w (c g₂) := by
    have h1 := congrArg (ordFin K w) (hc g₁ g₂)
    have h0 : ordFin K w (intUnitsIncl K w (z.1 (g₁, g₂))) = 0 :=
      (mem_range_intUnitsIncl_iff K w _).1 ⟨z.1 (g₁, g₂), rfl⟩
    change ordFin K w (intUnitsIncl K w (z.1 (g₁, g₂))) =
      ordFin K w ((finCompletionUnitsModule K w).ρ g₁ (c g₂) - c (g₁ * g₂) + c g₁) at h1
    rw [h0, map_add, map_sub, ordFin_invariant] at h1
    omega
  have hzero (g : finDecompGal K w) : ordFin K w (c g) = 0 := by
    have hpow : ∀ n : ℕ, ordFin K w (c (g ^ n)) = (n : ℤ) * ordFin K w (c g) := by
      intro n
      induction n with
      | zero =>
        have h1 := hhom 1 1
        simp at h1 ⊢
        omega
      | succ n ih =>
        rw [pow_succ, hhom, ih]
        push_cast
        ring
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hord_pos : 0 < orderOf g := hfin.orderOf_pos
    have h1 := hpow (orderOf g)
    rw [pow_orderOf_eq_one] at h1
    have hc1 : ordFin K w (c 1) = 0 := by
      have h' := hhom 1 1
      simp at h'
      omega
    rw [hc1] at h1
    have hne : (orderOf g : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.1 h1.symm).resolve_left hne
  choose c₀ hc₀ using fun g ↦ (mem_range_intUnitsIncl_iff K w (c g)).2 (hzero g)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c₀, continuous_of_discreteTopology, fun g₁ g₂ ↦
    intUnitsIncl_injective K w (by
      rw [map_add, map_sub, intUnitsIncl_equivariant, hc₀, hc₀, hc₀]
      exact hc g₁ g₂)⟩

private lemma FinBridge.subsingleton_H2_intUnits [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) (hunram : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Subsingleton (finCompletionIntUnitsModule K w).H2 := by
  let := B.embV.toMulSemiringAction
  let := B.embV.toIsLocalGalois
  let := B.embV.toIsLocalGalois.toIsProGalois
  let : Fintype (finDecompGal K w) := Fintype.ofFinite _
  obtain ⟨φ, hφ⟩ := B.embV.toIsLocalGalois.frobenius_spec.left
  set q : ℕ := residueCard (LocField (w.below K)) (intQpBar p)
  have hq_eq : q = (w.below K).q := B.embV.residueCard_eq
  set f : ℕ := w.asIdeal.inertiaDeg (𝓞 K)
  have hcard : Nat.card (finDecompGal K w) = f := by
    rw [card_finDecompGal_eq K w, hunram, one_mul]
  have hf_pos : 0 < f := Nat.card_pos.trans_eq hcard
  have hcard_fin : Fintype.card (finDecompGal K w) = f := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hroot_bound : ∀ (g : decompGroup Gal(Ω/K) A) (k : ℕ),
      (∀ z : PadicAlgCl p, (intQpBar p).valuation z ≤ 1 →
        (intQpBar p).valuation (g • z - z ^ (q ^ k)) < 1) →
      B.resD g = 1 → 0 < k → f ≤ k := by
    intro g k hg hker hk
    have hpow_res (x : ResField w) : x ^ (q ^ k) = x := by
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := LocInt w) x
      have hy_val : (intQpBar p).valuation (B.ιW y.1) ≤ 1 := by
        rw [ValuationSubring.valuation_le_one_iff]
        change ‖B.ιW y.1‖ ≤ 1
        have hle : Valued.v y.1 ≤ Valued.v (1 : LocField w) := by rw [map_one]; exact y.2
        exact_mod_cast (show (‖B.ιW y.1‖₊ : NNReal) ≤ 1 by simpa using (B.ιW_val y.1 1).2 hle)
      have hfix : g • B.ιW y.1 = B.ιW y.1 := by
        rw [B.ιW_equiv, hker, finCompletionHom_one]; rfl
      have hlt := hg (B.ιW y.1) hy_val
      rw [hfix, ← map_pow, ← map_sub] at hlt
      have hlt_norm : ‖B.ιW (y.1 - y.1 ^ (q ^ k))‖ < 1 := by
        have hnot : ¬ (1 ≤ (intQpBar p).valuation (B.ιW (y.1 - y.1 ^ (q ^ k)))) :=
          not_le_of_gt hlt
        have hle_sub : Valued.v (y.1 - y.1 ^ (q ^ k)) ≤ Valued.v (1 : LocField w) := by
          rw [map_one]; exact sub_mem y.2 (pow_mem y.2 _)
        have hmem_le : ‖B.ιW (y.1 - y.1 ^ (q ^ k))‖ ≤ 1 := by
          exact_mod_cast (show (‖B.ιW (y.1 - y.1 ^ (q ^ k))‖₊ : NNReal) ≤ 1 by
            simpa using (B.ιW_val (y.1 - y.1 ^ (q ^ k)) 1).2 hle_sub)
        refine lt_of_le_of_ne hmem_le fun heq ↦ hnot ?_
        have hinv_mem : (B.ιW (y.1 - y.1 ^ (q ^ k)))⁻¹ ∈ intQpBar p := by
          change ‖(B.ιW (y.1 - y.1 ^ (q ^ k)))⁻¹‖ ≤ 1
          rw [norm_inv, heq, inv_one]
        have hval_inv : (intQpBar p).valuation (B.ιW (y.1 - y.1 ^ (q ^ k)))⁻¹ ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 hinv_mem
        rw [map_inv₀] at hval_inv
        have hpos0 : 0 < (intQpBar p).valuation (B.ιW (y.1 - y.1 ^ (q ^ k))) := by
          rw [zero_lt_iff, Valuation.ne_zero_iff]
          intro h0
          rw [h0, norm_zero] at heq
          exact zero_ne_one heq
        exact (inv_le_one_iff₀.1 hval_inv).resolve_left (not_le_of_gt hpos0)
      have hv_lt : Valued.v (y.1 - y.1 ^ (q ^ k)) < 1 := by
        have hnot : ¬ (Valued.v (1 : LocField w) ≤ Valued.v (y.1 - y.1 ^ (q ^ k))) := by
          intro hle
          have h1 : (1 : ℝ) ≤ ‖B.ιW (y.1 - y.1 ^ (q ^ k))‖ := by
            exact_mod_cast (show (1 : NNReal) ≤ ‖B.ιW (y.1 - y.1 ^ (q ^ k))‖₊ by
              simpa using (B.ιW_val 1 (y.1 - y.1 ^ (q ^ k))).2 hle)
          exact not_le_of_gt hlt_norm h1
        rw [map_one] at hnot
        exact lt_of_not_ge hnot
      have hsub0 : IsLocalRing.residue (LocInt w) (y - y ^ (q ^ k)) = 0 := by
        by_contra hne
        have hu : IsUnit (y - y ^ (q ^ k)) := by
          by_contra hnu
          have hmem : y - y ^ (q ^ k) ∈ IsLocalRing.maximalIdeal (LocInt w) := hnu
          have h0 : IsLocalRing.residue (LocInt w) (y - y ^ (q ^ k)) = 0 :=
            (IsLocalRing.residue_eq_zero_iff _).2 hmem
          exact hne h0
        obtain ⟨u, hu_eq⟩ := hu
        have hmul : Valued.v u.val.1 * Valued.v u.inv.1 = 1 := by
          rw [← map_mul, show u.val.1 * u.inv.1 = 1 from congrArg Subtype.val u.val_inv, map_one]
        have hge : 1 ≤ Valued.v u.val.1 := by
          calc (1 : WithZero (Multiplicative ℤ)) = Valued.v u.val.1 * Valued.v u.inv.1 := hmul.symm
            _ ≤ Valued.v u.val.1 * 1 := by gcongr; exact u.inv.2
            _ = Valued.v u.val.1 := mul_one _
        have hval_u : u.val.1 = y.1 - y.1 ^ (q ^ k) := congrArg Subtype.val hu_eq
        rw [hval_u] at hge
        exact not_le_of_gt hv_lt hge
      rw [map_sub, map_pow, sub_eq_zero] at hsub0
      exact hsub0.symm
    have hcard_res : Nat.card (ResField w) = q ^ f := by
      have hLies : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩
      rw [card_ResField w, hq_eq]
      exact (Ideal.absNorm_pow_inertiaDeg (w.below K).asIdeal w.asIdeal).symm
    have hfin_res : Finite (ResField w) :=
      Nat.finite_of_card_ne_zero (by rw [card_ResField w]; exact w.q_ne_zero)
    let : Fintype (ResField w) := Fintype.ofFinite _
    have hle : q ^ f ≤ q ^ k := by
      have hqk_gt : 1 < q ^ k := by
        rw [hq_eq]
        exact one_lt_pow₀ (w.below K).one_lt_q hk.ne'
      let P : Polynomial (ResField w) := Polynomial.X ^ (q ^ k) - Polynomial.X
      have hP_ne : P ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p : Polynomial (ResField w) ↦ p.coeff (q ^ k)) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_X,
          ite_eq_right hqk_gt.ne, sub_zero, Polynomial.coeff_zero] at hcoeff
        exact one_ne_zero hcoeff
      have hdeg : P.natDegree ≤ q ^ k :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans hqk_gt.le))
      have hsub : (Finset.univ : Finset (ResField w)).val ⊆ P.roots := by
        intro a _
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp [P, hpow_res a]
      have hcard_le : Fintype.card (ResField w) ≤ P.roots.card := by
        have := Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).2 hsub)
        simpa using this
      calc q ^ f = Nat.card (ResField w) := hcard_res.symm
        _ = Fintype.card (ResField w) := Nat.card_eq_fintype_card
        _ ≤ P.roots.card := hcard_le
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ k := hdeg
    exact (Nat.pow_le_pow_iff_right (hq_eq ▸ (w.below K).one_lt_q)).1 hle
  set σ : finDecompGal K w := B.resD φ
  have hord_σ : orderOf σ = f := by
    have hdvd : orderOf σ ∣ f := by
      rw [← hcard_fin]; exact orderOf_dvd_card
    have hpos : 0 < orderOf σ := (isOfFinOrder_of_finite σ).orderOf_pos
    have hge : f ≤ orderOf σ := by
      refine hroot_bound (φ ^ orderOf σ) (orderOf σ) (fun z hz ↦ (hφ.pow (orderOf σ)).2 z hz) ?_ hpos
      rw [map_pow, pow_orderOf_eq_one]
    exact le_antisymm (Nat.le_of_dvd hf_pos hdvd) hge
  have hgen : ∀ g : finDecompGal K w, g ∈ Subgroup.zpowers σ := by
    have htop : Subgroup.zpowers σ = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord_σ, hcard]
    intro g; rw [htop]; trivial
  have hinertia : ∀ t ∈ inertiaGroup (decompGroup Gal(Ω/K) A) (intQpBar p),
      B.resD t = 1 := by
    intro t ht
    obtain ⟨k, hk_lt, hk_eq⟩ : ∃ k : ℕ, k < f ∧ σ ^ k = B.resD t := by
      obtain ⟨m, hm⟩ := hgen (B.resD t)
      refine ⟨(m % (f : ℤ)).toNat, ?_, ?_⟩
      · have hmod := Int.emod_lt_of_pos m (Int.natCast_pos.2 hf_pos)
        omega
      · have hnn : 0 ≤ m % (f : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.2 hf_pos.ne')
        have h1 : σ ^ ((m % (f : ℤ)).toNat : ℤ) = σ ^ m := by
          rw [Int.toNat_of_nonneg hnn, ← hord_σ, zpow_mod_orderOf]
        exact (zpow_natCast σ _).symm.trans (h1.trans hm)
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero] at hk_eq; exact hk_eq.symm
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hge : f ≤ k := by
        refine hroot_bound (t⁻¹ * φ ^ k) k (fun z hz ↦ ?_) ?_ hk_pos
        · have htinv : t⁻¹ ∈ inertiaGroup (decompGroup Gal(Ω/K) A) (intQpBar p) :=
            Subgroup.inv_mem _ ht
          have hfk := hφ.pow k
          have h1 : (intQpBar p).valuation ((φ ^ k) • z - z ^ (q ^ k)) < 1 := hfk.2 z hz
          have h2 : (intQpBar p).valuation (t⁻¹ • ((φ ^ k) • z) - (φ ^ k) • z) < 1 := by
            have hfz : (intQpBar p).valuation ((φ ^ k) • z) ≤ 1 := by
              rw [ValuationSubring.valuation_le_one_iff]
              have hz_mem : z ∈ intQpBar p := (ValuationSubring.valuation_le_one_iff _ _).1 hz
              have hmem := B.embV.toIsLocalGalois.mem_decompGroup (φ ^ k)
              have hsmul : (φ ^ k) • z ∈ (φ ^ k) • intQpBar p := Set.smul_mem_smul_set hz_mem
              rwa [show (φ ^ k) • intQpBar p = intQpBar p from hmem] at hsmul
            simpa using htinv.2 ((φ ^ k) • z) hfz
          have hsum : (t⁻¹ * φ ^ k) • z - z ^ (q ^ k) =
              (t⁻¹ • ((φ ^ k) • z) - (φ ^ k) • z) + ((φ ^ k) • z - z ^ (q ^ k)) := by
            rw [mul_smul]; ring
          rw [hsum]
          exact Valuation.map_add_lt _ h2 h1
        · rw [map_mul, map_inv, map_pow, ← hk_eq, inv_mul_cancel]
      omega
  let χ : QZChar (finDecompGal K w) := DiscreteModule.generatorChar hgen
  let uπ : (finCompletionUnitsModule K w).H0 := ⟨locUniformizer K w, locUniformizer_fixed K w⟩
  have hinv_cyc : B.localInv (cyclicClass (finCompletionUnitsModule K w).ρ χ uπ) =
      QZ.ofZMod f 1 := by
    have hbij := IsLocalGalois.classOfInvariant_bijective
      (Γ := decompGroup Gal(Ω/K) A) (k := LocField (w.below K)) (A := intQpBar p)
    apply hbij.1
    rw [B.classOfInvariant_localInv]
    have hinf_eq : B.infH2 (cyclicClass (finCompletionUnitsModule K w).ρ χ uπ) =
        cyclicClass unitsRep (QZChar.comap B.resD χ)
          (DiscreteUnits.ofBase (decompGroup Gal(Ω/K) A) (PadicAlgCl p)
            (Additive.ofMul (uniformizer (w.below K)))) := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      let ιWAdd : (finCompletionUnitsModule K w).V →ₗ[ℤ] DiscreteUnits (PadicAlgCl p) :=
        (Units.map B.ιW.toMonoidHom).toAdditive.toIntLinearMap
      change ιWAdd (QZ.carry (χ.1 (B.resD g₁)) (χ.1 (B.resD g₂)) • uπ.1) = _
      rw [map_zsmul]
      congr 1
      apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
      apply Units.ext
      exact B.ιW_locMap (uniformizer (w.below K)).val
    rw [hinf_eq]
    have hord1 : ordRat (LocField (w.below K)) (intQpBar p)
        (DiscreteUnits.ofBase (decompGroup Gal(Ω/K) A) (PadicAlgCl p)
          (Additive.ofMul (uniformizer (w.below K)))).1 = (1 : ℤ) := by
      have hunif : IsUniformiser (intQpBar p) (uniformizer (w.below K)).val :=
        B.embV.isUniformiser_iff.2 (v_uniformizer (w.below K))
      simpa using hunif.ordRat_eq_one B.embV.toIsLocalGalois
    have hcls := IsLocalGalois.isClassOfInvariant_classOfInvariant.2
      (QZChar.comap B.resD χ) (fun t ht ↦ by
        change χ.1 (B.resD t) = 0
        rw [hinertia t ht]
        exact map_one (QZChar.toHom χ))
      φ hφ _ 1 hord1
    rw [hcls, one_zsmul]
    congr 1
    change χ.1 σ = QZ.ofZMod f 1
    have hpow1 := DiscreteModule.generatorChar_pow hgen 1
    rw [pow_one, Nat.cast_one, hcard_fin] at hpow1
    exact hpow1
  let ordMapH2 : (finCompletionUnitsModule K w).H2 →+ (trivialIntModule K w).H2 :=
    pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (trivialIntModule K w).ρ)
      (.id _) (ordFin K w) (fun σ x ↦ ordFin_invariant K w σ x)
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hord_inj : Injective ordMapH2 := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    have htor : f • B.localInv α = 0 := by
      rw [← hcard]
      exact (B.mem_range_localInv_iff (B.localInv α)).1 ⟨α, rfl⟩
    obtain ⟨k, hk⟩ := QZ.exists_ofZMod htor
    have hα_eq : α = (k.val : ℕ) • cyclicClass (finCompletionUnitsModule K w).ρ χ uπ := by
      apply B.localInv_injective
      rw [map_nsmul, hinv_cyc, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, hk]
    have hord_cyc : ordMapH2 (cyclicClass (finCompletionUnitsModule K w).ρ χ uπ) =
        cyclicClass (trivialIntModule K w).ρ χ ⟨(1 : ℤ), fun _ ↦ rfl⟩ := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      change ordFin K w (QZ.carry (χ.1 g₁) (χ.1 g₂) • locUniformizer K w) = _
      rw [map_zsmul, ordFin_locUniformizer, hunram]
      rfl
    rw [hα_eq, map_nsmul, hord_cyc, ← map_nsmul] at hα
    have hmem_norm := (DiscreteModule.cyclicClass_eq_zero_iff_mem_norm_of_isCyclic
      (trivialIntModule K w).ρ hgen _).1 hα
    obtain ⟨m, hm⟩ := hmem_norm
    let mZ : ℤ := m
    have hval : (∑ _ : finDecompGal K w, mZ) = (k.val : ℕ) • (1 : ℤ) := congrArg Subtype.val hm
    rw [Finset.sum_const, Finset.card_univ, hcard_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hval
    have hdvd : (f : ℤ) ∣ (k.val : ℤ) := ⟨mZ, hval.symm⟩
    have hdvdN : f ∣ k.val := Int.natCast_dvd_natCast.1 hdvd
    have hk0 : k = 0 := by
      rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
      exact hdvdN
    rw [hα_eq, hk0, ZMod.val_zero, zero_smul]
  let inclMapH2 : (finCompletionIntUnitsModule K w).H2 →+ (finCompletionUnitsModule K w).H2 :=
    pairMapH2 (ρ := (finCompletionIntUnitsModule K w).ρ) (ρ' := (finCompletionUnitsModule K w).ρ)
      (.id _) (intUnitsIncl K w) (fun σ x ↦ (intUnitsIncl_equivariant K w σ x).symm)
  have hcomp0 : ∀ β : (finCompletionIntUnitsModule K w).H2, ordMapH2 (inclMapH2 β) = 0 := by
    intro β
    induction β using QuotientAddGroup.induction_on with | H z =>
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩
    have h0 : ordFin K w (intUnitsIncl K w (z.1 (g₁, g₂))) = 0 :=
      (mem_range_intUnitsIncl_iff K w _).1 ⟨z.1 (g₁, g₂), rfl⟩
    show ordFin K w (intUnitsIncl K w (z.1 (g₁, g₂))) = (0 : ℤ) - (0 : ℤ) + (0 : ℤ)
    rw [h0]
    simp
  refine ⟨fun a b ↦ ?_⟩
  have h0 (x : (finCompletionIntUnitsModule K w).H2) : x = 0 :=
    mapH2_intUnitsIncl_injective K w (hord_inj ((hcomp0 x).trans (by rw [map_zero, map_zero])))
  rw [h0 a, h0 b]

/-- **Unramified local integral units `H² = 0`:** if `w` is unramified over `K`, then
`H²(finDecompGal K w, (LocInt w)ˣ) = 0`. -/
theorem subsingleton_H2_finCompletionIntUnitsModule {w : FinPlace L}
    (hunram : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    Subsingleton (finCompletionIntUnitsModule K w).H2 := by
  let C := chosenAnyFinBridge K w
  let := C.algL; let := C.algK; let := C.tower; let := C.hp; let := C.algV
  exact C.bridge.subsingleton_H2_intUnits K hunram

end UnramifiedIntegralUnits

/-! ### Independence of the embedding, cyclic-class formula, and tower restriction -/

section BridgeIndependence

set_option maxHeartbeats 250000

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma prime_eq_of_anyFinBridge {w : FinPlace L}
    (C₁ C₂ : AnyFinBridge K w) : C₁.p = C₂.p := by
  have hmem (C : AnyFinBridge K w) : (C.p : 𝓞 K) ∈ (w.below K).asIdeal := by
    let : Algebra L Ω := C.algL
    let : Algebra K Ω := C.algK
    let : IsScalarTower K L Ω := C.tower
    let : Fact C.p.Prime := C.hp
    let : Algebra (LocField (w.below K)) (PadicAlgCl C.p) := C.algV
    have hv : IsPlaceOver C.A (w.below K) := C.hw.isPlaceOver_below
    have hlt : C.A.valuation (C.p : Ω) < 1 := by
      rw [← C.bridge.embV.comap_eq]
      exact valuation_comap_intQpBar_lt_one C.j
    exact (hv (C.p : 𝓞 K)).1 (by simpa using hlt)
  have h1 := hmem C₁
  have h2 := hmem C₂
  by_contra hne
  have hcop : Nat.Coprime C₁.p C₂.p :=
    (Nat.coprime_primes C₁.hp.out C₂.hp.out).2 hne
  have hbez : (1 : 𝓞 K) ∈ (w.below K).asIdeal := by
    have hgcd := Nat.gcd_eq_gcd_ab C₁.p C₂.p
    rw [hcop.gcd_eq_one] at hgcd
    have hcast : (1 : 𝓞 K) = (C₁.p : 𝓞 K) * (Nat.gcdA C₁.p C₂.p : 𝓞 K) +
        (C₂.p : 𝓞 K) * (Nat.gcdB C₁.p C₂.p : 𝓞 K) := by
      exact_mod_cast hgcd
    rw [hcast]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)
  exact (w.below K).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hbez isUnit_one)

private lemma FinBridge.padic_mem_fieldRange [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {w : FinPlace L} {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) (z : ℚ_[p]) :
    algebraMap ℚ_[p] (PadicAlgCl p) z ∈ B.ιW.fieldRange := by
  let : MulSemiringAction (decompGroup Gal(Ω/K) A) (PadicAlgCl p) := B.embV.toMulSemiringAction
  have hcl : IsClosed (B.ιW.fieldRange : Set (PadicAlgCl p)) := by
    have heq : (B.ιW.fieldRange : Set (PadicAlgCl p)) =
        ⋂ g ∈ {g : decompGroup Gal(Ω/K) A | B.resD g = 1},
          {y : PadicAlgCl p | g • y = y} := by
      ext y
      simp only [SetLike.mem_coe, RingHom.mem_fieldRange, Set.mem_iInter, Set.mem_ofPred_eq]
      exact (B.ιW_fixed y).symm
    rw [heq]
    refine isClosed_biInter fun g _ ↦ ?_
    have hcont : Continuous (fun y : PadicAlgCl p ↦ g • y) :=
      continuous_of_mapsTo_intQpBar (MulSemiringAction.toRingHom _ _ g) fun y hy ↦ by
        have hg := B.embV.toIsLocalGalois.mem_decompGroup g
        have hsmul : g • y ∈ g • intQpBar p := Set.smul_mem_smul_set hy
        rwa [show g • intQpBar p = intQpBar p from hg] at hsmul
    exact isClosed_eq hcont continuous_id
  exact hcl.closure_subset (padic_mem_topologicalClosure B.ιW.fieldRange z)

/-- Generalized comparison of two `IsLocalGalois` actions on `PadicAlgCl p` intertwined by an
automorphism `τ : Gp p` along a local-field embedding `eK : k₁ →+* k₂` of ramification index `e`
and residue degree `f`, carrying `α₁ ∈ H²(G₁, L₁ˣ)` to `α₂ ∈ H²(G₂, L₂ˣ)`. -/
private lemma localInv_mul_eq_of_padicEquiv {p : ℕ} [Fact p.Prime]
    {D₁ D₂ k₁ k₂ : Type} [Group D₁] [TopologicalSpace D₁] [Group D₂] [TopologicalSpace D₂]
    [Field k₁] [Field k₂] [Algebra k₁ (PadicAlgCl p)] [Algebra k₂ (PadicAlgCl p)]
    [MulSemiringAction D₁ (PadicAlgCl p)] [MulSemiringAction D₂ (PadicAlgCl p)]
    [lg₁ : IsLocalGalois D₁ k₁ (intQpBar p)] [lg₂ : IsLocalGalois D₂ k₂ (intQpBar p)]
    (eK : k₁ →+* k₂)
    (τ : Gp p)
    (hτ_k : ∀ x : k₁, τ (algebraMap k₁ (PadicAlgCl p) x) = algebraMap k₂ (PadicAlgCl p) (eK x))
    (hτ_comap : (intQpBar p).comap τ.toRingHom = intQpBar p)
    {e f : ℕ} (π₁ : k₁ˣ) (hπ₁ : IsUniformiser (intQpBar p) π₁.val)
    (hord₂ : ordRat k₂ (intQpBar p)
      (DiscreteUnits.ofBase D₂ (PadicAlgCl p) (Additive.ofMul (Units.map eK.toMonoidHom π₁))).1 =
      (e : ℚ))
    (hres : residueCard k₂ (intQpBar p) = residueCard k₁ (intQpBar p) ^ f)
    (r₁ r₂ : QZ)
    (hcls : ∀ (φ : D₂ →ₜ* D₁) (hφ : ∀ (g : D₂) (z : PadicAlgCl p), τ (φ g • z) = g • τ z),
      pairMapH2 (ρ := unitsRep (Γ := D₁) (Ω := PadicAlgCl p))
        (ρ' := unitsRep (Γ := D₂) (Ω := PadicAlgCl p))
        φ (Units.map τ.toRingHom.toMonoidHom).toAdditive.toIntLinearMap
        (fun g z ↦ by
          apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
          apply Units.ext
          exact hφ g (Additive.toMul z).val)
        (classOfInvariant D₁ k₁ (intQpBar p) r₁) =
      classOfInvariant D₂ k₂ (intQpBar p) r₂) :
    (e * f) • r₁ = r₂ := by
  let : IsProGalois D₁ k₁ (PadicAlgCl p) := lg₁.toIsProGalois
  let : IsProGalois D₂ k₂ (PadicAlgCl p) := lg₂.toIsProGalois
  obtain ⟨φ, hφ⟩ : ∃ φ : D₂ →ₜ* D₁, ∀ (g : D₂) (z : PadicAlgCl p), τ (φ g • z) = g • τ z :=
    exists_galois_restrict (Γ := D₁) (Γ' := D₂) (K := k₁) (L := k₂) τ.toRingHom fun g x ↦ by
      change g • τ (algebraMap k₁ (PadicAlgCl p) x) = τ (algebraMap k₁ (PadicAlgCl p) x)
      rw [hτ_k, smul_algebraMap]
  have hord1 : ordRat k₁ (intQpBar p) (DiscreteUnits.ofBase D₁ (PadicAlgCl p) (Additive.ofMul π₁)).1 =
      (1 : ℕ) := by
    simpa using hπ₁.ordRat_eq_one lg₁
  have hord2 : ordRat k₂ (intQpBar p)
      ((Units.map τ.toRingHom.toMonoidHom).toAdditive
        (DiscreteUnits.ofBase D₁ (PadicAlgCl p) (Additive.ofMul π₁)).1) = (e : ℚ) := by
    have heq_π : (Units.map τ.toRingHom.toMonoidHom).toAdditive
        (DiscreteUnits.ofBase D₁ (PadicAlgCl p) (Additive.ofMul π₁)).1 =
        (DiscreteUnits.ofBase D₂ (PadicAlgCl p) (Additive.ofMul (Units.map eK.toMonoidHom π₁))).1 := by
      apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
      apply Units.ext
      exact hτ_k π₁.val
    rw [heq_π]
    exact hord₂
  have hpair_cls :
      pairMapH2 (ρ := unitsRep (Γ := D₁) (Ω := PadicAlgCl p))
        (ρ' := unitsRep (Γ := D₂) (Ω := PadicAlgCl p))
        φ (Units.map τ.toRingHom.toMonoidHom).toAdditive.toIntLinearMap
        (fun g z ↦ by
          apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
          apply Units.ext
          exact hφ g (Additive.toMul z).val)
        (classOfInvariant D₁ k₁ (intQpBar p) r₁) =
      classOfInvariant D₂ k₂ (intQpBar p) ((e * f) • r₁) :=
    IsLocalGalois.pairMapH2_classOfInvariant (Γ' := D₂) (k' := k₂) (Ω' := PadicAlgCl p)
      φ τ.toRingHom hτ_comap hφ (e := e) (f := f)
      (w := DiscreteUnits.ofBase D₁ (PadicAlgCl p) (Additive.ofMul π₁))
      ⟨hord1, hord2⟩ hres r₁
  exact lg₂.classOfInvariant_bijective.1 (hpair_cls.symm.trans (hcls φ hφ))

/-- Given two continuous valuation-preserving embeddings `ι₁ : LocField w₁ →+* PadicAlgCl p` and
`ι₂ : LocField w₂ →+* PadicAlgCl p` whose ranges contain `ℚ_[p]` and a valuation-preserving ring
isomorphism `eW : LocField w₁ ≃+* LocField w₂`, there exists `τ ∈ Gp p` intertwining `ι₁` and `ι₂`
along `eW` and preserving `intQpBar p`. -/
private lemma exists_gp_intertwining {p : ℕ} [hp : Fact p.Prime] {w₁ w₂ : FinPlace L}
    (ι₁ : LocField w₁ →+* PadicAlgCl p) (ι₂ : LocField w₂ →+* PadicAlgCl p)
    (hval₁ : (NormedField.valuation.comap ι₁).IsEquiv Valued.v)
    (hval₂ : (NormedField.valuation.comap ι₂).IsEquiv Valued.v)
    (hpadic₁ : ∀ z : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z ∈ ι₁.fieldRange)
    (hpadic₂ : ∀ z : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z ∈ ι₂.fieldRange)
    (eW : LocField w₁ ≃+* LocField w₂) (heW_v : ∀ x, Valued.v (eW x) = Valued.v x) :
    ∃ τ : Gp p, (∀ x : LocField w₁, τ (ι₁ x) = ι₂ (eW x)) ∧
      (intQpBar p).comap τ.toRingHom = intQpBar p := by
  let F₁ : IntermediateField ℚ_[p] (PadicAlgCl p) := ι₁.fieldRange.toIntermediateField hpadic₁
  let F₂ : IntermediateField ℚ_[p] (PadicAlgCl p) := ι₂.fieldRange.toIntermediateField hpadic₂
  let e₁ : LocField w₁ ≃+* F₁ := RingEquiv.ofBijective
    (ι₁.codRestrict F₁.toSubring fun x ↦ ⟨x, rfl⟩)
    ⟨fun a b h ↦ ι₁.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let e₂ : LocField w₂ ≃+* F₂ := RingEquiv.ofBijective
    (ι₂.codRestrict F₂.toSubring fun x ↦ ⟨x, rfl⟩)
    ⟨fun a b h ↦ ι₂.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let eRing : F₁ ≃+* F₂ := (e₁.symm.trans eW).trans e₂
  have heRing_ι (x : LocField w₁) : (eRing ⟨ι₁ x, ⟨x, rfl⟩⟩ : PadicAlgCl p) = ι₂ (eW x) := by
    change (e₂ (eW (e₁.symm (e₁ x))) : PadicAlgCl p) = ι₂ (eW x)
    rw [RingEquiv.symm_apply_apply]
    rfl
  have heRing_cont : Continuous (fun z : F₁ ↦ (eRing z : PadicAlgCl p)) := by
    let f : F₁ →+* PadicAlgCl p := F₂.val.toRingHom.comp eRing.toRingHom
    change Continuous f
    refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hp_lt : ‖(p : PadicAlgCl p)‖ < 1 := norm_p_lt_one
    have hp_pos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp_lt
    refine ⟨‖(p : PadicAlgCl p)‖ ^ n, pow_pos hp_pos n, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz
    change dist (f z) (f 0) < ε
    rw [map_zero, dist_zero_right]
    obtain ⟨x, hx⟩ : ∃ x : LocField w₁, ι₁ x = z.1 := z.2
    have hnorm1 : ‖ι₁ (x / (p : LocField w₁) ^ n)‖ ≤ 1 := by
      rw [map_div₀, map_pow, map_natCast, hx, norm_div, norm_pow]
      exact (div_le_one (pow_pos hp_pos n)).2 hz.le
    have hv_le : Valued.v (eW (x / (p : LocField w₁) ^ n)) ≤ Valued.v (1 : LocField w₂) := by
      rw [heW_v, map_one, ← (map_one (Valued.v : Valuation (LocField w₁) _))]
      refine (hval₁ (x / (p : LocField w₁) ^ n) 1).1 ?_
      change ‖ι₁ (x / (p : LocField w₁) ^ n)‖₊ ≤ ‖ι₁ 1‖₊
      rw [map_one, nnNorm_one]
      exact_mod_cast hnorm1
    have hnorm2 : ‖ι₂ (eW x / (p : LocField w₂) ^ n)‖ ≤ 1 := by
      have heq : eW (x / (p : LocField w₁) ^ n) = eW x / (p : LocField w₂) ^ n := by
        rw [map_div₀, map_pow, map_natCast]
      rw [heq] at hv_le
      exact_mod_cast (show (‖ι₂ (eW x / (p : LocField w₂) ^ n)‖₊ : NNReal) ≤ 1 by
        simpa using (hval₂ (eW x / (p : LocField w₂) ^ n) 1).2 hv_le)
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, div_le_one (pow_pos hp_pos n)] at hnorm2
    have hfz : f z = ι₂ (eW x) := by
      have hz_eq : z = ⟨ι₁ x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      rw [hz_eq]
      exact heRing_ι x
    rw [hfz]
    exact hnorm2.trans_lt hn
  have heRing_commutes (r : ℚ_[p]) :
      (eRing (algebraMap ℚ_[p] F₁ r) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) r := by
    refine (Padic.denseRange_ratCast p).eq (fun q ↦ ?_)
      (heRing_cont.comp (continuous_algebraMap ℚ_[p] F₁))
      (continuous_algebraMap ℚ_[p] (PadicAlgCl p)) r
    dsimp only [Function.comp_apply]
    have h1 : algebraMap ℚ_[p] F₁ (q : ℚ_[p]) = (q : F₁) := by simp
    have h2 : algebraMap ℚ_[p] (PadicAlgCl p) (q : ℚ_[p]) = (q : PadicAlgCl p) := by simp
    rw [h1, h2, map_ratCast]
    exact map_ratCast F₂.val.toRingHom q
  let eAlg : F₁ ≃ₐ[ℚ_[p]] F₂ :=
    AlgEquiv.ofRingEquiv (f := eRing) fun r ↦ Subtype.ext (heRing_commutes r)
  let τ_hom : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p :=
    (F₂.val.comp eAlg.toAlgHom).liftNormal (PadicAlgCl p)
  let τ : Gp p := AlgEquiv.ofBijective τ_hom
    (AlgHom.normal_bijective ℚ_[p] (PadicAlgCl p) (PadicAlgCl p) τ_hom)
  refine ⟨τ, fun x ↦ ?_, ?_⟩
  · have h1 := AlgHom.liftNormal_commutes (F₂.val.comp eAlg.toAlgHom)
      (PadicAlgCl p) ⟨ι₁ x, ⟨x, rfl⟩⟩
    exact h1.trans (heRing_ι x)
  · have hmem : τ ∈ decompGroup (Gp p) (intQpBar p) := isLocalGalois_padic.mem_decompGroup τ
    ext z
    change τ z ∈ intQpBar p ↔ z ∈ intQpBar p
    have hfix : τ • intQpBar p = intQpBar p := hmem
    constructor
    · intro hz
      have h1 : τ⁻¹ • (τ • z) ∈ τ⁻¹ • intQpBar p := Set.smul_mem_smul_set hz
      rw [inv_smul_smul] at h1
      have hinv : τ⁻¹ • intQpBar p = intQpBar p := isLocalGalois_padic.mem_decompGroup τ⁻¹
      rwa [hinv] at h1
    · intro hz
      have h1 : τ • z ∈ τ • intQpBar p := Set.smul_mem_smul_set hz
      rwa [hfix] at h1

/-- Any two `FinBridge`s for the same `(K, L, w)` induce the exact same local invariant map
`H²(finDecompGal K w, (LocField w)ˣ) →+ ℚ/ℤ`. -/
private lemma FinBridge.localInv_eq_of_same_prime {w : FinPlace L} {p : ℕ} [hp : Fact p.Prime]
    (algK₁ : Algebra K Ω) (algL₁ : Algebra L Ω)
    (tower₁ : @IsScalarTower K L Ω _ algL₁.toSMul algK₁.toSMul)
    (A₁ : ClosurePlace) (algV₁ : Algebra (LocField (w.below K)) (PadicAlgCl p))
    (j₁ : Ω →+* PadicAlgCl p)
    (B₁ : @FinBridge K L _ _ _ _ _ _ algK₁ algL₁ tower₁ w A₁ p hp algV₁ j₁)
    (algK₂ : Algebra K Ω) (algL₂ : Algebra L Ω)
    (tower₂ : @IsScalarTower K L Ω _ algL₂.toSMul algK₂.toSMul)
    (A₂ : ClosurePlace) (algV₂ : Algebra (LocField (w.below K)) (PadicAlgCl p))
    (j₂ : Ω →+* PadicAlgCl p)
    (B₂ : @FinBridge K L _ _ _ _ _ _ algK₂ algL₂ tower₂ w A₂ p hp algV₂ j₂) :
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.localInv) =
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.localInv) := by
  let ιW₁ : LocField w →+* PadicAlgCl p :=
    letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW
  let ιW₂ : LocField w →+* PadicAlgCl p :=
    letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW
  obtain ⟨τ, hτ_ιW, hτ_comap⟩ := exists_gp_intertwining ιW₁ ιW₂
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW_val)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_val)
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.padic_mem_fieldRange)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.padic_mem_fieldRange)
    (RingEquiv.refl _) (fun _ ↦ rfl)
  simp only [RingEquiv.refl_apply] at hτ_ιW
  have hτ_algV (x : LocField (w.below K)) :
      τ (@algebraMap (LocField (w.below K)) (PadicAlgCl p) _ _ algV₁ x) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p) _ _ algV₂ x := by
    have h1 : ιW₁ (locMap (algebraMap K L) rfl x) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p) _ _ algV₁ x :=
      letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW_locMap x
    have h2 : ιW₂ (locMap (algebraMap K L) rfl x) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p) _ _ algV₂ x :=
      letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_locMap x
    rw [← h1, hτ_ιW, h2]
  ext α
  have hmul := @localInv_mul_eq_of_padicEquiv p hp
    (letI := algK₁; decompGroup Gal(Ω/K) A₁)
    (letI := algK₂; decompGroup Gal(Ω/K) A₂)
    (LocField (w.below K)) (LocField (w.below K))
    _ _ _ _ _ _ algV₁ algV₂
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.toMulSemiringAction)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toMulSemiringAction)
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.toIsLocalGalois)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toIsLocalGalois)
    (RingHom.id _) τ hτ_algV hτ_comap 1 1 (uniformizer (w.below K))
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
      B₁.embV.isUniformiser_iff.2 (v_uniformizer (w.below K)))
    (by
      let := algK₂; let := algL₂; let := tower₂; let := algV₂
      let := B₂.embV.toMulSemiringAction; let := B₂.embV.toIsLocalGalois
      have hunif := B₂.embV.isUniformiser_iff.2 (v_uniformizer (w.below K))
      simpa using hunif.ordRat_eq_one B₂.embV.toIsLocalGalois)
    (by
      have h1 : @residueCard (LocField (w.below K)) (PadicAlgCl p) _ _ algV₁ (intQpBar p) =
          (w.below K).q :=
        letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.residueCard_eq
      have h2 : @residueCard (LocField (w.below K)) (PadicAlgCl p) _ _ algV₂ (intQpBar p) =
          (w.below K).q :=
        letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.residueCard_eq
      rw [pow_one, h1, h2])
    _ _ fun φ hφ ↦ by
      have hres_eq (g) :
          (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g) =
            (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g := by
        let σ₁ := (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g)
        let σ₂ := (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g
        apply Subtype.ext; apply AlgEquiv.ext; intro x
        apply (algebraMap L (LocField w)).injective; apply ιW₂.injective
        have h1 : ιW₂ (algebraMap L (LocField w) (σ₁.1 x)) =
            τ (ιW₁ (finCompletionHom K σ₁ (algebraMap L (LocField w) x))) := by
          rw [finCompletionHom_algebraMap, hτ_ιW]
        have h2 : τ (ιW₁ (finCompletionHom K σ₁ (algebraMap L (LocField w) x))) =
            (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
             letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) x)) := by
          have he1 := letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
            B₁.ιW_equiv (φ g) (algebraMap L (LocField w) x)
          rw [← he1, hφ g, hτ_ιW]
        have h3 : (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) x)) =
            ιW₂ (algebraMap L (LocField w) (σ₂.1 x)) := by
          have he2 := letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            B₂.ιW_equiv g (algebraMap L (LocField w) x)
          rw [he2, finCompletionHom_algebraMap]
        exact h1.trans (h2.trans h3)
      have hc1 := letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
        B₁.classOfInvariant_localInv α
      have hc2 := letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
        B₂.classOfInvariant_localInv α
      rw [hc1, hc2]
      induction α using QuotientAddGroup.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      apply (Additive.toMul (α := (PadicAlgCl p)ˣ)).injective
      apply Units.ext
      change τ (ιW₁ (Additive.toMul (z.1 (_, _))).val) = ιW₂ (Additive.toMul (z.1 (_, _))).val
      rw [hτ_ιW, hres_eq, hres_eq]
  simpa using hmul

private lemma localFinInv_eq_of_anyFinBridge {w : FinPlace L} (C : AnyFinBridge K w) :
    localFinInv K w = (letI := C.algL; letI := C.algK; letI := C.tower; letI := C.hp;
      letI := C.algV; C.bridge.localInv) := by
  dsimp only [localFinInv]
  have hp_eq : (chosenAnyFinBridge K w).p = C.p := prime_eq_of_anyFinBridge _ C
  generalize hC₀ : chosenAnyFinBridge K w = C₀ at hp_eq ⊢
  rcases C₀ with ⟨algL₁, algK₁, tower₁, A₁, hw₁, p₁, hp₁, algV₁, j₁, B₁⟩
  rcases C with ⟨algL₂, algK₂, tower₂, A₂, hw₂, p₂, hp₂, algV₂, j₂, B₂⟩
  dsimp only at hp_eq
  subst hp_eq
  exact FinBridge.localInv_eq_of_same_prime algK₁ algL₁ tower₁ A₁ algV₁ j₁ B₁
    algK₂ algL₂ tower₂ A₂ algV₂ j₂ B₂

/-- **Local cyclic-class invariant formula:** for any embedding `K ⊆ L ⊆ Ω`, any finite place `w`
of `L` lying over `v = w.below K`, any `A` over `w`, any restriction map `resD : D_v →ₜ* G_w`
agreeing with `algebraMap L Ω`, any character `χ : QZChar (finDecompGal K w)`, and any
`x : (LocField v)ˣ`, the local invariant `localFinInv K w` of the cyclic class `(χ, locMap x)` is
minus the character applied to `localArtin Gal(Ω/K) A v x`. -/
theorem localFinInv_cyclicClass [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (w : FinPlace L) {A : ClosurePlace} (hw : IsPlaceOver A w)
    (resD : decompGroup Gal(Ω/K) A →ₜ* finDecompGal K w)
    (hresD : ∀ (g : decompGroup Gal(Ω/K) A) (y : L),
      algebraMap L Ω ((resD g).1 y) = g.1 • algebraMap L Ω y)
    (χ : QZChar (finDecompGal K w)) (x : (LocField (w.below K))ˣ) :
    let u : (finCompletionUnitsModule K w).H0 :=
      ⟨Additive.ofMul (Units.map (locMap (algebraMap K L) rfl).toMonoidHom x), fun σ ↦ by
        apply (Additive.toMul (α := (LocField w)ˣ)).injective
        apply Units.ext
        exact finCompletionHom_locMap K σ x.val⟩
    localFinInv K w (cyclicClass (finCompletionUnitsModule K w).ρ χ u) =
      -(abelianLift (QZChar.comap resD χ) (localArtin Gal(Ω/K) A (w.below K) x)).toAdd := by
  have hv : IsPlaceOver A (w.below K) := hw.isPlaceOver_below
  obtain ⟨p, hp, algV, j, ⟨embV⟩⟩ := hv.exists_isCompletionEmb Gal(Ω/K)
  obtain ⟨B⟩ := exists_finBridge (K := K) w hw embV
  have hresD_eq : B.resD = resD := by
    ext g y
    apply (algebraMap L Ω).injective
    rw [B.resD_val, B.hres, hresD]
  let C : AnyFinBridge K w := ⟨inferInstance, inferInstance, inferInstance, A, hw, p, hp, algV, j, B⟩
  rw [localFinInv_eq_of_anyFinBridge C, ← hresD_eq]
  exact B.localInv_cyclicClass hw χ x

/-- Every element of `LocField w` fixed by `finDecompGal K w` lies in the image of
`locMap (algebraMap K L) rfl : LocField (w.below K) →+* LocField w`. -/
theorem exists_locMap_eq_of_forall_finCompletionHom_eq (K : Type) {L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (w : FinPlace L) {x : LocField w}
    (hx : ∀ σ : finDecompGal K w, finCompletionHom K σ x = x) :
    ∃ x₀ : LocField (w.below K), locMap (algebraMap K L) rfl x₀ = x := by
  set C := chosenAnyFinBridge K w
  let : Algebra L Ω := C.algL
  let : Algebra K Ω := C.algK
  let : IsScalarTower K L Ω := C.tower
  let : Fact C.p.Prime := C.hp
  let : Algebra (LocField (w.below K)) (PadicAlgCl C.p) := C.algV
  let : MulSemiringAction (decompGroup Gal(Ω/K) C.A) (PadicAlgCl C.p) :=
    C.bridge.embV.toMulSemiringAction
  let : IsLocalGalois (decompGroup Gal(Ω/K) C.A) (LocField (w.below K)) (intQpBar C.p) :=
    C.bridge.embV.toIsLocalGalois
  have hfix : ∀ g : decompGroup Gal(Ω/K) C.A, g • C.bridge.ιW x = C.bridge.ιW x := fun g ↦ by
    rw [C.bridge.ιW_equiv, hx (C.bridge.resD g)]
  obtain ⟨x₀, hx₀⟩ : C.bridge.ιW x ∈ Set.range (algebraMap (LocField (w.below K)) (PadicAlgCl C.p)) :=
    C.bridge.embV.toIsLocalGalois.toIsGaloisGroup.isInvariant.isInvariant (C.bridge.ιW x) hfix
  refine ⟨x₀, C.bridge.ιW.injective ?_⟩
  rw [C.bridge.ιW_locMap, hx₀]

/-- Canonical inclusion `finDecompGal M w →ₜ* finDecompGal K w` for a tower `K ⊆ M ⊆ L` of
number fields with `L / K` and `L / M` Galois. -/
def finDecompGalTowerIncl (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] (w : FinPlace L) :
    finDecompGal M w →ₜ* finDecompGal K w where
  toFun σ := ⟨σ.1.restrictScalars K, σ.2⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  continuous_toFun := continuous_of_discreteTopology

/-- **Tower restriction compatibility for `localFinInv`:** for a tower `K ⊆ M ⊆ L` and a finite
place `w` of `L` with `u = w.below M`, restricting a class in `H²(finDecompGal K w, L_wˣ)` to
`finDecompGal M w` multiplies its local invariant by `e(u / K) * f(u / K)`. -/
theorem localFinInv_res_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] (w : FinPlace L)
    (α : (finCompletionUnitsModule K w).H2) :
    localFinInv M w
        (pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ)
          (ρ' := (finCompletionUnitsModule M w).ρ)
          (finDecompGalTowerIncl K M w) LinearMap.id
          (fun _ _ ↦ rfl) α) =
      ((w.below M).asIdeal.ramificationIdx (𝓞 K) * (w.below M).asIdeal.inertiaDeg (𝓞 K)) •
        localFinInv K w α := by
  have hbelow : (w.below M).below K = w.below K := by
    ext1
    change (w.asIdeal.comap (algebraMap (𝓞 M) (𝓞 L))).comap (algebraMap (𝓞 K) (𝓞 M)) =
      w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))
    rw [Ideal.comap_comap]
    congr 1
    ext x; exact (IsScalarTower.algebraMap_apply K M L x).symm
  -- Compare `chosenAnyFinBridge K w` and `chosenAnyFinBridge M w`: they have the same prime `p`.
  have hp_eq : (chosenAnyFinBridge K w).p = (chosenAnyFinBridge M w).p := by
    have hmemK : ((chosenAnyFinBridge K w).p : 𝓞 K) ∈ (w.below K).asIdeal := by
      set C := chosenAnyFinBridge K w
      let : Algebra L Ω := C.algL; let : Algebra K Ω := C.algK
      let : IsScalarTower K L Ω := C.tower; let : Fact C.p.Prime := C.hp
      let : Algebra (LocField (w.below K)) (PadicAlgCl C.p) := C.algV
      have hlt : C.A.valuation (C.p : Ω) < 1 := by
        rw [← C.bridge.embV.comap_eq]; exact valuation_comap_intQpBar_lt_one C.j
      exact (C.hw.isPlaceOver_below (C.p : 𝓞 K)).1 (by simpa using hlt)
    have hmemM : ((chosenAnyFinBridge M w).p : 𝓞 K) ∈ (w.below K).asIdeal := by
      set C := chosenAnyFinBridge M w
      let : Algebra L Ω := C.algL; let : Algebra M Ω := C.algK
      let : IsScalarTower M L Ω := C.tower; let : Fact C.p.Prime := C.hp
      let : Algebra (LocField (w.below M)) (PadicAlgCl C.p) := C.algV
      have hlt : C.A.valuation (C.p : Ω) < 1 := by
        rw [← C.bridge.embV.comap_eq]; exact valuation_comap_intQpBar_lt_one C.j
      have h1 : (C.p : 𝓞 M) ∈ (w.below M).asIdeal :=
        (C.hw.isPlaceOver_below (C.p : 𝓞 M)).1 (by simpa using hlt)
      rw [← hbelow]
      change algebraMap (𝓞 K) (𝓞 M) (C.p : 𝓞 K) ∈ (w.below M).asIdeal
      simpa using h1
    by_contra hne
    have hcop : Nat.Coprime (chosenAnyFinBridge K w).p (chosenAnyFinBridge M w).p :=
      (Nat.coprime_primes (chosenAnyFinBridge K w).hp.out (chosenAnyFinBridge M w).hp.out).2 hne
    have hbez : (1 : 𝓞 K) ∈ (w.below K).asIdeal := by
      have hgcd := Nat.gcd_eq_gcd_ab (chosenAnyFinBridge K w).p (chosenAnyFinBridge M w).p
      rw [hcop.gcd_eq_one] at hgcd
      have hcast : (1 : 𝓞 K) = ((chosenAnyFinBridge K w).p : 𝓞 K) *
          (Nat.gcdA (chosenAnyFinBridge K w).p (chosenAnyFinBridge M w).p : 𝓞 K) +
          ((chosenAnyFinBridge M w).p : 𝓞 K) *
          (Nat.gcdB (chosenAnyFinBridge K w).p (chosenAnyFinBridge M w).p : 𝓞 K) := by
        exact_mod_cast hgcd
      rw [hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmemK) (Ideal.mul_mem_right _ _ hmemM)
    exact (w.below K).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hbez isUnit_one)
  dsimp only [localFinInv]
  generalize hCK : chosenAnyFinBridge K w = CK at hp_eq ⊢
  generalize hCM : chosenAnyFinBridge M w = CM at hp_eq ⊢
  rcases CK with ⟨algL₁, algK₁, tower₁, A₁, hw₁, p₁, hp₁, algV₁, j₁, B₁⟩
  rcases CM with ⟨algL₂, algM₂, tower₂, A₂, hw₂, p₂, hp₂, algV₂, j₂, B₂⟩
  dsimp only at hp_eq
  subst hp_eq
  let ιW₁ : LocField w →+* PadicAlgCl p₁ :=
    letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW
  let ιW₂ : LocField w →+* PadicAlgCl p₁ :=
    letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW
  obtain ⟨τ, hτ_ιW, hτ_comap⟩ := exists_gp_intertwining ιW₁ ιW₂
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW_val)
    (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_val)
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.padic_mem_fieldRange)
    (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.padic_mem_fieldRange)
    (RingEquiv.refl _) (fun _ ↦ rfl)
  simp only [RingEquiv.refl_apply] at hτ_ιW
  let eKM : LocField (w.below K) →+* LocField (w.below M) := locMap (algebraMap K M) hbelow
  have hloc_comp (x : LocField (w.below K)) :
      locMap (algebraMap M L) rfl (eKM x) = locMap (algebraMap K L) rfl x := by
    refine ((w.below K).denseRange_algebraMap K).eq (fun r ↦ ?_)
      ((continuous_locMap (algebraMap M L) rfl).comp (continuous_locMap (algebraMap K M) hbelow))
      (continuous_locMap (algebraMap K L) rfl) x
    dsimp only [Function.comp_apply, eKM]
    rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap, IsScalarTower.algebraMap_apply K M L]
  have hτ_k (x : LocField (w.below K)) :
      τ (@algebraMap (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₁ x) =
        @algebraMap (LocField (w.below M)) (PadicAlgCl p₁) _ _ algV₂ (eKM x) := by
    have h1 : ιW₁ (locMap (algebraMap K L) rfl x) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₁ x :=
      letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW_locMap x
    have h2 : ιW₂ (locMap (algebraMap M L) rfl (eKM x)) =
        @algebraMap (LocField (w.below M)) (PadicAlgCl p₁) _ _ algV₂ (eKM x) :=
      letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_locMap (eKM x)
    rw [← h1, hτ_ιW, ← hloc_comp x, h2]
  have hLiesKM : (w.below M).asIdeal.LiesOver (w.below K).asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hbelow.symm⟩
  have hve : Valued.v (eKM (uniformizer (w.below K)).val) =
      WithZero.exp (-(w.below M).asIdeal.ramificationIdx (𝓞 K) : ℤ) := by
    obtain ⟨e', -, he'⟩ := exists_v_locMap_eq_pow (algebraMap K M) hbelow
    obtain ⟨a, ha⟩ := (w.below K).valuation_surjective K (WithZero.exp (-1))
    have ha1 : Valued.v (eKM (algebraMap K (LocField (w.below K)) a)) = WithZero.exp (-1) ^ e' := by
      rw [he', v_algebraMap_eq_valuation, ha]
    have ha2 : Valued.v (eKM (algebraMap K (LocField (w.below K)) a)) =
        WithZero.exp (-1) ^ (w.below M).asIdeal.ramificationIdx (𝓞 K) := by
      rw [locMap_algebraMap, v_algebraMap_eq_valuation,
        ← HeightOneSpectrum.valuation_liesOver M (w.below K) (w.below M) a, ha]
    have hlog := congrArg WithZero.log (ha1.symm.trans ha2)
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp] at hlog
    have he'_eq : e' = (w.below M).asIdeal.ramificationIdx (𝓞 K) := by
      have : (e' : ℤ) * (-1) = ((w.below M).asIdeal.ramificationIdx (𝓞 K) : ℤ) * (-1) := by
        simpa [nsmul_eq_mul] using hlog
      omega
    rw [he', he'_eq, v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  symm
  exact @localInv_mul_eq_of_padicEquiv p₁ hp₁
    (letI := algK₁; decompGroup Gal(Ω/K) A₁)
    (letI := algM₂; decompGroup Gal(Ω/M) A₂)
    (LocField (w.below K)) (LocField (w.below M))
    _ _ _ _ _ _ algV₁ algV₂
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.toMulSemiringAction)
    (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toMulSemiringAction)
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.toIsLocalGalois)
    (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toIsLocalGalois)
    eKM τ hτ_k hτ_comap
    ((w.below M).asIdeal.ramificationIdx (𝓞 K)) ((w.below M).asIdeal.inertiaDeg (𝓞 K))
    (uniformizer (w.below K))
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
      B₁.embV.isUniformiser_iff.2 (v_uniformizer (w.below K)))
    (by
      let := algM₂; let := algL₂; let := tower₂; let := algV₂
      let := B₂.embV.toMulSemiringAction; let := B₂.embV.toIsLocalGalois
      let πM := uniformizer (w.below M)
      have hπM_unif : IsUniformiser (intQpBar p₁) πM.val :=
        B₂.embV.isUniformiser_iff.2 (v_uniformizer (w.below M))
      have hπM_ord : ordRat (LocField (w.below M)) (intQpBar p₁)
          (DiscreteUnits.ofBase (decompGroup Gal(Ω/M) A₂) (PadicAlgCl p₁) (Additive.ofMul πM)).1 = 1 :=
        hπM_unif.ordRat_eq_one B₂.embV.toIsLocalGalois
      -- Compare `eKM π_K` with `π_M ^ e`: they have the same `Valued.v`, hence the same `(intQpBar p₁).valuation`!
      have hv_same : Valued.v (eKM (uniformizer (w.below K)).val) =
          Valued.v (πM.val ^ (w.below M).asIdeal.ramificationIdx (𝓞 K)) := by
        rw [hve, map_pow, v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
      have hunit : Valued.v (eKM (uniformizer (w.below K)).val /
          πM.val ^ (w.below M).asIdeal.ramificationIdx (𝓞 K)) = 1 := by
        rw [map_div₀, hv_same, div_self (by
          rw [map_pow]; exact pow_ne_zero _ ((Valuation.ne_zero_iff Valued.v).2 πM.ne_zero))]
      have hratio_ord : ordRat (LocField (w.below M)) (intQpBar p₁)
          (DiscreteUnits.ofBase (decompGroup Gal(Ω/M) A₂) (PadicAlgCl p₁)
            (Additive.ofMul (Units.map eKM.toMonoidHom (uniformizer (w.below K)) *
              (πM ^ (w.below M).asIdeal.ramificationIdx (𝓞 K))⁻¹))).1 = 0 := by
        let qM : LocField (w.below M) := eKM (uniformizer (w.below K)).val /
          πM.val ^ (w.below M).asIdeal.ramificationIdx (𝓞 K)
        have hmem_int : qM ∈ valRingBelow (LocField (w.below M)) (intQpBar p₁) := by
          rw [B₂.embV.valRingBelow_eq]; exact hunit.le
        have hmem_inv : qM⁻¹ ∈ valRingBelow (LocField (w.below M)) (intQpBar p₁) := by
          rw [B₂.embV.valRingBelow_eq, mem_LocInt, map_inv₀, hunit, inv_one]
        have hv1 : (intQpBar p₁).valuation (algebraMap (LocField (w.below M)) (PadicAlgCl p₁) qM) = 1 := by
          have h1 : (intQpBar p₁).valuation (algebraMap (LocField (w.below M)) (PadicAlgCl p₁) qM) ≤ 1 :=
            hmem_int
          have h2 : ((intQpBar p₁).valuation (algebraMap (LocField (w.below M)) (PadicAlgCl p₁) qM))⁻¹ ≤ 1 := by
            rw [← map_inv₀, ← map_inv₀]
            exact hmem_inv
          have hne0 : (intQpBar p₁).valuation (algebraMap (LocField (w.below M)) (PadicAlgCl p₁) qM) ≠ 0 := by
            rw [Valuation.ne_zero_iff, map_ne_zero]
            exact div_ne_zero ((map_ne_zero eKM).2 (uniformizer _).ne_zero)
              (pow_ne_zero _ πM.ne_zero)
          exact le_antisymm h1 ((inv_le_one_iff₀.1 h2).resolve_left (not_le_of_gt (zero_lt_iff.2 hne0)))
        exact (B₂.embV.toIsLocalGalois.ordRat_eq_zero).2 (by
          simpa [qM, div_eq_mul_inv] using hv1)
      have hadd : (DiscreteUnits.ofBase (decompGroup Gal(Ω/M) A₂) (PadicAlgCl p₁)
          (Additive.ofMul (Units.map eKM.toMonoidHom (uniformizer (w.below K))))).1 =
          (DiscreteUnits.ofBase (decompGroup Gal(Ω/M) A₂) (PadicAlgCl p₁)
            (Additive.ofMul (Units.map eKM.toMonoidHom (uniformizer (w.below K)) *
              (πM ^ (w.below M).asIdeal.ramificationIdx (𝓞 K))⁻¹))).1 +
          (w.below M).asIdeal.ramificationIdx (𝓞 K) •
            (DiscreteUnits.ofBase (decompGroup Gal(Ω/M) A₂) (PadicAlgCl p₁) (Additive.ofMul πM)).1 := by
        apply (Additive.toMul (α := (PadicAlgCl p₁)ˣ)).injective
        apply Units.ext
        simp
      rw [hadd, map_add, hratio_ord, zero_add, map_nsmul, hπM_ord, nsmul_eq_mul, mul_one])
    (by
      have h1 : @residueCard (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₁ (intQpBar p₁) =
          (w.below K).q :=
        letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.residueCard_eq
      have h2 : @residueCard (LocField (w.below M)) (PadicAlgCl p₁) _ _ algV₂ (intQpBar p₁) =
          (w.below M).q :=
        letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.residueCard_eq
      rw [h1, h2]
      exact (Ideal.absNorm_pow_inertiaDeg (w.below K).asIdeal (w.below M).asIdeal).symm)
    _ _ fun φ hφ ↦ by
      have hres_eq (g) :
          (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g) =
            finDecompGalTowerIncl K M w
              ((letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g) := by
        let σ₁ := (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g)
        let σ₂ := (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g
        apply Subtype.ext; apply AlgEquiv.ext; intro x
        apply (algebraMap L (LocField w)).injective; apply ιW₂.injective
        have h1 : ιW₂ (algebraMap L (LocField w) (σ₁.1 x)) =
            τ (ιW₁ (finCompletionHom K σ₁ (algebraMap L (LocField w) x))) := by
          rw [finCompletionHom_algebraMap, hτ_ιW]
        have h2 : τ (ιW₁ (finCompletionHom K σ₁ (algebraMap L (LocField w) x))) =
            (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂
             letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) x)) := by
          have he1 := letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
            B₁.ιW_equiv (φ g) (algebraMap L (LocField w) x)
          rw [← he1, hφ g, hτ_ιW]
        have h3 : (letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂
            letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) x)) =
            ιW₂ (algebraMap L (LocField w) (σ₂.1 x)) := by
          have he2 := letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂
            B₂.ιW_equiv g (algebraMap L (LocField w) x)
          rw [he2, finCompletionHom_algebraMap]
        exact h1.trans (h2.trans h3)
      have hc1 := letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
        B₁.classOfInvariant_localInv α
      have hc2 := letI := algM₂; letI := algL₂; letI := tower₂; letI := algV₂
        B₂.classOfInvariant_localInv
          (pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ)
            (ρ' := (finCompletionUnitsModule M w).ρ)
            (finDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl) α)
      rw [hc1, hc2]
      induction α using QuotientAddGroup.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      apply (Additive.toMul (α := (PadicAlgCl p₁)ˣ)).injective
      apply Units.ext
      change τ (ιW₁ (Additive.toMul (z.1 (_, _))).val) = ιW₂ (Additive.toMul (z.1 (_, _))).val
      rw [hτ_ιW, hres_eq, hres_eq]

/-- Conjugation isomorphism `finDecompGal K w →ₜ* finDecompGal K (w.comap τ.toRingHom)` sending
`σ ↦ τ⁻¹ * σ * τ`. -/
def finDecompGalConj (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (τ : Gal(L/K)) (w : FinPlace L) :
    finDecompGal K w →ₜ* finDecompGal K (w.comap τ.toRingHom) where
  toFun σ := ⟨τ⁻¹ * σ.1 * τ, by
    change (w.comap τ.toRingHom).comap (τ⁻¹.toRingHom.comp (σ.1.toRingHom.comp τ.toRingHom)) =
      w.comap τ.toRingHom
    rw [← finPlace_comap_comp (K := L)]
    have h1 : τ.toRingHom.comp τ⁻¹.toRingHom = RingHom.id L := by ext x; simp
    rw [← RingHom.comp_assoc, h1, RingHom.id_comp, finPlace_comap_comp (K := L), σ.2]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' σ₁ σ₂ := Subtype.ext (by
    change τ⁻¹ * (σ₁.1 * σ₂.1) * τ = (τ⁻¹ * σ₁.1 * τ) * (τ⁻¹ * σ₂.1 * τ)
    group)
  continuous_toFun := continuous_of_discreteTopology

/-- **Conjugation invariance of `localFinInv`:** for any `τ : Gal(L / K)` and finite place `w`,
transporting along `locMap τ.toRingHom rfl` and `finDecompGalConj K τ w` preserves `localFinInv`. -/
theorem localFinInv_conj (K : Type) {L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (τ : Gal(L/K)) (w : FinPlace L)
    (α : (finCompletionUnitsModule K (w.comap τ.toRingHom)).H2) :
    localFinInv K w
        (pairMapH2 (ρ := (finCompletionUnitsModule K (w.comap τ.toRingHom)).ρ)
          (ρ' := (finCompletionUnitsModule K w).ρ)
          (finDecompGalConj K τ w)
          (Units.map (locMap τ.toRingHom (u := w.comap τ.toRingHom) (w := w) rfl).toMonoidHom).toAdditive.toIntLinearMap
          (fun σ x ↦ by
            apply (Additive.toMul (α := (LocField w)ˣ)).injective
            apply Units.ext
            change locMap τ.toRingHom rfl
                (finCompletionHom K (finDecompGalConj K τ w σ) (Additive.toMul x).val) =
              finCompletionHom K σ (locMap τ.toRingHom rfl (Additive.toMul x).val)
            have heq : (locMap τ.toRingHom rfl).comp
                  (finCompletionHom K (finDecompGalConj K τ w σ)) =
                (finCompletionHom K σ).comp (locMap τ.toRingHom rfl) := by
              refine RingHom.ext <| ((w.comap τ.toRingHom).denseRange_algebraMap L).eq (fun y ↦ ?_)
                ((continuous_locMap τ.toRingHom rfl).comp (continuous_finCompletionHom K _))
                ((continuous_finCompletionHom K σ).comp (continuous_locMap τ.toRingHom rfl))
              rw [RingHom.comp_apply, RingHom.comp_apply, finCompletionHom_algebraMap,
                locMap_algebraMap, locMap_algebraMap, finCompletionHom_algebraMap]
              congr 1
              change τ ((τ⁻¹ * σ.1 * τ) y) = σ.1 (τ y)
              simp
            exact RingHom.congr_fun heq (Additive.toMul x).val) α) =
      localFinInv K (w.comap τ.toRingHom) α := by
  let w' : FinPlace L := w.comap τ.toRingHom
  have hbelow : w'.below K = w.below K := by
    change (w.comap τ.toRingHom).comap (algebraMap K L) = w.comap (algebraMap K L)
    rw [← finPlace_comap_comp (K := K)]
    congr 1
    ext x; exact τ.commutes x
  have hp_eq : (chosenAnyFinBridge K w').p = (chosenAnyFinBridge K w).p := by
    have hmem (u : FinPlace L) (hu : u.below K = w.below K) :
        ((chosenAnyFinBridge K u).p : 𝓞 K) ∈ (w.below K).asIdeal := by
      set C := chosenAnyFinBridge K u
      let : Algebra L Ω := C.algL; let : Algebra K Ω := C.algK
      let : IsScalarTower K L Ω := C.tower; let : Fact C.p.Prime := C.hp
      let : Algebra (LocField (u.below K)) (PadicAlgCl C.p) := C.algV
      have hlt : C.A.valuation (C.p : Ω) < 1 := by
        rw [← C.bridge.embV.comap_eq]; exact valuation_comap_intQpBar_lt_one C.j
      rw [← hu]
      exact (C.hw.isPlaceOver_below (C.p : 𝓞 K)).1 (by simpa using hlt)
    have h1 := hmem w' hbelow
    have h2 := hmem w rfl
    by_contra hne
    have hcop : Nat.Coprime (chosenAnyFinBridge K w').p (chosenAnyFinBridge K w).p :=
      (Nat.coprime_primes (chosenAnyFinBridge K w').hp.out (chosenAnyFinBridge K w).hp.out).2 hne
    have hbez : (1 : 𝓞 K) ∈ (w.below K).asIdeal := by
      have hgcd := Nat.gcd_eq_gcd_ab (chosenAnyFinBridge K w').p (chosenAnyFinBridge K w).p
      rw [hcop.gcd_eq_one] at hgcd
      have hcast : (1 : 𝓞 K) = ((chosenAnyFinBridge K w').p : 𝓞 K) *
          (Nat.gcdA (chosenAnyFinBridge K w').p (chosenAnyFinBridge K w).p : 𝓞 K) +
          ((chosenAnyFinBridge K w).p : 𝓞 K) *
          (Nat.gcdB (chosenAnyFinBridge K w').p (chosenAnyFinBridge K w).p : 𝓞 K) := by
        exact_mod_cast hgcd
      rw [hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)
    exact (w.below K).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hbez isUnit_one)
  have hinv_comap : w'.comap τ⁻¹.toRingHom = w := by
    change (w.comap τ.toRingHom).comap τ⁻¹.toRingHom = w
    rw [← finPlace_comap_comp (K := L)]
    have h1 : τ.toRingHom.comp τ⁻¹.toRingHom = RingHom.id L := by ext x; simp
    rw [h1, finPlace_comap_id]
  let eW : LocField w' ≃+* LocField w :=
    RingEquiv.ofRingHom (locMap τ.toRingHom (u := w') (w := w) rfl)
      (locMap τ⁻¹.toRingHom (u := w) (w := w') hinv_comap)
      (RingHom.ext <| (w.denseRange_algebraMap L).eq (fun x ↦ by simp)
        ((continuous_locMap τ.toRingHom rfl).comp (continuous_locMap τ⁻¹.toRingHom hinv_comap))
        continuous_id)
      (RingHom.ext <| (w'.denseRange_algebraMap L).eq (fun x ↦ by simp)
        ((continuous_locMap τ⁻¹.toRingHom hinv_comap).comp (continuous_locMap τ.toRingHom rfl))
        continuous_id)
  have heW_apply (x : LocField w') : eW x = locMap τ.toRingHom (u := w') (w := w) rfl x := rfl
  have heW_v (x : LocField w') : Valued.v (eW x) = Valued.v x :=
    v_locMap_eq_of_surjective τ.toRingHom rfl τ.surjective x
  dsimp only [localFinInv]
  generalize hC1 : chosenAnyFinBridge K w' = C₁ at hp_eq ⊢
  generalize hC2 : chosenAnyFinBridge K w = C₂ at hp_eq ⊢
  rcases C₁ with ⟨algL₁, algK₁, tower₁, A₁, hw₁, p₁, hp₁, algV₁, j₁, B₁⟩
  rcases C₂ with ⟨algL₂, algK₂, tower₂, A₂, hw₂, p₂, hp₂, algV₂, j₂, B₂⟩
  dsimp only at hp_eq
  subst hp_eq
  let ιW₁ : LocField w' →+* PadicAlgCl p₁ :=
    letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW
  let ιW₂ : LocField w →+* PadicAlgCl p₁ :=
    letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW
  obtain ⟨τp, hτp_ιW, hτp_comap⟩ := exists_gp_intertwining ιW₁ ιW₂
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW_val)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_val)
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.padic_mem_fieldRange)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.padic_mem_fieldRange)
    eW heW_v
  let eK : LocField (w'.below K) ≃+* LocField (w.below K) :=
    RingEquiv.ofRingHom (locMap (RingHom.id K) (u := w'.below K) (w := w.below K) (by
        rw [finPlace_comap_id, hbelow]))
      (locMap (RingHom.id K) (u := w.below K) (w := w'.below K) (by
        rw [finPlace_comap_id, hbelow]))
      (RingHom.ext <| ((w.below K).denseRange_algebraMap K).eq (fun x ↦ by simp)
        ((continuous_locMap (RingHom.id K) _).comp (continuous_locMap (RingHom.id K) _))
        continuous_id)
      (RingHom.ext <| ((w'.below K).denseRange_algebraMap K).eq (fun x ↦ by simp)
        ((continuous_locMap (RingHom.id K) _).comp (continuous_locMap (RingHom.id K) _))
        continuous_id)
  have heK_loc (x : LocField (w'.below K)) :
      eW (locMap (algebraMap K L) (u := w'.below K) (w := w') rfl x) =
        locMap (algebraMap K L) (u := w.below K) (w := w) rfl (eK x) := by
    refine ((w'.below K).denseRange_algebraMap K).eq (fun r ↦ ?_)
      ((continuous_locMap τ.toRingHom rfl).comp (continuous_locMap (algebraMap K L) rfl))
      ((continuous_locMap (algebraMap K L) rfl).comp (continuous_locMap (RingHom.id K) _)) x
    dsimp only [Function.comp_apply, eW, eK]
    change locMap τ.toRingHom rfl (locMap (algebraMap K L) rfl (algebraMap K _ r)) =
      locMap (algebraMap K L) rfl (locMap (RingHom.id K) _ (algebraMap K _ r))
    rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]
    congr 1
    exact τ.commutes r
  have hτp_k (x : LocField (w'.below K)) :
      τp (@algebraMap (LocField (w'.below K)) (PadicAlgCl p₁) _ _ algV₁ x) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₂ (eK x) := by
    have h1 : ιW₁ (locMap (algebraMap K L) rfl x) =
        @algebraMap (LocField (w'.below K)) (PadicAlgCl p₁) _ _ algV₁ x :=
      letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.ιW_locMap x
    have h2 : ιW₂ (locMap (algebraMap K L) rfl (eK x)) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₂ (eK x) :=
      letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_locMap (eK x)
    rw [← h1, hτp_ιW, heK_loc, h2]
  have hmul := @localInv_mul_eq_of_padicEquiv p₁ hp₁
    (letI := algK₁; decompGroup Gal(Ω/K) A₁)
    (letI := algK₂; decompGroup Gal(Ω/K) A₂)
    (LocField (w'.below K)) (LocField (w.below K))
    _ _ _ _ _ _ algV₁ algV₂
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.toMulSemiringAction)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toMulSemiringAction)
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.toIsLocalGalois)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toIsLocalGalois)
    eK.toRingHom τp hτp_k hτp_comap 1 1 (uniformizer (w'.below K))
    (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
      B₁.embV.isUniformiser_iff.2 (v_uniformizer (w'.below K)))
    (by
      let := algK₂; let := algL₂; let := tower₂; let := algV₂
      let := B₂.embV.toMulSemiringAction; let := B₂.embV.toIsLocalGalois
      have hv_eK : Valued.v (eK (uniformizer (w'.below K)).val) = WithZero.exp (-1) := by
        change Valued.v (locMap (RingHom.id K) _ (uniformizer (w'.below K)).val) = _
        rw [v_locMap_eq_of_surjective (RingHom.id K) _ Function.surjective_id, v_uniformizer]
      have hunif : IsUniformiser (intQpBar p₁) (eK (uniformizer (w'.below K)).val) :=
        B₂.embV.isUniformiser_iff.2 hv_eK
      simpa using hunif.ordRat_eq_one B₂.embV.toIsLocalGalois)
    (by
      have h1 : @residueCard (LocField (w'.below K)) (PadicAlgCl p₁) _ _ algV₁ (intQpBar p₁) =
          (w'.below K).q :=
        letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.embV.residueCard_eq
      have h2 : @residueCard (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₂ (intQpBar p₁) =
          (w.below K).q :=
        letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.residueCard_eq
      rw [pow_one, h1, h2, hbelow])
    _ _ fun φ hφ ↦ by
      have hres_eq (g) :
          (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g) =
            finDecompGalConj K τ w
              ((letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g) := by
        let σ₁ := (letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g)
        let σ₂ := (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g
        apply Subtype.ext; apply AlgEquiv.ext; intro x
        apply τ.injective
        apply (algebraMap L (LocField w)).injective; apply ιW₂.injective
        have h1 : ιW₂ (algebraMap L (LocField w) (τ (σ₁.1 x))) =
            τp (ιW₁ (finCompletionHom K σ₁ (algebraMap L (LocField w') x))) := by
          rw [finCompletionHom_algebraMap, hτp_ιW, heW_apply, locMap_algebraMap]
          rfl
        have h2 : τp (ιW₁ (finCompletionHom K σ₁ (algebraMap L (LocField w') x))) =
            (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
             letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) (τ x))) := by
          have he1 := letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
            B₁.ιW_equiv (φ g) (algebraMap L (LocField w') x)
          rw [← he1, hφ g, hτp_ιW, heW_apply, locMap_algebraMap]
          rfl
        have h3 : (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) (τ x))) =
            ιW₂ (algebraMap L (LocField w) (τ ((finDecompGalConj K τ w σ₂).1 x))) := by
          have he2 := letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            B₂.ιW_equiv g (algebraMap L (LocField w) (τ x))
          rw [he2, finCompletionHom_algebraMap]
          congr 2
          change σ₂.1 (τ x) = τ ((τ⁻¹ * σ₂.1 * τ) x)
          simp
        exact h1.trans (h2.trans h3)
      have hc1 := letI := algK₁; letI := algL₁; letI := tower₁; letI := algV₁
        B₁.classOfInvariant_localInv α
      have hc2 := letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
        B₂.classOfInvariant_localInv
          (pairMapH2 (ρ := (finCompletionUnitsModule K w').ρ)
            (ρ' := (finCompletionUnitsModule K w).ρ)
            (finDecompGalConj K τ w)
            (Units.map (locMap τ.toRingHom (u := w') (w := w) rfl).toMonoidHom).toAdditive.toIntLinearMap
            (fun σ x ↦ by
              apply (Additive.toMul (α := (LocField w)ˣ)).injective
              apply Units.ext
              change locMap τ.toRingHom rfl
                  (finCompletionHom K (finDecompGalConj K τ w σ) (Additive.toMul x).val) =
                finCompletionHom K σ (locMap τ.toRingHom rfl (Additive.toMul x).val)
              have heq : (locMap τ.toRingHom rfl).comp
                    (finCompletionHom K (finDecompGalConj K τ w σ)) =
                  (finCompletionHom K σ).comp (locMap τ.toRingHom rfl) := by
                refine RingHom.ext <| (w'.denseRange_algebraMap L).eq (fun y ↦ ?_)
                  ((continuous_locMap τ.toRingHom rfl).comp (continuous_finCompletionHom K _))
                  ((continuous_finCompletionHom K σ).comp (continuous_locMap τ.toRingHom rfl))
                rw [RingHom.comp_apply, RingHom.comp_apply, finCompletionHom_algebraMap,
                  locMap_algebraMap, locMap_algebraMap, finCompletionHom_algebraMap]
                congr 1
                change τ ((τ⁻¹ * σ.1 * τ) y) = σ.1 (τ y)
                simp
              exact RingHom.congr_fun heq (Additive.toMul x).val) α)
      rw [hc1, hc2]
      induction α using QuotientAddGroup.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      apply (Additive.toMul (α := (PadicAlgCl p₁)ˣ)).injective
      apply Units.ext
      change τp (ιW₁ (Additive.toMul (z.1 (_, _))).val) =
        ιW₂ (eW (Additive.toMul (z.1 (_, _))).val)
      rw [hτp_ιW, hres_eq, hres_eq]
  rw [mul_one, one_smul] at hmul
  exact hmul.symm

/-- Canonical restriction homomorphism `finDecompGal K w →ₜ* finDecompGal K (w.below M)` for a
tower `K ⊆ M ⊆ L` of number fields with `M / K` and `L / K` Galois. -/
def finDecompGalTowerSurj (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois K L] (w : FinPlace L) :
    finDecompGal K w →ₜ* finDecompGal K (w.below M) where
  toFun σ := ⟨σ.1.restrictNormal M, by
    change FinPlace.comap (σ.1.restrictNormal M).toRingHom (w.below M) = w.below M
    ext1
    change (w.asIdeal.comap (algebraMap (𝓞 M) (𝓞 L))).comap
        (RingOfIntegers.mapRingHom (σ.1.restrictNormal M).toRingHom) =
      w.asIdeal.comap (algebraMap (𝓞 M) (𝓞 L))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 M) (𝓞 L)).comp
          (RingOfIntegers.mapRingHom (σ.1.restrictNormal M).toRingHom) =
        (RingOfIntegers.mapRingHom σ.1.toRingHom).comp (algebraMap (𝓞 M) (𝓞 L)) := by
      ext x
      exact AlgEquiv.restrictNormal_commutes σ.1 M (x : M)
    rw [hcomp, ← Ideal.comap_comap]
    have hw : w.asIdeal.comap (RingOfIntegers.mapRingHom σ.1.toRingHom) = w.asIdeal :=
      congrArg HeightOneSpectrum.asIdeal σ.2
    rw [hw]⟩
  map_one' := Subtype.ext (map_one (AlgEquiv.restrictNormalHom M))
  map_mul' _ _ := Subtype.ext (map_mul (AlgEquiv.restrictNormalHom M) _ _)
  continuous_toFun := continuous_of_discreteTopology

private lemma finPlace_char_eq_of_mem {K : Type} [Field K] [NumberField K] (v : FinPlace K)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h₁ : (p₁ : 𝓞 K) ∈ v.asIdeal) (h₂ : (p₂ : 𝓞 K) ∈ v.asIdeal) : p₁ = p₂ := by
  by_contra hne
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).2 hne
  have hab : (Nat.gcdA p₁ p₂ : ℤ) * (p₁ : ℤ) + (Nat.gcdB p₁ p₂ : ℤ) * (p₂ : ℤ) =
      ((Nat.gcd p₁ p₂ : ℕ) : ℤ) := by
    linarith [Nat.gcd_eq_gcd_ab p₁ p₂]
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    have hmem : ((Nat.gcdA p₁ p₂ : 𝓞 K) * (p₁ : 𝓞 K) + (Nat.gcdB p₁ p₂ : 𝓞 K) * (p₂ : 𝓞 K)) ∈
        v.asIdeal :=
      v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h₁) (v.asIdeal.mul_mem_left _ h₂)
    have hcast : ((Nat.gcdA p₁ p₂ : 𝓞 K) * (p₁ : 𝓞 K) + (Nat.gcdB p₁ p₂ : 𝓞 K) * (p₂ : 𝓞 K)) =
        ((Nat.gcd p₁ p₂ : ℕ) : 𝓞 K) := by
      exact_mod_cast hab
    rw [hcast, hcop.gcd_eq_one, Nat.cast_one] at hmem
    exact hmem
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma padic_mem_fieldRange_locMap (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois K L] [IsGalois M L]
    (w : FinPlace L) [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below K)) (PadicAlgCl p)] {j : Ω →+* PadicAlgCl p}
    (B : FinBridge K w A p j) (z : ℚ_[p]) :
    algebraMap ℚ_[p] (PadicAlgCl p) z ∈
      (B.ιW.comp (locMap (algebraMap M L) (u := w.below M) (w := w) rfl)).fieldRange := by
  let : MulSemiringAction (decompGroup Gal(Ω/K) A) (PadicAlgCl p) := B.embV.toMulSemiringAction
  let eU : LocField (w.below M) →+* LocField w := locMap (algebraMap M L) rfl
  let ιU : LocField (w.below M) →+* PadicAlgCl p := B.ιW.comp eU
  have hcl : IsClosed (ιU.fieldRange : Set (PadicAlgCl p)) := by
    have heq : (ιU.fieldRange : Set (PadicAlgCl p)) =
        ⋂ g ∈ {g : decompGroup Gal(Ω/K) A | finDecompGalTowerSurj K M w (B.resD g) = 1},
          {y : PadicAlgCl p | g • y = y} := by
      ext y
      simp only [SetLike.mem_coe, RingHom.mem_fieldRange, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩ g hg
        change g • B.ιW (eU x) = B.ιW (eU x)
        rw [B.ιW_equiv]
        congr 1
        have heq_f : (finCompletionHom K (B.resD g)).comp eU = eU := by
          refine RingHom.ext <| ((w.below M).denseRange_algebraMap M).eq (fun r ↦ ?_)
            ((continuous_finCompletionHom K _).comp (continuous_locMap (algebraMap M L) rfl))
            (continuous_locMap (algebraMap M L) rfl)
          change finCompletionHom K (B.resD g) (locMap (algebraMap M L) rfl (algebraMap M _ r)) =
            locMap (algebraMap M L) rfl (algebraMap M _ r)
          rw [locMap_algebraMap, finCompletionHom_algebraMap]
          congr 1
          have h1 : (B.resD g).1.restrictNormal M = 1 := congrArg Subtype.val hg
          have h2 := AlgEquiv.restrictNormal_commutes (B.resD g).1 M r
          rw [h1] at h2; exact h2.symm
        exact RingHom.congr_fun heq_f x
      · intro hfix
        have hmemW : y ∈ Set.range B.ιW := (B.ιW_fixed y).1 fun g hg ↦
          hfix g (by rw [hg, map_one])
        obtain ⟨x, rfl⟩ := hmemW
        have hfixM (σ : finDecompGal M w) : finCompletionHom M σ x = x := by
          obtain ⟨g, hg⟩ := B.resD_surj (finDecompGalTowerIncl K M w σ)
          have hg1 : finDecompGalTowerSurj K M w (B.resD g) = 1 := by
            rw [hg]; apply Subtype.ext; apply AlgEquiv.ext; intro r
            apply (algebraMap M L).injective
            exact (AlgEquiv.restrictNormal_commutes _ M r).trans (σ.1.commutes r)
          have hgy := hfix g hg1
          change g • B.ιW x = B.ιW x at hgy
          rw [B.ιW_equiv, hg] at hgy
          exact B.ιW.injective hgy
        obtain ⟨x₀, hx₀⟩ := exists_locMap_eq_of_forall_finCompletionHom_eq M w hfixM
        exact ⟨x₀, congrArg B.ιW hx₀⟩
    rw [heq]
    refine isClosed_biInter fun g _ ↦ ?_
    have hcont : Continuous (fun y : PadicAlgCl p ↦ g • y) :=
      continuous_of_mapsTo_intQpBar (MulSemiringAction.toRingHom _ _ g) fun y hy ↦ by
        have hg := B.embV.toIsLocalGalois.mem_decompGroup g
        have hsmul : g • y ∈ g • intQpBar p := Set.smul_mem_smul_set hy
        rwa [show g • intQpBar p = intQpBar p from hg] at hsmul
    exact isClosed_eq hcont continuous_id
  exact hcl.closure_subset (padic_mem_topologicalClosure ιU.fieldRange z)

/-- **Tower inflation invariance for `localFinInv`:** for a tower `K ⊆ M ⊆ L` with `M / K` and
`L / K` Galois and a finite place `w` of `L`, inflating a class in
`H²(finDecompGal K (w.below M), (LocField (w.below M))ˣ)` along `finDecompGalTowerSurj` and
`locMap (algebraMap M L)` preserves `localFinInv`. -/
theorem localFinInv_inf_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois K L] (w : FinPlace L)
    (α : (finCompletionUnitsModule K (w.below M)).H2) :
    localFinInv K w
        (pairMapH2 (ρ := (finCompletionUnitsModule K (w.below M)).ρ)
          (ρ' := (finCompletionUnitsModule K w).ρ)
          (finDecompGalTowerSurj K M w)
          (Units.map (locMap (algebraMap M L) rfl).toMonoidHom).toAdditive.toIntLinearMap
          (fun σ x ↦ by
            apply (Additive.toMul (α := (LocField w)ˣ)).injective
            apply Units.ext
            change locMap (algebraMap M L) rfl
                (finCompletionHom K (finDecompGalTowerSurj K M w σ) (Additive.toMul x).val) =
              finCompletionHom K σ (locMap (algebraMap M L) rfl (Additive.toMul x).val)
            have heq : (locMap (algebraMap M L) rfl).comp
                  (finCompletionHom K (finDecompGalTowerSurj K M w σ)) =
                (finCompletionHom K σ).comp (locMap (algebraMap M L) rfl) := by
              refine RingHom.ext <| ((w.below M).denseRange_algebraMap M).eq (fun y ↦ ?_)
                ((continuous_locMap (algebraMap M L) rfl).comp (continuous_finCompletionHom K _))
                ((continuous_finCompletionHom K σ).comp (continuous_locMap (algebraMap M L) rfl))
              rw [RingHom.comp_apply, RingHom.comp_apply, finCompletionHom_algebraMap,
                locMap_algebraMap, locMap_algebraMap, finCompletionHom_algebraMap]
              congr 1
              exact AlgEquiv.restrictNormal_commutes σ.1 M y
            exact RingHom.congr_fun heq (Additive.toMul x).val) α) =
      localFinInv K (w.below M) α := by
  let u : FinPlace M := w.below M
  have hbelow : u.below K = w.below K := by
    ext1
    change (w.asIdeal.comap (algebraMap (𝓞 M) (𝓞 L))).comap (algebraMap (𝓞 K) (𝓞 M)) =
      w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))
    rw [Ideal.comap_comap]
    congr 1; ext x; exact (IsScalarTower.algebraMap_apply K M L x).symm
  have hp_eq : (chosenAnyFinBridge K u).p = (chosenAnyFinBridge K w).p := by
    have hmem1 : ((chosenAnyFinBridge K u).p : 𝓞 K) ∈ (w.below K).asIdeal := by
      set C := chosenAnyFinBridge K u
      let : Algebra M Ω := C.algL; let : Algebra K Ω := C.algK
      let : IsScalarTower K M Ω := C.tower; let : Fact C.p.Prime := C.hp
      let : Algebra (LocField (u.below K)) (PadicAlgCl C.p) := C.algV
      have hlt : C.A.valuation (C.p : Ω) < 1 := by
        rw [← C.bridge.embV.comap_eq]; exact valuation_comap_intQpBar_lt_one C.j
      rw [← hbelow]
      exact (C.hw.isPlaceOver_below (C.p : 𝓞 K)).1 (by simpa using hlt)
    have hmem2 : ((chosenAnyFinBridge K w).p : 𝓞 K) ∈ (w.below K).asIdeal := by
      set C := chosenAnyFinBridge K w
      let : Algebra L Ω := C.algL; let : Algebra K Ω := C.algK
      let : IsScalarTower K L Ω := C.tower; let : Fact C.p.Prime := C.hp
      let : Algebra (LocField (w.below K)) (PadicAlgCl C.p) := C.algV
      have hlt : C.A.valuation (C.p : Ω) < 1 := by
        rw [← C.bridge.embV.comap_eq]; exact valuation_comap_intQpBar_lt_one C.j
      exact (C.hw.isPlaceOver_below (C.p : 𝓞 K)).1 (by simpa using hlt)
    exact finPlace_char_eq_of_mem (w.below K) (chosenAnyFinBridge K u).hp.out
      (chosenAnyFinBridge K w).hp.out hmem1 hmem2
  dsimp only [localFinInv]
  generalize hC1 : chosenAnyFinBridge K u = C₁
  generalize hC2 : chosenAnyFinBridge K w = C₂
  rw [hC1, hC2] at hp_eq
  rcases C₁ with ⟨algM₁, algK₁, tower₁, A₁, hw₁, p₁, hp₁, algV₁, j₁, B₁⟩
  rcases C₂ with ⟨algL₂, algK₂, tower₂, A₂, hw₂, p₂, hp₂, algV₂, j₂, B₂⟩
  dsimp only at hp_eq
  subst hp_eq
  have : hp₁ = hp₂ := Subsingleton.elim _ _
  subst this
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  let ιU₁ : LocField u →+* PadicAlgCl p₁ :=
    letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.ιW
  let ιW₂ : LocField w →+* PadicAlgCl p₁ :=
    letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW
  let eU : LocField u →+* LocField w := locMap (algebraMap M L) rfl
  let ιU₂ : LocField u →+* PadicAlgCl p₁ := ιW₂.comp eU
  have heU_val (x y : LocField u) : Valued.v (eU x) ≤ Valued.v (eU y) ↔ Valued.v x ≤ Valued.v y := by
    obtain ⟨e, he_ne, hpow⟩ := exists_v_locMap_eq_pow (algebraMap M L) (u := u) (w := w) rfl
    rw [hpow x, hpow y]
    exact ⟨fun h ↦ by
      by_contra hlt
      push Not at hlt
      have hpow_lt : Valued.v y ^ e < Valued.v x ^ e :=
        pow_lt_pow_left₀ hlt zero_le he_ne
      exact not_lt.2 h hpow_lt,
      fun h ↦ pow_le_pow_left' h _⟩
  have hιU₂_val (x y : LocField u) : ‖ιU₂ x‖₊ ≤ ‖ιU₂ y‖₊ ↔ Valued.v x ≤ Valued.v y :=
    ((letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_val (eU x) (eU y))).trans
      (heU_val x y)
  have hpadic₂ (z : ℚ_[p₁]) : algebraMap ℚ_[p₁] (PadicAlgCl p₁) z ∈ ιU₂.fieldRange :=
    letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
    padic_mem_fieldRange_locMap K M w B₂ z
  obtain ⟨τp, hτp_ιU, hτp_comap⟩ := exists_gp_intertwining ιU₁ ιU₂
    (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.ιW_val)
    hιU₂_val
    (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.padic_mem_fieldRange)
    hpadic₂
    (RingEquiv.refl (LocField u)) (fun _ ↦ rfl)
  simp only [RingEquiv.refl_apply] at hτp_ιU
  let eK : LocField (u.below K) ≃+* LocField (w.below K) :=
    RingEquiv.ofRingHom (locMap (RingHom.id K) (u := u.below K) (w := w.below K) (by
        rw [finPlace_comap_id, hbelow]))
      (locMap (RingHom.id K) (u := w.below K) (w := u.below K) (by
        rw [finPlace_comap_id, hbelow]))
      (RingHom.ext <| ((w.below K).denseRange_algebraMap K).eq (fun x ↦ by simp)
        ((continuous_locMap (RingHom.id K) _).comp (continuous_locMap (RingHom.id K) _))
        continuous_id)
      (RingHom.ext <| ((u.below K).denseRange_algebraMap K).eq (fun x ↦ by simp)
        ((continuous_locMap (RingHom.id K) _).comp (continuous_locMap (RingHom.id K) _))
        continuous_id)
  have heK_loc (x : LocField (u.below K)) :
      eU (locMap (algebraMap K M) (u := u.below K) (w := u) rfl x) =
        locMap (algebraMap K L) (u := w.below K) (w := w) rfl (eK x) := by
    refine ((u.below K).denseRange_algebraMap K).eq (fun r ↦ ?_)
      ((continuous_locMap (algebraMap M L) rfl).comp (continuous_locMap (algebraMap K M) rfl))
      ((continuous_locMap (algebraMap K L) rfl).comp (continuous_locMap (RingHom.id K) _)) x
    dsimp only [Function.comp_apply, eU, eK]
    change locMap (algebraMap M L) rfl (locMap (algebraMap K M) rfl (algebraMap K _ r)) =
      locMap (algebraMap K L) rfl (locMap (RingHom.id K) _ (algebraMap K _ r))
    rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]
    congr 1; exact (IsScalarTower.algebraMap_apply K M L r).symm
  have hτp_k (x : LocField (u.below K)) :
      τp (@algebraMap (LocField (u.below K)) (PadicAlgCl p₁) _ _ algV₁ x) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₂ (eK x) := by
    have h1 : ιU₁ (locMap (algebraMap K M) rfl x) =
        @algebraMap (LocField (u.below K)) (PadicAlgCl p₁) _ _ algV₁ x :=
      letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.ιW_locMap x
    have h2 : ιW₂ (locMap (algebraMap K L) rfl (eK x)) =
        @algebraMap (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₂ (eK x) :=
      letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.ιW_locMap (eK x)
    rw [← h1, hτp_ιU]
    change ιW₂ (eU (locMap (algebraMap K M) rfl x)) = _
    rw [heK_loc, h2]
  have hmul := @localInv_mul_eq_of_padicEquiv p₁ hp₁
    (letI := algK₁; decompGroup Gal(Ω/K) A₁)
    (letI := algK₂; decompGroup Gal(Ω/K) A₂)
    (LocField (u.below K)) (LocField (w.below K))
    _ _ _ _ _ _ algV₁ algV₂
    (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.embV.toMulSemiringAction)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toMulSemiringAction)
    (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.embV.toIsLocalGalois)
    (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.toIsLocalGalois)
    eK.toRingHom τp hτp_k hτp_comap 1 1 (uniformizer (u.below K))
    (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁
      B₁.embV.isUniformiser_iff.2 (v_uniformizer (u.below K)))
    (by
      let := algK₂; let := algL₂; let := tower₂; let := algV₂
      let := B₂.embV.toMulSemiringAction; let := B₂.embV.toIsLocalGalois
      have hv_eK : Valued.v (eK (uniformizer (u.below K)).val) = WithZero.exp (-1) := by
        change Valued.v (locMap (RingHom.id K) _ (uniformizer (u.below K)).val) = _
        rw [v_locMap_eq_of_surjective (RingHom.id K) _ Function.surjective_id, v_uniformizer]
      have hunif : IsUniformiser (intQpBar p₁) (eK (uniformizer (u.below K)).val) :=
        B₂.embV.isUniformiser_iff.2 hv_eK
      simpa using hunif.ordRat_eq_one B₂.embV.toIsLocalGalois)
    (by
      have h1 : @residueCard (LocField (u.below K)) (PadicAlgCl p₁) _ _ algV₁ (intQpBar p₁) =
          (u.below K).q :=
        letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.embV.residueCard_eq
      have h2 : @residueCard (LocField (w.below K)) (PadicAlgCl p₁) _ _ algV₂ (intQpBar p₁) =
          (w.below K).q :=
        letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.embV.residueCard_eq
      rw [pow_one, h1, h2, hbelow])
    _ _ fun φ hφ ↦ by
      have hres_eq (g) :
          (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g) =
            finDecompGalTowerSurj K M w
              ((letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g) := by
        let σ₁ := (letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁; B₁.resD) (φ g)
        let σ₂ := (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂; B₂.resD) g
        apply Subtype.ext; apply AlgEquiv.ext; intro x
        apply (algebraMap M L).injective
        apply (algebraMap L (LocField w)).injective; apply ιW₂.injective
        have h1 : ιW₂ (algebraMap L (LocField w) (algebraMap M L (σ₁.1 x))) =
            τp (ιU₁ (finCompletionHom K σ₁ (algebraMap M (LocField u) x))) := by
          rw [finCompletionHom_algebraMap, hτp_ιU]
          change ιW₂ (algebraMap L (LocField w) (algebraMap M L (σ₁.1 x))) =
            ιW₂ (locMap (algebraMap M L) rfl (algebraMap M (LocField u) (σ₁.1 x)))
          rw [locMap_algebraMap]
        have h2 : τp (ιU₁ (finCompletionHom K σ₁ (algebraMap M (LocField u) x))) =
            (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
             letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) (algebraMap M L x))) := by
          have he1 := letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁
            B₁.ιW_equiv (φ g) (algebraMap M (LocField u) x)
          rw [← he1, hφ g, hτp_ιU]
          change (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            letI := B₂.embV.toMulSemiringAction
            g • ιW₂ (locMap (algebraMap M L) rfl (algebraMap M (LocField u) x))) = _
          rw [locMap_algebraMap]
        have h3 : (letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            letI := B₂.embV.toMulSemiringAction; g • ιW₂ (algebraMap L (LocField w) (algebraMap M L x))) =
            ιW₂ (algebraMap L (LocField w) (algebraMap M L ((finDecompGalTowerSurj K M w σ₂).1 x))) := by
          have he2 := letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
            B₂.ιW_equiv g (algebraMap L (LocField w) (algebraMap M L x))
          rw [he2, finCompletionHom_algebraMap]
          congr 2
          exact (AlgEquiv.restrictNormal_commutes σ₂.1 M x).symm
        exact h1.trans (h2.trans h3)
      have hc1 := letI := algK₁; letI := algM₁; letI := tower₁; letI := algV₁
        B₁.classOfInvariant_localInv α
      have hc2 := letI := algK₂; letI := algL₂; letI := tower₂; letI := algV₂
        B₂.classOfInvariant_localInv
          (pairMapH2 (ρ := (finCompletionUnitsModule K u).ρ)
            (ρ' := (finCompletionUnitsModule K w).ρ)
            (finDecompGalTowerSurj K M w)
            (Units.map (locMap (algebraMap M L) rfl).toMonoidHom).toAdditive.toIntLinearMap
            (fun σ x ↦ by
              apply (Additive.toMul (α := (LocField w)ˣ)).injective
              apply Units.ext
              change locMap (algebraMap M L) rfl
                  (finCompletionHom K (finDecompGalTowerSurj K M w σ) (Additive.toMul x).val) =
                finCompletionHom K σ (locMap (algebraMap M L) rfl (Additive.toMul x).val)
              have heq : (locMap (algebraMap M L) rfl).comp
                    (finCompletionHom K (finDecompGalTowerSurj K M w σ)) =
                  (finCompletionHom K σ).comp (locMap (algebraMap M L) rfl) := by
                refine RingHom.ext <| (u.denseRange_algebraMap M).eq (fun y ↦ ?_)
                  ((continuous_locMap (algebraMap M L) rfl).comp (continuous_finCompletionHom K _))
                  ((continuous_finCompletionHom K σ).comp (continuous_locMap (algebraMap M L) rfl))
                rw [RingHom.comp_apply, RingHom.comp_apply, finCompletionHom_algebraMap,
                  locMap_algebraMap, locMap_algebraMap, finCompletionHom_algebraMap]
                congr 1; exact AlgEquiv.restrictNormal_commutes σ.1 M y
              exact RingHom.congr_fun heq (Additive.toMul x).val) α)
      rw [hc1, hc2]
      induction α using QuotientAddGroup.induction_on with | H z =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      apply (Additive.toMul (α := (PadicAlgCl p₁)ˣ)).injective
      apply Units.ext
      change τp (ιU₁ (Additive.toMul (z.1 (_, _))).val) =
        ιW₂ (eU (Additive.toMul (z.1 (_, _))).val)
      rw [hτp_ιU, hres_eq, hres_eq]
      rfl
  rw [mul_one, one_smul] at hmul
  exact hmul.symm

end BridgeIndependence

end New
