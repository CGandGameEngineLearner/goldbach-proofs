import New.Congruences.BrumerStark.AnalyticClassNumberMinus
import New.Congruences.BrumerStark.DyadicCMPlaceIndex
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Smoothed regulators on the complex-conjugation-fixed places

For the depleted set of DKSW Lemma 2.13 the real and CM ray S-units
have the same columns. Each normalized logarithmic row upstairs is twice
its real row, including the finite ramified and inert places. -/

noncomputable section

namespace New.BrumerStark.CMRay

open NumberField New.OddPart.RitterWeiss.Tate
open scoped Classical NumberField.AdeleRing DiscreteCoefficients

variable {K k : Type} [Field K] [NumberField K] [IsCMField K] [Field k] [IsTotallyReal k] [Algebra k K]
local notation "realField" => maximalRealSubfield K
local notation "π" => FinPlace.below realField (L := K)

/-- Global S-units with residue one at the smoothing places. -/
abbrev raySUnits (L : Type) [Field L] [NumberField L] (S T : Set (FinPlace L)) : Subgroup Lˣ :=
  (rayIdeleSubgroup L S T).comap principalIdele

variable {S T : Set (FinPlace K)}
  (hS : ∀ (g : K ≃ₐ[k] K) w, w ∈ S → g • w ∈ S)
  (hT : ∀ (g : K ≃ₐ[k] K) w, w ∈ T → g • w ∈ T)
  (hfix : ∀ w ∈ S, cmConjugation k K • w = w)
  (hsmooth : ∀ ζ : Kˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits K T → ζ = 1)

include hS hT hfix hsmooth in
/-- Smoothing kills the root of unity measuring the failure of reality. -/
theorem raySUnit_fixed (x : raySUnits K S T) : star x.val = x.val := by
  have hx : principalIdele x.val ∈ rayIdeleSubgroup K S T := x.property
  have hc : star (principalIdele x.val) ∈ rayIdeleSubgroup K S T :=
    transport_mem_ray (cmConjugation k K) (hS _) (hT _) (hT _) hx
  rw [star_principal] at hc
  obtain ⟨ht, hm⟩ := ratio_torsion_of_ray hfix x.val (by
    rw [map_div]
    exact (rayIdeleSubgroup K S T).div_mem hx hc)
  exact (div_eq_one.mp (hsmooth _ ht hm)).symm

include hS in
/-- The ray condition on a real principal element can be read on either field. -/
theorem realUnit_mem (t : realFieldˣ) :
    t.map (maximalRealSubfield K).subtype ∈ raySUnits K S T ↔ t ∈ raySUnits realField (π '' S) (π '' T) := by
  have hc : principalIdele t ∈ (rayIdeleSubgroup K S T).comap realIdeleIncl ↔
      principalIdele t ∈ rayIdeleSubgroup realField (π '' S) (π '' T) :=
    SetLike.ext_iff.mp (comap_ray_real (T := T) hS) (principalIdele t)
  have he := incl_principal (K := K) t
  have hh := congrArg (fun v : (𝔸f K)ˣ ↦ v ∈ rayIdeleSubgroup K S T) he.symm
  exact (iff_of_eq hh).trans hc

/-- Extension on the principal ray subgroups. -/
def extendUnit : raySUnits realField (π '' S) (π '' T) →* raySUnits K S T :=
  ((Units.map (maximalRealSubfield K).subtype.toMonoidHom).comp
    (raySUnits realField (π '' S) (π '' T)).subtype).codRestrict _ fun x ↦
      (realUnit_mem hS x.val).mpr x.property

include hS hT hfix hsmooth in
/-- Extension identifies the actual ray S-unit groups over the real and CM fields. -/
def raySUnitEquiv : raySUnits realField (π '' S) (π '' T) ≃* raySUnits K S T := by
  refine MulEquiv.ofBijective (extendUnit (T := T) hS) ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext (Units.ext (Subtype.ext (congrArg (fun v : raySUnits K S T ↦ (v.val : K)) he)))
  · intro x
    have hx := raySUnit_fixed hS hT hfix hsmooth x
    have hm := (IsCMField.complexConj_eq_self_iff K (x.val : K)).mp (congrArg Units.val hx)
    let t : realFieldˣ := Units.mk0 ⟨(x.val : K), hm⟩ (fun hz ↦ x.val.ne_zero (congrArg Subtype.val hz))
    have ht : t.map (maximalRealSubfield K).subtype = x.val := Units.ext rfl
    have ht' := (realUnit_mem (T := T) hS t).mp (ht.symm ▸ x.property)
    exact ⟨⟨t, ht'⟩, Subtype.ext ht⟩

/-- A conjugation-fixed prime is the only prime above its real restriction. -/
theorem fixed_place_fibre {w : FinPlace K} (hw : cmConjugation k K • w = w) :
    {u : FinPlace K | π u = π w} = {w} := by
  ext u
  constructor
  · intro hu
    obtain ⟨g, rfl⟩ := FinPlace.exists_gal_comap_eq (show π w = π u from hu.symm)
    induction g using New.Cohomology.gal_maximalReal_induction
    · exact rfl
    · exact (GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul (cmConjugation k K) w).trans
        (inv_smul_eq_iff.mpr hw.symm)
  · rintro rfl
    rfl

/-- Both inertia and ramification are accounted for by the normalized finite absolute value. -/
theorem fixed_finitePlace_apply {w : FinPlace K} (hw : cmConjugation k K • w = w) (x : realField) :
    FinitePlace.equivHeightOneSpectrum.symm w (algebraMap realField K x) =
      FinitePlace.equivHeightOneSpectrum.symm (π w) x ^ 2 := by
  have h := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := realField)
  rw [fixed_place_fibre hw, Set.ncard_singleton, one_mul, Algebra.IsQuadraticExtension.finrank_eq_two] at h
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (π w) w x, h]

/-- The log used by the S-regulator, with the complex-place multiplicity at infinity. -/
def placeLog {L : Type} [Field L] [NumberField L] {U : Set (FinPlace L)} :
    U ⊕ InfinitePlace L → Lˣ → ℝ
  | .inl v, x => Real.log (FinitePlace.equivHeightOneSpectrum.symm v.val (x : L))
  | .inr v, x => (v.mult : ℝ) * Real.log (v (x : L))

/-- Restriction of the whole depleted roster, with its finite and infinite rows. -/
def realRowEquiv : (S ⊕ InfinitePlace K) ≃ ((π '' S) ⊕ InfinitePlace realField) :=
  Equiv.sumCongr (Equiv.ofBijective (fun w : S ↦ (⟨π w.val, w.val, w.property, rfl⟩ : π '' S)) ⟨by
    intro w v he
    have h : v.val ∈ {u : FinPlace K | π u = π w.val} := (congrArg Subtype.val he).symm
    rw [fixed_place_fibre (hfix _ w.property)] at h
    exact Subtype.ext (Set.mem_singleton_iff.mp h).symm, by
    rintro ⟨_, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩⟩) (cmInfinitePlaceEquiv K)

/-- The normalized logarithm doubles on every place and every common unit column. -/
theorem raySUnit_placeLog (i : S ⊕ InfinitePlace K) (x : raySUnits realField (π '' S) (π '' T)) :
    placeLog i (raySUnitEquiv hS hT hfix hsmooth x).val =
      2 * placeLog (realRowEquiv hfix i) x.val := by
  cases i with
  | inl w =>
    change Real.log (FinitePlace.equivHeightOneSpectrum.symm w.val (algebraMap realField K (x.val : realField))) =
      2 * Real.log (FinitePlace.equivHeightOneSpectrum.symm (π w.val) (x.val : realField))
    rw [fixed_finitePlace_apply (hfix _ w.property), Real.log_pow]
    norm_num
  | inr w =>
    let v := cmInfinitePlaceEquiv K w
    have hw := InfinitePlace.mult_isComplex ⟨w, IsTotallyComplex.isComplex w⟩
    have hv := InfinitePlace.mult_isReal ⟨v, IsTotallyReal.isReal v⟩
    change (w.mult : ℝ) * Real.log (v (x.val : realField)) = 2 * ((v.mult : ℝ) * Real.log (v (x.val : realField)))
    rw [hw, hv]
    norm_num

open Matrix in
/-- Delete any one place. On any common system of columns (in particular a basis),
the real and CM signed regulator determinants differ by exactly the indicated power of two. -/
theorem raySUnit_regulator_det [Fintype S] (i₀ : S ⊕ InfinitePlace K)
    (columns : {i : S ⊕ InfinitePlace K // i ≠ i₀} → raySUnits realField (π '' S) (π '' T)) :
    (Matrix.of fun (i j : {i : S ⊕ InfinitePlace K // i ≠ i₀}) ↦
      placeLog i.val (raySUnitEquiv hS hT hfix hsmooth (columns j)).val).det =
    (2 : ℝ) ^ (Fintype.card S + Fintype.card (InfinitePlace K) - 1) *
      (Matrix.of fun (i j : {i : S ⊕ InfinitePlace K // i ≠ i₀}) ↦
        placeLog (realRowEquiv hfix i.val) (columns j).val).det := by
  let rows := {i : S ⊕ InfinitePlace K // i ≠ i₀}
  let A : Matrix rows rows ℝ := Matrix.of fun i j ↦ placeLog (realRowEquiv hfix i.val) (columns j).val
  have hcard : Fintype.card rows = Fintype.card S + Fintype.card (InfinitePlace K) - 1 := by
    simp [rows, Fintype.card_subtype_compl]
  rw [← hcard, ← Matrix.det_smul A (2 : ℝ)]
  congr 1
  ext i j
  exact raySUnit_placeLog hS hT hfix hsmooth i.val (columns j)

section LeadingTerm

variable [NumberField k] (B : Finset (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[k] K) w, w ∈ B → g • w ∈ B)
  (w₀ : InfinitePlace K) (T : Set (FinPlace K))
  (hT : ∀ (g : K ≃ₐ[k] K) w, w ∈ T → g • w ∈ T)
  (hsmooth : ∀ ζ : Kˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits K T → ζ = 1)

local notation "Bfix" => cmFixedPlaces k B
local notation "U" => (↑Bfix : Set (FinPlace K))
local notation "A" => (Finset.univ : Finset (InfinitePlace K))
local notation "i₀" => (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _) : A) : Bfix ⊕ A)
local notation "D" => orbitDecomposition (F := k) Bfix A i₀
local notation "emb" => orbitEmbedding (F := k) Bfix A i₀
local notation "u" => cmFixedResidualCoefficient B hB T hT

omit [NumberField k] in
private theorem fixedRow (w : FinPlace K) (hw : w ∈ U) : cmConjugation k K • w = w :=
  (Finset.mem_filter.1 hw).2

local notation "rows" => {i : U ⊕ InfinitePlace K // i ≠ Sum.inr w₀}
local notation "realRows" => realRowEquiv (fixedRow (k := k) B)
local notation "units" => raySUnitEquiv (cmFixedPlaces_stable B hB) hT (fixedRow (k := k) B) hsmooth

/-- The signed logarithm minor on a system of ray unit columns with aligned rows. -/
def logMinor {L : Type} [Field L] [NumberField L] {V : Set (FinPlace L)} {ι : Type}
    [Fintype ι] [DecidableEq ι] (r : ι → V ⊕ InfinitePlace L) (x : ι → Lˣ) : ℝ :=
  (Matrix.of fun i j ↦ placeLog (r i) (x j)).det

/-- DKSW Lemma 2.13 at a CM subfield: the absolute leading value in the smoothed
class number formula (23) is the integral order of the fixed-place minus cone.
The analytic quotient and a nonzero real regulator minor are the inputs. -/
theorem cm_cone_card_of_smoothed_class_formula
    (hdisj : Disjoint (↑B : Set (FinPlace K)) T) (hfin : T.Finite)
    (z : New.Z2 (galoisClassRep k K))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := k) Bfix A i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (D j)) (emb j))
    (x : rows → raySUnits realField (π '' U) (π '' T)) (value : ℝ)
    (hreg : logMinor (fun i : rows ↦ realRows i.val) (fun j ↦ (x j).val) ≠ 0)
    (hformula : value * ((Nat.card (IdeleRayClassGroup realField (π '' U) (π '' T)) : ℝ) *
        |logMinor (fun i : rows ↦ realRows i.val) (fun j ↦ (x j).val)|) =
      (Nat.card (IdeleRayClassGroup K U T) : ℝ) *
        |logMinor (fun i : rows ↦ i.val) (fun j ↦ (units (x j)).val)|) :
    let M := AssembledModule z D p emb h u
    value = (Nat.card (M ⧸ normImage (cmConjugation k K) M) : ℝ) := by
  intro M
  let R := IdeleRayClassGroup realField (π '' U) (π '' T)
  let C := IdeleRayClassGroup K U T
  let N := M ⧸ normImage (cmConjugation k K) M
  let a := (cmFixedPlaces k B).card + Fintype.card (InfinitePlace K) - 1
  let reg := logMinor (fun i : rows ↦ realRows i.val) (fun j ↦ (x j).val)
  let : Finite R := finite_ideleRayClassGroup (hfin.image π)
  have hR : (Nat.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : Nat.card N * Nat.card R = Nat.card C * 2 ^ a :=
    cm_fixed_cone_class_number B hB w₀ T hT hdisj hfin hsmooth z p h
  have hc' : (Nat.card N : ℝ) * Nat.card R = (Nat.card C : ℝ) * 2 ^ a := by exact_mod_cast hc
  have hd : logMinor (fun i : rows ↦ i.val) (fun j ↦ (units (x j)).val) = 2 ^ a * reg := by
    have he := raySUnit_regulator_det (cmFixedPlaces_stable B hB) hT (fixedRow (k := k) B) hsmooth (Sum.inr w₀) x
    have hn : Fintype.card U = (cmFixedPlaces k B).card :=
      Fintype.card_coe (cmFixedPlaces k B)
    rw [hn] at he
    exact he
  apply mul_right_cancel₀ (mul_ne_zero hR (abs_ne_zero.mpr hreg))
  change value * ((Nat.card R : ℝ) * |reg|) = (Nat.card N : ℝ) * (Nat.card R * |reg|)
  rw [hformula, hd, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ a by positivity),
    ← mul_assoc, ← hc', mul_assoc]

end LeadingTerm

end New.BrumerStark.CMRay
