import Lib.General.Geometry.LineBundles

/-!
# Rational functions and units on an integral scheme

On an integral scheme `X` every section over a nonempty open, and every element of a local ring,
is an element of the function field. This file collects what is needed to build line bundles from
rational functions: a rational function lying in all local rings of an open comes from a section
(`New.RationalUnits.exists_section`), a rational function that is a unit in all local rings of an
open comes from a unit section (`New.RationalUnits.exists_unit`), and, when the local rings are
factorial, a compatible family of local equations on opens extends to a compatible family covering
`X` (`New.RationalUnits.exists_compatible_cover`).

## Main definitions and results

* `New.RationalUnits.localSubring`, `New.RationalUnits.localUnits`: the local ring at `x` and its
  units, inside the function field.
* `New.RationalUnits.unitVal`: the rational function of a unit section.
* `New.RationalUnits.exists_gcd_fraction`: over a factorial domain, finitely many nonzero
  fractions have a greatest common divisor fraction.
* `New.RationalUnits.exists_local_equation`, `New.RationalUnits.exists_compatible_cover`: extension
  of a compatible family of local equations (a Cartier divisor given on part of `X`) to all of `X`.

## Relation to the literature

Known: on a Noetherian integral scheme with factorial local rings every Weil divisor is Cartier, and
the closure of a Cartier divisor on an open is Cartier (Hartshorne, *Algebraic Geometry*, II.6). The
proofs are those of the main development of this project
(`Development.AbelianVarietyTheory.Proofs.AbelianSchemeLawProofs.ExistsLineBundleExtension`),
which uses Mathlib only for this part.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace New.RationalUnits

/-- Restriction of unit sections to a smaller open. -/
def res {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U)ˣ →* Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom

variable {X Y : Scheme.{0}} [IsIntegral X]

theorem genericPoint_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

def localSubring (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

theorem algebraMap_germ {U : X.Opens} {x : X} (hx : x ∈ U) (h : genericPoint X ∈ U)
    (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      X.presheaf.germ U _ h s :=
  haveI : Nonempty U := ⟨⟨x, hx⟩⟩
  Scheme.algebraMap_germ_eq_germToFunctionField X hx s

theorem germ_mem {U : X.Opens} {x : X} (hx : x ∈ U) (h : genericPoint X ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U _ h s ∈ localSubring x :=
  ⟨_, algebraMap_germ hx h s⟩

theorem exists_section_of_mem {x : X} {t : X.functionField} (ht : t ∈ localSubring x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)),
      X.presheaf.germ U _ (genericPoint_mem hx) s = t := by
  obtain ⟨a, rfl⟩ := ht
  obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq a
  exact ⟨U, hx, s, (algebraMap_germ hx _ s).symm⟩

theorem eventually_mem {x : X} {t : X.functionField} (ht : t ∈ localSubring x) :
    ∀ᶠ y in nhds x, t ∈ localSubring y := by
  obtain ⟨U, hx, s, rfl⟩ := exists_section_of_mem ht
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact germ_mem hy _ s

theorem exists_section {U : X.Opens} (h : genericPoint X ∈ U) {t : X.functionField}
    (ht : ∀ x ∈ U, t ∈ localSubring x) : ∃ s : Γ(X, U), X.presheaf.germ U _ h s = t := by
  choose V hV s hs using fun x : U => exists_section_of_mem (ht x.1 x.2)
  have hη : ∀ x : U, genericPoint X ∈ V x ⊓ U := fun x => ⟨genericPoint_mem (hV x), h⟩
  have hs' : ∀ x : U, X.presheaf.germ (V x ⊓ U) _ (hη x)
      (X.presheaf.map (homOfLE (inf_le_left : V x ⊓ U ≤ V x)).op (s x)) = t := fun x =>
    (X.presheaf.germ_res_apply _ _ _ _).trans (hs x)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' (fun x : U => V x ⊓ U) U
    (fun x => homOfLE inf_le_right)
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hV _, hy⟩)
    (fun x => X.presheaf.map (homOfLE (inf_le_left : V x ⊓ U ≤ V x)).op (s x))
    (fun x y => germ_injective_of_isIntegral X (U := (V x ⊓ U) ⊓ (V y ⊓ U)) _ ⟨hη x, hη y⟩
      (((X.presheaf.germ_res_apply _ _ _ _).trans (hs' x)).trans
        ((X.presheaf.germ_res_apply _ _ _ _).trans (hs' y)).symm))
  refine ⟨a, ?_⟩
  rw [← hs' ⟨_, h⟩]
  exact (X.presheaf.germ_res_apply (homOfLE inf_le_right) _ (hη ⟨_, h⟩) a).symm.trans
    (congrArg _ (ha ⟨_, h⟩))

theorem exists_pow_mul_mem {U : X.Opens} (hU : IsAffineOpen U) (a : Γ(X, U))
    (h : genericPoint X ∈ U) (ha : genericPoint X ∈ X.basicOpen a) {t : X.functionField}
    (ht : ∀ y ∈ X.basicOpen a, t ∈ localSubring y) :
    ∃ n : ℕ, ∀ x ∈ U, X.presheaf.germ U _ h a ^ n * t ∈ localSubring x := by
  obtain ⟨s, rfl⟩ := exists_section ha ht
  obtain ⟨n, b, e⟩ := exists_eq_pow_mul_of_isAffineOpen X U hU a s
  refine ⟨n, fun x hx => ?_⟩
  have e' := congrArg (X.presheaf.germ _ _ ha) e
  rw [map_mul, map_pow] at e'
  have r : ∀ c : Γ(X, U), X.presheaf.germ _ _ ha (c |_ X.basicOpen a) =
      X.presheaf.germ U _ h c := fun c => X.presheaf.germ_res_apply _ _ _ _
  rw [r, r] at e'
  rw [← e']
  exact germ_mem hx h b

theorem inv_germ_mem {U : X.Opens} (a : Γ(X, U)) (h : genericPoint X ∈ U) {y : X}
    (hy : y ∈ X.basicOpen a) :
    X.presheaf.germ U _ h a ≠ 0 ∧ (X.presheaf.germ U _ h a)⁻¹ ∈ localSubring y := by
  have hyU := X.basicOpen_le a hy
  obtain ⟨b, hb⟩ := ((X.mem_basicOpen a y hyU).1 hy).exists_right_inv
  have e := congrArg (algebraMap (X.presheaf.stalk y) X.functionField) hb
  rw [map_mul, map_one, algebraMap_germ hyU h] at e
  exact ⟨left_ne_zero_of_mul_eq_one e, b, eq_inv_of_mul_eq_one_right e⟩

theorem exists_gcd_fraction {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*} [Finite ι] (c : ι → K)
    (hc : ∀ k, c k ≠ 0) :
    ∃ h : K, h ≠ 0 ∧ (∀ k, c k / h ∈ (algebraMap R K).range) ∧
      ∀ t : K, Nonempty ι → (∀ k, c k * t ∈ (algebraMap R K).range) →
        h * t ∈ (algebraMap R K).range := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_ne_zero, fun k => h.elim k, fun _ ⟨k⟩ => h.elim k⟩
  | inr hι =>
  obtain ⟨k₀⟩ := hι
  have := Fintype.ofFinite ι
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨⟨d, hd⟩, hdc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) c
  choose e he using hdc
  have hd0 : algebraMap R K d ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hd)
  have he' : ∀ k, algebraMap R K (e k) = algebraMap R K d * c k := fun k => by
    rw [he k, Algebra.smul_def]
  have hg : Finset.univ.gcd e ≠ 0 := fun h => by
    have := he' k₀
    rw [Finset.gcd_eq_zero_iff.1 h k₀ (Finset.mem_univ _), map_zero] at this
    exact mul_ne_zero hd0 (hc k₀) this.symm
  have hg0 : algebraMap R K (Finset.univ.gcd e) ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr hg
  refine ⟨algebraMap R K (Finset.univ.gcd e) / algebraMap R K d, div_ne_zero hg0 hd0,
    fun k => ?_, fun t _ ht => ?_⟩
  · obtain ⟨r, hr⟩ := Finset.gcd_dvd (f := e) (Finset.mem_univ k)
    refine ⟨r, ?_⟩
    have := he' k
    rw [hr, map_mul] at this
    field_simp
    linear_combination this
  · obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) t
    have hq0 : algebraMap R K q ≠ 0 :=
      IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hq)
    have h1 : d * q ∣ Finset.univ.gcd fun k => p * e k := Finset.dvd_gcd fun k _ => by
      obtain ⟨r, hr⟩ := ht k
      refine ⟨r, IsFractionRing.injective R K ?_⟩
      rw [map_mul, map_mul, map_mul, he', hr]
      field_simp
    obtain ⟨r, hr⟩ := h1.trans (Finset.gcd_mul_left' _ _ p).dvd
    refine ⟨r, ?_⟩
    have := congrArg (algebraMap R K) hr
    rw [map_mul, map_mul, map_mul] at this
    field_simp
    linear_combination -this

def localUnits (x : X) : Subgroup X.functionFieldˣ := (localSubring x).toSubmonoid.units

theorem mem_localUnits {x : X} {t : X.functionFieldˣ} :
    t ∈ localUnits x ↔ t.val ∈ localSubring x ∧ t.val⁻¹ ∈ localSubring x := by
  rw [← Units.val_inv_eq_inv_val]
  rfl

def Compatible (T : Set (X.Opens × X.functionFieldˣ)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, ∀ y, y ∈ p.1 → y ∈ q.1 → p.2 / q.2 ∈ localUnits y

theorem exists_local_equation [NoetherianSpace X] {T : Set (X.Opens × X.functionFieldˣ)}
    (hT : Compatible T) (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    ∃ (W : X.Opens) (h : X.functionFieldˣ), x ∈ W ∧
      ∀ p ∈ T, ∀ y, y ∈ W → y ∈ p.1 → h / p.2 ∈ localUnits y := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hη : genericPoint X ∈ U := genericPoint_mem hxU
  let C : Set X := {y | y ∈ U ∧ ∃ p ∈ T, y ∈ p.1}
  have hC : ∀ y : C, ∃ p ∈ T, ∃ a : Γ(X, U), X.basicOpen a ≤ p.1 ∧ y.1 ∈ X.basicOpen a := by
    rintro ⟨y, hy, p, hp, hyp⟩
    obtain ⟨a, ha, hya⟩ := IsAffineOpen.exists_basicOpen_le hU (V := p.1) ⟨y, hyp⟩ hy
    exact ⟨p, hp, a, ha, hya⟩
  choose P hP a ha hya using hC
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact C).elim_finite_subcover
    (fun y : C => (X.basicOpen (a y) : Set X)) (fun y => (X.basicOpen (a y)).isOpen)
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hya _⟩)
  let α : t → X.functionField := fun k => X.presheaf.germ U _ hη (a k)
  let f : t → X.functionField := fun k => (P k).2
  have hα : ∀ k, α k ≠ 0 := fun k => (inv_germ_mem _ hη (hya k)).1
  have hf : ∀ k, f k ≠ 0 := fun k => Units.ne_zero _
  have h1 : ∀ kl : t × t, ∃ n : ℕ, (α kl.1 * α kl.2) ^ n * (f kl.1 / f kl.2) ∈ localSubring x := by
    rintro ⟨k, l⟩
    obtain ⟨n, hn⟩ := exists_pow_mul_mem hU (a k * a l) hη (t := f k / f l)
      (by rw [Scheme.basicOpen_mul]; exact ⟨genericPoint_mem (hya _), genericPoint_mem (hya _)⟩)
      (fun y hy => by
        rw [Scheme.basicOpen_mul] at hy
        have := (mem_localUnits.1 (hT _ (hP k) _ (hP l) y (ha _ hy.1) (ha _ hy.2))).1
        rwa [Units.val_div_eq_div_val] at this)
    refine ⟨n, ?_⟩
    have := hn x hxU
    rwa [map_mul] at this
  choose n hn using h1
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  have h2 : ∀ k l, (α k ^ N * f k) * (α l ^ N / f l) ∈ localSubring x := fun k l => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hN ⟨(k, l), rfl⟩)
    have := mul_mem (pow_mem (mul_mem (germ_mem hxU hη (a k)) (germ_mem hxU hη (a l))) m)
      (hn (k, l))
    convert this using 1
    change _ = (α k * α l) ^ m * _
    rw [hm]
    ring
  obtain ⟨h, h0, h3, h4⟩ := exists_gcd_fraction (R := X.presheaf.stalk x)
    (fun k => α k ^ N * f k) (fun k => mul_ne_zero (pow_ne_zero _ (hα k)) (hf k))
  have h5 : ∀ᶠ y in nhds x, ∀ k, α k ^ N * f k / h ∈ localSubring y ∧
      h * (α k ^ N / f k) ∈ localSubring y :=
    Filter.eventually_all.2 fun k =>
      (eventually_mem (h3 k)).and (eventually_mem (h4 _ ⟨k⟩ fun l => h2 l k))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h5
  refine ⟨⟨W, hWo⟩ ⊓ U, Units.mk0 h h0, ⟨hxW, hxU⟩, fun p hp y hy hyp => ?_⟩
  obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.1 (ht (show y ∈ C from ⟨hy.2, p, hp, hyp⟩))
  have hi : (α ⟨k, hk⟩ ^ N)⁻¹ ∈ localSubring y := by
    rw [← inv_pow]
    exact pow_mem (inv_germ_mem _ hη hyk).2 N
  obtain ⟨h6, h7⟩ := hW y hy.1 ⟨k, hk⟩
  have h8 : Units.mk0 h h0 / (P k).2 ∈ localUnits y := by
    rw [mem_localUnits, Units.val_div_eq_div_val]
    have := pow_ne_zero N (hα ⟨k, hk⟩)
    have := hf ⟨k, hk⟩
    constructor
    · convert mul_mem hi h7 using 1
      change h / f ⟨k, hk⟩ = _
      field_simp
    · convert mul_mem hi h6 using 1
      change (h / f ⟨k, hk⟩)⁻¹ = _
      field_simp
  have := mul_mem h8 (hT _ (hP k) _ hp y (ha _ hyk) hyp)
  rwa [div_mul_div_cancel] at this

theorem exists_compatible_cover [NoetherianSpace X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {T₀ : Set (X.Opens × X.functionFieldˣ)} (h₀ : Compatible T₀) :
    ∃ T, T₀ ⊆ T ∧ Compatible T ∧ ∀ x, ∃ p ∈ T, x ∈ p.1 := by
  obtain ⟨T, h₁, hT⟩ := zorn_subset_nonempty {T : Set (X.Opens × X.functionFieldˣ) | Compatible T}
    (fun c hc hch _ => ⟨⋃₀ c, fun p ⟨s, hs, hp⟩ q ⟨s', hs', hq⟩ => by
      rcases hch.total hs hs' with h | h
      exacts [hc hs' p (h hp) q hq, hc hs p hp q (h hq)], fun s hs => Set.subset_sUnion_of_mem hs⟩)
    T₀ h₀
  refine ⟨T, h₁, hT.prop, fun x => ?_⟩
  have := hX x
  obtain ⟨W, h, hx, hW⟩ := exists_local_equation hT.prop x
  refine ⟨(W, h), hT.2 (y := insert (W, h) T) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _), hx⟩
  rintro p (rfl | hp) q (rfl | hq) y hyp hyq
  · rw [div_self']
    exact one_mem _
  · exact hW q hq y hyp hyq
  · rw [← inv_div]
    exact inv_mem (hW p hp y hyq hyp)
  · exact hT.prop p hp q hq y hyp hyq

open Classical in
def unitVal (U : X.Opens) : Γ(X, U)ˣ →* X.functionFieldˣ :=
  if h : genericPoint X ∈ U then Units.map (X.presheaf.germ U _ h).hom else 1

theorem val_unitVal {U : X.Opens} (h : genericPoint X ∈ U) (a : Γ(X, U)ˣ) :
    (unitVal U a).val = X.presheaf.germ U _ h a.val := by
  rw [unitVal, dite_eq_left h]
  rfl

theorem unitVal_res {U V : X.Opens} (hle : V ≤ U) (h : genericPoint X ∈ V) (a : Γ(X, U)ˣ) :
    unitVal V (res hle a) = unitVal U a := by
  apply Units.ext
  rw [val_unitVal h, val_unitVal (hle h)]
  exact X.presheaf.germ_res_apply (homOfLE hle) _ h a.val

theorem unit_ext {U : X.Opens} {a b : Γ(X, U)ˣ}
    (h : genericPoint X ∈ U → unitVal U a = unitVal U b) : a = b := by
  apply Units.ext
  apply TopCat.Presheaf.section_ext X.sheaf U
  intro x hx
  have hη := genericPoint_mem hx
  have e := congrArg Units.val (h hη)
  rw [val_unitVal hη, val_unitVal hη] at e
  rw [germ_injective_of_isIntegral X _ hη e]

theorem unitVal_mem {U : X.Opens} {y : X} (hy : y ∈ U) (a : Γ(X, U)ˣ) :
    unitVal U a ∈ localUnits y := by
  have hη := genericPoint_mem hy
  rw [mem_localUnits, ← Units.val_inv_eq_inv_val, ← map_inv, val_unitVal hη, val_unitVal hη]
  exact ⟨germ_mem hy _ _, germ_mem hy _ _⟩

theorem exists_unit {U : X.Opens} {t : X.functionFieldˣ} (ht : ∀ y ∈ U, t ∈ localUnits y) :
    ∃ a : Γ(X, U)ˣ, genericPoint X ∈ U → unitVal U a = t := by
  by_cases h : genericPoint X ∈ U
  · obtain ⟨a, ha⟩ := exists_section h fun y hy => (mem_localUnits.1 (ht y hy)).1
    obtain ⟨b, hb⟩ := exists_section h fun y hy => (mem_localUnits.1 (ht y hy)).2
    have hab : a * b = 1 := germ_injective_of_isIntegral X _ h (by
      rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ t.ne_zero])
    exact ⟨Units.mkOfMulEqOne a b hab, fun _ => Units.ext ((val_unitVal h _).trans ha)⟩
  · exact ⟨1, fun h' => (h h').elim⟩

end New.RationalUnits
