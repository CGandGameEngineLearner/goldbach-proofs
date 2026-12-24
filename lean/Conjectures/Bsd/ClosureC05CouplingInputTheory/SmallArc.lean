import Conjectures.Bsd.ClosureC05CouplingInputTheory.DivLES
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Polynomial.Basic

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/EC/Jet/{SmallArc,Direction}.lean.
Small arc power series ring and Cartier direction tests.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling.SmallArc

open PowerSeries IsLocalRing Conjectures.Bsd.SeedEcTower

variable {A : Type} [CommRing A] [IsLocalRing A]

def ideal (g : A⟦X⟧) : Ideal A := Ideal.span (Set.range fun n => coeff n g)

theorem regular {f g : A⟦X⟧} (hf : map (residue A) f ≠ 0) (hg : (ideal g).FG)
    (e : f * g = 0) : g = 0 := by
  classical
  have hf' : ∃ n, IsUnit (coeff n f) := by
    by_contra! h
    apply hf
    ext n
    rw [coeff_map, map_zero, ← not_ne_iff, residue_ne_zero_iff_isUnit]
    exact h n
  let d := Nat.find hf'
  have hd : IsUnit (coeff d f) := Nat.find_spec hf'
  let I := ideal g
  have hc (n : ℕ) : coeff n g ∈ I := Ideal.subset_span (Set.mem_range_self n)
  suffices I = ⊥ by
    ext n
    rw [map_zero]
    exact (Submodule.eq_bot_iff I).mp this _ (hc n)
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) I hg _
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  let J := maximalIdeal A * I
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  change coeff n g ∈ J
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [← J.unit_mul_mem_iff_mem hd]
    have e := congrArg (coeff (d + n)) e
    rw [coeff_mul, ← Finset.add_sum_erase _ _ (a := (d, n)) (by simp), map_zero, add_eq_zero_iff_eq_neg] at e
    rw [e]
    apply neg_mem
    apply Ideal.sum_mem
    rintro ⟨i, j⟩ h
    simp [Prod.ext_iff] at h
    by_cases hi : i < d
    · have hi' : coeff i f ∈ maximalIdeal A := Nat.find_min hf' hi
      exact Ideal.mul_mem_mul hi' (hc _)
    · exact J.mul_mem_left _ (ih j (by omega))

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

private theorem fg_adj (a : A) : (Algebra.adjoin R ({a} : Set A)).FG := by
  classical
  exact ⟨{a}, by simp⟩

private theorem small_add_mem {f g : A⟦X⟧}
    (hf : ∃ S : Subalgebra R A, S.FG ∧ ∀ n, coeff n f ∈ S)
    (hg : ∃ S : Subalgebra R A, S.FG ∧ ∀ n, coeff n g ∈ S) :
    ∃ S : Subalgebra R A, S.FG ∧ ∀ n, coeff n (f + g) ∈ S := by
  obtain ⟨S, hs, hf⟩ := hf
  obtain ⟨T, ht, hg⟩ := hg
  refine ⟨S ⊔ T, hs.sup ht, fun n => ?_⟩
  rw [map_add]
  exact add_mem ((show S ≤ S ⊔ T from le_sup_left) <| hf n)
    ((show T ≤ S ⊔ T from le_sup_right) <| hg n)

def small : Subalgebra A A⟦X⟧ :=
  { carrier := {f | ∃ S : Subalgebra R A, S.FG ∧ ∀ n, coeff n f ∈ S}
    mul_mem' := by
      rintro f g ⟨S, hs, hf⟩ ⟨T, ht, hg⟩
      refine ⟨S ⊔ T, hs.sup ht, fun n => ?_⟩
      rw [coeff_mul]
      exact sum_mem fun i _ => mul_mem
        ((show S ≤ S ⊔ T from le_sup_left) (hf i.1))
        ((show T ≤ S ⊔ T from le_sup_right) (hg i.2))
    algebraMap_mem' := fun a => by
      refine ⟨Algebra.adjoin R {a}, fg_adj R A a, fun n => ?_⟩
      rw [algebraMap_eq, coeff_C]
      split
      · exact Algebra.subset_adjoin rfl
      · exact zero_mem _
    one_mem' := ⟨⊥, Subalgebra.fg_bot, fun n => by rw [coeff_one]; split <;> simp⟩
    zero_mem' := ⟨⊥, Subalgebra.fg_bot, fun n => by simp⟩, add_mem' := small_add_mem R A }

variable {A}

theorem small_fg [IsNoetherianRing R] (g : small R A) : (ideal g.val).FG := by
  obtain ⟨S, hs, hg⟩ := g.property
  have := S.fg_iff_finiteType.mp hs
  have := Algebra.FiniteType.isNoetherianRing R S
  let c : ℕ → S := fun n => ⟨_, hg n⟩
  let h := Ideal.FG.map (IsNoetherian.noetherian (Ideal.span (Set.range c))) S.val.toRingHom
  rw [Ideal.map_span, ← Set.range_comp] at h
  exact h

theorem small_unit (f : small R A) (hu : IsUnit (constantCoeff f.val)) : IsUnit f := by
  obtain ⟨S, hs, hf⟩ := f.property
  obtain ⟨a, e⟩ := isUnit_iff_exists_inv.mp hu
  let T := Algebra.adjoin R ({a} : Set A)
  let U := S ⊔ T
  have ha : a ∈ U := (show T ≤ U from le_sup_right) (Algebra.subset_adjoin rfl)
  let i := U.val.toRingHom
  let g : PowerSeries U := mk fun n => ⟨_, (show S ≤ U from le_sup_left) (hf n)⟩
  have hg : map i g = f.val := by
    ext n
    rw [coeff_map, coeff_mk]
    rfl
  have hgc : IsUnit (constantCoeff g) := by
    rw [← hg, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff] at e
    exact isUnit_iff_exists_inv.mpr ⟨⟨a, ha⟩, Subtype.ext e⟩
  obtain ⟨h, hh⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mpr hgc)
  have hm : map i h ∈ small R A := by
    refine ⟨U, hs.sup (fg_adj R A a), fun n => ?_⟩
    rw [coeff_map]
    exact (coeff n h).property
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  change f.val * map i h = 1
  rw [← hg, ← map_mul, hh, map_one]

instance [IsLocalRing A] : IsLocalRing (small R A) := by
  apply of_isUnit_or_isUnit_one_sub_self
  intro f
  refine (isUnit_or_isUnit_one_sub_self (constantCoeff f.val)).imp (small_unit R f) ?_
  intro h
  apply small_unit R
  change IsUnit (constantCoeff (1 - f.val))
  rwa [map_sub, map_one]

def smallLift : R⟦X⟧ →+* small R A :=
  (map (algebraMap R A)).codRestrict _ fun f => by
    refine ⟨⊥, Subalgebra.fg_bot, fun n => ?_⟩
    rw [coeff_map]
    exact Subalgebra.algebraMap_mem _ _

variable (A) [IsLocalRing A]

def HasSmallArc (E : Curve) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (c : A →+* S)
      (f : S →+* A⟦X⟧) (P : E.Proj S),
    f.comp c = C ∧ IsLocalHom f ∧ P.map f = E.arc A ∧
    ∀ s, map (residue A) (f s) ≠ 0 → IsRegular s

include R in
theorem hasSmallArc_of [IsNoetherianRing R] [IsLocalRing R] (E : Curve) : HasSmallArc A E := by
  let f := (small R A).val.toRingHom
  let c := algebraMap A (small R A)
  refine ⟨small R A, inferInstance, inferInstance, c, f,
    (E.arc R).map (smallLift R), algebraMap_eq, ?_, ?_, ?_⟩
  · exact ⟨fun x hu => small_unit R x (hu.map constantCoeff)⟩
  · rw [Curve.Proj.map_map]
    exact E.map_map_arc (algebraMap R A)
  · intro s hs
    have h (g : small R A) (e : s * g = 0) : g = 0 :=
      Subtype.ext (regular hs (small_fg R g) (congrArg Subtype.val e))
    exact isRegular_iff_eq_zero_of_mul.mpr ⟨h, fun x e => h x ((mul_comm _ _).trans e)⟩

theorem exists_small_arc (E : Curve) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (c : A →+* S)
      (f : S →+* A⟦X⟧) (P : E.Proj S),
    f.comp c = C ∧ IsLocalHom f ∧ P.map f = E.arc A ∧
    ∀ s, map (residue A) (f s) ≠ 0 → IsRegular s := by
  let g := Int.castRingHom A
  let I := (maximalIdeal A).comap g
  have h (x : I.primeCompl) : IsUnit (g x) :=
    notMem_maximalIdeal.mp x.property
  let i : Localization.AtPrime I →+* A := IsLocalization.lift h
  let := i.toAlgebra
  exact hasSmallArc_of (Localization.AtPrime I) A E

end Conjectures.Bsd.C05Coupling.SmallArc

namespace Conjectures.Bsd.C05Coupling.Kernel

open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space

variable {A : Type} [CommRing A] {E : Curve} [E.Smooth A] {X : Space A} [Space.Group (X := X)]
variable {R S : LR A}

def Clean (c : R →ₐ[A] S) (T : E.X A S) : Prop :=
  ∀ (P : E.Proj R) (n : ℤ), IsUnit (n : R) →
    IsRegular (P.map c.toRingHom + n • T).z

section
open PowerSeries IsLocalRing

private theorem not_constant {B : Type} [CommRing B] [IsLocalRing B]
    {E : Curve} [E.Smooth B]
    (P : E.Proj B) (n : ℤ) (hn : IsUnit (n : B)) :
    P.map C + n • E.arc B ≠ 0 := by
  intro h
  have h0 := congrArg (fun Q : E.Proj B⟦X⟧ => Q.map constantCoeff) h
  have : P = 0 := by
    simpa [Curve.Proj.map_map] using h0
  rw [this, Curve.Proj.map_zero, zero_add] at h
  have hz := E.coeff_one_arc_zsmul B n
  rw [h, Curve.Proj.z_zero, map_zero] at hz
  exact hn.ne_zero hz.symm

private theorem clean_small
    {B D : Type} [CommRing B] [CommRing D] [IsLocalRing B] [IsLocalRing D]
    (E : Curve) [E.Smooth B] [E.Smooth D]
    {c : B →+* D} {i : D →+* B⟦X⟧} {T : E.Proj D}
    (hc : i.comp c = C) (hT : T.map i = E.arc B)
    (hr : ∀ s : D, PowerSeries.map (residue B) (i s) ≠ 0 → IsRegular s)
    (P : E.Proj B) (n : ℤ) (hn : IsUnit (n : B)) :
    IsRegular (P.map c + n • T).z := by
  have := E.smooth_map (residue B)
  apply hr
  rw [← RingHom.comp_apply, Curve.Proj.map_z]
  refine mul_ne_zero ?_ (Units.ne_zero _)
  have e : (PowerSeries.map (residue B)).comp C = C.comp (residue B) :=
    RingHom.ext fun x => PowerSeries.map_C (residue B) x
  rw [Ne, Curve.Proj.z_eq_zero, ← Curve.Proj.map_map,
    Curve.Proj.map_add, Curve.Proj.map_zsmul, Curve.Proj.map_map, hc, hT,
    Curve.Proj.map_add, Curve.Proj.map_zsmul, Curve.Proj.map_map, e, ← Curve.Proj.map_map,
    Curve.map_map_arc]
  exact not_constant _ _ (by simpa using hn.map (residue B))

private theorem exists_clean (E : Curve) [E.Smooth A] (R : LR A) :
    ∃ (S : LR A) (c : R →ₐ[A] S) (f : S →ₐ[A] R) (T : E.X A S),
      f.comp c = .id _ _ ∧ IsLocalHom f ∧ (E.X A).mapOne f T = 0 ∧ Clean c T := by
  obtain ⟨D, _, _, c, i, T, hc, hi, hT, hr⟩ := SmallArc.exists_small_arc R E
  let := (c.comp (algebraMap A R)).toAlgebra
  have he (x) : constantCoeff (i (c x)) = x := by
    rw [← RingHom.comp_apply i c, hc, constantCoeff_C]
  let f : D →ₐ[A] R := ⟨constantCoeff.comp i, fun _ => he _⟩
  refine ⟨.of A D, ⟨c, fun _ => rfl⟩, f, T, AlgHom.ext he, ?_, ?_, ?_⟩
  · exact ⟨fun x hx => isUnit_of_map_unit i x (isUnit_iff_constantCoeff.mpr hx)⟩
  · change T.map (constantCoeff.comp i) = 0
    rw [← Curve.Proj.map_map, hT, Curve.map_constantCoeff_arc]
  · have := E.smooth_map c
    exact clean_small E hc hT hr

end

def Held (d : E.X A ⟶ X) (u : X.Fn) : Prop :=
  ∀ ⦃R S : LR A⦄ (c : R →ₐ[A] S) (T : E.X A S) (x : X R),
    Associated (u (X.mapOne c x + d T)) (c (u x))

def Moved (d : E.X A ⟶ X) (u : X.Fn) : Prop :=
  ∀ ⦃R S : LR A⦄ (c : R →ₐ[A] S) (T : E.X A S), Clean c T →
    ∀ x : X R, IsRegular (u (X.mapOne c x + d T))

theorem CanCut.direction {I : Type} {u : I → X.Fn} {t : Finset I} {i : I}
    {d : E.X A ⟶ X} (hd : d.Additive) (hi : Moved d (u i))
    (ht : ∀ j ∈ t, Held d (u j)) :
    CanCut u t i := by
  intro R x hx
  obtain ⟨S, c, f, T, e, hf, h0, hT⟩ := exists_clean E R
  refine ⟨S, X.mapOne c x + d T, f, hf, ?_, ?_, hi c T hT x⟩
  · rw [mapOne_add, ← Hom.natural_one, h0, hd.map_zero, add_zero,
      ← mapOne_comp, e, mapOne_id]
  · intro j hj
    exact (ht j hj c T x).eq_zero_iff.mpr (by rw [hx j hj, map_zero])

variable {d : E.X A ⟶ X} {u v : X.Fn}

namespace Held

omit [E.Smooth A] in
theorem pow (h : Held d u) (n : ℕ) : Held d (u ^ n) := by
  intro R S c T x
  rw [Fn.pow_apply, Fn.pow_apply, map_pow]
  exact (h c T x).pow_pow

omit [E.Smooth A] in
theorem of_associated (e : Associated u v) (h : Held d v) : Held d u :=
  fun _ _ c T x =>
    (e.map (Fn.eval _)).trans <| (h c T x).trans ((e.symm.map (Fn.eval x)).map c)

omit [E.Smooth A] in
theorem comap {Y : Space A} [Space.Group (X := Y)] {v : X ⟶ Y}
    (hv : v.Additive) (h : d ≫ v = 0) {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects) :
    Held d (v.comap s) := by
  intro R S c T x
  rw [Hom.comap_apply, Hom.comap_apply, hv.map_add, ← Space.comp_apply, h,
    Hom.zero_apply, add_zero, Hom.natural_one]
  rw [L.map_sect_one hs]
  exact .symm ⟨_, mul_comm _ _⟩

end Held

namespace Moved

theorem of_associated (e : Associated u v) (h : Moved d v) : Moved d u := by
  intro R S c T hT x
  obtain ⟨k, hk⟩ := e.symm.map (Fn.eval (X.mapOne c x + d T))
  simp only [Fn.eval_apply] at hk
  rw [← hk]
  exact (h c T hT x).mul k.isUnit.isRegular

theorem pow (h : Moved d u) (n : ℕ) : Moved d (u ^ n) :=
  fun _ _ c T hT x => (h c T hT x).pow n

theorem zAt [IsLocalRing A] {v : X ⟶ E.X A} (hv : v.Additive)
    {n : ℤ} (h : d ≫ v = n • 𝟙 _) (hn : IsUnit (n : A)) (P : E.Proj A) :
    Moved d (v.comap (E.zAt P)) := by
  intro R S c T hT x
  have := hT (v x - P.map (algebraMap A R)) n
    (by simpa using hn.map (algebraMap A R))
  rw [Curve.Proj.map_sub, Curve.Proj.map_map,
    show c.toRingHom.comp (algebraMap A R) = _ from c.comp_algebraMap] at this
  rw [Hom.comap_apply, Curve.zAt_apply, hv.map_add, ← Space.comp_apply, h, Hom.zsmul_apply,
    Space.id_apply, Hom.natural_one]
  simpa only [sub_add_eq_add_sub, Curve.mapOne_X] using this

theorem zAt_id [IsLocalRing A] {v : X ⟶ E.X A} (hv : v.Additive)
    (h : d ≫ v = 𝟙 _) (P : E.Proj A) :
    Moved d (v.comap (E.zAt P)) :=
  zAt hv (n := 1) (by simpa) (by simp) P

end Moved

end Conjectures.Bsd.C05Coupling.Kernel
