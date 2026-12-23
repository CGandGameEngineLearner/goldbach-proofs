import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge.GeoB

/-
Linearization in the zero residue disc, following openai/math
OAI/NumberTheory/BSD/RADCOM/EC/Jet/Linear.lean (Apache-2.0, revision
25d68c071b4859f800ddbe07a3d51f37830104d2), and a nilpotence estimate for
integer combinations of points close to a relation.
-/

namespace Conjectures.Bsd.TubeAux
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B]

section
variable {P Q : E.Proj A} (f : A →+* B) [IsLocalHom f]

theorem map_x' (P : E.Proj A) : (P.map f).x = f P.x :=
  congrArg Raw.x (Proj.toRaw_map_of_local f P)

theorem map_y' (P : E.Proj A) : (P.map f).y = f P.y :=
  congrArg Raw.y (Proj.toRaw_map_of_local f P)

theorem map_z' (P : E.Proj A) : (P.map f).z = f P.z :=
  congrArg Raw.z (Proj.toRaw_map_of_local f P)

theorem map_origin_x (h : P.map f = 0) : f P.x = 1 := by
  rw [← map_x', h]; rfl

theorem map_origin_y (h : P.map f = 0) : f P.y = 1 := by
  rw [← map_y', h]; rfl

theorem map_origin_z (h : P.map f = 0) : f P.z = 0 := by
  rw [← map_z', h]; rfl

noncomputable def wt (P Q : E.Proj A) : A := P.y * Kum.w₁ (E.a : A) E.b P.kum Q.kum

theorem wt_one (hP : P.map f = 0) (hQ : Q.map f = 0) :
    f (wt P Q) = 1 := by
  simp [wt, Kum.w₁, map_origin_x f hP, map_origin_y f hP, map_origin_z f hP,
    map_origin_x f hQ, map_origin_z f hQ]

variable [IsLocalRing A]

theorem z_add_linear [E.Smooth A] (hP : P.map f = 0) (hQ : Q.map f = 0) :
    ∃ u v : A, f u = 1 ∧ f v = 1 ∧ (P+Q).z = P.z * u + Q.z * v := by
  have := E.smooth_map f
  have hsum : (P+Q).map f = 0 := by simp [hP, hQ]
  obtain ⟨a, e⟩ := (Proj.addRel P Q) false
  have ex : f a = 1 := by
    have h := congrArg Kum.x (P.map_col Q f false)
    simpa [e, map_origin_x f hsum, hP, hQ, Proj.factor_eq_one_of_local,
      Proj.col_zero, Proj.kum_zero, Kum.pair] using h
  let d := (P+Q).y * a^2
  have hd : f d = 1 := by simp [d, ex, map_origin_y f hsum]
  have eq : (P+Q).z * d = P.z * wt P Q + Q.z * wt Q P := by
    have h := congrArg Kum.v e.symm
    simp only [Kum.scale_v, Proj.kum_v, Proj.col, colK, Kum.col] at h
    unfold wt d
    rw [← mul_assoc, mul_comm _ (P+Q).y, h,
      mul_comm P.y, mul_comm Q.y, mul_assoc, mul_assoc]
  have hdu : IsUnit d := isUnit_of_map_unit f _ (hd.symm ▸ isUnit_one)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hdu
  have hb' : f b = 1 := by simpa [hd] using congrArg f hb
  refine ⟨wt P Q * b, wt Q P * b, by simp [wt_one f hP hQ, hb'],
    by simp [wt_one f hQ hP, hb'], ?_⟩
  rw [← mul_assoc, ← mul_assoc Q.z, ← add_mul, ← eq, mul_assoc, hb, mul_one]

theorem z_neg_of_map_eq_zero (hP : P.map f = 0) : (-P).z = -P.z := by
  have h := Proj.toRaw_neg_of_nonunit P (fun hu => not_isUnit_zero ((map_origin_z f hP) ▸ hu.map f))
  exact congrArg Raw.z h

variable [E.Smooth A]

theorem z_nsmul_linear (hP : P.map f = 0) (n : ℕ) :
    ∃ u : A, f u = n ∧ (n • P).z = P.z * u := by
  have := E.smooth_map f
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := ih
    have hn : (n • P).map f = 0 := by
      have hz : f (n • P).z = 0 := by rw [h, map_mul, map_origin_z f hP, zero_mul]
      rw [← Proj.z_eq_zero, map_z', hz]
    obtain ⟨v, w, hv, hw, e⟩ := z_add_linear f hn hP
    exact ⟨u*v+w, by simp [hu, hv, hw], by rw [succ_nsmul, e, h, mul_assoc, mul_add]⟩

theorem z_zsmul_linear (hP : P.map f = 0) (n : ℤ) :
    ∃ u : A, f u = n ∧ (n • P).z = P.z * u := by
  cases n with
  | ofNat n => simpa using z_nsmul_linear f hP n
  | negSucc n =>
    have := E.smooth_map f
    obtain ⟨u, hu, h⟩ := z_nsmul_linear f hP (n+1)
    have hn : ((n+1) • P).map f = 0 := by
      have hz : f ((n+1) • P).z = 0 := by
        rw [show ((n+1 : ℕ) : ℕ) = n + 1 from rfl] at h
        rw [h, map_mul, map_origin_z f hP, zero_mul]
      rw [← Proj.z_eq_zero, map_z', hz]
    refine ⟨-u, by simp [hu], ?_⟩
    rw [negSucc_zsmul, z_neg_of_map_eq_zero f hn, h, mul_neg]

end

variable [IsLocalRing A] [E.Smooth A]

theorem zero_iff (P : E.Proj A) :
    P.map (IsLocalRing.residue A) = 0 ↔ IsLocalRing.residue A P.z = 0 := by
  constructor
  · exact map_origin_z _
  · intro h
    rw [← Proj.z_eq_zero, map_z', h]

theorem sum_linear {k : ℕ} (R : Fin k → E.Proj A) (w : Fin k → ℤ)
    (hR : ∀ i, (R i).map (IsLocalRing.residue A) = 0) (s : Finset (Fin k)) :
    (∑ i ∈ s, w i • R i).map (IsLocalRing.residue A) = 0 ∧
      ∃ c : Fin k → A, (∑ i ∈ s, w i • R i).z = ∑ i ∈ s, (R i).z * c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, ⟨0, by simp⟩⟩
  | insert a s ha ih =>
    obtain ⟨h0, c, hc⟩ := ih
    obtain ⟨u, -, hu⟩ := z_zsmul_linear _ (hR a) (w a)
    have hwa : (w a • R a).map (IsLocalRing.residue A) = 0 := by
      rw [zero_iff, hu, map_mul, (zero_iff _).mp (hR a), zero_mul]
    obtain ⟨p, q, -, -, e⟩ := z_add_linear _ hwa h0
    rw [Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · rw [zero_iff, e, map_add, map_mul, map_mul, (zero_iff _).mp hwa,
        (zero_iff _).mp h0, zero_mul, zero_mul, add_zero]
    · refine ⟨fun i => if i = a then u * p else c i * q, ?_⟩
      rw [Finset.sum_insert ha, e, hu, hc, Finset.sum_mul]
      dsimp only
      rw [if_pos rfl]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (fun h : i = a => ha (h ▸ hi))]
        ring

theorem pow_sum_zero {k : ℕ} (y : Fin k → A) (e : Fin k → ℕ) (he : ∀ i, 0 < e i)
    (hy : ∀ i, y i ^ e i = 0) (s : Finset (Fin k)) :
    (∑ i ∈ s, y i) ^ (1 + ∑ i ∈ s, (e i - 1)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    apply Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Commute.all _ _) (hy a) ih
    have := he a
    omega

end Conjectures.Bsd.TubeAux

open Conjectures.Bsd.TubeAux in
theorem Conjectures.Bsd.ClosureC15RelationTube : (∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (A : Type) [CommRing A] [IsLocalRing A] [Conjectures.Bsd.SeedEC.Curve.Smooth E A],
  (∀ P : Conjectures.Bsd.SeedEcTower.Curve.Proj E A,
    P.map (IsLocalRing.residue A) = 0 ↔ IsLocalRing.residue A P.z = 0) ∧
  (∀ P Q : Conjectures.Bsd.SeedEcTower.Curve.Proj E A,
    P.map (IsLocalRing.residue A) = 0 → Q.map (IsLocalRing.residue A) = 0 →
    ∃ u v : A, IsLocalRing.residue A u = 1 ∧ IsLocalRing.residue A v = 1 ∧
      (P + Q).z = P.z * u + Q.z * v) ∧
  (∀ (P : Conjectures.Bsd.SeedEcTower.Curve.Proj E A) (n : ℤ),
    P.map (IsLocalRing.residue A) = 0 →
    ∃ u : A, IsLocalRing.residue A u = (n : IsLocalRing.ResidueField A) ∧
      (n • P).z = P.z * u) ∧
  (∀ (P : Conjectures.Bsd.SeedEcTower.Curve.Proj E A) (n : ℤ),
    P.map (IsLocalRing.residue A) = 0 → IsUnit (n : A) → Associated (n • P).z P.z) ∧
  (∀ (k : ℕ) (P Q : Fin k → Conjectures.Bsd.SeedEcTower.Curve.Proj E A)
    (w : Fin k → ℤ) (e : Fin k → ℕ),
    (∀ i, 0 < e i) → (∀ i, (P i - Q i).z ^ e i = 0) →
    Finset.univ.sum (fun i => w i • Q i) = 0 →
    (Finset.univ.sum (fun i => w i • P i)).z ^
      (1 + Finset.univ.sum (fun i => e i - 1)) = 0)) := by
  intro E A _ _ _
  refine ⟨zero_iff, fun P Q hP hQ => z_add_linear _ hP hQ,
    fun P n hP => z_zsmul_linear _ hP n, ?_, ?_⟩
  · intro P n hP hn
    obtain ⟨u, hu, he⟩ := z_zsmul_linear _ hP n
    have hunit : IsUnit u := isUnit_of_map_unit (IsLocalRing.residue A) u (by
      simpa [hu] using hn.map (IsLocalRing.residue A))
    exact Associated.symm ⟨hunit.unit, he.symm⟩
  · intro k P Q w e he hz hQ
    let R := fun i => P i - Q i
    have hR (i) : (R i).map (IsLocalRing.residue A) = 0 := by
      rw [zero_iff]
      have hnil : IsNilpotent (R i).z := ⟨e i, hz i⟩
      by_contra hne
      exact hnil.not_isUnit
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne)
    have hsum : Finset.univ.sum (fun i => w i • P i) = Finset.univ.sum (fun i => w i • R i) := by
      have : (fun i => w i • P i) = fun i => w i • R i + w i • Q i := by
        funext i
        simp only [R, smul_sub, sub_add_cancel]
      rw [this, Finset.sum_add_distrib, hQ, add_zero]
    obtain ⟨-, c, hc⟩ := sum_linear R w hR Finset.univ
    rw [hsum, hc]
    refine pow_sum_zero (fun i => (R i).z * c i) e he (fun i => ?_) _
    rw [mul_pow, hz i, zero_mul]
