import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel_Galois

noncomputable section

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open Conjectures.CenterManuscripts.PlaneCandidateTables
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

section SegreAlgebra

lemma map_addLaw1 {L R S : Type*} [CommRing L] [CommRing R] [CommRing S]
    [Algebra ℚ L] [Algebra ℚ R] [Algebra ℚ S] [Algebra L R] [Algebra L S]
    [IsScalarTower ℚ L R] [IsScalarTower ℚ L S]
    (f : R →ₐ[L] S) (A B : ℚ) (P Q : Fin 3 → R) (j : Fin 3) :
    f (AddLaw1 A B P Q j) = AddLaw1 A B (fun i => f (P i)) (fun i => f (Q i)) j := by
  have hf : ∀ r : ℚ, f (algebraMap ℚ R r) = algebraMap ℚ S r := fun r => by
    rw [IsScalarTower.algebraMap_apply ℚ L R r, IsScalarTower.algebraMap_apply ℚ L S r,
      AlgHom.commutes]
  fin_cases j <;>
    simp only [AddLaw1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      map_add, map_sub, map_mul, map_pow, map_ofNat, hf]

lemma map_addLaw2 {L R S : Type*} [CommRing L] [CommRing R] [CommRing S]
    [Algebra ℚ L] [Algebra ℚ R] [Algebra ℚ S] [Algebra L R] [Algebra L S]
    [IsScalarTower ℚ L R] [IsScalarTower ℚ L S]
    (f : R →ₐ[L] S) (A B : ℚ) (P Q : Fin 3 → R) (j : Fin 3) :
    f (AddLaw2 A B P Q j) = AddLaw2 A B (fun i => f (P i)) (fun i => f (Q i)) j := by
  have hf : ∀ r : ℚ, f (algebraMap ℚ R r) = algebraMap ℚ S r := fun r => by
    rw [IsScalarTower.algebraMap_apply ℚ L R r, IsScalarTower.algebraMap_apply ℚ L S r,
      AlgHom.commutes]
  fin_cases j <;>
    simp only [AddLaw2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hf]

private lemma isHomog_ofNat {σ : Type*} {L : Type*} [CommRing L] (n : ℕ) :
    ((n : MvPolynomial σ L)).IsHomogeneous 0 := by
  simpa only [← MvPolynomial.C_eq_natCast] using MvPolynomial.isHomogeneous_C σ (n : L)

private lemma isHomog_algMap {σ : Type*} {L : Type*} [CommRing L] [Algebra ℚ L] (r : ℚ) :
    (algebraMap ℚ (MvPolynomial σ L) r).IsHomogeneous 0 := by
  have h : algebraMap ℚ (MvPolynomial σ L) r = MvPolynomial.C (algebraMap ℚ L r) := rfl
  rw [h]
  exact MvPolynomial.isHomogeneous_C σ (algebraMap ℚ L r)

private lemma isHomog_mul_left {σ : Type*} {L : Type*} [CommRing L] {p q : MvPolynomial σ L}
    {d : ℕ} (hp : p.IsHomogeneous 0) (hq : q.IsHomogeneous d) : (p * q).IsHomogeneous d := by
  simpa using hp.mul hq

private lemma isHomog_pow {σ : Type*} {L : Type*} [CommRing L] {p : MvPolynomial σ L}
    {d : ℕ} (hp : p.IsHomogeneous d) (k : ℕ) : (p ^ k).IsHomogeneous (d * k) :=
  hp.pow k

lemma addLaw1_isHomogeneous {σ : Type*} {L : Type*} [CommRing L] [Algebra ℚ L]
    (A B : ℚ) {d₁ d₂ : ℕ} {P Q : Fin 3 → MvPolynomial σ L}
    (hP : ∀ j, (P j).IsHomogeneous d₁) (hQ : ∀ j, (Q j).IsHomogeneous d₂) (j : Fin 3) :
    (AddLaw1 A B P Q j).IsHomogeneous (2 * d₁ + 2 * d₂) := by
  have ha : (algebraMap ℚ (MvPolynomial σ L) A).IsHomogeneous 0 := isHomog_algMap A
  have ha2 : ((algebraMap ℚ (MvPolynomial σ L) A) ^ 2).IsHomogeneous 0 := by
    have h0 : 0 * 2 = 0 := rfl
    exact h0 ▸ isHomog_pow ha 2
  have hb : (algebraMap ℚ (MvPolynomial σ L) B).IsHomogeneous 0 := isHomog_algMap B
  have h3 : (3 : MvPolynomial σ L).IsHomogeneous 0 := isHomog_ofNat 3
  have hdd : d₁ + d₂ = d₂ + d₁ := Nat.add_comm d₁ d₂
  have ht1 : (P 0 * Q 1 + Q 0 * P 1).IsHomogeneous (d₁ + d₂) :=
    ((hP 0).mul (hQ 1)).add (hdd ▸ ((hQ 0).mul (hP 1)))
  have ht2 : (P 1 * Q 2 + Q 1 * P 2).IsHomogeneous (d₁ + d₂) :=
    ((hP 1).mul (hQ 2)).add (hdd ▸ ((hQ 1).mul (hP 2)))
  have ht3 : (P 0 * Q 2 + Q 0 * P 2).IsHomogeneous (d₁ + d₂) :=
    ((hP 0).mul (hQ 2)).add (hdd ▸ ((hQ 0).mul (hP 2)))
  have hu1 : (P 1 * Q 1).IsHomogeneous (d₁ + d₂) := (hP 1).mul (hQ 1)
  have hu2 : (P 0 * Q 0).IsHomogeneous (d₁ + d₂) := (hP 0).mul (hQ 0)
  have hu3 : (P 2 * Q 2).IsHomogeneous (d₁ + d₂) := (hP 2).mul (hQ 2)
  have hv1 : (P 1 * Q 1 - algebraMap ℚ _ A * (P 0 * Q 2 + Q 0 * P 2) -
      3 * algebraMap ℚ _ B * (P 2 * Q 2)).IsHomogeneous (d₁ + d₂) :=
    (hu1.sub (isHomog_mul_left ha ht3)).sub (isHomog_mul_left (isHomog_mul_left h3 hb) hu3)
  have hv2 : (P 1 * Q 1 + algebraMap ℚ _ A * (P 0 * Q 2 + Q 0 * P 2) +
      3 * algebraMap ℚ _ B * (P 2 * Q 2)).IsHomogeneous (d₁ + d₂) :=
    (hu1.add (isHomog_mul_left ha ht3)).add (isHomog_mul_left (isHomog_mul_left h3 hb) hu3)
  have hv3 : (algebraMap ℚ _ A * (P 0 * Q 0) + 3 * algebraMap ℚ _ B * (P 0 * Q 2 + Q 0 * P 2) -
      algebraMap ℚ _ A ^ 2 * (P 2 * Q 2)).IsHomogeneous (d₁ + d₂) :=
    ((isHomog_mul_left ha hu2).add (isHomog_mul_left (isHomog_mul_left h3 hb) ht3)).sub
      (isHomog_mul_left ha2 hu3)
  have hv4 : (3 * (P 0 * Q 0) + algebraMap ℚ _ A * (P 2 * Q 2)).IsHomogeneous (d₁ + d₂) :=
    (isHomog_mul_left h3 hu2).add (isHomog_mul_left ha hu3)
  have hsum : (d₁ + d₂) + (d₁ + d₂) = 2 * d₁ + 2 * d₂ := by omega
  fin_cases j
  · dsimp only [AddLaw1, Fin.zero_eta, Matrix.cons_val_zero]
    rw [← hsum]
    exact (ht1.mul hv1).sub (ht2.mul hv3)
  · dsimp only [AddLaw1, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hsum]
    exact (hv4.mul hv3).add (hv2.mul hv1)
  · dsimp only [AddLaw1, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← hsum]
    exact (ht2.mul hv2).add (ht1.mul hv4)

lemma addLaw2_isHomogeneous {σ : Type*} {L : Type*} [CommRing L] [Algebra ℚ L]
    (A B : ℚ) {d₁ d₂ : ℕ} {P Q : Fin 3 → MvPolynomial σ L}
    (hP : ∀ j, (P j).IsHomogeneous d₁) (hQ : ∀ j, (Q j).IsHomogeneous d₂) (j : Fin 3) :
    (AddLaw2 A B P Q j).IsHomogeneous (2 * d₁ + 2 * d₂) := by
  have ha : (algebraMap ℚ (MvPolynomial σ L) A).IsHomogeneous 0 := isHomog_algMap A
  have hb : (algebraMap ℚ (MvPolynomial σ L) B).IsHomogeneous 0 := isHomog_algMap B
  have h2 : (2 : MvPolynomial σ L).IsHomogeneous 0 := isHomog_ofNat 2
  have h3 : (3 : MvPolynomial σ L).IsHomogeneous 0 := isHomog_ofNat 3
  have hdd : d₁ + d₂ = d₂ + d₁ := Nat.add_comm d₁ d₂
  have hsum : (d₁ + d₂) + (d₁ + d₂) = 2 * d₁ + 2 * d₂ := by omega
  have h21 : d₁ * 2 + d₂ * 2 = 2 * d₁ + 2 * d₂ := by omega
  have h22 : d₂ * 2 + d₁ * 2 = 2 * d₁ + 2 * d₂ := by omega
  have hu1 : (P 1 * Q 1).IsHomogeneous (d₁ + d₂) := (hP 1).mul (hQ 1)
  have hu2 : (P 0 * Q 0).IsHomogeneous (d₁ + d₂) := (hP 0).mul (hQ 0)
  have hu3 : (P 2 * Q 2).IsHomogeneous (d₁ + d₂) := (hP 2).mul (hQ 2)
  have hdX : (P 0 * Q 2 - Q 0 * P 2).IsHomogeneous (d₁ + d₂) :=
    ((hP 0).mul (hQ 2)).sub (hdd ▸ ((hQ 0).mul (hP 2)))
  have hdY : (P 1 * Q 2 - Q 1 * P 2).IsHomogeneous (d₁ + d₂) :=
    ((hP 1).mul (hQ 2)).sub (hdd ▸ ((hQ 1).mul (hP 2)))
  have hdXY : (P 0 * Q 1 - Q 0 * P 1).IsHomogeneous (d₁ + d₂) :=
    ((hP 0).mul (hQ 1)).sub (hdd ▸ ((hQ 0).mul (hP 1)))
  fin_cases j
  · dsimp only [AddLaw2, Fin.zero_eta, Matrix.cons_val_zero]
    have t1 : (algebraMap ℚ _ A * (P 0 ^ 2 * Q 2 ^ 2 - Q 0 ^ 2 * P 2 ^ 2)).IsHomogeneous (2 * d₁ + 2 * d₂) :=
      isHomog_mul_left ha
        ((h21 ▸ ((isHomog_pow (hP 0) 2).mul (isHomog_pow (hQ 2) 2))).sub
          (h22 ▸ ((isHomog_pow (hQ 0) 2).mul (isHomog_pow (hP 2) 2))))
    have t2 : (3 * algebraMap ℚ _ B * (P 2 * Q 2) * (P 0 * Q 2 - Q 0 * P 2)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left (isHomog_mul_left h3 hb) hu3).mul hdX
    have t3 : (2 * (P 1 * Q 1) * (P 0 * Q 2 - Q 0 * P 2)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left h2 hu1).mul hdX
    have t4a : (P 0 * Q 1 ^ 2 * P 2).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      have : d₁ + d₂ * 2 + d₁ = 2 * d₁ + 2 * d₂ := by omega
      rw [← this]
      exact ((hP 0).mul (isHomog_pow (hQ 1) 2)).mul (hP 2)
    have t4b : (Q 0 * P 1 ^ 2 * Q 2).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      have : d₂ + d₁ * 2 + d₂ = 2 * d₁ + 2 * d₂ := by omega
      rw [← this]
      exact ((hQ 0).mul (isHomog_pow (hP 1) 2)).mul (hQ 2)
    exact ((t1.add t2).sub t3).sub (t4a.sub t4b)
  · dsimp only [AddLaw2, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
    have t1a : (P 0 * P 1 * Q 2 ^ 2).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      have : d₁ + d₁ + d₂ * 2 = 2 * d₁ + 2 * d₂ := by omega
      rw [← this]
      exact ((hP 0).mul (hP 1)).mul (isHomog_pow (hQ 2) 2)
    have t1b : (Q 0 * Q 1 * P 2 ^ 2).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      have : d₂ + d₂ + d₁ * 2 = 2 * d₁ + 2 * d₂ := by omega
      rw [← this]
      exact ((hQ 0).mul (hQ 1)).mul (isHomog_pow (hP 2) 2)
    have t1 : (-algebraMap ℚ _ A * (P 0 * P 1 * Q 2 ^ 2 - Q 0 * Q 1 * P 2 ^ 2)).IsHomogeneous (2 * d₁ + 2 * d₂) :=
      isHomog_mul_left ha.neg (t1a.sub t1b)
    have t2 : (2 * algebraMap ℚ _ A * (P 2 * Q 2) * (P 0 * Q 1 - Q 0 * P 1)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left (isHomog_mul_left h2 ha) hu3).mul hdXY
    have t3 : (3 * algebraMap ℚ _ B * (P 2 * Q 2) * (P 1 * Q 2 - Q 1 * P 2)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left (isHomog_mul_left h3 hb) hu3).mul hdY
    have t4 : (3 * (P 0 * Q 0) * (P 0 * Q 1 - Q 0 * P 1)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left h3 hu2).mul hdXY
    have t5 : ((P 1 * Q 1) * (P 1 * Q 2 - Q 1 * P 2)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact hu1.mul hdY
    exact (((t1.add t2).sub t3).add t4).add t5
  · dsimp only [AddLaw2, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have t1 : (-algebraMap ℚ _ A * (P 2 * Q 2) * (P 0 * Q 2 - Q 0 * P 2)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left ha.neg hu3).mul hdX
    have t2 : (3 * (P 0 * Q 0) * (P 0 * Q 2 - Q 0 * P 2)).IsHomogeneous (2 * d₁ + 2 * d₂) := by
      rw [← hsum]
      exact (isHomog_mul_left h3 hu2).mul hdX
    have t3 : (P 1 ^ 2 * Q 2 ^ 2 - Q 1 ^ 2 * P 2 ^ 2).IsHomogeneous (2 * d₁ + 2 * d₂) :=
      (h21 ▸ ((isHomog_pow (hP 1) 2).mul (isHomog_pow (hQ 2) 2))).sub
        (h22 ▸ ((isHomog_pow (hQ 1) 2).mul (isHomog_pow (hP 2) 2)))
    exact (t1.sub t2).add t3

lemma sameProj3_imp_exists_smul {F : Type*} [Field F] {U V : Fin 3 → F}
    (hV : V 0 ≠ 0 ∨ V 1 ≠ 0 ∨ V 2 ≠ 0) (h : SameProj3 U V) :
    ∃ l : F, U = l • V := by
  by_cases hU : U 0 ≠ 0 ∨ U 1 ≠ 0 ∨ U 2 ≠ 0
  · obtain ⟨c, hc, hVc⟩ := exists_smul_of_sameProj3 hU hV h
    refine ⟨c⁻¹, ?_⟩
    rw [hVc, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · push Not at hU
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp [hU]

lemma addLaw_toProjE_K {A B : ℚ} [DecidableEq K] (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [(shortEF K A B).IsElliptic] (p₁ p₂ : (shortEF K A B).toAffine.Point) :
    ∃ l₁ l₂ : K, (l₁ ≠ 0 ∨ l₂ ≠ 0) ∧
      AddLaw1 A B (toProjE p₁) (toProjE p₂) = l₁ • toProjE (p₁ + p₂) ∧
      AddLaw2 A B (toProjE p₁) (toProjE p₂) = l₂ • toProjE (p₁ + p₂) := by
  have heq : ofProjE (F := K) (toProjE p₁) (onE_toProjE p₁) +
      ofProjE (F := K) (toProjE p₂) (onE_toProjE p₂) =
      ofProjE (F := K) (toProjE (p₁ + p₂)) (onE_toProjE (p₁ + p₂)) := by
    rw [ofProjE_toProjE, ofProjE_toProjE, ofProjE_toProjE]
  obtain ⟨hs1, hs2⟩ := (addLaw_complete hdisc (onE_toProjE p₁) (onE_toProjE p₂)
    (onE_toProjE (p₁ + p₂))).mpr heq
  obtain ⟨l₁, hl₁⟩ := sameProj3_imp_exists_smul (onE_toProjE (p₁ + p₂)).1 hs1
  obtain ⟨l₂, hl₂⟩ := sameProj3_imp_exists_smul (onE_toProjE (p₁ + p₂)).1 hs2
  refine ⟨l₁, l₂, ?_, hl₁, hl₂⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h10, h20⟩
  rw [h10, zero_smul] at hl₁
  rw [h20, zero_smul] at hl₂
  have hall : ∀ r : (shortEF K A B).toAffine.Point, p₁ + p₂ = r := by
    intro r
    have hsp : SameProj3 (AddLaw1 A B (toProjE p₁) (toProjE p₂)) (toProjE r) ∧
        SameProj3 (AddLaw2 A B (toProjE p₁) (toProjE p₂)) (toProjE r) := by
      rw [hl₁, hl₂]
      exact ⟨⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩⟩
    have h := (addLaw_complete hdisc (onE_toProjE p₁) (onE_toProjE p₂) (onE_toProjE r)).mp hsp
    rwa [ofProjE_toProjE, ofProjE_toProjE, ofProjE_toProjE] at h
  have hdeg : (X ^ 2 - C (algebraMap ℚ K B) : K[X]).degree ≠ 0 := by
    have hd : (X ^ 2 - C (algebraMap ℚ K B) : K[X]).natDegree = 2 := by
      rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, natDegree_X_pow]
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hd; omega), hd]
    decide
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root _ hdeg
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy₀
  have hns : (shortEF K A B).toAffine.Nonsingular 0 y₀ :=
    (shortEF_nonsingular_iff A B 0 y₀).mpr (by simpa using hy₀)
  have h0 := hall 0
  have h1 := hall (.some 0 y₀ hns)
  exact Point.some_ne_zero hns (h1.symm.trans h0)

def foldAddRec {R : Type*} [CommRing R] [Algebra ℚ R] (A B : ℚ) :
    List (Bool × (Fin 3 → R)) → (Fin 3 → R) → (Fin 3 → R)
  | [], acc => acc
  | (flag, w) :: rest, acc =>
    let nxt := if flag then AddLaw2 A B acc w else AddLaw1 A B acc w
    foldAddRec A B rest nxt

lemma map_foldAddRec {L R S : Type*} [CommRing L] [CommRing R] [CommRing S]
    [Algebra ℚ L] [Algebra ℚ R] [Algebra ℚ S] [Algebra L R] [Algebra L S]
    [IsScalarTower ℚ L R] [IsScalarTower ℚ L S]
    (f : R →ₐ[L] S) (A B : ℚ) (xs : List (Bool × (Fin 3 → R))) (acc : Fin 3 → R) :
    (fun j => f (foldAddRec A B xs acc j)) =
      foldAddRec A B (xs.map fun p => (p.1, fun j => f (p.2 j))) (fun j => f (acc j)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨flag, w⟩
    simp only [foldAddRec, List.map_cons]
    have hstep : (fun j => f ((if flag then AddLaw2 A B acc w else AddLaw1 A B acc w) j)) =
        if flag then AddLaw2 A B (fun j => f (acc j)) (fun j => f (w j))
        else AddLaw1 A B (fun j => f (acc j)) (fun j => f (w j)) := by
      cases flag <;> funext j <;> simp [map_addLaw1, map_addLaw2]
    rw [ih, hstep]

lemma foldAddRec_scalar_K {A B : ℚ} [DecidableEq K] (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [(shortEF K A B).IsElliptic]
    (xs : List (Bool × ((shortEF K A B).toAffine.Point × K)))
    (Q₀ : (shortEF K A B).toAffine.Point) (c₀ : K) :
    ∃ lam : K,
      foldAddRec A B (xs.map fun p => (p.1, p.2.2 • toProjE p.2.1)) (c₀ • toProjE Q₀) =
        lam • toProjE (Q₀ + (xs.map fun p => p.2.1).sum) := by
  induction xs generalizing Q₀ c₀ with
  | nil => exact ⟨c₀, by simp [foldAddRec]⟩
  | cons x rest ih =>
    rcases x with ⟨flag, Q₁, c₁⟩
    simp only [List.map_cons, foldAddRec, List.sum_cons]
    obtain ⟨l₁, l₂, _, hL1, hL2⟩ := addLaw_toProjE_K hdisc Q₀ Q₁
    have hstep : (if flag then AddLaw2 A B (c₀ • toProjE Q₀) (c₁ • toProjE Q₁)
        else AddLaw1 A B (c₀ • toProjE Q₀) (c₁ • toProjE Q₁)) =
        (c₀ ^ 2 * c₁ ^ 2 * (if flag then l₂ else l₁)) • toProjE (Q₀ + Q₁) := by
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, addLaw1_smul, hL1, smul_smul]
      · simp only [↓reduceIte, addLaw2_smul, hL2, smul_smul]
    rw [hstep]
    obtain ⟨lam, hlam⟩ := ih (Q₀ + Q₁) (c₀ ^ 2 * c₁ ^ 2 * (if flag then l₂ else l₁))
    refine ⟨lam, ?_⟩
    simpa only [add_assoc] using hlam

lemma foldAddRec_exists_ne_zero_K {A B : ℚ} [DecidableEq K] (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [(shortEF K A B).IsElliptic]
    (ps : List ((shortEF K A B).toAffine.Point × K)) (hps : ∀ p ∈ ps, p.2 ≠ 0)
    (Q₀ : (shortEF K A B).toAffine.Point) {c₀ : K} (hc₀ : c₀ ≠ 0) :
    ∃ (flags : Fin ps.length → Bool) (lam : K), lam ≠ 0 ∧
      foldAddRec A B
        (List.ofFn fun i : Fin ps.length => (flags i, (ps[i.1]).2 • toProjE (ps[i.1]).1))
        (c₀ • toProjE Q₀) =
        lam • toProjE (Q₀ + (ps.map Prod.fst).sum) := by
  induction ps generalizing Q₀ c₀ with
  | nil => exact ⟨Fin.elim0, c₀, hc₀, by simp [foldAddRec]⟩
  | cons x rest ih =>
    rcases x with ⟨Q₁, c₁⟩
    have hc₁ : c₁ ≠ 0 := hps (Q₁, c₁) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.2 ≠ 0 := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    obtain ⟨l₁, l₂, hl12, hL1, hL2⟩ := addLaw_toProjE_K hdisc Q₀ Q₁
    have hflag0 : ∃ f0 : Bool, (if f0 then l₂ else l₁) ≠ 0 := by
      rcases hl12 with h1 | h2
      · exact ⟨false, by simpa using h1⟩
      · exact ⟨true, by simpa using h2⟩
    obtain ⟨f0, hf0⟩ := hflag0
    set c' : K := c₀ ^ 2 * c₁ ^ 2 * (if f0 then l₂ else l₁)
    have hc' : c' ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc₀) (pow_ne_zero 2 hc₁)) hf0
    obtain ⟨flagsR, lam, hlam_ne, hlam⟩ := ih hrest (Q₀ + Q₁) hc'
    let flags : Fin (rest.length + 1) → Bool := Fin.cons f0 flagsR
    refine ⟨flags, lam, hlam_ne, ?_⟩
    have hlist : (List.ofFn fun i : Fin ((Q₁, c₁) :: rest).length =>
        (flags i, (((Q₁, c₁) :: rest)[i.1]).2 • toProjE (((Q₁, c₁) :: rest)[i.1]).1)) =
        (f0, c₁ • toProjE Q₁) ::
        (List.ofFn fun i : Fin rest.length =>
          (flagsR i, (rest[i.1]).2 • toProjE (rest[i.1]).1)) := by
      rw [List.ofFn_succ]
      rfl
    rw [hlist]
    simp only [foldAddRec, List.map_cons, List.sum_cons]
    have hstep : (if f0 then AddLaw2 A B (c₀ • toProjE Q₀) (c₁ • toProjE Q₁)
        else AddLaw1 A B (c₀ • toProjE Q₀) (c₁ • toProjE Q₁)) = c' • toProjE (Q₀ + Q₁) := by
      cases f0
      · simp only [Bool.false_eq_true, ↓reduceIte, addLaw1_smul, hL1, smul_smul, c']
      · simp only [↓reduceIte, addLaw2_smul, hL2, smul_smul, c']
    rw [hstep]
    simpa only [add_assoc] using hlam

lemma segre_rank_one {DSub : Type*} [Fintype DSub] [DecidableEq DSub] {F : Type*} [Field F]
    (Z : (DSub → Fin 3) → F) (hZ : ∃ α₀, Z α₀ ≠ 0)
    (hSeg : ∀ (P : DSub) (α β : DSub → Fin 3),
      Z α * Z β = Z (Function.update α P (β P)) * Z (Function.update β P (α P))) :
    ∃ (v : DSub → Fin 3 → F) (c : F), c ≠ 0 ∧
      (∀ P : DSub, v P 0 ≠ 0 ∨ v P 1 ≠ 0 ∨ v P 2 ≠ 0) ∧
      ∀ α : DSub → Fin 3, Z α = c * ∏ P : DSub, v P (α P) := by
  obtain ⟨α₀, hα₀⟩ := hZ
  let v : DSub → Fin 3 → F := fun P j => Z (Function.update α₀ P j)
  have hv_ne : ∀ P : DSub, v P 0 ≠ 0 ∨ v P 1 ≠ 0 ∨ v P 2 ≠ 0 := by
    intro P
    have h1 : v P (α₀ P) ≠ 0 := by
      dsimp only [v]
      rw [Function.update_eq_self]
      exact hα₀
    match hfin : α₀ P with
    | ⟨0, _⟩ => exact Or.inl (by rwa [hfin] at h1)
    | ⟨1, _⟩ => exact Or.inr (Or.inl (by rwa [hfin] at h1))
    | ⟨2, _⟩ => exact Or.inr (Or.inr (by rwa [hfin] at h1))
  have hind : ∀ k : ℕ, ∀ α : DSub → Fin 3,
      (Finset.univ.filter (fun P : DSub => α P ≠ α₀ P)).card ≤ k →
      Z α * Z α₀ ^ Fintype.card DSub = Z α₀ * ∏ P : DSub, v P (α P) := by
    intro k
    induction k with
    | zero =>
      intro α hk
      have heq : α = α₀ := by
        funext P
        by_contra hne
        have hmem : P ∈ Finset.univ.filter (fun Q : DSub => α Q ≠ α₀ Q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ P, hne⟩
        have hpos : 0 < (Finset.univ.filter (fun Q : DSub => α Q ≠ α₀ Q)).card :=
          Finset.card_pos.mpr ⟨P, hmem⟩
        omega
      rw [heq]
      have hprod : ∏ P : DSub, v P (α₀ P) = Z α₀ ^ Fintype.card DSub := by
        have h1 : ∀ P : DSub, v P (α₀ P) = Z α₀ := fun P => by
          dsimp only [v]; rw [Function.update_eq_self]
        simp [h1]
      rw [hprod, mul_comm]
    | succ k ih =>
      intro α hk
      by_cases hall : α = α₀
      · rw [hall]
        have hprod : ∏ P : DSub, v P (α₀ P) = Z α₀ ^ Fintype.card DSub := by
          have h1 : ∀ P : DSub, v P (α₀ P) = Z α₀ := fun P => by
            dsimp only [v]; rw [Function.update_eq_self]
          simp [h1]
        rw [hprod, mul_comm]
      · have hex : ∃ P₀ : DSub, α P₀ ≠ α₀ P₀ := by
          by_contra h; push Not at h; exact hall (funext h)
        obtain ⟨P₀, hP₀⟩ := hex
        let α' : DSub → Fin 3 := Function.update α P₀ (α₀ P₀)
        have hsub : Finset.univ.filter (fun P : DSub => α' P ≠ α₀ P) ⊆
            (Finset.univ.filter (fun P : DSub => α P ≠ α₀ P)).erase P₀ := by
          intro P hP
          rw [Finset.mem_filter] at hP
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, Finset.mem_univ P, ?_⟩
          · intro heq; subst heq; exact hP.2 (by simp [α'])
          · have hne : P ≠ P₀ := fun heq => by subst heq; exact hP.2 (by simp [α'])
            simpa [α', Function.update_of_ne hne] using hP.2
        have hcard' : (Finset.univ.filter (fun P : DSub => α' P ≠ α₀ P)).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, hP₀⟩)] at h1
          omega
        have hih := ih α' hcard'
        have hswap := hSeg P₀ α α₀
        have hprod_rel : v P₀ (α P₀) * ∏ P : DSub, v P (α' P) =
            Z α₀ * ∏ P : DSub, v P (α P) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun P => v P (α' P)) (Finset.mem_univ P₀),
            ← Finset.mul_prod_erase Finset.univ (fun P => v P (α P)) (Finset.mem_univ P₀)]
          have hP₀' : v P₀ (α' P₀) = Z α₀ := by
            simp only [α', Function.update_self, v, Function.update_eq_self]
          have herase : ∏ P ∈ Finset.univ.erase P₀, v P (α' P) =
              ∏ P ∈ Finset.univ.erase P₀, v P (α P) :=
            Finset.prod_congr rfl fun P hP => by
              simp [α', Function.update_of_ne (Finset.mem_erase.mp hP).1]
          rw [hP₀', herase]
          ring
        apply mul_left_cancel₀ hα₀
        calc
          Z α₀ * (Z α * Z α₀ ^ Fintype.card DSub)
              = (Z α * Z α₀) * Z α₀ ^ Fintype.card DSub := by ring
          _ = (Z α' * v P₀ (α P₀)) * Z α₀ ^ Fintype.card DSub := by rw [hswap]
          _ = v P₀ (α P₀) * (Z α' * Z α₀ ^ Fintype.card DSub) := by ring
          _ = v P₀ (α P₀) * (Z α₀ * ∏ P : DSub, v P (α' P)) := by rw [hih]
          _ = Z α₀ * (v P₀ (α P₀) * ∏ P : DSub, v P (α' P)) := by ring
          _ = Z α₀ * (Z α₀ * ∏ P : DSub, v P (α P)) := by rw [hprod_rel]
  refine ⟨v, Z α₀ / Z α₀ ^ Fintype.card DSub, div_ne_zero hα₀ (pow_ne_zero _ hα₀), hv_ne, ?_⟩
  intro α
  have h := hind (Finset.univ.filter (fun P : DSub => α P ≠ α₀ P)).card α le_rfl
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hα₀)]
  exact h

lemma segre_rank_one_of_prod {DSub : Type*} [Fintype DSub] [DecidableEq DSub] {R : Type*} [CommRing R]
    (v : DSub → Fin 3 → R) (c : R) (P : DSub) (α β : DSub → Fin 3) :
    (c * ∏ Q : DSub, v Q (α Q)) * (c * ∏ Q : DSub, v Q (β Q)) =
      (c * ∏ Q : DSub, v Q (Function.update α P (β P) Q)) *
        (c * ∏ Q : DSub, v Q (Function.update β P (α P) Q)) := by
  have h1 := (Finset.mul_prod_erase Finset.univ (fun Q => v Q (α Q)) (Finset.mem_univ P)).symm
  have h2 := (Finset.mul_prod_erase Finset.univ (fun Q => v Q (β Q)) (Finset.mem_univ P)).symm
  have h3 := (Finset.mul_prod_erase Finset.univ
    (fun Q => v Q (Function.update α P (β P) Q)) (Finset.mem_univ P)).symm
  have h4 := (Finset.mul_prod_erase Finset.univ
    (fun Q => v Q (Function.update β P (α P) Q)) (Finset.mem_univ P)).symm
  have he3 : ∏ Q ∈ Finset.univ.erase P, v Q (Function.update α P (β P) Q) =
      ∏ Q ∈ Finset.univ.erase P, v Q (α Q) :=
    Finset.prod_congr rfl fun Q hQ => by rw [Function.update_of_ne (Finset.mem_erase.mp hQ).1]
  have he4 : ∏ Q ∈ Finset.univ.erase P, v Q (Function.update β P (α P) Q) =
      ∏ Q ∈ Finset.univ.erase P, v Q (β Q) :=
    Finset.prod_congr rfl fun Q hQ => by rw [Function.update_of_ne (Finset.mem_erase.mp hQ).1]
  rw [h1, h2, h3, h4, Function.update_self, Function.update_self, he3, he4]
  ring

def linSub {I : Type*} [Fintype I] {N : ℕ} {L : Type*} [CommRing L] (M : I → Fin N → L) :
    MvPolynomial I L →ₐ[L] MvPolynomial (Fin N) L :=
  MvPolynomial.aeval (fun i : I => ∑ j : Fin N, MvPolynomial.C (M i j) * MvPolynomial.X j)

lemma aeval_linSub {I : Type*} [Fintype I] {N : ℕ} {L R : Type*} [CommRing L] [CommRing R]
    [Algebra L R] (M : I → Fin N → L) (y : Fin N → R) (f : MvPolynomial I L) :
    MvPolynomial.aeval y (linSub M f) =
      MvPolynomial.aeval (fun i : I => ∑ j : Fin N, algebraMap L R (M i j) * y j) f := by
  unfold linSub
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g => MvPolynomial.aeval g f) (funext fun i => ?_)
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

lemma isHomogeneous_linSub {I : Type*} [Fintype I] {N : ℕ} {L : Type*} [CommRing L]
    (M : I → Fin N → L) {d : ℕ} {f : MvPolynomial I L} (hf : f.IsHomogeneous d) :
    (linSub M f).IsHomogeneous d := by
  have hlin : ∀ i : I,
      (∑ j : Fin N, MvPolynomial.C (M i j) * (MvPolynomial.X j : MvPolynomial (Fin N) L)).IsHomogeneous 1 :=
    fun i => MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ =>
      isHomog_mul_left (MvPolynomial.isHomogeneous_C _ _) (MvPolynomial.isHomogeneous_X _ j)
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum f.support _ _ fun m hm => ?_
  have hdeg : Finsupp.weight 1 m = d := hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul,
    show linSub M (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) from
      MvPolynomial.aeval_C _ _,
    map_finsuppProd]
  have hC : (MvPolynomial.C (f.coeff m) : MvPolynomial (Fin N) L).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  refine isHomog_mul_left hC ?_
  have hprod : (m.prod fun i k => linSub M (MvPolynomial.X i ^ k)).IsHomogeneous
      (∑ i ∈ m.support, 1 * m i) := by
    rw [Finsupp.prod]
    refine MvPolynomial.IsHomogeneous.prod m.support _ _ fun i _ => ?_
    rw [map_pow]
    simpa only [linSub, MvPolynomial.aeval_X] using isHomog_pow (hlin i) (m i)
  have hwt : ∑ i ∈ m.support, 1 * m i = d := by
    rw [← hdeg]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simpa only [hwt] using hprod

lemma aeval_map_gal_K {L : IntermediateField ℚ K} [Normal ℚ L]
    {k : ℕ} (τ : L ≃ₐ[ℚ] L) (σ : K ≃ₐ[ℚ] K)
    (hστ : ∀ c : L, σ (c : K) = (τ c : K))
    (f : MvPolynomial (Fin k) L) (y : Fin k → K) :
    MvPolynomial.aeval y (MvPolynomial.map τ.toRingHom f) =
      σ (MvPolynomial.aeval (fun i => σ.symm (y i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
    exact (hστ c).symm
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i ih =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih, AlgEquiv.apply_symm_apply]

lemma restrictNormal_liftNormal (L : IntermediateField ℚ K) [Normal ℚ L] (τ : L ≃ₐ[ℚ] L) :
    (τ.liftNormal K).restrictNormal L = τ := by
  ext c
  change algebraMap L K (((τ.liftNormal K).restrictNormal L) c) = algebraMap L K (τ c)
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.liftNormal_commutes]

lemma restrictNormal_refl (L : IntermediateField ℚ K) [Normal ℚ L] :
    (AlgEquiv.refl : K ≃ₐ[ℚ] K).restrictNormal L = AlgEquiv.refl := by
  ext c
  change algebraMap L K (((AlgEquiv.refl : K ≃ₐ[ℚ] K).restrictNormal L) c) = algebraMap L K c
  rw [AlgEquiv.restrictNormal_commutes]
  rfl

lemma restrictNormal_trans (L : IntermediateField ℚ K) [Normal ℚ L] (σ τ : K ≃ₐ[ℚ] K) :
    (τ.trans σ).restrictNormal L = (τ.restrictNormal L).trans (σ.restrictNormal L) := by
  ext c
  change algebraMap L K (((τ.trans σ).restrictNormal L) c) =
    algebraMap L K (((τ.restrictNormal L).trans (σ.restrictNormal L)) c)
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]

lemma restrictNormal_symm (L : IntermediateField ℚ K) [Normal ℚ L] (σ : K ≃ₐ[ℚ] K) :
    σ.symm.restrictNormal L = (σ.restrictNormal L).symm := by
  ext c
  change algebraMap L K ((σ.symm.restrictNormal L) c) = algebraMap L K ((σ.restrictNormal L).symm c)
  rw [AlgEquiv.restrictNormal_commutes]
  have h := AlgEquiv.restrictNormal_commutes σ L ((σ.restrictNormal L).symm c)
  rw [AlgEquiv.apply_symm_apply] at h
  exact σ.symm_apply_eq.mpr h

end SegreAlgebra

section SegreModelConstruction

open Classical

lemma cocycle_mul_data {l : T} (data : JacobianDescent.JacobianData l) (σ τ : K ≃ₐ[ℚ] K) :
    data.cocycle (liftGal data (τ.trans σ)) =
      data.cocycle (liftGal data σ) +
        JacobianDescent.jacGalPoint data.isElliptic σ (data.cocycle (liftGal data τ)) := by
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hE_ell : (JacobianDescent.shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have hEK_ell : (JacobianDescent.shortCurve AK BK).IsElliptic :=
    JacobianDescent.isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (JacobianDescent.shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  have _ : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
  have _ : (JacobianDescent.shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
    JacobianDescent.isElliptic_map_shortCurve (algebraMap K MK)
  let ρ₁ := liftGal data σ
  let ρ₂ := liftGal data τ
  let σK (ρ : JacobianDescent.GalGroup data.v) : MK ≃+* MK :=
    data.iso.symm.toRingEquiv.trans (ρ.toRingEquiv.trans data.iso.toRingEquiv)
  have hσK_const (ρ : JacobianDescent.GalGroup data.v) (c : K) :
      σK ρ (algebraMap K MK c) = algebraMap K MK (JacobianDescent.galK ρ c) := by
    change data.iso (ρ (data.iso.symm (algebraMap K MK c))) = _
    rw [AlgEquiv.commutes, JacobianDescent.galK_spec, AlgEquiv.commutes]
  have hfixA (ρ : JacobianDescent.GalGroup data.v) :
      (σK ρ).toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
    change σK ρ (algebraMap K MK (algebraMap ℚ K data.A)) = _
    rw [hσK_const, AlgEquiv.commutes]
  have hfixB (ρ : JacobianDescent.GalGroup data.v) :
      (σK ρ).toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
    change σK ρ (algebraMap K MK (algebraMap ℚ K data.B)) = _
    rw [hσK_const, AlgEquiv.commutes]
  let gMap (ρ : JacobianDescent.GalGroup data.v) :=
    JacobianDescent.pointMapFix (σK ρ).toRingHom (hfixA ρ) (hfixB ρ)
  have hgMap_const (ρ : JacobianDescent.GalGroup data.v) (P : EK.Point) :
      gMap ρ (JacobianDescent.constPoint AK BK P) =
        JacobianDescent.constPoint AK BK
          (JacobianDescent.jacGalPoint data.isElliptic (JacobianDescent.galK ρ) P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      dsimp only [gMap, JacobianDescent.constPoint, JacobianDescent.jacGalPoint]
      rw [JacobianDescent.pointMap_some, JacobianDescent.pointMapFix_some,
        JacobianDescent.pointMapAlg_some, JacobianDescent.pointMap_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_const ρ x, hσK_const ρ y⟩
  have hgMap_gen (ρ : JacobianDescent.GalGroup data.v) :
      gMap ρ (JacobianDescent.genPoint AK BK) =
        JacobianDescent.genPoint AK BK + JacobianDescent.constPoint AK BK (data.cocycle ρ) := by
    rw [← JacobianDescent.translateAut_gen AK BK (data.cocycle ρ)]
    dsimp only [gMap, JacobianDescent.genPoint]
    rw [JacobianDescent.pointMapFix_some, JacobianDescent.pointMapAlg_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨data.gal_U ρ, data.gal_V ρ⟩
  have hcomp_ring : (σK ρ₁).toRingHom.comp (σK ρ₂).toRingHom = (σK (ρ₂.trans ρ₁)).toRingHom := by
    ext z
    change data.iso (ρ₁ (data.iso.symm (data.iso (ρ₂ (data.iso.symm z))))) =
      data.iso (ρ₁ (ρ₂ (data.iso.symm z)))
    rw [data.iso.symm_apply_apply]
  have h1' : gMap ρ₁ (gMap ρ₂ (JacobianDescent.genPoint AK BK)) =
      gMap (ρ₂.trans ρ₁) (JacobianDescent.genPoint AK BK) := by
    rw [JacobianDescent.pointMapFix_comp]
    dsimp only [gMap]
    cases hgp : JacobianDescent.genPoint AK BK with
    | zero => rfl
    | some x y h =>
      rw [JacobianDescent.pointMapFix_some, JacobianDescent.pointMapFix_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
        ⟨RingHom.congr_fun hcomp_ring x, RingHom.congr_fun hcomp_ring y⟩
  rw [hgMap_gen ρ₂, map_add, hgMap_gen ρ₁, hgMap_const ρ₁, hgMap_gen (ρ₂.trans ρ₁), add_assoc,
    ← map_add] at h1'
  have hres := (JacobianDescent.pointMap_injective (algebraMap K MK) AK BK (add_left_cancel h1')).symm
  rw [show ρ₂.trans ρ₁ = liftGal data (τ.trans σ) from (liftGal_trans data τ σ).symm,
    show JacobianDescent.galK ρ₁ = σ from galK_liftGal data σ] at hres
  exact hres

structure SegreSetup (l : T) where
  data : JacobianDescent.JacobianData l
  L : IntermediateField ℚ K
  hL_fin : FiniteDimensional ℚ L
  hL_norm : Normal ℚ L
  hL_gal : IsGalois ℚ L
  hD_L : ∀ P ∈ data.D, ∀ x y hns, P = Point.some x y hns → x ∈ L ∧ y ∈ L
  hcoc_L : ∀ σ : K ≃ₐ[ℚ] K, (∀ c : L, σ (c : K) = (c : K)) →
    data.cocycle (liftGal data σ) = 0
  N : ℕ
  hN : 1 ≤ N
  M : ({P // P ∈ data.D} → Fin 3) → Fin N → L
  Minv : Fin N → ({P // P ∈ data.D} → Fin 3) → L
  hMMinv : ∀ i i', ∑ j : Fin N, M i j * Minv j i' = if i = i' then 1 else 0
  hMinvM : ∀ j j', ∑ i, Minv j i * M i j' = if j = j' then 1 else 0
  πD : (L ≃ₐ[ℚ] L) → Equiv.Perm {P // P ∈ data.D}
  hπD_spec : ∀ (σ : K ≃ₐ[ℚ] K) (P : {P // P ∈ data.D}),
    letI : Normal ℚ L := hL_norm
    (πD (σ.restrictNormal L) P).1 =
      JacobianDescent.jacGalPoint data.isElliptic σ P.1 - data.cocycle (liftGal data σ)
  hM_gal : ∀ (τ : L ≃ₐ[ℚ] L) (α : {P // P ∈ data.D} → Fin 3) (j : Fin N),
    τ (M (α ∘ πD τ) j) = M α j
  hMinv_gal : ∀ (τ : L ≃ₐ[ℚ] L) (j : Fin N) (α : {P // P ∈ data.D} → Fin 3),
    τ (Minv j α) = Minv j (α ∘ πD τ.symm)

abbrev SegreSetup.DSub {l : T} (S : SegreSetup l) := {P // P ∈ S.data.D}
abbrev SegreSetup.Idx {l : T} (S : SegreSetup l) := S.DSub → Fin 3

lemma SegreSetup.hdisc {l : T} (S : SegreSetup l) :
    4 * S.data.A ^ 3 + 27 * S.data.B ^ 2 ≠ 0 :=
  (isElliptic_shortE_iff S.data.A S.data.B).mp S.data.isElliptic

lemma SegreSetup.isEllipticK {l : T} (S : SegreSetup l) :
    (shortEF K S.data.A S.data.B).IsElliptic :=
  isElliptic_shortEF S.data.A S.data.B S.hdisc

lemma SegreSetup.isEllipticL {l : T} (S : SegreSetup l) :
    (shortEF S.L S.data.A S.data.B).IsElliptic :=
  isElliptic_shortEF S.data.A S.data.B S.hdisc

def SegreSetup.ptK {l : T} (S : SegreSetup l) (P : S.DSub) :
    (shortEF K S.data.A S.data.B).toAffine.Point :=
  P.1

def SegreSetup.cocK {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K) :
    (shortEF K S.data.A S.data.B).toAffine.Point :=
  S.data.cocycle (liftGal S.data σ)

def SegreSetup.galPtK {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K) :
    (shortEF K S.data.A S.data.B).toAffine.Point →+
      (shortEF K S.data.A S.data.B).toAffine.Point :=
  JacobianDescent.jacGalPoint S.data.isElliptic σ

lemma SegreSetup.galPtK_id {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.galPtK AlgEquiv.refl Q = Q := by
  have : (JacobianDescent.shortCurve S.data.A S.data.B).IsElliptic := S.data.isElliptic
  exact JacobianDescent.pointMapAlg_id S.data.A S.data.B Q

lemma SegreSetup.galPtK_comp {l : T} (S : SegreSetup l) (σ τ : K ≃ₐ[ℚ] K)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.galPtK σ (S.galPtK τ Q) = S.galPtK (τ.trans σ) Q := by
  have : (JacobianDescent.shortCurve S.data.A S.data.B).IsElliptic := S.data.isElliptic
  exact JacobianDescent.pointMapAlg_comp τ.toAlgHom σ.toAlgHom S.data.A S.data.B Q

lemma SegreSetup.galPtK_zero {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K) :
    S.galPtK σ .zero = .zero := rfl

lemma SegreSetup.galPtK_some {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K)
    {x y : K} (h : (shortEF K S.data.A S.data.B).toAffine.Nonsingular x y) :
    have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
    S.galPtK σ (.some x y h) =
      .some (σ x) (σ y) ((shortEF_nonsingular_iff S.data.A S.data.B (σ x) (σ y)).mpr (by
        have he := (shortEF_nonsingular_iff S.data.A S.data.B x y).mp h
        have h1 := congrArg σ he
        simpa only [map_pow, map_add, map_mul, AlgEquiv.commutes] using h1)) := rfl

def SegreSetup.galActK {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    (shortEF K S.data.A S.data.B).toAffine.Point :=
  S.galPtK σ Q - S.cocK σ

lemma SegreSetup.cocK_mul {l : T} (S : SegreSetup l) (σ τ : K ≃ₐ[ℚ] K) :
    S.cocK (τ.trans σ) = S.cocK σ + S.galPtK σ (S.cocK τ) :=
  cocycle_mul_data S.data σ τ

lemma SegreSetup.galActK_refl {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.galActK AlgEquiv.refl Q = Q := by
  dsimp only [SegreSetup.galActK]
  have hc0 : S.cocK AlgEquiv.refl = 0 := S.hcoc_L AlgEquiv.refl (fun _ => rfl)
  rw [hc0, sub_zero, S.galPtK_id]

lemma SegreSetup.galActK_trans {l : T} (S : SegreSetup l) (σ τ : K ≃ₐ[ℚ] K)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.galActK σ (S.galActK τ Q) = S.galActK (τ.trans σ) Q := by
  dsimp only [SegreSetup.galActK]
  rw [map_sub, S.cocK_mul σ τ, S.galPtK_comp]
  abel

lemma SegreSetup.galActK_add {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K)
    (Q g : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.galActK σ (Q + g) = S.galActK σ Q + S.galPtK σ g := by
  dsimp only [SegreSetup.galActK]
  rw [map_add]
  abel

lemma SegreSetup.hπD_ptK {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K) (P : S.DSub) :
    letI : Normal ℚ S.L := S.hL_norm
    S.ptK (S.πD (σ.restrictNormal S.L) P) = S.galActK σ (S.ptK P) :=
  S.hπD_spec σ P

lemma SegreSetup.πD_symm_comp {l : T} (S : SegreSetup l) (τ : S.L ≃ₐ[ℚ] S.L) (P : S.DSub) :
    S.πD τ.symm (S.πD τ P) = P := by
  have : Normal ℚ S.L := S.hL_norm
  let σ : K ≃ₐ[ℚ] K := τ.liftNormal K
  have hσ : σ.restrictNormal S.L = τ := restrictNormal_liftNormal S.L τ
  have hσs : σ.symm.restrictNormal S.L = τ.symm := by
    rw [restrictNormal_symm, hσ]
  apply Subtype.ext
  change S.ptK (S.πD τ.symm (S.πD τ P)) = S.ptK P
  rw [← hσs, S.hπD_ptK σ.symm, ← hσ, S.hπD_ptK σ, S.galActK_trans, AlgEquiv.self_trans_symm,
    S.galActK_refl]

lemma SegreSetup.πD_comp_symm {l : T} (S : SegreSetup l) (τ : S.L ≃ₐ[ℚ] S.L) (P : S.DSub) :
    S.πD τ (S.πD τ.symm P) = P := by
  simpa using S.πD_symm_comp τ.symm P

lemma exists_segreSetup {l : T} (data : JacobianDescent.JacobianData l) :
    ∃ S : SegreSetup l, S.data = data := by
  obtain ⟨L, hL_fin, hL_norm, hL_gal, hD_L, hcoc_L⟩ := exists_splitting_field data
  have : FiniteDimensional ℚ L := hL_fin
  have : Normal ℚ L := hL_norm
  have : IsGalois ℚ L := hL_gal
  have : (JacobianDescent.shortCurve data.A data.B).IsElliptic := data.isElliptic
  let DSub := {P // P ∈ data.D}
  let Idx := DSub → Fin 3
  have hD_ne : Nonempty DSub := by
    have hpos : 0 < data.D.card := by have := data.D_card; omega
    obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨P, hP⟩⟩
  have hIdx_ne : Nonempty Idx := ⟨fun _ => 0⟩
  let galActK (σ : K ≃ₐ[ℚ] K)
      (Q : (JacobianDescent.shortCurve (algebraMap ℚ K data.A) (algebraMap ℚ K data.B)).toAffine.Point) :=
    JacobianDescent.jacGalPoint data.isElliptic σ Q - data.cocycle (liftGal data σ)
  have hcoc_eq_of_res : ∀ σ₁ σ₂ : K ≃ₐ[ℚ] K, σ₁.restrictNormal L = σ₂.restrictNormal L →
      ∀ P : DSub, galActK σ₁ P.1 = galActK σ₂ P.1 := by
    intro σ₁ σ₂ hres P
    let ρ := σ₁.trans σ₂.symm
    have hρL : ∀ c : L, ρ (c : K) = (c : K) := by
      intro c
      have h1 := AlgEquiv.restrictNormal_commutes σ₁ L c
      have h2 := AlgEquiv.restrictNormal_commutes σ₂ L c
      rw [hres] at h1
      change σ₂.symm (σ₁ (algebraMap L K c)) = algebraMap L K c
      rw [← h1, h2]
      exact σ₂.symm_apply_apply _
    have hρ0 : data.cocycle (liftGal data ρ) = 0 := hcoc_L ρ hρL
    have hσ₁_eq : ρ.trans σ₂ = σ₁ := by ext c; simp [ρ]
    have hcoc_eq : data.cocycle (liftGal data σ₁) = data.cocycle (liftGal data σ₂) := by
      rw [← hσ₁_eq, cocycle_mul_data data σ₂ ρ, hρ0, map_zero, add_zero]
    have hpt_eq : JacobianDescent.jacGalPoint data.isElliptic σ₁ P.1 =
        JacobianDescent.jacGalPoint data.isElliptic σ₂ P.1 := by
      cases hP : P.1 with
      | zero => rfl
      | some x y hns =>
        obtain ⟨hxL, hyL⟩ := hD_L P.1 P.2 x y hns hP
        have h1x := AlgEquiv.restrictNormal_commutes σ₁ L ⟨x, hxL⟩
        have h2x := AlgEquiv.restrictNormal_commutes σ₂ L ⟨x, hxL⟩
        have h1y := AlgEquiv.restrictNormal_commutes σ₁ L ⟨y, hyL⟩
        have h2y := AlgEquiv.restrictNormal_commutes σ₂ L ⟨y, hyL⟩
        rw [hres] at h1x h1y
        dsimp only [JacobianDescent.jacGalPoint]
        rw [JacobianDescent.pointMapAlg_some, JacobianDescent.pointMapAlg_some]
        refine (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
        · exact h1x.symm.trans h2x
        · exact h1y.symm.trans h2y
    simp only [galActK, hcoc_eq, hpt_eq]
  have hD_invK : ∀ (σ : K ≃ₐ[ℚ] K) (P : DSub), galActK σ P.1 ∈ data.D := by
    intro σ P
    have h := data.D_inv (liftGal data σ) P.1 P.2
    rwa [galK_liftGal] at h
  let stepD (τ : L ≃ₐ[ℚ] L) (P : DSub) : DSub :=
    ⟨galActK (τ.liftNormal K) P.1, hD_invK (τ.liftNormal K) P⟩
  have hstepD_spec : ∀ (σ : K ≃ₐ[ℚ] K) (P : DSub),
      (stepD (σ.restrictNormal L) P).1 = galActK σ P.1 := by
    intro σ P
    exact hcoc_eq_of_res _ _ (restrictNormal_liftNormal L (σ.restrictNormal L)) P
  have hstepD_refl : ∀ P : DSub, stepD AlgEquiv.refl P = P := by
    intro P
    apply Subtype.ext
    have h1 := hstepD_spec AlgEquiv.refl P
    rw [restrictNormal_refl] at h1
    rw [h1]
    dsimp only [galActK]
    rw [hcoc_L AlgEquiv.refl (fun _ => rfl), sub_zero]
    exact JacobianDescent.pointMapAlg_id data.A data.B P.1
  have hstepD_trans : ∀ (σ τ : L ≃ₐ[ℚ] L) (P : DSub),
      stepD σ (stepD τ P) = stepD (τ.trans σ) P := by
    intro σ τ P
    apply Subtype.ext
    let σ' := σ.liftNormal K
    let τ' := τ.liftNormal K
    have hσK : σ'.restrictNormal L = σ := restrictNormal_liftNormal L σ
    have hτK : τ'.restrictNormal L = τ := restrictNormal_liftNormal L τ
    have hcompK : (τ'.trans σ').restrictNormal L = τ.trans σ := by
      rw [restrictNormal_trans, hτK, hσK]
    have h1 := hstepD_spec τ' P
    rw [hτK] at h1
    have h2 := hstepD_spec σ' (stepD τ P)
    rw [hσK] at h2
    have h3 := hstepD_spec (τ'.trans σ') P
    rw [hcompK] at h3
    rw [h2, h1, h3]
    dsimp only [galActK]
    rw [map_sub, cocycle_mul_data data σ' τ']
    have hcomp : JacobianDescent.jacGalPoint data.isElliptic σ'
        (JacobianDescent.jacGalPoint data.isElliptic τ' P.1) =
        JacobianDescent.jacGalPoint data.isElliptic (τ'.trans σ') P.1 :=
      JacobianDescent.pointMapAlg_comp τ'.toAlgHom σ'.toAlgHom data.A data.B P.1
    rw [hcomp]
    abel
  let πD : (L ≃ₐ[ℚ] L) → Equiv.Perm DSub := fun τ =>
    { toFun := stepD τ
      invFun := stepD τ.symm
      left_inv := fun P => by rw [hstepD_trans, AlgEquiv.self_trans_symm, hstepD_refl]
      right_inv := fun P => by rw [hstepD_trans, AlgEquiv.symm_trans_self, hstepD_refl] }
  let πI : (L ≃ₐ[ℚ] L) → Equiv.Perm Idx := fun τ =>
    { toFun := fun α => α ∘ πD τ
      invFun := fun α => α ∘ πD τ.symm
      left_inv := fun α => by
        funext P; simp only [Function.comp_apply, πD, Equiv.coe_fn_mk]
        rw [hstepD_trans, AlgEquiv.symm_trans_self, hstepD_refl]
      right_inv := fun α => by
        funext P; simp only [Function.comp_apply, πD, Equiv.coe_fn_mk]
        rw [hstepD_trans, AlgEquiv.self_trans_symm, hstepD_refl] }
  have hπI_refl : πI AlgEquiv.refl = 1 := by
    ext α P
    simp only [πI, πD, Equiv.coe_fn_mk, Function.comp_apply, hstepD_refl, Equiv.Perm.one_apply]
  have hπI_trans : ∀ σ τ : L ≃ₐ[ℚ] L, πI (τ.trans σ) = πI τ * πI σ := by
    intro σ τ
    ext α P
    simp only [πI, πD, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hstepD_trans]
  obtain ⟨N, hN, M, Minv, hMMinv, hMinvM, hM_gal, hMinv_gal⟩ :=
    exists_invariant_basis_of_perm πI hπI_refl hπI_trans
  exact ⟨{
    data := data
    L := L
    hL_fin := hL_fin
    hL_norm := hL_norm
    hL_gal := hL_gal
    hD_L := hD_L
    hcoc_L := hcoc_L
    N := N
    hN := hN
    M := M
    Minv := Minv
    hMMinv := hMMinv
    hMinvM := hMinvM
    πD := πD
    hπD_spec := hstepD_spec
    hM_gal := hM_gal
    hMinv_gal := hMinv_gal
  }, rfl⟩

def SegreSetup.applyM {l : T} (S : SegreSetup l) {R : Type*} [CommRing R] [Algebra S.L R]
    (y : Fin S.N → R) : S.Idx → R :=
  fun α => ∑ j : Fin S.N, algebraMap S.L R (S.M α j) * y j

def SegreSetup.applyMinv {l : T} (S : SegreSetup l) {R : Type*} [CommRing R] [Algebra S.L R]
    (z : S.Idx → R) : Fin S.N → R :=
  fun j => ∑ α : S.Idx, algebraMap S.L R (S.Minv j α) * z α

lemma SegreSetup.applyM_applyMinv {l : T} (S : SegreSetup l) {R : Type*} [CommRing R] [Algebra S.L R]
    (z : S.Idx → R) : S.applyM (S.applyMinv z) = z := by
  funext α
  simp only [SegreSetup.applyM, SegreSetup.applyMinv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ β : S.Idx,
      ∑ j : Fin S.N, algebraMap S.L R (S.M α j) * (algebraMap S.L R (S.Minv j β) * z β) =
        (if α = β then 1 else 0) * z β := by
    intro β
    have h2 : ∑ j : Fin S.N, algebraMap S.L R (S.M α j) * (algebraMap S.L R (S.Minv j β) * z β) =
        algebraMap S.L R (∑ j : Fin S.N, S.M α j * S.Minv j β) * z β := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
    rw [h2, S.hMMinv α β]
    split_ifs <;> simp
  simp [h1]

lemma SegreSetup.applyMinv_applyM {l : T} (S : SegreSetup l) {R : Type*} [CommRing R] [Algebra S.L R]
    (y : Fin S.N → R) : S.applyMinv (S.applyM y) = y := by
  funext j
  simp only [SegreSetup.applyM, SegreSetup.applyMinv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin S.N,
      ∑ α : S.Idx, algebraMap S.L R (S.Minv j α) * (algebraMap S.L R (S.M α k) * y k) =
        (if j = k then 1 else 0) * y k := by
    intro k
    have h2 : ∑ α : S.Idx, algebraMap S.L R (S.Minv j α) * (algebraMap S.L R (S.M α k) * y k) =
        algebraMap S.L R (∑ α : S.Idx, S.Minv j α * S.M α k) * y k := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by rw [map_mul, mul_assoc]
    rw [h2, S.hMinvM j k]
    split_ifs <;> simp
  simp [h1]

lemma SegreSetup.applyM_smul {l : T} (S : SegreSetup l) {R : Type*} [CommRing R] [Algebra S.L R]
    (c : R) (y : Fin S.N → R) : S.applyM (c • y) = c • S.applyM y := by
  funext α
  simp only [SegreSetup.applyM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma SegreSetup.applyMinv_smul {l : T} (S : SegreSetup l) {R : Type*} [CommRing R] [Algebra S.L R]
    (c : R) (z : S.Idx → R) : S.applyMinv (c • z) = c • S.applyMinv z := by
  funext j
  simp only [SegreSetup.applyMinv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

def SegreSetup.segrePt {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) : S.Idx → K :=
  fun α => ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) (α P)

def SegreSetup.psiPt {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) : Fin S.N → K :=
  S.applyMinv (S.segrePt Q)

lemma SegreSetup.applyM_psiPt {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.applyM (S.psiPt Q) = S.segrePt Q :=
  S.applyM_applyMinv (S.segrePt Q)

lemma SegreSetup.segrePt_ne_zero {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    ∃ α : S.Idx, S.segrePt Q α ≠ 0 := by
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  have hex : ∀ P : S.DSub, ∃ j : Fin 3,
      toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) j ≠ 0 := fun P => by
    rcases (onE_toProjE (Q - S.ptK P)).1 with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  refine ⟨fun P => (hex P).choose, Finset.prod_ne_zero_iff.mpr fun P _ => (hex P).choose_spec⟩

lemma SegreSetup.psiPt_ne_zero {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    ∃ i : Fin S.N, S.psiPt Q i ≠ 0 := by
  by_contra h0
  push Not at h0
  have hz : S.psiPt Q = 0 := funext h0
  have h1 : S.segrePt Q = 0 := by
    rw [← S.applyM_psiPt Q, hz]
    funext α; simp [SegreSetup.applyM]
  obtain ⟨α, hα⟩ := S.segrePt_ne_zero Q
  exact hα (congrFun h1 α)

lemma SegreSetup.psiPt_inj_proj {l : T} (S : SegreSetup l)
    {Q₁ Q₂ : (shortEF K S.data.A S.data.B).toAffine.Point} {c : K} (hc : c ≠ 0)
    (heq : S.psiPt Q₁ = c • S.psiPt Q₂) : Q₁ = Q₂ := by
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  have hseg : S.segrePt Q₁ = c • S.segrePt Q₂ := by
    rw [← S.applyM_psiPt Q₁, heq, S.applyM_smul, S.applyM_psiPt Q₂]
  obtain ⟨α, hα⟩ := S.segrePt_ne_zero Q₂
  have hpos : 0 < S.data.D.card := by have := S.data.D_card; omega
  obtain ⟨P₀, hP₀⟩ := Finset.card_pos.mp hpos
  let P0 : S.DSub := ⟨P₀, hP₀⟩
  have hrest1_ne : ∏ P ∈ Finset.univ.erase P0,
      toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₁ - S.ptK P) (α P) ≠ 0 := by
    have hα1 : S.segrePt Q₁ α ≠ 0 := by
      rw [hseg, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hc hα
    exact Finset.prod_ne_zero_iff.mpr fun P _ => fun hz =>
      hα1 (Finset.prod_eq_zero (Finset.mem_univ P) hz)
  set c₁ := ∏ P ∈ Finset.univ.erase P0,
    toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₁ - S.ptK P) (α P)
  set c₂ := ∏ P ∈ Finset.univ.erase P0,
    toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₂ - S.ptK P) (α P)
  have hv_eq : ∀ j : Fin 3,
      c₁ * toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₁ - S.ptK P0) j =
        (c * c₂) * toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₂ - S.ptK P0) j := by
    intro j
    have h := congrFun hseg (Function.update α P0 j)
    simp only [SegreSetup.segrePt, Pi.smul_apply, smul_eq_mul] at h
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P0),
      Function.update_self] at h
    have he1 : ∏ P ∈ Finset.univ.erase P0,
        toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₁ - S.ptK P) (Function.update α P0 j P) = c₁ :=
      Finset.prod_congr rfl fun P hP => by rw [Function.update_of_ne (Finset.mem_erase.mp hP).1]
    have he2 : ∏ P ∈ Finset.univ.erase P0,
        toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₂ - S.ptK P) (Function.update α P0 j P) = c₂ :=
      Finset.prod_congr rfl fun P hP => by rw [Function.update_of_ne (Finset.mem_erase.mp hP).1]
    rw [he1, he2] at h
    linear_combination h
  have hsp : SameProj3 (toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₁ - S.ptK P0))
      (toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₂ - S.ptK P0)) := by
    have hsm : toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₁ - S.ptK P0) =
        ((c * c₂) / c₁) • toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q₂ - S.ptK P0) := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hrest1_ne, mul_comm]
      exact hv_eq j
    rw [hsm]
    exact sameProj3_smul_left _ _ _ (sameProj3_refl _)
  have hdiff : Q₁ - S.ptK P0 = Q₂ - S.ptK P0 := by
    rw [← ofProjE_toProjE (Q₁ - S.ptK P0), ← ofProjE_toProjE (Q₂ - S.ptK P0)]
    exact ofProjE_eq_of_sameProj3 (onE_toProjE _) (onE_toProjE _) hsp
  exact sub_left_injective hdiff

lemma SegreSetup.gal_toProjE {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K)
    (R : (shortEF K S.data.A S.data.B).toAffine.Point) (j : Fin 3) :
    σ (toProjE (F := K) (A := S.data.A) (B := S.data.B) R j) =
      toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.galPtK σ R) j := by
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  cases R with
  | zero =>
    rw [S.galPtK_zero]
    fin_cases j <;> simp [toProjE]
  | some x y h =>
    rw [S.galPtK_some σ h]
    fin_cases j <;> simp [toProjE]

lemma SegreSetup.gal_psiPt {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    (fun j => σ (S.psiPt Q j)) = S.psiPt (S.galActK σ Q) := by
  have : Normal ℚ S.L := S.hL_norm
  let τ : S.L ≃ₐ[ℚ] S.L := σ.restrictNormal S.L
  have hστ : ∀ c : S.L, σ (c : K) = (τ c : K) := fun c =>
    (AlgEquiv.restrictNormal_commutes σ S.L c).symm
  have hseg : ∀ α : S.Idx, σ (S.segrePt Q α) = S.segrePt (S.galActK σ Q) (α ∘ S.πD τ.symm) := by
    intro α
    simp only [SegreSetup.segrePt, map_prod]
    have h1 : ∏ P : S.DSub, σ (toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) (α P)) =
        ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B)
          (S.galActK σ Q - S.ptK (S.πD τ P)) (α P) := by
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [S.gal_toProjE σ (Q - S.ptK P) (α P), map_sub]
      congr 1
      rw [S.hπD_ptK σ P]
      dsimp only [SegreSetup.galActK]
      abel
    rw [h1]
    exact Fintype.prod_equiv (S.πD τ) _ _ fun P => by
      simp only [Function.comp_apply, S.πD_symm_comp τ P]
  funext j
  simp only [SegreSetup.psiPt, SegreSetup.applyMinv, map_sum, map_mul]
  have h2 : ∑ α : S.Idx, σ (algebraMap S.L K (S.Minv j α)) * σ (S.segrePt Q α) =
      ∑ α : S.Idx, algebraMap S.L K (S.Minv j (α ∘ S.πD τ.symm)) *
        S.segrePt (S.galActK σ Q) (α ∘ S.πD τ.symm) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hseg α]
    congr 1
    exact (hστ (S.Minv j α)).trans (congrArg (algebraMap S.L K) (S.hMinv_gal τ j α))
  rw [h2]
  let eIdx : S.Idx ≃ S.Idx :=
    { toFun := fun α => α ∘ S.πD τ.symm
      invFun := fun α => α ∘ S.πD τ
      left_inv := fun α => funext fun P => by simp [S.πD_symm_comp τ P]
      right_inv := fun α => funext fun P => by simp [S.πD_comp_symm τ P] }
  exact Fintype.sum_equiv eIdx _ _ fun _ => rfl

def SegreSetup.ptL {l : T} (S : SegreSetup l) (P : S.DSub) :
    (shortEF S.L S.data.A S.data.B).toAffine.Point :=
  have : (shortEF S.L S.data.A S.data.B).IsElliptic := S.isEllipticL
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  match hP : P.1 with
  | .zero => 0
  | .some x y hns =>
    let hx := (S.hD_L P.1 P.2 x y hns hP).1
    let hy := (S.hD_L P.1 P.2 x y hns hP).2
    .some ⟨x, hx⟩ ⟨y, hy⟩ ((shortEF_nonsingular_iff S.data.A S.data.B _ _).mpr (by
      apply Subtype.ext
      have he := (shortEF_nonsingular_iff S.data.A S.data.B x y).mp hns
      simpa using he))

def SegreSetup.ptLToK {l : T} (S : SegreSetup l) :
    (shortEF S.L S.data.A S.data.B).toAffine.Point →+
      (shortEF K S.data.A S.data.B).toAffine.Point :=
  letI : (JacobianDescent.shortCurve S.data.A S.data.B).IsElliptic := S.data.isElliptic
  JacobianDescent.pointMapAlg (IsScalarTower.toAlgHom ℚ S.L K) S.data.A S.data.B

lemma SegreSetup.ptLToK_zero {l : T} (S : SegreSetup l) :
    S.ptLToK .zero = .zero := rfl

lemma SegreSetup.ptLToK_some {l : T} (S : SegreSetup l)
    {x y : S.L} (h : (shortEF S.L S.data.A S.data.B).toAffine.Nonsingular x y) :
    have : (shortEF S.L S.data.A S.data.B).IsElliptic := S.isEllipticL
    have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
    S.ptLToK (.some x y h) =
      .some (algebraMap S.L K x) (algebraMap S.L K y)
        ((shortEF_nonsingular_iff S.data.A S.data.B _ _).mpr (by
          have he := (shortEF_nonsingular_iff S.data.A S.data.B x y).mp h
          have h1 := congrArg (IsScalarTower.toAlgHom ℚ S.L K) he
          simpa only [map_pow, map_add, map_mul, AlgHom.commutes,
            IsScalarTower.coe_toAlgHom'] using h1)) := rfl

lemma SegreSetup.ptL_map_K {l : T} (S : SegreSetup l) (P : S.DSub) :
    S.ptLToK (S.ptL P) = S.ptK P := by
  have : (shortEF S.L S.data.A S.data.B).IsElliptic := S.isEllipticL
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  rcases P with ⟨Pt, hPt⟩
  cases Pt with
  | zero =>
    change S.ptLToK .zero = .zero
    exact S.ptLToK_zero
  | some x y hns =>
    change S.ptLToK (.some _ _ _) = .some x y hns
    rw [S.ptLToK_some]
    rfl

lemma SegreSetup.toProjE_diff_L {l : T} (S : SegreSetup l) (P P' : S.DSub) (j : Fin 3) :
    algebraMap S.L K (toProjE (F := S.L) (A := S.data.A) (B := S.data.B) (S.ptL P - S.ptL P') j) =
      toProjE (F := K) (A := S.data.A) (B := S.data.B) (S.ptK P - S.ptK P') j := by
  have : (shortEF S.L S.data.A S.data.B).IsElliptic := S.isEllipticL
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  have hpm : S.ptLToK (S.ptL P - S.ptL P') = S.ptK P - S.ptK P' := by
    rw [map_sub, S.ptL_map_K P, S.ptL_map_K P']
  rw [← hpm]
  cases hR : S.ptL P - S.ptL P' with
  | zero =>
    rw [S.ptLToK_zero]
    fin_cases j <;> simp [toProjE]
  | some x y hns =>
    rw [S.ptLToK_some]
    fin_cases j <;> simp [toProjE]

def SegreSetup.phiD {l : T} (S : SegreSetup l)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    (shortEF K S.data.A S.data.B).toAffine.Point :=
  ∑ P : S.DSub, (Q - S.ptK P)

lemma SegreSetup.phiD_add {l : T} (S : SegreSetup l)
    (Q g : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.phiD (Q + g) = S.phiD Q + S.data.D.card • g := by
  dsimp only [SegreSetup.phiD]
  have h1 : ∀ P : S.DSub, (Q + g) - S.ptK P = (Q - S.ptK P) + g := fun P => by abel
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe]

lemma SegreSetup.gal_phiD {l : T} (S : SegreSetup l) (σ : K ≃ₐ[ℚ] K)
    (Q : (shortEF K S.data.A S.data.B).toAffine.Point) :
    S.galPtK σ (S.phiD Q) = S.phiD (S.galActK σ Q) := by
  have : Normal ℚ S.L := S.hL_norm
  let τ : S.L ≃ₐ[ℚ] S.L := σ.restrictNormal S.L
  dsimp only [SegreSetup.phiD]
  rw [map_sum]
  have h1 : ∑ P : S.DSub, S.galPtK σ (Q - S.ptK P) =
      ∑ P : S.DSub, (S.galActK σ Q - S.ptK (S.πD τ P)) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_sub, S.hπD_ptK σ P]
    dsimp only [SegreSetup.galActK]
    abel
  rw [h1]
  exact Fintype.sum_equiv (S.πD τ) _ _ fun _ => rfl

def SegreSetup.segreQuadPoly {l : T} (S : SegreSetup l) (P : S.DSub) (α β : S.Idx) :
    MvPolynomial S.Idx S.L :=
  MvPolynomial.X α * MvPolynomial.X β -
    MvPolynomial.X (Function.update α P (β P)) * MvPolynomial.X (Function.update β P (α P))

def SegreSetup.weierCubicPoly {l : T} (S : SegreSetup l) (P : S.DSub) (β : S.Idx) :
    MvPolynomial S.Idx S.L :=
  let w : Fin 3 → MvPolynomial S.Idx S.L := fun j => MvPolynomial.X (Function.update β P j)
  w 1 ^ 2 * w 2 - (w 0 ^ 3 + MvPolynomial.C (algebraMap ℚ S.L S.data.A) * w 0 * w 2 ^ 2 +
    MvPolynomial.C (algebraMap ℚ S.L S.data.B) * w 2 ^ 3)

def SegreSetup.diffCubicPoly {l : T} (S : SegreSetup l) (P P' : S.DSub) (β : S.Idx)
    (flag : Bool) (k : Fin 3) : MvPolynomial S.Idx S.L :=
  let wP : Fin 3 → MvPolynomial S.Idx S.L := fun j => MvPolynomial.X (Function.update β P j)
  let wP' : Fin 3 → MvPolynomial S.Idx S.L := fun j => MvPolynomial.X (Function.update β P' j)
  let c : Fin 3 → MvPolynomial S.Idx S.L :=
    fun j => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B) (S.ptL P - S.ptL P') j)
  let u : Fin 3 → MvPolynomial S.Idx S.L :=
    if flag then AddLaw2 S.data.A S.data.B wP c else AddLaw1 S.data.A S.data.B wP c
  match k with
  | ⟨0, _⟩ => u 0 * wP' 1 - u 1 * wP' 0
  | ⟨1, _⟩ => u 0 * wP' 2 - u 2 * wP' 0
  | ⟨2, _⟩ => u 1 * wP' 2 - u 2 * wP' 1

lemma SegreSetup.segreEqs_zero_iff_K {l : T} (S : SegreSetup l) (Z : S.Idx → K)
    (hZ : ∃ α₀, Z α₀ ≠ 0) :
    ((∀ P α β, MvPolynomial.aeval Z (S.segreQuadPoly P α β) = 0) ∧
      (∀ P β, MvPolynomial.aeval Z (S.weierCubicPoly P β) = 0) ∧
      (∀ P P' β flag k, MvPolynomial.aeval Z (S.diffCubicPoly P P' β flag k) = 0)) ↔
    ∃ (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K),
      c ≠ 0 ∧ Z = c • S.segrePt Q := by
  have : (shortEF K S.data.A S.data.B).IsElliptic := S.isEllipticK
  constructor
  · rintro ⟨hQuad, hWeier, hDiff⟩
    have hSeg : ∀ P α β, Z α * Z β = Z (Function.update α P (β P)) * Z (Function.update β P (α P)) := by
      intro P α β
      have h := hQuad P α β
      simp only [SegreSetup.segreQuadPoly, map_sub, map_mul, MvPolynomial.aeval_X, sub_eq_zero] at h
      exact h
    obtain ⟨v, c, hc, hv_ne, hZprod⟩ := segre_rank_one Z hZ hSeg
    have hexβ : ∀ P : S.DSub, ∃ j : Fin 3, v P j ≠ 0 := fun P => by
      rcases hv_ne P with h0 | h1 | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    let β₀ : S.Idx := fun P => (hexβ P).choose
    have hβ₀ : ∀ P : S.DSub, v P (β₀ P) ≠ 0 := fun P => (hexβ P).choose_spec
    have hw_eq : ∀ (P : S.DSub) (j : Fin 3),
        Z (Function.update β₀ P j) = (c * ∏ R ∈ Finset.univ.erase P, v R (β₀ R)) * v P j := by
      intro P j
      rw [hZprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
      have he : ∏ R ∈ Finset.univ.erase P, v R (Function.update β₀ P j R) =
          ∏ R ∈ Finset.univ.erase P, v R (β₀ R) :=
        Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
      rw [he]; ring
    have hcP_ne : ∀ P : S.DSub, c * ∏ R ∈ Finset.univ.erase P, v R (β₀ R) ≠ 0 := fun P =>
      mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun R _ => hβ₀ R)
    have hv_onE : ∀ P : S.DSub, OnE S.data.A S.data.B (v P) := by
      intro P
      refine ⟨hv_ne P, ?_⟩
      have hw := hWeier P β₀
      simp only [SegreSetup.weierCubicPoly, map_sub, map_add, map_mul, map_pow,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, hw_eq, sub_eq_zero] at hw
      have hQK : ∀ r : ℚ, algebraMap S.L K (algebraMap ℚ S.L r) = algebraMap ℚ K r := fun r =>
        RingHom.congr_fun (Subsingleton.elim ((algebraMap S.L K).comp (algebraMap ℚ S.L))
          (algebraMap ℚ K)) r
      rw [hQK S.data.A, hQK S.data.B] at hw
      set t := c * ∏ R ∈ Finset.univ.erase P, v R (β₀ R)
      have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 (hcP_ne P)
      apply mul_left_cancel₀ ht3
      linear_combination hw
    let Rpt : S.DSub → (shortEF K S.data.A S.data.B).toAffine.Point := fun P => ofProjE (v P) (hv_onE P)
    have hRdiff : ∀ P P' : S.DSub, Rpt P + (S.ptK P - S.ptK P') = Rpt P' := by
      intro P P'
      set tP := c * ∏ R ∈ Finset.univ.erase P, v R (β₀ R)
      set tP' := c * ∏ R ∈ Finset.univ.erase P', v R (β₀ R)
      have ht_ne : tP ^ 2 * tP' ≠ 0 := mul_ne_zero (pow_ne_zero 2 (hcP_ne P)) (hcP_ne P')
      have hsp : ∀ flag : Bool,
          SameProj3
            (if flag then AddLaw2 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))
              else AddLaw1 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P')))
            (v P') := by
        intro flag
        have hcomp : ∀ k : Fin 3,
            MvPolynomial.aeval Z (S.diffCubicPoly P P' β₀ flag k) = 0 := fun k => hDiff P P' β₀ flag k
        have heval : ∀ j : Fin 3,
            MvPolynomial.aeval Z
              ((if flag then
                AddLaw2 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β₀ P i))
                  (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                    (S.ptL P - S.ptL P') i))
                else
                AddLaw1 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β₀ P i))
                  (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                    (S.ptL P - S.ptL P') i))) j) =
              tP ^ 2 *
                ((if flag then AddLaw2 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))
                  else AddLaw1 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))) j) := by
          intro j
          cases flag
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [map_addLaw1 (MvPolynomial.aeval Z)]
            have harg1 : (fun i => MvPolynomial.aeval (R := S.L) Z (MvPolynomial.X (Function.update β₀ P i))) =
                tP • v P := funext fun i => by rw [MvPolynomial.aeval_X, hw_eq]; rfl
            have harg2 : (fun i => MvPolynomial.aeval Z
                (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                  (S.ptL P - S.ptL P') i))) = (1 : K) • toProjE (S.ptK P - S.ptK P') :=
              funext fun i => by simp [S.toProjE_diff_L P P' i]
            rw [harg1, harg2, addLaw1_smul]
            simp
          · simp only [↓reduceIte]
            rw [map_addLaw2 (MvPolynomial.aeval Z)]
            have harg1 : (fun i => MvPolynomial.aeval (R := S.L) Z (MvPolynomial.X (Function.update β₀ P i))) =
                tP • v P := funext fun i => by rw [MvPolynomial.aeval_X, hw_eq]; rfl
            have harg2 : (fun i => MvPolynomial.aeval Z
                (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                  (S.ptL P - S.ptL P') i))) = (1 : K) • toProjE (S.ptK P - S.ptK P') :=
              funext fun i => by simp [S.toProjE_diff_L P P' i]
            rw [harg1, harg2, addLaw2_smul]
            simp
        refine ⟨?_, ?_, ?_⟩
        · have hk := hcomp 0
          simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
            heval, hw_eq, sub_eq_zero] at hk
          apply mul_left_cancel₀ ht_ne
          linear_combination hk
        · have hk := hcomp 1
          simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
            heval, hw_eq, sub_eq_zero] at hk
          apply mul_left_cancel₀ ht_ne
          linear_combination hk
        · have hk := hcomp 2
          simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
            heval, hw_eq, sub_eq_zero] at hk
          apply mul_left_cancel₀ ht_ne
          linear_combination hk
      have h1 := (addLaw_complete S.hdisc (hv_onE P) (onE_toProjE (S.ptK P - S.ptK P')) (hv_onE P')).mp
        ⟨hsp false, hsp true⟩
      rwa [ofProjE_toProjE] at h1
    have hpos : 0 < S.data.D.card := by have := S.data.D_card; omega
    obtain ⟨P₀, hP₀⟩ := Finset.card_pos.mp hpos
    let P0 : S.DSub := ⟨P₀, hP₀⟩
    let Q : (shortEF K S.data.A S.data.B).toAffine.Point := Rpt P0 + S.ptK P0
    have hRQ : ∀ P : S.DSub, Rpt P = Q - S.ptK P := fun P => by
      have h := hRdiff P0 P
      dsimp only [Q]
      rw [← h]
      abel
    have hv_scale : ∀ P : S.DSub, ∃ lam : K, lam ≠ 0 ∧ v P = lam • toProjE (Q - S.ptK P) := fun P => by
      obtain ⟨lam, hlam, hveq⟩ := exists_scale_toProjE (v P) (hv_onE P)
      exact ⟨lam, hlam, by rwa [← hRQ P]⟩
    refine ⟨Q, c * ∏ P : S.DSub, (hv_scale P).choose,
      mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun P _ => (hv_scale P).choose_spec.1), ?_⟩
    funext α
    rw [hZprod α]
    simp only [Pi.smul_apply, smul_eq_mul, SegreSetup.segrePt]
    have hprod : ∏ P : S.DSub, v P (α P) =
        (∏ P : S.DSub, (hv_scale P).choose) *
          ∏ P : S.DSub, toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P) (α P) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P _ =>
        congrFun (hv_scale P).choose_spec.2 (α P)
    rw [hprod]
    ring
  · rintro ⟨Q, c, _, rfl⟩
    let v : S.DSub → Fin 3 → K := fun P => toProjE (Q - S.ptK P)
    have hZprod : ∀ α : S.Idx, (c • S.segrePt Q) α = c * ∏ P : S.DSub, v P (α P) := fun _ => rfl
    have hw_eq : ∀ (P : S.DSub) (β : S.Idx) (j : Fin 3),
        (c • S.segrePt Q) (Function.update β P j) =
          (c * ∏ R ∈ Finset.univ.erase P, v R (β R)) * v P j := by
      intro P β j
      rw [hZprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P), Function.update_self]
      have he : ∏ R ∈ Finset.univ.erase P, v R (Function.update β P j R) =
          ∏ R ∈ Finset.univ.erase P, v R (β R) :=
        Finset.prod_congr rfl fun R hR => by rw [Function.update_of_ne (Finset.mem_erase.mp hR).1]
      rw [he]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro P α β
      simp only [SegreSetup.segreQuadPoly, map_sub, map_mul, MvPolynomial.aeval_X, hZprod,
        sub_eq_zero]
      exact segre_rank_one_of_prod v c P α β
    · intro P β
      simp only [SegreSetup.weierCubicPoly, map_sub, map_add, map_mul, map_pow,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, hw_eq, sub_eq_zero]
      have hQK : ∀ r : ℚ, algebraMap S.L K (algebraMap ℚ S.L r) = algebraMap ℚ K r := fun r =>
        RingHom.congr_fun (Subsingleton.elim ((algebraMap S.L K).comp (algebraMap ℚ S.L))
          (algebraMap ℚ K)) r
      rw [hQK S.data.A, hQK S.data.B]
      have hon := (onE_toProjE (F := K) (A := S.data.A) (B := S.data.B) (Q - S.ptK P)).2
      linear_combination (c * ∏ R ∈ Finset.univ.erase P, v R (β R)) ^ 3 * hon
    · intro P P' β flag k
      set tP := c * ∏ R ∈ Finset.univ.erase P, v R (β R)
      set tP' := c * ∏ R ∈ Finset.univ.erase P', v R (β R)
      have heq_pt : ofProjE (F := K) (v P) (onE_toProjE _) +
          ofProjE (F := K) (toProjE (S.ptK P - S.ptK P')) (onE_toProjE _) =
          ofProjE (F := K) (v P') (onE_toProjE _) := by
        rw [ofProjE_toProjE, ofProjE_toProjE, ofProjE_toProjE]
        abel
      obtain ⟨hsp1, hsp2⟩ := (addLaw_complete S.hdisc (onE_toProjE _) (onE_toProjE _)
        (onE_toProjE _)).mpr heq_pt
      have heval : ∀ j : Fin 3,
          MvPolynomial.aeval (c • S.segrePt Q)
            ((if flag then
              AddLaw2 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β P i))
                (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                  (S.ptL P - S.ptL P') i))
              else
              AddLaw1 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β P i))
                (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                  (S.ptL P - S.ptL P') i))) j) =
            tP ^ 2 *
              ((if flag then AddLaw2 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))
                else AddLaw1 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))) j) := by
        intro j
        cases flag
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [map_addLaw1 (MvPolynomial.aeval (c • S.segrePt Q))]
          have harg1 : (fun i => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
              (MvPolynomial.X (Function.update β P i))) =
              tP • v P := funext fun i => by rw [MvPolynomial.aeval_X, hw_eq]; rfl
          have harg2 : (fun i => MvPolynomial.aeval (c • S.segrePt Q)
              (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                (S.ptL P - S.ptL P') i))) = (1 : K) • toProjE (S.ptK P - S.ptK P') :=
            funext fun i => by simp [S.toProjE_diff_L P P' i]
          rw [harg1, harg2, addLaw1_smul]
          simp
        · simp only [↓reduceIte]
          rw [map_addLaw2 (MvPolynomial.aeval (c • S.segrePt Q))]
          have harg1 : (fun i => MvPolynomial.aeval (R := S.L) (c • S.segrePt Q)
              (MvPolynomial.X (Function.update β P i))) =
              tP • v P := funext fun i => by rw [MvPolynomial.aeval_X, hw_eq]; rfl
          have harg2 : (fun i => MvPolynomial.aeval (c • S.segrePt Q)
              (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                (S.ptL P - S.ptL P') i))) = (1 : K) • toProjE (S.ptK P - S.ptK P') :=
            funext fun i => by simp [S.toProjE_diff_L P P' i]
          rw [harg1, harg2, addLaw2_smul]
          simp
      have hsp : SameProj3
          (if flag then AddLaw2 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))
            else AddLaw1 S.data.A S.data.B (v P) (toProjE (S.ptK P - S.ptK P'))) (v P') := by
        cases flag
        · exact hsp1
        · exact hsp2
      fin_cases k
      · simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
          heval, hw_eq, sub_eq_zero]
        linear_combination tP ^ 2 * tP' * hsp.1
      · simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
          heval, hw_eq, sub_eq_zero]
        linear_combination tP ^ 2 * tP' * hsp.2.1
      · simp only [SegreSetup.diffCubicPoly, map_sub, map_mul, MvPolynomial.aeval_X,
          heval, hw_eq, sub_eq_zero]
        linear_combination tP ^ 2 * tP' * hsp.2.2

lemma SegreSetup.buildEqs {l : T} (S : SegreSetup l) :
    ∃ eqs : List (MvPolynomial (Fin S.N) ℚ),
      (∀ g ∈ eqs, ∃ d : ℕ, 1 ≤ d ∧ g.IsHomogeneous d) ∧
      (∀ y : Fin S.N → K, (∃ i, y i ≠ 0) →
        ((∀ g ∈ eqs, MvPolynomial.aeval y g = 0) ↔
          ∃ (Q : (shortEF K S.data.A S.data.B).toAffine.Point) (c : K),
            c ≠ 0 ∧ y = c • S.psiPt Q)) ∧
      (∀ g ∈ eqs, MvPolynomial.map (algebraMap ℚ S.L) g ∈
        Submodule.span S.L {f : MvPolynomial (Fin S.N) S.L |
          ∃ (h : MvPolynomial S.Idx S.L) (τ : S.L ≃ₐ[ℚ] S.L),
            f = MvPolynomial.map τ.toRingHom (linSub S.M h) ∧
            ((∃ P α β, h = S.segreQuadPoly P α β) ∨
             (∃ P β, h = S.weierCubicPoly P β) ∨
             (∃ P P' β flag k, h = S.diffCubicPoly P P' β flag k))}) := by
  have : FiniteDimensional ℚ S.L := S.hL_fin
  have : Normal ℚ S.L := S.hL_norm
  have : IsGalois ℚ S.L := S.hL_gal
  let S2 : Finset (MvPolynomial (Fin S.N) S.L) :=
    Finset.univ.image (fun t : S.DSub × S.Idx × S.Idx => linSub S.M (S.segreQuadPoly t.1 t.2.1 t.2.2))
  let S3a : Finset (MvPolynomial (Fin S.N) S.L) :=
    Finset.univ.image (fun t : S.DSub × S.Idx => linSub S.M (S.weierCubicPoly t.1 t.2))
  let S3b : Finset (MvPolynomial (Fin S.N) S.L) :=
    Finset.univ.image (fun t : S.DSub × S.DSub × S.Idx × Bool × Fin 3 =>
      linSub S.M (S.diffCubicPoly t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
  let S3 : Finset (MvPolynomial (Fin S.N) S.L) := S3a ∪ S3b
  have hS2_hom : ∀ f ∈ S2, f.IsHomogeneous 2 := by
    intro f hf
    obtain ⟨⟨P, α, β⟩, _, rfl⟩ := Finset.mem_image.mp hf
    refine isHomogeneous_linSub S.M ?_
    exact ((MvPolynomial.isHomogeneous_X _ α).mul (MvPolynomial.isHomogeneous_X _ β)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))
  have hS3_hom : ∀ f ∈ S3, f.IsHomogeneous 3 := by
    intro f hf
    rcases Finset.mem_union.mp hf with hfa | hfb
    · obtain ⟨⟨P, β⟩, _, rfl⟩ := Finset.mem_image.mp hfa
      refine isHomogeneous_linSub S.M ?_
      have hX : ∀ j : Fin 3,
          (MvPolynomial.X (Function.update β P j) : MvPolynomial S.Idx S.L).IsHomogeneous 1 :=
        fun j => MvPolynomial.isHomogeneous_X _ _
      have t1 : (MvPolynomial.X (Function.update β P 1) ^ 2 *
          MvPolynomial.X (Function.update β P 2) : MvPolynomial S.Idx S.L).IsHomogeneous 3 :=
        (isHomog_pow (hX 1) 2).mul (hX 2)
      have t2 : (MvPolynomial.X (Function.update β P 0) ^ 3 : MvPolynomial S.Idx S.L).IsHomogeneous 3 :=
        isHomog_pow (hX 0) 3
      have t3 : (MvPolynomial.C (algebraMap ℚ S.L S.data.A) * MvPolynomial.X (Function.update β P 0) *
          MvPolynomial.X (Function.update β P 2) ^ 2 : MvPolynomial S.Idx S.L).IsHomogeneous 3 :=
        (isHomog_mul_left (MvPolynomial.isHomogeneous_C _ _) (hX 0)).mul (isHomog_pow (hX 2) 2)
      have t4 : (MvPolynomial.C (algebraMap ℚ S.L S.data.B) *
          MvPolynomial.X (Function.update β P 2) ^ 3 : MvPolynomial S.Idx S.L).IsHomogeneous 3 :=
        isHomog_mul_left (MvPolynomial.isHomogeneous_C _ _) (isHomog_pow (hX 2) 3)
      exact t1.sub ((t2.add t3).add t4)
    · obtain ⟨⟨P, P', β, flag, k⟩, _, rfl⟩ := Finset.mem_image.mp hfb
      refine isHomogeneous_linSub S.M ?_
      have hX : ∀ Q j, (MvPolynomial.X (Function.update β Q j) : MvPolynomial S.Idx S.L).IsHomogeneous 1 :=
        fun Q j => MvPolynomial.isHomogeneous_X _ _
      have hC : ∀ j, (MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
          (S.ptL P - S.ptL P') j) : MvPolynomial S.Idx S.L).IsHomogeneous 0 :=
        fun j => MvPolynomial.isHomogeneous_C _ _
      have hu : ∀ j : Fin 3,
          ((if flag then AddLaw2 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β P i))
              (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                (S.ptL P - S.ptL P') i))
            else AddLaw1 S.data.A S.data.B (fun i => MvPolynomial.X (Function.update β P i))
              (fun i => MvPolynomial.C (toProjE (F := S.L) (A := S.data.A) (B := S.data.B)
                (S.ptL P - S.ptL P') i))) j).IsHomogeneous 2 := by
        intro j
        cases flag
        · simpa using addLaw1_isHomogeneous S.data.A S.data.B (hX P) hC j
        · simpa using addLaw2_isHomogeneous S.data.A S.data.B (hX P) hC j
      fin_cases k
      · exact ((hu 0).mul (hX P' 1)).sub ((hu 1).mul (hX P' 0))
      · exact ((hu 0).mul (hX P' 2)).sub ((hu 2).mul (hX P' 0))
      · exact ((hu 1).mul (hX P' 2)).sub ((hu 2).mul (hX P' 1))
  obtain ⟨B2, hB2_mem, hB2_span⟩ := mvpoly_homog_descent S2 hS2_hom
  obtain ⟨B3, hB3_mem, hB3_span⟩ := mvpoly_homog_descent S3 hS3_hom
  let eqs : List (MvPolynomial (Fin S.N) ℚ) := B2 ++ B3
  let WAll : Submodule S.L (MvPolynomial (Fin S.N) S.L) :=
    Submodule.span S.L {f : MvPolynomial (Fin S.N) S.L |
      ∃ (h : MvPolynomial S.Idx S.L) (τ : S.L ≃ₐ[ℚ] S.L),
        f = MvPolynomial.map τ.toRingHom (linSub S.M h) ∧
        ((∃ P α β, h = S.segreQuadPoly P α β) ∨
         (∃ P β, h = S.weierCubicPoly P β) ∨
         (∃ P P' β flag k, h = S.diffCubicPoly P P' β flag k))}
  have hmem_WAll : ∀ g ∈ eqs, MvPolynomial.map (algebraMap ℚ S.L) g ∈ WAll := by
    intro g hg
    rcases List.mem_append.mp hg with hg2 | hg3
    · refine Submodule.span_mono ?_ (hB2_mem g hg2).1
      rintro _ ⟨f, hf, τ, rfl⟩
      obtain ⟨⟨P, α, β⟩, _, rfl⟩ := Finset.mem_image.mp hf
      exact ⟨_, τ, rfl, Or.inl ⟨P, α, β, rfl⟩⟩
    · refine Submodule.span_mono ?_ (hB3_mem g hg3).1
      rintro _ ⟨f, hf, τ, rfl⟩
      rcases Finset.mem_union.mp hf with hfa | hfb
      · obtain ⟨⟨P, β⟩, _, rfl⟩ := Finset.mem_image.mp hfa
        exact ⟨_, τ, rfl, Or.inr (Or.inl ⟨P, β, rfl⟩)⟩
      · obtain ⟨⟨P, P', β, flag, k⟩, _, rfl⟩ := Finset.mem_image.mp hfb
        exact ⟨_, τ, rfl, Or.inr (Or.inr ⟨P, P', β, flag, k, rfl⟩)⟩
  refine ⟨eqs, ?_, ?_, hmem_WAll⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg2 | hg3
    · exact ⟨2, by omega, (hB2_mem g hg2).2⟩
    · exact ⟨3, by omega, (hB3_mem g hg3).2⟩
  · intro y hy_ne
    have hmap_ev : ∀ g : MvPolynomial (Fin S.N) ℚ,
        MvPolynomial.aeval y (MvPolynomial.map (algebraMap ℚ S.L) g) = MvPolynomial.aeval y g := fun g => by
      rw [MvPolynomial.aeval_map_algebraMap]
    constructor
    · intro hyeqs
      have hallSpan : ∀ p ∈ Submodule.span S.L {p : MvPolynomial (Fin S.N) S.L |
          ∃ g ∈ eqs, p = MvPolynomial.map (algebraMap ℚ S.L) g},
          MvPolynomial.aeval y p = 0 := by
        intro p hp
        induction hp using Submodule.span_induction with
        | mem q hq =>
          obtain ⟨g, hg, rfl⟩ := hq
          rw [hmap_ev, hyeqs g hg]
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul c a _ ha => rw [map_smul, ha, smul_zero]
      have hallS : ∀ f ∈ S2 ∪ S3, MvPolynomial.aeval y f = 0 := by
        intro f hf
        apply hallSpan f
        rcases Finset.mem_union.mp hf with hf2 | hf3
        · refine Submodule.span_mono ?_ (hB2_span f hf2)
          rintro _ ⟨g, hg, rfl⟩; exact ⟨g, List.mem_append_left _ hg, rfl⟩
        · refine Submodule.span_mono ?_ (hB3_span f hf3)
          rintro _ ⟨g, hg, rfl⟩; exact ⟨g, List.mem_append_right _ hg, rfl⟩
      have hMy_ne : ∃ α : S.Idx, S.applyM y α ≠ 0 := by
        by_contra h0
        push Not at h0
        have hz : S.applyM y = 0 := funext h0
        have hy0 : y = 0 := by
          rw [← S.applyMinv_applyM y, hz]
          funext j; simp [SegreSetup.applyMinv]
        obtain ⟨i, hi⟩ := hy_ne
        exact hi (congrFun hy0 i)
      have hiff := (S.segreEqs_zero_iff_K (S.applyM y) hMy_ne).mp
      obtain ⟨Q, c, hc, hMy_eq⟩ := hiff ⟨
        fun P α β => by
          have h := hallS _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(P, α, β), Finset.mem_univ _, rfl⟩))
          rwa [aeval_linSub] at h,
        fun P β => by
          have h := hallS _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(P, β), Finset.mem_univ _, rfl⟩)))
          rwa [aeval_linSub] at h,
        fun P P' β flag k => by
          have h := hallS _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(P, P', β, flag, k), Finset.mem_univ _, rfl⟩)))
          rwa [aeval_linSub] at h⟩
      refine ⟨Q, c, hc, ?_⟩
      rw [← S.applyMinv_applyM y, hMy_eq, S.applyMinv_smul]
      rfl
    · rintro ⟨Q, c, hc, rfl⟩ g hg
      rw [← hmap_ev]
      have hW_zero : ∀ p ∈ WAll, MvPolynomial.aeval (c • S.psiPt Q) p = 0 := by
        intro p hp
        induction hp using Submodule.span_induction with
        | mem f hf =>
          obtain ⟨h, τ, rfl, hcases⟩ := hf
          let σ : K ≃ₐ[ℚ] K := τ.liftNormal K
          have hστ : ∀ a : S.L, σ (a : K) = (τ a : K) := fun a =>
            AlgEquiv.liftNormal_commutes τ K a
          rw [aeval_map_gal_K τ σ hστ]
          have hy_conj : (fun i => σ.symm ((c • S.psiPt Q) i)) =
              σ.symm c • S.psiPt (S.galActK σ.symm Q) := by
            funext i
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            congr 1
            exact congrFun (S.gal_psiPt σ.symm Q) i
          rw [hy_conj, aeval_linSub]
          have hM_conj : (fun α => ∑ j : Fin S.N, algebraMap S.L K (S.M α j) *
              (σ.symm c • S.psiPt (S.galActK σ.symm Q)) j) =
              σ.symm c • S.segrePt (S.galActK σ.symm Q) := by
            change S.applyM (σ.symm c • S.psiPt (S.galActK σ.symm Q)) = _
            rw [S.applyM_smul, S.applyM_psiPt]
          rw [hM_conj]
          have hne' : ∃ α, (σ.symm c • S.segrePt (S.galActK σ.symm Q)) α ≠ 0 := by
            obtain ⟨α, hα⟩ := S.segrePt_ne_zero (S.galActK σ.symm Q)
            exact ⟨α, mul_ne_zero ((map_ne_zero σ.symm).mpr hc) hα⟩
          have hzero := (S.segreEqs_zero_iff_K _ hne').mpr
            ⟨S.galActK σ.symm Q, σ.symm c, (map_ne_zero σ.symm).mpr hc, rfl⟩
          have hh0 : MvPolynomial.aeval (σ.symm c • S.segrePt (S.galActK σ.symm Q)) h = 0 := by
            rcases hcases with ⟨P, α, β, rfl⟩ | ⟨P, β, rfl⟩ | ⟨P, P', β, flag, k, rfl⟩
            · exact hzero.1 P α β
            · exact hzero.2.1 P β
            · exact hzero.2.2 P P' β flag k
          rw [hh0, map_zero]
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul r a _ ha => rw [map_smul, ha, smul_zero]
      exact hW_zero _ (hmem_WAll g hg)

end SegreModelConstruction

end Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel
