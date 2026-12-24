import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_AddLaw
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_Branches12
import Conjectures.CenterManuscripts.SystemAlgebraicDecision

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

open Polynomial MvPolynomial WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open HilbertExactEvaluation HilbertRationalCodec

noncomputable def embedN (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.rename (fun i : Fin n => (i : ℕ))

noncomputable def toFinN (n : ℕ) (p : Poly) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (fun i : ℕ => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) (SystemOps.P p)

lemma P_restrictN_eq (n : ℕ) (p : Poly) :
    SystemOps.P (restrictN n p) = embedN n (toFinN n p) := by
  unfold restrictN toFinN embedN
  rw [SystemOps.substEq, MvPolynomial.rename_eq_aeval, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  by_cases hi : i < n
  · rw [dite_eq_left hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      P_varP, MvPolynomial.aeval_X]
    rfl
  · rw [dite_eq_right hi, List.getD_eq_default _ _ (by simp; omega), SystemOps.nil, map_zero]

lemma aeval_restrictN_fin {F : Type*} [CommSemiring F] [Algebra ℚ F]
    (x : ℕ → F) (n : ℕ) (p : Poly) :
    MvPolynomial.aeval x (SystemOps.P (restrictN n p)) =
      MvPolynomial.aeval (fun i : Fin n => x i.1) (toFinN n p) := by
  rw [P_restrictN_eq, embedN, MvPolynomial.aeval_rename]
  rfl

lemma toFinN_of_embedN {n : ℕ} {p : Poly} {g : MvPolynomial (Fin n) ℚ}
    (h : SystemOps.P p = embedN n g) : toFinN n p = g := by
  unfold toFinN
  rw [h, embedN, MvPolynomial.aeval_rename]
  have hfn : ((fun i : ℕ => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) ℚ) else 0) ∘
      fun i : Fin n => (i : ℕ)) = MvPolynomial.X := by
    funext i
    simp [i.2]
  rw [hfn, MvPolynomial.aeval_X_left_apply]

lemma exists_poly_of_mv (n : ℕ) (g : MvPolynomial (Fin n) ℚ) :
    ∃ p : Poly, toFinN n p = g := by
  obtain ⟨p, hp⟩ := SystemOps.surj (embedN n g)
  exact ⟨p, toFinN_of_embedN hp⟩

lemma aeval_map_fin_K {n : ℕ} (z : Fin n → ℚ) (g : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (fun i => algebraMap ℚ K (z i)) g =
      algebraMap ℚ K (MvPolynomial.aeval z g) := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
  change MvPolynomial.eval₂ (algebraMap ℚ K) (fun i => algebraMap ℚ K (z i)) g =
    algebraMap ℚ K (MvPolynomial.eval₂ (RingHom.id ℚ) z g)
  have h := MvPolynomial.hom_eval₂ g (RingHom.id ℚ) (algebraMap ℚ K) z
  rw [RingHom.comp_id] at h
  exact h.symm

lemma fin_append_eq_of_nat {F : Type*} (N : ℕ) (x : ℕ → F) :
    (fun k : Fin (3 + N) => x k.1) =
      Fin.append (fun j : Fin 3 => x j.1) (fun j : Fin N => x (3 + j.1)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

lemma sameProj3_symm {F : Type*} [CommRing F] {P Q : Fin 3 → F}
    (h : SameProj3 P Q) : SameProj3 Q P := by
  rcases h with ⟨h01, h02, h12⟩
  exact ⟨by linear_combination -h01, by linear_combination -h02, by linear_combination -h12⟩

lemma sameProj3_trans_left {F : Type*} [Field F] {U V W : Fin 3 → F}
    (hU : U 0 ≠ 0 ∨ U 1 ≠ 0 ∨ U 2 ≠ 0) (h1 : SameProj3 U V) (h2 : SameProj3 U W) :
    SameProj3 V W := by
  rcases h1 with ⟨a01, a02, a12⟩
  rcases h2 with ⟨b01, b02, b12⟩
  have hpair : ∀ i j : Fin 3, V i * W j = V j * W i := by
    have hUV : ∀ i j : Fin 3, U i * V j = U j * V i := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals first | exact a01 | exact a02 | exact a12 | exact a01.symm | exact a02.symm | exact a12.symm
    have hUW : ∀ i j : Fin 3, U i * W j = U j * W i := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals first | exact b01 | exact b02 | exact b12 | exact b01.symm | exact b02.symm | exact b12.symm
    have hex : ∃ a : Fin 3, U a ≠ 0 := by
      rcases hU with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨a, ha⟩ := hex
    intro i j
    have ha2 : U a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    apply mul_left_cancel₀ ha2
    have e1 := hUV a i
    have e2 := hUW a j
    have e3 := hUV a j
    have e4 := hUW a i
    linear_combination U a * W j * e1 + U i * V a * e2 - U a * W i * e3 - U j * V a * e4
  exact ⟨hpair 0 1, hpair 0 2, hpair 1 2⟩

lemma sameProj3_toProjE_ofProjE {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic] {P : Fin 3 → F} (hP : OnE A B P) :
    SameProj3 (toProjE (ofProjE P hP)) P := by
  unfold ofProjE
  split_ifs with hz
  · have hP0 : P 0 = 0 := by
      have h := hP.2
      rw [hz] at h
      simp only [mul_zero, zero_pow (by decide : 3 ≠ 0), sq, add_zero] at h
      exact eq_zero_of_pow_eq_zero h.symm
    refine ⟨?_, ?_, ?_⟩ <;> simp [toProjE, hz, hP0]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [toProjE, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · field_simp
    · field_simp
    · field_simp

lemma ofProjE_eq_of_sameProj3 {F : Type*} [Field F] [Algebra ℚ F] [DecidableEq F]
    {A B : ℚ} [(shortEF F A B).IsElliptic] {P Q : Fin 3 → F}
    (hP : OnE A B P) (hQ : OnE A B Q) (h : SameProj3 P Q) :
    ofProjE P hP = ofProjE Q hQ := by
  rcases h with ⟨h01, h02, h12⟩
  have hPQ : ∀ i j : Fin 3, P i * Q j = P j * Q i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
  have hexP : ∃ a : Fin 3, P a ≠ 0 := by
    rcases hP.1 with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  have hexQ : ∃ b : Fin 3, Q b ≠ 0 := by
    rcases hQ.1 with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  obtain ⟨a, ha⟩ := hexP
  obtain ⟨b, hb⟩ := hexQ
  have hQa : Q a ≠ 0 := by
    intro hza
    have hmul : P a * Q b = 0 := by rw [hPQ a b, hza, mul_zero]
    exact mul_ne_zero ha hb hmul
  set c : F := Q a / P a
  have hc : c ≠ 0 := div_ne_zero hQa ha
  have hsm : Q = c • P := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, c]
    field_simp
    linear_combination hPQ a j
  exact (ofProjE_smul hc hP (hsm.symm ▸ hQ)).symm.trans (ofProjE_congr hsm.symm _ hQ)

lemma onE_map_K {A B : ℚ} {v : Fin 3 → ℚ} (hv : OnE A B v) :
    OnE (F := K) A B (fun j => algebraMap ℚ K (v j)) := by
  refine ⟨?_, ?_⟩
  · rcases hv.1 with h | h | h
    · exact Or.inl ((map_ne_zero (algebraMap ℚ K)).mpr h)
    · exact Or.inr (Or.inl ((map_ne_zero (algebraMap ℚ K)).mpr h))
    · exact Or.inr (Or.inr ((map_ne_zero (algebraMap ℚ K)).mpr h))
  · have h := congrArg (algebraMap ℚ K) hv.2
    simpa only [map_mul, map_pow, map_add, Algebra.algebraMap_self, RingHom.id_apply] using h

lemma addLaw1_map_K (A B : ℚ) (P Q : Fin 3 → ℚ) :
    AddLaw1 (F := K) A B (fun j => algebraMap ℚ K (P j)) (fun j => algebraMap ℚ K (Q j)) =
      fun j => algebraMap ℚ K (AddLaw1 (F := ℚ) A B P Q j) := by
  ext i
  fin_cases i <;>
    simp only [AddLaw1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_add, map_sub, map_mul, map_pow, map_ofNat, Algebra.algebraMap_self, RingHom.id_apply]

lemma addLaw2_map_K (A B : ℚ) (P Q : Fin 3 → ℚ) :
    AddLaw2 (F := K) A B (fun j => algebraMap ℚ K (P j)) (fun j => algebraMap ℚ K (Q j)) =
      fun j => algebraMap ℚ K (AddLaw2 (F := ℚ) A B P Q j) := by
  ext i
  fin_cases i <;>
    simp only [AddLaw2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, Algebra.algebraMap_self,
      RingHom.id_apply]

lemma sameProj3_map_K_iff (P Q : Fin 3 → ℚ) :
    SameProj3 (fun j => algebraMap ℚ K (P j)) (fun j => algebraMap ℚ K (Q j)) ↔
      SameProj3 P Q := by
  have hinj := (algebraMap ℚ K).injective
  simp only [SameProj3, ← map_mul, hinj.eq_iff]

lemma isElliptic_shortEF_rat {A B : ℚ} [h : (shortE A B).IsElliptic] :
    (shortEF ℚ A B).IsElliptic := h

noncomputable def mapPt {A B : ℚ} [DecidableEq K]
    [(shortE A B).IsElliptic] [(shortEF K A B).IsElliptic]
    (P : (shortE A B).toAffine.Point) : (shortEF K A B).toAffine.Point :=
  letI : (shortEF ℚ A B).IsElliptic := isElliptic_shortEF_rat
  ofProjE (F := K) (fun j => algebraMap ℚ K (toProjE (F := ℚ) P j))
    (onE_map_K (onE_toProjE (F := ℚ) P))

lemma mapPt_ofProjE {A B : ℚ} [DecidableEq K]
    [(shortE A B).IsElliptic] [(shortEF K A B).IsElliptic]
    {v : Fin 3 → ℚ} (hv : OnE A B v) :
    let _ : (shortEF ℚ A B).IsElliptic := isElliptic_shortEF_rat
    mapPt (ofProjE (F := ℚ) v hv) =
      ofProjE (F := K) (fun j => algebraMap ℚ K (v j)) (onE_map_K hv) := by
  let _ : (shortEF ℚ A B).IsElliptic := isElliptic_shortEF_rat
  unfold mapPt
  apply ofProjE_eq_of_sameProj3
  rw [sameProj3_map_K_iff]
  exact sameProj3_toProjE_ofProjE hv

lemma mapPt_zero {A B : ℚ} [DecidableEq K]
    [(shortE A B).IsElliptic] [(shortEF K A B).IsElliptic] :
    mapPt (A := A) (B := B) (0 : (shortE A B).toAffine.Point) = 0 := by
  unfold mapPt
  have h1 : (fun j : Fin 3 => algebraMap ℚ K (toProjE (F := ℚ) (0 : (shortE A B).toAffine.Point) j)) =
      toProjE (F := K) (0 : (shortEF K A B).toAffine.Point) := by
    ext i
    fin_cases i <;> simp [toProjE]
  exact (ofProjE_congr h1 _ (onE_toProjE 0)).trans (ofProjE_toProjE 0)

lemma mapPt_add {A B : ℚ} [DecidableEq K]
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [(shortE A B).IsElliptic] [(shortEF K A B).IsElliptic]
    (P Q : (shortE A B).toAffine.Point) :
    mapPt (P + Q) = mapPt P + mapPt Q := by
  let _ : (shortEF ℚ A B).IsElliptic := isElliptic_shortEF_rat
  let P' : (shortEF ℚ A B).toAffine.Point := P
  let Q' : (shortEF ℚ A B).toAffine.Point := Q
  have h1 : ofProjE (F := ℚ) (toProjE P') (onE_toProjE P') +
      ofProjE (F := ℚ) (toProjE Q') (onE_toProjE Q') =
      ofProjE (F := ℚ) (toProjE (P' + Q')) (onE_toProjE (P' + Q')) := by
    rw [ofProjE_toProjE P', ofProjE_toProjE Q', ofProjE_toProjE (P' + Q')]
  obtain ⟨hs1, hs2⟩ := (addLaw_complete hdisc (onE_toProjE P') (onE_toProjE Q') (onE_toProjE (P' + Q'))).mpr h1
  have hk1 : SameProj3
      (AddLaw1 (F := K) A B (fun j => algebraMap ℚ K (toProjE P' j)) (fun j => algebraMap ℚ K (toProjE Q' j)))
      (fun j => algebraMap ℚ K (toProjE (P' + Q') j)) := by
    rw [addLaw1_map_K, sameProj3_map_K_iff]
    exact hs1
  have hk2 : SameProj3
      (AddLaw2 (F := K) A B (fun j => algebraMap ℚ K (toProjE P' j)) (fun j => algebraMap ℚ K (toProjE Q' j)))
      (fun j => algebraMap ℚ K (toProjE (P' + Q') j)) := by
    rw [addLaw2_map_K, sameProj3_map_K_iff]
    exact hs2
  exact ((addLaw_complete (F := K) hdisc
    (onE_map_K (onE_toProjE P')) (onE_map_K (onE_toProjE Q')) (onE_map_K (onE_toProjE (P' + Q')))).mp
    ⟨hk1, hk2⟩).symm

lemma mapPt_nsmul {A B : ℚ} [DecidableEq K]
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [(shortE A B).IsElliptic] [(shortEF K A B).IsElliptic]
    (m : ℕ) (P : (shortE A B).toAffine.Point) :
    mapPt (m • P) = m • mapPt P := by
  induction m with
  | zero => simp [mapPt_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, mapPt_add hdisc, ih]

lemma mapPt_injective {A B : ℚ} [DecidableEq K]
    [(shortE A B).IsElliptic] [(shortEF K A B).IsElliptic] :
    Function.Injective (mapPt (A := A) (B := B)) := by
  let _ : (shortEF ℚ A B).IsElliptic := isElliptic_shortEF_rat
  intro P Q hPQ
  let P' : (shortEF ℚ A B).toAffine.Point := P
  let Q' : (shortEF ℚ A B).toAffine.Point := Q
  have h1 : SameProj3 (toProjE (mapPt P)) (fun j => algebraMap ℚ K (toProjE P' j)) :=
    sameProj3_toProjE_ofProjE (onE_map_K (onE_toProjE P'))
  have h2 : SameProj3 (toProjE (mapPt Q)) (fun j => algebraMap ℚ K (toProjE Q' j)) :=
    sameProj3_toProjE_ofProjE (onE_map_K (onE_toProjE Q'))
  rw [hPQ] at h1
  have h3 : SameProj3 (fun j => algebraMap ℚ K (toProjE P' j))
      (fun j => algebraMap ℚ K (toProjE Q' j)) :=
    sameProj3_trans_left (onE_toProjE (mapPt Q)).1 h1 h2
  have h4 : SameProj3 (toProjE P') (toProjE Q') := (sameProj3_map_K_iff _ _).mp h3
  change P' = Q'
  rw [← ofProjE_toProjE P', ← ofProjE_toProjE Q']
  exact ofProjE_eq_of_sameProj3 (onE_toProjE P') (onE_toProjE Q') h4

noncomputable def optToProjK (p : Option (ℚ × ℚ)) : Fin 3 → K :=
  match p with
  | none => ![0, 1, 0]
  | some u => ![algebraMap ℚ K u.1, algebraMap ℚ K u.2, 1]

lemma optToProjK_toOpt {A B : ℚ} (P : (shortE A B).toAffine.Point) :
    optToProjK (toOpt P) = fun j => algebraMap ℚ K (toProjE (F := ℚ) P j) := by
  cases P with
  | zero =>
    ext i
    fin_cases i <;> simp [optToProjK, toOpt, toProjE]
  | some x y hns =>
    ext i
    fin_cases i <;> simp [optToProjK, toOpt, toProjE]

structure NoBWitness (l : T) : Type where
  A : ℚ
  B : ℚ
  m : ℕ
  N : ℕ
  isElliptic : (shortE A B).IsElliptic
  hm : 1 ≤ m
  hN : 1 ≤ N
  eqs : List (MvPolynomial (Fin N) ℚ)
  mapToC : Fin N → MvPolynomial (Fin 2) ℚ
  phiPatches : List (Fin 3 → MvPolynomial (Fin N) ℚ)
  actPatches : List (Fin N → MvPolynomial (Fin (3 + N)) ℚ)
  scale_eqs : ∀ (t : K) (z : Fin N → K),
    t ≠ 0 → (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
    ∀ g ∈ eqs, MvPolynomial.aeval (t • z) g = 0
  map_lands : ∀ u : Fin 2 → K,
    MvPolynomial.aeval u (q l) = 0 →
    ∀ g ∈ eqs, MvPolynomial.aeval (fun i => MvPolynomial.aeval u (mapToC i)) g = 0
  map_nonempty : ∃ u : Fin 2 → K,
    MvPolynomial.aeval u (q l) = 0 ∧ ∃ i : Fin N, MvPolynomial.aeval u (mapToC i) ≠ 0
  phi_cover : ∀ z : Fin N → K,
    (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
    ∃ p ∈ phiPatches, ∃ j : Fin 3, MvPolynomial.aeval z (p j) ≠ 0
  phi_target : ∀ z : Fin N → K,
    (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
    ∀ p ∈ phiPatches,
      (MvPolynomial.aeval z (p 1)) ^ 2 * MvPolynomial.aeval z (p 2) =
        (MvPolynomial.aeval z (p 0)) ^ 3 +
        algebraMap ℚ K A * MvPolynomial.aeval z (p 0) * (MvPolynomial.aeval z (p 2)) ^ 2 +
        algebraMap ℚ K B * (MvPolynomial.aeval z (p 2)) ^ 3
  phi_compat : ∀ (t : K) (z : Fin N → K),
    t ≠ 0 → (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
    ∀ p₁ ∈ phiPatches, ∀ p₂ ∈ phiPatches,
      SameProj3 (fun j => MvPolynomial.aeval z (p₁ j))
        (fun j => MvPolynomial.aeval (t • z) (p₂ j))
  act_cover : ∀ (e : Fin 3 → K) (z : Fin N → K),
    OnE A B e → (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
    ∃ h ∈ actPatches, ∃ i : Fin N, MvPolynomial.aeval (Fin.append e z) (h i) ≠ 0
  act_target : ∀ (e : Fin 3 → K) (z : Fin N → K),
    OnE A B e → (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
    ∀ h ∈ actPatches, ∀ g ∈ eqs,
      MvPolynomial.aeval (fun i => MvPolynomial.aeval (Fin.append e z) (h i)) g = 0
  act_equiv : ∀ [DecidableEq K],
    letI : (shortEF K A B).IsElliptic :=
      isElliptic_shortEF A B ((isElliptic_shortE_iff A B).mp isElliptic)
    ∀ p₁ ∈ phiPatches, ∀ h ∈ actPatches, ∀ p₂ ∈ phiPatches,
      ∀ (e : Fin 3 → K) (z : Fin N → K),
        (he : OnE A B e) → (∃ i, z i ≠ 0) → (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) →
        (hp₁ : OnE A B (fun j => MvPolynomial.aeval z (p₁ j))) →
        (∃ i, MvPolynomial.aeval (Fin.append e z) (h i) ≠ 0) →
        (hp₂ : OnE A B (fun j =>
          MvPolynomial.aeval (fun i => MvPolynomial.aeval (Fin.append e z) (h i)) (p₂ j))) →
        ofProjE (fun j =>
          MvPolynomial.aeval (fun i => MvPolynomial.aeval (Fin.append e z) (h i)) (p₂ j)) hp₂ =
          ofProjE (fun j => MvPolynomial.aeval z (p₁ j)) hp₁ + m • ofProjE e he
  fibers_finite : ∀ (P : (shortE A B).toAffine.Point) (k : Fin N),
    {z : Fin N → K | z k = 1 ∧ (∀ g ∈ eqs, MvPolynomial.aeval z g = 0) ∧
      ∀ p ∈ phiPatches, SameProj3 (fun j => MvPolynomial.aeval z (p j))
        (optToProjK (toOpt P))}.Finite
  no_rat_points : ∀ z : Fin N → ℚ,
    (∃ i, z i ≠ 0) → ¬ ∀ g ∈ eqs, MvPolynomial.aeval z g = 0

def NoBSpec (l : T) : Prop := Nonempty (NoBWitness l)

abbrev NoBCert :=
  ((ℚ × ℚ) × (ℕ × ℕ)) ×
  ((List Poly × List Poly) × (List TriplePoly × List (List Poly))) ×
  List (Option (ℚ × ℚ) × List (List DenseIntPoly))

def optToTripleF : Option (ℚ × ℚ) → TriplePoly
  | none => (constInt 0, constInt 1, constInt 0)
  | some u => (constFrac (fromRatF u.1), constFrac (fromRatF u.2), constInt 1)

lemma computable_optToTripleF : Computable optToTripleF := by
  have hsome : Computable (fun s : Option (ℚ × ℚ) × (ℚ × ℚ) =>
      (constFrac (fromRatF s.2.1), constFrac (fromRatF s.2.2), constInt 1)) :=
    ((prim_constFrac.to_comp.comp (computable_fromRatF.comp (Computable.fst.comp Computable.snd))).pair
      ((prim_constFrac.to_comp.comp (computable_fromRatF.comp (Computable.snd.comp Computable.snd))).pair
        (Computable.const (constInt 1)))).of_eq fun _ => rfl
  have h1 : Computable (fun p : Option (ℚ × ℚ) =>
      Option.casesOn (motive := fun _ => TriplePoly) p
        (constInt 0, constInt 1, constInt 0)
        (fun u => (constFrac (fromRatF u.1), constFrac (fromRatF u.2), constInt 1))) :=
    Computable.option_casesOn Computable.id
      (Computable.const (constInt 0, constInt 1, constInt 0)) hsome
  exact h1.of_eq fun p => by cases p <;> rfl

lemma evalTriple_optToTripleF (x : ℕ → K) (p : Option (ℚ × ℚ)) :
    evalTriple x (optToTripleF p) = optToProjK p := by
  cases p with
  | none =>
    ext i
    fin_cases i <;> simp [optToTripleF, optToProjK, evalTriple, P_constInt]
  | some u =>
    have h1 := fromRatF_den_ne_zero u.1
    have h2 := fromRatF_den_ne_zero u.2
    ext i
    fin_cases i <;> simp [optToTripleF, optToProjK, evalTriple, P_constFrac h1, P_constFrac h2,
      P_constInt, value_fromRatF]

lemma evalTriple_optToTripleF_rat (x : ℕ → ℚ) {A B : ℚ} (P : (shortE A B).toAffine.Point) :
    evalTriple x (optToTripleF (toOpt P)) = toProjE (F := ℚ) P := by
  cases P with
  | zero =>
    ext i
    fin_cases i <;> simp [optToTripleF, toOpt, toProjE, evalTriple, P_constInt]
  | some u v hns =>
    have h1 := fromRatF_den_ne_zero u
    have h2 := fromRatF_den_ne_zero v
    ext i
    fin_cases i <;> simp [optToTripleF, toOpt, toProjE, evalTriple, P_constFrac h1, P_constFrac h2,
      P_constInt, value_fromRatF]

lemma computable_onCurve :
    Computable (fun s : (ℚ × ℚ) × Option (ℚ × ℚ) => onCurve s.1.1 s.1.2 s.2) := by
  let α := (ℚ × ℚ) × Option (ℚ × ℚ)
  have hsome : Computable (fun s : α × (ℚ × ℚ) =>
      decide (fracEq (mul (fromRatF s.2.2) (fromRatF s.2.2))
        (add (add (pow (fromRatF s.2.1) 3) (mul (fromRatF s.1.1.1) (fromRatF s.2.1)))
          (fromRatF s.1.1.2)))) := by
    have hfA : Computable (fun s : α × (ℚ × ℚ) => fromRatF s.1.1.1) :=
      computable_fromRatF.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hfB : Computable (fun s : α × (ℚ × ℚ) => fromRatF s.1.1.2) :=
      computable_fromRatF.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hfx : Computable (fun s : α × (ℚ × ℚ) => fromRatF s.2.1) :=
      computable_fromRatF.comp (Computable.fst.comp Computable.snd)
    have hfy : Computable (fun s : α × (ℚ × ℚ) => fromRatF s.2.2) :=
      computable_fromRatF.comp (Computable.snd.comp Computable.snd)
    have hlhs : Computable (fun s : α × (ℚ × ℚ) => mul (fromRatF s.2.2) (fromRatF s.2.2)) :=
      (prim_mul.to_comp.comp hfy hfy).of_eq fun _ => rfl
    have h1 : Computable (fun s : α × (ℚ × ℚ) => pow (fromRatF s.2.1) 3) :=
      (prim_pow.to_comp.comp hfx (Computable.const 3)).of_eq fun _ => rfl
    have h2 : Computable (fun s : α × (ℚ × ℚ) => mul (fromRatF s.1.1.1) (fromRatF s.2.1)) :=
      (prim_mul.to_comp.comp hfA hfx).of_eq fun _ => rfl
    have hrhs : Computable (fun s : α × (ℚ × ℚ) =>
        add (add (pow (fromRatF s.2.1) 3) (mul (fromRatF s.1.1.1) (fromRatF s.2.1)))
          (fromRatF s.1.1.2)) :=
      (prim_add.to_comp.comp ((prim_add.to_comp.comp h1 h2).of_eq fun _ => rfl) hfB).of_eq
        fun _ => rfl
    exact (prim_fracEq.decide.to_comp.comp hlhs hrhs).of_eq fun _ => rfl
  have h1 : Computable (fun s : α =>
      Option.casesOn (motive := fun _ => Bool) s.2 true
        (fun u => decide (fracEq (mul (fromRatF u.2) (fromRatF u.2))
          (add (add (pow (fromRatF u.1) 3) (mul (fromRatF s.1.1) (fromRatF u.1)))
            (fromRatF s.1.2))))) :=
    Computable.option_casesOn Computable.snd (Computable.const true) hsome
  refine h1.of_eq fun s => ?_
  rcases s with ⟨⟨A, B⟩, p⟩
  cases p with
  | none => rfl
  | some u =>
    rcases u with ⟨x, y⟩
    dsimp only [onCurve]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hA := fromRatF_den_ne_zero A
    have hB := fromRatF_den_ne_zero B
    have hx := fromRatF_den_ne_zero x
    have hy := fromRatF_den_ne_zero y
    obtain ⟨hp3d, hp3v⟩ := pow_spec (fromRatF x) hx 3
    have hmd : (mul (fromRatF A) (fromRatF x)).2 ≠ 0 := Nat.mul_ne_zero hA hx
    have had : (add (pow (fromRatF x) 3) (mul (fromRatF A) (fromRatF x))).2 ≠ 0 :=
      Nat.mul_ne_zero hp3d hmd
    have hvd : (add (add (pow (fromRatF x) 3) (mul (fromRatF A) (fromRatF x)))
        (fromRatF B)).2 ≠ 0 := Nat.mul_ne_zero had hB
    rw [fracEq_iff _ _ (Nat.mul_ne_zero hy hy) hvd, value_mul _ _ hy hy,
      value_add _ _ had hB, value_add _ _ hp3d hmd, hp3v, value_mul _ _ hA hx,
      value_fromRatF, value_fromRatF, value_fromRatF, value_fromRatF, sq]

def varList (offset N : ℕ) : List Poly :=
  (List.range N).map (fun i => varP (offset + i))

lemma prim_varList : Primrec₂ varList :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (prim_varP.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂

def sysScaleEq (N : ℕ) (eqs : List Poly) (g : Poly) : List Poly :=
  eqs ++
    [subP (mulP (varP N) (varP (N + 1))) SystemOps.one,
     nonzeroEq (N + 2) (varList 0 N),
     subP (mulP (varP (2 * N + 2)) (scaleVars N N g)) SystemOps.one]

lemma prim_sysScaleEq :
    Primrec (fun s : (ℕ × List Poly) × Poly => sysScaleEq s.1.1 s.1.2 s.2) := by
  let α := (ℕ × List Poly) × Poly
  have hN : Primrec (fun s : α => s.1.1) := Primrec.fst.comp Primrec.fst
  have heqs : Primrec (fun s : α => s.1.2) := Primrec.snd.comp Primrec.fst
  have hg : Primrec (fun s : α => s.2) := Primrec.snd
  have ht : Primrec (fun s : α => subP (mulP (varP s.1.1) (varP (s.1.1 + 1))) SystemOps.one) :=
    (prim_subP.comp
      ((prim_mulP.comp (prim_varP.comp hN)
        (prim_varP.comp (Primrec.nat_add.comp hN (Primrec.const 1)))).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hnz : Primrec (fun s : α => nonzeroEq (s.1.1 + 2) (varList 0 s.1.1)) :=
    (prim_nonzeroEq.comp (Primrec.nat_add.comp hN (Primrec.const 2))
      ((prim_varList.comp (Primrec.const 0) hN).of_eq fun _ => rfl)).of_eq fun _ => rfl
  have hsc : Primrec (fun s : α => scaleVars s.1.1 s.1.1 s.2) :=
    (prim_scaleVars.comp ((hN.pair hN).pair hg)).of_eq fun _ => rfl
  have hrab : Primrec (fun s : α =>
      subP (mulP (varP (2 * s.1.1 + 2)) (scaleVars s.1.1 s.1.1 s.2)) SystemOps.one) :=
    (prim_subP.comp
      ((prim_mulP.comp
        (prim_varP.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 2))) hsc).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : α => [subP (mulP (varP (2 * s.1.1 + 2)) (scaleVars s.1.1 s.1.1 s.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp hrab (Primrec.const [])).of_eq fun _ => rfl
  have hl2 : Primrec (fun s : α => nonzeroEq (s.1.1 + 2) (varList 0 s.1.1) ::
      [subP (mulP (varP (2 * s.1.1 + 2)) (scaleVars s.1.1 s.1.1 s.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp hnz hl1).of_eq fun _ => rfl
  have hl3 : Primrec (fun s : α => subP (mulP (varP s.1.1) (varP (s.1.1 + 1))) SystemOps.one ::
      nonzeroEq (s.1.1 + 2) (varList 0 s.1.1) ::
      [subP (mulP (varP (2 * s.1.1 + 2)) (scaleVars s.1.1 s.1.1 s.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp ht hl2).of_eq fun _ => rfl
  refine (Primrec.list_append.comp heqs hl3).of_eq fun s => ?_
  dsimp only [sysScaleEq]

def sysMapLands (pl : Poly) (mapToC : List Poly) (g : Poly) : List Poly :=
  [pl, subP (mulP (varP 2) (SystemOps.subAll mapToC g)) SystemOps.one]

lemma prim_sysMapLands :
    Primrec (fun s : (Poly × List Poly) × Poly => sysMapLands s.1.1 s.1.2 s.2) := by
  let α := (Poly × List Poly) × Poly
  have hsub : Primrec (fun s : α => SystemOps.subAll s.1.2 s.2) :=
    (SystemOps.subAllP.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).of_eq fun _ => rfl
  have h2 : Primrec (fun s : α => subP (mulP (varP 2) (SystemOps.subAll s.1.2 s.2)) SystemOps.one) :=
    (prim_subP.comp ((prim_mulP.comp (Primrec.const (varP 2)) hsub).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : α => [subP (mulP (varP 2) (SystemOps.subAll s.1.2 s.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp h2 (Primrec.const [])).of_eq fun _ => rfl
  refine (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) hl1).of_eq fun s => ?_
  dsimp only [sysMapLands]

def sysMapNonempty (pl : Poly) (mapToC : List Poly) : List Poly :=
  [pl, nonzeroEq 2 mapToC]

lemma prim_sysMapNonempty : Primrec₂ sysMapNonempty := by
  have hnz : Primrec (fun s : Poly × List Poly => nonzeroEq 2 s.2) :=
    (prim_nonzeroEq.comp (Primrec.const 2) Primrec.snd).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : Poly × List Poly => [nonzeroEq 2 s.2]) :=
    (Primrec.list_cons.comp hnz (Primrec.const [])).of_eq fun _ => rfl
  have h : Primrec (fun s : Poly × List Poly => sysMapNonempty s.1 s.2) :=
    (Primrec.list_cons.comp Primrec.fst hl1).of_eq fun _ => rfl
  exact h.to₂

def sysPhiCover (N : ℕ) (eqs : List Poly) (phiPatches : List TriplePoly) : List Poly :=
  eqs ++ [nonzeroEq N (varList 0 N)] ++ phiPatches.flatMap (fun p => [p.1, p.2.1, p.2.2])

lemma prim_sysPhiCover :
    Primrec (fun s : (ℕ × List Poly) × List TriplePoly => sysPhiCover s.1.1 s.1.2 s.2) := by
  let α := (ℕ × List Poly) × List TriplePoly
  have hN : Primrec (fun s : α => s.1.1) := Primrec.fst.comp Primrec.fst
  have heqs : Primrec (fun s : α => s.1.2) := Primrec.snd.comp Primrec.fst
  have hnz : Primrec (fun s : α => [nonzeroEq s.1.1 (varList 0 s.1.1)]) :=
    (Primrec.list_cons.comp
      ((prim_nonzeroEq.comp hN ((prim_varList.comp (Primrec.const 0) hN).of_eq fun _ => rfl)).of_eq
        fun _ => rfl)
      (Primrec.const [])).of_eq fun _ => rfl
  have hflat : Primrec (fun s : α => s.2.flatMap (fun p => [p.1, p.2.1, p.2.2])) := by
    have hbody : Primrec (fun z : α × TriplePoly => [z.2.1, z.2.2.1, z.2.2.2]) := by
      have hp1 : Primrec (fun z : α × TriplePoly => z.2.1) := Primrec.fst.comp Primrec.snd
      have hp2 : Primrec (fun z : α × TriplePoly => z.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hp3 : Primrec (fun z : α × TriplePoly => z.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have l1 : Primrec (fun z : α × TriplePoly => [z.2.2.2]) :=
        (Primrec.list_cons.comp hp3 (Primrec.const [])).of_eq fun _ => rfl
      have l2 : Primrec (fun z : α × TriplePoly => [z.2.2.1, z.2.2.2]) :=
        (Primrec.list_cons.comp hp2 l1).of_eq fun _ => rfl
      exact (Primrec.list_cons.comp hp1 l2).of_eq fun _ => rfl
    exact (Primrec.list_flatMap Primrec.snd hbody.to₂).of_eq fun _ => rfl
  have h1 : Primrec (fun s : α => s.1.2 ++ [nonzeroEq s.1.1 (varList 0 s.1.1)]) :=
    (Primrec.list_append.comp heqs hnz).of_eq fun _ => rfl
  refine (Primrec.list_append.comp h1 hflat).of_eq fun s => ?_
  dsimp only [sysPhiCover]

def sysPhiTarget (fA fB : Fraction) (N : ℕ) (eqs : List Poly) (p : TriplePoly) : List Poly :=
  eqs ++
    [nonzeroEq N (varList 0 N),
     subP (mulP (varP (2 * N)) (weierProjEq fA fB p)) SystemOps.one]

lemma prim_sysPhiTarget :
    Primrec (fun s : ((Fraction × Fraction) × (ℕ × List Poly)) × TriplePoly =>
      sysPhiTarget s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2) := by
  let α := ((Fraction × Fraction) × (ℕ × List Poly)) × TriplePoly
  have hAB : Primrec (fun s : α => s.1.1) := Primrec.fst.comp Primrec.fst
  have hN : Primrec (fun s : α => s.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have heqs : Primrec (fun s : α => s.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hnz : Primrec (fun s : α => nonzeroEq s.1.2.1 (varList 0 s.1.2.1)) :=
    (prim_nonzeroEq.comp hN ((prim_varList.comp (Primrec.const 0) hN).of_eq fun _ => rfl)).of_eq
      fun _ => rfl
  have hwp : Primrec (fun s : α => weierProjEq s.1.1.1 s.1.1.2 s.2) :=
    (prim_weierProjEq.comp (hAB.pair Primrec.snd)).of_eq fun _ => rfl
  have hrab : Primrec (fun s : α =>
      subP (mulP (varP (2 * s.1.2.1)) (weierProjEq s.1.1.1 s.1.1.2 s.2)) SystemOps.one) :=
    (prim_subP.comp
      ((prim_mulP.comp (prim_varP.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)) hwp).of_eq
        fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : α =>
      [subP (mulP (varP (2 * s.1.2.1)) (weierProjEq s.1.1.1 s.1.1.2 s.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp hrab (Primrec.const [])).of_eq fun _ => rfl
  have hl2 : Primrec (fun s : α => nonzeroEq s.1.2.1 (varList 0 s.1.2.1) ::
      [subP (mulP (varP (2 * s.1.2.1)) (weierProjEq s.1.1.1 s.1.1.2 s.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp hnz hl1).of_eq fun _ => rfl
  refine (Primrec.list_append.comp heqs hl2).of_eq fun s => ?_
  dsimp only [sysPhiTarget]

def phiCompatMinors (N : ℕ) (p₁ p₂ : TriplePoly) : List Poly :=
  sameProj3Polys p₁ (scaleVars N N p₂.1, scaleVars N N p₂.2.1, scaleVars N N p₂.2.2)

lemma prim_phiCompatMinors :
    Primrec (fun s : ℕ × TriplePoly × TriplePoly => phiCompatMinors s.1 s.2.1 s.2.2) := by
  let α := ℕ × TriplePoly × TriplePoly
  have hN : Primrec (fun s : α => s.1) := Primrec.fst
  have hp₁ : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hs1 : Primrec (fun s : α => scaleVars s.1 s.1 s.2.2.1) :=
    (prim_scaleVars.comp ((hN.pair hN).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).of_eq
      fun _ => rfl
  have hs2 : Primrec (fun s : α => scaleVars s.1 s.1 s.2.2.2.1) :=
    (prim_scaleVars.comp ((hN.pair hN).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl
  have hs3 : Primrec (fun s : α => scaleVars s.1 s.1 s.2.2.2.2) :=
    (prim_scaleVars.comp ((hN.pair hN).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl
  have hsc : Primrec (fun s : α =>
      (scaleVars s.1 s.1 s.2.2.1, scaleVars s.1 s.1 s.2.2.2.1, scaleVars s.1 s.1 s.2.2.2.2)) :=
    (hs1.pair (hs2.pair hs3)).of_eq fun _ => rfl
  refine (prim_sameProj3Polys.comp hp₁ hsc).of_eq fun s => ?_
  dsimp only [phiCompatMinors]

def sysPhiCompat (N : ℕ) (eqs : List Poly) (mPoly : Poly) : List Poly :=
  eqs ++
    [subP (mulP (varP N) (varP (N + 1))) SystemOps.one,
     nonzeroEq (N + 2) (varList 0 N),
     subP (mulP (varP (2 * N + 2)) mPoly) SystemOps.one]

lemma prim_sysPhiCompat :
    Primrec (fun s : (ℕ × List Poly) × Poly => sysPhiCompat s.1.1 s.1.2 s.2) := by
  let α := (ℕ × List Poly) × Poly
  have hN : Primrec (fun s : α => s.1.1) := Primrec.fst.comp Primrec.fst
  have heqs : Primrec (fun s : α => s.1.2) := Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun s : α => s.2) := Primrec.snd
  have ht : Primrec (fun s : α => subP (mulP (varP s.1.1) (varP (s.1.1 + 1))) SystemOps.one) :=
    (prim_subP.comp
      ((prim_mulP.comp (prim_varP.comp hN)
        (prim_varP.comp (Primrec.nat_add.comp hN (Primrec.const 1)))).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hnz : Primrec (fun s : α => nonzeroEq (s.1.1 + 2) (varList 0 s.1.1)) :=
    (prim_nonzeroEq.comp (Primrec.nat_add.comp hN (Primrec.const 2))
      ((prim_varList.comp (Primrec.const 0) hN).of_eq fun _ => rfl)).of_eq fun _ => rfl
  have hrab : Primrec (fun s : α => subP (mulP (varP (2 * s.1.1 + 2)) s.2) SystemOps.one) :=
    (prim_subP.comp
      ((prim_mulP.comp
        (prim_varP.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 2))) hm).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : α => [subP (mulP (varP (2 * s.1.1 + 2)) s.2) SystemOps.one]) :=
    (Primrec.list_cons.comp hrab (Primrec.const [])).of_eq fun _ => rfl
  have hl2 : Primrec (fun s : α => nonzeroEq (s.1.1 + 2) (varList 0 s.1.1) ::
      [subP (mulP (varP (2 * s.1.1 + 2)) s.2) SystemOps.one]) :=
    (Primrec.list_cons.comp hnz hl1).of_eq fun _ => rfl
  have hl3 : Primrec (fun s : α => subP (mulP (varP s.1.1) (varP (s.1.1 + 1))) SystemOps.one ::
      nonzeroEq (s.1.1 + 2) (varList 0 s.1.1) ::
      [subP (mulP (varP (2 * s.1.1 + 2)) s.2) SystemOps.one]) :=
    (Primrec.list_cons.comp ht hl2).of_eq fun _ => rfl
  refine (Primrec.list_append.comp heqs hl3).of_eq fun s => ?_
  dsimp only [sysPhiCompat]

def actBaseEqs (fA fB : Fraction) (N : ℕ) (eqs : List Poly) : List Poly :=
  [weierProjEq fA fB (varP 0, varP 1, varP 2),
   nonzeroEq (3 + N) [varP 0, varP 1, varP 2],
   nonzeroEq (6 + N) (varList 3 N)] ++ eqs.map (shiftN 3 N)

lemma prim_actBaseEqs :
    Primrec (fun s : (Fraction × Fraction) × (ℕ × List Poly) =>
      actBaseEqs s.1.1 s.1.2 s.2.1 s.2.2) := by
  let α := (Fraction × Fraction) × (ℕ × List Poly)
  have hN : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have heqs : Primrec (fun s : α => s.2.2) := Primrec.snd.comp Primrec.snd
  have hw : Primrec (fun s : α => weierProjEq s.1.1 s.1.2 (varP 0, varP 1, varP 2)) :=
    (prim_weierProjEq.comp (Primrec.fst.pair (Primrec.const (varP 0, varP 1, varP 2)))).of_eq
      fun _ => rfl
  have hnz1 : Primrec (fun s : α => nonzeroEq (3 + s.2.1) [varP 0, varP 1, varP 2]) :=
    (prim_nonzeroEq.comp (Primrec.nat_add.comp (Primrec.const 3) hN)
      (Primrec.const [varP 0, varP 1, varP 2])).of_eq fun _ => rfl
  have hnz2 : Primrec (fun s : α => nonzeroEq (6 + s.2.1) (varList 3 s.2.1)) :=
    (prim_nonzeroEq.comp (Primrec.nat_add.comp (Primrec.const 6) hN)
      ((prim_varList.comp (Primrec.const 3) hN).of_eq fun _ => rfl)).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : α => [nonzeroEq (6 + s.2.1) (varList 3 s.2.1)]) :=
    (Primrec.list_cons.comp hnz2 (Primrec.const [])).of_eq fun _ => rfl
  have hl2 : Primrec (fun s : α => nonzeroEq (3 + s.2.1) [varP 0, varP 1, varP 2] ::
      [nonzeroEq (6 + s.2.1) (varList 3 s.2.1)]) :=
    (Primrec.list_cons.comp hnz1 hl1).of_eq fun _ => rfl
  have hl3 : Primrec (fun s : α => weierProjEq s.1.1 s.1.2 (varP 0, varP 1, varP 2) ::
      nonzeroEq (3 + s.2.1) [varP 0, varP 1, varP 2] ::
      [nonzeroEq (6 + s.2.1) (varList 3 s.2.1)]) :=
    (Primrec.list_cons.comp hw hl2).of_eq fun _ => rfl
  have hsh : Primrec (fun s : α => s.2.2.map (shiftN 3 s.2.1)) :=
    (Primrec.list_map heqs
      ((prim_shiftN.comp (((Primrec.const 3).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        Primrec.snd)).of_eq fun _ => rfl).to₂).of_eq fun _ => rfl
  refine (Primrec.list_append.comp hl3 hsh).of_eq fun s => ?_
  dsimp only [actBaseEqs]

def sysActCover (fA fB : Fraction) (N : ℕ) (eqs : List Poly) (actPatches : List (List Poly)) :
    List Poly :=
  actBaseEqs fA fB N eqs ++ actPatches.flatMap id

lemma prim_sysActCover :
    Primrec (fun s : ((Fraction × Fraction) × (ℕ × List Poly)) × List (List Poly) =>
      sysActCover s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2) := by
  let α := ((Fraction × Fraction) × (ℕ × List Poly)) × List (List Poly)
  have hb : Primrec (fun s : α => actBaseEqs s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2) :=
    (prim_actBaseEqs.comp Primrec.fst).of_eq fun _ => rfl
  have hfl : Primrec (fun s : α => s.2.flatMap id) :=
    (Primrec.list_flatMap Primrec.snd Primrec.snd.to₂).of_eq fun _ => rfl
  refine (Primrec.list_append.comp hb hfl).of_eq fun s => ?_
  dsimp only [sysActCover]

def sysActTarget (fA fB : Fraction) (N : ℕ) (eqs : List Poly) (h : List Poly) (g : Poly) :
    List Poly :=
  actBaseEqs fA fB N eqs ++
    [subP (mulP (varP (6 + 2 * N)) (SystemOps.subAll h g)) SystemOps.one]

lemma prim_sysActTarget :
    Primrec (fun s : ((Fraction × Fraction) × (ℕ × List Poly)) × (List Poly × Poly) =>
      sysActTarget s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2.1 s.2.2) := by
  let α := ((Fraction × Fraction) × (ℕ × List Poly)) × (List Poly × Poly)
  have hN : Primrec (fun s : α => s.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun s : α => actBaseEqs s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2) :=
    (prim_actBaseEqs.comp Primrec.fst).of_eq fun _ => rfl
  have hsub : Primrec (fun s : α => SystemOps.subAll s.2.1 s.2.2) :=
    (SystemOps.subAllP.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).of_eq
      fun _ => rfl
  have hrab : Primrec (fun s : α =>
      subP (mulP (varP (6 + 2 * s.1.2.1)) (SystemOps.subAll s.2.1 s.2.2)) SystemOps.one) :=
    (prim_subP.comp
      ((prim_mulP.comp
        (prim_varP.comp (Primrec.nat_add.comp (Primrec.const 6)
          (Primrec.nat_mul.comp (Primrec.const 2) hN))) hsub).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
  have hl1 : Primrec (fun s : α =>
      [subP (mulP (varP (6 + 2 * s.1.2.1)) (SystemOps.subAll s.2.1 s.2.2)) SystemOps.one]) :=
    (Primrec.list_cons.comp hrab (Primrec.const [])).of_eq fun _ => rfl
  refine (Primrec.list_append.comp hb hl1).of_eq fun s => ?_
  dsimp only [sysActTarget]

def actEquivSystems (fA fB : Fraction) (m N : ℕ) (eqs : List Poly)
    (p₁ : TriplePoly) (h : List Poly) (p₂ : TriplePoly) : List (List Poly) :=
  let p₁z : TriplePoly := (shiftN 3 N p₁.1, shiftN 3 N p₁.2.1, shiftN 3 N p₁.2.2)
  let p₂h : TriplePoly := (SystemOps.subAll h p₂.1, SystemOps.subAll h p₂.2.1, SystemOps.subAll h p₂.2.2)
  let chain := mulChainSys fA fB m (12 + 3 * N) (varP 0, varP 1, varP 2)
  let baseEqs :=
    actBaseEqs fA fB N eqs ++
    [nonzeroEq (6 + 2 * N) [p₁z.1, p₁z.2.1, p₁z.2.2],
     nonzeroEq (9 + 2 * N) h,
     nonzeroEq (9 + 3 * N) [p₂h.1, p₂h.2.1, p₂h.2.2]] ++
    chain.1
  let minors :=
    sameProj3Polys (addLaw1Poly fA fB p₁z chain.2.1) p₂h ++
    sameProj3Polys (addLaw2Poly fA fB p₁z chain.2.1) p₂h
  minors.map (fun mPoly => baseEqs ++ [subP (mulP (varP chain.2.2) mPoly) SystemOps.one])

lemma prim_actEquivSystems :
    Primrec (fun s : (((Fraction × Fraction) × (ℕ × ℕ)) × List Poly) ×
        (TriplePoly × List Poly × TriplePoly) =>
      actEquivSystems s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2.1 s.2.2.1 s.2.2.2) := by
  let α := (((Fraction × Fraction) × (ℕ × ℕ)) × List Poly) × (TriplePoly × List Poly × TriplePoly)
  have hAB : Primrec (fun s : α => s.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun s : α => s.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hN : Primrec (fun s : α => s.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have heqs : Primrec (fun s : α => s.1.2) := Primrec.snd.comp Primrec.fst
  have hp₁ : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hh : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp₂ : Primrec (fun s : α => s.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hp₁z1 : Primrec (fun s : α => shiftN 3 s.1.1.2.2 s.2.1.1) :=
    (prim_shiftN.comp (((Primrec.const 3).pair hN).pair (Primrec.fst.comp hp₁))).of_eq fun _ => rfl
  have hp₁z2 : Primrec (fun s : α => shiftN 3 s.1.1.2.2 s.2.1.2.1) :=
    (prim_shiftN.comp (((Primrec.const 3).pair hN).pair
      (Primrec.fst.comp (Primrec.snd.comp hp₁)))).of_eq fun _ => rfl
  have hp₁z3 : Primrec (fun s : α => shiftN 3 s.1.1.2.2 s.2.1.2.2) :=
    (prim_shiftN.comp (((Primrec.const 3).pair hN).pair
      (Primrec.snd.comp (Primrec.snd.comp hp₁)))).of_eq fun _ => rfl
  have hp₁z : Primrec (fun s : α =>
      (shiftN 3 s.1.1.2.2 s.2.1.1, shiftN 3 s.1.1.2.2 s.2.1.2.1, shiftN 3 s.1.1.2.2 s.2.1.2.2)) :=
    (hp₁z1.pair (hp₁z2.pair hp₁z3)).of_eq fun _ => rfl
  have hp₂h1 : Primrec (fun s : α => SystemOps.subAll s.2.2.1 s.2.2.2.1) :=
    (SystemOps.subAllP.comp hh (Primrec.fst.comp hp₂)).of_eq fun _ => rfl
  have hp₂h2 : Primrec (fun s : α => SystemOps.subAll s.2.2.1 s.2.2.2.2.1) :=
    (SystemOps.subAllP.comp hh (Primrec.fst.comp (Primrec.snd.comp hp₂))).of_eq fun _ => rfl
  have hp₂h3 : Primrec (fun s : α => SystemOps.subAll s.2.2.1 s.2.2.2.2.2) :=
    (SystemOps.subAllP.comp hh (Primrec.snd.comp (Primrec.snd.comp hp₂))).of_eq fun _ => rfl
  have hp₂h : Primrec (fun s : α =>
      (SystemOps.subAll s.2.2.1 s.2.2.2.1, SystemOps.subAll s.2.2.1 s.2.2.2.2.1,
        SystemOps.subAll s.2.2.1 s.2.2.2.2.2)) :=
    (hp₂h1.pair (hp₂h2.pair hp₂h3)).of_eq fun _ => rfl
  have hbaseV : Primrec (fun s : α => 12 + 3 * s.1.1.2.2) :=
    (Primrec.nat_add.comp (Primrec.const 12) (Primrec.nat_mul.comp (Primrec.const 3) hN)).of_eq
      fun _ => rfl
  have hchain : Primrec (fun s : α =>
      mulChainSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 (12 + 3 * s.1.1.2.2) (varP 0, varP 1, varP 2)) :=
    (prim_mulChainSys.comp ((hAB.pair (hm.pair hbaseV)).pair
      (Primrec.const (varP 0, varP 1, varP 2)))).of_eq fun _ => rfl
  have hactB : Primrec (fun s : α => actBaseEqs s.1.1.1.1 s.1.1.1.2 s.1.1.2.2 s.1.2) :=
    (prim_actBaseEqs.comp (hAB.pair (hN.pair heqs))).of_eq fun _ => rfl
  have hp₁zL : Primrec (fun s : α =>
      [shiftN 3 s.1.1.2.2 s.2.1.1, shiftN 3 s.1.1.2.2 s.2.1.2.1, shiftN 3 s.1.1.2.2 s.2.1.2.2]) :=
    (Primrec.list_cons.comp hp₁z1
      ((Primrec.list_cons.comp hp₁z2
        ((Primrec.list_cons.comp hp₁z3 (Primrec.const [])).of_eq fun _ => rfl)).of_eq
        fun _ => rfl)).of_eq fun _ => rfl
  have hp₂hL : Primrec (fun s : α =>
      [SystemOps.subAll s.2.2.1 s.2.2.2.1, SystemOps.subAll s.2.2.1 s.2.2.2.2.1,
        SystemOps.subAll s.2.2.1 s.2.2.2.2.2]) :=
    (Primrec.list_cons.comp hp₂h1
      ((Primrec.list_cons.comp hp₂h2
        ((Primrec.list_cons.comp hp₂h3 (Primrec.const [])).of_eq fun _ => rfl)).of_eq
        fun _ => rfl)).of_eq fun _ => rfl
  have hnz3 : Primrec (fun s : α =>
      nonzeroEq (6 + 2 * s.1.1.2.2)
        [shiftN 3 s.1.1.2.2 s.2.1.1, shiftN 3 s.1.1.2.2 s.2.1.2.1, shiftN 3 s.1.1.2.2 s.2.1.2.2]) :=
    (prim_nonzeroEq.comp
      (Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 2) hN))
      hp₁zL).of_eq fun _ => rfl
  have hnz4 : Primrec (fun s : α => nonzeroEq (9 + 2 * s.1.1.2.2) s.2.2.1) :=
    (prim_nonzeroEq.comp
      (Primrec.nat_add.comp (Primrec.const 9) (Primrec.nat_mul.comp (Primrec.const 2) hN))
      hh).of_eq fun _ => rfl
  have hnz5 : Primrec (fun s : α =>
      nonzeroEq (9 + 3 * s.1.1.2.2)
        [SystemOps.subAll s.2.2.1 s.2.2.2.1, SystemOps.subAll s.2.2.1 s.2.2.2.2.1,
          SystemOps.subAll s.2.2.1 s.2.2.2.2.2]) :=
    (prim_nonzeroEq.comp
      (Primrec.nat_add.comp (Primrec.const 9) (Primrec.nat_mul.comp (Primrec.const 3) hN))
      hp₂hL).of_eq fun _ => rfl
  have hnzList : Primrec (fun s : α =>
      [nonzeroEq (6 + 2 * s.1.1.2.2)
          [shiftN 3 s.1.1.2.2 s.2.1.1, shiftN 3 s.1.1.2.2 s.2.1.2.1, shiftN 3 s.1.1.2.2 s.2.1.2.2],
       nonzeroEq (9 + 2 * s.1.1.2.2) s.2.2.1,
       nonzeroEq (9 + 3 * s.1.1.2.2)
          [SystemOps.subAll s.2.2.1 s.2.2.2.1, SystemOps.subAll s.2.2.1 s.2.2.2.2.1,
            SystemOps.subAll s.2.2.1 s.2.2.2.2.2]]) :=
    (Primrec.list_cons.comp hnz3
      ((Primrec.list_cons.comp hnz4
        ((Primrec.list_cons.comp hnz5 (Primrec.const [])).of_eq fun _ => rfl)).of_eq
        fun _ => rfl)).of_eq fun _ => rfl
  have hbaseEqs : Primrec (fun s : α =>
      actBaseEqs s.1.1.1.1 s.1.1.1.2 s.1.1.2.2 s.1.2 ++
      [nonzeroEq (6 + 2 * s.1.1.2.2)
          [shiftN 3 s.1.1.2.2 s.2.1.1, shiftN 3 s.1.1.2.2 s.2.1.2.1, shiftN 3 s.1.1.2.2 s.2.1.2.2],
       nonzeroEq (9 + 2 * s.1.1.2.2) s.2.2.1,
       nonzeroEq (9 + 3 * s.1.1.2.2)
          [SystemOps.subAll s.2.2.1 s.2.2.2.1, SystemOps.subAll s.2.2.1 s.2.2.2.2.1,
            SystemOps.subAll s.2.2.1 s.2.2.2.2.2]] ++
      (mulChainSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 (12 + 3 * s.1.1.2.2) (varP 0, varP 1, varP 2)).1) :=
    (Primrec.list_append.comp
      ((Primrec.list_append.comp hactB hnzList).of_eq fun _ => rfl)
      (Primrec.fst.comp hchain)).of_eq fun _ => rfl
  have hGm : Primrec (fun s : α =>
      (mulChainSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 (12 + 3 * s.1.1.2.2) (varP 0, varP 1, varP 2)).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hchain)
  have hnextV : Primrec (fun s : α =>
      (mulChainSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 (12 + 3 * s.1.1.2.2) (varP 0, varP 1, varP 2)).2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hchain)
  have hal1 := (prim_addLaw1Poly.comp (hAB.pair (hp₁z.pair hGm))).of_eq fun _ => rfl
  have hal2 := (prim_addLaw2Poly.comp (hAB.pair (hp₁z.pair hGm))).of_eq fun _ => rfl
  have hmin1 := (prim_sameProj3Polys.comp hal1 hp₂h).of_eq fun _ => rfl
  have hmin2 := (prim_sameProj3Polys.comp hal2 hp₂h).of_eq fun _ => rfl
  have hminors := (Primrec.list_append.comp hmin1 hmin2).of_eq fun _ => rfl
  have hmapBody : Primrec₂ (fun (s : α) (mPoly : Poly) =>
      actBaseEqs s.1.1.1.1 s.1.1.1.2 s.1.1.2.2 s.1.2 ++
      [nonzeroEq (6 + 2 * s.1.1.2.2)
          [shiftN 3 s.1.1.2.2 s.2.1.1, shiftN 3 s.1.1.2.2 s.2.1.2.1, shiftN 3 s.1.1.2.2 s.2.1.2.2],
       nonzeroEq (9 + 2 * s.1.1.2.2) s.2.2.1,
       nonzeroEq (9 + 3 * s.1.1.2.2)
          [SystemOps.subAll s.2.2.1 s.2.2.2.1, SystemOps.subAll s.2.2.1 s.2.2.2.2.1,
            SystemOps.subAll s.2.2.1 s.2.2.2.2.2]] ++
      (mulChainSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 (12 + 3 * s.1.1.2.2) (varP 0, varP 1, varP 2)).1 ++
      [subP (mulP (varP (mulChainSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 (12 + 3 * s.1.1.2.2)
        (varP 0, varP 1, varP 2)).2.2) mPoly) SystemOps.one]) := by
    have hr := (prim_subP.comp
      ((prim_mulP.comp (prim_varP.comp (hnextV.comp Primrec.fst)) Primrec.snd).of_eq fun _ => rfl)
      (Primrec.const SystemOps.one)).of_eq fun _ => rfl
    have hl := (Primrec.list_cons.comp hr (Primrec.const [])).of_eq fun _ => rfl
    exact ((Primrec.list_append.comp (hbaseEqs.comp Primrec.fst) hl).of_eq fun _ => rfl).to₂
  refine (Primrec.list_map hminors hmapBody).of_eq fun s => ?_
  dsimp only [actEquivSystems]

def sysFiber (eqs : List Poly) (phiPatches : List TriplePoly) (p : Option (ℚ × ℚ)) (k : ℕ) :
    List Poly :=
  eqs ++ [subP (varP k) SystemOps.one] ++
    phiPatches.flatMap (fun α => sameProj3Polys α (optToTripleF p))

lemma computable_sysFiber :
    Computable (fun s : (List Poly × List TriplePoly) × (Option (ℚ × ℚ) × ℕ) =>
      sysFiber s.1.1 s.1.2 s.2.1 s.2.2) := by
  let α := (List Poly × List TriplePoly) × (Option (ℚ × ℚ) × ℕ)
  have heqs : Computable (fun s : α => s.1.1) := Computable.fst.comp Computable.fst
  have hphi : Computable (fun s : α => s.1.2) := Computable.snd.comp Computable.fst
  have hp : Computable (fun s : α => optToTripleF s.2.1) :=
    computable_optToTripleF.comp (Computable.fst.comp Computable.snd)
  have hk : Computable (fun s : α => [subP (varP s.2.2) SystemOps.one]) :=
    (Primrec.list_cons.to_comp.comp
      ((prim_subP.to_comp.comp
        (prim_varP.to_comp.comp (Computable.snd.comp Computable.snd))
        (Computable.const SystemOps.one)).of_eq fun _ => rfl)
      (Computable.const [])).of_eq fun _ => rfl
  have hflat : Computable (fun s : α =>
      s.1.2.flatMap (fun a => sameProj3Polys a (optToTripleF s.2.1))) := by
    have hflP : Primrec (fun z : List TriplePoly × TriplePoly =>
        z.1.flatMap (fun a => sameProj3Polys a z.2)) :=
      (Primrec.list_flatMap Primrec.fst
        ((prim_sameProj3Polys.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).of_eq fun _ => rfl).to₂).of_eq
        fun _ => rfl
    exact (hflP.to_comp.comp (hphi.pair hp)).of_eq fun _ => rfl
  have h1 : Computable (fun s : α => s.1.1 ++ [subP (varP s.2.2) SystemOps.one]) :=
    (Primrec.list_append.to_comp.comp heqs hk).of_eq fun _ => rfl
  refine (Primrec.list_append.to_comp.comp h1 hflat).of_eq fun s => ?_
  dsimp only [sysFiber]

def checkFiberEmpty (fSys : List Poly → Bool) (N : ℕ) (sysFib : List Poly)
    (hs : List DenseIntPoly) : Bool :=
  decide (hs.length = N) &&
  hs.all denseNonZero &&
  (List.range N).all (fun j =>
    !fSys (sysFib ++ [subP (mulP (varP N) (denseToSys j (hs.getD j []))) SystemOps.one])) &&
  (listProd (hs.map (fun h => xRootCodesF (denseToFracList h)))).all (fun v =>
    sysFib.any (fun e => !decide (fracZero (evalSysF (v.map fromCode) e))))

lemma computable_checkFiberEmpty {fSys : List Poly → Bool} (hfSys : Computable fSys) :
    Computable (fun s : (ℕ × List Poly) × List DenseIntPoly =>
      checkFiberEmpty fSys s.1.1 s.1.2 s.2) := by
  let α := (ℕ × List Poly) × List DenseIntPoly
  have hN : Computable (fun s : α => s.1.1) := Computable.fst.comp Computable.fst
  have hfib : Computable (fun s : α => s.1.2) := Computable.snd.comp Computable.fst
  have hhs : Computable (fun s : α => s.2) := Computable.snd
  have hlen : Computable (fun s : α => decide (s.2.length = s.1.1)) :=
    (Primrec.eq.decide.to_comp.comp (Primrec.list_length.to_comp.comp hhs) hN).of_eq fun _ => rfl
  have hnz : Computable (fun s : α => s.2.all denseNonZero) :=
    computable_list_all hhs (prim_denseNonZero.to_comp.comp Computable.snd).to₂
  have hbox : Computable (fun s : α =>
      (List.range s.1.1).all (fun j =>
        !fSys (s.1.2 ++ [subP (mulP (varP s.1.1) (denseToSys j (s.2.getD j []))) SystemOps.one]))) := by
    have hsysJ : Primrec (fun z : α × ℕ =>
        z.1.1.2 ++ [subP (mulP (varP z.1.1.1) (denseToSys z.2 (z.1.2.getD z.2 []))) SystemOps.one]) := by
      have hzN : Primrec (fun z : α × ℕ => z.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have hzF : Primrec (fun z : α × ℕ => z.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hget : Primrec (fun z : α × ℕ => z.1.2.getD z.2 []) :=
        ((Primrec.list_getD ([] : DenseIntPoly)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).of_eq
          fun _ => rfl
      have hds : Primrec (fun z : α × ℕ => denseToSys z.2 (z.1.2.getD z.2 [])) :=
        (prim_denseToSys.comp Primrec.snd hget).of_eq fun _ => rfl
      have hr : Primrec (fun z : α × ℕ =>
          subP (mulP (varP z.1.1.1) (denseToSys z.2 (z.1.2.getD z.2 []))) SystemOps.one) :=
        (prim_subP.comp ((prim_mulP.comp (prim_varP.comp hzN) hds).of_eq fun _ => rfl)
          (Primrec.const SystemOps.one)).of_eq fun _ => rfl
      have hl : Primrec (fun z : α × ℕ =>
          [subP (mulP (varP z.1.1.1) (denseToSys z.2 (z.1.2.getD z.2 []))) SystemOps.one]) :=
        (Primrec.list_cons.comp hr (Primrec.const [])).of_eq fun _ => rfl
      exact (Primrec.list_append.comp hzF hl).of_eq fun _ => rfl
    exact computable_list_all (Primrec.list_range.to_comp.comp hN)
      (computable_bool_not (hfSys.comp hsysJ.to_comp)).to₂
  have hcands : Computable (fun s : α =>
      listProd (s.2.map (fun h => xRootCodesF (denseToFracList h)))) := by
    have hm : Primrec (fun hs : List DenseIntPoly =>
        listProd (hs.map (fun h => xRootCodesF (denseToFracList h)))) :=
      (prim_listProd.comp
        ((Primrec.list_map Primrec.id
          ((prim_xRootCodesF.comp (prim_denseToFracList.comp Primrec.snd)).of_eq fun _ => rfl).to₂).of_eq
          fun _ => rfl)).of_eq fun _ => rfl
    exact (hm.to_comp.comp hhs).of_eq fun _ => rfl
  have hcheckCand : Computable₂ (fun (s : α) (v : List ℕ) =>
      s.1.2.any (fun e => !decide (fracZero (evalSysF (v.map fromCode) e)))) := by
    have hev : Primrec (fun z : (α × List ℕ) × Poly =>
        !decide (fracZero (evalSysF (z.1.2.map fromCode) z.2))) := by
      have hvm : Primrec (fun z : (α × List ℕ) × Poly => z.1.2.map fromCode) :=
        (Primrec.list_map (Primrec.snd.comp Primrec.fst)
          ((prim_fromCode.comp Primrec.snd).of_eq fun _ => rfl).to₂).of_eq fun _ => rfl
      exact (prim_bool_not.comp
        ((prim_fracZero.decide.comp
          ((prim_evalSysF.comp hvm Primrec.snd).of_eq fun _ => rfl)).of_eq fun _ => rfl)).of_eq
        fun _ => rfl
    exact (computable_list_any (hfib.comp Computable.fst) hev.to_comp.to₂).to₂
  have hnoRat : Computable (fun s : α =>
      (listProd (s.2.map (fun h => xRootCodesF (denseToFracList h)))).all (fun v =>
        s.1.2.any (fun e => !decide (fracZero (evalSysF (v.map fromCode) e))))) :=
    computable_list_all hcands hcheckCand
  refine (computable_bool_and
    (computable_bool_and (computable_bool_and hlen hnz) hbox) hnoRat).of_eq fun s => ?_
  dsimp only [checkFiberEmpty]

def checkPhiCompatAll (fSys : List Poly → Bool) (N : ℕ) (eqs : List Poly)
    (phiPatches : List TriplePoly) : Bool :=
  phiPatches.all (fun p₁ => phiPatches.all (fun p₂ =>
    (phiCompatMinors N p₁ p₂).all (fun mPoly => !fSys (sysPhiCompat N eqs mPoly))))

lemma computable_checkPhiCompatAll {fSys : List Poly → Bool} (hfSys : Computable fSys) :
    Computable (fun s : (ℕ × List Poly) × List TriplePoly =>
      checkPhiCompatAll fSys s.1.1 s.1.2 s.2) := by
  let α := (ℕ × List Poly) × List TriplePoly
  have hinner2 : Computable (fun w : (ℕ × List Poly) × (TriplePoly × TriplePoly) =>
      (phiCompatMinors w.1.1 w.2.1 w.2.2).all (fun mPoly => !fSys (sysPhiCompat w.1.1 w.1.2 mPoly))) := by
    have hmin : Computable (fun w : (ℕ × List Poly) × (TriplePoly × TriplePoly) =>
        phiCompatMinors w.1.1 w.2.1 w.2.2) :=
      (prim_phiCompatMinors.to_comp.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ => rfl
    have htest : Computable₂ (fun (w : (ℕ × List Poly) × (TriplePoly × TriplePoly)) (mPoly : Poly) =>
        !fSys (sysPhiCompat w.1.1 w.1.2 mPoly)) :=
      (computable_bool_not (hfSys.comp
        (prim_sysPhiCompat.to_comp.comp
          ((Computable.fst.comp Computable.fst).pair Computable.snd)))).to₂
    exact computable_list_all hmin htest
  have hinner1 : Computable₂ (fun (z : α × TriplePoly) (p₂ : TriplePoly) =>
      (phiCompatMinors z.1.1.1 z.2 p₂).all (fun mPoly => !fSys (sysPhiCompat z.1.1.1 z.1.1.2 mPoly))) :=
    (hinner2.comp
      (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)))).of_eq (fun _ => rfl) |>.to₂
  have hphi : Computable (fun s : α => s.2) := Computable.snd
  refine (computable_list_all hphi (computable_list_all (hphi.comp Computable.fst) hinner1).to₂).of_eq
    fun s => ?_
  dsimp only [checkPhiCompatAll]

def checkActTargetAll (fSys : List Poly → Bool) (fA fB : Fraction) (N : ℕ)
    (eqs : List Poly) (actPatches : List (List Poly)) : Bool :=
  actPatches.all (fun h => eqs.all (fun g => !fSys (sysActTarget fA fB N eqs h g)))

lemma computable_checkActTargetAll {fSys : List Poly → Bool} (hfSys : Computable fSys) :
    Computable (fun s : ((Fraction × Fraction) × (ℕ × List Poly)) × List (List Poly) =>
      checkActTargetAll fSys s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2) := by
  let α := ((Fraction × Fraction) × (ℕ × List Poly)) × List (List Poly)
  have hinner : Computable (fun w : ((Fraction × Fraction) × (ℕ × List Poly)) × List Poly =>
      w.1.2.2.all (fun g => !fSys (sysActTarget w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2 g))) := by
    have htest : Computable₂ (fun (w : ((Fraction × Fraction) × (ℕ × List Poly)) × List Poly) (g : Poly) =>
        !fSys (sysActTarget w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2 g)) :=
      (computable_bool_not (hfSys.comp
        (prim_sysActTarget.to_comp.comp
          ((Computable.fst.comp Computable.fst).pair
            ((Computable.snd.comp Computable.fst).pair Computable.snd))))).to₂
    exact computable_list_all (Computable.snd.comp (Computable.snd.comp Computable.fst)) htest
  refine (computable_list_all Computable.snd
    ((hinner.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ => rfl).to₂).of_eq
    fun s => ?_
  dsimp only [checkActTargetAll]

def checkActEquivAll (fSys : List Poly → Bool) (fA fB : Fraction) (m N : ℕ)
    (eqs : List Poly) (phiPatches : List TriplePoly) (actPatches : List (List Poly)) : Bool :=
  phiPatches.all (fun p₁ => actPatches.all (fun h => phiPatches.all (fun p₂ =>
    (actEquivSystems fA fB m N eqs p₁ h p₂).all (fun sys => !fSys sys))))

lemma computable_checkActEquivAll {fSys : List Poly → Bool} (hfSys : Computable fSys) :
    Computable (fun s : (((Fraction × Fraction) × (ℕ × ℕ)) × List Poly) ×
        (List TriplePoly × List (List Poly)) =>
      checkActEquivAll fSys s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2.1 s.2.2) := by
  let P := ((Fraction × Fraction) × (ℕ × ℕ)) × List Poly
  have hstep3 : Computable (fun u : P × (TriplePoly × List Poly × TriplePoly) =>
      (actEquivSystems u.1.1.1.1 u.1.1.1.2 u.1.1.2.1 u.1.1.2.2 u.1.2 u.2.1 u.2.2.1 u.2.2.2).all
        (fun sys => !fSys sys)) :=
    computable_list_all prim_actEquivSystems.to_comp
      (computable_bool_not (hfSys.comp Computable.snd)).to₂
  have hstep2 : Computable (fun v : (P × List TriplePoly) × (TriplePoly × List Poly) =>
      v.1.2.all (fun p₂ =>
        (actEquivSystems v.1.1.1.1.1 v.1.1.1.1.2 v.1.1.1.2.1 v.1.1.1.2.2 v.1.1.2 v.2.1 v.2.2 p₂).all
          (fun sys => !fSys sys))) :=
    computable_list_all (Computable.snd.comp Computable.fst)
      ((hstep3.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
            ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)))).of_eq
        fun _ => rfl).to₂
  have hstep1 : Computable (fun w : (P × (List TriplePoly × List (List Poly))) × TriplePoly =>
      w.1.2.2.all (fun h => w.1.2.1.all (fun p₂ =>
        (actEquivSystems w.1.1.1.1.1 w.1.1.1.1.2 w.1.1.1.2.1 w.1.1.1.2.2 w.1.1.2 w.2 h p₂).all
          (fun sys => !fSys sys)))) :=
    computable_list_all (Computable.snd.comp (Computable.snd.comp Computable.fst))
      ((hstep2.comp
        (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
            (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))).pair
          ((Computable.snd.comp Computable.fst).pair Computable.snd))).of_eq fun _ => rfl).to₂
  refine (computable_list_all (Computable.fst.comp Computable.snd) hstep1.to₂).of_eq fun s => ?_
  dsimp only [checkActEquivAll]

def checkCosetFibersAll (fSys : List Poly → Bool) (N : ℕ) (eqs : List Poly)
    (phiPatches : List TriplePoly)
    (cosetReps : List (Option (ℚ × ℚ) × List (List DenseIntPoly))) : Bool :=
  cosetReps.all (fun pc =>
    decide (pc.2.length = N) &&
    (List.range N).all (fun k =>
      checkFiberEmpty fSys N (sysFiber eqs phiPatches pc.1 k) (pc.2.getD k [])))

lemma computable_checkCosetFibersAll {fSys : List Poly → Bool} (hfSys : Computable fSys) :
    Computable (fun s : (ℕ × List Poly × List TriplePoly) ×
        List (Option (ℚ × ℚ) × List (List DenseIntPoly)) =>
      checkCosetFibersAll fSys s.1.1 s.1.2.1 s.1.2.2 s.2) := by
  let Q := ℕ × List Poly × List TriplePoly
  have hone : Computable (fun z : Q × (Option (ℚ × ℚ) × List (List DenseIntPoly)) =>
      decide (z.2.2.length = z.1.1) &&
      (List.range z.1.1).all (fun k =>
        checkFiberEmpty fSys z.1.1 (sysFiber z.1.2.1 z.1.2.2 z.2.1 k) (z.2.2.getD k []))) := by
    have hlen : Computable (fun z : Q × (Option (ℚ × ℚ) × List (List DenseIntPoly)) =>
        decide (z.2.2.length = z.1.1)) :=
      (Primrec.eq.decide.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Computable.fst.comp Computable.fst)).of_eq fun _ => rfl
    have hfib : Computable₂ (fun (z : Q × (Option (ℚ × ℚ) × List (List DenseIntPoly))) (k : ℕ) =>
        checkFiberEmpty fSys z.1.1 (sysFiber z.1.2.1 z.1.2.2 z.2.1 k) (z.2.2.getD k [])) := by
      have hsf : Computable (fun u : (Q × (Option (ℚ × ℚ) × List (List DenseIntPoly))) × ℕ =>
          sysFiber u.1.1.2.1 u.1.1.2.2 u.1.2.1 u.2) :=
        (computable_sysFiber.comp
          ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
            ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).of_eq
          fun _ => rfl
      have hget : Computable (fun u : (Q × (Option (ℚ × ℚ) × List (List DenseIntPoly))) × ℕ =>
          u.1.2.2.getD u.2 []) :=
        ((Primrec.list_getD ([] : List DenseIntPoly)).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).of_eq
          fun _ => rfl
      exact (((computable_checkFiberEmpty hfSys).comp
        (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair hsf).pair hget)).of_eq
        fun _ => rfl).to₂
    have hallK : Computable (fun z : Q × (Option (ℚ × ℚ) × List (List DenseIntPoly)) =>
        (List.range z.1.1).all (fun k =>
          checkFiberEmpty fSys z.1.1 (sysFiber z.1.2.1 z.1.2.2 z.2.1 k) (z.2.2.getD k []))) :=
      computable_list_all (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hfib
    exact computable_bool_and hlen hallK
  refine (computable_list_all Computable.snd
    ((hone.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ => rfl).to₂).of_eq
    fun s => ?_
  dsimp only [checkCosetFibersAll]

def checkNoB (r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ) (fSys : List Poly → Bool)
    (l : T) (c : NoBCert) : Bool :=
  let A := c.1.1.1
  let B := c.1.1.2
  let m := c.1.2.1
  let N := c.1.2.2
  let fA := fromRatF A
  let fB := fromRatF B
  let pl := tToSys l
  let eqs := c.2.1.1.1.map (restrictN N)
  let mapToC := c.2.1.1.2.map (restrictN 2)
  let phiPatches := c.2.1.2.1.map (fun p => (restrictN N p.1, restrictN N p.2.1, restrictN N p.2.2))
  let actPatches := c.2.1.2.2.map (fun h => h.map (restrictN (3 + N)))
  let cosetReps := c.2.2
  discNZBool fA fB &&
  decide (1 ≤ m) &&
  decide (1 ≤ N) &&
  decide (mapToC.length = N) &&
  actPatches.all (fun h => decide (h.length = N)) &&
  eqs.all (fun g => !fSys (sysScaleEq N eqs g)) &&
  eqs.all (fun g => !fSys (sysMapLands pl mapToC g)) &&
  fSys (sysMapNonempty pl mapToC) &&
  !fSys (sysPhiCover N eqs phiPatches) &&
  phiPatches.all (fun p => !fSys (sysPhiTarget fA fB N eqs p)) &&
  checkPhiCompatAll fSys N eqs phiPatches &&
  !fSys (sysActCover fA fB N eqs actPatches) &&
  checkActTargetAll fSys fA fB N eqs actPatches &&
  checkActEquivAll fSys fA fB m N eqs phiPatches actPatches &&
  cosetReps.all (fun pc => onCurve A B pc.1) &&
  pairwiseBool (fun p q => !sameCosetBool A B m p q) (cosetReps.map Prod.fst) &&
  decide (cosetReps.length = m ^ (r (0, 0, 0, A, B)) * (mTorsionList A B m).length) &&
  checkCosetFibersAll fSys N eqs phiPatches cosetReps

lemma computable_checkNoB {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : Computable r) (hfSys : Computable fSys) :
    Computable₂ (checkNoB r fSys) := by
  let α := T × NoBCert
  have hA : Computable (fun s : α => s.2.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))
  have hB : Computable (fun s : α => s.2.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))
  have hm : Computable (fun s : α => s.2.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
  have hN : Computable (fun s : α => s.2.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
  have hfA : Computable (fun s : α => fromRatF s.2.1.1.1) :=
    (computable_fromRatF.comp hA).of_eq fun _ => rfl
  have hfB : Computable (fun s : α => fromRatF s.2.1.1.2) :=
    (computable_fromRatF.comp hB).of_eq fun _ => rfl
  have hfAB : Computable (fun s : α => (fromRatF s.2.1.1.1, fromRatF s.2.1.1.2)) :=
    (hfA.pair hfB).of_eq fun _ => rfl
  have hpl : Computable (fun s : α => tToSys s.1) :=
    (prim_tToSys.to_comp.comp Computable.fst).of_eq fun _ => rfl
  have heqs : Computable (fun s : α => s.2.2.1.1.1.map (restrictN s.2.1.2.2)) := by
    have hp : Primrec (fun z : ℕ × List Poly => z.2.map (restrictN z.1)) :=
      (Primrec.list_map Primrec.snd
        ((prim_restrictN.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).of_eq fun _ => rfl).to₂).of_eq
        fun _ => rfl
    exact (hp.to_comp.comp (hN.pair
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.snd.comp Computable.snd)))))).of_eq fun _ => rfl
  have hmap : Computable (fun s : α => s.2.2.1.1.2.map (restrictN 2)) := by
    have hp : Primrec (fun L : List Poly => L.map (restrictN 2)) :=
      (Primrec.list_map Primrec.id
        ((prim_restrictN.comp (Primrec.const 2) Primrec.snd).of_eq fun _ => rfl).to₂).of_eq
        fun _ => rfl
    exact (hp.to_comp.comp
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl
  have hphi : Computable (fun s : α =>
      s.2.2.1.2.1.map (fun p => (restrictN s.2.1.2.2 p.1, restrictN s.2.1.2.2 p.2.1,
        restrictN s.2.1.2.2 p.2.2))) := by
    have hp : Primrec (fun z : ℕ × List TriplePoly =>
        z.2.map (fun p => (restrictN z.1 p.1, restrictN z.1 p.2.1, restrictN z.1 p.2.2))) := by
      have r1 : Primrec (fun w : (ℕ × List TriplePoly) × TriplePoly => restrictN w.1.1 w.2.1) :=
        (prim_restrictN.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).of_eq
          fun _ => rfl
      have r2 : Primrec (fun w : (ℕ × List TriplePoly) × TriplePoly => restrictN w.1.1 w.2.2.1) :=
        (prim_restrictN.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).of_eq fun _ => rfl
      have r3 : Primrec (fun w : (ℕ × List TriplePoly) × TriplePoly => restrictN w.1.1 w.2.2.2) :=
        (prim_restrictN.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).of_eq fun _ => rfl
      exact (Primrec.list_map Primrec.snd ((r1.pair (r2.pair r3)).of_eq fun _ => rfl).to₂).of_eq
        fun _ => rfl
    exact (hp.to_comp.comp (hN.pair
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp
        (Computable.snd.comp Computable.snd)))))).of_eq fun _ => rfl
  have hact : Computable (fun s : α =>
      s.2.2.1.2.2.map (fun h => h.map (restrictN (3 + s.2.1.2.2)))) := by
    have hp : Primrec (fun z : ℕ × List (List Poly) =>
        z.2.map (fun h => h.map (restrictN (3 + z.1)))) := by
      have inner : Primrec (fun w : (ℕ × List (List Poly)) × List Poly =>
          w.2.map (restrictN (3 + w.1.1))) :=
        (Primrec.list_map Primrec.snd
          ((prim_restrictN.comp
            (Primrec.nat_add.comp (Primrec.const 3) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd).of_eq fun _ => rfl).to₂).of_eq fun _ => rfl
      exact (Primrec.list_map Primrec.snd inner.to₂).of_eq fun _ => rfl
    exact (hp.to_comp.comp (hN.pair
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp
        (Computable.snd.comp Computable.snd)))))).of_eq fun _ => rfl
  have hcos : Computable (fun s : α => s.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have c1 : Computable (fun s : α => discNZBool (fromRatF s.2.1.1.1) (fromRatF s.2.1.1.2)) :=
    (prim_discNZBool.to_comp.comp hfA hfB).of_eq fun _ => rfl
  have c2 : Computable (fun s : α => decide (1 ≤ s.2.1.2.1)) :=
    (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hm).of_eq fun _ => rfl
  have c3 : Computable (fun s : α => decide (1 ≤ s.2.1.2.2)) :=
    (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hN).of_eq fun _ => rfl
  have c4 : Computable (fun s : α => decide ((s.2.2.1.1.2.map (restrictN 2)).length = s.2.1.2.2)) :=
    (Primrec.eq.decide.to_comp.comp (Primrec.list_length.to_comp.comp hmap) hN).of_eq fun _ => rfl
  have c5 : Computable (fun s : α =>
      (s.2.2.1.2.2.map (fun h => h.map (restrictN (3 + s.2.1.2.2)))).all (fun h => decide (h.length = s.2.1.2.2))) := by
    have hp : Computable (fun z : α × List Poly => decide (z.2.length = z.1.2.1.2.2)) :=
      (Primrec.eq.decide.to_comp.comp
        (Primrec.list_length.to_comp.comp Computable.snd) (hN.comp Computable.fst)).of_eq fun _ => rfl
    exact (computable_list_all hact hp.to₂).of_eq fun _ => rfl
  have c6 : Computable (fun s : α =>
      (s.2.2.1.1.1.map (restrictN s.2.1.2.2)).all (fun g =>
        !fSys (sysScaleEq s.2.1.2.2 (s.2.2.1.1.1.map (restrictN s.2.1.2.2)) g))) := by
    have hp : Computable (fun z : α × Poly =>
        !fSys (sysScaleEq z.1.2.1.2.2 (z.1.2.2.1.1.1.map (restrictN z.1.2.1.2.2)) z.2)) :=
      (computable_bool_not (hfSys.comp
        (prim_sysScaleEq.to_comp.comp
          (((hN.comp Computable.fst).pair (heqs.comp Computable.fst)).pair Computable.snd)))).of_eq
        fun _ => rfl
    exact (computable_list_all heqs hp.to₂).of_eq fun _ => rfl
  have c7 : Computable (fun s : α =>
      (s.2.2.1.1.1.map (restrictN s.2.1.2.2)).all (fun g =>
        !fSys (sysMapLands (tToSys s.1) (s.2.2.1.1.2.map (restrictN 2)) g))) := by
    have hp : Computable (fun z : α × Poly =>
        !fSys (sysMapLands (tToSys z.1.1) (z.1.2.2.1.1.2.map (restrictN 2)) z.2)) :=
      (computable_bool_not (hfSys.comp
        (prim_sysMapLands.to_comp.comp
          (((hpl.comp Computable.fst).pair (hmap.comp Computable.fst)).pair Computable.snd)))).of_eq
        fun _ => rfl
    exact (computable_list_all heqs hp.to₂).of_eq fun _ => rfl
  have c8 : Computable (fun s : α => fSys (sysMapNonempty (tToSys s.1) (s.2.2.1.1.2.map (restrictN 2)))) :=
    (hfSys.comp (prim_sysMapNonempty.to_comp.comp hpl hmap)).of_eq fun _ => rfl
  have c9 : Computable (fun s : α =>
      !fSys (sysPhiCover s.2.1.2.2 (s.2.2.1.1.1.map (restrictN s.2.1.2.2))
        (s.2.2.1.2.1.map (fun p => (restrictN s.2.1.2.2 p.1, restrictN s.2.1.2.2 p.2.1,
          restrictN s.2.1.2.2 p.2.2))))) :=
    (computable_bool_not
      (hfSys.comp (prim_sysPhiCover.to_comp.comp ((hN.pair heqs).pair hphi)))).of_eq fun _ => rfl
  have c10 : Computable (fun s : α =>
      (s.2.2.1.2.1.map (fun p => (restrictN s.2.1.2.2 p.1, restrictN s.2.1.2.2 p.2.1,
        restrictN s.2.1.2.2 p.2.2))).all (fun p =>
        !fSys (sysPhiTarget (fromRatF s.2.1.1.1) (fromRatF s.2.1.1.2) s.2.1.2.2
          (s.2.2.1.1.1.map (restrictN s.2.1.2.2)) p))) := by
    have hp : Computable (fun z : α × TriplePoly =>
        !fSys (sysPhiTarget (fromRatF z.1.2.1.1.1) (fromRatF z.1.2.1.1.2) z.1.2.1.2.2
          (z.1.2.2.1.1.1.map (restrictN z.1.2.1.2.2)) z.2)) :=
      (computable_bool_not (hfSys.comp
        (prim_sysPhiTarget.to_comp.comp
          (((hfAB.comp Computable.fst).pair ((hN.comp Computable.fst).pair (heqs.comp Computable.fst))).pair
            Computable.snd)))).of_eq fun _ => rfl
    exact (computable_list_all hphi hp.to₂).of_eq fun _ => rfl
  have c11 : Computable (fun s : α =>
      checkPhiCompatAll fSys s.2.1.2.2 (s.2.2.1.1.1.map (restrictN s.2.1.2.2))
        (s.2.2.1.2.1.map (fun p => (restrictN s.2.1.2.2 p.1, restrictN s.2.1.2.2 p.2.1,
          restrictN s.2.1.2.2 p.2.2)))) :=
    ((computable_checkPhiCompatAll hfSys).comp ((hN.pair heqs).pair hphi)).of_eq fun _ => rfl
  have c12 : Computable (fun s : α =>
      !fSys (sysActCover (fromRatF s.2.1.1.1) (fromRatF s.2.1.1.2) s.2.1.2.2
        (s.2.2.1.1.1.map (restrictN s.2.1.2.2))
        (s.2.2.1.2.2.map (fun h => h.map (restrictN (3 + s.2.1.2.2)))))) :=
    (computable_bool_not
      (hfSys.comp (prim_sysActCover.to_comp.comp ((hfAB.pair (hN.pair heqs)).pair hact)))).of_eq
      fun _ => rfl
  have c13 : Computable (fun s : α =>
      checkActTargetAll fSys (fromRatF s.2.1.1.1) (fromRatF s.2.1.1.2) s.2.1.2.2
        (s.2.2.1.1.1.map (restrictN s.2.1.2.2))
        (s.2.2.1.2.2.map (fun h => h.map (restrictN (3 + s.2.1.2.2))))) :=
    ((computable_checkActTargetAll hfSys).comp ((hfAB.pair (hN.pair heqs)).pair hact)).of_eq
      fun _ => rfl
  have c14 : Computable (fun s : α =>
      checkActEquivAll fSys (fromRatF s.2.1.1.1) (fromRatF s.2.1.1.2) s.2.1.2.1 s.2.1.2.2
        (s.2.2.1.1.1.map (restrictN s.2.1.2.2))
        (s.2.2.1.2.1.map (fun p => (restrictN s.2.1.2.2 p.1, restrictN s.2.1.2.2 p.2.1,
          restrictN s.2.1.2.2 p.2.2)))
        (s.2.2.1.2.2.map (fun h => h.map (restrictN (3 + s.2.1.2.2))))) :=
    ((computable_checkActEquivAll hfSys).comp
      (((hfAB.pair (hm.pair hN)).pair heqs).pair (hphi.pair hact))).of_eq fun _ => rfl
  have c15 : Computable (fun s : α => s.2.2.2.all (fun pc => onCurve s.2.1.1.1 s.2.1.1.2 pc.1)) := by
    have hp : Computable (fun z : α × (Option (ℚ × ℚ) × List (List DenseIntPoly)) =>
        onCurve z.1.2.1.1.1 z.1.2.1.1.2 z.2.1) :=
      (computable_onCurve.comp
        (((hA.comp Computable.fst).pair (hB.comp Computable.fst)).pair
          (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
    exact (computable_list_all hcos hp.to₂).of_eq fun _ => rfl
  have hcosPts : Computable (fun s : α => s.2.2.2.map Prod.fst) :=
    ((Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp.comp hcos).of_eq
      fun _ => rfl
  have c16 : Computable (fun s : α =>
      pairwiseBool (fun p q => !sameCosetBool s.2.1.1.1 s.2.1.1.2 s.2.1.2.1 p q)
        (s.2.2.2.map Prod.fst)) := by
    have hR : Computable (fun t : α × Option (ℚ × ℚ) × Option (ℚ × ℚ) =>
        !sameCosetBool t.1.2.1.1.1 t.1.2.1.1.2 t.1.2.1.2.1 t.2.1 t.2.2) :=
      (computable_bool_not (computable_sameCosetBool.comp
        ((hA.comp Computable.fst).pair
          ((hB.comp Computable.fst).pair
            ((hm.comp Computable.fst).pair Computable.snd))))).of_eq fun _ => rfl
    exact (computable_pairwiseBool hcosPts hR).of_eq fun _ => rfl
  have c17 : Computable (fun s : α =>
      decide (s.2.2.2.length =
        s.2.1.2.1 ^ r (0, 0, 0, s.2.1.1.1, s.2.1.1.2) *
          (mTorsionList s.2.1.1.1 s.2.1.1.2 s.2.1.2.1).length)) := by
    have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
    have hrank : Computable (fun s : α => r (0, 0, 0, s.2.1.1.1, s.2.1.1.2)) :=
      (hr.comp ((Computable.const 0).pair ((Computable.const 0).pair
        ((Computable.const 0).pair (hA.pair hB))))).of_eq fun _ => rfl
    have htors : Computable (fun s : α => (mTorsionList s.2.1.1.1 s.2.1.1.2 s.2.1.2.1).length) :=
      (Primrec.list_length.to_comp.comp
        ((computable_mTorsionList.comp (hA.pair (hB.pair hm))).of_eq fun _ => rfl)).of_eq
        fun _ => rfl
    exact (Primrec.eq.decide.to_comp.comp
      (Primrec.list_length.to_comp.comp hcos)
      (Primrec.nat_mul.to_comp.comp (hpow.to_comp.comp hm hrank) htors)).of_eq fun _ => rfl
  have c18 : Computable (fun s : α =>
      checkCosetFibersAll fSys s.2.1.2.2 (s.2.2.1.1.1.map (restrictN s.2.1.2.2))
        (s.2.2.1.2.1.map (fun p => (restrictN s.2.1.2.2 p.1, restrictN s.2.1.2.2 p.2.1,
          restrictN s.2.1.2.2 p.2.2))) s.2.2.2) :=
    ((computable_checkCosetFibersAll hfSys).comp ((hN.pair (heqs.pair hphi)).pair hcos)).of_eq
      fun _ => rfl
  have h1 := computable_bool_and (computable_bool_and (computable_bool_and c1 c2) c3) c4
  have h2 := computable_bool_and (computable_bool_and (computable_bool_and h1 c5) c6) c7
  have h3 := computable_bool_and (computable_bool_and (computable_bool_and h2 c8) c9) c10
  have h4 := computable_bool_and (computable_bool_and (computable_bool_and h3 c11) c12) c13
  have h5 := computable_bool_and (computable_bool_and (computable_bool_and h4 c14) c15) c16
  have h6 := computable_bool_and (computable_bool_and h5 c17) c18
  have h7 : Computable (fun s : α => checkNoB r fSys s.1 s.2) :=
    h6.of_eq fun s => by dsimp only [checkNoB]
  exact h7.to₂

lemma aeval_varList_nonzero {F : Type*} [CommRing F] [Nontrivial F] [Algebra ℚ F]
    {x : ℕ → F} {startVar offset N : ℕ}
    (h : MvPolynomial.aeval x (SystemOps.P (nonzeroEq startVar (varList offset N))) = 0) :
    ∃ i : Fin N, x (offset + i.1) ≠ 0 := by
  obtain ⟨i, hi⟩ := nonzeroEq_imp_exists_ne_zero h
  have hiN : i.1 < N := by
    have := i.2
    simpa [varList] using this
  refine ⟨⟨i.1, hiN⟩, ?_⟩
  simpa [varList, P_varP] using hi

lemma varList_nonzero_ext {F : Type*} [Field F] [Algebra ℚ F]
    (startVar offset N : ℕ) (hle : offset + N ≤ startVar) (x : ℕ → F)
    (hx : ∃ i : Fin N, x (offset + i.1) ≠ 0) :
    ∃ y : ℕ → F,
      (∀ i < startVar, y i = x i) ∧
      (∀ i ≥ startVar + N, y i = x i) ∧
      MvPolynomial.aeval y (SystemOps.P (nonzeroEq startVar (varList offset N))) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hx
  have hlen : (varList offset N).length = N := by simp [varList]
  have hdep : ∀ p ∈ varList offset N, ∀ y : ℕ → F, (∀ i < startVar, y i = x i) →
      MvPolynomial.aeval y (SystemOps.P p) = MvPolynomial.aeval x (SystemOps.P p) := by
    intro p hp y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hjN : j < N := List.mem_range.mp hj
    simp only [P_varP, MvPolynomial.aeval_X]
    exact hy (offset + j) (by omega)
  have hex : ∃ i : Fin (varList offset N).length,
      MvPolynomial.aeval x (SystemOps.P (varList offset N)[i.1]) ≠ 0 := by
    refine ⟨⟨i₀.1, by rw [hlen]; exact i₀.2⟩, ?_⟩
    simpa [varList, P_varP] using hi₀
  obtain ⟨y, hlt, hge, hnz⟩ := nonzeroEq_exists_ext startVar (varList offset N) x hdep hex
  exact ⟨y, hlt, by simpa [hlen] using hge, hnz⟩

end Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision
