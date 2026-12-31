import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalLift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Chain: Basepoint `D0`, Base Step `E1`, and 14-Flip Lifting

Builds the certified 14-flip Khuri-Makdisi chain lifting `659 • ([P] - [P0])` from mod `7^5`
to exact `ℤ_[7]`-bases and exact transition functions in `(Stage2.QfFuncField ℚ_[7])ˣ`:
1. Basepoint divisor `D0_Q7 = divHom 2 u0_conic`, cubic `u0_cube`, and exact `ℤ_[7]`-basis
   `W0_basis_Z7` spanning `homSpace 4 D0_Q7` with verified mod-`7^5` table `W0_list5`.
2. Base embedding `E1_div P = divHom 1 L1 + [P] + (divHom 1 L0 - [P0])` and exact `ℤ`-certified
   lifting `embed_with_L0_lift` (`BaseE1Cert`).
3. 14-step Khuri-Makdisi chain theorem `kmChain14_lift` assembling 14 applications of
   `kmFlip_lift_mod5` into an exact divisor identity
   `659 • ([P] - [P0]) = (E_norm - D0_Q7) + divFuncRaw ((L1/L0)^659 * ∏ i, (fSteps i / u0_cube)^(hExps14 i))`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix

/-! ## Section 1: Basepoint Divisor `D0_Q7`, `u0_cube`, and `W0_basis_Z7` -/

/-- The basepoint line `L1 = X + Y + Z` is nonzero over `ℚ_[7]`. -/
theorem L1_V1_Q7_ne_zero : Stage2.L1_V1 ℚ_[7] ≠ 0 := by
  intro h
  have hQ : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by simp [qfPoly]
  have hev := Stage2.evalV_L1_V1 (R := ℚ_[7]) 1 0 0 hQ
  rw [h, Stage2.evalV_zero] at hev
  norm_num at hev

/-- The auxiliary line `L0 = Y + 3*Z` is nonzero over `ℚ_[7]`. -/
theorem L0_V1_Q7_ne_zero : Stage2.L0_V1 ℚ_[7] ≠ 0 := by
  intro h
  have hQ : qfPoly (0 : ℚ_[7]) 1 0 = 0 := by simp [qfPoly]
  have hev := Stage2.evalV_L0_V1 (R := ℚ_[7]) 0 1 0 hQ
  rw [h, Stage2.evalV_zero] at hev
  norm_num at hev

/-- The line `Z` in `Stage2.V 1 R`. -/
def Z_V1 (R : Type*) [CommRing R] : Stage2.V 1 R :=
  Stage2.monToV 1 0 0 1

theorem mapV_Z_V1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Stage2.mapV 1 φ (Z_V1 R) = Z_V1 S :=
  Stage2.mapV_monToV 1 0 0 1 φ

theorem Z_V1_Q7_ne_zero : Z_V1 ℚ_[7] ≠ 0 := by
  intro h
  have hQ : qfPoly (1 : ℚ_[7]) 0 1 = 0 := by simp [qfPoly]; norm_num
  have hev := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 0 + 0 + 1 = 1) 1 0 1 hQ
  change Stage2.evalV 1 (Z_V1 ℚ_[7]) 1 0 1 = _ at hev
  rw [h, Stage2.evalV_zero] at hev
  norm_num at hev

theorem toFuncField_Z_V1 (F : Type*) [Field F] :
    Stage2.toFuncField 1 (Z_V1 F) = 1 := by
  change algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F)
    (Stage2.homToAff F (Stage2.toQfHomRing 1 (Stage2.monToV 1 0 0 1))) = 1
  rw [Stage2.toQfHomRing_monToV (by decide : 0 + 0 + 1 = 1)]
  change algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F)
    (MvPolynomial.aeval ![Stage2.affX F, Stage2.affY F, (1 : Stage2.QfAffRing F)]
      (Stage2.monXYZ F 0 0 1)) = 1
  simp [Stage2.monXYZ]

theorem divHom_Z_V1 :
    Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero = Stage2.H_Z ℚ_[7] := by
  have hu : Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero = 1 := by
    apply Units.ext
    change Stage2.toFuncField 1 (Z_V1 ℚ_[7]) = 1
    exact toFuncField_Z_V1 ℚ_[7]
  unfold Stage2.divHom
  rw [hu, Stage2.divFuncRaw_one, zero_add, one_smul]

/-- The basepoint conic `u0 = (X + Y + Z)^2` is nonzero over `ℚ_[7]`. -/
theorem u0_conic_Q7_ne_zero : Stage2.u0_conic ℚ_[7] ≠ 0 := by
  intro h
  have hQ : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by simp [qfPoly]
  have hev := Stage2.evalV_u0_conic (R := ℚ_[7]) 1 0 0 hQ
  rw [h, Stage2.evalV_zero] at hev
  norm_num at hev

/-- Canonical degree-8 basepoint divisor `D0 = divHom 2 u0_conic` over `ℚ_[7]`. -/
noncomputable def D0_Q7 : Stage2.Div ℚ_[7] :=
  Stage2.divHom 2 (Stage2.u0_conic ℚ_[7]) u0_conic_Q7_ne_zero

theorem D0_Q7_nonneg : 0 ≤ D0_Q7 :=
  Stage2.divHom_nonneg 2 _ _

theorem degDiv_D0_Q7 : Stage2.degDiv D0_Q7 = 8 := by
  unfold D0_Q7; rw [Stage2.degDiv_divHom]; norm_num

theorem D0_Q7_eq_two_mul_L1 :
    D0_Q7 = 2 • Stage2.divHom 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero := by
  unfold D0_Q7
  have h := Stage2.divHom_mulV 1 1 (Stage2.L1_V1 ℚ_[7]) (Stage2.L1_V1 ℚ_[7])
    L1_V1_Q7_ne_zero L1_V1_Q7_ne_zero u0_conic_Q7_ne_zero
  change Stage2.divHom 2 (Stage2.u0_conic ℚ_[7]) u0_conic_Q7_ne_zero = _ at h
  rw [h, two_smul]

/-- The sextic `u0^3 = (X + Y + Z)^6` in `Stage2.V 6 R`. -/
def u0_cube (R : Type*) [CommRing R] : Stage2.V 6 R :=
  Stage2.mulV 2 4 (Stage2.u0_conic R) (Stage2.mulV 2 2 (Stage2.u0_conic R) (Stage2.u0_conic R))

theorem mapV_u0_cube {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Stage2.mapV 6 φ (u0_cube R) = u0_cube S := by
  unfold u0_cube
  rw [Stage2.mapV_mulV 2 4, Stage2.mapV_mulV 2 2, Stage2.mapV_u0_conic]

theorem evalV_u0_cube {R : Type*} [CommRing R] (x y z : R) (hQ : qfPoly x y z = 0) :
    Stage2.evalV 6 (u0_cube R) x y z = (x + y + z) ^ 6 := by
  unfold u0_cube
  rw [Stage2.evalV_mulV 2 4 _ _ x y z hQ, Stage2.evalV_mulV 2 2 _ _ x y z hQ,
    Stage2.evalV_u0_conic x y z hQ]
  ring

theorem u0_cube_Q7_ne_zero :
    Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7]) ≠ 0 := by
  rw [mapV_u0_cube]
  intro h
  have hQ : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by simp [qfPoly]
  have hev := evalV_u0_cube (R := ℚ_[7]) 1 0 0 hQ
  rw [h, Stage2.evalV_zero] at hev
  norm_num at hev

theorem divHom_u0_cube :
    Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero =
      3 • D0_Q7 := by
  have hu0sq_ne : Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7]) ≠ 0 := by
    intro h
    have hQ : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by simp [qfPoly]
    have hev := Stage2.evalV_mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7]) 1 0 0 hQ
    rw [h, Stage2.evalV_zero, Stage2.evalV_u0_conic 1 0 0 hQ] at hev
    norm_num at hev
  have h1 := Stage2.divHom_mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7])
    u0_conic_Q7_ne_zero u0_conic_Q7_ne_zero hu0sq_ne
  have hcube_ne : Stage2.mulV 2 4 (Stage2.u0_conic ℚ_[7])
      (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7])) ≠ 0 := by
    have h := u0_cube_Q7_ne_zero
    rwa [mapV_u0_cube] at h
  have h2 := Stage2.divHom_mulV 2 4 (Stage2.u0_conic ℚ_[7])
    (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7]))
    u0_conic_Q7_ne_zero hu0sq_ne hcube_ne
  have hmap : Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7]) =
      Stage2.mulV 2 4 (Stage2.u0_conic ℚ_[7])
        (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7])) :=
    mapV_u0_cube (algebraMap ℤ_[7] ℚ_[7])
  have hdiv_eq : Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero =
      Stage2.divHom 6 (Stage2.mulV 2 4 (Stage2.u0_conic ℚ_[7])
        (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]) (Stage2.u0_conic ℚ_[7]))) hcube_ne := by
    congr 1
  rw [hdiv_eq, h2, h1]
  change D0_Q7 + (D0_Q7 + D0_Q7) = 3 • D0_Q7
  rw [show (3 : ℕ) • D0_Q7 = D0_Q7 + (D0_Q7 + D0_Q7) by abel]

private theorem mulSpec22_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 14)
    (hlen4 : (Stage2.reducedMonList 4).length = 14) :
    finOfVec 4 (Stage2.mulV 2 2 (vecOfFin 2 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 2 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen4.symm) =
    ((mulSpec22.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec22.mulMod_eq_mulV mulSpec22_sound hM u v (t.cast hlen4.symm)).symm

private theorem mulSpec13_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 14)
    (hlen4 : (Stage2.reducedMonList 4).length = 14) :
    finOfVec 4 (Stage2.mulV 1 3 (vecOfFin 1 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 3 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen4.symm) =
    ((mulSpec13.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec13.mulMod_eq_mulV mulSpec13_sound hM u v (t.cast hlen4.symm)).symm

private theorem mapV_mulV_fin {R S : Type*} [CommRing R] [CommRing S]
    (d1 d2 : ℕ) (φ : R →+* S) (u : Stage2.V d1 R) (v : Stage2.V d2 R)
    (t : Fin (Stage2.reducedMonList (d1 + d2)).length) :
    φ (finOfVec (d1 + d2) (Stage2.mulV d1 d2 u v) t) =
      finOfVec (d1 + d2) (Stage2.mulV d1 d2 (Stage2.mapV d1 φ u) (Stage2.mapV d2 φ v)) t := by
  have h := congrFun (Stage2.mapV_mulV d1 d2 φ u v) ((Stage2.reducedMonEquivFin (d1 + d2)).symm t)
  exact h

private theorem natCast_natMod_zmod {M : ℕ} (a : ℕ) :
    ((Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by
  have h := congrArg (fun x : ℕ => (x : ZMod M)) (Nat.div_add_mod a M)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h
  exact h

private theorem cast57_toZModPow5 (x : ℤ_[7]) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (PadicInt.toZModPow 5 x) = PadicInt.toZMod x :=
  toZMod_comp_toZModPow 5 (by decide) x

private theorem evalV_mapV_hom {R S : Type*} [CommRing R] [CommRing S] (d : ℕ) (φ : R →+* S)
    (v : Stage2.V d R) (x y z : R) :
    Stage2.evalV d (Stage2.mapV d φ v) (φ x) (φ y) (φ z) = φ (Stage2.evalV d v x y z) := by
  simp only [Stage2.evalV, Stage2.mapV, map_sum, map_mul, map_pow]

/-- Exact `ℤ_[7]`-basis of `Stage2.W0 = Stage2.homSpace 4 D0_Q7`. -/
noncomputable def W0_basis_Z7 (q : Fin 6) : Stage2.V 4 ℤ_[7] :=
  Stage2.mulV 2 2 (Stage2.u0_conic ℤ_[7])
    (vecOfFin 2 (Pi.single (q.cast (by decide : (Stage2.reducedMonList 2).length = 6).symm) 1))

/-- Mod-`7^5` list representation of `u0_conic = (X + Y + Z)^2`. -/
def u0_conic_list5 : List ℕ := [1, 2, 2, 1, 2, 1]

/-- Mod-`7^5` list representation of `W0_basis_Z7`. -/
def W0_list5 : List (List ℕ) :=
  (List.range 6).map fun q => mulSpec22.mulMod M5 u0_conic_list5 (stdBasisList 6 q)

private theorem u0_conic_ZMod_eq :
    Stage2.u0_conic (ZMod (7 ^ 5)) =
      vecOfFin 2 fun i => (u0_conic_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  decide +kernel

theorem W0_basis_mod5 (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length) :
    PadicInt.toZModPow 5 (finOfVec 4 (W0_basis_Z7 r) i) =
      ((W0_list5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)) := by
  have hlen2 : (Stage2.reducedMonList 2).length = 6 := by decide
  have hlen4 : (Stage2.reducedMonList 4).length = 14 := by decide
  have hget : W0_list5.getD r.1 [] = mulSpec22.mulMod M5 u0_conic_list5 (stdBasisList 6 r.1) := by
    simp only [W0_list5, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
      Option.map_some, Option.getD_some]
  rw [hget, W0_basis_Z7, mapV_mulV_fin 2 2 (PadicInt.toZModPow 5), Stage2.mapV_u0_conic, u0_conic_ZMod_eq]
  have hstd : Stage2.mapV 2 (PadicInt.toZModPow 5)
      (vecOfFin 2 (Pi.single (r.cast hlen2.symm) (1 : ℤ_[7]))) =
      vecOfFin 2 fun j => ((stdBasisList 6 r.1).getD j.1 0 : ZMod (7 ^ 5)) := by
    ext m
    simp only [Stage2.mapV, vecOfFin, Pi.single_apply,
      stdBasisList_getD 6 r.1 (Stage2.reducedMonEquivFin 2 m).1 (by rw [← hlen2]; exact (Stage2.reducedMonEquivFin 2 m).2)]
    by_cases hm : Stage2.reducedMonEquivFin 2 m = r.cast hlen2.symm
    · simp [hm]
    · have hm1 : (Stage2.reducedMonEquivFin 2 m).1 ≠ r.1 := fun h => hm (Fin.ext h)
      simp [hm, hm1]
  rw [hstd, M5_eq_pow]
  have hcast : (i.cast hlen4).cast hlen4.symm = i := Fin.ext rfl
  have hmul := mulSpec22_eq (M := 7 ^ 5) (by decide) u0_conic_list5 (stdBasisList 6 r.1) (i.cast hlen4) hlen4
  simpa only [hcast, Fin.val_cast] using hmul

theorem W0_basis_span :
    Submodule.span ℚ_[7] (Set.range fun q : Fin 6 =>
      Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (W0_basis_Z7 q)) = Stage2.homSpace 4 D0_Q7 := by
  have hlen2 : (Stage2.reducedMonList 2).length = 6 := by decide
  have hspan_W0 : Submodule.span ℚ_[7] (Set.range fun q : Fin 6 =>
      Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (W0_basis_Z7 q)) = Stage2.W0 ℚ_[7] := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      unfold W0_basis_Z7
      dsimp only
      rw [Stage2.mapV_mulV 2 2, Stage2.mapV_u0_conic]
      exact ⟨_, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have hv : v = ∑ q : Fin 6, (finOfVec 2 v (q.cast hlen2.symm)) •
          Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (vecOfFin 2 (Pi.single (q.cast hlen2.symm) 1)) := by
        ext m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, vecOfFin,
          finOfVec, Pi.single_apply]
        have hkr : ∀ q : Fin 6,
            v ((Stage2.reducedMonEquivFin 2).symm (q.cast hlen2.symm)) *
              (algebraMap ℤ_[7] ℚ_[7]) (if Stage2.reducedMonEquivFin 2 m = q.cast hlen2.symm then 1 else 0) =
            if (Stage2.reducedMonEquivFin 2 m).cast hlen2 = q then
              v ((Stage2.reducedMonEquivFin 2).symm (q.cast hlen2.symm)) else 0 := fun q => by
          by_cases h : Stage2.reducedMonEquivFin 2 m = q.cast hlen2.symm
          · simp [h]
          · have h1 : (Stage2.reducedMonEquivFin 2 m).cast hlen2 ≠ q := fun h2 =>
              h (Fin.ext (congrArg Fin.val h2))
            simp [h, h1]
        simp_rw [hkr]; simp
      rw [hv, map_sum]
      refine Submodule.sum_mem _ fun q _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨q, ?_⟩
      unfold W0_basis_Z7
      dsimp only
      rw [Stage2.mapV_mulV 2 2, Stage2.mapV_u0_conic]
  rw [hspan_W0]
  have hle : Stage2.W0 ℚ_[7] ≤ Stage2.homSpace 4 D0_Q7 := by
    rintro _ ⟨q, rfl⟩ hne
    have hq0 : q ≠ 0 := by rintro rfl; exact hne (by simp)
    rw [Stage2.divHom_mulV 2 2 _ q u0_conic_Q7_ne_zero hq0 hne]
    exact le_add_of_nonneg_right (Stage2.divHom_nonneg 2 q hq0)
  have hinj : Function.Injective (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7])) := by
    intro a b hab
    apply Stage2.toFuncField_injective 2
    have h1 := congrArg (Stage2.toFuncField 4) hab
    rw [Stage2.toFuncField_mulV 2 2, Stage2.toFuncField_mulV 2 2] at h1
    have hu_ff : Stage2.toFuncField 2 (Stage2.u0_conic ℚ_[7]) ≠ 0 := fun h0 =>
      u0_conic_Q7_ne_zero (Stage2.toFuncField_injective 2 (by rwa [map_zero]))
    exact mul_left_cancel₀ hu_ff h1
  have hdim_W0 : Module.finrank ℚ_[7] (Stage2.W0 ℚ_[7]) = 6 := by
    change Module.finrank ℚ_[7] (LinearMap.range (Stage2.mulV 2 2 (Stage2.u0_conic ℚ_[7]))) = 6
    rw [LinearMap.finrank_range_of_inj hinj]
    have hV2 : Module.finrank ℚ_[7] (Stage2.V 2 ℚ_[7]) = 6 := by
      simp only [Stage2.V, Module.finrank_fintype_fun_eq_card]
      rw [Fintype.card_eq.mpr ⟨Stage2.reducedMonEquivFin 2⟩, Fintype.card_fin]
      exact hlen2
    exact hV2
  have hdim_hom : Module.finrank ℚ_[7] (Stage2.homSpace 4 D0_Q7) = 6 := by
    have h4 := Stage2.finrank_homSpace_eq 4 D0_Q7_nonneg (by rw [degDiv_D0_Q7]; norm_num)
    rw [degDiv_D0_Q7] at h4; norm_num at h4; exact h4
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_W0, hdim_hom])

/-! ## Section 2: Base Embedding `E1_div` and Certified `BaseE1Cert` Lift -/

theorem divHom_L0_P0_eq_one :
    Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P0) = 1 := by
  have htoAff : Stage2.toAffFunc 1 (Stage2.L0_V1 ℚ_[7]) =
      Stage2.affY ℚ_[7] + algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) 3 := by
    rw [Stage2.L0_V1, Stage2.linFormV1, map_add, map_add, map_smul, map_smul, map_smul,
      zero_smul ℚ_[7] (Stage2.toAffFunc 1 (Stage2.monToV 1 (R := ℚ_[7]) 1 0 0)), zero_add, one_smul]
    have hY : Stage2.toAffFunc 1 (Stage2.monToV 1 0 1 0) = Stage2.affY ℚ_[7] := by
      change Stage2.homToAff ℚ_[7] (Stage2.toQfHomRing 1 (Stage2.monToV 1 0 1 0)) = _
      rw [Stage2.toQfHomRing_monToV (by decide : 0 + 1 + 0 = 1)]
      change MvPolynomial.aeval ![Stage2.affX ℚ_[7], Stage2.affY ℚ_[7], (1 : Stage2.QfAffRing ℚ_[7])]
        (Stage2.monXYZ ℚ_[7] 0 1 0) = _
      simp [Stage2.monXYZ]
    have hZ : Stage2.toAffFunc 1 (Stage2.monToV 1 (R := ℚ_[7]) 0 0 1) = 1 := by
      change Stage2.homToAff ℚ_[7] (Stage2.toQfHomRing 1 (Stage2.monToV 1 (R := ℚ_[7]) 0 0 1)) = _
      rw [Stage2.toQfHomRing_monToV (by decide : 0 + 0 + 1 = 1)]
      change MvPolynomial.aeval ![Stage2.affX ℚ_[7], Stage2.affY ℚ_[7], (1 : Stage2.QfAffRing ℚ_[7])]
        (Stage2.monXYZ ℚ_[7] 0 0 1) = _
      simp [Stage2.monXYZ]
    rw [hY, hZ, Algebra.smul_def, mul_one]
  have hinf : Stage2.infEmb ℚ_[7] .P0 (Stage2.toFuncField 1 (Stage2.L0_V1 ℚ_[7])) =
      Stage2.laurentTInv ℚ_[7] + HahnSeries.C (3 : ℚ_[7]) := by
    change Stage2.infEmb ℚ_[7] .P0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (Stage2.toAffFunc 1 (Stage2.L0_V1 ℚ_[7]))) = _
    rw [htoAff, map_add, map_add, Stage2.infEmb_affY,
      ← IsScalarTower.algebraMap_apply ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]),
      Stage2.infEmb_algebraMap_F]
  have hord : (Stage2.laurentTInv ℚ_[7] + HahnSeries.C (3 : ℚ_[7])).order = -1 := by
    set s := Stage2.laurentTInv ℚ_[7] + HahnSeries.C (3 : ℚ_[7])
    have hc_neg1 : s.coeff (-1) = 1 := by
      simp [s, Stage2.laurentTInv, HahnSeries.C_apply]
    have hc_lt : ∀ m : ℤ, m < -1 → s.coeff m = 0 := fun m hm => by
      have hm1 : m ≠ -1 := by omega
      have hm0 : m ≠ 0 := by omega
      simp [s, Stage2.laurentTInv, HahnSeries.C_apply, hm1, hm0]
    have hs_ne : s ≠ 0 := fun h0 => by
      have h1 := hc_neg1
      rw [h0, HahnSeries.coeff_zero] at h1
      exact zero_ne_one h1
    have hle : s.order ≤ -1 :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [hc_neg1]; exact one_ne_zero)
    have hge : -1 ≤ s.order := by
      by_contra hlt; push Not at hlt
      exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hs_ne).symm (hc_lt _ hlt)
    omega
  unfold Stage2.divHom
  rw [Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply, one_smul, Stage2.H_Z_apply_P0]
  have hordAt : Stage2.ordAt (Stage2.Place.inf .P0)
      (Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) = -1 := by
    change (Stage2.infEmb ℚ_[7] .P0 (Stage2.toFuncField 1 (Stage2.L0_V1 ℚ_[7]))).order = -1
    rw [hinf, hord]
  rw [hordAt]; norm_num

theorem divHom_L0_P1_eq_zero :
    Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P1) = 0 := by
  have hge : 0 ≤ Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P1) :=
    Stage2.divHom_nonneg 1 _ _ _
  have hnot : ¬ (0 < Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P1)) := by
    rw [← Stage2.ptPlace_P1 ℚ_[7], Stage2.P1_pt, Stage2.divHom_ptPlace_pos_iff]
    rw [Stage2.evalV_L0_V1 0 1 0 (by simp [qfPoly])]; norm_num
  omega

theorem divHom_L0_P2_eq_zero :
    Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P2) = 0 := by
  have hge : 0 ≤ Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P2) :=
    Stage2.divHom_nonneg 1 _ _ _
  have hnot : ¬ (0 < Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.Place.inf .P2)) := by
    rw [← Stage2.ptPlace_P2 ℚ_[7], Stage2.P2_pt, Stage2.divHom_ptPlace_pos_iff]
    rw [Stage2.evalV_L0_V1 1 1 0 (by simp [qfPoly])]; norm_num
  omega

/-- The degree-8 effective divisor `E_1(P) = divHom 1 L1 + [P] + (divHom 1 L0 - [P0])`
representing `[P] - [P0] ∈ Pic0 ℚ_[7]` relative to `D0_Q7`. -/
noncomputable def E1_div (P : Stage2.QfPoint ℚ_[7]) : Stage2.Div ℚ_[7] :=
  Stage2.divHom 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero +
    Finsupp.single (Stage2.ptPlace P) 1 +
    (Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero -
      Finsupp.single (Stage2.Place.inf .P0) 1)

theorem E1_div_nonneg (P : Stage2.QfPoint ℚ_[7]) : 0 ≤ E1_div P := by
  intro v
  simp only [E1_div, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.zero_apply]
  have hL1 : 0 ≤ Stage2.divHom 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero v :=
    Stage2.divHom_nonneg 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero v
  have hL0 : 0 ≤ Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero v :=
    Stage2.divHom_nonneg 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero v
  have hP : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace P) (1 : ℤ) v := by
    by_cases hv : Stage2.ptPlace P = v <;> simp [hv]
  have hsub : 0 ≤ Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero v -
      Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ) v := by
    by_cases hv : Stage2.Place.inf .P0 = v
    · subst hv; rw [divHom_L0_P0_eq_one, Finsupp.single_eq_same]; norm_num
    · rw [Finsupp.single_eq_of_ne (Ne.symm hv), sub_zero]; exact hL0
  omega

theorem degDiv_E1_div (P : Stage2.QfPoint ℚ_[7]) : Stage2.degDiv (E1_div P) = 8 := by
  unfold E1_div
  rw [map_add, map_add, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_divHom,
    Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hP0 : Stage2.placeDeg (Stage2.Place.inf .P0 : Stage2.Place ℚ_[7]) = 1 := rfl
  rw [hP0]; norm_num

theorem E1_div_sub_D0 (P : Stage2.QfPoint ℚ_[7]) :
    Finsupp.single (Stage2.ptPlace P) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 =
      (E1_div P - D0_Q7) + Stage2.divFuncRaw
        (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
         Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) := by
  have hratio : Stage2.divFuncRaw
      (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
       Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) =
      Stage2.divHom 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero -
      Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero := by
    ext v
    simp only [Stage2.divHom, Finsupp.sub_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply,
      Stage2.ordAt_div]
    ring
  rw [hratio, E1_div, D0_Q7_eq_two_mul_L1, two_smul]
  abel

/-- Mod-`7^5` list representation of `L1 = X + Y + Z`. -/
def L1_list5 : List ℕ := [1, 1, 1]

private theorem L1_ZMod_eq :
    Stage2.L1_V1 (ZMod (7 ^ 5)) = vecOfFin 1 fun i => (L1_list5.getD i.1 0 : ZMod (7 ^ 5)) := by
  decide +kernel

/-- Exact integer certificate for `homSpace 4 (E1_div P)` using `L0 = Y + 3*Z`, `L1 = X + Y + Z`. -/
structure BaseE1Cert where
  px : ℤ
  py : ℤ
  pz : ℤ
  gRows : List (List ℤ)
  hRows : List (List ℤ)
  piv6 : List ℕ
  inv6_7 : List (List ℕ)

/-- Mod-`7^5` basis rows `mul(L1, gRows) mod 7^5` derived deterministically from `BaseE1Cert`. -/
def BaseE1Cert.B1_5 (c : BaseE1Cert) : List (List ℕ) :=
  (List.range 6).map fun r =>
    let gr5 := (c.gRows.getD r []).map fun x => Int.toNat (Int.emod x (M5 : ℤ))
    mulSpec13.mulMod M5 L1_list5 gr5

/-- Exact `ℤ`-cubic `g_r ∈ V 3 ℤ` from row `r` of `BaseE1Cert`. -/
def BaseE1Cert.gVec (c : BaseE1Cert) (r : Fin 6) : Stage2.V 3 ℤ :=
  vecOfFin 3 fun i => (c.gRows.getD r.1 []).getD i.1 0

/-- Exact `ℤ`-cubic `h_r ∈ V 3 ℤ` from row `r` of `BaseE1Cert`. -/
def BaseE1Cert.hVec (c : BaseE1Cert) (r : Fin 6) : Stage2.V 3 ℤ :=
  vecOfFin 3 fun i => (c.hRows.getD r.1 []).getD i.1 0

/-- Decidable pure-`Nat` shape and mod-7 rank-6 checker for `BaseE1Cert`. -/
def BaseE1Cert.check (c : BaseE1Cert) : Bool :=
  (c.piv6.length == 6) &&
  (c.piv6.all fun idx => decide (idx < 14)) &&
  (c.gRows.length == 6) &&
  (c.hRows.length == 6) &&
  (c.gRows.all fun r => r.length == 10) &&
  (c.hRows.all fun r => r.length == 10) &&
  (let B1 := c.B1_5
   let A6_7 := (List.range 6).map fun i =>
     let col := c.piv6.getD i 0
     (List.range 6).map fun r => Nat.mod ((B1.getD r []).getD col 0) 7
   checkMatMulId 7 6 A6_7 c.inv6_7)

private theorem intToNat_emod_M5_cast (x : ℤ) :
    ((Int.toNat (Int.emod x (M5 : ℤ)) : ℕ) : ZMod (7 ^ 5)) = (x : ZMod (7 ^ 5)) := by
  have hM5 : (0 : ℤ) < (M5 : ℤ) := by decide
  have hnn : 0 ≤ Int.emod x (M5 : ℤ) := Int.emod_nonneg x (by omega)
  have h1 : ((Int.toNat (Int.emod x (M5 : ℤ)) : ℕ) : ℤ) = Int.emod x (M5 : ℤ) :=
    Int.toNat_of_nonneg hnn
  have h2 : ((Int.toNat (Int.emod x (M5 : ℤ)) : ℕ) : ZMod (7 ^ 5)) =
      ((Int.emod x (M5 : ℤ) : ℤ) : ZMod (7 ^ 5)) := by
    rw [← h1]; simp
  have hdiv : (M5 : ℤ) * Int.ediv x (M5 : ℤ) + Int.emod x (M5 : ℤ) = x :=
    Int.mul_ediv_add_emod x (M5 : ℤ)
  have h3 := congrArg (fun t : ℤ => (t : ZMod (7 ^ 5))) hdiv
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, M5_eq_pow, ZMod.natCast_self, zero_mul, zero_add] at h3
  exact h2.trans h3

/-- **Certified Base Step Lift (`embed_with_L0_lift`)**:
Given a `BaseE1Cert` passing `c.check = true` for a rational point `P = (px : py : pz)` with
`L0(P) = py + 3*pz ≠ 0`, produces an exact `ℤ_[7]`-basis `b1 : Fin 6 → V 4 ℤ_[7]` spanning
`Stage2.homSpace 4 (E1_div P)` whose mod-`7^5` reduction equals `c.B1_5`! -/
theorem embed_with_L0_lift (c : BaseE1Cert) (hchk : c.check = true)
    (heval : ∀ r : Fin 6, Stage2.evalV 3 (c.gVec r) c.px c.py c.pz = 0)
    (hmulZ : ∀ r : Fin 6, Stage2.mulV 1 3 (Z_V1 ℤ) (c.gVec r) = Stage2.mulV 1 3 (Stage2.L0_V1 ℤ) (c.hVec r))
    (hne : (c.px : ℚ_[7]) ≠ 0 ∨ (c.py : ℚ_[7]) ≠ 0 ∨ (c.pz : ℚ_[7]) ≠ 0)
    (hQ : qfPoly (c.px : ℚ_[7]) (c.py : ℚ_[7]) (c.pz : ℚ_[7]) = 0)
    (hL0_ne : (c.py : ℚ_[7]) + 3 * (c.pz : ℚ_[7]) ≠ 0) :
    let P : Stage2.QfPoint ℚ_[7] := Stage2.mkPt (c.px : ℚ_[7]) (c.py : ℚ_[7]) (c.pz : ℚ_[7]) hne hQ
    ∃ b1 : Fin 6 → Stage2.V 4 ℤ_[7],
      Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (b1 r)) =
        Stage2.homSpace 4 (E1_div P) ∧
      ∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
        PadicInt.toZModPow 5 (finOfVec 4 (b1 r) i) = ((c.B1_5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)) := by
  intro P
  unfold BaseE1Cert.check at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hpiv_len, hpiv_lt⟩, hg_len⟩, hh_len⟩, hg_rlen⟩, hh_rlen⟩, hA6_id⟩
  have hlen3 : (Stage2.reducedMonList 3).length = 10 := by decide
  have hlen4 : (Stage2.reducedMonList 4).length = 14 := by decide
  let φQ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let cast57 : ZMod (7 ^ 5) →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
  let gZ : Fin 6 → Stage2.V 3 ℤ := c.gVec
  let hZ : Fin 6 → Stage2.V 3 ℤ := c.hVec
  let gZ7 : Fin 6 → Stage2.V 3 ℤ_[7] := fun r => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (gZ r)
  let b1 : Fin 6 → Stage2.V 4 ℤ_[7] := fun r => Stage2.mulV 1 3 (Stage2.L1_V1 ℤ_[7]) (gZ7 r)
  -- 1. Mod-`7^5` congruence `finOfVec 4 (b1 r) i ≡ c.B1_5[r][i] (mod 7^5)`
  have hb1_mod5 : ∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
      φ5 (finOfVec 4 (b1 r) i) = ((c.B1_5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5)) := by
    intro r i
    have hr_len : r.1 < c.gRows.length := by rw [hg_len]; exact r.2
    have hrow_len : (c.gRows.getD r.1 []).length = 10 := by
      have hmem : c.gRows.getD r.1 [] ∈ c.gRows := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_len, Option.getD_some]
        exact List.getElem_mem hr_len
      exact hg_rlen _ hmem
    have hget : c.B1_5.getD r.1 [] = mulSpec13.mulMod M5 L1_list5
        ((c.gRows.getD r.1 []).map fun x => Int.toNat (Int.emod x (M5 : ℤ))) := by
      simp only [BaseE1Cert.B1_5, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range r.2, Option.map_some, Option.getD_some]
    rw [hget]
    change φ5 (finOfVec 4 (Stage2.mulV 1 3 (Stage2.L1_V1 ℤ_[7]) (gZ7 r)) i) = _
    rw [mapV_mulV_fin 1 3 φ5, Stage2.mapV_L1_V1, L1_ZMod_eq]
    have hg5 : Stage2.mapV 3 φ5 (gZ7 r) =
        vecOfFin 3 fun j => ((((c.gRows.getD r.1 []).map fun x =>
          Int.toNat (Int.emod x (M5 : ℤ))).getD j.1 0 : ℕ) : ZMod (7 ^ 5)) := by
      ext m
      have hj : (Stage2.reducedMonEquivFin 3 m).1 < (c.gRows.getD r.1 []).length := by
        rw [hrow_len, ← hlen3]; exact (Stage2.reducedMonEquivFin 3 m).2
      simp only [Stage2.mapV, gZ7, gZ, BaseE1Cert.gVec, vecOfFin]
      conv_rhs =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
          Option.map_some, Option.getD_some, intToNat_emod_M5_cast]
      conv_lhs =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp
    rw [hg5]
    set g5 := (c.gRows.getD r.1 []).map fun x => Int.toNat (Int.emod x (M5 : ℤ))
    have hM5 : mulSpec13.mulMod M5 L1_list5 g5 = mulSpec13.mulMod (7 ^ 5) L1_list5 g5 := by
      rw [M5_eq_pow]
    rw [hM5]
    have hcast : (i.cast hlen4).cast hlen4.symm = i := Fin.ext rfl
    have hmul := mulSpec13_eq (M := 7 ^ 5) (by decide) L1_list5 g5 (i.cast hlen4) hlen4
    simpa only [hcast, Fin.val_cast] using hmul
  -- 2. Linear independence over `ℚ_[7]` from mod-7 invertibility on `piv6`
  let pivFin : Fin 6 → Fin (Stage2.reducedMonList 4).length := fun i =>
    ⟨c.piv6.getD i.1 0, by
      rw [hlen4]
      have hi : i.1 < c.piv6.length := by rw [hpiv_len]; exact i.2
      have hmem : c.piv6.getD i.1 0 ∈ c.piv6 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact hpiv_lt _ hmem⟩
  let A6 : Matrix (Fin 6) (Fin 6) ℤ_[7] := Matrix.of fun i r => finOfVec 4 (b1 r) (pivFin i)
  have hA6_7 : A6.map φ7 = matOfRows 7 6 6
      ((List.range 6).map fun i =>
        let col := c.piv6.getD i 0
        (List.range 6).map fun r => Nat.mod ((c.B1_5.getD r []).getD col 0) 7) := by
    ext i r
    simp only [A6, Matrix.map_apply, Matrix.of_apply, matOfRows,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
      List.getElem?_range r.2, Option.map_some, Option.getD_some, natCast_natMod_zmod]
    rw [← cast57_toZModPow5, hb1_mod5 r (pivFin i), map_natCast]
    simp only [pivFin, List.getD_eq_getElem?_getD]
  have hA6_unit : IsUnit A6.det :=
    isUnit_det_of_mod7_inv A6 (matOfRows 7 6 6 c.inv6_7)
      (by rw [hA6_7]; exact checkMatMulId_sound _ _ hA6_id)
  have hb1_li : LinearIndependent ℚ_[7] (fun r : Fin 6 => Stage2.mapV 4 φQ (b1 r)) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hmul0 : A6.map φQ *ᵥ coeff = 0 := by
      ext i
      have hi := congrFun hsum ((Stage2.reducedMonEquivFin 4).symm (pivFin i))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Stage2.mapV] at hi
      simp only [Matrix.mulVec, dotProduct, A6, Matrix.map_apply, Matrix.of_apply, finOfVec, mul_comm]
      exact hi
    have hinv : A6⁻¹.map φQ * A6.map φQ = 1 := by
      have hm := congrArg (Matrix.map · φQ) (Matrix.nonsing_inv_mul A6 hA6_unit)
      rwa [Matrix.map_mul, Matrix.map_one φQ (map_zero _) (map_one _)] at hm
    have hc0 : coeff = 0 := by
      calc coeff = (1 : Matrix (Fin 6) (Fin 6) ℚ_[7]) *ᵥ coeff := (Matrix.one_mulVec coeff).symm
        _ = (A6⁻¹.map φQ * A6.map φQ) *ᵥ coeff := by rw [hinv]
        _ = A6⁻¹.map φQ *ᵥ (A6.map φQ *ᵥ coeff) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    intro r; exact congrFun hc0 r
  -- 3. Membership `b1 r ∈ homSpace 4 (E1_div P)` for each `r : Fin 6`!
  have hb1_mem : ∀ r : Fin 6, Stage2.mapV 4 φQ (b1 r) ∈ Stage2.homSpace 4 (E1_div P) := by
    intro r hb_ne
    have hgeval0 : Stage2.evalV 3 (gZ r) c.px c.py c.pz = 0 := heval r
    have hmul_eqZ : Stage2.mulV 1 3 (Z_V1 ℤ) (gZ r) = Stage2.mulV 1 3 (Stage2.L0_V1 ℤ) (hZ r) := hmulZ r
    let gQ : Stage2.V 3 ℚ_[7] := Stage2.mapV 3 (Int.castRingHom ℚ_[7]) (gZ r)
    let hQ_v : Stage2.V 3 ℚ_[7] := Stage2.mapV 3 (Int.castRingHom ℚ_[7]) (hZ r)
    have hb_eq : Stage2.mapV 4 φQ (b1 r) = Stage2.mulV 1 3 (Stage2.L1_V1 ℚ_[7]) gQ := by
      have hcomp : Stage2.mapV 3 φQ (gZ7 r) = gQ := by
        ext m; simp [gZ7, gQ, Stage2.mapV]
      change Stage2.mapV 4 φQ (Stage2.mulV 1 3 (Stage2.L1_V1 ℤ_[7]) (gZ7 r)) = _
      rw [Stage2.mapV_mulV 1 3, Stage2.mapV_L1_V1, hcomp]
    have hgQ_ne : gQ ≠ 0 := by
      intro h0; apply hb_ne; rw [hb_eq, h0, map_zero]
    have hmul_eqQ : Stage2.mulV 1 3 (Z_V1 ℚ_[7]) gQ = Stage2.mulV 1 3 (Stage2.L0_V1 ℚ_[7]) hQ_v := by
      have hm := congrArg (Stage2.mapV 4 (Int.castRingHom ℚ_[7])) hmul_eqZ
      rw [Stage2.mapV_mulV 1 3, Stage2.mapV_mulV 1 3, mapV_Z_V1, Stage2.mapV_L0_V1] at hm
      exact hm
    have hZg_ne : Stage2.mulV 1 3 (Z_V1 ℚ_[7]) gQ ≠ 0 := by
      intro h0
      have hff := congrArg (Stage2.toFuncField 4) h0
      rw [Stage2.toFuncField_mulV 1 3, toFuncField_Z_V1, one_mul, map_zero] at hff
      exact hgQ_ne (Stage2.toFuncField_injective 3 (by rwa [map_zero]))
    have hhQ_ne : hQ_v ≠ 0 := by
      intro h0; rw [h0, map_zero] at hmul_eqQ; exact hZg_ne hmul_eqQ
    have hdiv_eq : Stage2.H_Z ℚ_[7] + Stage2.divHom 3 gQ hgQ_ne =
        Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero + Stage2.divHom 3 hQ_v hhQ_ne := by
      rw [← divHom_Z_V1, ← Stage2.divHom_mulV 1 3 (Z_V1 ℚ_[7]) gQ Z_V1_Q7_ne_zero hgQ_ne hZg_ne]
      have hL0h_ne : Stage2.mulV 1 3 (Stage2.L0_V1 ℚ_[7]) hQ_v ≠ 0 := hmul_eqQ ▸ hZg_ne
      rw [← Stage2.divHom_mulV 1 3 (Stage2.L0_V1 ℚ_[7]) hQ_v L0_V1_Q7_ne_zero hhQ_ne hL0h_ne]
      have hcongr : ∀ {u v : Stage2.V 4 ℚ_[7]} (huv : u = v) (hu : u ≠ 0) (hv : v ≠ 0),
          Stage2.divHom 4 u hu = Stage2.divHom 4 v hv := by rintro _ _ rfl _ _; rfl
      exact hcongr hmul_eqQ hZg_ne hL0h_ne
    have hdiv_g_P : 1 ≤ Stage2.divHom 3 gQ hgQ_ne (Stage2.ptPlace P) := by
      have hpos : 0 < Stage2.divHom 3 gQ hgQ_ne (Stage2.ptPlace P) := by
        rw [Stage2.divHom_ptPlace_pos_iff]
        have hev := congrArg (Int.castRingHom ℚ_[7]) hgeval0
        rw [map_zero] at hev
        rw [← evalV_mapV_hom 3 (Int.castRingHom ℚ_[7]) (gZ r) c.px c.py c.pz] at hev
        exact hev
      omega
    have hL0_P_zero : Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.ptPlace P) = 0 := by
      have hge : 0 ≤ Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.ptPlace P) :=
        Stage2.divHom_nonneg 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.ptPlace P)
      have hnot : ¬ (0 < Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero (Stage2.ptPlace P)) := by
        rw [Stage2.divHom_ptPlace_pos_iff, Stage2.evalV_L0_V1 _ _ _ hQ]
        exact hL0_ne
      omega
    have hdiv_g_ge : Finsupp.single (Stage2.ptPlace P) 1 +
        (Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero -
          Finsupp.single (Stage2.Place.inf .P0) 1) ≤ Stage2.divHom 3 gQ hgQ_ne := by
      intro v
      simp only [Finsupp.add_apply, Finsupp.sub_apply]
      by_cases hvP : Stage2.ptPlace P = v
      · subst hvP
        rw [Finsupp.single_eq_same, hL0_P_zero]
        have hP0_nn : (0 : ℤ) ≤ Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ) (Stage2.ptPlace P) := by
          by_cases h0 : Stage2.Place.inf .P0 = Stage2.ptPlace P <;> simp [h0]
        omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm hvP), zero_add]
        rcases v with w | p
        · have hfin := congrArg (fun D : Stage2.Div ℚ_[7] => D (Stage2.Place.fin w)) hdiv_eq
          simp only [Finsupp.add_apply, Stage2.H_Z_apply_fin, zero_add] at hfin
          have hh_nn : 0 ≤ Stage2.divHom 3 hQ_v hhQ_ne (Stage2.Place.fin w) :=
            Stage2.divHom_nonneg 3 hQ_v hhQ_ne (Stage2.Place.fin w)
          have hne0 : (Stage2.Place.fin w : Stage2.Place ℚ_[7]) ≠ Stage2.Place.inf .P0 := by simp [Stage2.Place.fin, Stage2.Place.inf]
          change (Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) (Stage2.Place.fin w) -
            (Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)) (Stage2.Place.fin w) ≤ _
          rw [Finsupp.single_eq_of_ne hne0, sub_zero, hfin]; omega
        · cases p with
          | P0 =>
            change (Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) (Stage2.Place.inf .P0) -
              (Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)) (Stage2.Place.inf .P0) ≤ _
            rw [divHom_L0_P0_eq_one, Finsupp.single_eq_same, sub_self]
            exact Stage2.divHom_nonneg 3 gQ hgQ_ne _
          | P1 =>
            have hne0 : (Stage2.Place.inf .P1 : Stage2.Place ℚ_[7]) ≠ Stage2.Place.inf .P0 := by simp [Stage2.Place.inf]
            change (Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) (Stage2.Place.inf .P1) -
              (Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)) (Stage2.Place.inf .P1) ≤ _
            rw [divHom_L0_P1_eq_zero, Finsupp.single_eq_of_ne hne0, sub_zero]
            exact Stage2.divHom_nonneg 3 gQ hgQ_ne _
          | P2 =>
            have hne0 : (Stage2.Place.inf .P2 : Stage2.Place ℚ_[7]) ≠ Stage2.Place.inf .P0 := by simp [Stage2.Place.inf]
            change (Stage2.divHom 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) (Stage2.Place.inf .P2) -
              (Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)) (Stage2.Place.inf .P2) ≤ _
            rw [divHom_L0_P2_eq_zero, Finsupp.single_eq_of_ne hne0, sub_zero]
            exact Stage2.divHom_nonneg 3 gQ hgQ_ne _
    have hdiv_b : Stage2.divHom 4 (Stage2.mapV 4 φQ (b1 r)) hb_ne =
        Stage2.divHom 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero + Stage2.divHom 3 gQ hgQ_ne := by
      have hne' : Stage2.mulV 1 3 (Stage2.L1_V1 ℚ_[7]) gQ ≠ 0 := hb_eq ▸ hb_ne
      have h1 := Stage2.divHom_mulV 1 3 (Stage2.L1_V1 ℚ_[7]) gQ L1_V1_Q7_ne_zero hgQ_ne hne'
      have hcongr : ∀ {u v : Stage2.V 4 ℚ_[7]} (huv : u = v) (hu : u ≠ 0) (hv : v ≠ 0),
          Stage2.divHom 4 u hu = Stage2.divHom 4 v hv := by rintro _ _ rfl _ _; rfl
      exact (hcongr hb_eq hb_ne hne').trans h1
    rw [hdiv_b, E1_div, add_assoc]
    exact add_le_add (le_refl _) hdiv_g_ge
  -- 4. Compare dimensions (`6 = 6`)
  have hle : Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 φQ (b1 r)) ≤
      Stage2.homSpace 4 (E1_div P) := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hb1_mem r
  have hdim : Module.finrank ℚ_[7] (Stage2.homSpace 4 (E1_div P)) = 6 := by
    have h4 := Stage2.finrank_homSpace_eq 4 (E1_div_nonneg P) (by rw [degDiv_E1_div]; norm_num)
    rw [degDiv_E1_div] at h4; norm_num at h4; exact h4
  refine ⟨b1, Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hb1_li, Fintype.card_fin, hdim]), hb1_mod5⟩

/-! ## Section 3: 14-Step Khuri-Makdisi Chain Lifting (`kmChain14_lift`) -/

/-- Exact exponent vector for the 14-flip chain computing `659 • (E1 - D0)`. -/
def hExps14 : Fin 14 → ℤ :=
  ![257, -128, 128, -64, 32, -16, 16, -8, 4, -2, 1, -1, 1, -1]

/-- Helper: `divFuncRaw (f / u0^3) = (Eflip - D0) + (Ex - D0) + (Ey - D0)` for a single flip. -/
private theorem divFuncRaw_flip_step {Ex Ey : Stage2.Div ℚ_[7]}
    {f : Stage2.V 6 ℤ_[7]} (hf : Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f ≠ 0) :
    let Eflip := Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f) hf - (Ex + Ey)
    let u := Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f) hf /
      Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero
    Eflip - D0_Q7 = -(Ex - D0_Q7) - (Ey - D0_Q7) + Stage2.divFuncRaw u := by
  intro Eflip u
  have hu : Stage2.divFuncRaw u =
      Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f) hf - 3 • D0_Q7 := by
    rw [← divHom_u0_cube]
    ext v
    simp only [u, Stage2.divHom, Finsupp.sub_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply,
      Stage2.ordAt_div]
    ring
  rw [hu]
  change (Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f) hf - (Ex + Ey)) - D0_Q7 =
    -(Ex - D0_Q7) - (Ey - D0_Q7) + (Stage2.divHom 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) f) hf - 3 • D0_Q7)
  rw [show (3 : ℕ) • D0_Q7 = D0_Q7 + D0_Q7 + D0_Q7 by abel]
  abel

private theorem divFuncRaw_zpow (u : (Stage2.QfFuncField ℚ_[7])ˣ) (n : ℤ) :
    Stage2.divFuncRaw (u ^ n) = n • Stage2.divFuncRaw u := by
  ext v; simp [Stage2.divFuncRaw_apply, Stage2.ordAt_zpow]

private theorem divFuncRaw_finset_prod {ι : Type*} (s : Finset ι)
    (u : ι → (Stage2.QfFuncField ℚ_[7])ˣ) :
    Stage2.divFuncRaw (∏ i ∈ s, u i) = ∑ i ∈ s, Stage2.divFuncRaw (u i) := by
  induction s using Finset.induction with
  | empty => simp [Stage2.divFuncRaw_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Stage2.divFuncRaw_mul, ih, Finset.sum_insert ha]

private theorem chain14_int_identity
    (x y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℤ)
    (dF : Fin 14 → ℤ)
    (h0 : y0 = -x - x + dF 0) (h1 : y1 = -y0 - y0 + dF 1)
    (h2 : y2 = -x - y1 + dF 2) (h3 : y3 = -y2 - y2 + dF 3)
    (h4 : y4 = -y3 - y3 + dF 4) (h5 : y5 = -y4 - y4 + dF 5)
    (h6 : y6 = -x - y5 + dF 6) (h7 : y7 = -y6 - y6 + dF 7)
    (h8 : y8 = -y7 - y7 + dF 8) (h9 : y9 = -y8 - y8 + dF 9)
    (h10 : y10 = -y9 - y9 + dF 10) (h11 : y11 = -y0 - y10 + dF 11)
    (h12 : y12 = -x - y11 + dF 12) (h13 : y13 = -y12 - 0 + dF 13) :
    659 * x = y13 + ∑ k : Fin 14, hExps14 k * dF k := by
  have q0 : y0 = -2 * x + dF 0 := by rw [h0]; ring
  have q1 : y1 = 4 * x - 2 * dF 0 + dF 1 := by rw [h1, q0]; ring
  have q2 : y2 = -5 * x + 2 * dF 0 - dF 1 + dF 2 := by rw [h2, q1]; ring
  have q3 : y3 = 10 * x - 4 * dF 0 + 2 * dF 1 - 2 * dF 2 + dF 3 := by rw [h3, q2]; ring
  have q4 : y4 = -20 * x + 8 * dF 0 - 4 * dF 1 + 4 * dF 2 - 2 * dF 3 + dF 4 := by rw [h4, q3]; ring
  have q5 : y5 = 40 * x - 16 * dF 0 + 8 * dF 1 - 8 * dF 2 + 4 * dF 3 - 2 * dF 4 + dF 5 := by rw [h5, q4]; ring
  have q6 : y6 = -41 * x + 16 * dF 0 - 8 * dF 1 + 8 * dF 2 - 4 * dF 3 + 2 * dF 4 - dF 5 + dF 6 := by rw [h6, q5]; ring
  have q7 : y7 = 82 * x - 32 * dF 0 + 16 * dF 1 - 16 * dF 2 + 8 * dF 3 - 4 * dF 4 + 2 * dF 5 - 2 * dF 6 + dF 7 := by rw [h7, q6]; ring
  have q8 : y8 = -164 * x + 64 * dF 0 - 32 * dF 1 + 32 * dF 2 - 16 * dF 3 + 8 * dF 4 - 4 * dF 5 + 4 * dF 6 - 2 * dF 7 + dF 8 := by rw [h8, q7]; ring
  have q9 : y9 = 328 * x - 128 * dF 0 + 64 * dF 1 - 64 * dF 2 + 32 * dF 3 - 16 * dF 4 + 8 * dF 5 - 8 * dF 6 + 4 * dF 7 - 2 * dF 8 + dF 9 := by rw [h9, q8]; ring
  have q10 : y10 = -656 * x + 256 * dF 0 - 128 * dF 1 + 128 * dF 2 - 64 * dF 3 + 32 * dF 4 - 16 * dF 5 + 16 * dF 6 - 8 * dF 7 + 4 * dF 8 - 2 * dF 9 + dF 10 := by rw [h10, q9]; ring
  have q11 : y11 = 658 * x - 257 * dF 0 + 128 * dF 1 - 128 * dF 2 + 64 * dF 3 - 32 * dF 4 + 16 * dF 5 - 16 * dF 6 + 8 * dF 7 - 4 * dF 8 + 2 * dF 9 - dF 10 + dF 11 := by rw [h11, q0, q10]; ring
  have q12 : y12 = -659 * x + 257 * dF 0 - 128 * dF 1 + 128 * dF 2 - 64 * dF 3 + 32 * dF 4 - 16 * dF 5 + 16 * dF 6 - 8 * dF 7 + 4 * dF 8 - 2 * dF 9 + dF 10 - dF 11 + dF 12 := by rw [h12, q11]; ring
  have q13 : y13 = 659 * x - 257 * dF 0 + 128 * dF 1 - 128 * dF 2 + 64 * dF 3 - 32 * dF 4 + 16 * dF 5 - 16 * dF 6 + 8 * dF 7 - 4 * dF 8 + 2 * dF 9 - dF 10 + dF 11 - dF 12 + dF 13 := by rw [h13, q12]; ring
  have hsum : (∑ k : Fin 14, hExps14 k * dF k) =
      257 * dF 0 - 128 * dF 1 + 128 * dF 2 - 64 * dF 3 +
      32 * dF 4 - 16 * dF 5 + 16 * dF 6 - 8 * dF 7 +
      4 * dF 8 - 2 * dF 9 + dF 10 - dF 11 + dF 12 - dF 13 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change 257 * dF 0 + (-128 * dF 1 + (128 * dF 2 + (-64 * dF 3 +
      (32 * dF 4 + (-16 * dF 5 + (16 * dF 6 + (-8 * dF 7 +
      (4 * dF 8 + (-2 * dF 9 + (1 * dF 10 + (-1 * dF 11 +
      (1 * dF 12 + -1 * dF 13)))))))))))) = _
    ring
  rw [q13, hsum]; ring

/-- **14-Step Khuri-Makdisi Chain Lifting Theorem (`kmChain14_lift`)**:
Given an exact `BaseE1Cert` for `P` and 14 `KmFlipCert`s (`s0..s13`) verified independently
against the fixed 14-flip addition chain for `659`, lifts the ENTIRE chain to exact `ℤ_[7]`-objects:
- effective degree-8 `E_norm`, `b_norm : Fin 6 → V 4 ℤ_[7]` spanning `homSpace 4 E_norm` with
  `b_norm ≡ s13.Bflip_5 (mod 7^5)`,
- 14 exact sextics `fSteps : Fin 14 → V 6 ℤ_[7]` (`fSteps i ≠ 0` over `ℚ_[7]`) with
  `fSteps i ≡ s_i.fVec5 (mod 7^5)`,
- exact divisor identity:
  `659 • ([P] - [P0]) = (E_norm - D0_Q7) + divFuncRaw ((L1/L0)^659 * ∏ i : Fin 14, (fSteps i / u0^3)^(hExps14 i))`! -/
theorem kmChain14_lift (base : BaseE1Cert) (hbase : base.check = true)
    (heval : ∀ r : Fin 6, Stage2.evalV 3 (base.gVec r) base.px base.py base.pz = 0)
    (hmulZ : ∀ r : Fin 6, Stage2.mulV 1 3 (Z_V1 ℤ) (base.gVec r) = Stage2.mulV 1 3 (Stage2.L0_V1 ℤ) (base.hVec r))
    (hne : (base.px : ℚ_[7]) ≠ 0 ∨ (base.py : ℚ_[7]) ≠ 0 ∨ (base.pz : ℚ_[7]) ≠ 0)
    (hQ : qfPoly (base.px : ℚ_[7]) (base.py : ℚ_[7]) (base.pz : ℚ_[7]) = 0)
    (hL0_ne : (base.py : ℚ_[7]) + 3 * (base.pz : ℚ_[7]) ≠ 0)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 : KmFlipCert)
    (h0 : s0.check base.B1_5 base.B1_5 = true)
    (h1 : s1.check s0.Bflip_5 s0.Bflip_5 = true)
    (h2 : s2.check base.B1_5 s1.Bflip_5 = true)
    (h3 : s3.check s2.Bflip_5 s2.Bflip_5 = true)
    (h4 : s4.check s3.Bflip_5 s3.Bflip_5 = true)
    (h5 : s5.check s4.Bflip_5 s4.Bflip_5 = true)
    (h6 : s6.check base.B1_5 s5.Bflip_5 = true)
    (h7 : s7.check s6.Bflip_5 s6.Bflip_5 = true)
    (h8 : s8.check s7.Bflip_5 s7.Bflip_5 = true)
    (h9 : s9.check s8.Bflip_5 s8.Bflip_5 = true)
    (h10 : s10.check s9.Bflip_5 s9.Bflip_5 = true)
    (h11 : s11.check s0.Bflip_5 s10.Bflip_5 = true)
    (h12 : s12.check base.B1_5 s11.Bflip_5 = true)
    (h13 : s13.check s12.Bflip_5 W0_list5 = true) :
    let P : Stage2.QfPoint ℚ_[7] := Stage2.mkPt (base.px : ℚ_[7]) (base.py : ℚ_[7]) (base.pz : ℚ_[7]) hne hQ
    let sArr : Fin 14 → KmFlipCert := ![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
    ∃ (E_norm : Stage2.Div ℚ_[7]) (b_norm : Fin 6 → Stage2.V 4 ℤ_[7])
      (fSteps : Fin 14 → Stage2.V 6 ℤ_[7])
      (hfSteps_ne : ∀ i : Fin 14, Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps i) ≠ 0),
      0 ≤ E_norm ∧
      Stage2.degDiv E_norm = 8 ∧
      Submodule.span ℚ_[7] (Set.range fun r => Stage2.mapV 4 (algebraMap ℤ_[7] ℚ_[7]) (b_norm r)) =
        Stage2.homSpace 4 E_norm ∧
      (∀ (r : Fin 6) (i : Fin (Stage2.reducedMonList 4).length),
        PadicInt.toZModPow 5 (finOfVec 4 (b_norm r) i) = ((s13.Bflip_5.getD r.1 []).getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ (k : Fin 14) (i : Fin (Stage2.reducedMonList 6).length),
        PadicInt.toZModPow 5 (finOfVec 6 (fSteps k) i) = (((sArr k).fVec5).getD i.1 0 : ZMod (7 ^ 5))) ∧
      659 • (Finsupp.single (Stage2.ptPlace P) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1) =
        (E_norm - D0_Q7) + Stage2.divFuncRaw (
          (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
           Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) ^ (659 : ℕ) *
          ∏ k : Fin 14,
            (Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps k)) (hfSteps_ne k) /
             Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero) ^
            (hExps14 k)) := by
  intro P sArr
  obtain ⟨b_1, hb1_span, hb1_5⟩ := embed_with_L0_lift base hbase heval hmulZ hne hQ hL0_ne
  have hE1_nn := E1_div_nonneg P
  have hE1_deg := degDiv_E1_div P
  -- Chain the 14 certified flips!
  obtain ⟨E_0, b_0, f_0, hf0_ne, hE0_nn, hE0_deg, hE0_eq, hb0_span, hb0_5, hf0_5⟩ :=
    kmFlip_lift_mod5 hE1_nn hE1_nn hE1_deg hE1_deg b_1 b_1 hb1_span hb1_span base.B1_5 base.B1_5 hb1_5 hb1_5 s0 h0
  obtain ⟨E_1, b_1f, f_1, hf1_ne, hE1f_nn, hE1f_deg, hE1f_eq, hb1f_span, hb1f_5, hf1_5⟩ :=
    kmFlip_lift_mod5 hE0_nn hE0_nn hE0_deg hE0_deg b_0 b_0 hb0_span hb0_span s0.Bflip_5 s0.Bflip_5 hb0_5 hb0_5 s1 h1
  obtain ⟨E_2, b_2, f_2, hf2_ne, hE2_nn, hE2_deg, hE2_eq, hb2_span, hb2_5, hf2_5⟩ :=
    kmFlip_lift_mod5 hE1_nn hE1f_nn hE1_deg hE1f_deg b_1 b_1f hb1_span hb1f_span base.B1_5 s1.Bflip_5 hb1_5 hb1f_5 s2 h2
  obtain ⟨E_3, b_3, f_3, hf3_ne, hE3_nn, hE3_deg, hE3_eq, hb3_span, hb3_5, hf3_5⟩ :=
    kmFlip_lift_mod5 hE2_nn hE2_nn hE2_deg hE2_deg b_2 b_2 hb2_span hb2_span s2.Bflip_5 s2.Bflip_5 hb2_5 hb2_5 s3 h3
  obtain ⟨E_4, b_4, f_4, hf4_ne, hE4_nn, hE4_deg, hE4_eq, hb4_span, hb4_5, hf4_5⟩ :=
    kmFlip_lift_mod5 hE3_nn hE3_nn hE3_deg hE3_deg b_3 b_3 hb3_span hb3_span s3.Bflip_5 s3.Bflip_5 hb3_5 hb3_5 s4 h4
  obtain ⟨E_5, b_5, f_5, hf5_ne, hE5_nn, hE5_deg, hE5_eq, hb5_span, hb5_5, hf5_5⟩ :=
    kmFlip_lift_mod5 hE4_nn hE4_nn hE4_deg hE4_deg b_4 b_4 hb4_span hb4_span s4.Bflip_5 s4.Bflip_5 hb4_5 hb4_5 s5 h5
  obtain ⟨E_6, b_6, f_6, hf6_ne, hE6_nn, hE6_deg, hE6_eq, hb6_span, hb6_5, hf6_5⟩ :=
    kmFlip_lift_mod5 hE1_nn hE5_nn hE1_deg hE5_deg b_1 b_5 hb1_span hb5_span base.B1_5 s5.Bflip_5 hb1_5 hb5_5 s6 h6
  obtain ⟨E_7, b_7, f_7, hf7_ne, hE7_nn, hE7_deg, hE7_eq, hb7_span, hb7_5, hf7_5⟩ :=
    kmFlip_lift_mod5 hE6_nn hE6_nn hE6_deg hE6_deg b_6 b_6 hb6_span hb6_span s6.Bflip_5 s6.Bflip_5 hb6_5 hb6_5 s7 h7
  obtain ⟨E_8, b_8, f_8, hf8_ne, hE8_nn, hE8_deg, hE8_eq, hb8_span, hb8_5, hf8_5⟩ :=
    kmFlip_lift_mod5 hE7_nn hE7_nn hE7_deg hE7_deg b_7 b_7 hb7_span hb7_span s7.Bflip_5 s7.Bflip_5 hb7_5 hb7_5 s8 h8
  obtain ⟨E_9, b_9, f_9, hf9_ne, hE9_nn, hE9_deg, hE9_eq, hb9_span, hb9_5, hf9_5⟩ :=
    kmFlip_lift_mod5 hE8_nn hE8_nn hE8_deg hE8_deg b_8 b_8 hb8_span hb8_span s8.Bflip_5 s8.Bflip_5 hb8_5 hb8_5 s9 h9
  obtain ⟨E_10, b_10, f_10, hf10_ne, hE10_nn, hE10_deg, hE10_eq, hb10_span, hb10_5, hf10_5⟩ :=
    kmFlip_lift_mod5 hE9_nn hE9_nn hE9_deg hE9_deg b_9 b_9 hb9_span hb9_span s9.Bflip_5 s9.Bflip_5 hb9_5 hb9_5 s10 h10
  obtain ⟨E_11, b_11, f_11, hf11_ne, hE11_nn, hE11_deg, hE11_eq, hb11_span, hb11_5, hf11_5⟩ :=
    kmFlip_lift_mod5 hE0_nn hE10_nn hE0_deg hE10_deg b_0 b_10 hb0_span hb10_span s0.Bflip_5 s10.Bflip_5 hb0_5 hb10_5 s11 h11
  obtain ⟨E_12, b_12, f_12, hf12_ne, hE12_nn, hE12_deg, hE12_eq, hb12_span, hb12_5, hf12_5⟩ :=
    kmFlip_lift_mod5 hE1_nn hE11_nn hE1_deg hE11_deg b_1 b_11 hb1_span hb11_span base.B1_5 s11.Bflip_5 hb1_5 hb11_5 s12 h12
  obtain ⟨E_13, b_13, f_13, hf13_ne, hE13_nn, hE13_deg, hE13_eq, hb13_span, hb13_5, hf13_5⟩ :=
    kmFlip_lift_mod5 hE12_nn D0_Q7_nonneg hE12_deg degDiv_D0_Q7 b_12 W0_basis_Z7 hb12_span W0_basis_span s12.Bflip_5 W0_list5 hb12_5 W0_basis_mod5 s13 h13
  let fSteps : Fin 14 → Stage2.V 6 ℤ_[7] :=
    ![f_0, f_1, f_2, f_3, f_4, f_5, f_6, f_7, f_8, f_9, f_10, f_11, f_12, f_13]
  have hfSteps_ne : ∀ k : Fin 14, Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps k) ≠ 0 := by
    intro k; fin_cases k
    · exact hf0_ne
    · exact hf1_ne
    · exact hf2_ne
    · exact hf3_ne
    · exact hf4_ne
    · exact hf5_ne
    · exact hf6_ne
    · exact hf7_ne
    · exact hf8_ne
    · exact hf9_ne
    · exact hf10_ne
    · exact hf11_ne
    · exact hf12_ne
    · exact hf13_ne
  refine ⟨E_13, b_13, fSteps, hfSteps_ne, hE13_nn, hE13_deg, hb13_span, hb13_5, ?_, ?_⟩
  · intro k i; fin_cases k
    · exact hf0_5 i
    · exact hf1_5 i
    · exact hf2_5 i
    · exact hf3_5 i
    · exact hf4_5 i
    · exact hf5_5 i
    · exact hf6_5 i
    · exact hf7_5 i
    · exact hf8_5 i
    · exact hf9_5 i
    · exact hf10_5 i
    · exact hf11_5 i
    · exact hf12_5 i
    · exact hf13_5 i
  · -- Exact 14-step divisor identity!
    let dF : Fin 14 → Stage2.Div ℚ_[7] := fun k =>
      Stage2.divFuncRaw
        (Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (fSteps k)) (hfSteps_ne k) /
         Stage2.toFuncFieldUnit 6 (Stage2.mapV 6 (algebraMap ℤ_[7] ℚ_[7]) (u0_cube ℤ_[7])) u0_cube_Q7_ne_zero)
    have hstep0 : E_0 - D0_Q7 = -(E1_div P - D0_Q7) - (E1_div P - D0_Q7) + dF 0 := by
      rw [hE0_eq]; exact divFuncRaw_flip_step hf0_ne
    have hstep1 : E_1 - D0_Q7 = -(E_0 - D0_Q7) - (E_0 - D0_Q7) + dF 1 := by
      rw [hE1f_eq]; exact divFuncRaw_flip_step hf1_ne
    have hstep2 : E_2 - D0_Q7 = -(E1_div P - D0_Q7) - (E_1 - D0_Q7) + dF 2 := by
      rw [hE2_eq]; exact divFuncRaw_flip_step hf2_ne
    have hstep3 : E_3 - D0_Q7 = -(E_2 - D0_Q7) - (E_2 - D0_Q7) + dF 3 := by
      rw [hE3_eq]; exact divFuncRaw_flip_step hf3_ne
    have hstep4 : E_4 - D0_Q7 = -(E_3 - D0_Q7) - (E_3 - D0_Q7) + dF 4 := by
      rw [hE4_eq]; exact divFuncRaw_flip_step hf4_ne
    have hstep5 : E_5 - D0_Q7 = -(E_4 - D0_Q7) - (E_4 - D0_Q7) + dF 5 := by
      rw [hE5_eq]; exact divFuncRaw_flip_step hf5_ne
    have hstep6 : E_6 - D0_Q7 = -(E1_div P - D0_Q7) - (E_5 - D0_Q7) + dF 6 := by
      rw [hE6_eq]; exact divFuncRaw_flip_step hf6_ne
    have hstep7 : E_7 - D0_Q7 = -(E_6 - D0_Q7) - (E_6 - D0_Q7) + dF 7 := by
      rw [hE7_eq]; exact divFuncRaw_flip_step hf7_ne
    have hstep8 : E_8 - D0_Q7 = -(E_7 - D0_Q7) - (E_7 - D0_Q7) + dF 8 := by
      rw [hE8_eq]; exact divFuncRaw_flip_step hf8_ne
    have hstep9 : E_9 - D0_Q7 = -(E_8 - D0_Q7) - (E_8 - D0_Q7) + dF 9 := by
      rw [hE9_eq]; exact divFuncRaw_flip_step hf9_ne
    have hstep10 : E_10 - D0_Q7 = -(E_9 - D0_Q7) - (E_9 - D0_Q7) + dF 10 := by
      rw [hE10_eq]; exact divFuncRaw_flip_step hf10_ne
    have hstep11 : E_11 - D0_Q7 = -(E_0 - D0_Q7) - (E_10 - D0_Q7) + dF 11 := by
      rw [hE11_eq]; exact divFuncRaw_flip_step hf11_ne
    have hstep12 : E_12 - D0_Q7 = -(E1_div P - D0_Q7) - (E_11 - D0_Q7) + dF 12 := by
      rw [hE12_eq]; exact divFuncRaw_flip_step hf12_ne
    have hstep13 : E_13 - D0_Q7 = -(E_12 - D0_Q7) - (D0_Q7 - D0_Q7) + dF 13 := by
      rw [hE13_eq]; exact divFuncRaw_flip_step hf13_ne
    have hstep13' : E_13 - D0_Q7 = -(E_12 - D0_Q7) - 0 + dF 13 := by
      simpa only [sub_self] using hstep13
    have hchain_div : 659 • (E1_div P - D0_Q7) =
        (E_13 - D0_Q7) + ∑ k : Fin 14, hExps14 k • dF k := by
      ext v
      have hsum_v : (∑ k : Fin 14, hExps14 k • dF k) v = ∑ k : Fin 14, hExps14 k * dF k v := by
        change Finsupp.applyAddHom v (∑ k : Fin 14, hExps14 k • dF k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Finsupp.applyAddHom]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, hsum_v, nsmul_eq_mul]
      exact chain14_int_identity ((E1_div P - D0_Q7) v)
        ((E_0 - D0_Q7) v) ((E_1 - D0_Q7) v) ((E_2 - D0_Q7) v) ((E_3 - D0_Q7) v)
        ((E_4 - D0_Q7) v) ((E_5 - D0_Q7) v) ((E_6 - D0_Q7) v) ((E_7 - D0_Q7) v)
        ((E_8 - D0_Q7) v) ((E_9 - D0_Q7) v) ((E_10 - D0_Q7) v) ((E_11 - D0_Q7) v)
        ((E_12 - D0_Q7) v) ((E_13 - D0_Q7) v) (fun k => dF k v)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep0)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep1)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep2)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep3)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep4)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep5)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep6)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep7)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep8)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep9)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep10)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep11)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep12)
        (by simpa [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply] using congrArg (fun D : Stage2.Div ℚ_[7] => D v) hstep13')
    have hbase_659 := congrArg (fun D : Stage2.Div ℚ_[7] => (659 : ℕ) • D) (E1_div_sub_D0 P)
    rw [smul_add, hchain_div] at hbase_659
    rw [hbase_659, Stage2.divFuncRaw_mul, divFuncRaw_finset_prod]
    simp_rw [divFuncRaw_zpow]
    have hpow : Stage2.divFuncRaw
        ((Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
          Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) ^ (659 : ℕ)) =
        659 • Stage2.divFuncRaw
          (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
           Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) := by
      have h1 := divFuncRaw_zpow
        (Stage2.toFuncFieldUnit 1 (Stage2.L1_V1 ℚ_[7]) L1_V1_Q7_ne_zero /
         Stage2.toFuncFieldUnit 1 (Stage2.L0_V1 ℚ_[7]) L0_V1_Q7_ne_zero) (659 : ℕ)
      simpa only [zpow_natCast, natCast_zsmul] using h1
    rw [hpow]
    abel

end BdmtvSplitCartan13.Stage4
