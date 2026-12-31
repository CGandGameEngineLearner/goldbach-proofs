import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalChain

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Readout Specifications

Universal local order, colon inclusion, Bézout disjointness, and certified `ReadoutSpec`
constructions (`readoutSpecA` on `B3_A = (P1, P2, P3)` and `readoutSpecB` on `B3_B = (V0, V1, V2)`).
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix

/-! ## Section 0: Small Pure-`Nat` / `ℤ_[7]` Helpers -/

theorem mapV_mulV_fin {R S : Type*} [CommRing R] [CommRing S]
    (d1 d2 : ℕ) (φ : R →+* S) (u : Stage2.V d1 R) (v : Stage2.V d2 R)
    (t : Fin (Stage2.reducedMonList (d1 + d2)).length) :
    φ (finOfVec (d1 + d2) (Stage2.mulV d1 d2 u v) t) =
      finOfVec (d1 + d2) (Stage2.mulV d1 d2 (Stage2.mapV d1 φ u) (Stage2.mapV d2 φ v)) t :=
  congrFun (Stage2.mapV_mulV d1 d2 φ u v) ((Stage2.reducedMonEquivFin (d1 + d2)).symm t)

theorem natCast_natMod_zmod {M : ℕ} (a : ℕ) :
    ((Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by
  have h := congrArg (fun x : ℕ => (x : ZMod M)) (Nat.div_add_mod a M)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h
  exact h

theorem cast57_toZModPow5 (x : ℤ_[7]) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (PadicInt.toZModPow 5 x) = PadicInt.toZMod x :=
  toZMod_comp_toZModPow 5 (by decide) x

theorem nat_div_add_mod_eq (n d : ℕ) : n / d * d + Nat.mod n d = n := by
  have h := Nat.div_add_mod n d
  rw [mul_comm] at h; exact h

theorem nat_add_mul_mod (q s d : ℕ) (hs : s < d) : Nat.mod (q * d + s) d = s := by
  have h1 : Nat.mod (q * d + s) d = Nat.mod s d := by
    rw [show q * d + s = s + d * q by ring]
    exact Nat.add_mul_mod_self_left s d q
  rw [h1]
  exact Nat.mod_eq_of_lt hs

private theorem foldl_range_add {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) (init : R) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i.1 := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

theorem foldl_range_natCast {M : ℕ} (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).foldl (fun acc i => acc + f i) 0 : ℕ) : ZMod M) =
      ∑ i : Fin n, (f i.1 : ZMod M) := by
  rw [foldl_range_add, zero_add, Nat.cast_sum]

theorem evalPS_seven_mul_zero (f : PowerSeries ℤ_[7]) :
    evalPS (7 * 0) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := by
  change evalPSFun (7 * 0) f = PowerSeries.coeff 0 f
  rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]

theorem mulSpec42_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 22)
    (hlen6 : (Stage2.reducedMonList 6).length = 22) :
    finOfVec 6 (Stage2.mulV 4 2 (vecOfFin 4 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 2 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen6.symm) =
    ((mulSpec42.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec42.mulMod_eq_mulV mulSpec42_sound hM u v (t.cast hlen6.symm)).symm

private theorem vecOfFin_stdBasis {d M : ℕ} (k : Fin (Stage2.reducedMonList d).length) :
    vecOfFin d (fun i => ((stdBasisList (Stage2.reducedMonList d).length k.1).getD i.1 0 : ZMod M)) =
      vecOfFin d (Pi.single k (1 : ZMod M)) := by
  ext t
  simp only [vecOfFin, Pi.single_apply,
    stdBasisList_getD (Stage2.reducedMonList d).length k.1 (Stage2.reducedMonEquivFin d t).1
      (Stage2.reducedMonEquivFin d t).2]
  by_cases h : Stage2.reducedMonEquivFin d t = k
  · subst h; simp
  · have hne : (Stage2.reducedMonEquivFin d t).1 ≠ k.1 := fun h1 => h (Fin.ext h1)
    simp [h, hne]

private theorem lin_span_image_eq {F : Type*} [Field F] {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) (S : Submodule F V) (ι : Type*) (b : ι → V)
    (h : Submodule.span F (Set.range fun i => e (b i)) = S.map e.toLinearMap) :
    Submodule.span F (Set.range b) = S := by
  apply Submodule.map_injective_of_injective e.injective
  rw [Submodule.map_span, ← Set.range_comp]
  exact h

private noncomputable def annihilatorMatRO {n r k : ℕ}
    (P : Fin r → (Fin n → ℤ_[7])) (e : Fin r ⊕ Fin k ≃ Fin n) : Matrix (Fin k) (Fin n) ℤ_[7] :=
  let Ppiv : Matrix (Fin r) (Fin r) ℤ_[7] := Matrix.of fun i j => P j (e (Sum.inl i))
  let Prest : Matrix (Fin k) (Fin r) ℤ_[7] := Matrix.of fun s j => P j (e (Sum.inr s))
  let K : Matrix (Fin k) (Fin r) ℤ_[7] := Prest * Ppiv⁻¹
  Matrix.of fun s t =>
    match e.symm t with
    | Sum.inl i => -K s i
    | Sum.inr s' => if s = s' then 1 else 0

private theorem annihilatorRO_ker_eq_span {n r k : ℕ}
    (P : Fin r → (Fin n → ℤ_[7])) (e : Fin r ⊕ Fin k ≃ Fin n)
    (hu : IsUnit (Matrix.of (fun i j : Fin r => P j (e (Sum.inl i)))).det) :
    LinearMap.ker ((annihilatorMatRO P e).map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin =
      Submodule.span ℚ_[7] (Set.range fun j : Fin r => fun t => algebraMap ℤ_[7] ℚ_[7] (P j t)) := by
  let Ppiv : Matrix (Fin r) (Fin r) ℤ_[7] := Matrix.of fun i j => P j (e (Sum.inl i))
  let Prest : Matrix (Fin k) (Fin r) ℤ_[7] := Matrix.of fun s j => P j (e (Sum.inr s))
  let K : Matrix (Fin k) (Fin r) ℤ_[7] := Prest * Ppiv⁻¹
  let C : Matrix (Fin k) (Fin n) ℤ_[7] := annihilatorMatRO P e
  change LinearMap.ker (C.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin = _
  have hC_def : ∀ s t, C s t = match e.symm t with
      | Sum.inl i => -K s i
      | Sum.inr s' => if s = s' then 1 else 0 := fun s t => by
    simp only [C, annihilatorMatRO, Matrix.of_apply, K, Prest, Ppiv]
  have hPinv1 : Ppiv⁻¹ * Ppiv = 1 := Matrix.nonsing_inv_mul Ppiv hu
  have hPinv2 : Ppiv * Ppiv⁻¹ = 1 := Matrix.mul_nonsing_inv Ppiv hu
  have hCP : ∀ j : Fin r, C *ᵥ P j = 0 := fun j => by
    ext s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin r, C s (e (Sum.inl i)) * P j (e (Sum.inl i))) = -(Prest s j) := by
      simp only [hC_def, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
      congr 1
      have hmul : (K * Ppiv) s j = Prest s j := by
        rw [show K * Ppiv = Prest * (Ppiv⁻¹ * Ppiv) by simp [K, Matrix.mul_assoc], hPinv1, Matrix.mul_one]
      simpa only [Matrix.mul_apply, Ppiv, Matrix.of_apply] using hmul
    have h2 : (∑ s' : Fin k, C s (e (Sum.inr s')) * P j (e (Sum.inr s'))) = Prest s j := by
      simp only [hC_def, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Prest, Matrix.of_apply]
    rw [h1, h2, neg_add_cancel]
  apply le_antisymm
  · intro v hv
    have hv0 : C.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ v = 0 := hv
    let c : Fin r → ℚ_[7] := Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (v ∘ e ∘ Sum.inl)
    have hveq : v = ∑ j : Fin r, c j • (fun t => algebraMap ℤ_[7] ℚ_[7] (P j t)) := by
      funext t
      obtain ⟨u, rfl⟩ := e.surjective t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      cases u with
      | inl i =>
        have hP2q : Ppiv.map (algebraMap ℤ_[7] ℚ_[7]) * Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) = 1 := by
          have hm := congrArg (Matrix.map · (algebraMap ℤ_[7] ℚ_[7])) hPinv2
          rwa [Matrix.map_mul, Matrix.map_one (algebraMap ℤ_[7] ℚ_[7]) (map_zero _) (map_one _)] at hm
        have hcalc : (∑ j : Fin r, c j * algebraMap ℤ_[7] ℚ_[7] (P j (e (Sum.inl i)))) =
            ((Ppiv.map (algebraMap ℤ_[7] ℚ_[7]) * Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7])) *ᵥ (v ∘ e ∘ Sum.inl)) i := by
          rw [← Matrix.mulVec_mulVec]
          simp only [Matrix.mulVec, dotProduct, c, Ppiv, Matrix.map_apply, Matrix.of_apply, mul_comm]
        rw [hcalc, hP2q, Matrix.one_mulVec]; rfl
      | inr s =>
        have hs := congrFun hv0 s
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply] at hs
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hs
        have h1 : (∑ i : Fin r, algebraMap ℤ_[7] ℚ_[7] (C s (e (Sum.inl i))) * v (e (Sum.inl i))) =
            -(K.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (v ∘ e ∘ Sum.inl)) s := by
          simp only [hC_def, Equiv.symm_apply_apply, map_neg, neg_mul,
            Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply]
        have h2 : (∑ s' : Fin k, algebraMap ℤ_[7] ℚ_[7] (C s (e (Sum.inr s'))) * v (e (Sum.inr s'))) =
            v (e (Sum.inr s)) := by
          simp only [hC_def, Equiv.symm_apply_apply]
          have : ∀ s' : Fin k, algebraMap ℤ_[7] ℚ_[7] (if s = s' then (1 : ℤ_[7]) else 0) * v (e (Sum.inr s')) =
              if s = s' then v (e (Sum.inr s')) else 0 := fun s' => by
            by_cases hss : s = s' <;> simp [hss]
          simp_rw [this]; simp
        rw [h1, h2] at hs
        have hv_s : v (e (Sum.inr s)) = (K.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ (v ∘ e ∘ Sum.inl)) s :=
          (eq_of_neg_add_eq_zero hs).symm
        rw [hv_s]
        have hKq : K.map (algebraMap ℤ_[7] ℚ_[7]) =
            Prest.map (algebraMap ℤ_[7] ℚ_[7]) * Ppiv⁻¹.map (algebraMap ℤ_[7] ℚ_[7]) := by
          simp [K, Matrix.map_mul]
        rw [hKq, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, c, Prest, Matrix.map_apply, Matrix.of_apply, mul_comm]
    rw [hveq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change C.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ _ = 0
    ext s
    have hrow := congrArg (algebraMap ℤ_[7] ℚ_[7]) (congrFun (hCP j) s)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero,
      Matrix.map_apply] at hrow ⊢
    exact hrow

/-! ## Section 1: Universal `evalV_PS`, `ordAt_eq_diskEmbF7_order`, 3-Line-Products, and Bézout -/

private theorem evalV_homog_local (d : ℕ) {R : Type*} [CommRing R] (f : Stage2.V d R) (t x y z : R) :
    Stage2.evalV d f (t * x) (t * y) (t * z) = t ^ d * Stage2.evalV d f x y z := by
  simp only [Stage2.evalV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hdeg := m.2.1
  calc f m * (t * x) ^ m.1.1 * (t * y) ^ m.1.2.1 * (t * z) ^ m.1.2.2
      = t ^ (m.1.1 + m.1.2.1 + m.1.2.2) * (f m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by
          rw [pow_add, pow_add]; ring
    _ = t ^ d * (f m * x ^ m.1.1 * y ^ m.1.2.1 * z ^ m.1.2.2) := by rw [hdeg]

private theorem toAffFunc_mem_of_divHom_fin_pos {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {d : ℕ} (f : Stage2.V d F) (hf : f ≠ 0)
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F))
    (hpos : 0 < Stage2.divHom d f hf (Stage2.Place.fin w)) :
    Stage2.toAffFunc d f ∈ w.asIdeal := by
  have hord : 0 < Stage2.ordAt (Stage2.Place.fin w) (Stage2.toFuncFieldUnit d f hf) := by
    simpa only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply,
      Stage2.H_Z_apply_fin, smul_zero, add_zero] using hpos
  by_contra hnot
  have ha_ne : Stage2.toAffFunc d f ≠ 0 := fun h0 =>
    (Stage2.toFuncFieldUnit d f hf).ne_zero (by change algebraMap _ _ (Stage2.toAffFunc d f) = 0; rw [h0, map_zero])
  have hndvd : ¬ (w.asIdeal ∣ Ideal.span ({Stage2.toAffFunc d f} : Set (Stage2.QfAffRing F))) := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hnot
  have hm0 : multiplicity w.asIdeal (Ideal.span ({Stage2.toAffFunc d f} : Set (Stage2.QfAffRing F))) = 0 :=
    multiplicity_eq_zero_of_not_dvd hndvd
  have hord0 : Stage2.ordAt (Stage2.Place.fin w) (Stage2.toFuncFieldUnit d f hf) = 0 := by
    have h := Stage2.ordAt_fin_algebraMap w ha_ne
    rw [hm0, Nat.cast_zero] at h
    exact h
  omega

theorem toModSer5_evalV_PS (d : ℕ) (f : Stage2.V d ℤ_[7]) (Q : Disk11) :
    toModSer5 (evalV_PS d f Q) =
      Stage2.evalV d (Stage2.mapV d modSer5OfConstHom (Stage2.mapV d (PadicInt.toZModPow 5) f))
        (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
  unfold evalV_PS
  rw [Stage2.mapV_evalV d toModSer5]
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  rw [hx, hy, hz]
  congr 1; funext t
  simp only [Stage2.mapV, toModSer5_C, modSer5OfConstHom_apply]

theorem toDualZ7_evalV_PS (d : ℕ) (f : Stage2.V d ℤ_[7]) (Q : Disk11) :
    toDualZ7 (evalV_PS d f Q) =
      Stage2.evalV d (Stage2.mapV d DualZ7.ofConstHom (Stage2.mapV d PadicInt.toZMod f))
        (modSer5ToDualZ7 (diskX5 Q)) (modSer5ToDualZ7 (diskY5 Q)) (modSer5ToDualZ7 (diskZ5 Q)) := by
  unfold evalV_PS
  rw [Stage2.mapV_evalV d toDualZ7]
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hdx : toDualZ7 (diskSpec Q).xPS = modSer5ToDualZ7 (diskX5 Q) := congrArg modSer5ToDualZ7 hx
  have hdy : toDualZ7 (diskSpec Q).yPS = modSer5ToDualZ7 (diskY5 Q) := congrArg modSer5ToDualZ7 hy
  have hdz : toDualZ7 (diskSpec Q).zPS = modSer5ToDualZ7 (diskZ5 Q) := congrArg modSer5ToDualZ7 hz
  rw [hdx, hdy, hdz]
  congr 1; funext t; simp [Stage2.mapV, toDualZ7_C]

theorem toZModPow5_evalV_diskParam_of_toZModPow4 (d : ℕ) {f : Stage2.V d ℤ_[7]}
    {f5 : Stage2.V d (ZMod (7 ^ 5))} (hf5 : Stage2.mapV d (PadicInt.toZModPow 5) f = f5)
    (Q : Disk11) {m : ℤ_[7]} {c : ℕ} (hm : PadicInt.toZModPow 4 m = (c : ZMod (7 ^ 4))) :
    PadicInt.toZModPow 5 (Stage2.evalV d f (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) =
      evalModSer5AtSevenMul
        (Stage2.evalV d (Stage2.mapV d modSer5OfConstHom f5) (diskX5 Q) (diskY5 Q) (diskZ5 Q))
        (c : ZMod (7 ^ 5)) := by
  rw [← evalPS_evalV_PS, toZModPow5_evalPS_seven_mul, toModSer5_evalV_PS, hf5]
  have hd4 : (7 : ℤ_[7]) ^ 4 ∣ (m - (c : ℤ_[7])) :=
    (toZModPow_eq_zero_iff_dvd_seven_pow 4 _).mp (by rw [map_sub, map_natCast, hm, sub_self])
  rcases hd4 with ⟨e, he⟩
  have hm_eq : m = (c : ℤ_[7]) + (7 : ℤ_[7]) ^ 4 * e := by linear_combination he
  set cc : ZMod (7 ^ 5) := (c : ZMod (7 ^ 5))
  set ee : ZMod (7 ^ 5) := PadicInt.toZModPow 5 e
  have hmm : PadicInt.toZModPow 5 m = cc + (7 : ZMod (7 ^ 5)) ^ 4 * ee := by
    rw [hm_eq, map_add, map_natCast, map_mul, map_pow, map_ofNat]
  have h75 : (7 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 4 = 0 := by decide
  have h7_1 : (7 : ZMod (7 ^ 5)) * (cc + 7 ^ 4 * ee) = 7 * cc := by linear_combination ee * h75
  have h7_2 : (7 : ZMod (7 ^ 5)) ^ 2 * (cc + 7 ^ 4 * ee) ^ 2 = 7 ^ 2 * cc ^ 2 := by
    linear_combination (7 * (2 * cc * ee + 7 ^ 4 * ee ^ 2)) * h75
  have h7_3 : (7 : ZMod (7 ^ 5)) ^ 3 * (cc + 7 ^ 4 * ee) ^ 3 = 7 ^ 3 * cc ^ 3 := by
    linear_combination (7 ^ 2 * (3 * cc ^ 2 * ee + 3 * cc * 7 ^ 4 * ee ^ 2 + 7 ^ 8 * ee ^ 3)) * h75
  have h7_4 : (7 : ZMod (7 ^ 5)) ^ 4 * (cc + 7 ^ 4 * ee) ^ 4 = 7 ^ 4 * cc ^ 4 := by
    linear_combination (7 ^ 3 * (4 * cc ^ 3 * ee + 6 * cc ^ 2 * 7 ^ 4 * ee ^ 2 +
      4 * cc * 7 ^ 8 * ee ^ 3 + 7 ^ 12 * ee ^ 4)) * h75
  rw [hmm]
  set S := Stage2.evalV d (Stage2.mapV d modSer5OfConstHom f5) (diskX5 Q) (diskY5 Q) (diskZ5 Q)
  unfold evalModSer5AtSevenMul
  calc S.c0 + S.c1 * (7 * (cc + 7 ^ 4 * ee)) + S.c2 * (7 * (cc + 7 ^ 4 * ee)) ^ 2 +
          S.c3 * (7 * (cc + 7 ^ 4 * ee)) ^ 3 + S.c4 * (7 * (cc + 7 ^ 4 * ee)) ^ 4
      = S.c0 + S.c1 * (7 * (cc + 7 ^ 4 * ee)) + S.c2 * (7 ^ 2 * (cc + 7 ^ 4 * ee) ^ 2) +
          S.c3 * (7 ^ 3 * (cc + 7 ^ 4 * ee) ^ 3) + S.c4 * (7 ^ 4 * (cc + 7 ^ 4 * ee) ^ 4) := by ring
    _ = S.c0 + S.c1 * (7 * cc) + S.c2 * (7 ^ 2 * cc ^ 2) +
          S.c3 * (7 ^ 3 * cc ^ 3) + S.c4 * (7 ^ 4 * cc ^ 4) := by
          rw [h7_1, h7_2, h7_3, h7_4]
    _ = S.c0 + S.c1 * (7 * cc) + S.c2 * (7 * cc) ^ 2 +
          S.c3 * (7 * cc) ^ 3 + S.c4 * (7 * cc) ^ 4 := by ring

/-- Helper: `0 ≤ ordAt (ptPlace (diskPt7 Q)) u → 0 ≤ (diskEmbF7 Q u.val).order`. -/
private theorem diskEmbF7_order_nonneg_of_ordAt_nonneg (Q : Disk11)
    (u : (Stage2.QfFuncField (ZMod 7))ˣ)
    (hord : 0 ≤ Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u) :
    0 ≤ (diskEmbF7 Q u.val).order := by
  let map7 : PowerSeries ℤ_[7] →+* PowerSeries (ZMod 7) := PowerSeries.map PadicInt.toZMod
  let ofPS7 : PowerSeries (ZMod 7) →+* LaurentSeries (ZMod 7) := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  let x7 := map7 (diskSpec Q).xPS
  let y7 := map7 (diskSpec Q).yPS
  let z7 := map7 (diskSpec Q).zPS
  have hz_ne : ofPS7 z7 ≠ 0 := by
    intro h0
    have hz0 : z7 = 0 := ofPS_injective (by rwa [map_zero])
    have := disk_yz_not_proportional_mod7 Q 0 1 (Or.inr one_ne_zero)
    exact this (by simp [z7, map7] at hz0; simp [hz0])
  let Bdiv := Stage2.divNegPart (Stage2.divFuncRaw u)
  have hB_nn : 0 ≤ Bdiv := Stage2.divNegPart_nonneg _
  have hB_Q : Bdiv (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    simp only [Bdiv, Stage2.divNegPart, Finsupp.mapRange_apply, Stage2.divFuncRaw_apply]; omega
  let degB : ℕ := (Stage2.degDiv Bdiv).toNat + 5
  obtain ⟨Bv, hBv_ne, hBv_mem, hBv_ord⟩ := exists_avoiding_hom_mod7 Bdiv hB_nn
    {Stage2.ptPlace (diskPt7 Q)} degB (by
      have := Stage2.degDiv_nonneg_of_nonneg hB_nn
      simp only [Finset.sum_singleton, Stage2.placeDeg_ptPlace]; omega)
  have hBv_Q0 : Stage2.divHom degB Bv hBv_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    rw [hBv_ord _ (Finset.mem_singleton_self _), hB_Q]
  have huB_mem : u.val * Stage2.toFuncField degB Bv ∈ Stage2.rrSpace (degB • Stage2.H_Z (ZMod 7)) := by
    intro h0 p
    have hu_eq : Units.mk0 (u.val * Stage2.toFuncField degB Bv) h0 = u * Stage2.toFuncFieldUnit degB Bv hBv_ne := by
      ext; rfl
    rw [hu_eq, Stage2.ordAt_mul]
    have h1 := hBv_mem hBv_ne p
    have h2 := congrFun (congrArg DFunLike.coe (Stage2.divPosPart_sub_divNegPart (Stage2.divFuncRaw u))) p
    have h3 : 0 ≤ Stage2.divPosPart (Stage2.divFuncRaw u) p := Stage2.divPosPart_nonneg _ p
    dsimp only [Bdiv] at h1
    simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at h1 h2 ⊢
    omega
  obtain ⟨Av, hAv_eq⟩ := Stage2.toFuncField_surj_rrSpace degB huB_mem
  have hu_div : u.val = Stage2.toFuncField degB Av / Stage2.toFuncField degB Bv :=
    eq_div_of_mul_eq (Stage2.toFuncFieldUnit degB Bv hBv_ne).ne_zero hAv_eq.symm
  have hB_ev_ne : Stage2.evalV degB Bv (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
    (Stage2.divHom_ptPlace_pos_iff degB Bv hBv_ne _ _ _ (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mp
      (by change ¬ (0 < Stage2.divHom degB Bv hBv_ne (Stage2.ptPlace (diskPt7 Q))); omega)
  have hB_ps_c0 : PowerSeries.coeff 0 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.mapV_evalV]
    have hx0' : PowerSeries.constantCoeff x7 = PadicInt.toZMod (diskSpec Q).x0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [x7, map7, (diskSpec Q).coeff0_coords.1]
    have hy0' : PowerSeries.constantCoeff y7 = PadicInt.toZMod (diskSpec Q).y0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y7, map7, (diskSpec Q).coeff0_coords.2.1]
    have hz0' : PowerSeries.constantCoeff z7 = PadicInt.toZMod (diskSpec Q).z0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [z7, map7, (diskSpec Q).coeff0_coords.2.2]
    have hmapC : Stage2.mapV degB PowerSeries.constantCoeff (Stage2.mapV degB PowerSeries.C Bv) = Bv := by
      ext m; simp [Stage2.mapV]
    rw [hx0', hy0', hz0', hmapC]
    rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, ht, tx, ty, tz⟩
    rw [tx, ty, tz, evalV_homog_local]
    exact mul_ne_zero (pow_ne_zero degB ht) hB_ev_ne
  have hB_unit : IsUnit (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
  let qPS : PowerSeries (ZMod 7) :=
    Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) x7 y7 z7 * hB_unit.unit⁻¹.1
  have hemb_q : diskEmbF7 Q u.val = ofPS7 qPS := by
    have hemb_u : diskEmbF7 Q u.val =
        ofPS7 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Av) x7 y7 z7) /
        ofPS7 (Stage2.evalV degB (Stage2.mapV degB PowerSeries.C Bv) x7 y7 z7) := by
      rw [hu_div, map_div₀, diskEmbF7_toFuncField Q degB Av, diskEmbF7_toFuncField Q degB Bv,
        div_div_div_cancel_right₀ (pow_ne_zero degB hz_ne)]
    rw [hemb_u, div_eq_iff (fun h0 => hB_unit.ne_zero (ofPS_injective (by rwa [map_zero]))),
      ← map_mul]
    congr 1; dsimp only [qPS]; rw [mul_assoc, hB_unit.val_inv_mul, mul_one]
  rw [hemb_q]
  exact ofPS_order_nonneg qPS

private theorem diskEmbF7_order_eq_zero_of_ordAt_eq_zero (Q : Disk11)
    (u : (Stage2.QfFuncField (ZMod 7))ˣ)
    (hord : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u = 0) :
    (diskEmbF7 Q u.val).order = 0 := by
  have h1 : 0 ≤ (diskEmbF7 Q u.val).order :=
    diskEmbF7_order_nonneg_of_ordAt_nonneg Q u (by omega)
  have h2 : 0 ≤ (diskEmbF7 Q u⁻¹.val).order :=
    diskEmbF7_order_nonneg_of_ordAt_nonneg Q u⁻¹ (by rw [Stage2.ordAt_inv, hord]; norm_num)
  have hmul : diskEmbF7 Q u.val * diskEmbF7 Q u⁻¹.val = 1 := by
    rw [← map_mul]; change diskEmbF7 Q (u * u⁻¹).val = 1; rw [mul_inv_cancel]; exact map_one _
  have hu_ne : diskEmbF7 Q u.val ≠ 0 := fun h0 =>
    u.ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))
  have hui_ne : diskEmbF7 Q u⁻¹.val ≠ 0 := fun h0 =>
    u⁻¹.ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))
  have hm := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul hu_ne hui_ne, HahnSeries.order_one] at hm
  omega

/-- **Universal Order Equality**: `(diskEmbF7 Q u.val).order = ordAt (ptPlace (diskPt7 Q)) u`
for EVERY `u : (Stage2.QfFuncField (ZMod 7))ˣ` and `Q : Disk11`! -/
theorem ordAt_eq_diskEmbF7_order (Q : Disk11) (u : (Stage2.QfFuncField (ZMod 7))ˣ) :
    Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u = (diskEmbF7 Q u.val).order := by
  let map7 : PowerSeries ℤ_[7] →+* PowerSeries (ZMod 7) := PowerSeries.map PadicInt.toZMod
  let ofPS7 : PowerSeries (ZMod 7) →+* LaurentSeries (ZMod 7) := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  have hz_ne : ofPS7 (map7 (diskSpec Q).zPS) ≠ 0 := by
    intro h0
    have hz0 : map7 (diskSpec Q).zPS = 0 := ofPS_injective (by rwa [map_zero])
    exact disk_yz_not_proportional_mod7 Q 0 1 (Or.inr one_ne_zero) (by simp [map7] at hz0; simp [hz0])
  -- Construct a uniformizer `π` at `ptPlace (diskPt7 Q)` using `exists_avoiding_hom_mod7`!
  let D1 : Stage2.Div (ZMod 7) := Finsupp.single (Stage2.ptPlace (diskPt7 Q)) 1
  have hD1_nn : 0 ≤ D1 := Finsupp.single_nonneg.mpr (by norm_num)
  obtain ⟨πnum, hπnum_ne, _, hπnum_ord⟩ := exists_avoiding_hom_mod7 D1 hD1_nn
    {Stage2.ptPlace (diskPt7 Q)} 4 (by
      simp [D1, Stage2.degDiv_single, Stage2.placeDeg_ptPlace])
  have hπnum_Q : Stage2.divHom 4 πnum hπnum_ne (Stage2.ptPlace (diskPt7 Q)) = 1 := by
    rw [hπnum_ord _ (Finset.mem_singleton_self _)]; simp [D1]
  have hden_ev : Stage2.evalV 4 (diskPowV17 Q 4) (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 ≠ 0 :=
    diskPowV17_ev_ne_zero Q 4
  have hden_ne : diskPowV17 Q 4 ≠ 0 := fun h0 => hden_ev (by rw [h0, Stage2.evalV_zero])
  have hden_Q : Stage2.divHom 4 (diskPowV17 Q 4) hden_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    have hnn : 0 ≤ Stage2.divHom 4 (diskPowV17 Q 4) hden_ne (Stage2.ptPlace (diskPt7 Q)) :=
      Stage2.divHom_nonneg 4 _ _ _
    have hnot := (Stage2.divHom_ptPlace_pos_iff 4 (diskPowV17 Q 4) hden_ne _ _ _
      (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hden_ev
    change ¬ (0 < Stage2.divHom 4 (diskPowV17 Q 4) hden_ne (Stage2.ptPlace (diskPt7 Q))) at hnot
    omega
  let π : (Stage2.QfFuncField (ZMod 7))ˣ :=
    Stage2.toFuncFieldUnit 4 πnum hπnum_ne / Stage2.toFuncFieldUnit 4 (diskPowV17 Q 4) hden_ne
  have hπ_ordAt : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) π = 1 := by
    have h1 : Stage2.divHom 4 πnum hπnum_ne (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom 4 (diskPowV17 Q 4) hden_ne (Stage2.ptPlace (diskPt7 Q)) =
        Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) π := by
      simp [π, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
    omega
  -- Show `(diskEmbF7 Q π.val).order = 1` by comparing with `Lpar / Lch` (whose `diskEmbF7` is `X`)!
  let Lch := diskLch7 Q
  let Lpar := diskLpar7 Q
  have hLch_ev := diskLch7_ev_ne_zero Q
  have hLch_ne : Lch ≠ 0 := fun h0 => hLch_ev (by dsimp only [Lch] at h0; rw [h0, Stage2.evalV_zero])
  have hLch_Q : Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    have hnn : 0 ≤ Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) := Stage2.divHom_nonneg 1 _ _ _
    have hnot := (Stage2.divHom_ptPlace_pos_iff 1 Lch hLch_ne _ _ _
      (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hLch_ev
    change ¬ (0 < Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q))) at hnot
    omega
  have hLpar_ne : Lpar ≠ 0 := fun h0 => by
    have hps := diskLpar7_ps Q
    rw [show diskLpar7 Q = 0 from h0, Stage2.mapV_zero, Stage2.evalV_zero] at hps
    exact PowerSeries.X_ne_zero hps.symm
  let tUnit : (Stage2.QfFuncField (ZMod 7))ˣ :=
    Stage2.toFuncFieldUnit 1 Lpar hLpar_ne / Stage2.toFuncFieldUnit 1 Lch hLch_ne
  have ht_emb : diskEmbF7 Q tUnit.val = ofPS7 PowerSeries.X := by
    change diskEmbF7 Q (Stage2.toFuncField 1 Lpar / Stage2.toFuncField 1 Lch) = _
    rw [map_div₀, diskEmbF7_toFuncField Q 1 Lpar, diskEmbF7_toFuncField Q 1 Lch,
      div_div_div_cancel_right₀ (pow_ne_zero 1 hz_ne), diskLpar7_ps Q, diskLch7_ps Q,
      map_one, div_one]
  have hX_ord : (ofPS7 (PowerSeries.X : PowerSeries (ZMod 7))).order = 1 :=
    Stage2.laurent_order_eq (by
        show (ofPS7 (PowerSeries.X : PowerSeries (ZMod 7))).coeff (1 : ℕ) ≠ 0
        rw [ofPS_coeff_nat]; simp)
      (fun j hj => by
        cases j with
        | ofNat k =>
          rw [Int.ofNat_eq_natCast] at hj ⊢
          have hk0 : k = 0 := by omega
          subst hk0; rw [ofPS_coeff_nat]; simp
        | negSucc k => exact ofPS_coeff_neg _ (Int.negSucc_lt_zero k))
  have hord_zpow : ∀ (x : (Stage2.QfFuncField (ZMod 7))ˣ) (n : ℤ),
      (diskEmbF7 Q (x ^ n).val).order = n * (diskEmbF7 Q x.val).order := by
    intro x n
    have hx_ne : diskEmbF7 Q x.val ≠ 0 := fun h0 =>
      x.ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))
    have hpow_nat : ∀ k : ℕ, (diskEmbF7 Q (x ^ k).val).order = (k : ℤ) * (diskEmbF7 Q x.val).order := by
      intro k; induction k with
      | zero => simp [HahnSeries.order_one]
      | succ m ih =>
        have h1 : (x ^ (m + 1)).val = (x ^ m).val * x.val := by rw [pow_succ]; rfl
        rw [h1, map_mul, HahnSeries.order_mul
          (fun h0 => (x ^ m).ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))) hx_ne,
          ih, Nat.cast_succ]; ring
    cases n with
    | ofNat k =>
      change HahnSeries.order (diskEmbF7 Q (x ^ (k : ℤ)).val) = (k : ℤ) * _
      rw [zpow_natCast]; exact hpow_nat k
    | negSucc k =>
      have h1 : (x ^ Int.negSucc k).val * (x ^ (k + 1)).val = 1 := by
        change (x ^ Int.negSucc k * x ^ (k + 1)).val = 1
        rw [zpow_negSucc, inv_mul_cancel]; rfl
      have hne1 : diskEmbF7 Q (x ^ Int.negSucc k).val ≠ 0 := fun h0 =>
        (x ^ Int.negSucc k).ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))
      have hne2 : diskEmbF7 Q (x ^ (k + 1)).val ≠ 0 := fun h0 =>
        (x ^ (k + 1)).ne_zero ((diskEmbF7 Q).injective (h0.trans (map_zero _).symm))
      have hm := congrArg HahnSeries.order (by rw [← map_mul, h1, map_one] :
        diskEmbF7 Q (x ^ Int.negSucc k).val * diskEmbF7 Q (x ^ (k + 1)).val = 1)
      rw [HahnSeries.order_mul hne1 hne2, HahnSeries.order_one, hpow_nat (k + 1)] at hm
      change HahnSeries.order (diskEmbF7 Q (x ^ Int.negSucc k).val) = -((k + 1 : ℕ) : ℤ) * _
      linarith
  have hπ_emb_nn : 0 ≤ (diskEmbF7 Q π.val).order :=
    diskEmbF7_order_nonneg_of_ordAt_nonneg Q π (by omega)
  let m0 : ℤ := Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) tUnit
  have hm0_nn : 0 ≤ m0 := by
    have h1 : Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom 1 Lch hLch_ne (Stage2.ptPlace (diskPt7 Q)) = m0 := by
      simp [m0, tUnit, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
    have hnn : 0 ≤ Stage2.divHom 1 Lpar hLpar_ne (Stage2.ptPlace (diskPt7 Q)) := Stage2.divHom_nonneg 1 _ _ _
    omega
  have ht_mul_eq : (diskEmbF7 Q tUnit.val).order = m0 * (diskEmbF7 Q π.val).order := by
    have h0 : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (tUnit / π ^ m0) = 0 := by
      rw [Stage2.ordAt_div, Stage2.ordAt_zpow, hπ_ordAt, mul_one]; omega
    have he0 := diskEmbF7_order_eq_zero_of_ordAt_eq_zero Q (tUnit / π ^ m0) h0
    have hmul : diskEmbF7 Q (tUnit / π ^ m0).val * diskEmbF7 Q (π ^ m0).val = diskEmbF7 Q tUnit.val := by
      rw [← map_mul]; congr 1; change ((tUnit / π ^ m0) * π ^ m0).val = tUnit.val; rw [div_mul_cancel]
    have hm := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul
      (fun h => (tUnit / π ^ m0).ne_zero ((diskEmbF7 Q).injective (h.trans (map_zero _).symm)))
      (fun h => (π ^ m0).ne_zero ((diskEmbF7 Q).injective (h.trans (map_zero _).symm))),
      he0, zero_add, hord_zpow] at hm
    exact hm.symm
  rw [ht_emb, hX_ord] at ht_mul_eq
  have hπ_emb1 : (diskEmbF7 Q π.val).order = 1 := by
    have hmul1 : m0 * (diskEmbF7 Q π.val).order = 1 := ht_mul_eq.symm
    have hpos : 0 < (diskEmbF7 Q π.val).order := by
      by_contra hle; push Not at hle
      have : (diskEmbF7 Q π.val).order = 0 := by omega
      rw [this, mul_zero] at hmul1; norm_num at hmul1
    have hm0_pos : 1 ≤ m0 := by
      by_contra hlt; have hm0_0 : m0 = 0 := by omega
      rw [hm0_0, zero_mul] at hmul1; norm_num at hmul1
    have hle1 : (diskEmbF7 Q π.val).order ≤ 1 := by nlinarith
    omega
  -- Now deduce for arbitrary `u`!
  let n : ℤ := Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u
  have h0 : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) (u / π ^ n) = 0 := by
    rw [Stage2.ordAt_div, Stage2.ordAt_zpow, hπ_ordAt, mul_one]; omega
  have he0 := diskEmbF7_order_eq_zero_of_ordAt_eq_zero Q (u / π ^ n) h0
  have hmul : diskEmbF7 Q (u / π ^ n).val * diskEmbF7 Q (π ^ n).val = diskEmbF7 Q u.val := by
    rw [← map_mul]; congr 1; change ((u / π ^ n) * π ^ n).val = u.val; rw [div_mul_cancel]
  have hm := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul
    (fun h => (u / π ^ n).ne_zero ((diskEmbF7 Q).injective (h.trans (map_zero _).symm)))
    (fun h => (π ^ n).ne_zero ((diskEmbF7 Q).injective (h.trans (map_zero _).symm))),
    he0, zero_add, hord_zpow, hπ_emb1, mul_one] at hm
  exact hm

/-- If `g ∈ V d ℤ_[7]` vanishes at `diskParam Q 0` and `(toDualZ7 (evalV_PS d g Q)).c1 ≠ 0`,
then `g_Q7` has vanishing order EXACTLY `1` at `diskParamPt Q 0`! -/
theorem divHom_eq_one_of_evalV_PS_c1 (d : ℕ) (g : Stage2.V d ℤ_[7]) (Q : Disk11)
    (hg7 : Stage2.mapV d PadicInt.toZMod g ≠ 0)
    (hgQ : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g ≠ 0)
    (hvan : Stage2.evalV d g (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0)
    (hc1 : (toDualZ7 (evalV_PS d g Q)).c1 ≠ 0) :
    Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ (Stage2.ptPlace (diskParamPt Q 0)) = 1 := by
  have hge1 : 1 ≤ Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ
      (Stage2.ptPlace (diskParamPt Q 0)) := by
    have hpos : 0 < Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ
        (Stage2.ptPlace (diskParamPt Q 0)) := by
      rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
      have h := congrArg (algebraMap ℤ_[7] ℚ_[7]) hvan
      rw [map_zero, Stage2.mapV_evalV] at h
      exact h
    omega
  -- Show `divHom d g_7 (ptPlace (diskPt7 Q)) ≤ 1` via `ordAt_eq_diskEmbF7_order`!
  let g7 := Stage2.mapV d PadicInt.toZMod g
  let powV1 := diskPowV17 Q d
  have hpow_ev := diskPowV17_ev_ne_zero Q d
  have hpow_ne : powV1 ≠ 0 := fun h0 => hpow_ev (by dsimp only [powV1] at h0; rw [h0, Stage2.evalV_zero])
  have hpow_Q : Stage2.divHom d powV1 hpow_ne (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    have hnn : 0 ≤ Stage2.divHom d powV1 hpow_ne (Stage2.ptPlace (diskPt7 Q)) := Stage2.divHom_nonneg d _ _ _
    have hnot := (Stage2.divHom_ptPlace_pos_iff d powV1 hpow_ne _ _ _
      (diskF7Pt_ne Q) (diskF7Pt_qfPoly Q)).not.mpr hpow_ev
    change ¬ (0 < Stage2.divHom d powV1 hpow_ne (Stage2.ptPlace (diskPt7 Q))) at hnot; omega
  let u : (Stage2.QfFuncField (ZMod 7))ˣ :=
    Stage2.toFuncFieldUnit d g7 hg7 / Stage2.toFuncFieldUnit d powV1 hpow_ne
  have hu_ord : Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u =
      Stage2.divHom d g7 hg7 (Stage2.ptPlace (diskPt7 Q)) := by
    have h1 : Stage2.divHom d g7 hg7 (Stage2.ptPlace (diskPt7 Q)) -
        Stage2.divHom d powV1 hpow_ne (Stage2.ptPlace (diskPt7 Q)) =
        Stage2.ordAt (Stage2.ptPlace (diskPt7 Q)) u := by
      simp [u, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
    omega
  let map7 : PowerSeries ℤ_[7] →+* PowerSeries (ZMod 7) := PowerSeries.map PadicInt.toZMod
  let ofPS7 : PowerSeries (ZMod 7) →+* LaurentSeries (ZMod 7) := HahnSeries.ofPowerSeries ℤ (ZMod 7)
  have hz_ne : ofPS7 (map7 (diskSpec Q).zPS) ≠ 0 := by
    intro h0
    have hz0 : map7 (diskSpec Q).zPS = 0 := ofPS_injective (by rwa [map_zero])
    exact disk_yz_not_proportional_mod7 Q 0 1 (Or.inr one_ne_zero) (by simp [map7] at hz0; simp [hz0])
  have hu_emb : diskEmbF7 Q u.val = ofPS7 (map7 (evalV_PS d g Q)) := by
    change diskEmbF7 Q (Stage2.toFuncField d g7 / Stage2.toFuncField d powV1) = _
    rw [map_div₀, diskEmbF7_toFuncField Q d g7, diskEmbF7_toFuncField Q d powV1,
      div_div_div_cancel_right₀ (pow_ne_zero d hz_ne), diskPowV17_ps Q d, map_one, div_one]
    congr 1
    unfold evalV_PS
    rw [Stage2.mapV_evalV d map7]
    congr 1; ext m; simp [g7, map7, Stage2.mapV, PowerSeries.map_C]
  have hcoeff1 : (ofPS7 (map7 (evalV_PS d g Q))).coeff 1 ≠ 0 := by
    change (ofPS7 (map7 (evalV_PS d g Q))).coeff (1 : ℕ) ≠ 0
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, ← toDualZ7_c1]
    exact hc1
  have hord_le1 : Stage2.divHom d g7 hg7 (Stage2.ptPlace (diskPt7 Q)) ≤ 1 := by
    rw [← hu_ord, ordAt_eq_diskEmbF7_order Q u, hu_emb]
    exact HahnSeries.order_le_of_coeff_ne_zero hcoeff1
  -- Specialize `divHom d g_Q7` to `divHom d g_7` and use nonnegativity!
  have hred_eq : redDiv7 (Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ) =
      Stage2.divHom d g7 hg7 :=
    Stage2.specDiv_divHom_primitive (R := ℤ_[7]) PadicInt.toZMod g hg7
  have hle_red : Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ
      (Stage2.ptPlace (diskParamPt Q 0)) ≤
      redDiv7 (Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ)
      (Stage2.ptPlace (diskPt7 Q)) := by
    have hnn := Stage2.divHom_nonneg d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ
    set D := Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g) hgQ
    have hdecomp : D = Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (D (Stage2.ptPlace (diskParamPt Q 0))) +
        (D - Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (D (Stage2.ptPlace (diskParamPt Q 0)))) := by
      abel
    have hrest_nn : 0 ≤ D - Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (D (Stage2.ptPlace (diskParamPt Q 0))) := by
      intro v; simp only [Finsupp.sub_apply, Finsupp.zero_apply]
      by_cases hv : v = Stage2.ptPlace (diskParamPt Q 0)
      · subst hv; simp
      · rw [Finsupp.single_eq_of_ne hv, sub_zero]; exact hnn v
    have hred_rest_nn : 0 ≤ redDiv7 (D - Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (D (Stage2.ptPlace (diskParamPt Q 0)))) :=
      redDiv7_nonneg hrest_nn
    have hsum := congrArg (fun E : Stage2.Div ℚ_[7] => redDiv7 E (Stage2.ptPlace (diskPt7 Q))) hdecomp
    rw [map_add, Finsupp.add_apply] at hsum
    have hsing : redDiv7 (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (D (Stage2.ptPlace (diskParamPt Q 0))))
        (Stage2.ptPlace (diskPt7 Q)) = D (Stage2.ptPlace (diskParamPt Q 0)) := by
      have hsm : Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (D (Stage2.ptPlace (diskParamPt Q 0))) =
          (D (Stage2.ptPlace (diskParamPt Q 0))) • Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ) := by
        ext v; by_cases hv : v = Stage2.ptPlace (diskParamPt Q 0) <;> simp [hv]
      rw [hsm, map_zsmul, redDiv7_ptPlace, redPt7_diskParamPt]
      simp
    have hrest_v := hred_rest_nn (Stage2.ptPlace (diskPt7 Q))
    simp only [Finsupp.zero_apply] at hrest_v
    rw [hsing] at hsum
    omega
  rw [hred_eq] at hle_red
  omega

/-- **3-Line-Products Theorem**: for ANY noncollinear `T : DiskTriple` and ANY place `v` outside
`{ptPlace (diskParamPt T.q_i 0)}`, there is a conic `w ∈ homSpace 2 (T.divQ7 0 0 0)` with `divHom 2 w v = 0`! -/
theorem exists_avoiding_conic_of_diskTriple (T : DiskTriple) (v : Stage2.Place ℚ_[7])
    (hv0 : v ≠ Stage2.ptPlace (diskParamPt T.q0 0))
    (hv1 : v ≠ Stage2.ptPlace (diskParamPt T.q1 0))
    (hv2 : v ≠ Stage2.ptPlace (diskParamPt T.q2 0)) :
    ∃ (w : Stage2.V 2 ℚ_[7]) (hw : w ≠ 0),
      w ∈ Stage2.homSpace 2 (T.divQ7 0 0 0) ∧ Stage2.divHom 2 w hw v = 0 := by
  let p0 := diskParam T.q0 0
  let p1 := diskParam T.q1 0
  let p2 := diskParam T.q2 0
  let Mz : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
    !![p0.1, p0.2.1, p0.2.2; p1.1, p1.2.1, p1.2.2; p2.1, p2.2.1, p2.2.2]
  have hdet7 : (Mz.map PadicInt.toZMod).det ≠ 0 := by
    have hp : ∀ Q : Disk11, ∃ t : ZMod 7, t ≠ 0 ∧
        PadicInt.toZMod (diskParam Q 0).1 = t * (diskF7Pt Q).1 ∧
        PadicInt.toZMod (diskParam Q 0).2.1 = t * (diskF7Pt Q).2.1 ∧
        PadicInt.toZMod (diskParam Q 0).2.2 = t * (diskF7Pt Q).2.2 := fun Q => by
      have h1 := (diskSpec Q).paramAt_toZMod 0 (dvd_zero 7)
      have h0eq : (diskSpec Q).paramAt 0 (dvd_zero 7) = diskParam Q 0 := by
        simpa [diskParam, mul_zero] using (diskSpec Q).paramAt_seven_mul 0
      rw [h0eq] at h1
      rcases diskSpec_toZMod_projEq_diskF7Pt Q with ⟨t, ht, tx, ty, tz⟩
      exact ⟨t, ht, by rw [h1.1, tx], by rw [h1.2.1, ty], by rw [h1.2.2, tz]⟩
    obtain ⟨t0, ht0, hx0, hy0, hz0⟩ := hp T.q0
    obtain ⟨t1, ht1, hx1, hy1, hz1⟩ := hp T.q1
    obtain ⟨t2, ht2, hx2, hy2, hz2⟩ := hp T.q2
    let M7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
      !![(diskF7Pt T.q0).1, (diskF7Pt T.q0).2.1, (diskF7Pt T.q0).2.2;
         (diskF7Pt T.q1).1, (diskF7Pt T.q1).2.1, (diskF7Pt T.q1).2.2;
         (diskF7Pt T.q2).1, (diskF7Pt T.q2).2.1, (diskF7Pt T.q2).2.2]
    have hscale : Mz.map PadicInt.toZMod = Matrix.diagonal ![t0, t1, t2] * M7 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Mz, M7, p0, p1, p2, Matrix.mul_apply, Matrix.diagonal,
          hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2]
    rw [hscale, Matrix.det_mul, Matrix.det_diagonal]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 ht1) ht2) T.hdet
  let M : Matrix (Fin 3) (Fin 3) ℚ_[7] := Mz.map (algebraMap ℤ_[7] ℚ_[7])
  have hM_det : M.det ≠ 0 := by
    have hdet7' : PadicInt.toZMod Mz.det ≠ 0 := by
      have hmap : PadicInt.toZMod Mz.det = (Mz.map PadicInt.toZMod).det :=
        RingHom.map_det PadicInt.toZMod Mz
      rw [hmap]; exact hdet7
    have hunit : IsUnit Mz.det := (isUnit_iff_toZMod_ne_zero Mz.det).mpr hdet7'
    have huq : IsUnit (algebraMap ℤ_[7] ℚ_[7] Mz.det) := hunit.map _
    have hmapQ : algebraMap ℤ_[7] ℚ_[7] Mz.det = M.det :=
      RingHom.map_det (algebraMap ℤ_[7] ℚ_[7]) Mz
    rw [hmapQ] at huq
    exact huq.ne_zero
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)
  have hM_mul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det)
  let L : Fin 3 → Stage2.V 1 ℚ_[7] := fun j => Stage2.linFormV1 (M⁻¹ 0 j) (M⁻¹ 1 j) (M⁻¹ 2 j)
  have hL_eval : ∀ (i j : Fin 3), Stage2.evalV 1 (L j) (M i 0) (M i 1) (M i 2) = if i = j then 1 else 0 := by
    intro i j
    have hQi : qfPoly (M i 0) (M i 1) (M i 2) = 0 := by
      fin_cases i
      · exact diskParam_coe_qfPoly T.q0 0
      · exact diskParam_coe_qfPoly T.q1 0
      · exact diskParam_coe_qfPoly T.q2 0
    rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQi]
    have h1 := congrFun (congrFun hM_mul i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h1
    rw [← h1]; ring
  have hL_ne : ∀ j : Fin 3, L j ≠ 0 := fun j h0 => by
    have h := hL_eval j j
    rw [h0, Stage2.evalV_zero, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)] at h
    exact zero_ne_one h
  -- Key claim: at least two of `L 0, L 1, L 2` cannot BOTH vanish at `v`!
  have hnot_two : ∀ (j0 j1 j2 : Fin 3), j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
      Stage2.divHom 1 (L j1) (hL_ne j1) v = 0 ∨ Stage2.divHom 1 (L j2) (hL_ne j2) v = 0 := by
    intro j0 j1 j2 h01 h02 h12
    by_contra hboth
    push Not at hboth
    have hp1 : 0 < Stage2.divHom 1 (L j1) (hL_ne j1) v := by
      have hnn : 0 ≤ Stage2.divHom 1 (L j1) (hL_ne j1) v := Stage2.divHom_nonneg 1 _ _ _
      omega
    have hp2 : 0 < Stage2.divHom 1 (L j2) (hL_ne j2) v := by
      have hnn : 0 ≤ Stage2.divHom 1 (L j2) (hL_ne j2) v := Stage2.divHom_nonneg 1 _ _ _
      omega
    -- Express `X, Y, Z` in terms of `L 0, L 1, L 2`: `mon_k = ∑ j, M j k • L j`!
    have hmon_lin : ∀ k : Fin 3,
        (match k with
          | 0 => Stage2.monToV 1 (R := ℚ_[7]) 1 0 0
          | 1 => Stage2.monToV 1 (R := ℚ_[7]) 0 1 0
          | 2 => Stage2.monToV 1 (R := ℚ_[7]) 0 0 1) =
        M j0 k • L j0 + M j1 k • L j1 + M j2 k • L j2 := by
      intro k
      have hfin : (Finset.univ : Finset (Fin 3)) = {j0, j1, j2} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        omega
      have hsum_eq : ∑ j : Fin 3, M j k • L j = M j0 k • L j0 + M j1 k • L j1 + M j2 k • L j2 := by
        rw [hfin, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton, add_assoc]
      rw [← hsum_eq]
      have hcoeff : ∀ r : Fin 3, (∑ j : Fin 3, M j k * M⁻¹ r j) = if r = k then 1 else 0 := fun r => by
        have h := congrFun (congrFun hM_mul' r) k
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        simpa only [mul_comm] using h
      ext m
      have hL_exp : ∀ j : Fin 3, L j m =
          M⁻¹ 0 j * Stage2.monToV 1 (R := ℚ_[7]) 1 0 0 m +
          M⁻¹ 1 j * Stage2.monToV 1 (R := ℚ_[7]) 0 1 0 m +
          M⁻¹ 2 j * Stage2.monToV 1 (R := ℚ_[7]) 0 0 1 m := fun j => by
        simp [L, Stage2.linFormV1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL_exp]
      have hre : ∑ j : Fin 3, M j k * (M⁻¹ 0 j * Stage2.monToV 1 (R := ℚ_[7]) 1 0 0 m +
            M⁻¹ 1 j * Stage2.monToV 1 (R := ℚ_[7]) 0 1 0 m +
            M⁻¹ 2 j * Stage2.monToV 1 (R := ℚ_[7]) 0 0 1 m) =
          (∑ j : Fin 3, M j k * M⁻¹ 0 j) * Stage2.monToV 1 (R := ℚ_[7]) 1 0 0 m +
          (∑ j : Fin 3, M j k * M⁻¹ 1 j) * Stage2.monToV 1 (R := ℚ_[7]) 0 1 0 m +
          (∑ j : Fin 3, M j k * M⁻¹ 2 j) * Stage2.monToV 1 (R := ℚ_[7]) 0 0 1 m := by
        simp only [Fin.sum_univ_three]; ring
      rw [hre, hcoeff 0, hcoeff 1, hcoeff 2]
      fin_cases k <;> simp
    let ptJ : Fin 3 → Stage2.QfPoint ℚ_[7] := ![diskParamPt T.q0 0, diskParamPt T.q1 0, diskParamPt T.q2 0]
    have hpt_j : ∀ j : Fin 3, ptJ j =
        Stage2.mkPt (M j 0) (M j 1) (M j 2)
          (by fin_cases j
              · exact diskParam_coe_ne T.q0 0
              · exact diskParam_coe_ne T.q1 0
              · exact diskParam_coe_ne T.q2 0)
          (by fin_cases j
              · exact diskParam_coe_qfPoly T.q0 0
              · exact diskParam_coe_qfPoly T.q1 0
              · exact diskParam_coe_qfPoly T.q2 0) := fun j => by
      fin_cases j <;> rfl
    have hv_eq_j0 : v = Stage2.ptPlace (ptJ j0) := by
      rw [hpt_j j0]
      rcases v with w | q
      · -- Finite place `w`: `toAffFunc 1 (L j1), toAffFunc 1 (L j2) ∈ w.asIdeal`!
        have h1_mem := toAffFunc_mem_of_divHom_fin_pos (L j1) (hL_ne j1) w hp1
        have h2_mem := toAffFunc_mem_of_divHom_fin_pos (L j2) (hL_ne j2) w hp2
        have hX_aff : Stage2.toAffFunc 1 (Stage2.monToV 1 (R := ℚ_[7]) 1 0 0) = Stage2.affX ℚ_[7] := by
          change Stage2.homToAff ℚ_[7] (Stage2.toQfHomRing 1 (Stage2.monToV 1 1 0 0)) = _
          rw [Stage2.toQfHomRing_monToV (by decide : 1 + 0 + 0 = 1)]
          change MvPolynomial.aeval ![Stage2.affX ℚ_[7], Stage2.affY ℚ_[7], (1 : Stage2.QfAffRing ℚ_[7])]
            (Stage2.monXYZ ℚ_[7] 1 0 0) = _
          simp [Stage2.monXYZ]
        have hY_aff : Stage2.toAffFunc 1 (Stage2.monToV 1 (R := ℚ_[7]) 0 1 0) = Stage2.affY ℚ_[7] := by
          change Stage2.homToAff ℚ_[7] (Stage2.toQfHomRing 1 (Stage2.monToV 1 0 1 0)) = _
          rw [Stage2.toQfHomRing_monToV (by decide : 0 + 1 + 0 = 1)]
          change MvPolynomial.aeval ![Stage2.affX ℚ_[7], Stage2.affY ℚ_[7], (1 : Stage2.QfAffRing ℚ_[7])]
            (Stage2.monXYZ ℚ_[7] 0 1 0) = _
          simp [Stage2.monXYZ]
        have hZ_aff : Stage2.toAffFunc 1 (Stage2.monToV 1 (R := ℚ_[7]) 0 0 1) = 1 := by
          change Stage2.homToAff ℚ_[7] (Stage2.toQfHomRing 1 (Stage2.monToV 1 0 0 1)) = _
          rw [Stage2.toQfHomRing_monToV (by decide : 0 + 0 + 1 = 1)]
          change MvPolynomial.aeval ![Stage2.affX ℚ_[7], Stage2.affY ℚ_[7], (1 : Stage2.QfAffRing ℚ_[7])]
            (Stage2.monXYZ ℚ_[7] 0 0 1) = _
          simp [Stage2.monXYZ]
        have hZ_id := congrArg (Stage2.toAffFunc 1) (hmon_lin 2)
        have hX_id := congrArg (Stage2.toAffFunc 1) (hmon_lin 0)
        have hY_id := congrArg (Stage2.toAffFunc 1) (hmon_lin 1)
        simp only [hZ_aff, hX_aff, hY_aff, map_add, map_smul] at hZ_id hX_id hY_id
        have hz0_ne : M j0 2 ≠ 0 := by
          intro hz0
          rw [hz0, zero_smul, zero_add] at hZ_id
          have h1w : (1 : Stage2.QfAffRing ℚ_[7]) ∈ w.asIdeal := by
            rw [hZ_id, Algebra.smul_def, Algebra.smul_def]
            exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h1_mem) (w.asIdeal.mul_mem_left _ h2_mem)
          exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1w isUnit_one)
        let a0 : ℚ_[7] := M j0 0 / M j0 2
        let b0 : ℚ_[7] := M j0 1 / M j0 2
        have hQa0b0 : qfPoly a0 b0 1 = 0 := by
          have hQi : qfPoly (M j0 0) (M j0 1) (M j0 2) = 0 := by
            fin_cases j0
            · exact diskParam_coe_qfPoly T.q0 0
            · exact diskParam_coe_qfPoly T.q1 0
            · exact diskParam_coe_qfPoly T.q2 0
          have hsc := Stage2.qfPoly_homog (M j0 2)⁻¹ (M j0 0) (M j0 1) (M j0 2)
          rw [hQi, mul_zero] at hsc
          simpa only [a0, b0, div_eq_inv_mul, inv_mul_cancel₀ hz0_ne] using hsc
        have hXa_mem : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0 ∈ w.asIdeal := by
          have heq : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0 =
              algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j1 0 - a0 * M j1 2) * Stage2.toAffFunc 1 (L j1) +
              algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j2 0 - a0 * M j2 2) * Stage2.toAffFunc 1 (L j2) := by
            have h1 := congrArg (fun t => algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0 * t) hZ_id
            rw [mul_one] at h1
            have hcancel : a0 * M j0 2 = M j0 0 := div_mul_cancel₀ _ hz0_ne
            rw [hX_id, h1]
            simp only [Algebra.smul_def, map_sub, map_mul]
            have hc : algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0 *
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j0 2) =
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j0 0) := by
              rw [← map_mul, hcancel]
            linear_combination -hc * Stage2.toAffFunc 1 (L j0)
          rw [heq]
          exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h1_mem) (w.asIdeal.mul_mem_left _ h2_mem)
        have hYb_mem : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) b0 ∈ w.asIdeal := by
          have heq : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) b0 =
              algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j1 1 - b0 * M j1 2) * Stage2.toAffFunc 1 (L j1) +
              algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j2 1 - b0 * M j2 2) * Stage2.toAffFunc 1 (L j2) := by
            have h1 := congrArg (fun t => algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) b0 * t) hZ_id
            rw [mul_one] at h1
            have hcancel : b0 * M j0 2 = M j0 1 := div_mul_cancel₀ _ hz0_ne
            rw [hY_id, h1]
            simp only [Algebra.smul_def, map_sub, map_mul]
            have hc : algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) b0 *
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j0 2) =
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (M j0 1) := by
              rw [← map_mul, hcancel]
            linear_combination -hc * Stage2.toAffFunc 1 (L j0)
          rw [heq]
          exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h1_mem) (w.asIdeal.mul_mem_left _ h2_mem)
        have hker_le : RingHom.ker (Stage2.evAffPt a0 b0 hQa0b0).toRingHom ≤ w.asIdeal := by
          intro r hr
          obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := Stage2.qfPolyY ℚ_[7]) r
          -- Write `r = ev(r) + (r - ev(r))` where `r - ev(r)` is in ideal `(affX - a0, affY - b0)`!
          have hsub_mem : ∀ q : Polynomial (Polynomial ℚ_[7]),
              AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) q -
                algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7])
                  (Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) q)) ∈ w.asIdeal := by
            intro q
            induction q using Polynomial.induction_on' with
            | add p1 p2 ih1 ih2 =>
              have : AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) (p1 + p2) -
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7])
                    (Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) (p1 + p2))) =
                  (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) p1 -
                    algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7])
                      (Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) p1))) +
                  (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) p2 -
                    algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7])
                      (Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) p2))) := by
                simp only [map_add]; ring
              rw [this]; exact w.asIdeal.add_mem ih1 ih2
            | monomial n c =>
              have hc_mem : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) c -
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 c) ∈ w.asIdeal := by
                induction c using Polynomial.induction_on' with
                | add c1 c2 ih1 ih2 =>
                  have : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (c1 + c2) -
                      algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 (c1 + c2)) =
                      (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) c1 -
                        algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 c1)) +
                      (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) c2 -
                        algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 c2)) := by
                    simp only [map_add, Polynomial.eval_add]; ring
                  rw [this]; exact w.asIdeal.add_mem ih1 ih2
                | monomial k coeff =>
                  have hYk : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.monomial k coeff) =
                      algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) coeff * (Stage2.affY ℚ_[7]) ^ k := by
                    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
                  rw [hYk, Polynomial.eval_monomial, map_mul, map_pow, ← mul_sub]
                  exact w.asIdeal.mul_mem_left _ (sub_dvd_pow_sub_pow (Stage2.affY ℚ_[7])
                    (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) b0) k |>.elim fun q hq => by
                      rw [hq]; exact w.asIdeal.mul_mem_right q hYb_mem)
              have hmk : AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) (Polynomial.monomial n c) =
                  AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) c * (Stage2.affX ℚ_[7]) ^ n := by
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
              have hev_of : ∀ r : Polynomial ℚ_[7],
                  Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) r) =
                    Polynomial.eval b0 r := by
                intro r
                induction r using Polynomial.induction_on' with
                | add c1 c2 ih1 ih2 => rw [map_add, map_add, Polynomial.eval_add, ih1, ih2]
                | monomial k coeff =>
                  have hYk : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.monomial k coeff) =
                      algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) coeff * (Stage2.affY ℚ_[7]) ^ k := by
                    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
                  rw [hYk, map_mul, map_pow, Stage2.evAffPt_affY, Polynomial.eval_monomial]
                  simp
              have hev : Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) (Polynomial.monomial n c)) =
                  Polynomial.eval b0 c * a0 ^ n := by
                rw [hmk, map_mul, map_pow, Stage2.evAffPt_affX, hev_of c]
              rw [hev, hmk, map_mul, map_pow]
              have hsplit : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) c * (Stage2.affX ℚ_[7]) ^ n -
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 c) *
                    (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0) ^ n =
                  (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) c -
                    algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 c)) * (Stage2.affX ℚ_[7]) ^ n +
                  algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Polynomial.eval b0 c) *
                    ((Stage2.affX ℚ_[7]) ^ n - (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0) ^ n) := by ring
              rw [hsplit]
              refine w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hc_mem) (w.asIdeal.mul_mem_left _ ?_)
              rcases sub_dvd_pow_sub_pow (Stage2.affX ℚ_[7]) (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) a0) n with ⟨q', hq'⟩
              rw [hq']; exact w.asIdeal.mul_mem_right q' hXa_mem
          have hhr : Stage2.evAffPt a0 b0 hQa0b0 (AdjoinRoot.mk (Stage2.qfPolyY ℚ_[7]) p) = 0 := hr
          have hmem := hsub_mem p
          rw [hhr, map_zero, sub_zero] at hmem
          exact hmem
        have hmax : (Stage2.affPtSpectrum a0 b0 hQa0b0).asIdeal.IsMaximal :=
          Ring.DimensionLEOne.maximalOfPrime (Stage2.affPtSpectrum a0 b0 hQa0b0).ne_bot
            (Stage2.affPtSpectrum a0 b0 hQa0b0).isPrime
        have hweq : w = Stage2.affPtSpectrum a0 b0 hQa0b0 := by
          ext : 1
          exact (hmax.eq_of_le w.isPrime.ne_top hker_le).symm
        have hpt_eq : ptJ j0 = Stage2.mkAffPt a0 b0 hQa0b0 := by
          rw [hpt_j j0, Stage2.mkAffPt, Stage2.mkPt_eq_iff]
          exact ⟨M j0 2, hz0_ne, (mul_div_cancel₀ _ hz0_ne).symm, (mul_div_cancel₀ _ hz0_ne).symm, (mul_one _).symm⟩
        rw [← hpt_j j0, hpt_eq, Stage2.ptPlace_mkAffPt, hweq]
      · -- Infinite place `q ∈ {P0, P1, P2}`: `L j1(q) = 0` and `L j2(q) = 0`!
        let Pq : Stage2.QfPoint ℚ_[7] := match q with
          | .P0 => Stage2.P0_pt ℚ_[7]
          | .P1 => Stage2.P1_pt ℚ_[7]
          | .P2 => Stage2.P2_pt ℚ_[7]
        have hq_pt : Stage2.Place.inf q = Stage2.ptPlace Pq := by
          cases q
          · exact (Stage2.ptPlace_P0 ℚ_[7]).symm
          · exact (Stage2.ptPlace_P1 ℚ_[7]).symm
          · exact (Stage2.ptPlace_P2 ℚ_[7]).symm
        let qv : Fin 3 → ℚ_[7] := match q with
          | .P0 => ![1, 0, 0]
          | .P1 => ![0, 1, 0]
          | .P2 => ![1, 1, 0]
        have hPq_eq : Pq = Stage2.mkPt (qv 0) (qv 1) (qv 2)
            (by cases q <;> simp [qv])
            (by cases q <;> simp [qv, qfPoly]) := by
          cases q <;> rfl
        have hLq : ∀ j : Fin 3, Stage2.evalV 1 (L j) (qv 0) (qv 1) (qv 2) =
            (M⁻¹ᵀ *ᵥ qv) j := fun j => by
          have hQq : qfPoly (qv 0) (qv 1) (qv 2) = 0 := by cases q <;> simp [qv, qfPoly]
          rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQq]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hq1 : (M⁻¹ᵀ *ᵥ qv) j1 = 0 := by
          rw [← hLq j1]
          change 0 < Stage2.divHom 1 (L j1) (hL_ne j1) (Stage2.Place.inf q) at hp1
          rw [hq_pt, hPq_eq] at hp1
          exact (Stage2.divHom_ptPlace_pos_iff 1 (L j1) (hL_ne j1) _ _ _ _ _).mp hp1
        have hq2 : (M⁻¹ᵀ *ᵥ qv) j2 = 0 := by
          rw [← hLq j2]
          change 0 < Stage2.divHom 1 (L j2) (hL_ne j2) (Stage2.Place.inf q) at hp2
          rw [hq_pt, hPq_eq] at hp2
          exact (Stage2.divHom_ptPlace_pos_iff 1 (L j2) (hL_ne j2) _ _ _ _ _).mp hp2
        set Mv : Fin 3 → ℚ_[7] := M⁻¹ᵀ *ᵥ qv
        let α := Mv j0
        have hqv_eq : qv = α • (fun k : Fin 3 => M j0 k) := by
          have hmulT : Mᵀ * M⁻¹ᵀ = 1 := by
            rw [← Matrix.transpose_mul, hM_mul', Matrix.transpose_one]
          have hback : qv = Mᵀ *ᵥ Mv := by
            dsimp only [Mv]; rw [Matrix.mulVec_mulVec, hmulT, Matrix.one_mulVec]
          rw [hback]
          ext k
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
          have hfin : (Finset.univ : Finset (Fin 3)) = {j0, j1, j2} := by
            ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; omega
          rw [hfin, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton, hq1, hq2, mul_zero, mul_zero, add_zero, add_zero, mul_comm]
        have hα_ne : α ≠ 0 := by
          intro hα0
          rw [hα0, zero_smul] at hqv_eq
          cases q
          · exact one_ne_zero (congrFun hqv_eq 0)
          · exact one_ne_zero (congrFun hqv_eq 1)
          · exact one_ne_zero (congrFun hqv_eq 0)
        change Stage2.Place.inf q = _
        rw [hq_pt, hPq_eq]
        congr 1
        rw [Stage2.mkPt_eq_iff]
        exact ⟨α, hα_ne, congrFun hqv_eq 0, congrFun hqv_eq 1, congrFun hqv_eq 2⟩
    fin_cases j0
    · exact hv0 hv_eq_j0
    · exact hv1 hv_eq_j0
    · exact hv2 hv_eq_j0
  -- From `hnot_two`, at least TWO of `L 0, L 1, L 2` have `divHom 1 _ v = 0`!
  have h12 := hnot_two 0 1 2 (by decide) (by decide) (by decide)
  have h02 := hnot_two 1 0 2 (by decide) (by decide) (by decide)
  have h01 := hnot_two 2 0 1 (by decide) (by decide) (by decide)
  have hpair : ∃ i j : Fin 3, i ≠ j ∧
      Stage2.divHom 1 (L i) (hL_ne i) v = 0 ∧ Stage2.divHom 1 (L j) (hL_ne j) v = 0 := by
    rcases h12 with h1 | h2
    · rcases h02 with h0 | h2'
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨1, 2, by decide, h1, h2'⟩
    · rcases h01 with h0 | h1'
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exact ⟨1, 2, by decide, h1', h2⟩
  rcases hpair with ⟨i, j, hij, hi0, hj0⟩
  let w := Stage2.mulV 1 1 (L i) (L j)
  have hw_ne : w ≠ 0 := Stage2.mulV_ne_zero (hL_ne i) (hL_ne j)
  refine ⟨w, hw_ne, ?_, ?_⟩
  · -- Show `w ∈ homSpace 2 (T.divQ7 0 0 0)`!
    intro hw0
    have hdiv_w := Stage2.divHom_mulV 1 1 (L i) (L j) (hL_ne i) (hL_ne j) hw0
    rw [hdiv_w]
    let ptK : Fin 3 → Stage2.QfPoint ℚ_[7] := ![diskParamPt T.q0 0, diskParamPt T.q1 0, diskParamPt T.q2 0]
    have hpt_k : ∀ k : Fin 3, ptK k =
        Stage2.mkPt (M k 0) (M k 1) (M k 2)
          (by fin_cases k
              · exact diskParam_coe_ne T.q0 0
              · exact diskParam_coe_ne T.q1 0
              · exact diskParam_coe_ne T.q2 0)
          (by fin_cases k
              · exact diskParam_coe_qfPoly T.q0 0
              · exact diskParam_coe_qfPoly T.q1 0
              · exact diskParam_coe_qfPoly T.q2 0) := fun k => by fin_cases k <;> rfl
    have hvan_k : ∀ k : Fin 3, 1 ≤ Stage2.divHom 1 (L i) (hL_ne i) (Stage2.ptPlace (ptK k)) +
        Stage2.divHom 1 (L j) (hL_ne j) (Stage2.ptPlace (ptK k)) := by
      intro k
      have hnn_i : 0 ≤ Stage2.divHom 1 (L i) (hL_ne i) (Stage2.ptPlace (ptK k)) := Stage2.divHom_nonneg 1 _ _ _
      have hnn_j : 0 ≤ Stage2.divHom 1 (L j) (hL_ne j) (Stage2.ptPlace (ptK k)) := Stage2.divHom_nonneg 1 _ _ _
      by_cases hki : k = i
      · have hkj : k ≠ j := hki ▸ hij
        have hpos : 0 < Stage2.divHom 1 (L j) (hL_ne j) (Stage2.ptPlace (ptK k)) := by
          rw [hpt_k k, Stage2.divHom_ptPlace_pos_iff, hL_eval k j, ite_eq_right_iff.mpr (fun h => absurd h hkj)]
        omega
      · have hpos : 0 < Stage2.divHom 1 (L i) (hL_ne i) (Stage2.ptPlace (ptK k)) := by
          rw [hpt_k k, Stage2.divHom_ptPlace_pos_iff, hL_eval k i, ite_eq_right_iff.mpr (fun h => absurd h hki)]
        omega
    intro u
    have hnn : 0 ≤ (Stage2.divHom 1 (L i) (hL_ne i) + Stage2.divHom 1 (L j) (hL_ne j)) u := by
      exact add_nonneg (Stage2.divHom_nonneg 1 _ _ u) (Stage2.divHom_nonneg 1 _ _ u)
    have h01_pl : Stage2.ptPlace (diskParamPt T.q0 0) ≠ Stage2.ptPlace (diskParamPt T.q1 0) :=
      fun h => T.h01 (ptPlace_diskParamPt_inj h).1
    have h02_pl : Stage2.ptPlace (diskParamPt T.q0 0) ≠ Stage2.ptPlace (diskParamPt T.q2 0) :=
      fun h => T.h02 (ptPlace_diskParamPt_inj h).1
    have h12_pl : Stage2.ptPlace (diskParamPt T.q1 0) ≠ Stage2.ptPlace (diskParamPt T.q2 0) :=
      fun h => T.h12 (ptPlace_diskParamPt_inj h).1
    by_cases hu0 : u = Stage2.ptPlace (diskParamPt T.q0 0)
    · subst hu0
      simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01_pl, Finsupp.single_eq_of_ne h02_pl, add_zero]
      exact hvan_k 0
    · by_cases hu1 : u = Stage2.ptPlace (diskParamPt T.q1 0)
      · subst hu1
        simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm h01_pl), Finsupp.single_eq_of_ne h12_pl, zero_add, add_zero]
        exact hvan_k 1
      · by_cases hu2 : u = Stage2.ptPlace (diskParamPt T.q2 0)
        · subst hu2
          simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (Ne.symm h02_pl), Finsupp.single_eq_of_ne (Ne.symm h12_pl), zero_add]
          exact hvan_k 2
        · simp only [DiskTriple.divQ7, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hu0, Finsupp.single_eq_of_ne hu1, Finsupp.single_eq_of_ne hu2, add_zero]
          exact hnn
  · rw [Stage2.divHom_mulV 1 1 (L i) (L j) (hL_ne i) (hL_ne j) hw_ne, Finsupp.add_apply, hi0, hj0, add_zero]

/-- **Universal `S5` Colon Inclusion**: for ANY `T : DiskTriple` and ANY `qRef ∈ homSpace 2 (T.divQ7 0 0 0)`
with simple zeros on `T`, `colonSubspace 4 2 (homSpace 2 (T.divQ7 0 0 0)) (principalMulRight 4 2 qRef) ≤ homSpace 4 S5`! -/
theorem colonSubspace_le_homSpace_S5 (T : DiskTriple)
    {qRef : Stage2.V 2 ℚ_[7]} (hq_ne : qRef ≠ 0)
    (hq0 : Stage2.divHom 2 qRef hq_ne (Stage2.ptPlace (diskParamPt T.q0 0)) = 1)
    (hq1 : Stage2.divHom 2 qRef hq_ne (Stage2.ptPlace (diskParamPt T.q1 0)) = 1)
    (hq2 : Stage2.divHom 2 qRef hq_ne (Stage2.ptPlace (diskParamPt T.q2 0)) = 1) :
    Stage2.colonSubspace 4 2 (Stage2.homSpace 2 (T.divQ7 0 0 0)) (Stage2.principalMulRight 4 2 qRef) ≤
      Stage2.homSpace 4 (Stage2.divHom 2 qRef hq_ne - T.divQ7 0 0 0) := by
  intro f hf hf_ne v
  have h01_pl : Stage2.ptPlace (diskParamPt T.q0 0) ≠ Stage2.ptPlace (diskParamPt T.q1 0) :=
    fun h => T.h01 (ptPlace_diskParamPt_inj h).1
  have h02_pl : Stage2.ptPlace (diskParamPt T.q0 0) ≠ Stage2.ptPlace (diskParamPt T.q2 0) :=
    fun h => T.h02 (ptPlace_diskParamPt_inj h).1
  have h12_pl : Stage2.ptPlace (diskParamPt T.q1 0) ≠ Stage2.ptPlace (diskParamPt T.q2 0) :=
    fun h => T.h12 (ptPlace_diskParamPt_inj h).1
  by_cases hv0 : v = Stage2.ptPlace (diskParamPt T.q0 0)
  · subst hv0
    simp only [Finsupp.sub_apply, DiskTriple.divQ7, Finsupp.add_apply, hq0, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01_pl, Finsupp.single_eq_of_ne h02_pl, add_zero, sub_self]
    exact Stage2.divHom_nonneg 4 f hf_ne _
  · by_cases hv1 : v = Stage2.ptPlace (diskParamPt T.q1 0)
    · subst hv1
      simp only [Finsupp.sub_apply, DiskTriple.divQ7, Finsupp.add_apply, hq1, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Ne.symm h01_pl), Finsupp.single_eq_of_ne h12_pl, zero_add, add_zero, sub_self]
      exact Stage2.divHom_nonneg 4 f hf_ne _
    · by_cases hv2 : v = Stage2.ptPlace (diskParamPt T.q2 0)
      · subst hv2
        simp only [Finsupp.sub_apply, DiskTriple.divQ7, Finsupp.add_apply, hq2, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Ne.symm h02_pl), Finsupp.single_eq_of_ne (Ne.symm h12_pl), zero_add, sub_self]
        exact Stage2.divHom_nonneg 4 f hf_ne _
      · obtain ⟨w, hw_ne, hw_mem, hw_v⟩ := exists_avoiding_conic_of_diskTriple T v hv0 hv1 hv2
        obtain ⟨g, hg⟩ := hf w hw_mem
        have hfw_ne : Stage2.mulV 4 2 f w ≠ 0 := Stage2.mulV_ne_zero hf_ne hw_ne
        have hg_ne : g ≠ 0 := fun h0 => hfw_ne (by rw [← hg, h0]; simp)
        have hgq_ne : Stage2.mulV 4 2 g qRef ≠ 0 := hg ▸ hfw_ne
        have hdiv_eq : Stage2.divHom 4 f hf_ne + Stage2.divHom 2 w hw_ne =
            Stage2.divHom 4 g hg_ne + Stage2.divHom 2 qRef hq_ne := by
          rw [← Stage2.divHom_mulV 4 2 f w hf_ne hw_ne hfw_ne,
            ← Stage2.divHom_mulV 4 2 g qRef hg_ne hq_ne hgq_ne]
          have hcongr : ∀ {u1 u2 : Stage2.V 6 ℚ_[7]} (h : u1 = u2) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0),
              Stage2.divHom 6 u1 h1 = Stage2.divHom 6 u2 h2 := by rintro _ _ rfl _ _; rfl
          exact hcongr hg.symm hfw_ne hgq_ne
        have hv_eq := congrArg (fun D : Stage2.Div ℚ_[7] => D v) hdiv_eq
        simp only [Finsupp.add_apply, hw_v, add_zero] at hv_eq
        have hg_nn : 0 ≤ Stage2.divHom 4 g hg_ne v := Stage2.divHom_nonneg 4 g hg_ne v
        simp only [Finsupp.sub_apply, DiskTriple.divQ7, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hv0, Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2, add_zero, sub_zero]
        omega

/-- **Degree-5 Bézout Disjointness**: if `L1 * p1 + qRef_7 * p2 = Z^5` in `V 5 (ZMod 7)`, then
`divHom 1 L1_7` and `divHom 2 qRef_7` have disjoint supports over `𝔽_7`! -/
theorem disjoint_L1_qRef_of_bezout {q7 : Stage2.V 2 (ZMod 7)} (hq7 : q7 ≠ 0)
    (hL1 : Stage2.L1_V1 (ZMod 7) ≠ 0)
    (p1 : Stage2.V 4 (ZMod 7)) (p2 : Stage2.V 3 (ZMod 7))
    (hbez : Stage2.mulV 1 4 (Stage2.L1_V1 (ZMod 7)) p1 + Stage2.mulV 2 3 q7 p2 =
      Stage2.monToV 5 0 0 5) :
    Disjoint (Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1).support
      (Stage2.divHom 2 q7 hq7).support := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [Finsupp.mem_support_iff] at hv1 hv2
  have h1_pos : 0 < Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1 v := by
    have hnn := Stage2.divHom_nonneg 1 (Stage2.L1_V1 (ZMod 7)) hL1 v
    simp only [Finsupp.zero_apply] at hnn; omega
  have h2_pos : 0 < Stage2.divHom 2 q7 hq7 v := by
    have hnn := Stage2.divHom_nonneg 2 q7 hq7 v
    simp only [Finsupp.zero_apply] at hnn; omega
  rcases v with w | q
  · have hL1_mem := toAffFunc_mem_of_divHom_fin_pos (Stage2.L1_V1 (ZMod 7)) hL1 w h1_pos
    have hq_mem := toAffFunc_mem_of_divHom_fin_pos q7 hq7 w h2_pos
    have hZ5 : Stage2.toAffFunc 5 (Stage2.monToV 5 (R := ZMod 7) 0 0 5) = 1 := by
      change Stage2.homToAff (ZMod 7) (Stage2.toQfHomRing 5 (Stage2.monToV 5 0 0 5)) = 1
      rw [Stage2.toQfHomRing_monToV (by decide : 0 + 0 + 5 = 5)]
      change MvPolynomial.aeval ![Stage2.affX (ZMod 7), Stage2.affY (ZMod 7), (1 : Stage2.QfAffRing (ZMod 7))]
        (Stage2.monXYZ (ZMod 7) 0 0 5) = 1
      simp [Stage2.monXYZ]
    have haff := congrArg (Stage2.toAffFunc 5) hbez
    rw [map_add, Stage2.toAffFunc_mulV 1 4, Stage2.toAffFunc_mulV 2 3, hZ5] at haff
    have h1_in : (1 : Stage2.QfAffRing (ZMod 7)) ∈ w.asIdeal := by
      rw [← haff]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hL1_mem) (w.asIdeal.mul_mem_right _ hq_mem)
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_in isUnit_one)
  · cases q
    · change 0 < Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1 (Stage2.Place.inf .P0) at h1_pos
      rw [← Stage2.ptPlace_P0 (ZMod 7), Stage2.P0_pt, Stage2.divHom_ptPlace_pos_iff,
        Stage2.evalV_L1_V1 1 0 0 (by decide)] at h1_pos
      exact absurd h1_pos (by decide)
    · change 0 < Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1 (Stage2.Place.inf .P1) at h1_pos
      rw [← Stage2.ptPlace_P1 (ZMod 7), Stage2.P1_pt, Stage2.divHom_ptPlace_pos_iff,
        Stage2.evalV_L1_V1 0 1 0 (by decide)] at h1_pos
      exact absurd h1_pos (by decide)
    · change 0 < Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1 (Stage2.Place.inf .P2) at h1_pos
      rw [← Stage2.ptPlace_P2 (ZMod 7), Stage2.P2_pt, Stage2.divHom_ptPlace_pos_iff,
        Stage2.evalV_L1_V1 1 1 0 (by decide)] at h1_pos
      exact absurd h1_pos (by decide)

private theorem reducedMon2_val (k : Fin 6) :
    ((Stage2.reducedMonEquivFin 2).symm (k.cast (by decide : 6 = (Stage2.reducedMonList 2).length))).1 =
      (match k with
       | 0 => (2, 0, 0) | 1 => (1, 1, 0) | 2 => (1, 0, 1)
       | 3 => (0, 2, 0) | 4 => (0, 1, 1) | 5 => (0, 0, 2)) := by
  rw [reducedMonEquivFin_symm_val]
  fin_cases k <;> decide

/-! ## Section 2: Certified Readout Triple Specification (`ReadoutSpec`, `readoutSpecA`, `readoutSpecB`) -/

/-- Exact mod-`7^5` coordinates `(x0, y0, z0)` of `diskParam Q 0`. -/
def diskPt0Mod5 (Q : Disk11) : ℕ × ℕ × ℕ :=
  ((diskX5 Q).c0.val, (diskY5 Q).c0.val, (diskZ5 Q).c0.val)

theorem diskPt0Mod5_spec (Q : Disk11) :
    PadicInt.toZModPow 5 (diskParam Q 0).1 = ((diskPt0Mod5 Q).1 : ZMod (7 ^ 5)) ∧
    PadicInt.toZModPow 5 (diskParam Q 0).2.1 = ((diskPt0Mod5 Q).2.1 : ZMod (7 ^ 5)) ∧
    PadicInt.toZModPow 5 (diskParam Q 0).2.2 = ((diskPt0Mod5 Q).2.2 : ZMod (7 ^ 5)) := by
  have h0eq : diskParam Q 0 = ((diskSpec Q).x0, (diskSpec Q).y0, (diskSpec Q).z0) := by
    have h1 := ((diskSpec Q).paramAt_seven_mul 0).symm
    change diskParam Q 0 = (diskSpec Q).paramAt (7 * 0) (dvd_mul_right 7 0) at h1
    rw [h1]
    simp only [DiskSpec.paramAt, evalPS_seven_mul_zero,
      (diskSpec Q).coeff0_coords.1, (diskSpec Q).coeff0_coords.2.1, (diskSpec Q).coeff0_coords.2.2]
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hc0 : ∀ f : PowerSeries ℤ_[7], (toModSer5 f).c0 = PadicInt.toZModPow 5 (PowerSeries.coeff 0 f) := fun _ => rfl
  rw [h0eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← (diskSpec Q).coeff0_coords.1, ← hc0, hx]; simp [diskPt0Mod5]
  · rw [← (diskSpec Q).coeff0_coords.2.1, ← hc0, hy]; simp [diskPt0Mod5]
  · rw [← (diskSpec Q).coeff0_coords.2.2, ← hc0, hz]; simp [diskPt0Mod5]

/-- Pure-`Nat` evaluation of the 6 standard degree-2 monomials at `(x, y, z) mod M5`. -/
def evalStd2Row5 (p : ℕ × ℕ × ℕ) : List ℕ :=
  let (x, y, z) := p
  [Nat.mod (x * x) M5, Nat.mod (x * y) M5, Nat.mod (x * z) M5,
   Nat.mod (y * y) M5, Nat.mod (y * z) M5, Nat.mod (z * z) M5]

/-- Pure-`Nat` certificate constructing a `ReadoutSpec` for a `DiskTriple`. -/
structure ReadoutSpecCert where
  T : DiskTriple
  piv3 : List ℕ
  free3 : List ℕ
  inv3_7 : List (List ℕ)
  W_B3_5 : List (List ℕ)
  qCoeffs : List ℕ
  piv6_14 : List ℕ
  rest6_8 : List ℕ
  invQ14_5 : List (List ℕ)

def ReadoutSpecCert.qRef5 (c : ReadoutSpecCert) : List ℕ :=
  linCombMod M5 6 c.qCoeffs c.W_B3_5

def ReadoutSpecCert.K6_list (c : ReadoutSpecCert) : List (List ℕ) :=
  let q5 := c.qRef5
  let Q14 := (List.range 14).map fun k => mulSpec42.mulMod M5 (stdBasisList 14 k) q5
  let Q_rest := (List.range 8).map fun s =>
    let col := c.rest6_8.getD s 0
    (List.range 14).map fun k => (Q14.getD k []).getD col 0
  matMulMod M5 8 14 14 Q_rest c.invQ14_5

def ReadoutSpecCert.check (c : ReadoutSpecCert) : Bool :=
  checkIndexPartition 3 3 6 c.piv3 c.free3 &&
  checkIndexPartition 14 8 22 c.piv6_14 c.rest6_8 &&
  (c.qCoeffs.length == 3) &&
  (let pts := [diskPt0Mod5 c.T.q0, diskPt0Mod5 c.T.q1, diskPt0Mod5 c.T.q2]
   let M3 := pts.map evalStd2Row5
   let A3_7 := (List.range 3).map fun i =>
     (List.range 3).map fun j => Nat.mod ((M3.getD i []).getD (c.piv3.getD j 0) 0) 7
   checkMatMulId 7 3 A3_7 c.inv3_7 &&
   ((List.range 3).all fun a =>
     let wa := c.W_B3_5.getD a []
     (List.range 3).all fun i =>
       Nat.mod ((List.range 6).foldl (fun acc j =>
         acc + (M3.getD i []).getD j 0 * wa.getD j 0) 0) M5 == 0) &&
   ((List.range 3).all fun a =>
     let wa := c.W_B3_5.getD a []
     (List.range 3).all fun b =>
       Nat.mod (wa.getD (c.free3.getD b 0) 0) M5 == (if a == b then 1 else 0)) &&
   (let q5 := c.qRef5
    let Q14 := (List.range 14).map fun k => mulSpec42.mulMod M5 (stdBasisList 14 k) q5
    let Q_piv := (List.range 14).map fun r =>
      let col := c.piv6_14.getD r 0
      (List.range 14).map fun k => (Q14.getD k []).getD col 0
    checkMatMulId M5 14 Q_piv c.invQ14_5))

/-- Certified exact `ℤ_[7]` readout data on a `DiskTriple T`. -/
structure ReadoutSpec (c : ReadoutSpecCert) where
  wB3 : Fin 3 → Stage2.V 2 ℤ_[7]
  qRef : Stage2.V 2 ℤ_[7]
  hq_ne : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) qRef ≠ 0
  hq7_ne : Stage2.mapV 2 PadicInt.toZMod qRef ≠ 0
  wB3_span : Submodule.span ℚ_[7] (Set.range fun a => Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (wB3 a)) =
    Stage2.homSpace 2 (c.T.divQ7 0 0 0)
  wB3_mod5 : ∀ (a : Fin 3) (i : Fin (Stage2.reducedMonList 2).length),
    PadicInt.toZModPow 5 (finOfVec 2 (wB3 a) i) = ((c.W_B3_5.getD a.1 []).getD i.1 0 : ZMod (7 ^ 5))
  qRef_mod5 : ∀ (i : Fin (Stage2.reducedMonList 2).length),
    PadicInt.toZModPow 5 (finOfVec 2 qRef i) = (c.qRef5.getD i.1 0 : ZMod (7 ^ 5))
  S5_nn : 0 ≤ Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) qRef) hq_ne - c.T.divQ7 0 0 0
  qRef_ord0 : Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) qRef) hq_ne (Stage2.ptPlace (diskParamPt c.T.q0 0)) = 1
  qRef_ord1 : Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) qRef) hq_ne (Stage2.ptPlace (diskParamPt c.T.q1 0)) = 1
  qRef_ord2 : Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) qRef) hq_ne (Stage2.ptPlace (diskParamPt c.T.q2 0)) = 1
  qRef_c0_zero : ∀ Q ∈ ({c.T.q0, c.T.q1, c.T.q2} : Finset Disk11), (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV_PS 2 qRef Q)
  qRef_c1_ne : ∀ Q ∈ ({c.T.q0, c.T.q1, c.T.q2} : Finset Disk11), PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 2 qRef Q)) ≠ 0
  qRef_van0 : ∀ Q ∈ ({c.T.q0, c.T.q1, c.T.q2} : Finset Disk11),
    Stage2.evalV 2 qRef (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0
  qRef_disj_L1 : ∀ hL1 : Stage2.L1_V1 (ZMod 7) ≠ 0,
    Disjoint (Stage2.divHom 1 (Stage2.L1_V1 (ZMod 7)) hL1).support
      (Stage2.divHom 2 (Stage2.mapV 2 PadicInt.toZMod qRef) hq7_ne).support
  e6 : Fin 14 ⊕ Fin 8 ≃ Fin 22
  he6_inl : ∀ i : Fin 14, (e6 (Sum.inl i)).1 = c.piv6_14.getD i.1 0
  he6_inr : ∀ j : Fin 8, (e6 (Sum.inr j)).1 = c.rest6_8.getD j.1 0
  C6_Z7 : Matrix (Fin 8) (Fin 22) ℤ_[7]
  K6_Z7 : Matrix (Fin 8) (Fin 14) ℤ_[7]
  hC6_def : ∀ s t, C6_Z7 s t = match e6.symm t with
    | Sum.inl k => -K6_Z7 s k
    | Sum.inr s' => if s = s' then 1 else 0
  hK6_mod5 : K6_Z7.map (PadicInt.toZModPow 5) = matOfRows (7 ^ 5) 8 14 c.K6_list
  hC6_ker : LinearMap.ker (C6_Z7.map (algebraMap ℤ_[7] ℚ_[7])).mulVecLin =
    (Stage2.principalMulRight 4 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) qRef)).map
      ((finEquivV 6 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr (by decide : (Stage2.reducedMonList 6).length = 22).symm))).toLinearMap

/-- Construct a `ReadoutSpec c` from `c.check = true` plus decidable mod-7 Bézout and simplicity checks. -/
noncomputable def readoutSpec_of_cert (c : ReadoutSpecCert) (hchk : c.check = true)
    (p1 : Stage2.V 4 (ZMod 7)) (p2 : Stage2.V 3 (ZMod 7))
    (hbez : Stage2.mulV 1 4 (Stage2.L1_V1 (ZMod 7)) p1 +
      Stage2.mulV 2 3 (vecOfFin 2 fun i => ((c.qRef5.getD i.1 0 : ℕ) : ZMod 7)) p2 = Stage2.monToV 5 0 0 5)
    (hc1_0 : (Stage2.evalV 2 (Stage2.mapV 2 DualZ7.ofConstHom (vecOfFin 2 fun i => ((c.qRef5.getD i.1 0 : ℕ) : ZMod 7)))
      (modSer5ToDualZ7 (diskX5 c.T.q0)) (modSer5ToDualZ7 (diskY5 c.T.q0)) (modSer5ToDualZ7 (diskZ5 c.T.q0))).c1 ≠ 0)
    (hc1_1 : (Stage2.evalV 2 (Stage2.mapV 2 DualZ7.ofConstHom (vecOfFin 2 fun i => ((c.qRef5.getD i.1 0 : ℕ) : ZMod 7)))
      (modSer5ToDualZ7 (diskX5 c.T.q1)) (modSer5ToDualZ7 (diskY5 c.T.q1)) (modSer5ToDualZ7 (diskZ5 c.T.q1))).c1 ≠ 0)
    (hc1_2 : (Stage2.evalV 2 (Stage2.mapV 2 DualZ7.ofConstHom (vecOfFin 2 fun i => ((c.qRef5.getD i.1 0 : ℕ) : ZMod 7)))
      (modSer5ToDualZ7 (diskX5 c.T.q2)) (modSer5ToDualZ7 (diskY5 c.T.q2)) (modSer5ToDualZ7 (diskZ5 c.T.q2))).c1 ≠ 0) :
    ReadoutSpec c := by
  have hlen2 : (Stage2.reducedMonList 2).length = 6 := by decide
  have hlen4 : (Stage2.reducedMonList 4).length = 14 := by decide
  have hlen6 : (Stage2.reducedMonList 6).length = 22 := by decide
  unfold ReadoutSpecCert.check at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hpart3, hpart6⟩, hqC_len⟩, ⟨⟨⟨hA3_id, hW_ker_chk⟩, hW_id_chk⟩, hQpiv_id⟩⟩
  have hex3 := exists_equiv_of_checkIndexPartition hpart3
  let e3 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := Classical.choose hex3
  have he3_inl : ∀ i : Fin 3, (e3 (Sum.inl i)).1 = c.piv3.getD i.1 0 := (Classical.choose_spec hex3).1
  have he3_inr : ∀ j : Fin 3, (e3 (Sum.inr j)).1 = c.free3.getD j.1 0 := (Classical.choose_spec hex3).2
  have hex6 := exists_equiv_of_checkIndexPartition hpart6
  let e6 : Fin 14 ⊕ Fin 8 ≃ Fin 22 := Classical.choose hex6
  have he6_inl : ∀ i : Fin 14, (e6 (Sum.inl i)).1 = c.piv6_14.getD i.1 0 := (Classical.choose_spec hex6).1
  have he6_inr : ∀ j : Fin 8, (e6 (Sum.inr j)).1 = c.rest6_8.getD j.1 0 := (Classical.choose_spec hex6).2
  let φQ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let qDisk : Fin 3 → Disk11 := ![c.T.q0, c.T.q1, c.T.q2]
  let std2Z7 : Fin 6 → Stage2.V 2 ℤ_[7] := fun j => vecOfFin 2 (Pi.single (j.cast hlen2.symm) 1)
  let M_B3 : Matrix (Fin 3) (Fin 6) ℤ_[7] := Matrix.of fun i j =>
    let p := diskParam (qDisk i) 0
    Stage2.evalV 2 (std2Z7 j) p.1 p.2.1 p.2.2
  have hM3_eval : ∀ (i : Fin 3) (j : Fin 6),
      φ5 (M_B3 i j) = (((evalStd2Row5 (diskPt0Mod5 (qDisk i))).getD j.1 0 : ℕ) : ZMod (7 ^ 5)) := by
    intro i j
    rcases diskPt0Mod5_spec (qDisk i) with ⟨hx, hy, hz⟩
    have hev : ∀ (m : Stage2.ReducedMon 2),
        Stage2.evalV 2 (std2Z7 j) (diskParam (qDisk i) 0).1 (diskParam (qDisk i) 0).2.1 (diskParam (qDisk i) 0).2.2 =
        let t := ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm)).1
        (diskParam (qDisk i) 0).1 ^ t.1 * (diskParam (qDisk i) 0).2.1 ^ t.2.1 * (diskParam (qDisk i) 0).2.2 ^ t.2.2 := by
      intro _; simp only [Stage2.evalV, std2Z7, vecOfFin, Pi.single_apply]
      have : ∀ m : Stage2.ReducedMon 2,
          (if Stage2.reducedMonEquivFin 2 m = j.cast hlen2.symm then (1 : ℤ_[7]) else 0) *
            (diskParam (qDisk i) 0).1 ^ m.1.1 * (diskParam (qDisk i) 0).2.1 ^ m.1.2.1 *
            (diskParam (qDisk i) 0).2.2 ^ m.1.2.2 =
          if m = (Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm) then
            (diskParam (qDisk i) 0).1 ^ m.1.1 * (diskParam (qDisk i) 0).2.1 ^ m.1.2.1 *
            (diskParam (qDisk i) 0).2.2 ^ m.1.2.2 else 0 := fun m => by
        by_cases hm : Stage2.reducedMonEquivFin 2 m = j.cast hlen2.symm
        · have hm' : m = (Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm) :=
            (Stage2.reducedMonEquivFin 2).injective (by simp [hm])
          simp [hm']
        · have hm' : m ≠ (Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm) := fun h =>
            hm (by rw [h]; simp)
          simp [hm, hm']
      simp_rw [this]; simp
    have hval := hev ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm))
    change φ5 (Stage2.evalV 2 (std2Z7 j) _ _ _) = _
    rw [hval, map_mul, map_mul, map_pow, map_pow, map_pow, hx, hy, hz]
    rw [reducedMon2_val j]
    fin_cases j <;> (
      simp only [evalStd2Row5, List.getD_eq_getElem?_getD]
      dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [M5_eq_pow, natCast_natMod_zmod]
      push_cast; ring)
  -- Apply `span_ker_lift_mod5` to `M_B3`!
  let eV2 : Stage2.V 2 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 6 → ℚ_[7]) :=
    (finEquivV 2 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen2.symm))
  have hMB3_apply : ∀ (u : Fin 6 → ℚ_[7]) (i : Fin 3),
      (M_B3.map φQ *ᵥ u) i =
        Stage2.evalV 2 (eV2.symm u) (diskParam (qDisk i) 0).1 (diskParam (qDisk i) 0).2.1 (diskParam (qDisk i) 0).2.2 := by
    intro u i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_B3, Matrix.of_apply, Stage2.evalV,
      std2Z7, vecOfFin, Pi.single_apply, map_sum, map_mul, map_pow]
    have hsum : ∀ j : Fin 6,
        (∑ m : Stage2.ReducedMon 2,
          φQ (if Stage2.reducedMonEquivFin 2 m = j.cast hlen2.symm then 1 else 0) *
            φQ (diskParam (qDisk i) 0).1 ^ m.1.1 * φQ (diskParam (qDisk i) 0).2.1 ^ m.1.2.1 *
            φQ (diskParam (qDisk i) 0).2.2 ^ m.1.2.2) * u j =
        u j * φQ (diskParam (qDisk i) 0).1 ^ ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm)).1.1 *
          φQ (diskParam (qDisk i) 0).2.1 ^ ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm)).1.2.1 *
          φQ (diskParam (qDisk i) 0).2.2 ^ ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm)).1.2.2 := fun j => by
      have hkr : ∀ m : Stage2.ReducedMon 2,
          φQ (if Stage2.reducedMonEquivFin 2 m = j.cast hlen2.symm then 1 else 0) *
            φQ (diskParam (qDisk i) 0).1 ^ m.1.1 * φQ (diskParam (qDisk i) 0).2.1 ^ m.1.2.1 *
            φQ (diskParam (qDisk i) 0).2.2 ^ m.1.2.2 =
          if m = (Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm) then
            φQ (diskParam (qDisk i) 0).1 ^ m.1.1 * φQ (diskParam (qDisk i) 0).2.1 ^ m.1.2.1 *
            φQ (diskParam (qDisk i) 0).2.2 ^ m.1.2.2 else 0 := fun m => by
        by_cases hm : Stage2.reducedMonEquivFin 2 m = j.cast hlen2.symm
        · have hm' : m = (Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm) :=
            (Stage2.reducedMonEquivFin 2).injective (by simp [hm])
          simp [hm']
        · have hm' : m ≠ (Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm) := fun h =>
            hm (by rw [h]; simp)
          simp [hm, hm']
      simp_rw [hkr]; simp; ring
    simp_rw [hsum]
    refine Fintype.sum_equiv ((finCongr hlen2.symm).trans (Stage2.reducedMonEquivFin 2).symm) _ _ fun j => ?_
    change _ = eV2.symm u ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm)) * _ * _ * _
    have hu_eq : eV2.symm u ((Stage2.reducedMonEquivFin 2).symm (j.cast hlen2.symm)) = u j := by
      simp [eV2, finEquivV, vecOfFin]
    rw [hu_eq]; rfl
  have hker_MB3 : LinearMap.ker (M_B3.map φQ).mulVecLin =
      (Stage2.homSpace 2 (c.T.divQ7 0 0 0)).map eV2.toLinearMap := by
    ext u
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hu0
      refine ⟨eV2.symm u, ?_, eV2.apply_symm_apply u⟩
      intro hne v
      have hvan : ∀ i : Fin 3, 1 ≤ Stage2.divHom 2 (eV2.symm u) hne (Stage2.ptPlace (diskParamPt (qDisk i) 0)) := fun i => by
        have hpos : 0 < Stage2.divHom 2 (eV2.symm u) hne (Stage2.ptPlace (diskParamPt (qDisk i) 0)) := by
          rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff, ← hMB3_apply u i]
          exact congrFun hu0 i
        omega
      have h01_pl : Stage2.ptPlace (diskParamPt c.T.q0 0) ≠ Stage2.ptPlace (diskParamPt c.T.q1 0) :=
        fun h => c.T.h01 (ptPlace_diskParamPt_inj h).1
      have h02_pl : Stage2.ptPlace (diskParamPt c.T.q0 0) ≠ Stage2.ptPlace (diskParamPt c.T.q2 0) :=
        fun h => c.T.h02 (ptPlace_diskParamPt_inj h).1
      have h12_pl : Stage2.ptPlace (diskParamPt c.T.q1 0) ≠ Stage2.ptPlace (diskParamPt c.T.q2 0) :=
        fun h => c.T.h12 (ptPlace_diskParamPt_inj h).1
      by_cases hv0 : v = Stage2.ptPlace (diskParamPt c.T.q0 0)
      · subst hv0; simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne h01_pl, Finsupp.single_eq_of_ne h02_pl, add_zero]; exact hvan 0
      · by_cases hv1 : v = Stage2.ptPlace (diskParamPt c.T.q1 0)
        · subst hv1; simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (Ne.symm h01_pl), Finsupp.single_eq_of_ne h12_pl, zero_add, add_zero]; exact hvan 1
        · by_cases hv2 : v = Stage2.ptPlace (diskParamPt c.T.q2 0)
          · subst hv2; simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (Ne.symm h02_pl), Finsupp.single_eq_of_ne (Ne.symm h12_pl), zero_add]; exact hvan 2
          · simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_eq_of_ne hv0,
              Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2, add_zero]
            exact Stage2.divHom_nonneg 2 _ _ _
    · rintro ⟨v, hv, rfl⟩
      ext i
      change (M_B3.map φQ *ᵥ eV2 v) i = 0
      rw [hMB3_apply (eV2 v) i, eV2.symm_apply_apply]
      by_cases hv0 : v = 0
      · rw [hv0, Stage2.evalV_zero]
      · refine (Stage2.divHom_ptPlace_pos_iff 2 v hv0 _ _ _ (diskParam_coe_ne (qDisk i) 0)
          (diskParam_coe_qfPoly (qDisk i) 0)).mp ?_
        have hle := hv hv0 (Stage2.ptPlace (diskParamPt (qDisk i) 0))
        have h1 : 1 ≤ c.T.divQ7 0 0 0 (Stage2.ptPlace (diskParamPt (qDisk i) 0)) := by
          match i with
          | ⟨0, _⟩ =>
            change 1 ≤ c.T.divQ7 0 0 0 (Stage2.ptPlace (diskParamPt c.T.q0 0))
            simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
          | ⟨1, _⟩ =>
            change 1 ≤ c.T.divQ7 0 0 0 (Stage2.ptPlace (diskParamPt c.T.q1 0))
            simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
          | ⟨2, _⟩ =>
            change 1 ≤ c.T.divQ7 0 0 0 (Stage2.ptPlace (diskParamPt c.T.q2 0))
            simp only [DiskTriple.divQ7, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
        change 0 < Stage2.divHom 2 v hv0 (Stage2.ptPlace (diskParamPt (qDisk i) 0)); omega
  have hA3_eq : (M_B3.submatrix id (e3 ∘ Sum.inl)).map φ7 =
      matOfRows 7 3 3 ((List.range 3).map fun i => (List.range 3).map fun j =>
        Nat.mod (((([diskPt0Mod5 c.T.q0, diskPt0Mod5 c.T.q1, diskPt0Mod5 c.T.q2].map evalStd2Row5).getD i []).getD
          (c.piv3.getD j 0) 0)) 7) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply, matOfRows,
      Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
      List.getElem?_range j.2, Option.map_some, Option.getD_some, natCast_natMod_zmod]
    rw [← cast57_toZModPow5, hM3_eval i (e3 (Sum.inl j)), map_natCast, he3_inl j]
    fin_cases i <;> rfl
  have hA3_unit : IsUnit (M_B3.submatrix id (e3 ∘ Sum.inl)).det :=
    isUnit_det_of_mod7_inv _ (matOfRows 7 3 3 c.inv3_7)
      (by rw [hA3_eq]; exact checkMatMulId_sound _ _ hA3_id)
  have hdim_MB3 : 3 ≤ Module.finrank ℚ_[7] (LinearMap.ker (M_B3.map φQ).mulVecLin) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (M_B3.map φQ).mulVecLin
    have hdom : Module.finrank ℚ_[7] (Fin 6 → ℚ_[7]) = 6 := by simp
    have hrg : Module.finrank ℚ_[7] (LinearMap.range (M_B3.map φQ).mulVecLin) ≤ 3 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  let W_cert : Fin 3 → (Fin 6 → ZMod (7 ^ 5)) := fun a j => ((c.W_B3_5.getD a.1 []).getD j.1 0 : ZMod (7 ^ 5))
  have hW_ker5 : ∀ a : Fin 3, M_B3.map φ5 *ᵥ W_cert a = 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hW_ker_chk
    intro a; ext i
    have hchk_ai := hW_ker_chk a.1 a.2 i.1 i.2
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hchk_ai
    rw [Nat.cast_zero, M5_eq_pow, natCast_natMod_zmod, foldl_range_natCast] at hcast
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, hM3_eval, W_cert]
    rw [← hcast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul]; congr 1
    fin_cases i <;> rfl
  have hW_id5 : ∀ a b : Fin 3, W_cert a (e3 (Sum.inr b)) = if a = b then 1 else 0 := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hW_id_chk
    intro a b
    have hab := hW_id_chk a.1 a.2 b.1 b.2
    have hcast := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hab
    rw [M5_eq_pow, natCast_natMod_zmod] at hcast
    simp only [W_cert, he3_inr b]; rw [hcast]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.1 ≠ b.1 := fun h1 => h (Fin.ext h1); simp [h, hne]
  have hexW := span_ker_lift_mod5 M_B3 id e3 hA3_unit hdim_MB3 W_cert hW_ker5 hW_id5
  let w_fin := Classical.choose hexW
  have hw_ker : ∀ a : Fin 3, M_B3 *ᵥ w_fin a = 0 := (Classical.choose_spec hexW).1
  have hw_mod5 : ∀ (a : Fin 3) (j : Fin 6), φ5 (w_fin a j) = W_cert a j := (Classical.choose_spec hexW).2.1
  have hw_span : Submodule.span ℚ_[7] (Set.range fun a t => φQ (w_fin a t)) =
      LinearMap.ker (M_B3.map φQ).mulVecLin := (Classical.choose_spec hexW).2.2
  let wB3 : Fin 3 → Stage2.V 2 ℤ_[7] := fun a => vecOfFin 2 (w_fin a ∘ finCongr hlen2)
  have hwB3_span : Submodule.span ℚ_[7] (Set.range fun a => Stage2.mapV 2 φQ (wB3 a)) =
      Stage2.homSpace 2 (c.T.divQ7 0 0 0) := by
    apply lin_span_image_eq eV2 _ (Fin 3)
    rw [← hker_MB3]
    have heq : (fun a => eV2 (Stage2.mapV 2 φQ (wB3 a))) = fun a t => φQ (w_fin a t) := by
      funext a t; change finOfVec 2 (Stage2.mapV 2 φQ (wB3 a)) (t.cast hlen2.symm) = _
      simp [wB3, Stage2.mapV, finOfVec, vecOfFin]
    rw [heq]; exact hw_span
  have hwB3_mod5 : ∀ (a : Fin 3) (i : Fin (Stage2.reducedMonList 2).length),
      φ5 (finOfVec 2 (wB3 a) i) = ((c.W_B3_5.getD a.1 []).getD i.1 0 : ZMod (7 ^ 5)) := fun a i => by
    have hi := hw_mod5 a (i.cast hlen2)
    simpa only [wB3, finOfVec, vecOfFin, Function.comp_apply, Equiv.apply_symm_apply, finCongr_apply,
      Fin.val_cast, W_cert] using hi
  let qRef : Stage2.V 2 ℤ_[7] := ∑ a : Fin 3, (c.qCoeffs.getD a.1 0 : ℤ_[7]) • wB3 a
  have hqRef_mod5 : ∀ i : Fin (Stage2.reducedMonList 2).length,
      φ5 (finOfVec 2 qRef i) = (c.qRef5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i
    simp only [qRef, finOfVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_natCast]
    have hlin := linCombMod_getD_zmod (M := 7 ^ 5) (n := 6) c.qCoeffs c.W_B3_5 (i.cast hlen2)
    simp only [Fin.val_cast] at hlin
    rw [ReadoutSpecCert.qRef5, M5_eq_pow, hlin]
    refine Fintype.sum_equiv (finCongr hqC_len.symm) _ _ fun a => ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 1
    simpa only [finOfVec] using hwB3_mod5 a i
  have hqRef7_eq : Stage2.mapV 2 φ7 qRef = vecOfFin 2 fun i => ((c.qRef5.getD i.1 0 : ℕ) : ZMod 7) := by
    ext m
    simp only [Stage2.mapV, vecOfFin]
    rw [← cast57_toZModPow5]
    have h := hqRef_mod5 (Stage2.reducedMonEquivFin 2 m)
    simp only [finOfVec, Equiv.symm_apply_apply] at h
    rw [h, map_natCast]
  have hqRef_van : ∀ Q ∈ ({c.T.q0, c.T.q1, c.T.q2} : Finset Disk11),
      Stage2.evalV 2 qRef (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 := by
    intro Q hQ
    have hq_mem : Stage2.mapV 2 φQ qRef ∈ Stage2.homSpace 2 (c.T.divQ7 0 0 0) := by
      rw [← hwB3_span]
      have hqQ : Stage2.mapV 2 φQ qRef = ∑ a : Fin 3, (c.qCoeffs.getD a.1 0 : ℚ_[7]) • Stage2.mapV 2 φQ (wB3 a) := by
        ext m; simp [qRef, Stage2.mapV, Finset.sum_apply, map_sum]
      rw [hqQ]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_zero]
    change φQ (Stage2.evalV 2 qRef _ _ _) = 0
    rw [Stage2.mapV_evalV 2 φQ]
    have hmem_ker : eV2 (Stage2.mapV 2 φQ qRef) ∈ LinearMap.ker (M_B3.map φQ).mulVecLin := by
      rw [hker_MB3]; exact Submodule.mem_map_of_mem hq_mem
    have hmul0 : M_B3.map φQ *ᵥ eV2 (Stage2.mapV 2 φQ qRef) = 0 := hmem_ker
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · have h := congrFun hmul0 0; rwa [hMB3_apply, eV2.symm_apply_apply] at h
    · have h := congrFun hmul0 1; rwa [hMB3_apply, eV2.symm_apply_apply] at h
    · have h := congrFun hmul0 2; rwa [hMB3_apply, eV2.symm_apply_apply] at h
  have hqRef_c0 : ∀ Q ∈ ({c.T.q0, c.T.q1, c.T.q2} : Finset Disk11),
      (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV_PS 2 qRef Q) := by
    intro Q hQ
    have hv := hqRef_van Q hQ
    rw [← evalPS_evalV_PS 2 qRef Q 0, evalPS_seven_mul_zero] at hv
    rw [hv]; exact dvd_zero 7
  have hqRef_c1 : ∀ Q ∈ ({c.T.q0, c.T.q1, c.T.q2} : Finset Disk11),
      PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 2 qRef Q)) ≠ 0 := by
    intro Q hQ
    rw [← toDualZ7_c1, toDualZ7_evalV_PS, hqRef7_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact hc1_0
    · exact hc1_1
    · exact hc1_2
  have hq7_ne : Stage2.mapV 2 φ7 qRef ≠ 0 := fun h0 => by
    have h1 := hqRef_c1 c.T.q0 (by simp)
    rw [← toDualZ7_c1, toDualZ7_evalV_PS, h0, Stage2.mapV_zero, Stage2.evalV_zero] at h1
    exact h1 rfl
  have hq_ne : Stage2.mapV 2 φQ qRef ≠ 0 := fun h0 => hq7_ne (by
    ext m; have hm : ((qRef m : ℤ_[7]) : ℚ_[7]) = 0 := congrFun h0 m
    simp [Stage2.mapV, PadicInt.coe_eq_zero.mp hm])
  have hq_ord0 := divHom_eq_one_of_evalV_PS_c1 2 qRef c.T.q0 hq7_ne hq_ne
    (hqRef_van c.T.q0 (by simp)) (by rw [toDualZ7_c1]; exact hqRef_c1 c.T.q0 (by simp))
  have hq_ord1 := divHom_eq_one_of_evalV_PS_c1 2 qRef c.T.q1 hq7_ne hq_ne
    (hqRef_van c.T.q1 (by simp)) (by rw [toDualZ7_c1]; exact hqRef_c1 c.T.q1 (by simp))
  have hq_ord2 := divHom_eq_one_of_evalV_PS_c1 2 qRef c.T.q2 hq7_ne hq_ne
    (hqRef_van c.T.q2 (by simp)) (by rw [toDualZ7_c1]; exact hqRef_c1 c.T.q2 (by simp))
  have hS5_nn : 0 ≤ Stage2.divHom 2 (Stage2.mapV 2 φQ qRef) hq_ne - c.T.divQ7 0 0 0 := by
    have hq_mem : Stage2.mapV 2 φQ qRef ∈ Stage2.homSpace 2 (c.T.divQ7 0 0 0) := by
      rw [← hwB3_span]
      have hqQ : Stage2.mapV 2 φQ qRef = ∑ a : Fin 3, (c.qCoeffs.getD a.1 0 : ℚ_[7]) • Stage2.mapV 2 φQ (wB3 a) := by
        ext m; simp [qRef, Stage2.mapV, Finset.sum_apply, map_sum]
      rw [hqQ]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact sub_nonneg.mpr (hq_mem hq_ne)
  -- Build annihilator `C6_Z7` of `principalMulRight 4 2 qRef`!
  let std4Z7 : Fin 14 → Stage2.V 4 ℤ_[7] := fun k => vecOfFin 4 (Pi.single (k.cast hlen4.symm) 1)
  let Q_vec : Fin 14 → Stage2.V 6 ℤ_[7] := fun k => Stage2.mulV 4 2 (std4Z7 k) qRef
  let Q_fin : Fin 14 → (Fin 22 → ℤ_[7]) := fun k t => finOfVec 6 (Q_vec k) (t.cast hlen6.symm)
  let Q14_list := (List.range 14).map fun k => mulSpec42.mulMod M5 (stdBasisList 14 k) c.qRef5
  have hQ_mod5 : ∀ (k : Fin 14) (t : Fin 22),
      φ5 (Q_fin k t) = ((Q14_list.getD k.1 []).getD t.1 0 : ZMod (7 ^ 5)) := by
    intro k t
    have hlist_k : Q14_list.getD k.1 [] = mulSpec42.mulMod M5 (stdBasisList 14 k.1) c.qRef5 := by
      simp only [Q14_list, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.2,
        Option.map_some, Option.getD_some]
    rw [hlist_k]
    have h1 : Stage2.mapV 4 φ5 (std4Z7 k) =
        vecOfFin 4 fun i => ((stdBasisList 14 k.1).getD i.1 0 : ZMod (7 ^ 5)) := by
      ext m; simp only [Stage2.mapV, std4Z7, vecOfFin, Pi.single_apply,
        stdBasisList_getD 14 k.1 (Stage2.reducedMonEquivFin 4 m).1 (by rw [← hlen4]; exact (Stage2.reducedMonEquivFin 4 m).2)]
      by_cases hm : Stage2.reducedMonEquivFin 4 m = k.cast hlen4.symm
      · simp [hm]
      · have hm1 : (Stage2.reducedMonEquivFin 4 m).1 ≠ k.1 := fun h => hm (Fin.ext h); simp [hm, hm1]
    have h2 : Stage2.mapV 2 φ5 qRef = vecOfFin 2 fun j => (c.qRef5.getD j.1 0 : ZMod (7 ^ 5)) := by
      ext m; simp only [Stage2.mapV, vecOfFin]
      simpa only [finOfVec, Equiv.symm_apply_apply] using hqRef_mod5 (Stage2.reducedMonEquivFin 2 m)
    change φ5 (finOfVec 6 (Stage2.mulV 4 2 (std4Z7 k) qRef) (t.cast hlen6.symm)) = _
    rw [mapV_mulV_fin 4 2 φ5, M5_eq_pow, h1, h2]
    exact mulSpec42_eq (M := 7 ^ 5) (by decide) _ _ t hlen6
  let Qpiv : Matrix (Fin 14) (Fin 14) ℤ_[7] := Matrix.of fun r k => Q_fin k (e6 (Sum.inl r))
  let Qrest : Matrix (Fin 8) (Fin 14) ℤ_[7] := Matrix.of fun s k => Q_fin k (e6 (Sum.inr s))
  have hQpiv_5_eq : Qpiv.map φ5 = matOfRows (7 ^ 5) 14 14
      ((List.range 14).map fun r => let col := c.piv6_14.getD r 0
        (List.range 14).map fun k => (Q14_list.getD k []).getD col 0) := by
    ext r k
    simp only [Qpiv, Matrix.map_apply, Matrix.of_apply, matOfRows, hQ_mod5, he6_inl r,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
  have hQrest_5_eq : Qrest.map φ5 = matOfRows (7 ^ 5) 8 14
      ((List.range 8).map fun s => let col := c.rest6_8.getD s 0
        (List.range 14).map fun k => (Q14_list.getD k []).getD col 0) := by
    ext s k
    simp only [Qrest, Matrix.map_apply, Matrix.of_apply, matOfRows, hQ_mod5, he6_inr s,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2,
      List.getElem?_range k.2, Option.map_some, Option.getD_some]
  have hQpiv_mul5 : Qpiv.map φ5 * matOfRows (7 ^ 5) 14 14 c.invQ14_5 = 1 := by
    rw [hQpiv_5_eq]; exact checkMatMulId_sound (M := 7 ^ 5) _ c.invQ14_5 hQpiv_id
  have hQinv := isUnit_det_of_mod5_inv Qpiv (matOfRows (7 ^ 5) 14 14 c.invQ14_5) hQpiv_mul5
  let K6_Z7 : Matrix (Fin 8) (Fin 14) ℤ_[7] := Qrest * Qpiv⁻¹
  let C6_Z7 : Matrix (Fin 8) (Fin 22) ℤ_[7] := annihilatorMatRO Q_fin e6
  have hK6_mod5 : K6_Z7.map φ5 = matOfRows (7 ^ 5) 8 14 c.K6_list := by
    have hinv5 : Qpiv⁻¹.map φ5 = matOfRows (7 ^ 5) 14 14 c.invQ14_5 := hQinv.2
    simp only [K6_Z7, Matrix.map_mul, hQrest_5_eq, hinv5, ReadoutSpecCert.K6_list, M5_eq_pow]
    exact (matMulMod_sound (M := 7 ^ 5) _ c.invQ14_5).symm
  let eV6 : Stage2.V 6 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 22 → ℚ_[7]) :=
    (finEquivV 6 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen6.symm))
  have hC6_ker : LinearMap.ker (C6_Z7.map φQ).mulVecLin =
      (Stage2.principalMulRight 4 2 (Stage2.mapV 2 φQ qRef)).map eV6.toLinearMap := by
    rw [annihilatorRO_ker_eq_span Q_fin e6 hQinv.1]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      exact ⟨Stage2.mapV 6 φQ (Q_vec k), ⟨Stage2.mapV 4 φQ (std4Z7 k), by
        change Stage2.mulV 4 2 _ _ = _; rw [← Stage2.mapV_mulV 4 2]⟩, rfl⟩
    · rintro _ ⟨_, ⟨v4, rfl⟩, rfl⟩
      have hv4_exp : v4 = ∑ k : Fin 14, (finOfVec 4 v4 (k.cast hlen4.symm)) • Stage2.mapV 4 φQ (std4Z7 k) := by
        ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, std4Z7,
          vecOfFin, finOfVec, Pi.single_apply]
        have : ∀ k : Fin 14, v4 ((Stage2.reducedMonEquivFin 4).symm (k.cast hlen4.symm)) *
            φQ (if Stage2.reducedMonEquivFin 4 m = k.cast hlen4.symm then 1 else 0) =
            if (Stage2.reducedMonEquivFin 4 m).cast hlen4 = k then
              v4 ((Stage2.reducedMonEquivFin 4).symm (k.cast hlen4.symm)) else 0 := fun k => by
          by_cases h : Stage2.reducedMonEquivFin 4 m = k.cast hlen4.symm
          · simp [h]
          · have h' : (Stage2.reducedMonEquivFin 4 m).cast hlen4 ≠ k := fun h1 => h (Fin.ext (congrArg Fin.val h1))
            simp [h, h']
        simp_rw [this]; simp
      change eV6 (Stage2.mulV 4 2 v4 (Stage2.mapV 2 φQ qRef)) ∈ _
      rw [hv4_exp, map_sum, LinearMap.sum_apply, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hk_eq : eV6 (Stage2.mulV 4 2 (Stage2.mapV 4 φQ (std4Z7 k)) (Stage2.mapV 2 φQ qRef)) =
          fun t : Fin 22 => φQ (Q_fin k t) := by
        ext t; exact (mapV_mulV_fin 4 2 φQ (std4Z7 k) qRef (t.cast hlen6.symm)).symm
      rw [hk_eq]; exact Submodule.subset_span ⟨k, rfl⟩
  exact {
    wB3 := wB3, qRef := qRef, hq_ne := hq_ne, hq7_ne := hq7_ne,
    wB3_span := hwB3_span, wB3_mod5 := hwB3_mod5, qRef_mod5 := hqRef_mod5,
    S5_nn := hS5_nn, qRef_ord0 := hq_ord0, qRef_ord1 := hq_ord1, qRef_ord2 := hq_ord2,
    qRef_c0_zero := hqRef_c0, qRef_c1_ne := hqRef_c1, qRef_van0 := hqRef_van,
    qRef_disj_L1 := fun hL1 => by
      have hbez' : Stage2.mulV 1 4 (Stage2.L1_V1 (ZMod 7)) p1 +
          Stage2.mulV 2 3 (Stage2.mapV 2 φ7 qRef) p2 = Stage2.monToV 5 0 0 5 := by
        rw [hqRef7_eq]; exact hbez
      exact disjoint_L1_qRef_of_bezout hq7_ne hL1 p1 p2 hbez',
    e6 := e6, he6_inl := he6_inl, he6_inr := he6_inr,
    C6_Z7 := C6_Z7, K6_Z7 := K6_Z7,
    hC6_def := fun s t => by
      simp only [C6_Z7, annihilatorMatRO, Matrix.of_apply, K6_Z7, Qrest, Qpiv]
      cases e6.symm t with
      | inl k => rfl
      | inr s' => by_cases h : s = s' <;> simp [h],
    hK6_mod5 := hK6_mod5, hC6_ker := hC6_ker
  }

/-- Certified readout specification data for `B3_A = (P1, P2, P3)`. -/
def readoutSpecCertA : ReadoutSpecCert where
  T := B3_A
  piv3 := [0, 1, 3]
  free3 := [2, 4, 5]
  inv3_7 := [[0, 0, 1], [6, 1, 6], [1, 0, 0]]
  W_B3_5 := [[16806, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [16806, 1, 0, 0, 0, 1]]
  qCoeffs := [0, 1, 2]
  piv6_14 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14]
  rest6_8 := [9, 15, 16, 17, 18, 19, 20, 21]
  invQ14_5 := [
    [8403, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8403, 8403, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8403, 8403, 8403, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2767, 7994, 13528, 6764, 0, 7379, 11478, 15987, 10863, 7379, 11478, 15987, 10863, 15731],
    [12401, 1743, 13938, 6969, 0, 10658, 1640, 11888, 2152, 10658, 1640, 11888, 2152, 11401],
    [1434, 409, 11682, 1639, 0, 9428, 5329, 820, 5944, 9428, 5329, 820, 5944, 1076],
    [16294, 10658, 1230, 615, 0, 9839, 4099, 4509, 11683, 9839, 4099, 4509, 11683, 4868],
    [6663, 103, 820, 410, 0, 6558, 13938, 8609, 3587, 6558, 13938, 8609, 3587, 794],
    [8811, 13321, 5738, 2869, 0, 12298, 13527, 9838, 12503, 12298, 13527, 9838, 12503, 15014],
    [3483, 16601, 6763, 7583, 8403, 3689, 5739, 16397, 13835, 3689, 5739, 16397, 13835, 16269],
    [9324, 11067, 307, 10658, 0, 10863, 9428, 5329, 13425, 2460, 9428, 5329, 13425, 13297],
    [3226, 921, 7378, 7891, 0, 204, 16192, 10248, 11273, 204, 7789, 10248, 11273, 14501],
    [4042, 253, 2048, 1024, 0, 16397, 1229, 13117, 4765, 16397, 1229, 4714, 4765, 7238],
    [4405, 15064, 2869, 9838, 0, 6149, 15167, 4919, 6251, 6149, 15167, 4919, 14655, 9607]
  ]

/-- Certified readout specification data for `B3_B = (V0, V1, V2)`. -/
def readoutSpecCertB : ReadoutSpecCert where
  T := B3_B
  piv3 := [0, 1, 2]
  free3 := [3, 4, 5]
  inv3_7 := [[3, 5, 0], [5, 4, 5], [6, 1, 0]]
  W_B3_5 := [[0, 16804, 0, 1, 0, 0], [0, 4812, 0, 0, 1, 0], [16806, 10378, 2, 0, 0, 1]]
  qCoeffs := [1, 0, 1]
  piv6_14 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  rest6_8 := [14, 15, 16, 17, 18, 19, 20, 21]
  invQ14_5 := [
    [16806, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6432, 16806, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8207, 6432, 16806, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8465, 6314, 3805, 4870, 1084, 5453, 5656, 588, 1274, 5144, 5558, 3010, 2156, 9506],
    [12485, 11847, 4026, 4607, 15705, 9925, 8841, 5509, 6468, 4850, 153, 1204, 2471, 8183],
    [14196, 1893, 2627, 11936, 15723, 11354, 11151, 16219, 15533, 11663, 11249, 13797, 14651, 7301],
    [3717, 14914, 11317, 11272, 4171, 9067, 6543, 8547, 3178, 2892, 83, 10953, 9051, 10969],
    [14910, 11710, 6806, 4870, 8560, 6785, 9103, 152, 13979, 7429, 13197, 15673, 13130, 6972],
    [14386, 572, 13377, 3773, 10290, 1029, 12005, 6793, 5213, 13034, 5831, 4802, 12005, 14201],
    [15572, 2214, 13476, 12230, 14821, 3268, 7079, 3339, 8435, 14209, 5322, 7660, 7441, 7161],
    [12717, 14458, 7002, 9213, 13394, 5772, 14961, 842, 15120, 6537, 4132, 5465, 11202, 8652],
    [16077, 15882, 2184, 15313, 676, 2040, 11428, 15549, 1619, 15917, 12095, 7142, 7621, 3901],
    [15742, 16382, 4675, 13204, 8982, 14007, 10042, 1705, 16693, 8338, 12334, 224, 2704, 7698],
    [6695, 4388, 16211, 8427, 7619, 5853, 12768, 4505, 5125, 15730, 10823, 10801, 2331, 11230]
  ]

theorem readoutSpecCertA_ok : readoutSpecCertA.check = true := by decide +kernel
theorem readoutSpecCertB_ok : readoutSpecCertB.check = true := by decide +kernel

/-- Verified `ReadoutSpec` on `B3_A = (P1, P2, P3)`. -/
noncomputable def readoutSpecA : ReadoutSpec readoutSpecCertA :=
  readoutSpec_of_cert readoutSpecCertA readoutSpecCertA_ok
    (vecOfFin 4 fun i => (([1, 6, 1, 3, 6, 6, 3, 2, 0, 0, 0, 6, 0, 4].getD i.1 0 : ℕ) : ZMod 7))
    (vecOfFin 3 fun i => (([4, 4, 0, 1, 0, 0, 0, 0, 0, 0].getD i.1 0 : ℕ) : ZMod 7))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Verified `ReadoutSpec` on `B3_B = (V0, V1, V2)`. -/
noncomputable def readoutSpecB : ReadoutSpec readoutSpecCertB :=
  readoutSpec_of_cert readoutSpecCertB readoutSpecCertB_ok
    (vecOfFin 4 fun i => (([4, 5, 2, 1, 0, 3, 4, 5, 4, 3, 4, 3, 4, 6].getD i.1 0 : ℕ) : ZMod 7))
    (vecOfFin 3 fun i => (([4, 6, 0, 1, 0, 0, 4, 0, 0, 0].getD i.1 0 : ℕ) : ZMod 7))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


end BdmtvSplitCartan13.Stage4
