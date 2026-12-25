import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.SubstDefs

/-!
Main chain, block (A): the explicit fields of `Data.Good` for `G.data`, from `G.Ok W`.

Each `Cfg.good_X` has the type of the field `X` of `Data.Good` with `D` replaced by `G.data`.
Helper names carry the lead tag `sp`.
-/

namespace SurfaceCore

open Polynomial

namespace Cfg

noncomputable section

variable (G : Cfg) {W : ℕ → Prop}

/-! ## Basic facts on the data -/

theorem spM_pos (h : G.Ok W) : 0 < G.M := by
  unfold M
  have := h.e2_pos
  exact Nat.mul_pos h.cst_pos (by omega)

theorem spMQ_ne (h : G.Ok W) : (G.M : ℚ) ≠ 0 := by
  exact_mod_cast (G.spM_pos h).ne'

theorem spS_monic (h : G.Ok W) : G.S.Monic := h.F_monic.pow _

theorem spfZ_natDegree (i : Fin G.n) : (G.fZ i).natDegree = 2 := by
  unfold fZ
  rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]

theorem spfZ_monic (i : Fin G.n) : (G.fZ i).Monic := by
  unfold fZ
  have h2 : ((X - C (G.cs i)) ^ 2 : Polynomial ℤ).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C]
  refine ((monic_X_sub_C _).pow 2).sub_of_left (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree (pow_ne_zero 2 (X_sub_C_ne_zero _)), h2]
  exact WithBot.coe_lt_coe.mpr (by norm_num)

theorem spF2_monic : G.F2.Monic :=
  monic_prod_of_monic _ _ (fun i _ => G.spfZ_monic i)

theorem spH_monic (h : G.Ok W) : G.H.Monic :=
  (h.F_monic.pow _).mul G.spF2_monic

theorem spF2_dvd (h : G.Ok W) : G.F2 ∣ G.F := by
  rw [h.F_eq, F2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => (G.τ i).sq = true)]
  exact dvd_mul_right _ _

theorem spF_natDegree (h : G.Ok W) : G.F.natDegree = 2 * G.n := by
  rw [h.F_eq, natDegree_prod_of_monic _ _ (fun i _ => G.spfZ_monic i)]
  simp only [spfZ_natDegree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem spF_deg (h : G.Ok W) : 0 < G.F.natDegree := by
  rw [G.spF_natDegree h]
  have := h.n_pos
  omega

theorem spfZ_eval (h : G.Ok W) (i : Fin G.n) (t : ℤ) : (G.fZ i).eval t ≠ 0 := by
  have h1 := h.F_root t
  rw [h.F_eq, eval_prod] at h1
  exact Finset.prod_ne_zero_iff.mp h1 i (Finset.mem_univ _)

theorem spF2_eval (h : G.Ok W) (t : ℤ) : G.F2.eval t ≠ 0 := by
  unfold F2
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => G.spfZ_eval h i t)

theorem spS_eval (h : G.Ok W) (t : ℤ) : G.S.eval t ≠ 0 := by
  unfold S
  rw [eval_pow]
  exact pow_ne_zero _ (h.F_root t)

theorem spSH_eval (h : G.Ok W) (t : ℤ) : (G.S * G.H).eval t ≠ 0 := by
  unfold H
  rw [eval_mul, eval_mul, eval_pow]
  exact mul_ne_zero (G.spS_eval h t) (mul_ne_zero (pow_ne_zero _ (h.F_root t)) (G.spF2_eval h t))

theorem spS_natDegree (h : G.Ok W) : G.S.natDegree = G.m * G.F.natDegree := by
  unfold S
  rw [h.F_monic.natDegree_pow]

theorem spF2_natDegree_le (h : G.Ok W) : G.F2.natDegree ≤ G.F.natDegree :=
  natDegree_le_of_dvd (G.spF2_dvd h) h.F_monic.ne_zero

/-- `deg K > 5 deg S` (from the gap chain). -/
theorem spK_gt (h : G.Ok W) : 5 * G.S.natDegree < G.K.natDegree := by
  have h1 : (G.γ + G.S).natDegree = G.S.natDegree :=
    natDegree_add_eq_right_of_natDegree_lt h.γ_lt
  have ha := h.gap_a
  have hb := h.gap_b
  have hc := h.gap_c
  have hK := h.gap_K
  unfold sdeg at ha hb hc hK
  omega

/-- `toQ` preserves the degree. -/
theorem spnat_toQ (p : Polynomial ℤ) : (toQ p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) p

/-- Clearing the scale. -/
theorem spscale (h : G.Ok W) (p : Polynomial ℤ) :
    (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ p) = toQ p := by
  rw [← mul_assoc, ← C_eq_natCast, ← C_mul, mul_one_div_cancel (G.spMQ_ne h), C_1, one_mul]

theorem spMzQ : toQ G.Mz = (G.M : Polynomial ℚ) := by
  unfold Mz toQ
  rw [Polynomial.map_C, ← C_eq_natCast]
  simp

/-! ## Simple fields -/

theorem good_q_ne (h : G.Ok W) : G.data.q ≠ 0 := by
  change (G.M : ℚ) ^ 2 ≠ 0
  exact pow_ne_zero _ (G.spMQ_ne h)

theorem good_cX_ne (h : G.Ok W) : ∀ t : ℤ, G.data.cX.eval t ≠ 0 := by
  intro t
  change (G.S * G.F ^ G.k).eval t ≠ 0
  rw [eval_mul, eval_pow]
  exact mul_ne_zero (G.spS_eval h t) (pow_ne_zero _ (h.F_root t))

theorem good_cY_ne (h : G.Ok W) : ∀ t : ℤ, G.data.cY.eval t ≠ 0 := by
  intro t
  change (G.S * G.F ^ (G.k + 1)).eval t ≠ 0
  rw [eval_mul, eval_pow]
  exact mul_ne_zero (G.spS_eval h t) (pow_ne_zero _ (h.F_root t))

theorem good_wz_ne (h : G.Ok W) : ∀ t : ℤ, G.data.wz.eval (t : ℚ) ≠ 0 := by
  intro t
  change (C (1 / (G.M : ℚ)) * toQ G.wtz).eval (t : ℚ) ≠ 0
  rw [eval_mul, eval_C, eval_intCast_map]
  refine mul_ne_zero (one_div_ne_zero (G.spMQ_ne h)) ?_
  have := G.spSH_eval h t
  rw [eq_intCast]
  exact_mod_cast this

theorem good_α_pos (h : G.Ok W) : ∀ t : ℤ, 0 < G.data.α.eval t := fun t => (h.pos t).1

theorem good_β_pos (h : G.Ok W) : ∀ t : ℤ, 0 < G.data.β.eval t := fun t => (h.pos t).2.1

theorem good_γ_pos (h : G.Ok W) : ∀ t : ℤ, 0 < G.data.γ.eval t := fun t => (h.pos t).2.2.1

theorem good_S_pos (h : G.Ok W) : ∀ t : ℤ, 0 < G.data.S.eval t := fun t => (h.pos t).2.2.2

theorem good_growth (h : G.Ok W) : ∀ t : ℤ, 6 + |G.data.a.eval t| + |G.data.b.eval t|
    + |G.data.c.eval t|
    + 2 * (G.data.α.eval t + G.data.β.eval t + G.data.γ.eval t + G.data.S.eval t)
      < G.data.K.eval t := h.growth

theorem good_K_monic (h : G.Ok W) : G.data.K.Monic := h.K_monic

theorem good_α_monic (h : G.Ok W) : G.data.α.Monic := h.α_monic

theorem good_β_monic (h : G.Ok W) : G.data.β.Monic := h.β_monic

theorem good_γS_monic (h : G.Ok W) : (G.data.γ + G.data.S).Monic := h.γS_monic

theorem good_S_monic (h : G.Ok W) : G.data.S.Monic := G.spS_monic h

theorem good_F_monic (h : G.Ok W) : G.data.F.Monic := h.F_monic

theorem good_F_deg (h : G.Ok W) : 0 < G.data.F.natDegree := G.spF_deg h

theorem good_F_root (h : G.Ok W) : ∀ t : ℤ, G.data.F.eval t ≠ 0 := h.F_root

theorem good_gap_a (h : G.Ok W) : 2 * G.data.sdeg < G.data.a.natDegree := h.gap_a

theorem good_gap_b (h : G.Ok W) : G.data.sdeg + G.data.a.natDegree < G.data.b.natDegree :=
  h.gap_b

theorem good_gap_c (h : G.Ok W) : G.data.sdeg + G.data.b.natDegree < G.data.c.natDegree :=
  h.gap_c

theorem good_gap_K (h : G.Ok W) : G.data.sdeg + G.data.c.natDegree < G.data.K.natDegree :=
  h.gap_K

theorem good_α_lt (h : G.Ok W) : G.data.α.natDegree < G.data.S.natDegree := h.α_lt

theorem good_β_lt (h : G.Ok W) : G.data.β.natDegree < G.data.S.natDegree := h.β_lt

theorem good_γ_lt (h : G.Ok W) : G.data.γ.natDegree < G.data.S.natDegree := h.γ_lt

theorem good_cX_lt (h : G.Ok W) : G.data.cX.natDegree < G.data.K.natDegree := by
  change (G.S * G.F ^ G.k).natDegree < G.K.natDegree
  rw [(G.spS_monic h).natDegree_mul (h.F_monic.pow _), h.F_monic.natDegree_pow]
  have h1 := G.spK_gt h
  have h2 := G.spS_natDegree h
  have h3 : G.k * G.F.natDegree ≤ 4 * (G.m * G.F.natDegree) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold k m; omega)
  omega

theorem good_cY_lt (h : G.Ok W) : G.data.cY.natDegree < G.data.K.natDegree := by
  change (G.S * G.F ^ (G.k + 1)).natDegree < G.K.natDegree
  rw [(G.spS_monic h).natDegree_mul (h.F_monic.pow _), h.F_monic.natDegree_pow]
  have h1 := G.spK_gt h
  have h2 := G.spS_natDegree h
  have h3 : (G.k + 1) * G.F.natDegree ≤ 4 * (G.m * G.F.natDegree) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold k m; omega)
  omega

theorem good_cX_lc (h : G.Ok W) : 0 < G.data.cX.leadingCoeff := by
  change 0 < (G.S * G.F ^ G.k).leadingCoeff
  rw [((G.spS_monic h).mul (h.F_monic.pow _)).leadingCoeff]
  norm_num

theorem good_cY_lc (h : G.Ok W) : 0 < G.data.cY.leadingCoeff := by
  change 0 < (G.S * G.F ^ (G.k + 1)).leadingCoeff
  rw [((G.spS_monic h).mul (h.F_monic.pow _)).leadingCoeff]
  norm_num

theorem good_wz_lc (h : G.Ok W) : 0 < G.data.wz.leadingCoeff := by
  change 0 < (C (1 / (G.M : ℚ)) * toQ (G.S * G.H)).leadingCoeff
  rw [leadingCoeff_mul, leadingCoeff_C, (((G.spS_monic h).mul (G.spH_monic h)).map _).leadingCoeff,
    mul_one]
  have := G.spM_pos h
  positivity

theorem good_wz_lt (h : G.Ok W) : G.data.wz.natDegree < G.data.K.natDegree := by
  change (C (1 / (G.M : ℚ)) * toQ (G.S * G.H)).natDegree < G.K.natDegree
  rw [natDegree_C_mul (one_div_ne_zero (G.spMQ_ne h)), spnat_toQ,
    (G.spS_monic h).natDegree_mul (G.spH_monic h)]
  unfold H
  rw [(h.F_monic.pow _).natDegree_mul G.spF2_monic, h.F_monic.natDegree_pow]
  have h1 := G.spK_gt h
  have h2 := G.spS_natDegree h
  have h4 := G.spF2_natDegree_le h
  have h3 : (2 * G.k + 1) * G.F.natDegree ≤ 4 * (G.m * G.F.natDegree) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold k m; omega)
  have h5 : (2 * G.k + 1) * G.F.natDegree = 2 * G.k * G.F.natDegree + G.F.natDegree := by ring
  omega

theorem good_cong_K (h : G.Ok W) : G.data.S ^ 2 ∣ G.data.K - 1 := h.cong_K

theorem good_cong_a (h : G.Ok W) :
    G.data.S ^ 2 ∣ G.data.a - (2 * G.data.α - G.data.β * G.data.γ) := h.cong_a

theorem good_cong_b (h : G.Ok W) :
    G.data.S ^ 2 ∣ G.data.b - (2 * G.data.β - G.data.α * G.data.γ) := h.cong_b

theorem good_cong_c (h : G.Ok W) :
    G.data.S ^ 2 ∣ G.data.c - (2 * G.data.γ - G.data.α * G.data.β) := h.cong_c

/-- `cong_fwd` with the explicit constant `G.M`. -/
theorem good_cong_fwd_M (h : G.Ok W) : G.data.S ∣ G.data.cX ∧ G.data.S ∣ G.data.cY ∧
    0 < G.M ∧
    (∃ h : Polynomial ℤ, (G.M : Polynomial ℚ) * (G.data.w0 - Data.toQ (G.data.γ + G.data.S))
      = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (G.M : Polynomial ℚ) * G.data.we = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (G.M : Polynomial ℚ) * G.data.wx = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (G.M : Polynomial ℚ) * G.data.wy = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (G.M : Polynomial ℚ) * G.data.wz = Data.toQ (G.data.S * h)) := by
  refine ⟨dvd_mul_right _ _, dvd_mul_right _ _, G.spM_pos h, ⟨G.g0 - G.Mz, ?_⟩, ⟨G.ge, ?_⟩,
    ⟨G.F ^ G.k * G.gx, ?_⟩, ⟨G.F ^ (G.k + 1) * G.gy, ?_⟩, ⟨G.H, ?_⟩⟩
  · change (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ G.wt0 - toQ (G.γ + G.S))
      = toQ (G.S * (G.g0 - G.Mz))
    rw [mul_sub, G.spscale h, ← G.spMzQ, ← Polynomial.map_mul, ← Polynomial.map_sub]
    congr 1
    unfold wt0
    ring
  · change (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ G.wte) = toQ (G.S * G.ge)
    rw [G.spscale h]
    rfl
  · change (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ G.wtx) = toQ (G.S * (G.F ^ G.k * G.gx))
    rw [G.spscale h, wtx, mul_assoc]
  · change (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ G.wty)
      = toQ (G.S * (G.F ^ (G.k + 1) * G.gy))
    rw [G.spscale h, wty, mul_assoc]
  · change (G.M : Polynomial ℚ) * (C (1 / (G.M : ℚ)) * toQ G.wtz) = toQ (G.S * G.H)
    rw [G.spscale h]
    rfl

theorem good_cong_fwd (h : G.Ok W) : G.data.S ∣ G.data.cX ∧ G.data.S ∣ G.data.cY ∧
    ∃ M : ℕ, 0 < M ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * (G.data.w0 - Data.toQ (G.data.γ + G.data.S))
      = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * G.data.we = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * G.data.wx = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * G.data.wy = Data.toQ (G.data.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * G.data.wz = Data.toQ (G.data.S * h)) := by
  obtain ⟨h1, h2, h3, h4⟩ := G.good_cong_fwd_M h
  exact ⟨h1, h2, G.M, h3, h4⟩

/-! ## `P_eq` -/

theorem good_P_eq (h : G.Ok W) :
    MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.data.P =
    MvPolynomial.C (Polynomial.C G.data.q) *
      (cub (MvPolynomial.C (Data.toQ G.data.K)) (MvPolynomial.C (Data.toQ G.data.a))
          (MvPolynomial.C (Data.toQ G.data.b))
          (MvPolynomial.C (Data.toQ G.data.c)) G.data.fwdPoly
        - MvPolynomial.C (Data.toQ G.data.κ)) := by
  have hM := G.spMQ_ne h
  have hinv : (MvPolynomial.C (C (G.M : ℚ)) : MvPolynomial (Fin 4) (Polynomial ℚ))
      * MvPolynomial.C (C (1 / (G.M : ℚ))) = 1 := by
    rw [← map_mul, ← C_mul, mul_one_div_cancel hM, C_1, map_one]
  have hU : MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.Ub
      = G.data.fwdPoly 0 := by
    simp [Ub, Data.fwdPoly, data]
  have hV : MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.Vb
      = G.data.fwdPoly 1 := by
    simp [Vb, Data.fwdPoly, data]
  have hW' : MvPolynomial.C (C (1 / (G.M : ℚ)))
      * MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.Wb
      = G.data.fwdPoly 2 := by
    simp only [Wb, Data.fwdPoly, data, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hW : MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.Wb
      = MvPolynomial.C (C (G.M : ℚ)) * G.data.fwdPoly 2 := by
    rw [← hW', ← mul_assoc, hinv, one_mul]
  have hq : (MvPolynomial.C (C G.data.q) : MvPolynomial (Fin 4) (Polynomial ℚ))
      = MvPolynomial.C (C (G.M : ℚ)) ^ 2 := by
    change MvPolynomial.C (C ((G.M : ℚ) ^ 2)) = _
    rw [C_pow, map_pow]
  have hMz : (Polynomial.mapRingHom (Int.castRingHom ℚ)) G.Mz = C (G.M : ℚ) := by
    rw [Polynomial.coe_mapRingHom]
    exact G.spMzQ.trans (C_eq_natCast _).symm
  have hK : G.data.K = G.K := rfl
  have ha : G.data.a = G.a := rfl
  have hb : G.data.b = G.b := rfl
  have hc : G.data.c = G.c := rfl
  have hk : G.data.κ = G.κ := rfl
  change MvPolynomial.map _ G.Pd = _
  rw [hq, hK, ha, hb, hc, hk]
  simp only [Pd, map_add, map_sub, map_mul, map_pow, MvPolynomial.map_C, hU, hV, hW, hMz, cub,
    Polynomial.coe_mapRingHom, Data.toQ]
  ring

/-! ## `deg3` -/

/-- Linear parts of the forward map. -/
def spUl : MvPolynomial (Fin 4) (Polynomial ℤ) := MvPolynomial.C G.cX * MvPolynomial.X 1
def spVl : MvPolynomial (Fin 4) (Polynomial ℤ) := MvPolynomial.C G.cY * MvPolynomial.X 2
def spWl : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.wte * MvPolynomial.X 0 + MvPolynomial.C G.wtx * MvPolynomial.X 1
    + MvPolynomial.C G.wty * MvPolynomial.X 2 + MvPolynomial.C G.wtz * MvPolynomial.X 3

/-- The cubic part of `Pd` (up to sign). -/
def spCub : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.Mz * MvPolynomial.C G.K * G.spUl * G.spVl * G.spWl

/-- The part of `Pd` of degree at most two. -/
def spR : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.Mz ^ 2 * (G.Ub ^ 2 + G.Vb ^ 2) + G.Wb ^ 2
    - MvPolynomial.C G.Mz * MvPolynomial.C G.K
      * (MvPolynomial.C G.α * MvPolynomial.C G.β * G.Wb + MvPolynomial.C G.α * G.spVl * G.Wb
        + G.spUl * MvPolynomial.C G.β * G.Wb + G.spUl * G.spVl * MvPolynomial.C G.wt0)
    - MvPolynomial.C G.Mz ^ 2 * MvPolynomial.C G.a * G.Ub
    - MvPolynomial.C G.Mz ^ 2 * MvPolynomial.C G.b * G.Vb
    - MvPolynomial.C G.Mz * MvPolynomial.C G.c * G.Wb
    - MvPolynomial.C G.Mz ^ 2 * MvPolynomial.C G.κ

theorem spPd_split : G.Pd = G.spR - G.spCub := by
  simp only [Pd, spR, spCub, Ub, Vb, Wb, spUl, spVl, spWl]
  ring

section td

variable {p q : MvPolynomial (Fin 4) (Polynomial ℤ)}

theorem sptd_add {n : ℕ} (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

theorem sptd_sub {n : ℕ} (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    (p - q).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

theorem sptd_mul {a b n : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) (hn : a + b ≤ n) :
    (p * q).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_mul p q).trans (by omega)

theorem sptd_C (c : Polynomial ℤ) (n : ℕ) :
    (MvPolynomial.C c : MvPolynomial (Fin 4) (Polynomial ℤ)).totalDegree ≤ n := by
  rw [MvPolynomial.totalDegree_C]
  exact Nat.zero_le _

theorem sptd_Cpow (c : Polynomial ℤ) (j n : ℕ) :
    ((MvPolynomial.C c : MvPolynomial (Fin 4) (Polynomial ℤ)) ^ j).totalDegree ≤ n := by
  rw [← map_pow]
  exact sptd_C _ _

theorem sptd_CX (c : Polynomial ℤ) (i : Fin 4) :
    (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℤ)).totalDegree ≤ 1 :=
  sptd_mul (a := 0) (b := 1) (sptd_C _ _) (MvPolynomial.totalDegree_X _).le (by norm_num)

theorem sptd_sq {a : ℕ} (hp : p.totalDegree ≤ a) : (p ^ 2).totalDegree ≤ 2 * a :=
  (MvPolynomial.totalDegree_pow p 2).trans (Nat.mul_le_mul_left 2 hp)

end td

theorem sptd_Ub : G.Ub.totalDegree ≤ 1 := sptd_add (sptd_C _ _) (sptd_CX _ _)

theorem sptd_Vb : G.Vb.totalDegree ≤ 1 := sptd_add (sptd_C _ _) (sptd_CX _ _)

theorem sptd_Wb : G.Wb.totalDegree ≤ 1 :=
  sptd_add (sptd_add (sptd_add (sptd_add (sptd_C _ _) (sptd_CX _ _)) (sptd_CX _ _))
    (sptd_CX _ _)) (sptd_CX _ _)

theorem sptd_R : G.spR.totalDegree ≤ 2 := by
  have hU := G.sptd_Ub
  have hV := G.sptd_Vb
  have hW := G.sptd_Wb
  have hUl : G.spUl.totalDegree ≤ 1 := sptd_CX _ _
  have hVl : G.spVl.totalDegree ≤ 1 := sptd_CX _ _
  have hMK : (MvPolynomial.C G.Mz * MvPolynomial.C G.K
      : MvPolynomial (Fin 4) (Polynomial ℤ)).totalDegree ≤ 0 :=
    sptd_mul (a := 0) (b := 0) (sptd_C _ _) (sptd_C _ _) le_rfl
  unfold spR
  refine sptd_sub (sptd_sub (sptd_sub (sptd_sub (sptd_sub ?_ ?_) ?_) ?_) ?_)
    (sptd_mul (a := 0) (b := 0) (sptd_Cpow _ _ _) (sptd_C _ _) (by norm_num))
  · refine sptd_add (sptd_mul (a := 0) (b := 2) (sptd_Cpow _ _ _)
      (sptd_add (sptd_sq hU) (sptd_sq hV)) le_rfl) (sptd_sq hW)
  · refine sptd_mul (a := 0) (b := 2) hMK ?_ le_rfl
    refine sptd_add (sptd_add (sptd_add ?_ ?_) ?_) ?_
    · exact sptd_mul (a := 0) (b := 1)
        (sptd_mul (a := 0) (b := 0) (sptd_C _ _) (sptd_C _ _) le_rfl) hW (by norm_num)
    · exact sptd_mul (a := 1) (b := 1)
        (sptd_mul (a := 0) (b := 1) (sptd_C _ _) hVl le_rfl) hW le_rfl
    · exact sptd_mul (a := 1) (b := 1)
        (sptd_mul (a := 1) (b := 0) hUl (sptd_C _ _) le_rfl) hW le_rfl
    · exact sptd_mul (a := 2) (b := 0)
        (sptd_mul (a := 1) (b := 1) hUl hVl le_rfl) (sptd_C _ _) le_rfl
  · exact sptd_mul (a := 0) (b := 1)
      (sptd_mul (a := 0) (b := 0) (sptd_Cpow _ _ _) (sptd_C _ _) le_rfl) hU (by norm_num)
  · exact sptd_mul (a := 0) (b := 1)
      (sptd_mul (a := 0) (b := 0) (sptd_Cpow _ _ _) (sptd_C _ _) le_rfl) hV (by norm_num)
  · exact sptd_mul (a := 0) (b := 1)
      (sptd_mul (a := 0) (b := 0) (sptd_C _ _) (sptd_C _ _) le_rfl) hW (by norm_num)

theorem spCub_hom : G.spCub.IsHomogeneous 3 := by
  have h1 : ∀ (c : Polynomial ℤ) (i : Fin 4),
      (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 4) (Polynomial ℤ)).IsHomogeneous 1 :=
    by
    intro c i
    have := (MvPolynomial.isHomogeneous_C (Fin 4) c).mul (MvPolynomial.isHomogeneous_X (Polynomial ℤ) i)
    rwa [zero_add] at this
  have hW : G.spWl.IsHomogeneous 1 :=
    (((h1 _ _).add (h1 _ _)).add (h1 _ _)).add (h1 _ _)
  have := ((((MvPolynomial.isHomogeneous_C (Fin 4) G.Mz).mul
    (MvPolynomial.isHomogeneous_C (Fin 4) G.K)).mul (h1 G.cX 1)).mul (h1 G.cY 2)).mul hW
  exact this

theorem spCub_ne (h : G.Ok W) : G.spCub ≠ 0 := by
  have hMz : G.Mz ≠ 0 := by
    unfold Mz
    exact C_ne_zero.mpr (by exact_mod_cast (G.spM_pos h).ne')
  have hcX : G.cX ≠ 0 := ((G.spS_monic h).mul (h.F_monic.pow _)).ne_zero
  have hcY : G.cY ≠ 0 := ((G.spS_monic h).mul (h.F_monic.pow _)).ne_zero
  have hwz : G.wtz ≠ 0 := ((G.spS_monic h).mul (G.spH_monic h)).ne_zero
  have key : ∀ l : Polynomial ℤ, G.wtx + G.wty + l * G.wtz ≠ 0 → G.spCub ≠ 0 := by
    intro l hl h0
    have he : MvPolynomial.eval ![0, 1, 1, l] G.spCub
        = G.Mz * G.K * G.cX * G.cY * (G.wtx + G.wty + l * G.wtz) := by
      have e0 : (![0, 1, 1, l] : Fin 4 → Polynomial ℤ) 0 = 0 := rfl
      have e1 : (![0, 1, 1, l] : Fin 4 → Polynomial ℤ) 1 = 1 := rfl
      have e2 : (![0, 1, 1, l] : Fin 4 → Polynomial ℤ) 2 = 1 := rfl
      have e3 : (![0, 1, 1, l] : Fin 4 → Polynomial ℤ) 3 = l := rfl
      simp only [spCub, spUl, spVl, spWl, map_mul, map_add, MvPolynomial.eval_C,
        MvPolynomial.eval_X, e0, e1, e2, e3]
      ring
    rw [h0, map_zero] at he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hMz h.K_monic.ne_zero) hcX) hcY) hl
      he.symm
  by_cases hs : G.wtx + G.wty = 0
  · exact key 1 (by rw [hs, zero_add, one_mul]; exact hwz)
  · exact key 0 (by rw [zero_mul, add_zero]; exact hs)

theorem good_deg3 (h : G.Ok W) : G.data.P.totalDegree = 3 := by
  change G.Pd.totalDegree = 3
  have h3 : G.spCub.totalDegree = 3 := G.spCub_hom.totalDegree (G.spCub_ne h)
  have hR := G.sptd_R
  have hlt : G.spR.totalDegree < (-G.spCub).totalDegree := by
    rw [MvPolynomial.totalDegree_neg, h3]
    omega
  rw [G.spPd_split, sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt,
    MvPolynomial.totalDegree_neg, h3]

end

end Cfg

end SurfaceCore
