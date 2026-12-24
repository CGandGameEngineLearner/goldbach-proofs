import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation.EquationAndInverse
import Conjectures.CenterManuscripts.ModelBirationalGenus
import Conjectures.CenterManuscripts.NodeJacobianSpecialization
import Conjectures.CenterManuscripts.PlaneCommonDenominator

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionEquation

open MvPolynomial

private lemma clear_denom_nat (p : MvPolynomial (Fin 2) ℚ) :
    ∃ (q : MvPolynomial (Fin 2) ℤ) (d : ℕ), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) q = C (d : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.num, a.den, a.den_ne_zero, ?_⟩
    have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have ha : (a.num : ℚ) = a * (a.den : ℚ) := (div_eq_iff hd).mp a.num_div_den
    rw [map_C, ← map_mul, mul_comm (a.den : ℚ) a]
    exact congrArg C ha
  | add p r hp hr =>
    obtain ⟨q, d, hd, hq⟩ := hp
    obtain ⟨s, e, he, hs⟩ := hr
    refine ⟨C (e : ℤ) * q + C (d : ℤ) * s, d * e, mul_ne_zero hd he, ?_⟩
    have castC (k : ℕ) :
        MvPolynomial.map (Int.castRingHom ℚ) (C (k : ℤ) : MvPolynomial (Fin 2) ℤ) = C (k : ℚ) := by
      simp
    simp only [map_add, map_mul, castC, hq, hs, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨q, d, hd, hq⟩ := hp
    refine ⟨q * X i, d, hd, ?_⟩
    rw [map_mul, hq, map_X, mul_assoc]

private lemma clear_denom_triple (p0 p1 p2 : MvPolynomial (Fin 2) ℚ) :
    ∃ (d : ℕ) (q0 q1 q2 : MvPolynomial (Fin 2) ℤ), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) q0 = C (d : ℚ) * p0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) q1 = C (d : ℚ) * p1 ∧
      MvPolynomial.map (Int.castRingHom ℚ) q2 = C (d : ℚ) * p2 := by
  obtain ⟨a0, d0, hd0, h0⟩ := clear_denom_nat p0
  obtain ⟨a1, d1, hd1, h1⟩ := clear_denom_nat p1
  obtain ⟨a2, d2, hd2, h2⟩ := clear_denom_nat p2
  refine ⟨d0 * d1 * d2,
    C ((d1 * d2 : ℕ) : ℤ) * a0,
    C ((d0 * d2 : ℕ) : ℤ) * a1,
    C ((d0 * d1 : ℕ) : ℤ) * a2,
    mul_ne_zero (mul_ne_zero hd0 hd1) hd2, ?_, ?_, ?_⟩
  · simp only [map_mul, map_C, h0, Nat.cast_mul, Int.coe_castRingHom, Int.cast_natCast]; ring
  · simp only [map_mul, map_C, h1, Nat.cast_mul, Int.coe_castRingHom, Int.cast_natCast]; ring
  · simp only [map_mul, map_C, h2, Nat.cast_mul, Int.coe_castRingHom, Int.cast_natCast]; ring

private lemma aeval_int_eq_rat (q : MvPolynomial (Fin 2) ℤ) (u : KQ × KQ) :
    aeval ![u.1, u.2] q = aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom ℚ) q) := by
  change aeval ![u.1, u.2] q = aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℤ ℚ) q)
  rw [aeval_map_algebraMap]

private lemma aeval_rat_eq_K (p : MvPolynomial (Fin 2) ℚ) (u : KQ × KQ) :
    aeval ![u.1, u.2] p = aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ KQ) p) := by
  rw [aeval_map_algebraMap]

theorem specialize_main (cd : CurveData)
    (hl_one : Conjectures.CenterManuscripts.ModelPaddedExistenceCore.one cd.l) :
    ∃ (g : MvPolynomial (Fin 2) cd.R) (b : cd.R),
      let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g))
      ((MvPolynomial.map (algebraMap cd.R cd.F) g).totalDegree = cd.n ∧
       ∀ (x : Fin cd.m → ℚ) (u : cd.V),
         let y := ∑ i : Fin cd.n, (algebraMap ℚ KQ (x (Fin.castAdd cd.n i))) * cd.sec i u
         let z := ∑ i : Fin cd.n, (algebraMap ℚ KQ (x (Fin.natAdd cd.n i))) * cd.sec i u
         MvPolynomial.aeval ![y, z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) ∧
      b ≠ 0 ∧
      ∀ x : Fin cd.m → ℚ, MvPolynomial.eval x b ≠ 0 →
        ∃ w p q,
          Conjectures.CenterManuscripts.ModelPaddedExistenceCore.one w ∧
          (mpoly w).totalDegree = (mpoly cd.l).totalDegree ∧
          Conjectures.CenterManuscripts.ModelPaddedExistenceCore.iso cd.l w p q ∧
          (∃ a : ℚ, a ≠ 0 ∧ MvPolynomial.map (MvPolynomial.eval x) g =
            MvPolynomial.C a * MvPolynomial.map (Int.castRingHom ℚ) (mpoly w)) ∧
          ∀ u : ℚ × ℚ, Conjectures.CenterManuscripts.ModelPaddedExistenceCore.bad w u →
            ∀ f ∈ T, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0 := by
  classical
  let D : CurveData.IntegralModelData cd := Classical.choice cd.exists_integral_model_data
  obtain ⟨bIrred, hbIrred_ne, hbIrred⟩ := open_abs_irred cd.n_pos D.g D.hg_deg D.hg_irrL
  let b : cd.R := bIrred * D.c1 * D.c2 * D.c3 * D.c4 * D.c5 * D.c6 * D.bStar
  have hb_ne : b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hbIrred_ne D.hc1) D.hc2) D.hc3) D.hc4) D.hc5) D.hc6) D.hbStar
  refine ⟨D.g, b, ⟨D.hg_deg, D.hvanish⟩, hb_ne, ?_⟩
  intro x hbx
  have hbx_irred : MvPolynomial.eval x bIrred ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_c1 : MvPolynomial.eval x D.c1 ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_c2 : MvPolynomial.eval x D.c2 ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_c3 : MvPolynomial.eval x D.c3 ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_c4 : MvPolynomial.eval x D.c4 ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_c5 : MvPolynomial.eval x D.c5 ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_c6 : MvPolynomial.eval x D.c6 ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  have hbx_star : MvPolynomial.eval x D.bStar ≠ 0 := by
    intro h0; apply hbx; simp [b, map_mul, h0]
  let gxQ : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (MvPolynomial.eval x) D.g
  obtain ⟨hgxQ_deg, hgxK_irr⟩ := hbIrred x hbx_irred
  obtain ⟨wZ, mw, hmw_ne, hmw_eq⟩ := Conjectures.CenterManuscripts.PlaneCommonDenominator gxQ
  let w : AList := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.toList wZ
  have hw_poly : mpoly w = wZ := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList wZ
  have hgx_scale : gxQ = C mw⁻¹ * MvPolynomial.map (Int.castRingHom ℚ) (mpoly w) := by
    rw [hw_poly, hmw_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hmw_ne, map_one, one_mul]
  have hw_deg : (mpoly w).totalDegree = (mpoly cd.l).totalDegree := by
    have h1 : (MvPolynomial.map (Int.castRingHom ℚ) (mpoly w)).totalDegree = (mpoly w).totalDegree := by
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      simp only [totalDegree, support_map_of_injective _ hinj]
    rw [← h1, hw_poly, hmw_eq, totalDegree_mul_of_isDomain (C_ne_zero.mpr hmw_ne) (by
      intro h0
      change gxQ.totalDegree = cd.n at hgxQ_deg
      rw [h0, totalDegree_zero] at hgxQ_deg
      have := cd.n_pos
      omega), totalDegree_C, zero_add]
    exact hgxQ_deg
  have hw_absq : Conjectures.CenterManuscripts.ModelPaddedExistenceCore.absq w := by
    change Irreducible (MvPolynomial.map (Int.castRingHom KQ) (mpoly w))
    have hmap : MvPolynomial.map (Int.castRingHom KQ) (mpoly w) =
        C (algebraMap ℚ KQ mw) * MvPolynomial.map (algebraMap ℚ KQ) gxQ := by
      have h1 := congrArg (MvPolynomial.map (algebraMap ℚ KQ)) hmw_eq
      rw [MvPolynomial.map_map, map_mul, map_C] at h1
      have hsub : (algebraMap ℚ KQ).comp (Int.castRingHom ℚ) = Int.castRingHom KQ :=
        Subsingleton.elim _ _
      rw [hw_poly, ← hsub]
      exact h1
    rw [hmap]
    have hmwK : algebraMap ℚ KQ mw ≠ 0 := fun h0 =>
      hmw_ne ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hmwK).map C)).mpr hgxK_irr
  -- Specialize chart polynomials
  let evx := MvPolynomial.eval x
  let p0Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map evx cd.DR
  let p1Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map evx cd.Ynum
  let p2Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map evx cd.Znum
  let q0Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map evx D.Q
  let q1Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map evx D.N1
  let q2Q : MvPolynomial (Fin 2) ℚ := MvPolynomial.map evx D.N2
  have hfR_evx : MvPolynomial.map evx cd.fR = MvPolynomial.map (Int.castRingHom ℚ) (mpoly cd.l) := by
    simp only [CurveData.fR, MvPolynomial.map_map]
    rw [show evx.comp (Int.castRingHom cd.R) = Int.castRingHom ℚ from Subsingleton.elim _ _]
  have hp0Q_eq : p0Q = MvPolynomial.map (Int.castRingHom ℚ) (mpoly cd.D) := by
    simp only [p0Q, CurveData.DR, MvPolynomial.map_map]
    rw [show evx.comp (Int.castRingHom cd.R) = Int.castRingHom ℚ from Subsingleton.elim _ _]
  obtain ⟨dp, p0Z, p1Z, p2Z, hdp_ne, hp0Z, hp1Z, hp2Z⟩ := clear_denom_triple p0Q p1Q p2Q
  obtain ⟨dq, q0Z, q1Z, q2Z, hdq_ne, hq0Z, hq1Z, hq2Z⟩ := clear_denom_triple q0Q q1Q q2Q
  have hdpK : (dp : KQ) ≠ 0 := by exact_mod_cast hdp_ne
  have hdqK : (dq : KQ) ≠ 0 := by exact_mod_cast hdq_ne
  have hpZ_ev (u : KQ × KQ) :
      aeval ![u.1, u.2] p0Z = (dp : KQ) * aeval ![u.1, u.2] p0Q ∧
      aeval ![u.1, u.2] p1Z = (dp : KQ) * aeval ![u.1, u.2] p1Q ∧
      aeval ![u.1, u.2] p2Z = (dp : KQ) * aeval ![u.1, u.2] p2Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [aeval_int_eq_rat, hp0Z, map_mul, aeval_C]; simp
    · rw [aeval_int_eq_rat, hp1Z, map_mul, aeval_C]; simp
    · rw [aeval_int_eq_rat, hp2Z, map_mul, aeval_C]; simp
  have hqZ_ev (v : KQ × KQ) :
      aeval ![v.1, v.2] q0Z = (dq : KQ) * aeval ![v.1, v.2] q0Q ∧
      aeval ![v.1, v.2] q1Z = (dq : KQ) * aeval ![v.1, v.2] q1Q ∧
      aeval ![v.1, v.2] q2Z = (dq : KQ) * aeval ![v.1, v.2] q2Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [aeval_int_eq_rat, hq0Z, map_mul, aeval_C]; simp
    · rw [aeval_int_eq_rat, hq1Z, map_mul, aeval_C]; simp
    · rw [aeval_int_eq_rat, hq2Z, map_mul, aeval_C]; simp
  have hq0Z_deg : q0Z.totalDegree ≤ D.Nq := by
    have h1 : (MvPolynomial.map (Int.castRingHom ℚ) q0Z).totalDegree = q0Z.totalDegree := by
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      simp only [totalDegree, support_map_of_injective _ hinj]
    rw [← h1, hq0Z]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_map _ D.Q).trans D.hNq_Q)
  have hp0Z_deg : p0Z.totalDegree ≤ D.Np := by
    have h1 : (MvPolynomial.map (Int.castRingHom ℚ) p0Z).totalDegree = p0Z.totalDegree := by
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      simp only [totalDegree, support_map_of_injective _ hinj]
    rw [← h1, hp0Z]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_map _ cd.DR).trans D.hNp_D)
  let hpZ : MvPolynomial (Fin 2) ℤ := pullWith D.Nq q0Z p0Z p1Z p2Z
  let hqZ : MvPolynomial (Fin 2) ℤ := pullWith D.Np p0Z q0Z q1Z q2Z
  let toL := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.toList
  let p : AList × AList × AList := (toL (hpZ * p0Z), toL (hpZ * p1Z), toL (hpZ * p2Z))
  let q : AList × AList × AList := (toL (hqZ * q0Z), toL (hqZ * q1Z), toL (hqZ * q2Z))
  have hp_poly : mpoly p.1 = hpZ * p0Z ∧ mpoly p.2.1 = hpZ * p1Z ∧ mpoly p.2.2 = hpZ * p2Z :=
    ⟨Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList _,
     Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList _,
     Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList _⟩
  have hq_poly : mpoly q.1 = hqZ * q0Z ∧ mpoly q.2.1 = hqZ * q1Z ∧ mpoly q.2.2 = hqZ * q2Z :=
    ⟨Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList _,
     Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList _,
     Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly_toList _⟩
  have hp_act (u : KQ × KQ) (hp1 : evK p.1 u ≠ 0) :
      aeval ![u.1, u.2] hpZ ≠ 0 ∧ aeval ![u.1, u.2] p0Q ≠ 0 ∧
      Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act p u =
        (aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
         aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q) := by
    change aeval ![u.1, u.2] (mpoly p.1) ≠ 0 at hp1
    rw [hp_poly.1, map_mul] at hp1
    have hhp : aeval ![u.1, u.2] hpZ ≠ 0 := left_ne_zero_of_mul hp1
    have hp0Z_ne : aeval ![u.1, u.2] p0Z ≠ 0 := right_ne_zero_of_mul hp1
    have hp0Q_ne : aeval ![u.1, u.2] p0Q ≠ 0 := by
      rw [(hpZ_ev u).1] at hp0Z_ne
      exact right_ne_zero_of_mul hp0Z_ne
    refine ⟨hhp, hp0Q_ne, Prod.ext ?_ ?_⟩
    · change aeval ![u.1, u.2] (mpoly p.2.1) / aeval ![u.1, u.2] (mpoly p.1) = _
      rw [hp_poly.2.1, hp_poly.1, map_mul, map_mul, mul_div_mul_left _ _ hhp,
        (hpZ_ev u).2.1, (hpZ_ev u).1, mul_div_mul_left _ _ hdpK]
    · change aeval ![u.1, u.2] (mpoly p.2.2) / aeval ![u.1, u.2] (mpoly p.1) = _
      rw [hp_poly.2.2, hp_poly.1, map_mul, map_mul, mul_div_mul_left _ _ hhp,
        (hpZ_ev u).2.2, (hpZ_ev u).1, mul_div_mul_left _ _ hdpK]
  have hq_act (v : KQ × KQ) (hq1 : evK q.1 v ≠ 0) :
      aeval ![v.1, v.2] hqZ ≠ 0 ∧ aeval ![v.1, v.2] q0Q ≠ 0 ∧
      Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act q v =
        (aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
         aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q) := by
    change aeval ![v.1, v.2] (mpoly q.1) ≠ 0 at hq1
    rw [hq_poly.1, map_mul] at hq1
    have hhq : aeval ![v.1, v.2] hqZ ≠ 0 := left_ne_zero_of_mul hq1
    have hq0Z_ne : aeval ![v.1, v.2] q0Z ≠ 0 := right_ne_zero_of_mul hq1
    have hq0Q_ne : aeval ![v.1, v.2] q0Q ≠ 0 := by
      rw [(hqZ_ev v).1] at hq0Z_ne
      exact right_ne_zero_of_mul hq0Z_ne
    refine ⟨hhq, hq0Q_ne, Prod.ext ?_ ?_⟩
    · change aeval ![v.1, v.2] (mpoly q.2.1) / aeval ![v.1, v.2] (mpoly q.1) = _
      rw [hq_poly.2.1, hq_poly.1, map_mul, map_mul, mul_div_mul_left _ _ hhq,
        (hqZ_ev v).2.1, (hqZ_ev v).1, mul_div_mul_left _ _ hdqK]
    · change aeval ![v.1, v.2] (mpoly q.2.2) / aeval ![v.1, v.2] (mpoly q.1) = _
      rw [hq_poly.2.2, hq_poly.1, map_mul, map_mul, mul_div_mul_left _ _ hhq,
        (hqZ_ev v).2.2, (hqZ_ev v).1, mul_div_mul_left _ _ hdqK]
  have hhpZ_eval (u : KQ × KQ) (hp0 : aeval ![u.1, u.2] p0Q ≠ 0) :
      aeval ![u.1, u.2] hpZ =
        ((dp : KQ) * aeval ![u.1, u.2] p0Q) ^ D.Nq * (dq : KQ) *
          aeval ![aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
                  aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q] q0Q := by
    have hp0Z_ne : aeval ![u.1, u.2] p0Z ≠ 0 := by
      rw [(hpZ_ev u).1]; exact mul_ne_zero hdpK hp0
    unfold hpZ
    rw [aeval_pullWith D.Nq q0Z p0Z p1Z p2Z hq0Z_deg ![u.1, u.2] hp0Z_ne]
    rw [(hpZ_ev u).1, (hpZ_ev u).2.1, (hpZ_ev u).2.2,
      mul_div_mul_left _ _ hdpK, mul_div_mul_left _ _ hdpK,
      (hqZ_ev (aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
               aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q)).1]
    ring
  have hhqZ_eval (v : KQ × KQ) (hq0 : aeval ![v.1, v.2] q0Q ≠ 0) :
      aeval ![v.1, v.2] hqZ =
        ((dq : KQ) * aeval ![v.1, v.2] q0Q) ^ D.Np * (dp : KQ) *
          aeval ![aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
                  aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q] p0Q := by
    have hq0Z_ne : aeval ![v.1, v.2] q0Z ≠ 0 := by
      rw [(hqZ_ev v).1]; exact mul_ne_zero hdqK hq0
    unfold hqZ
    rw [aeval_pullWith D.Np p0Z q0Z q1Z q2Z hp0Z_deg ![v.1, v.2] hq0Z_ne]
    rw [(hqZ_ev v).1, (hqZ_ev v).2.1, (hqZ_ev v).2.2,
      mul_div_mul_left _ _ hdqK, mul_div_mul_left _ _ hdqK,
      (hpZ_ev (aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
               aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q)).1]
    ring
  have hfwd : ∀ u ∈ Conjectures.CenterManuscripts.ModelPaddedExistenceCore.U cd.l p,
      Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act p u ∈
        Conjectures.CenterManuscripts.ModelPaddedExistenceCore.U w q ∧
      Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act q
        (Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act p u) = u := by
    intro u ⟨hul, hup⟩
    obtain ⟨hhp, hp0Q_ne, hactp⟩ := hp_act u hup
    let v := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act p u
    have hv_eq : v = (aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
                      aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q) := hactp
    have hq0v_ne : aeval ![v.1, v.2] q0Q ≠ 0 := by
      have h1 := hhpZ_eval u hp0Q_ne
      have hv_vec : ![aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
                      aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q] = ![v.1, v.2] := by
        rw [hv_eq]
      rw [hv_vec] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact hhp h1
    have hfl_u : aeval ![u.1, u.2] (MvPolynomial.map evx cd.fR) = 0 := by
      rw [hfR_evx, ← aeval_int_eq_rat]; exact hul
    have hgx_v : aeval ![v.1, v.2] gxQ = 0 := by
      have h1 := congrArg (fun r => aeval ![u.1, u.2] (MvPolynomial.map evx r)) D.hdiv1
      simp only [map_mul, map_C, map_pullWith, aeval_C] at h1
      rw [hfl_u, zero_mul] at h1
      have hc1K : algebraMap ℚ KQ (evx D.c1) ≠ 0 := fun h0 =>
        hbx_c1 ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
      have hpull0 : aeval ![u.1, u.2] (pullWith cd.n gxQ p0Q p1Q p2Q) = 0 :=
        (mul_eq_zero.mp h1).resolve_left hc1K
      rw [aeval_pullWith cd.n gxQ p0Q p1Q p2Q hgxQ_deg.le ![u.1, u.2] hp0Q_ne] at hpull0
      have hv_vec : ![aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
                      aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q] = ![v.1, v.2] := by
        rw [hv_eq]
      rw [hv_vec] at hpull0
      exact (mul_eq_zero.mp hpull0).resolve_left (pow_ne_zero cd.n hp0Q_ne)
    have hw_v : evK w v = 0 := by
      change aeval ![v.1, v.2] (mpoly w) = 0
      rw [aeval_int_eq_rat, hw_poly, hmw_eq, map_mul, hgx_v, mul_zero]
    have hinv1 : aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q = u.1 := by
      have h1 := congrArg (fun r => aeval ![u.1, u.2] (MvPolynomial.map evx r)) D.hdiv2
      simp only [map_mul, map_sub, map_C, map_X, map_pullWith, aeval_C, aeval_X,
        Matrix.cons_val_zero] at h1
      rw [hfl_u, zero_mul] at h1
      have hc2K : algebraMap ℚ KQ (evx D.c2) ≠ 0 := fun h0 =>
        hbx_c2 ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
      have hdiff0 := (mul_eq_zero.mp h1).resolve_left hc2K
      rw [aeval_pullWith D.Nq q1Q p0Q p1Q p2Q ((totalDegree_map _ D.N1).trans D.hNq_N1) ![u.1, u.2] hp0Q_ne,
        aeval_pullWith D.Nq q0Q p0Q p1Q p2Q ((totalDegree_map _ D.Q).trans D.hNq_Q) ![u.1, u.2] hp0Q_ne] at hdiff0
      have hv_vec : ![aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
                      aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q] = ![v.1, v.2] := by
        rw [hv_eq]
      rw [hv_vec] at hdiff0
      have hfac : aeval ![u.1, u.2] p0Q ^ D.Nq * (aeval ![v.1, v.2] q1Q - u.1 * aeval ![v.1, v.2] q0Q) = 0 := by
        linear_combination hdiff0
      have hsub0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero D.Nq hp0Q_ne)
      exact (div_eq_iff hq0v_ne).mpr (sub_eq_zero.mp hsub0)
    have hinv2 : aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q = u.2 := by
      have h1 := congrArg (fun r => aeval ![u.1, u.2] (MvPolynomial.map evx r)) D.hdiv3
      simp only [map_mul, map_sub, map_C, map_X, map_pullWith, aeval_C, aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      rw [hfl_u, zero_mul] at h1
      have hc3K : algebraMap ℚ KQ (evx D.c3) ≠ 0 := fun h0 =>
        hbx_c3 ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
      have hdiff0 := (mul_eq_zero.mp h1).resolve_left hc3K
      rw [aeval_pullWith D.Nq q2Q p0Q p1Q p2Q ((totalDegree_map _ D.N2).trans D.hNq_N2) ![u.1, u.2] hp0Q_ne,
        aeval_pullWith D.Nq q0Q p0Q p1Q p2Q ((totalDegree_map _ D.Q).trans D.hNq_Q) ![u.1, u.2] hp0Q_ne] at hdiff0
      have hv_vec : ![aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q,
                      aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q] = ![v.1, v.2] := by
        rw [hv_eq]
      rw [hv_vec] at hdiff0
      have hfac : aeval ![u.1, u.2] p0Q ^ D.Nq * (aeval ![v.1, v.2] q2Q - u.2 * aeval ![v.1, v.2] q0Q) = 0 := by
        linear_combination hdiff0
      have hsub0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero D.Nq hp0Q_ne)
      exact (div_eq_iff hq0v_ne).mpr (sub_eq_zero.mp hsub0)
    have hq1_v : evK q.1 v ≠ 0 := by
      change aeval ![v.1, v.2] (mpoly q.1) ≠ 0
      rw [hq_poly.1, map_mul, hhqZ_eval v hq0v_ne, hinv1, hinv2, (hqZ_ev v).1]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero D.Np (mul_ne_zero hdqK hq0v_ne)) hdpK) hp0Q_ne)
        (mul_ne_zero hdqK hq0v_ne)
    refine ⟨⟨hw_v, hq1_v⟩, ?_⟩
    rw [(hq_act v hq1_v).2.2, hinv1, hinv2]
  have hbwd : ∀ v ∈ Conjectures.CenterManuscripts.ModelPaddedExistenceCore.U w q,
      Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act q v ∈
        Conjectures.CenterManuscripts.ModelPaddedExistenceCore.U cd.l p ∧
      Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act p
        (Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act q v) = v := by
    intro v ⟨hvw, hvq⟩
    obtain ⟨hhq, hq0Q_ne, hactq⟩ := hq_act v hvq
    let u := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act q v
    have hu_eq : u = (aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
                      aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q) := hactq
    have hp0u_ne : aeval ![u.1, u.2] p0Q ≠ 0 := by
      have h1 := hhqZ_eval v hq0Q_ne
      have hu_vec : ![aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
                      aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q] = ![u.1, u.2] := by
        rw [hu_eq]
      rw [hu_vec] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact hhq h1
    have hgx_v : aeval ![v.1, v.2] gxQ = 0 := by
      rw [hgx_scale, map_mul, ← aeval_int_eq_rat]
      change _ * Conjectures.CenterManuscripts.ModelPaddedExistenceCore.ev w v = 0
      rw [hvw, mul_zero]
    have hl_u : evK cd.l u = 0 := by
      have h1 := congrArg (fun r => aeval ![v.1, v.2] (MvPolynomial.map evx r)) D.hdiv4
      simp only [map_mul, map_C, map_pullWith, aeval_C] at h1
      change _ * aeval ![v.1, v.2] (pullWith D.Np (MvPolynomial.map evx cd.fR) q0Q q1Q q2Q) =
        aeval ![v.1, v.2] gxQ * _ at h1
      rw [hgx_v, zero_mul] at h1
      have hc4K : algebraMap ℚ KQ (evx D.c4) ≠ 0 := fun h0 =>
        hbx_c4 ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
      have hpull0 := (mul_eq_zero.mp h1).resolve_left hc4K
      rw [aeval_pullWith D.Np _ q0Q q1Q q2Q ((totalDegree_map _ cd.fR).trans D.hNp_f) ![v.1, v.2] hq0Q_ne] at hpull0
      have hu_vec : ![aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
                      aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q] = ![u.1, u.2] := by
        rw [hu_eq]
      rw [hu_vec, hfR_evx, ← aeval_int_eq_rat] at hpull0
      exact (mul_eq_zero.mp hpull0).resolve_left (pow_ne_zero D.Np hq0Q_ne)
    have hinv1 : aeval ![u.1, u.2] p1Q / aeval ![u.1, u.2] p0Q = v.1 := by
      have h1 := congrArg (fun r => aeval ![v.1, v.2] (MvPolynomial.map evx r)) D.hdiv5
      simp only [map_mul, map_sub, map_C, map_X, map_pullWith, aeval_C, aeval_X,
        Matrix.cons_val_zero] at h1
      change _ * _ = aeval ![v.1, v.2] gxQ * _ at h1
      rw [hgx_v, zero_mul] at h1
      have hc5K : algebraMap ℚ KQ (evx D.c5) ≠ 0 := fun h0 =>
        hbx_c5 ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
      have hdiff0 := (mul_eq_zero.mp h1).resolve_left hc5K
      rw [aeval_pullWith D.Np p1Q q0Q q1Q q2Q ((totalDegree_map _ cd.Ynum).trans D.hNp_Y) ![v.1, v.2] hq0Q_ne,
        aeval_pullWith D.Np p0Q q0Q q1Q q2Q ((totalDegree_map _ cd.DR).trans D.hNp_D) ![v.1, v.2] hq0Q_ne] at hdiff0
      have hu_vec : ![aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
                      aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q] = ![u.1, u.2] := by
        rw [hu_eq]
      rw [hu_vec] at hdiff0
      have hfac : aeval ![v.1, v.2] q0Q ^ D.Np * (aeval ![u.1, u.2] p1Q - v.1 * aeval ![u.1, u.2] p0Q) = 0 := by
        linear_combination hdiff0
      have hsub0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero D.Np hq0Q_ne)
      exact (div_eq_iff hp0u_ne).mpr (sub_eq_zero.mp hsub0)
    have hinv2 : aeval ![u.1, u.2] p2Q / aeval ![u.1, u.2] p0Q = v.2 := by
      have h1 := congrArg (fun r => aeval ![v.1, v.2] (MvPolynomial.map evx r)) D.hdiv6
      simp only [map_mul, map_sub, map_C, map_X, map_pullWith, aeval_C, aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      change _ * _ = aeval ![v.1, v.2] gxQ * _ at h1
      rw [hgx_v, zero_mul] at h1
      have hc6K : algebraMap ℚ KQ (evx D.c6) ≠ 0 := fun h0 =>
        hbx_c6 ((algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
      have hdiff0 := (mul_eq_zero.mp h1).resolve_left hc6K
      rw [aeval_pullWith D.Np p2Q q0Q q1Q q2Q ((totalDegree_map _ cd.Znum).trans D.hNp_Z) ![v.1, v.2] hq0Q_ne,
        aeval_pullWith D.Np p0Q q0Q q1Q q2Q ((totalDegree_map _ cd.DR).trans D.hNp_D) ![v.1, v.2] hq0Q_ne] at hdiff0
      have hu_vec : ![aeval ![v.1, v.2] q1Q / aeval ![v.1, v.2] q0Q,
                      aeval ![v.1, v.2] q2Q / aeval ![v.1, v.2] q0Q] = ![u.1, u.2] := by
        rw [hu_eq]
      rw [hu_vec] at hdiff0
      have hfac : aeval ![v.1, v.2] q0Q ^ D.Np * (aeval ![u.1, u.2] p2Q - v.2 * aeval ![u.1, u.2] p0Q) = 0 := by
        linear_combination hdiff0
      have hsub0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero D.Np hq0Q_ne)
      exact (div_eq_iff hp0u_ne).mpr (sub_eq_zero.mp hsub0)
    have hp1_u : evK p.1 u ≠ 0 := by
      change aeval ![u.1, u.2] (mpoly p.1) ≠ 0
      rw [hp_poly.1, map_mul, hhpZ_eval u hp0u_ne, hinv1, hinv2, (hpZ_ev u).1]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero D.Nq (mul_ne_zero hdpK hp0u_ne)) hdqK) hq0Q_ne)
        (mul_ne_zero hdpK hp0u_ne)
    refine ⟨⟨hl_u, hp1_u⟩, ?_⟩
    rw [(hp_act u hp1_u).2.2, hinv1, hinv2]
  have huStar_in_U : D.uStar.val ∈ Conjectures.CenterManuscripts.ModelPaddedExistenceCore.U cd.l p := by
    refine ⟨D.uStar.2.1, ?_⟩
    have hp0_star : aeval ![D.uStar.val.1, D.uStar.val.2] p0Q ≠ 0 := by
      rw [hp0Q_eq, ← aeval_int_eq_rat]; exact D.uStar.2.2
    have hq0_star : aeval ![aeval ![D.uStar.val.1, D.uStar.val.2] p1Q / aeval ![D.uStar.val.1, D.uStar.val.2] p0Q,
                            aeval ![D.uStar.val.1, D.uStar.val.2] p2Q / aeval ![D.uStar.val.1, D.uStar.val.2] p0Q] q0Q ≠ 0 := by
      have hne := D.huStar_ne x hbx_star
      rw [← aeval_rat_eq_K, map_pullWith] at hne
      rw [aeval_pullWith D.Nq q0Q p0Q p1Q p2Q ((totalDegree_map _ D.Q).trans D.hNq_Q)
        ![D.uStar.val.1, D.uStar.val.2] hp0_star] at hne
      exact right_ne_zero_of_mul hne
    change aeval ![D.uStar.val.1, D.uStar.val.2] (mpoly p.1) ≠ 0
    rw [hp_poly.1, map_mul, hhpZ_eval D.uStar.val hp0_star, (hpZ_ev D.uStar.val).1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero D.Nq (mul_ne_zero hdpK hp0_star)) hdqK) hq0_star)
      (mul_ne_zero hdpK hp0_star)
  have hiso : Conjectures.CenterManuscripts.ModelPaddedExistenceCore.iso cd.l w p q :=
    ⟨⟨D.uStar.val, huStar_in_U⟩,
     ⟨Conjectures.CenterManuscripts.ModelPaddedExistenceCore.act p D.uStar.val, (hfwd _ huStar_in_U).1⟩,
     hfwd, hbwd⟩
  have hw_one : Conjectures.CenterManuscripts.ModelPaddedExistenceCore.one w :=
    (Conjectures.CenterManuscripts.ModelBirationalGenus cd.l w p q cd.hl_absq hw_absq hiso).mp hl_one
  refine ⟨w, p, q, hw_one, hw_deg, hiso, ⟨mw⁻¹, inv_ne_zero hmw_ne, hgx_scale⟩, ?_⟩
  intro u hu f hf
  have hgx_scale' : MvPolynomial.map (algebraMap ℚ ℚ) (MvPolynomial.map (MvPolynomial.eval x) D.g) =
      C mw⁻¹ * MvPolynomial.map (algebraMap ℤ ℚ) (mpoly w) := by
    simpa [gxQ, MvPolynomial.map_id] using hgx_scale
  rcases Finset.mem_insert.mp hf with rfl | hf_img
  · exact (JacobianScale.zeros (inv_ne_zero hmw_ne) hgx_scale' ![u.1, u.2]).mpr hu.1
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf_img
    have hd := congrArg (MvPolynomial.pderiv i) hgx_scale'
    rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_map] at hd
    exact (JacobianScale.zeros (inv_ne_zero hmw_ne) hd ![u.1, u.2]).mpr (hu.2 i)

end Conjectures.CenterManuscripts.ModelProjectionEquation
