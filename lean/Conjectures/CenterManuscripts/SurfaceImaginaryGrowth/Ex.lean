import Mathlib
import Conjectures.CenterManuscripts.SurfaceGrowthGap.SolWords
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.SoundC

/-! (O1) at the level of the parameter T: an exact reduced word gives integer polynomials
xp yp zp in T such that, at EVERY complex T, the orbit identities hold and the point is a zero
of the sheared polynomial. Degree facts: 2 <= deg zp, lc zp > 0, deg xp, deg yp <= deg zp,
length <= C3 + deg zp. -/

namespace SurfaceImaginaryGrowth

open Polynomial SurfaceCore SurfaceDigitLength SIO Filter

lemma poly_eq_of_ev (p q : ℤ[X]) (T0 : ℤ) (h : ∀ T : ℤ, T0 ≤ T → p.eval T = q.eval T) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (fun T (hT : T ∈ Set.Ici T0) => h T hT) (Set.Ici_infinite T0)

lemma tendsto_poly_int (p : ℤ[X]) (hd : 0 < p.natDegree) (hl : 0 < p.leadingCoeff) :
    Tendsto (fun T : ℤ => ((p.eval T : ℤ) : ℝ)) atTop atTop := by
  set pR := p.map (Int.castRingHom ℝ) with hpR
  have hdeg : pR.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) p
  have hlc : pR.leadingCoeff = (p.leadingCoeff : ℝ) := by
    rw [hpR, leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
  have h1 : Tendsto (fun x : ℝ => pR.eval x) atTop atTop := by
    apply Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
    · rw [degree_eq_natDegree]
      · exact_mod_cast (hdeg ▸ hd)
      · intro h0; rw [h0, natDegree_zero] at hdeg; omega
    · rw [hlc]; exact_mod_cast hl.le
  have h2 := h1.comp tendsto_intCast_atTop_atTop
  refine h2.congr (fun T => ?_)
  simp [hpR, eval_map, Function.comp]

lemma deg_le_of_bound (p q : ℤ[X]) (T0 : ℤ)
    (h : ∀ T : ℤ, T0 ≤ T → 0 ≤ p.eval T ∧ p.eval T ≤ q.eval T) : p.natDegree ≤ q.natDegree := by
  by_contra hlt
  push Not at hlt
  have hp0 : p ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hlt; omega
  have hpd : 0 < p.natDegree := by omega
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.2 hp0) with hneg | hpos
  · have hd : (-p).natDegree = p.natDegree := natDegree_neg p
    have hl : 0 < (-p).leadingCoeff := by rw [leadingCoeff_neg]; omega
    have ht := tendsto_poly_int (-p) (hd ▸ hpd) hl
    obtain ⟨T, hT1, hT2⟩ := ((ht.eventually_gt_atTop 0).and (eventually_ge_atTop T0)).exists
    have := (h T hT2).1
    simp only [eval_neg, Int.cast_neg] at hT1
    have : (0 : ℝ) ≤ ((p.eval T : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  · have hd : (p - q).natDegree = p.natDegree := natDegree_sub_eq_left_of_natDegree_lt hlt
    have hl : 0 < (p - q).leadingCoeff := by
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)]; exact hpos
    have ht := tendsto_poly_int (p - q) (hd ▸ hpd) hl
    obtain ⟨T, hT1, hT2⟩ := ((ht.eventually_gt_atTop 0).and (eventually_ge_atTop T0)).exists
    have := (h T hT2).2
    simp only [eval_sub, Int.cast_sub] at hT1
    have : ((p.eval T : ℤ) : ℝ) ≤ ((q.eval T : ℤ) : ℝ) := by exact_mod_cast this
    linarith

variable {D : Data}

lemma orbAt_eval (w : List (Fin 3)) (T : ℤ) (i : Fin 3) : orbAt D w T i = (D.orb w i).eval T := by
  have h := act_map (Polynomial.evalRingHom T) D.K D.a D.b D.c w D.seed
  have h2 := congrFun h i
  simp only [coe_evalRingHom] at h2
  rw [Data.orb, h2]
  rfl

/-- The polynomial form of the numerator of the third coordinate. -/
noncomputable def wpoly (X : Aux D) (e : ℕ) (xp yp zp : ℤ[X]) : ℤ[X] :=
  X.W0 + X.We * (e : ℤ[X]) + X.Wx * xp + X.Wy * yp
    + X.Wz * (zp - Polynomial.X ^ X.d * (1 + (e : ℤ[X]) + xp + yp))

lemma wpoly_eval (X : Aux D) (e : ℕ) (xp yp zp : ℤ[X]) (T : ℤ) :
    (wpoly X e xp yp zp).eval T = wnum X T e (xp.eval T) (yp.eval T) (zp.eval T) := by
  simp [wpoly, wnum]

lemma wpoly_ev (X : Aux D) (e : ℕ) (xp yp zp : ℤ[X]) (T : ℂ) :
    ev (wpoly X e xp yp zp) T = wnumC X T e (ev xp T) (ev yp T) (ev zp T) := by
  simp [wpoly, wnumC, ev]

/-- The exact family of a reduced exact word, with all the facts used later. -/
theorem exact_fam {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) {e : ℕ} {w : List (Fin 3)}
    (hred : Reduced w) (hex : D.Exact e w) :
    ∃ xp yp zp : ℤ[X],
      (∀ T : ℂ, ev D.α T + ev D.cX T * ev xp T = ev (D.orb w 0) T ∧
        ev D.β T + ev D.cY T * ev yp T = ev (D.orb w 1) T ∧
        wnumC X T e (ev xp T) (ev yp T) (ev zp T) = (X.M : ℂ) * ev (D.orb w 2) T ∧
        evPC (pdOf X).P T e (ev xp T) (ev yp T) (ev zp T) = 0) ∧
      2 ≤ zp.natDegree ∧ 0 < zp.leadingCoeff ∧ w.length ≤ X.C3 + zp.natDegree ∧
      xp.natDegree ≤ zp.natDegree ∧ yp.natDegree ≤ zp.natDegree := by
  have hE : Extra D := ⟨hD.cX_lc, hD.cY_lc, hD.wz_lc, hD.wz_lt⟩
  obtain ⟨T1, hT1⟩ := ev_big hD hE X
  set T0 : ℕ := max 2 T1.toNat with hT0
  have hBig : ∀ T : ℤ, (T0 : ℤ) ≤ T → Big D X T := by
    intro T hT
    apply hT1
    have : (T1.toNat : ℤ) ≤ T := le_trans (by exact_mod_cast le_max_right 2 T1.toNat) hT
    exact le_trans (Int.self_le_toNat T1) this
  have hT02 : 2 ≤ T0 := le_max_left _ _
  obtain ⟨xp, yp, zp, hall, hdeg2, hlc, hlen⟩ := SurfaceGrowthGap.exact_poly_props hD X hBig hT02 hred hex
  -- polynomial identities
  have i0 : D.α + D.cX * xp = D.orb w 0 := by
    apply poly_eq_of_ev _ _ T0
    intro T hT
    rw [eval_add, eval_mul, (hall T hT).2.1, orbAt_eval]
  have i1 : D.β + D.cY * yp = D.orb w 1 := by
    apply poly_eq_of_ev _ _ T0
    intro T hT
    rw [eval_add, eval_mul, (hall T hT).2.2.1, orbAt_eval]
  have i2 : wpoly X e xp yp zp = Polynomial.C (X.M : ℤ) * D.orb w 2 := by
    apply poly_eq_of_ev _ _ T0
    intro T hT
    rw [wpoly_eval, (hall T hT).2.2.2, eval_mul, eval_C, orbAt_eval]
  refine ⟨xp, yp, zp, fun T => ?_, hdeg2, hlc, hlen, ?_, ?_⟩
  · have e0 : ev D.α T + ev D.cX T * ev xp T = ev (D.orb w 0) T := by
      rw [← ev_mul, ← ev_add, i0]
    have e1 : ev D.β T + ev D.cY T * ev yp T = ev (D.orb w 1) T := by
      rw [← ev_mul, ← ev_add, i1]
    have e2 : wnumC X T e (ev xp T) (ev yp T) (ev zp T) = (X.M : ℂ) * ev (D.orb w 2) T := by
      rw [← wpoly_ev, i2, ev_mul, ev_C]; push_cast; ring
    refine ⟨e0, e1, e2, ?_⟩
    rw [evPC_pd, e0, e1, e2, Gp_cub]
    have horb := orbC (D := D) w T
    have h3 : (![ev (D.orb w 0) T, ev (D.orb w 1) T, ev (D.orb w 2) T] : Fin 3 → ℂ) =
        fun i => ev (D.orb w i) T := by
      funext i; fin_cases i <;> rfl
    rw [h3, horb, cub_act, ← kappaC, sub_self, mul_zero]
  · apply deg_le_of_bound xp zp T0
    intro T hT
    obtain ⟨h1, h2, h3, h4⟩ := hall T hT
    obtain ⟨⟨hx0, -, -, hxz, -⟩, -⟩ := SurfaceGrowthGap.sol_bounds hD X (hBig T hT) e w hred _ _ _ h2 h3 h4
    exact ⟨hx0, hxz⟩
  · apply deg_le_of_bound yp zp T0
    intro T hT
    obtain ⟨h1, h2, h3, h4⟩ := hall T hT
    obtain ⟨⟨-, hy0, -, -, hyz, -⟩, -⟩ := SurfaceGrowthGap.sol_bounds hD X (hBig T hT) e w hred _ _ _ h2 h3 h4
    exact ⟨hy0, hyz⟩

end SurfaceImaginaryGrowth
