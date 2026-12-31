import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteenParity

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`): Local Intersection Pairing `inter13` & Smooth Representative Theorem

Defines the `q = 13` local intersection pairing `inter13 : Div0 ℚ → Div0 ℚ → ℤ` on smooth-at-13
divisors (with NO smoothness requirement on the right argument!) and proves:
1. `ratPt_redPt13_ne_S13_pt`: mod-169 obstruction showing no `ℚ`-point reduces to `S13_pt = (6:11:1)`.
2. All local intersection axioms for `inter13`: moving-lemma invariance, disjoint-reduction vanishing,
   symmetry (when both arguments are `SmoothAt13`), left & right additivity (right additivity needs
   NO `SmoothAt13` on `E1, E2`), principal divisor laws (`inter13_divFunc_left`, `inter13_divFunc_right`
   with NO `SmoothAt13` on `g`!), and four-rational-point vanishing (`inter13_four_rat_pts_zero`).
3. `exists_smoothAt13_rep`: every class `x : Pic0 ℚ` admits a `SmoothAt13` degree-0 representative
   `D : Div0 ℚ` with `mkPic0 D.1 D.2 = x`, via `exists_eff_deg3_rep` + local `A_6` parity &
   transversal integer cubic moving at `S13_pt`.
-/

namespace BdmtvSplitCartan13.Stage4

open BdmtvSplitCartan13.Stage2
open scoped Classical

/-! ## Section 1: Mod-169 Obstruction for `ℚ`-Points and Smoothness of `H_Z ℚ` -/

/-- No rational point `P : QfPoint ℚ` reduces to the unique mod-13 singular point `S13_pt = (6:11:1)`.
Proof: in primitive integer coordinates `(x, y, z)`, reducing to `(6:11:1)` forces `13 ∤ z`,
`x = 6z + 13a`, `y = 11z + 13b`, and then `qfPoly x y z ≡ 3965 z^4 ≡ 78 z^4 (mod 169)` cannot vanish. -/
theorem ratPt_redPt13_ne_S13_pt (P : QfPoint ℚ) :
    redPt13 (mapPt (Rat.castHom Qbar) P) ≠ S13_pt := by
  induction P using Quotient.inductionOn with
  | h t =>
    let N : ℕ := t.x.den * t.y.den * t.z.den
    have hN_pos : 0 < N := mul_pos (mul_pos t.x.pos t.y.pos) t.z.pos
    have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    let X0 : ℤ := (t.x * (N : ℚ)).num
    let Y0 : ℤ := (t.y * (N : ℚ)).num
    let Z0 : ℤ := (t.z * (N : ℚ)).num
    have hX0 : (X0 : ℚ) = (N : ℚ) * t.x := by
      have h1 : t.x * (N : ℚ) = ((t.x.num * ((t.y.den * t.z.den : ℕ) : ℤ) : ℤ) : ℚ) := by
        dsimp only [N]; push_cast
        have hx : t.x * (t.x.den : ℚ) = (t.x.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num t.x
        linear_combination (t.y.den : ℚ) * (t.z.den : ℚ) * hx
      dsimp only [X0]; rw [h1, Rat.num_intCast, ← h1, mul_comm]
    have hY0 : (Y0 : ℚ) = (N : ℚ) * t.y := by
      have h1 : t.y * (N : ℚ) = ((t.y.num * ((t.x.den * t.z.den : ℕ) : ℤ) : ℤ) : ℚ) := by
        dsimp only [N]; push_cast
        have hy : t.y * (t.y.den : ℚ) = (t.y.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num t.y
        linear_combination (t.x.den : ℚ) * (t.z.den : ℚ) * hy
      dsimp only [Y0]; rw [h1, Rat.num_intCast, ← h1, mul_comm]
    have hZ0 : (Z0 : ℚ) = (N : ℚ) * t.z := by
      have h1 : t.z * (N : ℚ) = ((t.z.num * ((t.x.den * t.y.den : ℕ) : ℤ) : ℤ) : ℚ) := by
        dsimp only [N]; push_cast
        have hz : t.z * (t.z.den : ℚ) = (t.z.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num t.z
        linear_combination (t.x.den : ℚ) * (t.y.den : ℚ) * hz
      dsimp only [Z0]; rw [h1, Rat.num_intCast, ← h1, mul_comm]
    have hne0 : X0 ≠ 0 ∨ Y0 ≠ 0 ∨ Z0 ≠ 0 := by
      rcases t.hne with hx | hy | hz
      · exact Or.inl fun h => mul_ne_zero hNQ hx (by rw [← hX0, h, Int.cast_zero])
      · exact Or.inr (Or.inl fun h => mul_ne_zero hNQ hy (by rw [← hY0, h, Int.cast_zero]))
      · exact Or.inr (Or.inr fun h => mul_ne_zero hNQ hz (by rw [← hZ0, h, Int.cast_zero]))
    let gN : ℕ := Int.gcd X0 (Int.gcd Y0 Z0)
    let g : ℤ := gN
    have hg_pos : 0 < g := by
      dsimp only [g, gN]
      have hne_g : Int.gcd X0 (Int.gcd Y0 Z0) ≠ 0 := by
        intro h0
        have hx0 : X0 = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
        have hyz0 : Int.gcd Y0 Z0 = 0 := by
          have := (Int.gcd_eq_zero_iff.mp h0).2; exact_mod_cast this
        have hy0 := (Int.gcd_eq_zero_iff.mp hyz0).1
        have hz0 := (Int.gcd_eq_zero_iff.mp hyz0).2
        rcases hne0 with h | h | h <;> contradiction
      exact_mod_cast Nat.pos_of_ne_zero hne_g
    have hgX : g ∣ X0 := Int.gcd_dvd_left X0 (Int.gcd Y0 Z0)
    have hgY : g ∣ Y0 := dvd_trans (Int.gcd_dvd_right X0 (Int.gcd Y0 Z0)) (Int.gcd_dvd_left Y0 Z0)
    have hgZ : g ∣ Z0 := dvd_trans (Int.gcd_dvd_right X0 (Int.gcd Y0 Z0)) (Int.gcd_dvd_right Y0 Z0)
    let x : ℤ := X0 / g
    let y : ℤ := Y0 / g
    let z : ℤ := Z0 / g
    have hx_mul : g * x = X0 := Int.mul_ediv_cancel' hgX
    have hy_mul : g * y = Y0 := Int.mul_ediv_cancel' hgY
    have hz_mul : g * z = Z0 := Int.mul_ediv_cancel' hgZ
    have hnot13 : ¬ ((13 : ℤ) ∣ x ∧ (13 : ℤ) ∣ y ∧ (13 : ℤ) ∣ z) := by
      rintro ⟨h13x, h13y, h13z⟩
      have hdX : ((13 * gN : ℕ) : ℤ) ∣ X0 := by
        push_cast; rw [← hx_mul, mul_comm (13 : ℤ) g]; exact mul_dvd_mul_left g h13x
      have hdY : ((13 * gN : ℕ) : ℤ) ∣ Y0 := by
        push_cast; rw [← hy_mul, mul_comm (13 : ℤ) g]; exact mul_dvd_mul_left g h13y
      have hdZ : ((13 * gN : ℕ) : ℤ) ∣ Z0 := by
        push_cast; rw [← hz_mul, mul_comm (13 : ℤ) g]; exact mul_dvd_mul_left g h13z
      have hdYZ : ((13 * gN : ℕ) : ℤ) ∣ (Int.gcd Y0 Z0 : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hdY hdZ)
      have hdg : 13 * gN ∣ gN := Int.dvd_gcd hdX hdYZ
      rcases hdg with ⟨k, hk⟩
      have hgN_pos : 0 < gN := by dsimp only [g] at hg_pos; omega
      have : 13 * k = 1 := mul_left_cancel₀ (ne_of_gt hgN_pos) (by linarith)
      omega
    have hqf_int : qfPoly x y z = 0 := by
      have hgQ : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hg_pos)
      have hqfQ : qfPoly (x : ℚ) (y : ℚ) (z : ℚ) = 0 := by
        have hsc : qfPoly ((N : ℚ) / (g : ℚ) * t.x) ((N : ℚ) / (g : ℚ) * t.y) ((N : ℚ) / (g : ℚ) * t.z) =
            ((N : ℚ) / (g : ℚ)) ^ 4 * qfPoly t.x t.y t.z :=
          qfPoly_homog ((N : ℚ) / (g : ℚ)) t.x t.y t.z
        have hxq : (x : ℚ) = N / g * t.x := by
          have : (g : ℚ) * (x : ℚ) = (N : ℚ) * t.x := by rw [← Int.cast_mul, hx_mul, hX0]
          field_simp [hgQ]; linarith
        have hyq : (y : ℚ) = N / g * t.y := by
          have : (g : ℚ) * (y : ℚ) = (N : ℚ) * t.y := by rw [← Int.cast_mul, hy_mul, hY0]
          field_simp [hgQ]; linarith
        have hzq : (z : ℚ) = N / g * t.z := by
          have : (g : ℚ) * (z : ℚ) = (N : ℚ) * t.z := by rw [← Int.cast_mul, hz_mul, hZ0]
          field_simp [hgQ]; linarith
        rw [hxq, hyq, hzq, hsc, t.hQ, mul_zero]
      exact Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hqfQ)
    have hqfO : qfPoly (x : O13) (y : O13) (z : O13) = 0 := by
      simpa [qfPoly] using congrArg (Int.castRingHom O13) hqf_int
    have hred_ne : ψ13 (x : O13) ≠ 0 ∨ ψ13 (y : O13) ≠ 0 ∨ ψ13 (z : O13) ≠ 0 := by
      by_contra hall; push Not at hall
      have hdiv : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
        have hzm : (n : ZMod 13) = 0 := by
          apply (ZMod.castHom (dvd_refl 13) k13).injective
          simpa [map_intCast, map_zero] using hn
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hzm
      exact hnot13 ⟨hdiv x hall.1, hdiv y hall.2.1, hdiv z hall.2.2⟩
    have hneK : ((x : O13) : Qbar) ≠ 0 ∨ ((y : O13) : Qbar) ≠ 0 ∨ ((z : O13) : Qbar) ≠ 0 := by
      rcases hred_ne with h | h | h
      · exact Or.inl fun h0 => h (by rw [show (x : O13) = 0 from Subtype.ext h0, map_zero])
      · exact Or.inr (Or.inl fun h0 => h (by rw [show (y : O13) = 0 from Subtype.ext h0, map_zero]))
      · exact Or.inr (Or.inr fun h0 => h (by rw [show (z : O13) = 0 from Subtype.ext h0, map_zero]))
    have hQK : qfPoly ((x : O13) : Qbar) ((y : O13) : Qbar) ((z : O13) : Qbar) = 0 := by
      change qfPoly (x : Qbar) (y : Qbar) (z : Qbar) = 0
      simpa [qfPoly, eq_intCast] using congrArg (Int.castRingHom Qbar) hqf_int
    have hmap_eq : mapPt (Rat.castHom Qbar) (mkPt t.x t.y t.z t.hne t.hQ) =
        mkPt ((x : O13) : Qbar) ((y : O13) : Qbar) ((z : O13) : Qbar) hneK hQK := by
      apply mkPt_eq_iff.mpr
      have hgQ : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hg_pos)
      refine ⟨Rat.castHom Qbar (g / N), by rw [map_ne_zero]; exact div_ne_zero hgQ hNQ, ?_, ?_, ?_⟩
      · change ((t.x : ℚ) : Qbar) = ((g / N : ℚ) : Qbar) * ((x : ℤ) : Qbar)
        have h1 : (t.x : ℚ) = (g / N : ℚ) * (x : ℚ) := by
          have : (g : ℚ) * (x : ℚ) = (N : ℚ) * t.x := by rw [← Int.cast_mul, hx_mul, hX0]
          field_simp [hNQ]; linarith
        exact_mod_cast h1
      · change ((t.y : ℚ) : Qbar) = ((g / N : ℚ) : Qbar) * ((y : ℤ) : Qbar)
        have h1 : (t.y : ℚ) = (g / N : ℚ) * (y : ℚ) := by
          have : (g : ℚ) * (y : ℚ) = (N : ℚ) * t.y := by rw [← Int.cast_mul, hy_mul, hY0]
          field_simp [hNQ]; linarith
        exact_mod_cast h1
      · change ((t.z : ℚ) : Qbar) = ((g / N : ℚ) : Qbar) * ((z : ℤ) : Qbar)
        have h1 : (t.z : ℚ) = (g / N : ℚ) * (z : ℚ) := by
          have : (g : ℚ) * (z : ℚ) = (N : ℚ) * t.z := by rw [← Int.cast_mul, hz_mul, hZ0]
          field_simp [hNQ]; linarith
        exact_mod_cast h1
    change redPt13 (mapPt (Rat.castHom Qbar) (mkPt t.x t.y t.z t.hne t.hQ)) ≠ S13_pt
    rw [hmap_eq, redPt13_mkPt_primitive hqfO hred_ne]
    intro heq
    rcases mkPt_eq_iff.mp heq with ⟨u, hu, hux, huy, huz⟩
    have hz_bar : ψ13 (z : O13) ≠ 0 := by rw [huz, mul_one]; exact hu
    have h13_ndvd_z : ¬ ((13 : ℤ) ∣ z) := fun hd => hz_bar (by
      rcases hd with ⟨k, hk⟩
      have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
      rw [hk, Int.cast_mul, Int.cast_ofNat, map_mul, map_ofNat, h13, zero_mul])
    have hx_sub : ψ13 ((x - 6 * z : ℤ) : O13) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, map_sub, map_mul, map_ofNat]
      rw [hux, huz]; ring
    have hy_sub : ψ13 ((y - 11 * z : ℤ) : O13) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, map_sub, map_mul, map_ofNat]
      rw [huy, huz]; ring
    have hdiv13 : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
      have hzm : (n : ZMod 13) = 0 := by
        apply (ZMod.castHom (dvd_refl 13) k13).injective
        simpa [map_intCast, map_zero] using hn
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hzm
    obtain ⟨a, ha⟩ := hdiv13 (x - 6 * z) hx_sub
    obtain ⟨b, hb⟩ := hdiv13 (y - 11 * z) hy_sub
    have hx_eq : x = 6 * z + 13 * a := by linarith
    have hy_eq : y = 11 * z + 13 * b := by linarith
    rw [hx_eq, hy_eq] at hqf_int
    have h169 : (169 : ℤ) ∣ 3965 * z ^ 4 := by
      refine ⟨-(13 * a ^ 3 * z - 169 * a ^ 2 * b ^ 2 - 286 * a ^ 2 * b * z - 106 * a ^ 2 * z ^ 2 +
          169 * a * b ^ 3 + 273 * a * b ^ 2 * z + 101 * a * b * z ^ 2 - 2 * a * z ^ 3 +
          78 * b ^ 3 * z + 163 * b ^ 2 * z ^ 2 + 109 * b * z ^ 3), ?_⟩
      unfold qfPoly at hqf_int; linear_combination hqf_int
    rcases h169 with ⟨k, hk⟩
    have h13_z4 : (13 : ℤ) ∣ 305 * z ^ 4 := ⟨k, by linarith⟩
    have hprime13 : Prime (13 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have h13_z4' : (13 : ℤ) ∣ z ^ 4 :=
      (hprime13.dvd_or_dvd h13_z4).resolve_left (by decide)
    exact h13_ndvd_z (hprime13.dvd_of_dvd_pow h13_z4')

/-- Every rational point `P : QfPoint ℚ` gives a `SmoothAt13` singleton divisor. -/
theorem smoothAt13_ratPt (P : QfPoint ℚ) : SmoothAt13 (Finsupp.single (ptPlace P) (1 : ℤ)) := by
  intro hmem
  have hnn : 0 ≤ Finsupp.single (ptPlace P) (1 : ℤ) := Finsupp.single_nonneg.mpr (by norm_num)
  rw [redPts13_of_nonneg hnn, mapDiv_ptPlace] at hmem
  have hsupp : (Finsupp.single (ptPlace (mapPt (Rat.castHom Qbar) P)) (1 : ℤ)).support =
      {ptPlace (mapPt (Rat.castHom Qbar) P)} := by
    ext u; simp
  rw [hsupp, Finset.image_singleton, Finset.mem_singleton, ptOfPlaceQbar_ptPlace] at hmem
  exact ratPt_redPt13_ne_S13_pt P hmem.symm

/-- `H_Z ℚ` (supported only at infinity `z = 0`) is `SmoothAt13`. -/
theorem smoothAt13_H_Z : SmoothAt13 (H_Z ℚ) := by
  have hHZ_eq : H_Z ℚ = (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ) +
      Finsupp.single (ptPlace (P0_pt ℚ)) 1) +
      (Finsupp.single (ptPlace (P1_pt ℚ)) 1 + Finsupp.single (ptPlace (P2_pt ℚ)) 1) := by
    unfold H_Z
    rw [← ptPlace_P0 ℚ, ← ptPlace_P1 ℚ, ← ptPlace_P2 ℚ, two_smul]
    abel
  rw [hHZ_eq]
  intro hmem
  rcases Finset.mem_union.mp (redPts13_add_subset _ _ hmem) with h0 | h12
  · rcases Finset.mem_union.mp (redPts13_add_subset _ _ h0) with h | h <;>
      exact smoothAt13_ratPt (P0_pt ℚ) h
  · rcases Finset.mem_union.mp (redPts13_add_subset _ _ h12) with h | h
    · exact smoothAt13_ratPt (P1_pt ℚ) h
    · exact smoothAt13_ratPt (P2_pt ℚ) h

/-! ## Section 2: `q = 13` Local Intersection Pairing `inter13` & All Axioms -/

/-- **Bad-Prime `q = 13` Local Intersection Pairing** `inter13 D E : ℤ`:
defined whenever `SmoothAt13 D.1` and `Disjoint D.1.support E.1.support` (with NO smoothness
requirement on `E`!), via `inter13 D E := -padicValRat 13 (evalDiv f E.1)` where `f` moves
`D` so that `DisjRed13 (D + div f) E`. -/
noncomputable def inter13 (D E : Div0 ℚ) : ℤ :=
  if h : SmoothAt13 D.1 ∧ Disjoint D.1.support E.1.support then
    -padicValRat 13 (evalDiv (Classical.choose (exists_moving_func_13 D h.1 E.1)) E.1)
  else 0

private lemma ordAt_eq_zero_of_disj_13' {f : (QfFuncField ℚ)ˣ} {E : Stage2.Div ℚ}
    (hdisj : Disjoint (divFuncRaw f).support E.support) :
    ∀ v ∈ E.support, ordAt v f = 0 := fun v hv => by
  have hnot : v ∉ (divFuncRaw f).support := Finset.disjoint_right.mp hdisj hv
  simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot

private lemma evalDiv_ne_zero_of_disj_13 (f : (QfFuncField ℚ)ˣ) {E : Stage2.Div ℚ}
    (hdisj : Disjoint (divFuncRaw f).support E.support) : evalDiv f E ≠ 0 := by
  unfold evalDiv
  refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
  exact zpow_ne_zero _ (normRes_ne_zero v (ordAt_eq_zero_of_disj_13' hdisj v hv))

private lemma evalDiv_one_left_13 (E : Stage2.Div ℚ) : evalDiv 1 E = 1 := by
  unfold evalDiv
  refine Finset.prod_eq_one fun v _ => ?_
  have h1 : normRes v (1 : QfFuncField ℚ) = 1 := by
    cases v with
    | inl w =>
      have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
      let _ : Field (QfAffRing ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      have hnot : (1 : QfAffRing ℚ) ∉ w.asIdeal := fun h =>
        w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
      have hres : resAtFin w (1 : QfFuncField ℚ) = 1 := by
        have hm : algebraMap (QfAffRing ℚ) (QfFuncField ℚ) 1 * (1 : QfFuncField ℚ) =
            algebraMap (QfAffRing ℚ) (QfFuncField ℚ) 1 := by simp
        rw [resAtFin_eq_of_mul w hnot hm]; simp
      change Algebra.norm ℚ (resAtFin w 1) = 1
      rw [hres, map_one]
    | inr p =>
      change (infEmb ℚ p 1).coeff 0 = 1
      rw [map_one]; simp
  change (normRes v 1) ^ E v = 1
  rw [h1, one_zpow]

private lemma evalDiv_inv_left_13 (f : (QfFuncField ℚ)ˣ) {E : Stage2.Div ℚ}
    (hdisj : Disjoint (divFuncRaw f).support E.support) :
    evalDiv f⁻¹ E = (evalDiv f E)⁻¹ := by
  have hord := ordAt_eq_zero_of_disj_13' hdisj
  have hord_inv : ∀ v ∈ E.support, ordAt v f⁻¹ = 0 := fun v hv => by rw [ordAt_inv, hord v hv, neg_zero]
  have hmul := evalDiv_mul f f⁻¹ hord hord_inv
  rw [mul_inv_cancel, evalDiv_one_left_13] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

private lemma disjoint_divFunc_of_moved_13 {D E : Div0 ℚ}
    (hDE : Disjoint D.1.support E.1.support) {f : (QfFuncField ℚ)ˣ}
    (hf : DisjRed13 (D.1 + divFuncRaw f) E.1) :
    Disjoint (divFuncRaw f).support E.1.support := by
  have hD'_disj : Disjoint (D.1 + divFuncRaw f).support E.1.support := disjoint_of_disjRed13 hf
  rw [Finset.disjoint_right]; intro v hvE
  have h1 : (D.1 + divFuncRaw f) v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hD'_disj hvE)
  have h2 : D.1 v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDE hvE)
  rw [Finsupp.add_apply, h2, zero_add] at h1
  exact Finsupp.notMem_support_iff.mpr h1

private lemma redPts13_subset_of_abs_le {A B : Stage2.Div ℚ} (hB_nn : 0 ≤ B)
    (hsub : divPosPart A + divNegPart A ≤ B) : redPts13 A ⊆ redPts13 B := by
  intro q hq
  rw [redPts13_of_nonneg hB_nn, Finset.mem_image]
  rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  have h1 := mapDiv_nonneg (Rat.castHom Qbar) (add_nonneg (divPosPart_nonneg A) (divNegPart_nonneg A)) v
  have hle := mapDiv_nonneg (Rat.castHom Qbar) (sub_nonneg.mpr hsub) v
  rw [map_sub, Finsupp.sub_apply] at hle
  have hne := Finsupp.mem_support_iff.mp hv
  simp only [Finsupp.zero_apply] at h1 hle
  rw [Finsupp.mem_support_iff]; omega

/-- **Axiom 1 (Moving-Lemma Invariance)**: `inter13 D E = -padicValRat 13 (evalDiv f E.1)` for
EVERY `f : (QfFuncField ℚ)ˣ` such that `DisjRed13 (D.1 + divFuncRaw f) E.1`. -/
theorem inter13_eq_neg_padicValRat {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (hDE : Disjoint D.1.support E.1.support) (f : (QfFuncField ℚ)ˣ)
    (hf : DisjRed13 (D.1 + divFuncRaw f) E.1) :
    inter13 D E = -padicValRat 13 (evalDiv f E.1) := by
  unfold inter13
  split_ifs with h
  · set f0 := Classical.choose (exists_moving_func_13 D h.1 E.1)
    have hf0 : DisjRed13 (D.1 + divFuncRaw f0) E.1 :=
      (Classical.choose_spec (exists_moving_func_13 D h.1 E.1)).2
    have hdisj_f0 : Disjoint (divFuncRaw f0).support E.1.support := disjoint_divFunc_of_moved_13 hDE hf0
    have hdisj_f : Disjoint (divFuncRaw f).support E.1.support := disjoint_divFunc_of_moved_13 hDE hf
    have hdiff_div : divFuncRaw (f0 / f) = (D.1 + divFuncRaw f0) + (-(D.1 + divFuncRaw f)) := by
      ext v; simp only [divFuncRaw_apply, ordAt_div, Finsupp.add_apply, Finsupp.neg_apply]; ring
    have hdisj_ratio : DisjRed13 (divFuncRaw (f0 / f)) E.1 := by
      rw [DisjRed13, hdiff_div]
      refine Disjoint.mono_left (redPts13_add_subset _ _) ?_
      rw [Finset.disjoint_union_left, redPts13_neg]
      exact ⟨hf0, hf⟩
    have hval0 : padicValRat 13 (evalDiv (f0 / f) E.1) = 0 :=
      padicValRat_evalDiv_eq_zero_of_disjRed13 (f0 / f) E hdisj_ratio
    have hev_div : evalDiv (f0 / f) E.1 = evalDiv f0 E.1 / evalDiv f E.1 := by
      rw [div_eq_mul_inv, evalDiv_mul f0 f⁻¹ (ordAt_eq_zero_of_disj_13' hdisj_f0)
        (fun v hv => by rw [ordAt_inv, ordAt_eq_zero_of_disj_13' hdisj_f v hv, neg_zero]),
        evalDiv_inv_left_13 f hdisj_f, div_eq_mul_inv]
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    rw [hev_div, padicValRat.div (evalDiv_ne_zero_of_disj_13 f0 hdisj_f0)
      (evalDiv_ne_zero_of_disj_13 f hdisj_f)] at hval0
    omega
  · exact absurd ⟨hD_sm, hDE⟩ h

/-- **Axiom 2 (Disjoint Reduction Vanishing)**: if `SmoothAt13 D.1` and `DisjRed13 D.1 E.1`,
then `inter13 D E = 0`. -/
theorem inter13_eq_zero_of_disjRed13 {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (hdisj : DisjRed13 D.1 E.1) : inter13 D E = 0 := by
  have hDE : Disjoint D.1.support E.1.support := disjoint_of_disjRed13 hdisj
  have h1 := inter13_eq_neg_padicValRat hD_sm hDE 1 (by simpa [divFuncRaw_one] using hdisj)
  rw [h1, evalDiv_one_left_13, padicValRat.one, neg_zero]

/-- **Axiom 3 (Symmetry on `SmoothAt13`)**: `inter13 D E = inter13 E D` whenever BOTH `D` and `E`
are `SmoothAt13`. -/
theorem inter13_symm {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1) (hE_sm : SmoothAt13 E.1) :
    inter13 D E = inter13 E D := by
  by_cases hDE : Disjoint D.1.support E.1.support
  · obtain ⟨f, _, hf⟩ := exists_moving_func_13 D hD_sm E.1
    let D_all : Stage2.Div ℚ := (divPosPart D.1 + divNegPart D.1) +
      (divPosPart (D.1 + divFuncRaw f) + divNegPart (D.1 + divFuncRaw f))
    obtain ⟨g, _, hg⟩ := exists_moving_func_13 E hE_sm D_all
    have hnn_all : 0 ≤ D_all := add_nonneg
      (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _))
      (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _))
    have hred_sub_D : redPts13 D.1 ⊆ redPts13 D_all :=
      redPts13_subset_of_abs_le hnn_all (le_add_of_nonneg_right
        (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)))
    have hred_sub_D' : redPts13 (D.1 + divFuncRaw f) ⊆ redPts13 D_all :=
      redPts13_subset_of_abs_le hnn_all (le_add_of_nonneg_left
        (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)))
    have hg_D : DisjRed13 (E.1 + divFuncRaw g) D.1 := hg.mono_right hred_sub_D
    have hg_D' : DisjRed13 (E.1 + divFuncRaw g) (D.1 + divFuncRaw f) := hg.mono_right hred_sub_D'
    rw [inter13_eq_neg_padicValRat hD_sm hDE f hf, inter13_eq_neg_padicValRat hE_sm hDE.symm g hg_D]
    have hdisj_fE' : DisjRed13 (divFuncRaw f) (E.1 + divFuncRaw g) := by
      have heq : divFuncRaw f = (D.1 + divFuncRaw f) + (-D.1) := by abel
      rw [DisjRed13, heq]
      refine Disjoint.mono_left (redPts13_add_subset _ _) ?_
      rw [Finset.disjoint_union_left, redPts13_neg]
      exact ⟨hg_D'.symm, hg_D.symm⟩
    have hdisj_gD' : DisjRed13 (divFuncRaw g) (D.1 + divFuncRaw f) := by
      have heq : divFuncRaw g = (E.1 + divFuncRaw g) + (-E.1) := by abel
      rw [DisjRed13, heq]
      refine Disjoint.mono_left (redPts13_add_subset _ _) ?_
      rw [Finset.disjoint_union_left, redPts13_neg]
      exact ⟨hg_D', hf.symm⟩
    have hdisj_fg : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by
      have h1 : Disjoint (divFuncRaw f).support (E.1 + divFuncRaw g).support := disjoint_of_disjRed13 hdisj_fE'
      have h2 : Disjoint (divFuncRaw f).support E.1.support := disjoint_divFunc_of_moved_13 hDE hf
      rw [Finset.disjoint_left]; intro v hvf hvg
      have ha : (E.1 + divFuncRaw g) v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h1 hvf)
      have hb : E.1 v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h2 hvf)
      rw [Finsupp.add_apply, hb, zero_add] at ha
      exact Finsupp.mem_support_iff.mp hvg ha
    let E' : Div0 ℚ := ⟨E.1 + divFuncRaw g, by
      change degDiv (E.1 + divFuncRaw g) = 0; rw [map_add, show degDiv E.1 = 0 from E.2, degDiv_divFuncRaw, add_zero]⟩
    let D' : Div0 ℚ := ⟨D.1 + divFuncRaw f, by
      change degDiv (D.1 + divFuncRaw f) = 0; rw [map_add, show degDiv D.1 = 0 from D.2, degDiv_divFuncRaw, add_zero]⟩
    have hv_fE' : padicValRat 13 (evalDiv f E'.1) = 0 :=
      padicValRat_evalDiv_eq_zero_of_disjRed13 f E' hdisj_fE'
    have hv_gD' : padicValRat 13 (evalDiv g D'.1) = 0 :=
      padicValRat_evalDiv_eq_zero_of_disjRed13 g D' hdisj_gD'
    have hdisj_fE : Disjoint (divFuncRaw f).support E.1.support := disjoint_divFunc_of_moved_13 hDE hf
    have hdisj_gD : Disjoint (divFuncRaw g).support D.1.support := disjoint_divFunc_of_moved_13 hDE.symm hg_D
    have hprod_f : evalDiv f E'.1 = evalDiv f E.1 * evalDiv f (divFuncRaw g) :=
      evalDiv_add f (ordAt_eq_zero_of_disj_13' hdisj_fE) (ordAt_eq_zero_of_disj_13' hdisj_fg)
    have hprod_g : evalDiv g D'.1 = evalDiv g D.1 * evalDiv g (divFuncRaw f) :=
      evalDiv_add g (ordAt_eq_zero_of_disj_13' hdisj_gD) (ordAt_eq_zero_of_disj_13' hdisj_fg.symm)
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hval_f : padicValRat 13 (evalDiv f E.1) + padicValRat 13 (evalDiv f (divFuncRaw g)) = 0 := by
      rw [← padicValRat.mul (evalDiv_ne_zero_of_disj_13 f hdisj_fE) (evalDiv_ne_zero_of_disj_13 f hdisj_fg),
        ← hprod_f, hv_fE']
    have hval_g : padicValRat 13 (evalDiv g D.1) + padicValRat 13 (evalDiv g (divFuncRaw f)) = 0 := by
      rw [← padicValRat.mul (evalDiv_ne_zero_of_disj_13 g hdisj_gD) (evalDiv_ne_zero_of_disj_13 g hdisj_fg.symm),
        ← hprod_g, hv_gD']
    have hweil : evalDiv f (divFuncRaw g) = evalDiv g (divFuncRaw f) :=
      weil_reciprocity (f := f) (g := g) hdisj_fg
    rw [hweil] at hval_f
    omega
  · have hED : ¬ Disjoint E.1.support D.1.support := fun h => hDE h.symm
    simp [inter13, hDE, hED]

/-- **Axiom 4a (Left Additivity)**: `inter13 (D1 + D2) E = inter13 D1 E + inter13 D2 E`
for `SmoothAt13 D1.1`, `SmoothAt13 D2.1`, disjoint from `E` (NO smoothness needed on `E`!). -/
theorem inter13_add_left {D1 D2 E : Div0 ℚ}
    (h1_sm : SmoothAt13 D1.1) (h2_sm : SmoothAt13 D2.1)
    (h1 : Disjoint D1.1.support E.1.support) (h2 : Disjoint D2.1.support E.1.support) :
    inter13 (D1 + D2) E = inter13 D1 E + inter13 D2 E := by
  have h12_sm : SmoothAt13 (D1 + D2).1 := fun h => by
    rcases Finset.mem_union.mp (redPts13_add_subset D1.1 D2.1 h) with h' | h'
    · exact h1_sm h'
    · exact h2_sm h'
  have h12 : Disjoint (D1 + D2).1.support E.1.support :=
    Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨h1, h2⟩)
  obtain ⟨f1, _, hf1⟩ := exists_moving_func_13 D1 h1_sm E.1
  obtain ⟨f2, _, hf2⟩ := exists_moving_func_13 D2 h2_sm E.1
  have hf12 : DisjRed13 ((D1 + D2).1 + divFuncRaw (f1 * f2)) E.1 := by
    have heq : (D1 + D2).1 + divFuncRaw (f1 * f2) = (D1.1 + divFuncRaw f1) + (D2.1 + divFuncRaw f2) := by
      change D1.1 + D2.1 + divFuncRaw (f1 * f2) = _; rw [divFuncRaw_mul]; abel
    rw [DisjRed13, heq]
    exact Disjoint.mono_left (redPts13_add_subset _ _) (Finset.disjoint_union_left.mpr ⟨hf1, hf2⟩)
  rw [inter13_eq_neg_padicValRat h12_sm h12 (f1 * f2) hf12,
    inter13_eq_neg_padicValRat h1_sm h1 f1 hf1,
    inter13_eq_neg_padicValRat h2_sm h2 f2 hf2]
  have hd1 := disjoint_divFunc_of_moved_13 h1 hf1
  have hd2 := disjoint_divFunc_of_moved_13 h2 hf2
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [evalDiv_mul f1 f2 (ordAt_eq_zero_of_disj_13' hd1) (ordAt_eq_zero_of_disj_13' hd2),
    padicValRat.mul (evalDiv_ne_zero_of_disj_13 f1 hd1) (evalDiv_ne_zero_of_disj_13 f2 hd2)]
  ring

/-- **Axiom 4b (Right Additivity — NO Smoothness on `E1, E2`!)**:
`inter13 D (E1 + E2) = inter13 D E1 + inter13 D E2` for `SmoothAt13 D.1` and ANY `E1, E2 : Div0 ℚ`
disjoint from `D`! -/
theorem inter13_add_right {D E1 E2 : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (h1 : Disjoint D.1.support E1.1.support) (h2 : Disjoint D.1.support E2.1.support) :
    inter13 D (E1 + E2) = inter13 D E1 + inter13 D E2 := by
  have h12 : Disjoint D.1.support (E1 + E2).1.support :=
    Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨h1, h2⟩)
  let E_all : Stage2.Div ℚ := (divPosPart E1.1 + divNegPart E1.1) + (divPosPart E2.1 + divNegPart E2.1)
  obtain ⟨f, _, hf_all⟩ := exists_moving_func_13 D hD_sm E_all
  have hnn_all : 0 ≤ E_all := add_nonneg
    (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _))
    (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _))
  have hsub1 : redPts13 E1.1 ⊆ redPts13 E_all :=
    redPts13_subset_of_abs_le hnn_all (le_add_of_nonneg_right
      (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)))
  have hsub2 : redPts13 E2.1 ⊆ redPts13 E_all :=
    redPts13_subset_of_abs_le hnn_all (le_add_of_nonneg_left
      (add_nonneg (divPosPart_nonneg _) (divNegPart_nonneg _)))
  have hf1 : DisjRed13 (D.1 + divFuncRaw f) E1.1 := hf_all.mono_right hsub1
  have hf2 : DisjRed13 (D.1 + divFuncRaw f) E2.1 := hf_all.mono_right hsub2
  have hf12 : DisjRed13 (D.1 + divFuncRaw f) (E1 + E2).1 :=
    Disjoint.mono_right (redPts13_add_subset E1.1 E2.1) (Finset.disjoint_union_right.mpr ⟨hf1, hf2⟩)
  rw [inter13_eq_neg_padicValRat hD_sm h12 f hf12,
    inter13_eq_neg_padicValRat hD_sm h1 f hf1,
    inter13_eq_neg_padicValRat hD_sm h2 f hf2]
  have hd1 := disjoint_divFunc_of_moved_13 h1 hf1
  have hd2 := disjoint_divFunc_of_moved_13 h2 hf2
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  change -padicValRat 13 (evalDiv f (E1.1 + E2.1)) = _
  rw [evalDiv_add f (ordAt_eq_zero_of_disj_13' hd1) (ordAt_eq_zero_of_disj_13' hd2),
    padicValRat.mul (evalDiv_ne_zero_of_disj_13 f hd1) (evalDiv_ne_zero_of_disj_13 f hd2)]
  ring

theorem inter13_zero_left (E : Div0 ℚ) : inter13 0 E = 0 :=
  inter13_eq_zero_of_disjRed13 (by change S13_pt ∉ redPts13 0; rw [redPts13_zero]; simp)
    (by change Disjoint (redPts13 0) _; rw [redPts13_zero]; simp)

theorem inter13_neg_left {D E : Div0 ℚ} (hD_sm : SmoothAt13 D.1)
    (hDE : Disjoint D.1.support E.1.support) : inter13 (-D) E = -inter13 D E := by
  have hneg_sm : SmoothAt13 (-D).1 := by
    change S13_pt ∉ redPts13 (-D.1); rw [redPts13_neg]; exact hD_sm
  have hneg_disj : Disjoint (-D).1.support E.1.support := by
    change Disjoint (-D.1).support E.1.support; rwa [Finsupp.support_neg]
  have h := inter13_add_left hD_sm hneg_sm hDE hneg_disj
  rw [add_neg_cancel, inter13_zero_left] at h
  omega

private lemma divFunc_val_13 (f : (QfFuncField ℚ)ˣ) : (divFunc f).1 = divFuncRaw f := rfl

/-- **Axiom 5a (Principal Divisor Left Law)**: if `SmoothAt13 (divFuncRaw f)` and `div(f)` is disjoint
from `E`, then `inter13 (divFunc f) E = padicValRat 13 (evalDiv f E.1)`. -/
theorem inter13_divFunc_left (f : (QfFuncField ℚ)ˣ) (E : Div0 ℚ)
    (hf_sm : SmoothAt13 (divFuncRaw f))
    (hdisj : Disjoint (divFuncRaw f).support E.1.support) :
    inter13 (divFunc f) E = padicValRat 13 (evalDiv f E.1) := by
  have hf_sm' : SmoothAt13 (divFunc f).1 := by rwa [divFunc_val_13]
  have hdisj' : Disjoint (divFunc f).1.support E.1.support := by rwa [divFunc_val_13]
  have hmv : DisjRed13 ((divFunc f).1 + divFuncRaw f⁻¹) E.1 := by
    have h0 : (divFunc f).1 + divFuncRaw f⁻¹ = 0 := by
      rw [divFunc_val_13, divFuncRaw_inv, add_neg_cancel]
    rw [DisjRed13, h0, redPts13_zero]; simp
  rw [inter13_eq_neg_padicValRat hf_sm' hdisj' f⁻¹ hmv, evalDiv_inv_left_13 f hdisj,
    padicValRat.inv, neg_neg]

/-- **Axiom 5b (Principal Divisor Right Law — NO Smoothness on `g`!)**:
if `SmoothAt13 D.1` and `D` is disjoint from `div(g)`, then
`inter13 D (divFunc g) = padicValRat 13 (evalDiv g D.1)` (for ANY `g : (QfFuncField ℚ)ˣ`!). -/
theorem inter13_divFunc_right {D : Div0 ℚ} (hD_sm : SmoothAt13 D.1) (g : (QfFuncField ℚ)ˣ)
    (hdisj : Disjoint D.1.support (divFuncRaw g).support) :
    inter13 D (divFunc g) = padicValRat 13 (evalDiv g D.1) := by
  obtain ⟨f, _, hf⟩ := exists_moving_func_13 D hD_sm (divFuncRaw g)
  have hdisj' : Disjoint D.1.support (divFunc g).1.support := by rwa [divFunc_val_13]
  have hf' : DisjRed13 (D.1 + divFuncRaw f) (divFunc g).1 := by rwa [divFunc_val_13]
  rw [inter13_eq_neg_padicValRat hD_sm hdisj' f hf', divFunc_val_13]
  have hdisj_fg : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by
    simpa only [divFunc_val_13] using disjoint_divFunc_of_moved_13 hdisj' hf'
  let D' : Div0 ℚ := ⟨D.1 + divFuncRaw f, by
    change degDiv (D.1 + divFuncRaw f) = 0
    rw [map_add, show degDiv D.1 = 0 from D.2, degDiv_divFuncRaw, add_zero]⟩
  have hv_gD' : padicValRat 13 (evalDiv g D'.1) = 0 :=
    padicValRat_evalDiv_eq_zero_of_disjRed13 g D' hf.symm
  have hprod : evalDiv g D'.1 = evalDiv g D.1 * evalDiv g (divFuncRaw f) :=
    evalDiv_add g (ordAt_eq_zero_of_disj_13' hdisj.symm) (ordAt_eq_zero_of_disj_13' hdisj_fg.symm)
  have hval : padicValRat 13 (evalDiv g D.1) + padicValRat 13 (evalDiv g (divFuncRaw f)) = 0 := by
    rw [← padicValRat.mul (evalDiv_ne_zero_of_disj_13 g hdisj.symm)
      (evalDiv_ne_zero_of_disj_13 g hdisj_fg.symm), ← hprod, hv_gD']
  have hweil : evalDiv f (divFuncRaw g) = evalDiv g (divFuncRaw f) :=
    weil_reciprocity (f := f) (g := g) hdisj_fg
  rw [hweil]
  omega

/-- **Axiom 6 (Four Rational Points Vanishing)**: if `P1, P2, P3, P4 : QfPoint ℚ` have
`{redPt13 P1, redPt13 P2} ∩ {redPt13 P3, redPt13 P4} = ∅`, then `inter13 (P1 - P2) (P3 - P4) = 0`. -/
theorem inter13_four_rat_pts_zero (P1 P2 P3 P4 : QfPoint ℚ)
    (h13 : redPt13 (mapPt (Rat.castHom Qbar) P1) ≠ redPt13 (mapPt (Rat.castHom Qbar) P3))
    (h14 : redPt13 (mapPt (Rat.castHom Qbar) P1) ≠ redPt13 (mapPt (Rat.castHom Qbar) P4))
    (h23 : redPt13 (mapPt (Rat.castHom Qbar) P2) ≠ redPt13 (mapPt (Rat.castHom Qbar) P3))
    (h24 : redPt13 (mapPt (Rat.castHom Qbar) P2) ≠ redPt13 (mapPt (Rat.castHom Qbar) P4)) :
    inter13
      ⟨Finsupp.single (ptPlace P1) 1 - Finsupp.single (ptPlace P2) 1,
        by change degDiv _ = 0; simp [degDiv_single, placeDeg_ptPlace]⟩
      ⟨Finsupp.single (ptPlace P3) 1 - Finsupp.single (ptPlace P4) 1,
        by change degDiv _ = 0; simp [degDiv_single, placeDeg_ptPlace]⟩ = 0 := by
  have hred_single : ∀ P : QfPoint ℚ,
      redPts13 (Finsupp.single (ptPlace P) (1 : ℤ)) = {redPt13 (mapPt (Rat.castHom Qbar) P)} := fun P => by
    rw [redPts13_of_nonneg (Finsupp.single_nonneg.mpr (by norm_num)), mapDiv_ptPlace]
    have hsupp : (Finsupp.single (ptPlace (mapPt (Rat.castHom Qbar) P)) (1 : ℤ)).support =
        {ptPlace (mapPt (Rat.castHom Qbar) P)} := by
      ext u; simp
    rw [hsupp, Finset.image_singleton, ptOfPlaceQbar_ptPlace]
  have hsm : SmoothAt13 (Finsupp.single (ptPlace P1) (1 : ℤ) - Finsupp.single (ptPlace P2) 1) := by
    intro hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with h1 | h2
    · exact smoothAt13_ratPt P1 h1
    · exact smoothAt13_ratPt P2 h2
  have hdisj : DisjRed13 (Finsupp.single (ptPlace P1) (1 : ℤ) - Finsupp.single (ptPlace P2) 1)
      (Finsupp.single (ptPlace P3) 1 - Finsupp.single (ptPlace P4) 1) := by
    rw [DisjRed13]
    refine Disjoint.mono (redPts13_sub_subset _ _) (redPts13_sub_subset _ _) ?_
    rw [hred_single P1, hred_single P2, hred_single P3, hred_single P4]
    simp [h13.symm, h14.symm, h23.symm, h24.symm]
  exact inter13_eq_zero_of_disjRed13 hsm hdisj

/-! ## Section 3: Moving Degree-`≤ 3` Places Away from `S13_pt` & `exists_smoothAt13_rep` -/

private lemma v13_sum_le {ι : Type*} (s : Finset ι) (f : ι → Qbar) {g : O13.ValueGroup}
    (h : ∀ i ∈ s, v13 (f i) ≤ g) : v13 (∑ i ∈ s, f i) ≤ g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (v13.map_add _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma v13_sum_lt {ι : Type*} (s : Finset ι) (f : ι → Qbar) {g : O13.ValueGroup}
    (hg : 0 < g) (h : ∀ i ∈ s, v13 (f i) < g) : v13 (∑ i ∈ s, f i) < g := by
  induction s using Finset.induction_on with
  | empty => simpa using hg
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt v13 (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Exact `(U, V)` Taylor expansion, difference formula, and Jacobian mod `m_{O13}` for any
integer cubic `C : V 3 ℤ` with `13 ∣ C(6, 11, 1)` and `¬ (13 ∣ psiTan C)`. -/
private lemma cubic_S13_local_properties (C : V 3 ℤ)
    (hC0_13 : (13 : ℤ) ∣ evalV 3 C 6 11 1)
    (hpsi_ndvd : ¬ ((13 : ℤ) ∣ psiTan C)) :
    let CQ : V 3 Qbar := mapV 3 (Int.castRingHom Qbar) C
    (∀ a b : Qbar, qfPoly a b 1 = 0 → evalV 3 CQ a b 1 = 0 →
      v13 (a + 4 * b - 50) < 1 → v13 (b - 11) < 1 →
      let U := a + 4 * b - 50; let V := b - 11
      v13 U ^ 2 = v13 (13 : Qbar) ∧ v13 V ≤ v13 U ∧
      v13 ((-106 : Qbar) * U ^ 2 + 3965) ^ 2 ≤ v13 (13 : Qbar) ^ 3) ∧
    (∀ a1 b1 a2 b2 : Qbar, qfPoly a1 b1 1 = 0 → qfPoly a2 b2 1 = 0 →
      evalV 3 CQ a1 b1 1 = 0 → evalV 3 CQ a2 b2 1 = 0 →
      v13 (a1 + 4 * b1 - 50) ^ 2 = v13 (13 : Qbar) → v13 (b1 - 11) ≤ v13 (a1 + 4 * b1 - 50) →
      v13 (a2 + 4 * b2 - 50) ^ 2 = v13 (13 : Qbar) → v13 (b2 - 11) ≤ v13 (a2 + 4 * b2 - 50) →
      v13 ((a2 + 4 * b2 - 50) - (a1 + 4 * b1 - 50)) < v13 (a1 + 4 * b1 - 50) →
      a2 = a1 ∧ b2 = b1) ∧
    (∀ a b : Qbar, qfPoly a b 1 = 0 →
      v13 (a + 4 * b - 50) ^ 2 = v13 (13 : Qbar) → v13 (b - 11) ≤ v13 (a + 4 * b - 50) →
      evalDx 3 CQ a b 1 * qfDy a b 1 - evalDy 3 CQ a b 1 * qfDx a b 1 ≠ 0) := by
  intro CQ
  set γ := v13 (13 : Qbar)
  have hγ_pos : 0 < γ := zero_lt_iff.mpr v13_thirteen_ne_zero
  have hγ_lt : γ < 1 := v13_thirteen_lt_one
  have hv_int_le : ∀ n : ℤ, v13 (n : Qbar) ≤ 1 := fun n => by
    rw [O13.valuation_le_one_iff]; exact (n : O13).2
  have hv_13_mul : ∀ n : ℤ, v13 (((13 * n : ℤ) : Qbar)) ≤ γ := fun n => by
    rw [Int.cast_mul, map_mul]
    calc γ * v13 (n : Qbar) ≤ γ * 1 := mul_le_mul_of_nonneg_left (hv_int_le n) zero_le
      _ = γ := mul_one _
  have hpsi_eq : psiTan C = evalDy 3 C 6 11 1 - 4 * evalDx 3 C 6 11 1 := by
    unfold psiTan evalDx evalDy
    simp only [evalV, mapV, one_pow, mul_one]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    change ((Polynomial.C (C m) * (6 - 4 * Polynomial.X) ^ m.1.1 * (11 + Polynomial.X) ^ m.1.2.1)).coeff 1 = _
    have hcoeff1 : ∀ p : Polynomial ℤ, p.coeff 1 = (Polynomial.derivative p).eval 0 := fun p => by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hcoeff1]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_C,
      Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_zero, Polynomial.eval_one]
    ring
  have hv_psi : v13 ((psiTan C : ℤ) : Qbar) = 1 := v13_intCast_eq_one hpsi_ndvd
  have hv_c00 : v13 ((evalV 3 C 6 11 1 : ℤ) : Qbar) ≤ γ := by
    rcases hC0_13 with ⟨k, hk⟩; rw [hk]; exact hv_13_mul k
  have hpow_exp : ∀ (k : ℕ), k ≤ 3 → ∀ (c0 t : Qbar),
      v13 c0 ≤ 1 → v13 t < 1 →
      v13 ((c0 + t) ^ k - c0 ^ k - (k : Qbar) * c0 ^ (k - 1) * t) ≤ v13 t ^ 2 := by
    intro k hk c0 t hc0 ht
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have hid : (c0 + t) ^ 2 - c0 ^ 2 - (2 : Qbar) * c0 * t = t ^ 2 := by ring
      rw [hid, map_pow]
    · simp only [Nat.cast_ofNat, Nat.reduceSub]
      have hid : (c0 + t) ^ 3 - c0 ^ 3 - (3 : Qbar) * c0 ^ 2 * t = t ^ 2 * (3 * c0 + t) := by ring
      rw [hid, map_mul, map_pow]
      have h3c : v13 ((3 : Qbar) * c0 + t) ≤ 1 := by
        refine (v13.map_add _ _).trans (max_le ?_ (le_of_lt ht))
        rw [map_mul]; exact (mul_le_mul' (by exact_mod_cast hv_int_le 3) hc0).trans (by simp)
      calc v13 t ^ 2 * v13 (3 * c0 + t) ≤ v13 t ^ 2 * 1 := mul_le_mul_of_nonneg_left h3c zero_le
        _ = v13 t ^ 2 := mul_one _
  have hpow_diff : ∀ (k : ℕ), k ≤ 3 → ∀ (c0 t1 t2 : Qbar),
      v13 c0 ≤ 1 → v13 t1 < 1 → v13 t2 < 1 →
      ∃ rem : Qbar, (c0 + t2) ^ k - (c0 + t1) ^ k = (t2 - t1) * ((k : Qbar) * c0 ^ (k - 1) + rem) ∧
        v13 rem ≤ max (v13 t1) (v13 t2) := by
    intro k hk c0 t1 t2 hc0 ht1 ht2
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by ring, by simp⟩
    · refine ⟨t1 + t2, by ring, v13.map_add t1 t2⟩
    · refine ⟨3 * c0 * (t1 + t2) + t1 ^ 2 + t1 * t2 + t2 ^ 2, by ring, ?_⟩
      set M := max (v13 t1) (v13 t2)
      have h1 : v13 (3 * c0 * (t1 + t2)) ≤ M := by
        rw [map_mul, map_mul]
        calc v13 3 * v13 c0 * v13 (t1 + t2) ≤ 1 * 1 * M :=
              mul_le_mul' (mul_le_mul' (by exact_mod_cast hv_int_le 3) hc0) (v13.map_add t1 t2)
          _ = M := by simp
      have h2 : v13 (t1 ^ 2) ≤ M := by
        rw [map_pow, sq]; calc v13 t1 * v13 t1 ≤ M * 1 := mul_le_mul' (le_max_left _ _) (le_of_lt ht1)
          _ = M := mul_one _
      have h3 : v13 (t1 * t2) ≤ M := by
        rw [map_mul]; calc v13 t1 * v13 t2 ≤ M * 1 := mul_le_mul' (le_max_left _ _) (le_of_lt ht2)
          _ = M := mul_one _
      have h4 : v13 (t2 ^ 2) ≤ M := by
        rw [map_pow, sq]; calc v13 t2 * v13 t2 ≤ M * 1 := mul_le_mul' (le_max_right _ _) (le_of_lt ht2)
          _ = M := mul_one _
      exact (v13.map_add _ _).trans (max_le
        ((v13.map_add _ _).trans (max_le
          ((v13.map_add _ _).trans (max_le h1 h2)) h3)) h4)
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1)
    intro a b hQ hC0 hUlt hVlt
    set U := a + 4 * b - 50
    set V := b - 11
    set t := U - 4 * V
    have ha_eq : a = 6 + t := by dsimp only [t, U, V]; ring
    have hb_eq : b = 11 + V := by dsimp only [V]; ring
    set M := max (v13 U) (v13 V)
    have hM_lt : M < 1 := max_lt hUlt hVlt
    have ht_le : v13 t ≤ M := by
      refine (v13_sub_le_max _ _).trans (max_le (le_max_left _ _) ?_)
      rw [map_mul]; calc v13 4 * v13 V ≤ 1 * M := mul_le_mul' (by exact_mod_cast hv_int_le 4) (le_max_right _ _)
        _ = M := one_mul _
    have ht_lt : v13 t < 1 := lt_of_le_of_lt ht_le hM_lt
    have hrem_le : v13 (evalV 3 CQ a b 1 - (((evalV 3 C 6 11 1 : ℤ) : Qbar) +
        ((evalDx 3 C 6 11 1 : ℤ) : Qbar) * U + ((psiTan C : ℤ) : Qbar) * V)) ≤ M ^ 2 := by
      have hlin_eq : ((evalV 3 C 6 11 1 : ℤ) : Qbar) +
          ((evalDx 3 C 6 11 1 : ℤ) : Qbar) * U + ((psiTan C : ℤ) : Qbar) * V =
          ((evalV 3 C 6 11 1 : ℤ) : Qbar) + ((evalDx 3 C 6 11 1 : ℤ) : Qbar) * t +
          ((evalDy 3 C 6 11 1 : ℤ) : Qbar) * V := by
        rw [hpsi_eq]; push_cast; dsimp only [t]; ring
      rw [hlin_eq, ha_eq, hb_eq]
      have hdiff_sum : evalV 3 CQ (6 + t) (11 + V) 1 - (((evalV 3 C 6 11 1 : ℤ) : Qbar) +
          ((evalDx 3 C 6 11 1 : ℤ) : Qbar) * t + ((evalDy 3 C 6 11 1 : ℤ) : Qbar) * V) =
          ∑ m : ReducedMon 3, ((C m : ℤ) : Qbar) *
            ((6 + t) ^ m.1.1 * (11 + V) ^ m.1.2.1 - 6 ^ m.1.1 * 11 ^ m.1.2.1 -
              (m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ m.1.2.1 * t -
              (m.1.2.1 : Qbar) * 6 ^ m.1.1 * 11 ^ (m.1.2.1 - 1) * V) := by
        simp only [evalV, evalDx, evalDy, CQ, mapV, eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat, Int.cast_natCast, one_pow, mul_one, Finset.sum_mul]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hdiff_sum]
      refine v13_sum_le _ _ fun m _ => ?_
      have hm1 : m.1.1 ≤ 3 := by have := m.2.1; omega
      have hm2 : m.1.2.1 ≤ 3 := by have := m.2.1; omega
      set p := (6 + t) ^ m.1.1 - (6 : Qbar) ^ m.1.1 - (m.1.1 : Qbar) * (6 : Qbar) ^ (m.1.1 - 1) * t
      set q := (11 + V) ^ m.1.2.1 - (11 : Qbar) ^ m.1.2.1 - (m.1.2.1 : Qbar) * (11 : Qbar) ^ (m.1.2.1 - 1) * V
      have hp : v13 p ≤ M ^ 2 :=
        (hpow_exp m.1.1 hm1 6 t (by exact_mod_cast hv_int_le 6) ht_lt).trans (pow_le_pow_left' ht_le 2)
      have hq : v13 q ≤ M ^ 2 :=
        (hpow_exp m.1.2.1 hm2 11 V (by exact_mod_cast hv_int_le 11) hVlt).trans (pow_le_pow_left' (le_max_right _ _) 2)
      have hid : (6 + t) ^ m.1.1 * (11 + V) ^ m.1.2.1 - 6 ^ m.1.1 * 11 ^ m.1.2.1 -
          (m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ m.1.2.1 * t -
          (m.1.2.1 : Qbar) * 6 ^ m.1.1 * 11 ^ (m.1.2.1 - 1) * V =
          p * (11 + V) ^ m.1.2.1 + 6 ^ m.1.1 * q +
          (m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * t * q +
          (m.1.1 : Qbar) * (m.1.2.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ (m.1.2.1 - 1) * (t * V) := by
        dsimp only [p, q]; ring
      rw [map_mul, hid]
      have h11V : v13 ((11 + V) ^ m.1.2.1) ≤ 1 := by
        rw [map_pow]; exact pow_le_one' ((v13.map_add _ _).trans
          (max_le (by exact_mod_cast hv_int_le 11) (le_of_lt hVlt))) _
      have h6p : ∀ k : ℕ, v13 ((6 : Qbar) ^ k) ≤ 1 := fun k => by
        rw [map_pow]; exact pow_le_one' (by exact_mod_cast hv_int_le 6) k
      have h11p : ∀ k : ℕ, v13 ((11 : Qbar) ^ k) ≤ 1 := fun k => by
        rw [map_pow]; exact pow_le_one' (by exact_mod_cast hv_int_le 11) k
      have hnat : ∀ k : ℕ, v13 (k : Qbar) ≤ 1 := fun k => by exact_mod_cast hv_int_le k
      have hb1 : v13 (p * (11 + V) ^ m.1.2.1) ≤ M ^ 2 := by
        rw [map_mul]; exact (mul_le_mul' hp h11V).trans (by simp)
      have hb2 : v13 ((6 : Qbar) ^ m.1.1 * q) ≤ M ^ 2 := by
        rw [map_mul]; exact (mul_le_mul' (h6p _) hq).trans (by simp)
      have hb3 : v13 ((m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * t * q) ≤ M ^ 2 := by
        rw [map_mul, map_mul, map_mul]
        calc v13 (m.1.1 : Qbar) * v13 (6 ^ (m.1.1 - 1)) * v13 t * v13 q
            ≤ 1 * 1 * 1 * M ^ 2 := mul_le_mul' (mul_le_mul' (mul_le_mul' (hnat _) (h6p _)) (le_of_lt ht_lt)) hq
          _ = M ^ 2 := by simp
      have hb4 : v13 ((m.1.1 : Qbar) * (m.1.2.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ (m.1.2.1 - 1) * (t * V)) ≤ M ^ 2 := by
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, sq]
        calc _ ≤ 1 * 1 * 1 * 1 * (M * M) :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (hnat _) (hnat _)) (h6p _)) (h11p _))
                (mul_le_mul' ht_le (le_max_right _ _))
          _ = M * M := by simp
      have htot := (v13.map_add _ _).trans (max_le
        ((v13.map_add _ _).trans (max_le
          ((v13.map_add _ _).trans (max_le hb1 hb2)) hb3)) hb4)
      calc v13 (C m : Qbar) * _ ≤ 1 * M ^ 2 := mul_le_mul' (hv_int_le (C m)) htot
        _ = M ^ 2 := one_mul _
    have hV_le_max : v13 V ≤ max γ (v13 U) := by
      by_contra hgt; push Not at hgt
      have hM_eq : M = v13 V := max_eq_right (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hgt))
      have hV_pos : 0 < v13 V := lt_of_lt_of_le hγ_pos (le_trans (le_max_left _ _) (le_of_lt hgt))
      have hM2_lt : M ^ 2 < v13 V := by
        rw [hM_eq, sq]; calc v13 V * v13 V < v13 V * 1 := mul_lt_mul_of_pos_left hVlt hV_pos
          _ = v13 V := mul_one _
      have hc00_lt : v13 ((evalV 3 C 6 11 1 : ℤ) : Qbar) < v13 V :=
        lt_of_le_of_lt hv_c00 (lt_of_le_of_lt (le_max_left _ _) hgt)
      have hc10_lt : v13 (((evalDx 3 C 6 11 1 : ℤ) : Qbar) * U) < v13 V := by
        rw [map_mul]
        calc v13 ((evalDx 3 C 6 11 1 : ℤ) : Qbar) * v13 U ≤ 1 * v13 U :=
              mul_le_mul_of_nonneg_right (hv_int_le _) zero_le
          _ = v13 U := one_mul _
          _ < v13 V := lt_of_le_of_lt (le_max_right _ _) hgt
      have hpsiV : v13 (((psiTan C : ℤ) : Qbar) * V) = v13 V := by rw [map_mul, hv_psi, one_mul]
      have hsum_val : v13 (((evalV 3 C 6 11 1 : ℤ) : Qbar) + ((evalDx 3 C 6 11 1 : ℤ) : Qbar) * U +
          ((psiTan C : ℤ) : Qbar) * V) = v13 V := by
        rw [add_comm, Valuation.map_add_eq_of_lt_left v13
          (by rw [hpsiV]; exact Valuation.map_add_lt v13 hc00_lt hc10_lt), hpsiV]
      rw [hC0, zero_sub, v13.map_neg, hsum_val] at hrem_le
      exact not_lt_of_ge hrem_le hM2_lt
    have hfUV : (3965 : Qbar) + (-106) * U ^ 2 +
        (U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V + 9 * U * V ^ 3 + 245 * U * V ^ 2 +
         949 * U * V - 26 * U - 20 * V ^ 4 - 494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V) = 0 := by
      have ha' : a = 6 + U - 4 * V := by dsimp only [U, V]; ring
      rw [ha', hb_eq] at hQ; unfold qfPoly at hQ; linear_combination hQ
    have hγ_lt_U : γ < v13 U := by
      by_contra hU_le; push Not at hU_le
      have hV_le : v13 V ≤ γ := hV_le_max.trans (max_le le_rfl hU_le)
      have hlt_γ : ∀ x y : Qbar, v13 x ≤ γ → v13 y ≤ γ →
          ∀ n : ℤ, v13 ((n : Qbar) * x * y) < γ := fun x y hx hy n => by
        rw [map_mul, map_mul]
        calc v13 (n : Qbar) * v13 x * v13 y ≤ 1 * γ * γ := mul_le_mul' (mul_le_mul' (hv_int_le n) hx) hy
          _ = γ * γ := by rw [one_mul]
          _ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
          _ = γ := mul_one _
      have hv3965 : v13 (3965 : Qbar) = γ := by
        rw [show (3965 : Qbar) = (13 : Qbar) * ((305 : ℤ) : Qbar) by norm_num, map_mul,
          v13_intCast_eq_one (by decide), mul_one]
      have hrest_lt : v13 ((-106) * U ^ 2 + (U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V +
          9 * U * V ^ 3 + 245 * U * V ^ 2 + 949 * U * V - 26 * U - 20 * V ^ 4 -
          494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V)) < γ := by
        have hsq : ∀ (n : ℤ) (x : Qbar), v13 x ≤ γ → v13 ((n : Qbar) * x ^ 2) < γ := fun n x hx => by
          simpa [sq, mul_assoc] using hlt_γ x x hx hx n
        have hcube : ∀ (n : ℤ) (x y : Qbar), v13 x ≤ γ → v13 y ≤ γ → v13 ((n : Qbar) * x * y) < γ :=
          fun n x y hx hy => hlt_γ x y hx hy n
        have h13x : ∀ (n : ℤ) (x : Qbar), v13 x ≤ γ → v13 (((13 * n : ℤ) : Qbar) * x) < γ := fun n x hx => by
          rw [map_mul]
          calc v13 ((13 * n : ℤ) : Qbar) * v13 x ≤ γ * γ := mul_le_mul' (hv_13_mul n) hx
            _ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
            _ = γ := mul_one _
        have hU2 : v13 (U ^ 2) ≤ γ := by rw [map_pow, sq]; exact (mul_le_mul' hU_le (hU_le.trans (le_of_lt hγ_lt))).trans (by simp)
        have hV2 : v13 (V ^ 2) ≤ γ := by rw [map_pow, sq]; exact (mul_le_mul' hV_le (hV_le.trans (le_of_lt hγ_lt))).trans (by simp)
        have hV3 : v13 (V ^ 3) ≤ γ := by rw [map_pow, pow_succ]; exact (mul_le_mul' (by simpa [map_pow] using hV2) (hV_le.trans (le_of_lt hγ_lt))).trans (by simp)
        refine Valuation.map_add_lt v13 (by exact_mod_cast hsq (-106) U hU_le) ?_
        refine Valuation.map_add_lt v13 (Valuation.map_sub_lt v13 (Valuation.map_sub_lt v13 (Valuation.map_sub_lt v13
          (Valuation.map_sub_lt v13 (Valuation.map_add_lt v13 (Valuation.map_add_lt v13 (Valuation.map_add_lt v13
            (Valuation.map_sub_lt v13 (Valuation.map_sub_lt v13
              (by simpa [pow_succ, mul_comm] using hcube 1 U (U ^ 2) hU_le hU2)
              (by simpa using hcube 1 (U ^ 2) (V ^ 2) hU2 hV2))
              (by simpa [mul_assoc] using hcube 34 (U ^ 2) V hU2 hV_le))
            (by simpa [mul_assoc] using hcube 9 U (V ^ 3) hU_le hV3))
            (by simpa [mul_assoc] using hcube 245 U (V ^ 2) hU_le hV2))
            (by simpa [mul_assoc] using hcube 949 U V hU_le hV_le))
          (by simpa [show ((13 * (2 : ℤ) : ℤ) : Qbar) = (26 : Qbar) by norm_num] using h13x 2 U hU_le))
          (by simpa [show V ^ 4 = V ^ 2 * V ^ 2 by ring, mul_assoc] using hcube 20 (V ^ 2) (V ^ 2) hV2 hV2))
          (by simpa [pow_succ, mul_assoc, mul_comm V (V ^ 2)] using hcube 494 V (V ^ 2) hV_le hV2))
          (by simpa [sq, mul_assoc] using hcube 1937 V V hV_le hV_le))
          (by simpa [show ((13 * (117 : ℤ) : ℤ) : Qbar) = (1521 : Qbar) by norm_num] using h13x 117 V hV_le)
      have heq : (3965 : Qbar) = -((-106) * U ^ 2 + (U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V +
          9 * U * V ^ 3 + 245 * U * V ^ 2 + 949 * U * V - 26 * U - 20 * V ^ 4 -
          494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V)) := by linear_combination hfUV
      have h1 : γ < γ := by
        calc γ = v13 (3965 : Qbar) := hv3965.symm
          _ = v13 (-((-106) * U ^ 2 + (U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V +
                9 * U * V ^ 3 + 245 * U * V ^ 2 + 949 * U * V - 26 * U - 20 * V ^ 4 -
                494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V))) := congrArg v13 heq
          _ = v13 ((-106) * U ^ 2 + (U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V +
                9 * U * V ^ 3 + 245 * U * V ^ 2 + 949 * U * V - 26 * U - 20 * V ^ 4 -
                494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V)) := v13.map_neg _
          _ < γ := hrest_lt
      exact lt_irrefl _ h1
    have hV_le_U : v13 V ≤ v13 U := hV_le_max.trans (max_le (le_of_lt hγ_lt_U) le_rfl)
    set T := max (v13 U ^ 3) (γ * v13 U)
    have htail_T : v13 (U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V + 9 * U * V ^ 3 + 245 * U * V ^ 2 +
        949 * U * V - 26 * U - 20 * V ^ 4 - 494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V) ≤ T := by
      have hdeg3 : ∀ (n : ℤ) (x y z : Qbar), v13 x ≤ v13 U → v13 y ≤ v13 U → v13 z ≤ v13 U →
          v13 ((n : Qbar) * x * y * z) ≤ T := fun n x y z hx hy hz => by
        rw [map_mul, map_mul, map_mul]
        calc v13 (n : Qbar) * v13 x * v13 y * v13 z ≤ 1 * v13 U * v13 U * v13 U :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (hv_int_le n) hx) hy) hz
          _ = v13 U ^ 3 := by rw [one_mul, pow_succ, sq]
          _ ≤ T := le_max_left _ _
      have hdeg4 : ∀ (n : ℤ) (w1 x y z : Qbar), v13 w1 ≤ v13 U → v13 x ≤ v13 U → v13 y ≤ v13 U → v13 z ≤ v13 U →
          v13 ((n : Qbar) * w1 * x * y * z) ≤ T := fun n w1 x y z hw hx hy hz => by
        have h1 : v13 (w1 * x) ≤ v13 U := by
          rw [map_mul]; calc v13 w1 * v13 x ≤ v13 U * 1 := mul_le_mul' hw (hx.trans (le_of_lt hUlt))
            _ = v13 U := mul_one _
        simpa [mul_assoc] using hdeg3 n (w1 * x) y z h1 hy hz
      have h13_1 : ∀ (n : ℤ) (x : Qbar), v13 x ≤ v13 U → v13 (((13 * n : ℤ) : Qbar) * x) ≤ T := fun n x hx => by
        rw [map_mul]
        exact (mul_le_mul' (hv_13_mul n) hx).trans (le_max_right _ _)
      have hUV_le : v13 (U * V) ≤ v13 U := by
        rw [map_mul]; calc v13 U * v13 V ≤ v13 U * 1 := mul_le_mul_of_nonneg_left (le_of_lt hVlt) zero_le
          _ = v13 U := mul_one _
      have hV2_le : v13 (V ^ 2) ≤ v13 U := by
        rw [map_pow, sq]; calc v13 V * v13 V ≤ v13 U * 1 := mul_le_mul' hV_le_U (le_of_lt hVlt)
          _ = v13 U := mul_one _
      have hV3_le : v13 (V ^ 3) ≤ v13 U := by
        rw [map_pow, pow_succ]; calc v13 V ^ 2 * v13 V ≤ v13 U * 1 := mul_le_mul' (by simpa [map_pow] using hV2_le) (le_of_lt hVlt)
          _ = v13 U := mul_one _
      have hadd := fun {x y : Qbar} (hx : v13 x ≤ T) (hy : v13 y ≤ T) =>
        (v13.map_add x y).trans (max_le hx hy)
      have hsub := fun {x y : Qbar} (hx : v13 x ≤ T) (hy : v13 y ≤ T) =>
        (v13_sub_le_max x y).trans (max_le hx hy)
      exact hadd (hsub (hsub (hsub (hsub (hadd (hadd (hadd (hsub (hsub
        (by rw [show U ^ 3 = ((1 : ℤ) : Qbar) * U * U * U by push_cast; ring]; exact hdeg3 1 U U U le_rfl le_rfl le_rfl)
        (by rw [show U ^ 2 * V ^ 2 = ((1 : ℤ) : Qbar) * U * U * V * V by push_cast; ring]; exact hdeg4 1 U U V V le_rfl le_rfl hV_le_U hV_le_U))
        (by rw [show (34 : Qbar) * U ^ 2 * V = ((34 : ℤ) : Qbar) * U * U * V by push_cast; ring]; exact hdeg3 34 U U V le_rfl le_rfl hV_le_U))
        (by rw [show (9 : Qbar) * U * V ^ 3 = ((9 : ℤ) : Qbar) * U * V * V * V by push_cast; ring]; exact hdeg4 9 U V V V le_rfl hV_le_U hV_le_U hV_le_U))
        (by rw [show (245 : Qbar) * U * V ^ 2 = ((245 : ℤ) : Qbar) * U * V * V by push_cast; ring]; exact hdeg3 245 U V V le_rfl hV_le_U hV_le_U))
        (by rw [show (949 : Qbar) * U * V = ((13 * (73 : ℤ) : ℤ) : Qbar) * (U * V) by push_cast; ring]; exact h13_1 73 (U * V) hUV_le))
        (by rw [show (26 : Qbar) * U = ((13 * (2 : ℤ) : ℤ) : Qbar) * U by push_cast; ring]; exact h13_1 2 U le_rfl))
        (by rw [show (20 : Qbar) * V ^ 4 = ((20 : ℤ) : Qbar) * V * V * V * V by push_cast; ring]; exact hdeg4 20 V V V V hV_le_U hV_le_U hV_le_U hV_le_U))
        (by rw [show (494 : Qbar) * V ^ 3 = ((13 * (38 : ℤ) : ℤ) : Qbar) * V ^ 3 by push_cast; ring]; exact h13_1 38 (V ^ 3) hV3_le))
        (by rw [show (1937 : Qbar) * V ^ 2 = ((13 * (149 : ℤ) : ℤ) : Qbar) * V ^ 2 by push_cast; ring]; exact h13_1 149 (V ^ 2) hV2_le))
        (by rw [show (1521 : Qbar) * V = ((13 * (117 : ℤ) : ℤ) : Qbar) * V by push_cast; ring]; exact h13_1 117 V hV_le_U)
    have hrem_eq : (-106 : Qbar) * U ^ 2 + 3965 = -(U ^ 3 - U ^ 2 * V ^ 2 - 34 * U ^ 2 * V +
        9 * U * V ^ 3 + 245 * U * V ^ 2 + 949 * U * V - 26 * U - 20 * V ^ 4 -
        494 * V ^ 3 - 1937 * V ^ 2 + 1521 * V) := by linear_combination hfUV
    have hrem_T : v13 ((-106 : Qbar) * U ^ 2 + 3965) ≤ T := by rw [hrem_eq, v13.map_neg]; exact htail_T
    have hT_lt : T < max γ (v13 U ^ 2) := by
      refine max_lt ?_ ?_
      · have hU_pos : 0 < v13 U := lt_trans hγ_pos hγ_lt_U
        calc v13 U ^ 3 = v13 U ^ 2 * v13 U := pow_succ _ 2
          _ < v13 U ^ 2 * 1 := mul_lt_mul_of_pos_left hUlt (pow_pos hU_pos 2)
          _ = v13 U ^ 2 := mul_one _
          _ ≤ max γ (v13 U ^ 2) := le_max_right _ _
      · calc γ * v13 U < γ * 1 := mul_lt_mul_of_pos_left hUlt hγ_pos
          _ = γ := mul_one _
          _ ≤ max γ (v13 U ^ 2) := le_max_left _ _
    have hv3965 : v13 (3965 : Qbar) = γ := by
      rw [show (3965 : Qbar) = (13 : Qbar) * ((305 : ℤ) : Qbar) by norm_num, map_mul,
        v13_intCast_eq_one (by decide), mul_one]
    have hv106 : v13 ((-106 : Qbar) * U ^ 2) = v13 U ^ 2 := by
      rw [map_mul, show (-106 : Qbar) = ((-106 : ℤ) : Qbar) by norm_num,
        v13_intCast_eq_one (by decide), one_mul, map_pow]
    have hU2_eq : v13 U ^ 2 = γ := by
      rcases lt_trichotomy γ (v13 U ^ 2) with hlt | heq | hgt
      · have hmax : max γ (v13 U ^ 2) = v13 U ^ 2 := max_eq_right (le_of_lt hlt)
        have hv : v13 ((-106 : Qbar) * U ^ 2 + 3965) = v13 U ^ 2 := by
          rw [Valuation.map_add_eq_of_lt_left v13 (by rw [hv3965, hv106]; exact hlt), hv106]
        exact absurd (lt_of_le_of_lt (hv ▸ hrem_T) (hmax ▸ hT_lt)) (lt_irrefl _)
      · exact heq.symm
      · have hmax : max γ (v13 U ^ 2) = γ := max_eq_left (le_of_lt hgt)
        have hv : v13 ((-106 : Qbar) * U ^ 2 + 3965) = γ := by
          rw [add_comm, Valuation.map_add_eq_of_lt_left v13 (by rw [hv3965, hv106]; exact hgt), hv3965]
        exact absurd (lt_of_le_of_lt (hv ▸ hrem_T) (hmax ▸ hT_lt)) (lt_irrefl _)
    have hT_sq : T ^ 2 ≤ γ ^ 3 := by
      have h1 : (v13 U ^ 3) ^ 2 = γ ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, hU2_eq]
      have h2 : (γ * v13 U) ^ 2 = γ ^ 3 := by rw [mul_pow, hU2_eq, ← pow_succ]
      rcases le_total (v13 U ^ 3) (γ * v13 U) with hle | hle
      · rw [show T = γ * v13 U from max_eq_right hle, h2]
      · rw [show T = v13 U ^ 3 from max_eq_left hle, h1]
    exact ⟨hU2_eq, hV_le_U, (pow_le_pow_left' hrem_T 2).trans hT_sq⟩
  · -- Part (2)
    intro a1 b1 a2 b2 hQ1 hQ2 hC1 hC2 hU1_sq hV1_le hU2_sq hV2_le hdU_lt
    set U1 := a1 + 4 * b1 - 50; set V1 := b1 - 11; set t1 := U1 - 4 * V1
    set U2 := a2 + 4 * b2 - 50; set V2 := b2 - 11; set t2 := U2 - 4 * V2
    have hU1_lt : v13 U1 < 1 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (hU1_sq ▸ one_le_pow₀ hge) hγ_lt
    have hU2_lt : v13 U2 < 1 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (hU2_sq ▸ one_le_pow₀ hge) hγ_lt
    have hV1_lt : v13 V1 < 1 := lt_of_le_of_lt hV1_le hU1_lt
    have hV2_lt : v13 V2 < 1 := lt_of_le_of_lt hV2_le hU2_lt
    have hU_eq_U : v13 U1 = v13 U2 := by
      rcases lt_trichotomy (v13 U1) (v13 U2) with hlt | heq | hgt
      · exfalso
        have hlt2 : v13 U1 ^ 2 < v13 U2 ^ 2 := by
          rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
        rw [hU1_sq, hU2_sq] at hlt2; exact lt_irrefl _ hlt2
      · exact heq
      · exfalso
        have hlt2 : v13 U2 ^ 2 < v13 U1 ^ 2 := by
          rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
        rw [hU1_sq, hU2_sq] at hlt2; exact lt_irrefl _ hlt2
    have ht1_lt : v13 t1 < 1 := Valuation.map_sub_lt v13 hU1_lt (by
      rw [map_mul]; calc v13 4 * v13 V1 ≤ 1 * v13 V1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hv_int_le 4) zero_le
        _ = v13 V1 := one_mul _
        _ < 1 := hV1_lt)
    have ht2_lt : v13 t2 < 1 := Valuation.map_sub_lt v13 hU2_lt (by
      rw [map_mul]; calc v13 4 * v13 V2 ≤ 1 * v13 V2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hv_int_le 4) zero_le
        _ = v13 V2 := one_mul _
        _ < 1 := hV2_lt)
    have hdiff_C : ∃ EU EV : Qbar,
        evalV 3 CQ a2 b2 1 - evalV 3 CQ a1 b1 1 = (U2 - U1) * EU + (V2 - V1) * EV ∧
        v13 EU ≤ 1 ∧ v13 EV = 1 := by
      have hmon : ∀ m : ReducedMon 3, ∃ (eU eV : Qbar),
          (6 + t2) ^ m.1.1 * (11 + V2) ^ m.1.2.1 - (6 + t1) ^ m.1.1 * (11 + V1) ^ m.1.2.1 =
            (U2 - U1) * eU + (V2 - V1) * eV ∧
          v13 eU ≤ 1 ∧
          v13 (eV - ((m.1.2.1 : Qbar) * 6 ^ m.1.1 * 11 ^ (m.1.2.1 - 1) -
            4 * (m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ m.1.2.1)) < 1 := by
        intro m
        have hm1 : m.1.1 ≤ 3 := by have := m.2.1; omega
        have hm2 : m.1.2.1 ≤ 3 := by have := m.2.1; omega
        obtain ⟨r1, hr1_eq, hr1_le⟩ := hpow_diff m.1.1 hm1 6 t1 t2 (by exact_mod_cast hv_int_le 6) ht1_lt ht2_lt
        obtain ⟨r2, hr2_eq, hr2_le⟩ := hpow_diff m.1.2.1 hm2 11 V1 V2 (by exact_mod_cast hv_int_le 11) hV1_lt hV2_lt
        let dA := (m.1.1 : Qbar) * (6 : Qbar) ^ (m.1.1 - 1) + r1
        let dB := (m.1.2.1 : Qbar) * (11 : Qbar) ^ (m.1.2.1 - 1) + r2
        let eU := dA * (11 + V2) ^ m.1.2.1
        let eV := (6 + t1) ^ m.1.1 * dB - 4 * dA * (11 + V2) ^ m.1.2.1
        refine ⟨eU, eV, ?_, ?_, ?_⟩
        · have ht_sub : t2 - t1 = (U2 - U1) - 4 * (V2 - V1) := by dsimp only [t1, t2]; ring
          have hid : (6 + t2) ^ m.1.1 * (11 + V2) ^ m.1.2.1 - (6 + t1) ^ m.1.1 * (11 + V1) ^ m.1.2.1 =
              ((6 + t2) ^ m.1.1 - (6 + t1) ^ m.1.1) * (11 + V2) ^ m.1.2.1 +
              (6 + t1) ^ m.1.1 * ((11 + V2) ^ m.1.2.1 - (11 + V1) ^ m.1.2.1) := by ring
          rw [hid, hr1_eq, hr2_eq, ht_sub]; dsimp only [eU, eV, dA, dB]; ring
        · have h6p : v13 ((6 : Qbar) ^ (m.1.1 - 1)) ≤ 1 := by rw [map_pow]; exact pow_le_one' (by exact_mod_cast hv_int_le 6) _
          have hdA : v13 dA ≤ 1 := (v13.map_add _ _).trans (max_le
            (by rw [map_mul]; exact (mul_le_mul' (by exact_mod_cast hv_int_le m.1.1) h6p).trans (by simp))
            (hr1_le.trans (le_of_lt (max_lt ht1_lt ht2_lt))))
          have h11V2 : v13 ((11 + V2) ^ m.1.2.1) ≤ 1 := by
            rw [map_pow]; exact pow_le_one' ((v13.map_add _ _).trans
              (max_le (by exact_mod_cast hv_int_le 11) (le_of_lt hV2_lt))) _
          rw [map_mul]; exact (mul_le_mul' hdA h11V2).trans (by simp)
        · have h6t1 : v13 ((6 + t1) ^ m.1.1 - (6 : Qbar) ^ m.1.1) < 1 := by
            have := hpow_diff m.1.1 hm1 6 0 t1 (by exact_mod_cast hv_int_le 6) (by simp) ht1_lt
            rcases this with ⟨r0, hr0, hr0_le⟩
            have h1 : (6 + t1) ^ m.1.1 - (6 : Qbar) ^ m.1.1 = t1 * ((m.1.1 : Qbar) * (6 : Qbar) ^ (m.1.1 - 1) + r0) := by
              simpa using hr0
            rw [h1, map_mul]
            have hfac : v13 ((m.1.1 : Qbar) * (6 : Qbar) ^ (m.1.1 - 1) + r0) ≤ 1 :=
              (v13.map_add _ _).trans (max_le
                (by rw [map_mul, map_pow]; exact (mul_le_mul' (by exact_mod_cast hv_int_le m.1.1)
                  (pow_le_one' (by exact_mod_cast hv_int_le 6) _)).trans (by simp))
                (hr0_le.trans (by simp [le_of_lt ht1_lt])))
            exact (mul_le_mul_of_nonneg_left hfac zero_le).trans_lt (by simpa using ht1_lt)
          have h11V2 : v13 ((11 + V2) ^ m.1.2.1 - (11 : Qbar) ^ m.1.2.1) < 1 := by
            have := hpow_diff m.1.2.1 hm2 11 0 V2 (by exact_mod_cast hv_int_le 11) (by simp) hV2_lt
            rcases this with ⟨r0, hr0, hr0_le⟩
            have h1 : (11 + V2) ^ m.1.2.1 - (11 : Qbar) ^ m.1.2.1 =
                V2 * ((m.1.2.1 : Qbar) * (11 : Qbar) ^ (m.1.2.1 - 1) + r0) := by simpa using hr0
            rw [h1, map_mul]
            have hfac : v13 ((m.1.2.1 : Qbar) * (11 : Qbar) ^ (m.1.2.1 - 1) + r0) ≤ 1 :=
              (v13.map_add _ _).trans (max_le
                (by rw [map_mul, map_pow]; exact (mul_le_mul' (by exact_mod_cast hv_int_le m.1.2.1)
                  (pow_le_one' (by exact_mod_cast hv_int_le 11) _)).trans (by simp))
                (hr0_le.trans (by simp [le_of_lt hV2_lt])))
            exact (mul_le_mul_of_nonneg_left hfac zero_le).trans_lt (by simpa using hV2_lt)
          have hdiff_id : eV - ((m.1.2.1 : Qbar) * 6 ^ m.1.1 * 11 ^ (m.1.2.1 - 1) -
              4 * (m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ m.1.2.1) =
              ((6 + t1) ^ m.1.1 - 6 ^ m.1.1) * dB + 6 ^ m.1.1 * r2 -
              4 * ((m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * ((11 + V2) ^ m.1.2.1 - 11 ^ m.1.2.1) +
                r1 * (11 + V2) ^ m.1.2.1) := by dsimp only [eV, dA, dB]; ring
          rw [hdiff_id]
          have hle1_dB : v13 dB ≤ 1 := (v13.map_add _ _).trans (max_le
            (by rw [map_mul, map_pow]; exact (mul_le_mul' (by exact_mod_cast hv_int_le m.1.2.1)
              (pow_le_one' (by exact_mod_cast hv_int_le 11) _)).trans (by simp))
            (hr2_le.trans (le_of_lt (max_lt hV1_lt hV2_lt))))
          have hle1_11V2 : v13 ((11 + V2) ^ m.1.2.1) ≤ 1 := by
            rw [map_pow]; exact pow_le_one' ((v13.map_add _ _).trans
              (max_le (by exact_mod_cast hv_int_le 11) (le_of_lt hV2_lt))) _
          have h6p : v13 ((6 : Qbar) ^ m.1.1) ≤ 1 := by rw [map_pow]; exact pow_le_one' (by exact_mod_cast hv_int_le 6) _
          have h6p' : v13 ((6 : Qbar) ^ (m.1.1 - 1)) ≤ 1 := by rw [map_pow]; exact pow_le_one' (by exact_mod_cast hv_int_le 6) _
          have htA : v13 (((6 + t1) ^ m.1.1 - 6 ^ m.1.1) * dB) < 1 := by
            rw [map_mul]; exact (mul_le_mul_of_nonneg_left hle1_dB zero_le).trans_lt (by simpa using h6t1)
          have htB : v13 ((6 : Qbar) ^ m.1.1 * r2) < 1 := by
            rw [map_mul]; exact (mul_le_mul_of_nonneg_right h6p zero_le).trans_lt
              (by simpa using lt_of_le_of_lt hr2_le (max_lt hV1_lt hV2_lt))
          have htC1 : v13 ((m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * ((11 + V2) ^ m.1.2.1 - 11 ^ m.1.2.1)) < 1 := by
            have hcoeff : v13 (m.1.1 : Qbar) * v13 ((6 : Qbar) ^ (m.1.1 - 1)) ≤ 1 :=
              (mul_le_mul' (by exact_mod_cast hv_int_le m.1.1) h6p').trans (by simp)
            rw [map_mul, map_mul]
            calc v13 (m.1.1 : Qbar) * v13 (6 ^ (m.1.1 - 1)) * v13 ((11 + V2) ^ m.1.2.1 - 11 ^ m.1.2.1)
                ≤ 1 * v13 ((11 + V2) ^ m.1.2.1 - 11 ^ m.1.2.1) := mul_le_mul_of_nonneg_right hcoeff zero_le
              _ < 1 := by simpa using h11V2
          have htC2 : v13 (r1 * (11 + V2) ^ m.1.2.1) < 1 := by
            rw [map_mul]; exact (mul_le_mul_of_nonneg_left hle1_11V2 zero_le).trans_lt
              (by simpa using lt_of_le_of_lt hr1_le (max_lt ht1_lt ht2_lt))
          refine Valuation.map_sub_lt v13 (Valuation.map_add_lt v13 htA htB) ?_
          rw [map_mul]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hv_int_le 4) zero_le).trans_lt
            (by simpa using Valuation.map_add_lt v13 htC1 htC2)
      choose eU eV hmon_eq hmon_U hmon_V using hmon
      refine ⟨∑ m : ReducedMon 3, (C m : Qbar) * eU m, ∑ m : ReducedMon 3, (C m : Qbar) * eV m, ?_, ?_, ?_⟩
      · have ha1 : a1 = 6 + t1 := by dsimp only [t1, U1, V1]; ring
        have hb1 : b1 = 11 + V1 := by dsimp only [V1]; ring
        have ha2 : a2 = 6 + t2 := by dsimp only [t2, U2, V2]; ring
        have hb2 : b2 = 11 + V2 := by dsimp only [V2]; ring
        rw [ha1, hb1, ha2, hb2]
        simp only [evalV, CQ, mapV, eq_intCast, one_pow, mul_one, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have h1 := hmon_eq m; linear_combination (C m : Qbar) * h1
      · refine v13_sum_le _ _ fun m _ => ?_
        rw [map_mul]; exact (mul_le_mul' (hv_int_le (C m)) (hmon_U m)).trans (by simp)
      · have hsub_lt : v13 ((∑ m : ReducedMon 3, (C m : Qbar) * eV m) - ((psiTan C : ℤ) : Qbar)) < 1 := by
          have heq_sub : (∑ m : ReducedMon 3, (C m : Qbar) * eV m) - ((psiTan C : ℤ) : Qbar) =
              ∑ m : ReducedMon 3, (C m : Qbar) *
                (eV m - ((m.1.2.1 : Qbar) * 6 ^ m.1.1 * 11 ^ (m.1.2.1 - 1) -
                  4 * (m.1.1 : Qbar) * 6 ^ (m.1.1 - 1) * 11 ^ m.1.2.1)) := by
            rw [hpsi_eq]; simp only [evalDx, evalDy, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
              Int.cast_sum, Int.cast_pow, Int.cast_natCast, one_pow, mul_one, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [heq_sub]
          refine v13_sum_lt _ _ zero_lt_one fun m _ => ?_
          rw [map_mul]; exact (mul_le_mul_of_nonneg_right (hv_int_le (C m)) zero_le).trans_lt (by simpa using hmon_V m)
        have hEV_eq : (∑ m : ReducedMon 3, (C m : Qbar) * eV m) =
            ((psiTan C : ℤ) : Qbar) + ((∑ m : ReducedMon 3, (C m : Qbar) * eV m) - ((psiTan C : ℤ) : Qbar)) := by ring
        rw [hEV_eq, Valuation.map_add_eq_of_lt_left v13 (hv_psi.symm ▸ hsub_lt), hv_psi]
    obtain ⟨EU, EV, hCdiff, hEU_le, hEV_eq1⟩ := hdiff_C
    have hdV_le_dU : v13 (V2 - V1) ≤ v13 (U2 - U1) := by
      have h0 : (U2 - U1) * EU + (V2 - V1) * EV = 0 := by rw [← hCdiff, hC2, hC1, sub_self]
      have heq : (V2 - V1) * EV = -((U2 - U1) * EU) := by linear_combination h0
      have hv := congrArg v13 heq
      rw [map_mul, hEV_eq1, mul_one, v13.map_neg, map_mul] at hv
      rw [hv]; exact (mul_le_mul_of_nonneg_left hEU_le zero_le).trans (by simp)
    let A : Qbar := U1 ^ 2 + U1 * U2 - U1 * V2 ^ 2 - 34 * U1 * V2 - 106 * U1 + U2 ^ 2 -
        U2 * V2 ^ 2 - 34 * U2 * V2 - 106 * U2 + 9 * V2 ^ 3 + 245 * V2 ^ 2 + 949 * V2 - 26
    let B : Qbar := -U1 ^ 2 * V1 - U1 ^ 2 * V2 - 34 * U1 ^ 2 + 9 * U1 * V1 ^ 2 + 9 * U1 * V1 * V2 +
        245 * U1 * V1 + 9 * U1 * V2 ^ 2 + 245 * U1 * V2 + 949 * U1 - 20 * V1 ^ 3 - 20 * V1 ^ 2 * V2 -
        494 * V1 ^ 2 - 20 * V1 * V2 ^ 2 - 494 * V1 * V2 - 1937 * V1 - 20 * V2 ^ 3 - 494 * V2 ^ 2 -
        1937 * V2 + 1521
    have hAB_zero : (U2 - U1) * A + (V2 - V1) * B = 0 := by
      have ha1 : a1 = 6 + U1 - 4 * V1 := by dsimp only [U1, V1]; ring
      have hb1 : b1 = 11 + V1 := by dsimp only [V1]; ring
      have ha2 : a2 = 6 + U2 - 4 * V2 := by dsimp only [U2, V2]; ring
      have hb2 : b2 = 11 + V2 := by dsimp only [V2]; ring
      rw [ha1, hb1] at hQ1; rw [ha2, hb2] at hQ2
      unfold qfPoly at hQ1 hQ2
      dsimp only [A, B]; linear_combination hQ2 - hQ1
    have hγ_lt_U1 : γ < v13 U1 := by
      by_contra hge; push Not at hge
      have hsq : v13 U1 ^ 2 ≤ γ ^ 2 := pow_le_pow_left' hge 2
      rw [hU1_sq] at hsq
      have hlt2 : γ ^ 2 < γ := by rw [sq]; calc γ * γ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
        _ = γ := mul_one _
      exact not_lt_of_ge hsq hlt2
    have hV2_le1 : v13 V2 ≤ v13 U1 := hU_eq_U ▸ hV2_le
    have hq2 : ∀ (n : ℤ) (x y : Qbar), v13 x ≤ v13 U1 → v13 y ≤ v13 U1 → v13 ((n : Qbar) * x * y) ≤ γ := by
      intro n x y hx hy; rw [map_mul, map_mul, ← hU1_sq, sq]
      exact (mul_le_mul' (mul_le_mul' (hv_int_le n) hx) hy).trans (by rw [one_mul])
    have hq3 : ∀ (n : ℤ) (x y z : Qbar), v13 x ≤ v13 U1 → v13 y ≤ v13 U1 → v13 z ≤ v13 U1 →
        v13 ((n : Qbar) * x * y * z) ≤ γ := fun n x y z hx hy hz => by
      have hyz : v13 (y * z) ≤ v13 U1 := by
        rw [map_mul]; exact (mul_le_mul' hy (hz.trans (le_of_lt hU1_lt))).trans (by rw [mul_one])
      simpa [mul_assoc] using hq2 n x (y * z) hx hyz
    have h13_le : ∀ (n : ℤ) (x : Qbar), v13 x ≤ 1 → v13 (((13 * n : ℤ) : Qbar) * x) ≤ γ := fun n x hx => by
      rw [map_mul]; exact (mul_le_mul' (hv_13_mul n) hx).trans (by rw [mul_one])
    have hB_le : v13 B ≤ γ := by
      have ha := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
        (v13.map_add x y).trans (max_le hx hy)
      have hs := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
        (v13_sub_le_max x y).trans (max_le hx hy)
      dsimp only [B]
      exact ha (hs (hs (hs (hs (hs (hs (hs (hs (hs (ha (ha (ha (ha (ha (ha (hs (hs
        (by simpa [sq, mul_assoc] using hq3 (-1) U1 U1 V1 le_rfl le_rfl hV1_le)
        (by simpa [sq, mul_assoc] using hq3 1 U1 U1 V2 le_rfl le_rfl hV2_le1))
        (by simpa [sq, mul_assoc] using hq2 34 U1 U1 le_rfl le_rfl))
        (by simpa [sq, mul_assoc] using hq3 9 U1 V1 V1 le_rfl hV1_le hV1_le))
        (by simpa [mul_assoc] using hq3 9 U1 V1 V2 le_rfl hV1_le hV2_le1))
        (by simpa [mul_assoc] using hq2 245 U1 V1 le_rfl hV1_le))
        (by simpa [sq, mul_assoc] using hq3 9 U1 V2 V2 le_rfl hV2_le1 hV2_le1))
        (by simpa [mul_assoc] using hq2 245 U1 V2 le_rfl hV2_le1))
        (by simpa [show ((13 * (73 : ℤ) : ℤ) : Qbar) = (949 : Qbar) by norm_num] using h13_le 73 U1 (le_of_lt hU1_lt)))
        (by rw [show (20 : Qbar) * V1 ^ 3 = ((20 : ℤ) : Qbar) * V1 * V1 * V1 by push_cast; ring]; exact hq3 20 V1 V1 V1 hV1_le hV1_le hV1_le))
        (by simpa [sq, mul_assoc] using hq3 20 V1 V1 V2 hV1_le hV1_le hV2_le1))
        (by simpa [sq, mul_assoc] using hq2 494 V1 V1 hV1_le hV1_le))
        (by simpa [sq, mul_assoc] using hq3 20 V1 V2 V2 hV1_le hV2_le1 hV2_le1))
        (by simpa [mul_assoc] using hq2 494 V1 V2 hV1_le hV2_le1))
        (by simpa [show ((13 * (149 : ℤ) : ℤ) : Qbar) = (1937 : Qbar) by norm_num] using h13_le 149 V1 (le_of_lt hV1_lt)))
        (by rw [show (20 : Qbar) * V2 ^ 3 = ((20 : ℤ) : Qbar) * V2 * V2 * V2 by push_cast; ring]; exact hq3 20 V2 V2 V2 hV2_le1 hV2_le1 hV2_le1))
        (by simpa [sq, mul_assoc] using hq2 494 V2 V2 hV2_le1 hV2_le1))
        (by simpa [show ((13 * (149 : ℤ) : ℤ) : Qbar) = (1937 : Qbar) by norm_num] using h13_le 149 V2 (le_of_lt hV2_lt)))
        (by simpa [show ((13 * (117 : ℤ) : ℤ) : Qbar) = (1521 : Qbar) by norm_num] using h13_le 117 1 (by simp))
    have hA_val : v13 A = v13 U1 := by
      have hA_split : A = (-106 : Qbar) * (U1 + U2) +
          (U1 ^ 2 + U1 * U2 - U1 * V2 ^ 2 - 34 * U1 * V2 + U2 ^ 2 - U2 * V2 ^ 2 - 34 * U2 * V2 +
            9 * V2 ^ 3 + 245 * V2 ^ 2 + 949 * V2 - 26) := by dsimp only [A]; ring
      have hU12 : v13 (U1 + U2) = v13 U1 := by
        have h2U1 : v13 ((2 : Qbar) * U1) = v13 U1 := by
          rw [map_mul, show (2 : Qbar) = ((2 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul]
        have hsum : U1 + U2 = (2 : Qbar) * U1 + (U2 - U1) := by ring
        rw [hsum, Valuation.map_add_eq_of_lt_left v13 (by rw [h2U1]; exact hdU_lt), h2U1]
      have hlead : v13 ((-106 : Qbar) * (U1 + U2)) = v13 U1 := by
        rw [map_mul, show (-106 : Qbar) = ((-106 : ℤ) : Qbar) by norm_num,
          v13_intCast_eq_one (by decide), one_mul, hU12]
      have htail_γ : v13 (U1 ^ 2 + U1 * U2 - U1 * V2 ^ 2 - 34 * U1 * V2 + U2 ^ 2 - U2 * V2 ^ 2 -
          34 * U2 * V2 + 9 * V2 ^ 3 + 245 * V2 ^ 2 + 949 * V2 - 26) ≤ γ := by
        have ha := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
          (v13.map_add x y).trans (max_le hx hy)
        have hs := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
          (v13_sub_le_max x y).trans (max_le hx hy)
        exact hs (ha (ha (ha (hs (hs (ha (hs (hs (ha
          (by simpa [sq] using hq2 1 U1 U1 le_rfl le_rfl)
          (by simpa using hq2 1 U1 U2 le_rfl (le_of_eq hU_eq_U.symm)))
          (by simpa [sq, mul_assoc] using hq3 1 U1 V2 V2 le_rfl hV2_le1 hV2_le1))
          (by simpa [mul_assoc] using hq2 34 U1 V2 le_rfl hV2_le1))
          (by simpa [sq] using hq2 1 U2 U2 (le_of_eq hU_eq_U.symm) (le_of_eq hU_eq_U.symm)))
          (by simpa [sq, mul_assoc] using hq3 1 U2 V2 V2 (le_of_eq hU_eq_U.symm) hV2_le1 hV2_le1))
          (by simpa [mul_assoc] using hq2 34 U2 V2 (le_of_eq hU_eq_U.symm) hV2_le1))
          (by rw [show (9 : Qbar) * V2 ^ 3 = ((9 : ℤ) : Qbar) * V2 * V2 * V2 by push_cast; ring]; exact hq3 9 V2 V2 V2 hV2_le1 hV2_le1 hV2_le1))
          (by simpa [sq, mul_assoc] using hq2 245 V2 V2 hV2_le1 hV2_le1))
          (by simpa [show ((13 * (73 : ℤ) : ℤ) : Qbar) = (949 : Qbar) by norm_num] using h13_le 73 V2 (le_of_lt hV2_lt)))
          (by simpa [show ((13 * (2 : ℤ) : ℤ) : Qbar) = (26 : Qbar) by norm_num] using h13_le 2 1 (by simp))
      rw [hA_split, Valuation.map_add_eq_of_lt_left v13 (by rw [hlead]; exact lt_of_le_of_lt htail_γ hγ_lt_U1), hlead]
    have hU_eq : U2 = U1 := by
      by_contra hne
      have hdU_pos : 0 < v13 (U2 - U1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v13).mpr (sub_ne_zero.mpr hne))
      have heq : (U2 - U1) * A = -((V2 - V1) * B) := by linear_combination hAB_zero
      have h1 : v13 (U2 - U1) * v13 U1 = v13 (V2 - V1) * v13 B := by
        have := congrArg v13 heq
        rwa [map_mul, hA_val, v13.map_neg, map_mul] at this
      have hlt : v13 (V2 - V1) * v13 B < v13 (U2 - U1) * v13 U1 := by
        calc v13 (V2 - V1) * v13 B ≤ v13 (U2 - U1) * γ := mul_le_mul' hdV_le_dU hB_le
          _ < v13 (U2 - U1) * v13 U1 := mul_lt_mul_of_pos_left hγ_lt_U1 hdU_pos
      exact ne_of_lt hlt h1.symm
    have hV_eq : V2 = V1 := by
      rw [hU_eq, sub_self, map_zero] at hdV_le_dU
      have hv0 : v13 (V2 - V1) = 0 := le_antisymm hdV_le_dU zero_le
      exact sub_eq_zero.mp ((Valuation.zero_iff v13).mp hv0)
    have hb_eq : b2 = b1 := by dsimp only [V1, V2] at hV_eq; linear_combination hV_eq
    have ha_eq : a2 = a1 := by dsimp only [U1, U2] at hU_eq; linear_combination hU_eq - 4 * hb_eq
    exact ⟨ha_eq, hb_eq⟩
  · -- Part (3)
    intro a b _ hU_sq hV_le
    set U := a + 4 * b - 50; set V := b - 11; set t := U - 4 * V
    have hU_lt : v13 U < 1 := by
      by_contra hge; push Not at hge; exact not_lt_of_ge (hU_sq ▸ one_le_pow₀ hge) hγ_lt
    have hV_lt : v13 V < 1 := lt_of_le_of_lt hV_le hU_lt
    have hγ_lt_U : γ < v13 U := by
      by_contra hge; push Not at hge
      have hsq : v13 U ^ 2 ≤ γ ^ 2 := pow_le_pow_left' hge 2
      rw [hU_sq] at hsq
      have hlt2 : γ ^ 2 < γ := by rw [sq]; calc γ * γ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
        _ = γ := mul_one _
      exact not_lt_of_ge hsq hlt2
    have ht_lt : v13 t < 1 := Valuation.map_sub_lt v13 hU_lt (by
      rw [map_mul]; calc v13 4 * v13 V ≤ 1 * v13 V := mul_le_mul_of_nonneg_right (by exact_mod_cast hv_int_le 4) zero_le
        _ = v13 V := one_mul _
        _ < 1 := hV_lt)
    have hq2 : ∀ (n : ℤ) (x y : Qbar), v13 x ≤ v13 U → v13 y ≤ v13 U → v13 ((n : Qbar) * x * y) ≤ γ := by
      intro n x y hx hy; rw [map_mul, map_mul, ← hU_sq, sq]
      exact (mul_le_mul' (mul_le_mul' (hv_int_le n) hx) hy).trans (by rw [one_mul])
    have hq3 : ∀ (n : ℤ) (x y z : Qbar), v13 x ≤ v13 U → v13 y ≤ v13 U → v13 z ≤ v13 U →
        v13 ((n : Qbar) * x * y * z) ≤ γ := fun n x y z hx hy hz => by
      have hyz : v13 (y * z) ≤ v13 U := by
        rw [map_mul]; exact (mul_le_mul' hy (hz.trans (le_of_lt hU_lt))).trans (by rw [mul_one])
      simpa [mul_assoc] using hq2 n x (y * z) hx hyz
    have h13_le : ∀ (n : ℤ) (x : Qbar), v13 x ≤ 1 → v13 (((13 * n : ℤ) : Qbar) * x) ≤ γ := fun n x hx => by
      rw [map_mul]; exact (mul_le_mul' (hv_13_mul n) hx).trans (by rw [mul_one])
    have ha_eq : a = 6 + U - 4 * V := by dsimp only [U, V]; ring
    have hb_eq : b = 11 + V := by dsimp only [V]; ring
    have hdU_eq : qfDx a b 1 = (-212 : Qbar) * U + (3 * U ^ 2 - 2 * U * V ^ 2 - 68 * U * V +
        9 * V ^ 3 + 245 * V ^ 2 + 949 * V - 26) := by
      rw [ha_eq, hb_eq]; unfold qfDx; ring
    have hdV_eq : qfDy a b 1 - 4 * qfDx a b 1 = -2 * U ^ 2 * V - 34 * U ^ 2 + 27 * U * V ^ 2 +
        490 * U * V + 949 * U - 80 * V ^ 3 - 1482 * V ^ 2 - 3874 * V + 1521 := by
      rw [ha_eq, hb_eq]; unfold qfDx qfDy; ring
    have hdU_val : v13 (qfDx a b 1) = v13 U := by
      have ha' := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
        (v13.map_add x y).trans (max_le hx hy)
      have hs' := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
        (v13_sub_le_max x y).trans (max_le hx hy)
      have htail : v13 (3 * U ^ 2 - 2 * U * V ^ 2 - 68 * U * V + 9 * V ^ 3 + 245 * V ^ 2 + 949 * V - 26) ≤ γ :=
        hs' (ha' (ha' (ha' (hs' (hs'
          (by simpa [sq, mul_assoc] using hq2 3 U U le_rfl le_rfl)
          (by simpa [sq, mul_assoc] using hq3 2 U V V le_rfl hV_le hV_le))
          (by simpa [mul_assoc] using hq2 68 U V le_rfl hV_le))
          (by rw [show (9 : Qbar) * V ^ 3 = ((9 : ℤ) : Qbar) * V * V * V by push_cast; ring]; exact hq3 9 V V V hV_le hV_le hV_le))
          (by simpa [sq, mul_assoc] using hq2 245 V V hV_le hV_le))
          (by simpa [show ((13 * (73 : ℤ) : ℤ) : Qbar) = (949 : Qbar) by norm_num] using h13_le 73 V (le_of_lt hV_lt)))
          (by simpa [show ((13 * (2 : ℤ) : ℤ) : Qbar) = (26 : Qbar) by norm_num] using h13_le 2 1 (by simp))
      have hlead : v13 ((-212 : Qbar) * U) = v13 U := by
        rw [map_mul, show (-212 : Qbar) = ((-212 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul]
      rw [hdU_eq, Valuation.map_add_eq_of_lt_left v13 (by rw [hlead]; exact lt_of_le_of_lt htail hγ_lt_U), hlead]
    have hdV_le : v13 (qfDy a b 1 - 4 * qfDx a b 1) ≤ γ := by
      have ha' := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
        (v13.map_add x y).trans (max_le hx hy)
      have hs' := fun {x y : Qbar} (hx : v13 x ≤ γ) (hy : v13 y ≤ γ) =>
        (v13_sub_le_max x y).trans (max_le hx hy)
      rw [hdV_eq]
      exact ha' (hs' (hs' (hs' (ha' (ha' (ha' (hs'
        (by simpa [sq, mul_assoc] using hq3 (-2) U U V le_rfl le_rfl hV_le)
        (by simpa [sq, mul_assoc] using hq2 34 U U le_rfl le_rfl))
        (by simpa [sq, mul_assoc] using hq3 27 U V V le_rfl hV_le hV_le))
        (by simpa [mul_assoc] using hq2 490 U V le_rfl hV_le))
        (by simpa [show ((13 * (73 : ℤ) : ℤ) : Qbar) = (949 : Qbar) by norm_num] using h13_le 73 U (le_of_lt hU_lt)))
        (by rw [show (80 : Qbar) * V ^ 3 = ((80 : ℤ) : Qbar) * V * V * V by push_cast; ring]; exact hq3 80 V V V hV_le hV_le hV_le))
        (by simpa [sq, mul_assoc] using hq2 1482 V V hV_le hV_le))
        (by simpa [show ((13 * (298 : ℤ) : ℤ) : Qbar) = (3874 : Qbar) by norm_num] using h13_le 298 V (le_of_lt hV_lt)))
        (by simpa [show ((13 * (117 : ℤ) : ℤ) : Qbar) = (1521 : Qbar) by norm_num] using h13_le 117 1 (by simp))
    have ha_le1 : v13 a ≤ 1 := by
      have : a = 6 + t := by dsimp only [t, U, V]; ring
      rw [this]; exact (v13.map_add _ _).trans (max_le (by exact_mod_cast hv_int_le 6) (le_of_lt ht_lt))
    have hb_le1 : v13 b ≤ 1 := by
      rw [hb_eq]; exact (v13.map_add _ _).trans (max_le (by exact_mod_cast hv_int_le 11) (le_of_lt hV_lt))
    have hDx_le1 : v13 (evalDx 3 CQ a b 1) ≤ 1 := by
      unfold evalDx; refine v13_sum_le _ _ fun m _ => ?_
      simp only [CQ, mapV, eq_intCast, one_pow, mul_one, map_mul, map_pow]
      exact (mul_le_mul' (mul_le_mul' (mul_le_mul' (hv_int_le _) (by exact_mod_cast hv_int_le m.1.1))
        (pow_le_one' ha_le1 _)) (pow_le_one' hb_le1 _)).trans (by simp)
    have hTan_val : v13 (evalDy 3 CQ a b 1 - 4 * evalDx 3 CQ a b 1) = 1 := by
      let aO : O13 := ⟨a, (O13.valuation_le_one_iff a).mp ha_le1⟩
      let bO : O13 := ⟨b, (O13.valuation_le_one_iff b).mp hb_le1⟩
      have hψa : ψ13 aO = 6 := by
        have hlt : v13 ((aO - 6 : O13) : Qbar) < 1 := by
          have heq : ((aO - 6 : O13) : Qbar) = t := by change a - 6 = t; dsimp only [t, U, V]; ring
          rw [heq]; exact ht_lt
        have h0 : ψ13 (aO - 6) = 0 := by
          by_contra hnz
          exact ne_of_lt hlt ((isUnit_O13_iff_v13_eq_one _).mp ((isUnit_O13_iff_ψ13_ne_zero _).mpr hnz))
        rw [map_sub, map_ofNat] at h0; exact sub_eq_zero.mp h0
      have hψb : ψ13 bO = 11 := by
        have hlt : v13 ((bO - 11 : O13) : Qbar) < 1 := by
          have heq : ((bO - 11 : O13) : Qbar) = V := by change b - 11 = V; rfl
          rw [heq]; exact hV_lt
        have h0 : ψ13 (bO - 11) = 0 := by
          by_contra hnz
          exact ne_of_lt hlt ((isUnit_O13_iff_v13_eq_one _).mp ((isUnit_O13_iff_ψ13_ne_zero _).mpr hnz))
        rw [map_sub, map_ofNat] at h0; exact sub_eq_zero.mp h0
      let CO : Stage2.V 3 O13 := mapV 3 (Int.castRingHom O13) C
      let valO : O13 := evalDy 3 CO aO bO 1 - 4 * evalDx 3 CO aO bO 1
      have hval_coe : (valO : Qbar) = evalDy 3 CQ a b 1 - 4 * evalDx 3 CQ a b 1 := by
        change O13.subtype valO = _
        simp only [valO, evalDy, evalDx, CO, CQ, mapV, aO, bO, map_sub, map_mul, map_sum,
          map_pow, map_one, map_ofNat, map_intCast, map_natCast, eq_intCast]
        rfl
      have hψ_val : ψ13 valO = ((psiTan C : ℤ) : k13) := by
        rw [hpsi_eq]
        simp only [valO, evalDy, evalDx, CO, mapV, eq_intCast, map_sub, map_mul, map_sum, map_pow, map_one,
          map_ofNat, map_intCast, map_natCast, hψa, hψb, Int.cast_sub, Int.cast_mul, Int.cast_sum,
          Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      have hψ_ne : ψ13 valO ≠ 0 := by
        rw [hψ_val]
        intro h0
        have hzm : ((psiTan C : ℤ) : ZMod 13) = 0 := by
          apply (ZMod.castHom (dvd_refl 13) k13).injective; simpa using h0
        exact hpsi_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hzm)
      rw [← hval_coe]
      exact (isUnit_O13_iff_v13_eq_one valO).mp ((isUnit_O13_iff_ψ13_ne_zero valO).mpr hψ_ne)
    have hJ_eq : evalDx 3 CQ a b 1 * qfDy a b 1 - evalDy 3 CQ a b 1 * qfDx a b 1 =
        -((evalDy 3 CQ a b 1 - 4 * evalDx 3 CQ a b 1) * qfDx a b 1) +
        evalDx 3 CQ a b 1 * (qfDy a b 1 - 4 * qfDx a b 1) := by ring
    have hJ_val : v13 (evalDx 3 CQ a b 1 * qfDy a b 1 - evalDy 3 CQ a b 1 * qfDx a b 1) = v13 U := by
      have h1 : v13 (-((evalDy 3 CQ a b 1 - 4 * evalDx 3 CQ a b 1) * qfDx a b 1)) = v13 U := by
        rw [v13.map_neg, map_mul, hTan_val, hdU_val, one_mul]
      have h2 : v13 (evalDx 3 CQ a b 1 * (qfDy a b 1 - 4 * qfDx a b 1)) < v13 U := by
        rw [map_mul]; calc v13 (evalDx 3 CQ a b 1) * v13 (qfDy a b 1 - 4 * qfDx a b 1)
            ≤ 1 * γ := mul_le_mul' hDx_le1 hdV_le
          _ = γ := one_mul _
          _ < v13 U := hγ_lt_U
      rw [hJ_eq, Valuation.map_add_eq_of_lt_left v13 (h1.symm ▸ h2), h1]
    intro h0; rw [h0, map_zero] at hJ_val
    have : v13 U = 0 := hJ_val.symm
    rw [this] at hU_sq; simp at hU_sq; exact v13_thirteen_ne_zero hU_sq.symm

private lemma homSpace_mapDiv_eq_span_13 {d : ℕ} {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    (hd : (degDiv X).toNat + 7 ≤ 4 * d) :
    Submodule.span Qbar (mapV d (Rat.castHom Qbar) '' (homSpace d X : Set (V d ℚ))) =
      homSpace d (mapDiv (Rat.castHom Qbar) X) := by
  let W : Submodule ℚ (V d ℚ) := homSpace d X
  let WQbar : Submodule Qbar (V d Qbar) :=
    Submodule.span Qbar (mapV d (Rat.castHom Qbar) '' (W : Set (V d ℚ)))
  have hle : WQbar ≤ homSpace d (mapDiv (Rat.castHom Qbar) X) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩ hvQ
    have hv_ne : v ≠ 0 := fun h0 => hvQ (by rw [h0, mapV_zero])
    rw [(mapDiv_divHom (Rat.castHom Qbar) v hv_ne).symm]
    have hnn := mapDiv_nonneg (Rat.castHom Qbar) (sub_nonneg.mpr (hv hv_ne))
    rw [map_sub] at hnn; exact sub_nonneg.mp hnn
  have hfin_eq : Module.finrank Qbar WQbar = Module.finrank Qbar (homSpace d (mapDiv (Rat.castHom Qbar) X)) := by
    have h1 : Module.finrank Qbar (homSpace d (mapDiv (Rat.castHom Qbar) X)) =
        4 * d - 2 - (degDiv X).toNat := by
      have hX_Qbar : 0 ≤ mapDiv (Rat.castHom Qbar) X := mapDiv_nonneg _ hX
      have hdeg_Qbar : degDiv (mapDiv (Rat.castHom Qbar) X) = degDiv X := by
        rw [mapDiv, degDiv_specDiv (R := ℚ) (Rat.castHom Qbar)]
      rw [finrank_homSpace_eq d hX_Qbar (by rw [hdeg_Qbar]; exact hd), hdeg_Qbar]
    have h2 : Module.finrank ℚ W = 4 * d - 2 - (degDiv X).toNat :=
      finrank_homSpace_eq d hX hd
    let b := Module.finBasis ℚ W
    let vQ : Fin (Module.finrank ℚ W) → V d Qbar := fun i => mapV d (Rat.castHom Qbar) (b i).1
    have hli : LinearIndependent Qbar vQ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i0
      obtain ⟨φ, hφ⟩ := (b.coord i0).exists_extend
      have hφ_eq : ∀ j : Fin (Module.finrank ℚ W), φ (b j).1 = if j = i0 then 1 else 0 := fun j => by
        have h := LinearMap.congr_fun hφ (b j)
        simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using h
      let φQ : V d Qbar →ₗ[Qbar] Qbar :=
        ∑ m : ReducedMon d, (Rat.castHom Qbar (φ (Pi.single m 1))) • LinearMap.proj m
      have hφQ_map : ∀ u : V d ℚ, φQ (mapV d (Rat.castHom Qbar) u) = Rat.castHom Qbar (φ u) := by
        intro u
        have hu_sum : u = ∑ m : ReducedMon d, u m • Pi.single m (1 : ℚ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : φ u = ∑ m : ReducedMon d, u m * φ (Pi.single m 1) := by
          conv_lhs => rw [hu_sum]
          rw [map_sum]; exact Finset.sum_congr rfl fun m _ => by simp
        rw [h1, map_sum]
        simp only [φQ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, mapV, map_mul]
        exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      have h0 := congrArg φQ hc
      rw [map_zero, map_sum] at h0
      simp only [LinearMap.map_smul, smul_eq_mul, vQ, hφQ_map, hφ_eq] at h0
      simpa [mul_ite, mul_one, mul_zero] using h0
    have hspan : Submodule.span Qbar (Set.range vQ) = WQbar := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(b i).1, (b i).2, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
        have hu_eq : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 := by
          have h1 := congrArg W.subtype (b.sum_repr ⟨u, hu⟩).symm
          simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] using h1
        rw [hu_eq, mapV_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [mapV_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin, h2, h1]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

/-- Every place `v : Place ℚ` with `placeDeg v ≤ 3` can be moved away from `S13_pt` by a principal
divisor `divFuncRaw f`. -/
private lemma exists_smoothAt13_move_place (v : Place ℚ) (hdeg : placeDeg v ≤ 3) :
    ∃ f : (QfFuncField ℚ)ˣ, SmoothAt13 (Finsupp.single v (1 : ℤ) + divFuncRaw f) := by
  cases v with
  | inr p =>
    refine ⟨1, ?_⟩
    rw [divFuncRaw_one, add_zero]
    cases p
    · change SmoothAt13 (Finsupp.single (Place.inf .P0) 1)
      rw [← ptPlace_P0 ℚ]; exact smoothAt13_ratPt (P0_pt ℚ)
    · change SmoothAt13 (Finsupp.single (Place.inf .P1) 1)
      rw [← ptPlace_P1 ℚ]; exact smoothAt13_ratPt (P1_pt ℚ)
    · change SmoothAt13 (Finsupp.single (Place.inf .P2) 1)
      rw [← ptPlace_P2 ℚ]; exact smoothAt13_ratPt (P2_pt ℚ)
  | inl w =>
    change placeDeg (Place.fin w) ≤ 3 at hdeg
    have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing ℚ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let _ : FiniteDimensional ℚ (QfAffRing ℚ ⧸ w.asIdeal) := qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
    rcases parity_and_bounds_of_fin_place w hdeg with hsm | ⟨σ1, σ2, h12, hbad_iff, hUsum, hUdiff, hV1_sq, hV2_sq⟩
    · exact ⟨1, by rwa [divFuncRaw_one, add_zero]⟩
    let L := QfAffRing ℚ ⧸ w.asIdeal
    let xw : L := Ideal.Quotient.mk w.asIdeal (affX ℚ)
    let yw : L := Ideal.Quotient.mk w.asIdeal (affY ℚ)
    set a1 := σ1 xw; set b1 := σ1 yw; set a2 := σ2 xw; set b2 := σ2 yw
    set U1 := a1 + 4 * b1 - 50; set U2 := a2 + 4 * b2 - 50
    set V1 := b1 - 11; set V2 := b2 - 11
    set γ := v13 (13 : Qbar)
    have hγ_pos : 0 < γ := zero_lt_iff.mpr v13_thirteen_ne_zero
    have hγ_lt : γ < 1 := v13_thirteen_lt_one
    have hQσ : ∀ σ : L →ₐ[ℚ] Qbar, qfPoly (σ xw) (σ yw) 1 = 0 := fun σ => by
      simpa [qfPoly, xw, yw, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using
        congrArg (fun r => σ (Ideal.Quotient.mk w.asIdeal r)) (qfPoly_aff ℚ)
    have hQ1 : qfPoly a1 b1 1 = 0 := hQσ σ1
    have hQ2 : qfPoly a2 b2 1 = 0 := hQσ σ2
    have hlt1 := v13_lt_one_of_redPt13_eq_S13 hQ1 ((hbad_iff σ1).mpr (Or.inl rfl))
    have hlt2 := v13_lt_one_of_redPt13_eq_S13 hQ2 ((hbad_iff σ2).mpr (Or.inr rfl))
    have ha1_mem : a1 ∈ O13 := (O13.valuation_le_one_iff a1).mp (by
      rw [show a1 = 6 + (a1 - 6) by ring]
      exact (v13.map_add _ _).trans (max_le
        ((O13.valuation_le_one_iff 6).mpr (6 : O13).2) (le_of_lt hlt1.1)))
    have hb1_mem : b1 ∈ O13 := (O13.valuation_le_one_iff b1).mp (by
      rw [show b1 = 11 + (b1 - 11) by ring]
      exact (v13.map_add _ _).trans (max_le
        ((O13.valuation_le_one_iff 11).mpr (11 : O13).2) (le_of_lt hlt1.2.1)))
    have hUdiff_ne : U1 - U2 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hUdiff; simp at hUdiff; exact v13_thirteen_ne_zero hUdiff.symm
    have hVdiff_le : v13 (V1 - V2) ≤ v13 (U1 - U2) := by
      have hsq : v13 (V1 - V2) ^ 2 ≤ v13 (U1 - U2) ^ 2 := by
        rw [hUdiff]
        have h1 : v13 (V1 - V2) ≤ max (v13 V1) (v13 V2) := v13_sub_le_max _ _
        rcases le_total (v13 V1) (v13 V2) with hle | hle
        · rw [max_eq_right hle] at h1; exact (pow_le_pow_left' h1 2).trans hV2_sq
        · rw [max_eq_left hle] at h1; exact (pow_le_pow_left' h1 2).trans hV1_sq
      by_contra hgt; push Not at hgt
      have : v13 (U1 - U2) ^ 2 < v13 (V1 - V2) ^ 2 := by rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
      exact not_lt_of_ge hsq this
    have hcX_mem : (V1 - V2) / (U1 - U2) ∈ O13 := (O13.valuation_le_one_iff _).mp (by
      rw [map_div₀]; exact div_le_one_of_le₀ hVdiff_le zero_le)
    let cX : O13 := ⟨(V1 - V2) / (U1 - U2), hcX_mem⟩
    let cY : O13 := 4 * cX - 1
    let a1O : O13 := ⟨a1, ha1_mem⟩
    let b1O : O13 := ⟨b1, hb1_mem⟩
    let cZ : O13 := -(cX * a1O + cY * b1O)
    let L12 : V 1 O13 := linFormV1 cX cY cZ
    have hL12_P1 : evalV 1 (mapV 1 O13.subtype L12) a1 b1 1 = 0 := by
      rw [show mapV 1 O13.subtype L12 = linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) from mapV_linFormV1 O13.subtype _ _ _,
        evalV_linFormV1 _ _ _ _ _ _ hQ1]
      simp [cZ]; ring
    have hL12_P2 : evalV 1 (mapV 1 O13.subtype L12) a2 b2 1 = 0 := by
      rw [show mapV 1 O13.subtype L12 = linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) from mapV_linFormV1 O13.subtype _ _ _,
        evalV_linFormV1 _ _ _ _ _ _ hQ2]
      have h1 : (cX : Qbar) * a2 + (cY : Qbar) * b2 + (cZ : Qbar) * 1 =
          (cX : Qbar) * (a2 - a1) + (cY : Qbar) * (b2 - b1) := by simp [cZ, a1O, b1O]; ring
      rw [h1]
      have ha_diff : a2 - a1 = (U2 - U1) - 4 * (V2 - V1) := by dsimp only [U1, U2, V1, V2]; ring
      have hb_diff : b2 - b1 = V2 - V1 := by dsimp only [V1, V2]; ring
      rw [ha_diff, hb_diff]
      change ((V1 - V2) / (U1 - U2)) * ((U2 - U1) - 4 * (V2 - V1)) +
        (4 * ((V1 - V2) / (U1 - U2)) - 1) * (V2 - V1) = 0
      field_simp [hUdiff_ne]; ring
    have hQ2_ex : ∃ Q2 : V 2 O13,
        (∀ σ : L →ₐ[ℚ] Qbar, σ ≠ σ1 → σ ≠ σ2 → evalV 2 (mapV 2 O13.subtype Q2) (σ xw) (σ yw) 1 = 0) ∧
        ¬ evalVZero (mapV 2 ψ13 Q2) S13_pt := by
      obtain ⟨Lp, _, hLp_av⟩ := exists_linForm_avoiding_O13 {S13_pt}
      have hQ13 : qfPoly (6 : k13) 11 1 = 0 := by
        have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
        unfold qfPoly; linear_combination 305 * h13
      by_cases hex3 : ∃ σ3 : L →ₐ[ℚ] Qbar, σ3 ≠ σ1 ∧ σ3 ≠ σ2
      · rcases hex3 with ⟨σ3, h31, h32⟩
        have h3_not_S13 : redPt13 (ptOfEmb w σ3) ≠ S13_pt := fun hb => by
          rcases (hbad_iff σ3).mp hb with rfl | rfl <;> contradiction
        obtain ⟨L3, _, hL3_thru, hL3_av⟩ :=
          exists_linForm_through_avoiding_O13 (ptOfEmb w σ3) {S13_pt} (by simpa using h3_not_S13)
        refine ⟨mulV 1 1 L3 Lp, fun σ h1 h2 => ?_, ?_⟩
        · have hσ_eq : σ = σ3 := by
            have hcard_le : Fintype.card (L →ₐ[ℚ] Qbar) ≤ 3 := by rw [AlgHom.card ℚ L Qbar]; exact hdeg
            by_contra h3
            have h4 : 4 ≤ ({σ1, σ2, σ3, σ} : Finset _).card := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm, h1.symm]),
                Finset.card_insert_of_notMem (by simp [h32.symm, h2.symm]),
                Finset.card_pair (Ne.symm h3)]
            have hle := Finset.card_le_univ ({σ1, σ2, σ3, σ} : Finset (L →ₐ[ℚ] Qbar))
            omega
          subst hσ_eq
          rw [show mapV 2 O13.subtype (mulV 1 1 L3 Lp) = mulV 1 1 (mapV 1 O13.subtype L3) (mapV 1 O13.subtype Lp) from
            mapV_mulV 1 1 O13.subtype L3 Lp, evalV_mulV 1 1 _ _ _ _ _ (hQσ σ),
            show evalV 1 (mapV 1 O13.subtype L3) (σ xw) (σ yw) 1 = 0 from hL3_thru, zero_mul]
        · change evalV 2 (mapV 2 ψ13 (mulV 1 1 L3 Lp)) 6 11 1 ≠ 0
          rw [show mapV 2 ψ13 (mulV 1 1 L3 Lp) = mulV 1 1 (mapV 1 ψ13 L3) (mapV 1 ψ13 Lp) from
            mapV_mulV 1 1 ψ13 L3 Lp, evalV_mulV 1 1 _ _ 6 11 1 hQ13]
          exact mul_ne_zero (hL3_av S13_pt (Finset.mem_singleton_self _)) (hLp_av S13_pt (Finset.mem_singleton_self _))
      · push Not at hex3
        refine ⟨mulV 1 1 Lp Lp, fun σ h1 h2 => absurd (hex3 σ h1) h2, ?_⟩
        change evalV 2 (mapV 2 ψ13 (mulV 1 1 Lp Lp)) 6 11 1 ≠ 0
        rw [show mapV 2 ψ13 (mulV 1 1 Lp Lp) = mulV 1 1 (mapV 1 ψ13 Lp) (mapV 1 ψ13 Lp) from
          mapV_mulV 1 1 ψ13 Lp Lp, evalV_mulV 1 1 _ _ 6 11 1 hQ13]
        exact mul_ne_zero (hLp_av S13_pt (Finset.mem_singleton_self _)) (hLp_av S13_pt (Finset.mem_singleton_self _))
    obtain ⟨Q2, hQ2_van, hQ2_av⟩ := hQ2_ex
    let C0 : V 3 O13 := mulV 1 2 L12 Q2
    have hpsi_C0 : ψ13 (psiTan C0) ≠ 0 := by
      rw [← psiTan_map ψ13 C0]
      unfold psiTan
      have hC0_k : mapV 3 Polynomial.C (mapV 3 ψ13 C0) =
          mulV 1 2 (mapV 1 Polynomial.C (mapV 1 ψ13 L12)) (mapV 2 Polynomial.C (mapV 2 ψ13 Q2)) := by
        rw [show mapV 3 ψ13 C0 = mulV 1 2 (mapV 1 ψ13 L12) (mapV 2 ψ13 Q2) from mapV_mulV 1 2 ψ13 L12 Q2]
        exact mapV_mulV 1 2 Polynomial.C _ _
      rw [hC0_k, evalV_mulV_1_2, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have hL12_poly : evalV 1 (mapV 1 Polynomial.C (mapV 1 ψ13 L12)) (6 - 4 * Polynomial.X) (11 + Polynomial.X) 1 =
          Polynomial.C (evalV 1 (mapV 1 ψ13 L12) 6 11 1) + Polynomial.C (-1 : k13) * Polynomial.X := by
        have h1 : mapV 1 Polynomial.C (mapV 1 ψ13 L12) =
            linFormV1 (Polynomial.C (ψ13 cX)) (Polynomial.C (ψ13 cY)) (Polynomial.C (ψ13 cZ)) := by
          rw [show mapV 1 ψ13 L12 = linFormV1 (ψ13 cX) (ψ13 cY) (ψ13 cZ) from mapV_linFormV1 ψ13 _ _ _]
          exact mapV_linFormV1 Polynomial.C _ _ _
        have hQ13 : qfPoly (6 : k13) 11 1 = 0 := by
          have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
          unfold qfPoly; linear_combination 305 * h13
        have h2 : evalV 1 (mapV 1 ψ13 L12) 6 11 1 = ψ13 cX * 6 + ψ13 cY * 11 + ψ13 cZ := by
          rw [show mapV 1 ψ13 L12 = linFormV1 (ψ13 cX) (ψ13 cY) (ψ13 cZ) from mapV_linFormV1 ψ13 _ _ _]
          simpa using evalV_linFormV1 (ψ13 cX) (ψ13 cY) (ψ13 cZ) 6 11 1 hQ13
        have hL_eval : ∀ x y : Polynomial k13,
            evalV 1 (linFormV1 (Polynomial.C (ψ13 cX)) (Polynomial.C (ψ13 cY)) (Polynomial.C (ψ13 cZ))) x y 1 =
              Polynomial.C (ψ13 cX) * x + Polynomial.C (ψ13 cY) * y + Polynomial.C (ψ13 cZ) := fun x y => by
          unfold evalV linFormV1
          let mX : ReducedMon 1 := ⟨(1, 0, 0), ⟨by decide, by decide⟩⟩
          let mY : ReducedMon 1 := ⟨(0, 1, 0), ⟨by decide, by decide⟩⟩
          let mZ : ReducedMon 1 := ⟨(0, 0, 1), ⟨by decide, by decide⟩⟩
          have huniv : (Finset.univ : Finset (ReducedMon 1)) = {mX, mY, mZ} := by decide
          rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp [mX, mY, mZ, monToV, redMonCoeff]; ring
        rw [h1, hL_eval, h2]
        have hcY_eq : ψ13 cY - 4 * ψ13 cX = -1 := by
          have : cY - 4 * cX = -1 := by dsimp only [cY]; ring
          simpa [map_sub, map_mul, map_ofNat, map_neg, map_one] using congrArg ψ13 this
        have hpoly_id : Polynomial.C (ψ13 cX) * (6 - 4 * Polynomial.X) +
            Polynomial.C (ψ13 cY) * (11 + Polynomial.X) + Polynomial.C (ψ13 cZ) =
            Polynomial.C (ψ13 cX * 6 + ψ13 cY * 11 + ψ13 cZ) + Polynomial.C (ψ13 cY - 4 * ψ13 cX) * Polynomial.X := by
          simp only [map_add, map_sub, map_mul, map_ofNat]; ring
        rw [hpoly_id, hcY_eq]
      have hL12_0 : evalV 1 (mapV 1 ψ13 L12) 6 11 1 = 0 := by
        have h0 := evalVZero_redPt13_of_evalVZero L12 (show evalVZero (mapV 1 O13.subtype L12) (ptOfEmb w σ1) from hL12_P1)
        rw [(hbad_iff σ1).mpr (Or.inl rfl)] at h0; exact h0
      have hQ2_0 : (evalV 2 (mapV 2 Polynomial.C (mapV 2 ψ13 Q2)) (6 - 4 * Polynomial.X) (11 + Polynomial.X) 1).coeff 0 =
          evalV 2 (mapV 2 ψ13 Q2) 6 11 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        change (Polynomial.evalRingHom (0 : k13)) _ = _
        simp only [evalV, mapV, map_sum, map_mul, map_pow, map_sub, map_add, map_ofNat, map_one,
          Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero, add_zero]
      rw [hL12_poly, hL12_0, Polynomial.C_0, zero_add, hQ2_0]
      simp [Polynomial.coeff_X]
      exact hQ2_av
    have hsum_emb_apply : ∀ σ : L →ₐ[ℚ] Qbar,
        (∑ τ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w τ)) (1 : ℤ)) (ptPlace (ptOfEmb w σ)) = 1 := fun σ => by
      change (Finsupp.applyAddHom (ptPlace (ptOfEmb w σ))) _ = 1
      rw [map_sum, Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne
        exact Finsupp.single_eq_of_ne fun heq => hne (ptOfEmb_injective w (ptPlace_injective Qbar heq.symm))
      · intro h; exact absurd (Finset.mem_univ σ) h
    have hC0_mem : mapV 3 O13.subtype C0 ∈ homSpace 3 (mapDiv (Rat.castHom Qbar) (Finsupp.single (Place.fin w) (1 : ℤ))) := by
      intro hC0K u
      rw [mapDiv_single_fin_eq_sum_emb w]
      have hnn := divHom_nonneg 3 (mapV 3 O13.subtype C0) hC0K u
      simp only [Finsupp.zero_apply] at hnn
      by_cases hu : ∃ σ : L →ₐ[ℚ] Qbar, u = ptPlace (ptOfEmb w σ)
      · rcases hu with ⟨σ, rfl⟩
        rw [hsum_emb_apply σ]
        have hev0 : evalV 3 (mapV 3 O13.subtype C0) (σ xw) (σ yw) 1 = 0 := by
          rw [show mapV 3 O13.subtype C0 = mulV 1 2 (mapV 1 O13.subtype L12) (mapV 2 O13.subtype Q2) from
            mapV_mulV 1 2 O13.subtype L12 Q2, evalV_mulV_1_2]
          by_cases h1 : σ = σ1
          · subst h1; rw [hL12_P1, zero_mul]
          · by_cases h2 : σ = σ2
            · subst h2; rw [hL12_P2, zero_mul]
            · rw [hQ2_van σ h1 h2, mul_zero]
        have hpos : 0 < divHom 3 (mapV 3 O13.subtype C0) hC0K (ptPlace (ptOfEmb w σ)) := by
          change 0 < divHom 3 (mapV 3 O13.subtype C0) hC0K (ptPlace (mkPt _ _ 1 (Or.inr (Or.inr one_ne_zero)) _))
          rw [divHom_ptPlace_pos_iff]; exact hev0
        omega
      · have hval0 : (∑ τ : L →ₐ[ℚ] Qbar, Finsupp.single (ptPlace (ptOfEmb w τ)) (1 : ℤ)) u = 0 := by
          change (Finsupp.applyAddHom u) _ = 0
          rw [map_sum]
          exact Finset.sum_eq_zero fun τ _ => Finsupp.single_eq_of_ne (fun h => hu ⟨τ, h⟩)
        rw [hval0]; exact hnn
    have hE1_nn : 0 ≤ Finsupp.single (Place.fin w) (1 : ℤ) := Finsupp.single_nonneg.mpr (by norm_num)
    have hd7 : (degDiv (Finsupp.single (Place.fin w) (1 : ℤ))).toNat + 7 ≤ 4 * 3 := by
      rw [degDiv_single, mul_one]; omega
    obtain ⟨k_b, basisZ, hbasis_mem, hbasis_span⟩ :=
      exists_int_basis_O13_span (homSpace 3 (Finsupp.single (Place.fin w) (1 : ℤ)))
    rw [← homSpace_mapDiv_eq_span_13 hE1_nn hd7] at hC0_mem
    obtain ⟨coeffs, hcoeffs⟩ := hbasis_span C0 hC0_mem
    have hC0_sum : C0 = ∑ i : Fin k_b, coeffs i • mapV 3 (Int.castRingHom O13) (basisZ i) := by
      funext m; simpa [mapV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoeffs m
    have hex_i : ∃ i : Fin k_b, ¬ ((13 : ℤ) ∣ psiTan (basisZ i)) := by
      by_contra hall; push Not at hall
      apply hpsi_C0
      rw [hC0_sum, psiTan_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [psiTan_smul, map_mul, psiTan_map]
      rcases hall i with ⟨q, hq⟩
      have h13 : (13 : k13) = 0 := CharP.cast_eq_zero k13 13
      have hz : ψ13 ((Int.castRingHom O13) (psiTan (basisZ i))) = 0 := by
        rw [hq, map_mul, map_ofNat, map_mul, map_ofNat, h13, zero_mul]
      rw [hz, mul_zero]
    obtain ⟨i0, hi0_ndvd⟩ := hex_i
    let C : V 3 ℤ := basisZ i0
    have hC_mem : mapV 3 (algebraMap ℤ ℚ) C ∈ homSpace 3 (Finsupp.single (Place.fin w) (1 : ℤ)) :=
      hbasis_mem i0
    have hCQ_ne : mapV 3 (algebraMap ℤ ℚ) C ≠ 0 := fun h0 => hi0_ndvd (by
      have hC0' : C = 0 := by ext m; exact Int.cast_injective (α := ℚ) (congrFun h0 m)
      change (13 : ℤ) ∣ psiTan C
      rw [hC0']; simp [psiTan, mapV_zero, evalV])
    let CQbar : V 3 Qbar := mapV 3 (Int.castRingHom Qbar) C
    have hCQbar_ne : CQbar ≠ 0 := fun h0 => hCQ_ne (by
      ext m; have := congrFun h0 m; change ((C m : ℤ) : Qbar) = 0 at this
      have hz : C m = 0 := Int.cast_injective (α := Qbar) (this.trans (Int.cast_zero (R := Qbar)).symm)
      simp [mapV, hz])
    have hCQbar_eq : mapV 3 (Rat.castHom Qbar) (mapV 3 (algebraMap ℤ ℚ) C) = CQbar := by
      ext m; simp [CQbar, mapV]
    have hC_ge : mapDiv (Rat.castHom Qbar) (Finsupp.single (Place.fin w) (1 : ℤ)) ≤
        divHom 3 CQbar hCQbar_ne := by
      have hsub := mapDiv_nonneg (Rat.castHom Qbar) (sub_nonneg.mpr (hC_mem hCQ_ne))
      rw [map_sub, mapDiv_divHom (Rat.castHom Qbar) _ hCQ_ne, divHom_congr hCQbar_eq _ hCQbar_ne] at hsub
      exact sub_nonneg.mp hsub
    have hC_P1 : evalV 3 CQbar a1 b1 1 = 0 := by
      have hle := hC_ge (ptPlace (ptOfEmb w σ1))
      rw [mapDiv_single_fin_eq_sum_emb w, hsum_emb_apply σ1] at hle
      change (1 : ℤ) ≤ divHom 3 CQbar hCQbar_ne (ptPlace (mkPt a1 b1 1 (Or.inr (Or.inr one_ne_zero)) hQ1)) at hle
      have hpos : 0 < divHom 3 CQbar hCQbar_ne (ptPlace (mkPt a1 b1 1 (Or.inr (Or.inr one_ne_zero)) hQ1)) := by omega
      exact (divHom_ptPlace_pos_iff 3 CQbar hCQbar_ne a1 b1 1 _ hQ1).mp hpos
    have hC_P2 : evalV 3 CQbar a2 b2 1 = 0 := by
      have hle := hC_ge (ptPlace (ptOfEmb w σ2))
      rw [mapDiv_single_fin_eq_sum_emb w, hsum_emb_apply σ2] at hle
      change (1 : ℤ) ≤ divHom 3 CQbar hCQbar_ne (ptPlace (mkPt a2 b2 1 (Or.inr (Or.inr one_ne_zero)) hQ2)) at hle
      have hpos : 0 < divHom 3 CQbar hCQbar_ne (ptPlace (mkPt a2 b2 1 (Or.inr (Or.inr one_ne_zero)) hQ2)) := by omega
      exact (divHom_ptPlace_pos_iff 3 CQbar hCQbar_ne a2 b2 1 _ hQ2).mp hpos
    have hC0_13 : (13 : ℤ) ∣ evalV 3 C 6 11 1 := by
      let CO : V 3 O13 := mapV 3 (Int.castRingHom O13) C
      have h0 := evalVZero_redPt13_of_evalVZero CO (show evalVZero (mapV 3 O13.subtype CO) (ptOfEmb w σ1) by
        change evalV 3 (mapV 3 O13.subtype CO) a1 b1 1 = 0
        have heq : mapV 3 O13.subtype CO = CQbar := by ext m; simp [CO, CQbar, mapV]
        rw [heq]; exact hC_P1)
      rw [(hbad_iff σ1).mpr (Or.inl rfl)] at h0
      have hk0 : ((evalV 3 C 6 11 1 : ℤ) : k13) = 0 := by
        have hbar : mapV 3 ψ13 CO = mapV 3 (Int.castRingHom k13) C := by ext m; simp [CO, mapV]
        change evalV 3 (mapV 3 ψ13 CO) 6 11 1 = 0 at h0
        rw [hbar] at h0
        simpa [evalV, mapV] using h0
      have hzm : ((evalV 3 C 6 11 1 : ℤ) : ZMod 13) = 0 := by
        apply (ZMod.castHom (dvd_refl 13) k13).injective; simpa using hk0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hzm
    obtain ⟨hprop1, hprop2, hprop3⟩ := cubic_S13_local_properties C hC0_13 hi0_ndvd
    obtain ⟨hU1_sq, hV1_le_U1, hrem1⟩ := hprop1 a1 b1 hQ1 hC_P1 hlt1.2.2 hlt1.2.1
    obtain ⟨hU2_sq, hV2_le_U2, _⟩ := hprop1 a2 b2 hQ2 hC_P2 hlt2.2.2 hlt2.2.1
    have hmult1_P1 : divHom 3 CQbar hCQbar_ne (ptPlace (ptOfEmb w σ1)) = 1 :=
      divHom_eq_one_of_jacobian_ne_zero CQbar hCQbar_ne hQ1 hC_P1 (hprop3 a1 b1 hQ1 hU1_sq hV1_le_U1)
    have hmult1_P2 : divHom 3 CQbar hCQbar_ne (ptPlace (ptOfEmb w σ2)) = 1 :=
      divHom_eq_one_of_jacobian_ne_zero CQbar hCQbar_ne hQ2 hC_P2 (hprop3 a2 b2 hQ2 hU2_sq hV2_le_U2)
    have hdiff_sm : SmoothAt13 (divHom 3 (mapV 3 (algebraMap ℤ ℚ) C) hCQ_ne - Finsupp.single (Place.fin w) (1 : ℤ)) := by
      intro hmem
      have hnn_sub : 0 ≤ divHom 3 (mapV 3 (algebraMap ℤ ℚ) C) hCQ_ne - Finsupp.single (Place.fin w) (1 : ℤ) :=
        sub_nonneg.mpr (hC_mem hCQ_ne)
      rw [redPts13_of_nonneg hnn_sub, Finset.mem_image] at hmem
      rcases hmem with ⟨u, hu, hu_red⟩
      rw [map_sub, mapDiv_divHom (Rat.castHom Qbar) _ hCQ_ne, divHom_congr hCQbar_eq _ hCQbar_ne,
        Finsupp.mem_support_iff, Finsupp.sub_apply] at hu
      set P' := ptOfPlaceQbar u
      have hu_eq : u = ptPlace P' := (ptPlace_ptOfPlaceQbar u).symm
      have hP'_supp : ptPlace P' ∈ (divHom 3 CQbar hCQbar_ne).support := by
        rw [← hu_eq, Finsupp.mem_support_iff]
        have h1 := hC_ge u; have h2 := mapDiv_nonneg (Rat.castHom Qbar) hE1_nn u
        simp only [Finsupp.zero_apply] at h2; omega
      have hP'_ev0 : evalVZero CQbar P' := evalVZero_of_ptPlace_mem_divHom hCQbar_ne hP'_supp
      obtain ⟨p'⟩ := exists_primPt13 P'
      rcases p' with ⟨x', y', z', hQp', hredp', hneK', hQK', hP'eq⟩
      rw [hP'eq, redPt13_mkPt_primitive hQp' hredp'] at hu_red
      rcases mkPt_eq_iff.mp hu_red with ⟨s, hs, hsx, hsy, hsz⟩
      have hzK' : (z' : Qbar) ≠ 0 := fun h0 => hs (by
        have h1 : ψ13 z' = 0 := by rw [show z' = 0 from Subtype.ext h0, map_zero]
        rw [h1] at hsz; simpa using hsz.symm)
      set a' := (x' : Qbar) / (z' : Qbar)
      set b' := (y' : Qbar) / (z' : Qbar)
      have hQ' : qfPoly a' b' 1 = 0 := by
        have hsc := qfPoly_homog ((z' : Qbar)⁻¹) (x' : Qbar) (y' : Qbar) (z' : Qbar)
        have ha' : (z' : Qbar)⁻¹ * (x' : Qbar) = a' := by dsimp only [a']; field_simp [hzK']
        have hb' : (z' : Qbar)⁻¹ * (y' : Qbar) = b' := by dsimp only [b']; field_simp [hzK']
        have hz' : (z' : Qbar)⁻¹ * (z' : Qbar) = 1 := inv_mul_cancel₀ hzK'
        rw [ha', hb', hz', hQK', mul_zero] at hsc; exact hsc
      have hP'_aff : P' = mkAffPt a' b' hQ' := by
        rw [hP'eq]; apply mkPt_eq_iff.mpr
        refine ⟨(z' : Qbar), hzK', by dsimp only [a']; field_simp [hzK'],
          by dsimp only [b']; field_simp [hzK'], by simp⟩
      have hred' : redPt13 (mkAffPt a' b' hQ') = S13_pt := by
        rw [← hP'_aff, hP'eq, redPt13_mkPt_primitive hQp' hredp']
        exact mkPt_eq_iff.mpr ⟨s, hs, hsx, hsy, hsz⟩
      have hC' : evalV 3 CQbar a' b' 1 = 0 := by rwa [hP'_aff] at hP'_ev0
      have hlt' := v13_lt_one_of_redPt13_eq_S13 hQ' hred'
      obtain ⟨hU'_sq, hV'_le_U', hrem'⟩ := hprop1 a' b' hQ' hC' hlt'.2.2 hlt'.2.1
      set U' := a' + 4 * b' - 50
      have hclose : v13 (U' - U1) < v13 U1 ∨ v13 (U' - U2) < v13 U2 := by
        by_contra hboth; push Not at hboth
        have hU1_eq_U2 : v13 U1 = v13 U2 := by
          rcases lt_trichotomy (v13 U1) (v13 U2) with hlt | heq | hgt
          · exfalso; have h2 : v13 U1 ^ 2 < v13 U2 ^ 2 := by rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
            rw [hU1_sq, hU2_sq] at h2; exact lt_irrefl _ h2
          · exact heq
          · exfalso; have h2 : v13 U2 ^ 2 < v13 U1 ^ 2 := by rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rw [hU1_sq, hU2_sq] at h2; exact lt_irrefl _ h2
        have hγ_lt_U2 : γ < v13 U2 := by
          by_contra hge; push Not at hge
          have hsq : v13 U2 ^ 2 ≤ γ ^ 2 := pow_le_pow_left' hge 2
          rw [hU2_sq] at hsq
          have hlt2 : γ ^ 2 < γ := by rw [sq]; calc γ * γ < γ * 1 := mul_lt_mul_of_pos_left hγ_lt hγ_pos
            _ = γ := mul_one _
          exact not_lt_of_ge hsq hlt2
        have hplus : v13 (U' + U1) ≥ v13 U2 := by
          have hid : U' + U1 = (U' - U2) + (U1 + U2) := by ring
          rw [hid, Valuation.map_add_eq_of_lt_left v13 (lt_of_le_of_lt hUsum (lt_of_lt_of_le hγ_lt_U2 hboth.2))]
          exact hboth.2
        have hprod_ge : γ ≤ v13 ((U' - U1) * (U' + U1)) := by
          rw [map_mul, show γ = v13 U1 ^ 2 from hU1_sq.symm, sq]
          exact mul_le_mul' hboth.1 (hU1_eq_U2.symm ▸ hplus)
        have h106_eq : (106 : Qbar) * ((U' - U1) * (U' + U1)) =
            ((-106 : Qbar) * U1 ^ 2 + 3965) - ((-106 : Qbar) * U' ^ 2 + 3965) := by ring
        have hdiff_sq : v13 ((U' - U1) * (U' + U1)) ^ 2 ≤ γ ^ 3 := by
          have hv106 : v13 ((106 : Qbar) * ((U' - U1) * (U' + U1))) = v13 ((U' - U1) * (U' + U1)) := by
            rw [map_mul, show (106 : Qbar) = ((106 : ℤ) : Qbar) by norm_num, v13_intCast_eq_one (by decide), one_mul]
          rw [← hv106, h106_eq]
          have hmax := v13_sub_le_max ((-106 : Qbar) * U1 ^ 2 + 3965) ((-106 : Qbar) * U' ^ 2 + 3965)
          rcases le_total (v13 ((-106 : Qbar) * U1 ^ 2 + 3965)) (v13 ((-106 : Qbar) * U' ^ 2 + 3965)) with hle | hle
          · rw [max_eq_right hle] at hmax; exact (pow_le_pow_left' hmax 2).trans hrem'
          · rw [max_eq_left hle] at hmax; exact (pow_le_pow_left' hmax 2).trans hrem1
        have hγ2_le : γ ^ 2 ≤ γ ^ 3 := (pow_le_pow_left' hprod_ge 2).trans hdiff_sq
        have hlt3 : γ ^ 3 < γ ^ 2 := by
          rw [pow_succ]; calc γ ^ 2 * γ < γ ^ 2 * 1 := mul_lt_mul_of_pos_left hγ_lt (pow_pos hγ_pos 2)
            _ = γ ^ 2 := mul_one _
        exact not_lt_of_ge hγ2_le hlt3
      have hP'_eq : P' = ptOfEmb w σ1 ∨ P' = ptOfEmb w σ2 := by
        rcases hclose with h1 | h2
        · obtain ⟨ha, hb⟩ := hprop2 a1 b1 a' b' hQ1 hQ' hC_P1 hC' hU1_sq hV1_le_U1 hU'_sq hV'_le_U' h1
          left; rw [hP'_aff]; simp only [ptOfEmb, ha, hb]; rfl
        · obtain ⟨ha, hb⟩ := hprop2 a2 b2 a' b' hQ2 hQ' hC_P2 hC' hU2_sq hV2_le_U2 hU'_sq hV'_le_U' h2
          right; rw [hP'_aff]; simp only [ptOfEmb, ha, hb]; rfl
      rcases hP'_eq with h1 | h2
      · rw [hu_eq, h1, hmult1_P1, mapDiv_single_fin_eq_sum_emb w, hsum_emb_apply σ1, sub_self] at hu
        exact hu rfl
      · rw [hu_eq, h2, hmult1_P2, mapDiv_single_fin_eq_sum_emb w, hsum_emb_apply σ2, sub_self] at hu
        exact hu rfl
    refine ⟨(toFuncFieldUnit 3 (mapV 3 (algebraMap ℤ ℚ) C) hCQ_ne)⁻¹, ?_⟩
    have hdiv_eq : Finsupp.single (Place.fin w) (1 : ℤ) +
        divFuncRaw (toFuncFieldUnit 3 (mapV 3 (algebraMap ℤ ℚ) C) hCQ_ne)⁻¹ =
        (3 : ℕ) • H_Z ℚ - (divHom 3 (mapV 3 (algebraMap ℤ ℚ) C) hCQ_ne - Finsupp.single (Place.fin w) (1 : ℤ)) := by
      ext u; simp [divHom, divFuncRaw_inv, divFuncRaw_apply]; ring
    rw [hdiv_eq]
    intro hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with hH | hD
    · have h3H : redPts13 ((3 : ℕ) • H_Z ℚ) ⊆ redPts13 (H_Z ℚ) := by
        have h3 : (3 : ℕ) • H_Z ℚ = H_Z ℚ + (H_Z ℚ + H_Z ℚ) := by abel
        rw [h3]
        exact (redPts13_add_subset _ _).trans (Finset.union_subset (Finset.Subset.refl _)
          ((redPts13_add_subset _ _).trans (Finset.union_subset (Finset.Subset.refl _) (Finset.Subset.refl _))))
      exact smoothAt13_H_Z (h3H hH)
    · exact hdiff_sm hD

/-- **`SmoothAt13` Representative Theorem (`exists_smoothAt13_rep`)**:
every class `x : Pic0 ℚ` admits a `SmoothAt13` degree-0 divisor representative `D : Div0 ℚ`
with `mkPic0 D.1 D.2 = x`! -/
theorem exists_smoothAt13_rep (x : Pic0 ℚ) :
    ∃ D : Div0 ℚ, SmoothAt13 D.1 ∧ mkPic0 D.1 D.2 = x := by
  obtain ⟨E, hE_nn, hE_deg, hE_eq⟩ := exists_eff_deg3_rep x
  have hmove_v : ∀ v ∈ E.support, ∃ f : (QfFuncField ℚ)ˣ,
      SmoothAt13 (Finsupp.single v (1 : ℤ) + divFuncRaw f) := fun v hv => by
    have hpos : 0 < E v := by
      have h1 := hE_nn v; have hne := Finsupp.mem_support_iff.mp hv
      simp only [Finsupp.zero_apply] at h1; omega
    have hdeg_le : placeDeg v ≤ 3 := by
      have hle : (placeDeg v : ℤ) * E v ≤ degDiv E := by
        rw [degDiv_apply]
        exact Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (hE_nn u)) hv
      have hpd := placeDeg_pos v
      nlinarith
    exact exists_smoothAt13_move_place v hdeg_le
  have hmove_sub : ∀ U : Finset (Place ℚ), U ⊆ E.support →
      ∃ f : (QfFuncField ℚ)ˣ,
        SmoothAt13 ((∑ v ∈ U, (E v).toNat • Finsupp.single v (1 : ℤ)) + divFuncRaw f) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, ?_⟩
      simp only [Finset.sum_empty, divFuncRaw_one, add_zero]
      intro hmem; rw [redPts13_zero] at hmem; exact Finset.notMem_empty _ hmem
    | @insert v0 U' hv0U' ih =>
      intro hsub
      obtain ⟨fU, hfU⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      obtain ⟨fv, hfv⟩ := hmove_v v0 (hsub (Finset.mem_insert_self _ _))
      have hpow_sm : ∀ n : ℕ, SmoothAt13 (n • Finsupp.single v0 (1 : ℤ) + divFuncRaw (fv ^ n)) := fun n => by
        induction n with
        | zero =>
          simp only [zero_smul, pow_zero, divFuncRaw_one, add_zero]
          intro hmem; rw [redPts13_zero] at hmem; exact Finset.notMem_empty _ hmem
        | succ k ihk =>
          have heq : (k + 1) • Finsupp.single v0 (1 : ℤ) + divFuncRaw (fv ^ (k + 1)) =
              (k • Finsupp.single v0 (1 : ℤ) + divFuncRaw (fv ^ k)) +
              (Finsupp.single v0 (1 : ℤ) + divFuncRaw fv) := by
            rw [add_smul, one_smul, pow_succ, divFuncRaw_mul]; abel
          rw [heq]
          intro hmem
          rcases Finset.mem_union.mp (redPts13_add_subset _ _ hmem) with h1 | h2
          · exact ihk h1
          · exact hfv h2
      refine ⟨fv ^ (E v0).toNat * fU, ?_⟩
      have heq : (∑ v ∈ insert v0 U', (E v).toNat • Finsupp.single v (1 : ℤ)) +
          divFuncRaw (fv ^ (E v0).toNat * fU) =
          ((E v0).toNat • Finsupp.single v0 (1 : ℤ) + divFuncRaw (fv ^ (E v0).toNat)) +
          ((∑ v ∈ U', (E v).toNat • Finsupp.single v (1 : ℤ)) + divFuncRaw fU) := by
        rw [Finset.sum_insert hv0U', divFuncRaw_mul]; abel
      rw [heq]
      intro hmem
      rcases Finset.mem_union.mp (redPts13_add_subset _ _ hmem) with h1 | h2
      · exact hpow_sm (E v0).toNat h1
      · exact hfU h2
  obtain ⟨f, hf_sm⟩ := hmove_sub E.support (Finset.Subset.refl _)
  have hE_sum : ∑ v ∈ E.support, (E v).toNat • Finsupp.single v (1 : ℤ) = E := by
    ext u
    change (Finsupp.applyAddHom u) (∑ v ∈ E.support, (E v).toNat • Finsupp.single v (1 : ℤ)) = E u
    rw [map_sum]
    by_cases hu : u ∈ E.support
    · rw [Finset.sum_eq_single u]
      · simp [Int.toNat_of_nonneg (hE_nn u)]
      · intro v _ hne
        change ((E v).toNat • Finsupp.single v (1 : ℤ)) u = 0
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · intro h; exact absurd hu h
    · rw [Finsupp.notMem_support_iff.mp hu]
      exact Finset.sum_eq_zero fun v hv => by
        change ((E v).toNat • Finsupp.single v (1 : ℤ)) u = 0
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun heq : u = v => hu (heq ▸ hv)), smul_zero]
  rw [hE_sum] at hf_sm
  let D_raw : Stage2.Div ℚ := (E + divFuncRaw f) - (3 : ℕ) • Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)
  have hD_deg : degDiv D_raw = 0 := by
    dsimp only [D_raw]
    rw [map_sub, map_add, map_nsmul, hE_deg, degDiv_divFuncRaw, degDiv_single, placeDeg_ptPlace]
    norm_num
  have hD_mem : D_raw ∈ Div0 ℚ := hD_deg
  refine ⟨⟨D_raw, hD_mem⟩, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with h1 | h2
    · exact hf_sm h1
    · have h3P0 : redPts13 ((3 : ℕ) • Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) ⊆
          redPts13 (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) := by
        have h3 : (3 : ℕ) • Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ) =
            Finsupp.single (ptPlace (P0_pt ℚ)) 1 +
            (Finsupp.single (ptPlace (P0_pt ℚ)) 1 + Finsupp.single (ptPlace (P0_pt ℚ)) 1) := by abel
        rw [h3]
        exact (redPts13_add_subset _ _).trans (Finset.union_subset (Finset.Subset.refl _)
          ((redPts13_add_subset _ _).trans (Finset.union_subset (Finset.Subset.refl _) (Finset.Subset.refl _))))
      exact smoothAt13_ratPt (P0_pt ℚ) (h3P0 h2)
  · change mkPic0 D_raw hD_deg = x
    rw [hE_eq, mkPic0_eq_iff]
    refine ⟨f, ?_⟩
    dsimp only [D_raw]; rw [ptPlace_P0 ℚ]; abel

end BdmtvSplitCartan13.Stage4
