import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteen
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterResidual
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterAlgebraCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`, Intersection Algebra Core): `ptInter13`, `pairS13`, `gaussV13`, and Smooth `v13_evalV_eq_pairS13`

Develops the `O13` / `v13` intersection-pairing algebra over `Qbar = AlgebraicClosure ℚ`:
1. `ptInter13`, `pairS13`: multiplicative 13-adic local intersection pairing on `QfPoint Qbar`
   with `pairS13 P E = 1` whenever `redPt13 P ∉ redPts13 E` (even if `S13_pt ∈ redPts13 E`!).
2. `gaussV13`: multiplicative Gauss norm on `MvPolynomial σ Qbar` (`gaussV13 (p * q) = gaussV13 p * gaussV13 q`).
3. `v13_evalV_eq_pairS13` and `v13_evalV_le_pairS13`: for any smooth `P : QfPoint Qbar`
   (`redPt13 P ≠ S13_pt`) and any form `F : V d O13` primitive mod 13,
   `v13 (evalV d F p.x p.y p.z) = pairS13 P (divHom d FK hFK)`.
4. `v13_inter13_eq_pairS13_div`: bridges `inter13 (ptDiff P (P0_pt ℚ)) E` to
   `pairS13 PK (mapDiv ι E.1) / pairS13 (P0_pt Qbar) (mapDiv ι E.1)` for ANY `E : Div0 ℚ`
   disjoint from `ptDiff P (P0_pt ℚ)` (NO `SmoothAt13 E` required!).
-/

namespace BdmtvSplitCartan13.Stage4

open Stage2
open scoped Classical

private noncomputable abbrev ιQbar : ℚ →+* Qbar := Rat.castHom Qbar
noncomputable abbrev iZO13 : ℤ →+* O13 := Int.castRingHom O13
noncomputable abbrev iO13 : O13 →+* Qbar := O13.subtype

lemma coe_mul13 (a b : O13) : ((a * b : O13) : Qbar) = (a : Qbar) * (b : Qbar) := rfl
lemma coe_add13 (a b : O13) : ((a + b : O13) : Qbar) = (a : Qbar) + (b : Qbar) := rfl
lemma coe_sub13 (a b : O13) : ((a - b : O13) : Qbar) = (a : Qbar) - (b : Qbar) := rfl
lemma coe_neg13 (a : O13) : ((-a : O13) : Qbar) = -(a : Qbar) := rfl
lemma coe_zero13 : ((0 : O13) : Qbar) = 0 := rfl
lemma coe_one13 : ((1 : O13) : Qbar) = 1 := rfl
lemma coe_pow13 (a : O13) (n : ℕ) : ((a ^ n : O13) : Qbar) = (a : Qbar) ^ n := map_pow O13.subtype a n
lemma coe_int13 (n : ℤ) : ((n : O13) : Qbar) = (n : Qbar) := map_intCast O13.subtype n
lemma coe_two13 : ((2 : O13) : Qbar) = 2 := rfl
lemma coe_three13 : ((3 : O13) : Qbar) = 3 := rfl
lemma coe_four13 : ((4 : O13) : Qbar) = 4 := rfl
lemma coe_six13 : ((6 : O13) : Qbar) = 6 := rfl
lemma coe_nine13 : ((9 : O13) : Qbar) = 9 := rfl
lemma coe_qfPoly13 (a b c : O13) : ((qfPoly a b c : O13) : Qbar) = qfPoly (a : Qbar) (b : Qbar) (c : Qbar) := by
  simp only [qfPoly, coe_add13, coe_sub13, coe_mul13, coe_pow13, coe_two13, coe_three13]
lemma mapV_evalV_O13 {d : ℕ} (F : V d O13) (x y z : O13) :
    evalV d (mapV d iO13 F) (x : Qbar) (y : Qbar) (z : Qbar) = ((evalV d F x y z : O13) : Qbar) :=
  (mapV_evalV d iO13 F x y z).symm

private lemma mul_max_v13 (x y z : O13.ValueGroup) : x * max y z = max (x * y) (x * z) := by
  rcases le_total y z with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]

/-! ## Section 1: Multiplicative `13`-Adic Point & Divisor Intersection `ptInter13`, `pairS13` -/

/-- Multiplicative `13`-adic size of a triple in `O13`: `max (v13 a) (max (v13 b) (v13 c))`. -/
noncomputable def minVal3_13 (a b c : O13) : O13.ValueGroup :=
  max (v13 (a : Qbar)) (max (v13 (b : Qbar)) (v13 (c : Qbar)))

lemma minVal3_13_le_one (a b c : O13) : minVal3_13 a b c ≤ 1 :=
  max_le (O13.valuation_le_one a) (max_le (O13.valuation_le_one b) (O13.valuation_le_one c))

lemma minVal3_13_smul_unit (u : O13ˣ) (a b c : O13) :
    minVal3_13 (u.1 * a) (u.1 * b) (u.1 * c) = minVal3_13 a b c := by
  have hu : v13 (u.1 : Qbar) = 1 := (isUnit_O13_iff_v13_eq_one u.1).mp u.isUnit
  simp only [minVal3_13, coe_mul13, map_mul, hu, one_mul]

lemma minVal3_13_neg (a b c : O13) : minVal3_13 (-a) (-b) (-c) = minVal3_13 a b c := by
  simp only [minVal3_13, coe_neg13, Valuation.map_neg]

lemma minVal3_13_eq_zero_iff (a b c : O13) :
    minVal3_13 a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold minVal3_13
  constructor
  · intro h
    have hle : max (v13 (a : Qbar)) (max (v13 (b : Qbar)) (v13 (c : Qbar))) ≤ 0 := le_of_eq h
    have ha : v13 (a : Qbar) = 0 := le_antisymm ((le_max_left _ _).trans hle) zero_le
    have hb : v13 (b : Qbar) = 0 := le_antisymm ((le_max_left _ _).trans ((le_max_right _ _).trans hle)) zero_le
    have hc : v13 (c : Qbar) = 0 := le_antisymm ((le_max_right _ _).trans ((le_max_right _ _).trans hle)) zero_le
    exact ⟨Subtype.ext ((Valuation.zero_iff v13).mp ha),
      Subtype.ext ((Valuation.zero_iff v13).mp hb),
      Subtype.ext ((Valuation.zero_iff v13).mp hc)⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

lemma minVal3_13_eq_one_iff (a b c : O13) :
    minVal3_13 a b c = 1 ↔ ψ13 a ≠ 0 ∨ ψ13 b ≠ 0 ∨ ψ13 c ≠ 0 := by
  have ha := O13.valuation_le_one a
  have hb := O13.valuation_le_one b
  have hc := O13.valuation_le_one c
  have hiff : ∀ x : O13, v13 (x : Qbar) = 1 ↔ ψ13 x ≠ 0 := fun x =>
    (isUnit_O13_iff_v13_eq_one x).symm.trans (isUnit_O13_iff_ψ13_ne_zero x)
  rw [← hiff a, ← hiff b, ← hiff c]
  constructor
  · intro h
    by_contra hall; push Not at hall
    have hlt1 : v13 (a : Qbar) < 1 := lt_of_le_of_ne ha hall.1
    have hlt2 : v13 (b : Qbar) < 1 := lt_of_le_of_ne hb hall.2.1
    have hlt3 : v13 (c : Qbar) < 1 := lt_of_le_of_ne hc hall.2.2
    exact ne_of_lt (max_lt hlt1 (max_lt hlt2 hlt3)) h
  · rintro (h | h | h)
    · exact le_antisymm (minVal3_13_le_one a b c) (h ▸ le_max_left _ _)
    · exact le_antisymm (minVal3_13_le_one a b c) (h ▸ le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_antisymm (minVal3_13_le_one a b c) (h ▸ le_trans (le_max_right _ _) (le_max_right _ _))

lemma primPt13_unit_scale {P : QfPoint Qbar} (p q : PrimPt13 P) :
    ∃ u : O13ˣ, p.x = u.1 * q.x ∧ p.y = u.1 * q.y ∧ p.z = u.1 * q.z := by
  have heq : mkPt (p.x : Qbar) (p.y : Qbar) (p.z : Qbar) p.hneK p.hQK =
      mkPt (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) q.hneK q.hQK := p.hP.symm.trans q.hP
  rcases mkPt_eq_iff.mp heq with ⟨c, hc, hx, hy, hz⟩
  have hv_max : ∀ r : PrimPt13 P, max (v13 (r.x : Qbar)) (max (v13 (r.y : Qbar)) (v13 (r.z : Qbar))) = 1 :=
    fun r => (minVal3_13_eq_one_iff r.x r.y r.z).mpr r.hred
  have hvc : v13 c = 1 := by
    have h1 := hv_max p
    rw [hx, hy, hz, map_mul, map_mul, map_mul, ← mul_max_v13, ← mul_max_v13, hv_max q, mul_one] at h1
    exact h1
  have hc_mem : c ∈ O13 := (O13.valuation_le_one_iff c).mp (le_of_eq hvc)
  have hu : IsUnit (⟨c, hc_mem⟩ : O13) := (isUnit_O13_iff_v13_eq_one ⟨c, hc_mem⟩).mpr hvc
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨u, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (p.x : Qbar) = (u.1 : Qbar) * (q.x : Qbar); rw [hu_eq]; exact hx
  · change (p.y : Qbar) = (u.1 : Qbar) * (q.y : Qbar); rw [hu_eq]; exact hy
  · change (p.z : Qbar) = (u.1 : Qbar) * (q.z : Qbar); rw [hu_eq]; exact hz

/-- Multiplicative `13`-adic local intersection size between `P, Q : QfPoint Qbar`. -/
noncomputable def ptInter13 (P Q : QfPoint Qbar) : O13.ValueGroup :=
  let p := Classical.choice (exists_primPt13 P)
  let q := Classical.choice (exists_primPt13 Q)
  minVal3_13 (p.y * q.z - p.z * q.y) (p.z * q.x - p.x * q.z) (p.x * q.y - p.y * q.x)

lemma ptInter13_eq_of_primPt13 {P Q : QfPoint Qbar} (p : PrimPt13 P) (q : PrimPt13 Q) :
    ptInter13 P Q = minVal3_13 (p.y * q.z - p.z * q.y) (p.z * q.x - p.x * q.z) (p.x * q.y - p.y * q.x) := by
  unfold ptInter13
  obtain ⟨up, hpx, hpy, hpz⟩ := primPt13_unit_scale (Classical.choice (exists_primPt13 P)) p
  obtain ⟨uq, hqx, hqy, hqz⟩ := primPt13_unit_scale (Classical.choice (exists_primPt13 Q)) q
  dsimp only
  rw [hpx, hpy, hpz, hqx, hqy, hqz]
  have h1 : up.1 * p.y * (uq.1 * q.z) - up.1 * p.z * (uq.1 * q.y) = (up * uq).1 * (p.y * q.z - p.z * q.y) := by
    simp only [Units.val_mul]; ring
  have h2 : up.1 * p.z * (uq.1 * q.x) - up.1 * p.x * (uq.1 * q.z) = (up * uq).1 * (p.z * q.x - p.x * q.z) := by
    simp only [Units.val_mul]; ring
  have h3 : up.1 * p.x * (uq.1 * q.y) - up.1 * p.y * (uq.1 * q.x) = (up * uq).1 * (p.x * q.y - p.y * q.x) := by
    simp only [Units.val_mul]; ring
  rw [h1, h2, h3, minVal3_13_smul_unit]

lemma ptInter13_le_one (P Q : QfPoint Qbar) : ptInter13 P Q ≤ 1 :=
  minVal3_13_le_one _ _ _

lemma ptInter13_symm (P Q : QfPoint Qbar) : ptInter13 P Q = ptInter13 Q P := by
  obtain ⟨p⟩ := exists_primPt13 P
  obtain ⟨q⟩ := exists_primPt13 Q
  rw [ptInter13_eq_of_primPt13 p q, ptInter13_eq_of_primPt13 q p, ← minVal3_13_neg]
  congr 1 <;> ring

lemma ptInter13_ne_zero_iff (P Q : QfPoint Qbar) : ptInter13 P Q ≠ 0 ↔ P ≠ Q := by
  obtain ⟨p⟩ := exists_primPt13 P
  obtain ⟨q⟩ := exists_primPt13 Q
  rw [ptInter13_eq_of_primPt13 p q, ne_eq, minVal3_13_eq_zero_iff]
  constructor
  · intro h hPQ
    subst hPQ
    obtain ⟨u, hx, hy, hz⟩ := primPt13_unit_scale p q
    exact h ⟨by rw [hy, hz]; ring, by rw [hz, hx]; ring, by rw [hx, hy]; ring⟩
  · intro hne ⟨h1, h2, h3⟩
    apply hne
    rw [p.hP, q.hP, mkPt_eq_iff]
    have h1' : (p.y : Qbar) * (q.z : Qbar) = (p.z : Qbar) * (q.y : Qbar) :=
      sub_eq_zero.mp (congrArg Subtype.val h1)
    have h2' : (p.z : Qbar) * (q.x : Qbar) = (p.x : Qbar) * (q.z : Qbar) :=
      sub_eq_zero.mp (congrArg Subtype.val h2)
    have h3' : (p.x : Qbar) * (q.y : Qbar) = (p.y : Qbar) * (q.x : Qbar) :=
      sub_eq_zero.mp (congrArg Subtype.val h3)
    rcases q.hneK with hqx | hqy | hqz
    · refine ⟨(p.x : Qbar) / (q.x : Qbar), ?_, by field_simp [hqx],
        by field_simp [hqx]; linear_combination -h3', by field_simp [hqx]; linear_combination h2'⟩
      intro h0
      have hpx0 : (p.x : Qbar) = 0 := (div_eq_zero_iff.mp h0).resolve_right hqx
      have hpy0 : (p.y : Qbar) = 0 := (mul_eq_zero.mp (by linear_combination -h3' + hpx0 * (q.y : Qbar))).resolve_right hqx
      have hpz0 : (p.z : Qbar) = 0 := (mul_eq_zero.mp (by linear_combination h2' + hpx0 * (q.z : Qbar))).resolve_right hqx
      rcases p.hneK with h | h | h <;> exact h (by assumption)
    · refine ⟨(p.y : Qbar) / (q.y : Qbar), ?_, by field_simp [hqy]; linear_combination h3',
        by field_simp [hqy], by field_simp [hqy]; linear_combination -h1'⟩
      intro h0
      have hpy0 : (p.y : Qbar) = 0 := (div_eq_zero_iff.mp h0).resolve_right hqy
      have hpx0 : (p.x : Qbar) = 0 := (mul_eq_zero.mp (by linear_combination h3' + hpy0 * (q.x : Qbar))).resolve_right hqy
      have hpz0 : (p.z : Qbar) = 0 := (mul_eq_zero.mp (by linear_combination -h1' + hpy0 * (q.z : Qbar))).resolve_right hqy
      rcases p.hneK with h | h | h <;> exact h (by assumption)
    · refine ⟨(p.z : Qbar) / (q.z : Qbar), ?_, by field_simp [hqz]; linear_combination -h2',
        by field_simp [hqz]; linear_combination h1', by field_simp [hqz]⟩
      intro h0
      have hpz0 : (p.z : Qbar) = 0 := (div_eq_zero_iff.mp h0).resolve_right hqz
      have hpx0 : (p.x : Qbar) = 0 := (mul_eq_zero.mp (by linear_combination -h2' + hpz0 * (q.x : Qbar))).resolve_right hqz
      have hpy0 : (p.y : Qbar) = 0 := (mul_eq_zero.mp (by linear_combination h1' + hpz0 * (q.y : Qbar))).resolve_right hqz
      rcases p.hneK with h | h | h <;> exact h (by assumption)

lemma ptInter13_eq_one_iff (P Q : QfPoint Qbar) : ptInter13 P Q = 1 ↔ redPt13 P ≠ redPt13 Q := by
  obtain ⟨p⟩ := exists_primPt13 P
  obtain ⟨q⟩ := exists_primPt13 Q
  have hrP : redPt13 P = mkPt (ψ13 p.x) (ψ13 p.y) (ψ13 p.z) p.hred (by simpa [qfPoly, map_ofNat] using congrArg ψ13 p.hQ) := by
    conv_lhs => rw [p.hP]
    exact redPt13_mkPt_primitive p.hQ p.hred
  have hrQ : redPt13 Q = mkPt (ψ13 q.x) (ψ13 q.y) (ψ13 q.z) q.hred (by simpa [qfPoly, map_ofNat] using congrArg ψ13 q.hQ) := by
    conv_lhs => rw [q.hP]
    exact redPt13_mkPt_primitive q.hQ q.hred
  rw [ptInter13_eq_of_primPt13 p q, minVal3_13_eq_one_iff, hrP, hrQ]
  conv_rhs => rw [ne_eq, mkPt_eq_iff]
  simp only [map_sub, map_mul]
  constructor
  · rintro (h | h | h) ⟨c, _, hx, hy, hz⟩
    · exact h (by rw [hy, hz]; ring)
    · exact h (by rw [hz, hx]; ring)
    · exact h (by rw [hx, hy]; ring)
  · intro hne
    by_contra hall; push Not at hall
    apply hne
    rcases q.hred with hqx | hqy | hqz
    · refine ⟨ψ13 p.x / ψ13 q.x, ?_, by field_simp [hqx],
        by field_simp [hqx]; linear_combination -hall.2.2, by field_simp [hqx]; linear_combination hall.2.1⟩
      intro h0
      have hpx0 : ψ13 p.x = 0 := (div_eq_zero_iff.mp h0).resolve_right hqx
      have hpy0 : ψ13 p.y = 0 := (mul_eq_zero.mp (by linear_combination -hall.2.2 + hpx0 * ψ13 q.y)).resolve_right hqx
      have hpz0 : ψ13 p.z = 0 := (mul_eq_zero.mp (by linear_combination hall.2.1 + hpx0 * ψ13 q.z)).resolve_right hqx
      rcases p.hred with h | h | h <;> exact h (by assumption)
    · refine ⟨ψ13 p.y / ψ13 q.y, ?_, by field_simp [hqy]; linear_combination hall.2.2,
        by field_simp [hqy], by field_simp [hqy]; linear_combination -hall.1⟩
      intro h0
      have hpy0 : ψ13 p.y = 0 := (div_eq_zero_iff.mp h0).resolve_right hqy
      have hpx0 : ψ13 p.x = 0 := (mul_eq_zero.mp (by linear_combination hall.2.2 + hpy0 * ψ13 q.x)).resolve_right hqy
      have hpz0 : ψ13 p.z = 0 := (mul_eq_zero.mp (by linear_combination -hall.1 + hpy0 * ψ13 q.z)).resolve_right hqy
      rcases p.hred with h | h | h <;> exact h (by assumption)
    · refine ⟨ψ13 p.z / ψ13 q.z, ?_, by field_simp [hqz]; linear_combination -hall.2.1,
        by field_simp [hqz]; linear_combination hall.1, by field_simp [hqz]⟩
      intro h0
      have hpz0 : ψ13 p.z = 0 := (div_eq_zero_iff.mp h0).resolve_right hqz
      have hpx0 : ψ13 p.x = 0 := (mul_eq_zero.mp (by linear_combination -hall.2.1 + hpz0 * ψ13 q.x)).resolve_right hqz
      have hpy0 : ψ13 p.y = 0 := (mul_eq_zero.mp (by linear_combination hall.1 + hpz0 * ψ13 q.y)).resolve_right hqz
      rcases p.hred with h | h | h <;> exact h (by assumption)

/-- Multiplicative `13`-adic divisor intersection pairing `pairS13 P D : O13.ValueGroup`. -/
noncomputable def pairS13 (P : QfPoint Qbar) (D : Stage2.Div Qbar) : O13.ValueGroup :=
  ∏ v ∈ D.support, (ptInter13 P (ptOfPlaceQbar v)) ^ (D v)

lemma pairS13_zero (P : QfPoint Qbar) : pairS13 P 0 = 1 := by simp [pairS13]

lemma pairS13_single (P Q : QfPoint Qbar) (k : ℤ) :
    pairS13 P (Finsupp.single (ptPlace Q) k) = if k = 0 then 1 else (ptInter13 P Q) ^ k := by
  by_cases hk : k = 0
  · subst hk; simp [pairS13]
  · simp [pairS13, hk, Finsupp.support_single_ne_zero _ hk, ptOfPlaceQbar_ptPlace]

lemma pairS13_single_one (P Q : QfPoint Qbar) :
    pairS13 P (Finsupp.single (ptPlace Q) 1) = ptInter13 P Q := by
  simp [pairS13_single]

lemma pairS13_ne_zero {P : QfPoint Qbar} {D : Stage2.Div Qbar} (hP : ptPlace P ∉ D.support) :
    pairS13 P D ≠ 0 := by
  unfold pairS13
  refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ ?_
  rw [ptInter13_ne_zero_iff]
  intro hEq; apply hP; rwa [← ptPlace_ptOfPlaceQbar v, ← hEq] at hv

lemma pairS13_eq_prod_subset {P : QfPoint Qbar} {D : Stage2.Div Qbar} {s : Finset (Place Qbar)}
    (hs : D.support ⊆ s) :
    pairS13 P D = ∏ v ∈ s, (ptInter13 P (ptOfPlaceQbar v)) ^ (D v) := by
  unfold pairS13
  exact Finset.prod_subset hs fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, zpow_zero]

lemma pairS13_add {P : QfPoint Qbar} {D E : Stage2.Div Qbar}
    (hD : ptPlace P ∉ D.support) (hE : ptPlace P ∉ E.support) :
    pairS13 P (D + E) = pairS13 P D * pairS13 P E := by
  let s := D.support ∪ E.support
  rw [pairS13_eq_prod_subset (Finsupp.support_add.trans (Finset.Subset.refl s)),
    pairS13_eq_prod_subset Finset.subset_union_left,
    pairS13_eq_prod_subset Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hne : ptInter13 P (ptOfPlaceQbar v) ≠ 0 := by
    rw [ptInter13_ne_zero_iff]; intro hEq
    rcases Finset.mem_union.mp hv with h | h
    · exact hD (by rwa [← ptPlace_ptOfPlaceQbar v, ← hEq] at h)
    · exact hE (by rwa [← ptPlace_ptOfPlaceQbar v, ← hEq] at h)
  rw [Finsupp.add_apply, zpow_add₀ hne]

lemma pairS13_neg {P : QfPoint Qbar} {D : Stage2.Div Qbar} (hD : ptPlace P ∉ D.support) :
    pairS13 P (-D) = (pairS13 P D)⁻¹ := by
  unfold pairS13
  rw [Finsupp.support_neg, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v _ => by simp [zpow_neg]

lemma pairS13_sub {P : QfPoint Qbar} {D E : Stage2.Div Qbar}
    (hD : ptPlace P ∉ D.support) (hE : ptPlace P ∉ E.support) :
    pairS13 P (D - E) = pairS13 P D / pairS13 P E := by
  rw [sub_eq_add_neg, pairS13_add hD (by rwa [Finsupp.support_neg]), pairS13_neg hE, div_eq_mul_inv]

lemma pairS13_zsmul {P : QfPoint Qbar} (k : ℤ) {D : Stage2.Div Qbar} (hD : ptPlace P ∉ D.support) :
    pairS13 P (k • D) = (pairS13 P D) ^ k := by
  by_cases hk : k = 0
  · subst hk; simp [pairS13_zero]
  · rw [pairS13_eq_prod_subset (Finsupp.support_smul (b := k) (g := D)), pairS13, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun v _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

lemma pairS13_le_one_of_nonneg {P : QfPoint Qbar} {D : Stage2.Div Qbar} (hD : 0 ≤ D) :
    pairS13 P D ≤ 1 := by
  unfold pairS13
  refine Finset.prod_le_one' fun v _ => ?_
  have hnn : 0 ≤ D v := hD v
  have hk : D v = ((D v).toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
  rw [hk, zpow_natCast]
  exact pow_le_one₀ zero_le (ptInter13_le_one P (ptOfPlaceQbar v))

lemma pairS13_anti {P : QfPoint Qbar} {D E : Stage2.Div Qbar}
    (hDE : D ≤ E) (hP : ptPlace P ∉ E.support) (hD0 : 0 ≤ D) :
    pairS13 P E ≤ pairS13 P D := by
  have hsub_nn : 0 ≤ E - D := sub_nonneg.mpr hDE
  have hPD : ptPlace P ∉ D.support := fun h => hP (Finsupp.mem_support_iff.mpr (by
    have h1 := hD0 (ptPlace P); have h2 := hDE (ptPlace P)
    have h3 := Finsupp.mem_support_iff.mp h; simp only [Finsupp.zero_apply] at h1; omega))
  have hPsub : ptPlace P ∉ (E - D).support := fun h => by
    have h1 := Finsupp.mem_support_iff.mp h
    rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.mp hP, Finsupp.notMem_support_iff.mp hPD, sub_zero] at h1
    exact h1 rfl
  have hmul : pairS13 P E = pairS13 P D * pairS13 P (E - D) := by
    conv_lhs => rw [show E = D + (E - D) by abel]
    exact pairS13_add hPD hPsub
  rw [hmul]
  exact mul_le_of_le_one_right zero_le (pairS13_le_one_of_nonneg hsub_nn)

lemma pairS13_eq_one_of_disj_redPt13 {P : QfPoint Qbar} {D : Stage2.Div Qbar}
    (hdisj : ∀ v ∈ D.support, redPt13 P ≠ redPt13 (ptOfPlaceQbar v)) :
    pairS13 P D = 1 := by
  unfold pairS13
  exact Finset.prod_eq_one fun v hv => by rw [(ptInter13_eq_one_iff P (ptOfPlaceQbar v)).mpr (hdisj v hv), one_zpow]

lemma pairS13_mapDiv_eq_one_of_notMem_redPts13 {P : QfPoint Qbar} {D : Stage2.Div ℚ}
    (hnot : redPt13 P ∉ redPts13 D) :
    pairS13 P (mapDiv ιQbar D) = 1 :=
  pairS13_eq_one_of_disj_redPt13 fun v hv hEq => hnot (hEq ▸ mem_redPts13_of_support hv)

/-! ## Section 2: Multiplicative Gauss Norm `gaussV13` on `MvPolynomial σ Qbar` -/

/-- Multiplicative `13`-adic Gauss norm on `MvPolynomial σ Qbar`. -/
noncomputable def gaussV13 {σ : Type*} (p : MvPolynomial σ Qbar) : O13.ValueGroup :=
  p.support.sup (fun m => v13 (p.coeff m))

lemma gaussV13_zero {σ : Type*} : gaussV13 (0 : MvPolynomial σ Qbar) = 0 := by
  simp [gaussV13]; rfl

lemma v13_coeff_le_gaussV13 {σ : Type*} (p : MvPolynomial σ Qbar) (m : σ →₀ ℕ) :
    v13 (p.coeff m) ≤ gaussV13 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.le_sup (f := fun m => v13 (p.coeff m)) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]; exact zero_le

lemma gaussV13_le_iff {σ : Type*} (p : MvPolynomial σ Qbar) (g : O13.ValueGroup) :
    gaussV13 p ≤ g ↔ ∀ m, v13 (p.coeff m) ≤ g := by
  unfold gaussV13
  rw [Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ p.support
    · exact h m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]; exact zero_le
  · intro h m _; exact h m

lemma exists_coeff_eq_gaussV13 {σ : Type*} {p : MvPolynomial σ Qbar} (hp : p ≠ 0) :
    ∃ m ∈ p.support, v13 (p.coeff m) = gaussV13 p := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun m => v13 (p.coeff m)) hne
  refine ⟨m, hm, le_antisymm (v13_coeff_le_gaussV13 p m) ?_⟩
  exact Finset.sup_le fun m' hm' => hmax m' hm'

lemma gaussV13_eq_zero_iff {σ : Type*} (p : MvPolynomial σ Qbar) : gaussV13 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext m
    rw [show (0 : MvPolynomial σ Qbar).coeff m = 0 from rfl, ← Valuation.zero_iff v13]
    exact le_antisymm (h ▸ v13_coeff_le_gaussV13 p m) zero_le
  · rintro rfl; exact gaussV13_zero

lemma gaussV13_C_mul {σ : Type*} (c : Qbar) (p : MvPolynomial σ Qbar) :
    gaussV13 (MvPolynomial.C c * p) = v13 c * gaussV13 p := by
  by_cases hc : c = 0
  · subst hc; simp [gaussV13_zero]
  by_cases hp : p = 0
  · subst hp; simp [gaussV13_zero]
  apply le_antisymm
  · rw [gaussV13_le_iff]; intro m
    rw [MvPolynomial.coeff_C_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (v13_coeff_le_gaussV13 p m) zero_le
  · obtain ⟨m, _, hm⟩ := exists_coeff_eq_gaussV13 hp
    rw [← hm, ← map_mul, ← MvPolynomial.coeff_C_mul]
    exact v13_coeff_le_gaussV13 (MvPolynomial.C c * p) m

/-- **Gauss's Lemma for `O13`**: `gaussV13 (p * q) = gaussV13 p * gaussV13 q`. -/
theorem gaussV13_mul {σ : Type*} (p q : MvPolynomial σ Qbar) :
    gaussV13 (p * q) = gaussV13 p * gaussV13 q := by
  by_cases hp : p = 0
  · subst hp; simp [gaussV13_zero]
  by_cases hq : q = 0
  · subst hq; simp [gaussV13_zero]
  obtain ⟨mp, hmp, hgp⟩ := exists_coeff_eq_gaussV13 hp
  obtain ⟨mq, hmq, hgq⟩ := exists_coeff_eq_gaussV13 hq
  have hcp : p.coeff mp ≠ 0 := MvPolynomial.mem_support_iff.mp hmp
  have hcq : q.coeff mq ≠ 0 := MvPolynomial.mem_support_iff.mp hmq
  let p' : MvPolynomial σ Qbar := MvPolynomial.C (p.coeff mp)⁻¹ * p
  let q' : MvPolynomial σ Qbar := MvPolynomial.C (q.coeff mq)⁻¹ * q
  have hgp' : gaussV13 p' = 1 := by
    rw [gaussV13_C_mul, map_inv₀, ← hgp, inv_mul_cancel₀ ((Valuation.ne_zero_iff v13).mpr hcp)]
  have hgq' : gaussV13 q' = 1 := by
    rw [gaussV13_C_mul, map_inv₀, ← hgq, inv_mul_cancel₀ ((Valuation.ne_zero_iff v13).mpr hcq)]
  have hp'_O : ∀ m, p'.coeff m ∈ O13 := fun m =>
    (O13.valuation_le_one_iff _).mp ((v13_coeff_le_gaussV13 p' m).trans (le_of_eq hgp'))
  have hq'_O : ∀ m, q'.coeff m ∈ O13 := fun m =>
    (O13.valuation_le_one_iff _).mp ((v13_coeff_le_gaussV13 q' m).trans (le_of_eq hgq'))
  let pO : MvPolynomial σ O13 := ∑ m ∈ p'.support, MvPolynomial.monomial m ⟨p'.coeff m, hp'_O m⟩
  let qO : MvPolynomial σ O13 := ∑ m ∈ q'.support, MvPolynomial.monomial m ⟨q'.coeff m, hq'_O m⟩
  have hpO_map : MvPolynomial.map iO13 pO = p' := by
    ext m; simp only [pO, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p'.support
    · rw [Finset.sum_eq_single m (fun _ _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]; rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun m' hm' => by split_ifs with h; exact absurd (h ▸ hm') hm; rfl
  have hqO_map : MvPolynomial.map iO13 qO = q' := by
    ext m; simp only [qO, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ q'.support
    · rw [Finset.sum_eq_single m (fun _ _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]; rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact Finset.sum_eq_zero fun m' hm' => by split_ifs with h; exact absurd (h ▸ hm') hm; rfl
  have hpO_bar : MvPolynomial.map ψ13 pO ≠ 0 := fun h0 => by
    have hc := congrArg (fun f : MvPolynomial σ k13 => f.coeff mp) h0
    rw [MvPolynomial.coeff_map, show (0 : MvPolynomial σ k13).coeff mp = 0 from rfl] at hc
    have h1 : (pO.coeff mp : Qbar) = 1 := by
      have := congrArg (fun f : MvPolynomial σ Qbar => f.coeff mp) hpO_map
      rw [MvPolynomial.coeff_map] at this
      change iO13 (pO.coeff mp) = 1
      rw [this]; dsimp only [p']; rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hcp]
    have h2 : pO.coeff mp = 1 := Subtype.ext h1
    rw [h2, map_one] at hc; exact one_ne_zero hc
  have hqO_bar : MvPolynomial.map ψ13 qO ≠ 0 := fun h0 => by
    have hc := congrArg (fun f : MvPolynomial σ k13 => f.coeff mq) h0
    rw [MvPolynomial.coeff_map, show (0 : MvPolynomial σ k13).coeff mq = 0 from rfl] at hc
    have h1 : (qO.coeff mq : Qbar) = 1 := by
      have := congrArg (fun f : MvPolynomial σ Qbar => f.coeff mq) hqO_map
      rw [MvPolynomial.coeff_map] at this
      change iO13 (qO.coeff mq) = 1
      rw [this]; dsimp only [q']; rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hcq]
    have h2 : qO.coeff mq = 1 := Subtype.ext h1
    rw [h2, map_one] at hc; exact one_ne_zero hc
  have hpq_bar : MvPolynomial.map ψ13 (pO * qO) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hpO_bar hqO_bar
  have hgpq' : gaussV13 (p' * q') = 1 := by
    have hle1 : gaussV13 (p' * q') ≤ 1 := by
      rw [gaussV13_le_iff]; intro m
      rw [← hpO_map, ← hqO_map, ← map_mul, MvPolynomial.coeff_map]
      exact O13.valuation_le_one ((pO * qO).coeff m)
    apply le_antisymm hle1
    by_contra hlt; push Not at hlt
    apply hpq_bar; ext m
    rw [MvPolynomial.coeff_map, show (0 : MvPolynomial σ k13).coeff m = 0 from rfl, ψ13_eq_zero_iff]
    have hcm : ((pO * qO).coeff m : Qbar) = (p' * q').coeff m := by
      rw [← hpO_map, ← hqO_map, ← map_mul, MvPolynomial.coeff_map]; rfl
    rw [hcm]; exact lt_of_le_of_lt (v13_coeff_le_gaussV13 (p' * q') m) hlt
  have heq : p' * q' = MvPolynomial.C ((p.coeff mp)⁻¹ * (q.coeff mq)⁻¹) * (p * q) := by
    dsimp only [p', q']; rw [map_mul]; ring
  rw [heq, gaussV13_C_mul, map_mul, map_inv₀, map_inv₀, hgp, hgq] at hgpq'
  have hgp0 : gaussV13 p ≠ 0 := (gaussV13_eq_zero_iff p).not.mpr hp
  have hgq0 : gaussV13 q ≠ 0 := (gaussV13_eq_zero_iff q).not.mpr hq
  calc gaussV13 (p * q) = (gaussV13 p * gaussV13 q) * (((gaussV13 p)⁻¹ * (gaussV13 q)⁻¹) * gaussV13 (p * q)) := by
        rw [← mul_assoc]; field_simp [hgp0, hgq0]
    _ = gaussV13 p * gaussV13 q := by rw [hgpq', mul_one]

lemma gaussV13_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ Qbar) :
    gaussV13 (∏ i ∈ s, f i) = ∏ i ∈ s, gaussV13 (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : gaussV13 (1 : MvPolynomial σ Qbar) = 1 := by
      apply le_antisymm
      · rw [gaussV13_le_iff]; intro m
        by_cases hm : m = 0
        · subst hm; simp
        · simp [MvPolynomial.coeff_one, Ne.symm hm]
      · simpa using v13_coeff_le_gaussV13 (1 : MvPolynomial σ Qbar) 0
    exact h1
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, gaussV13_mul, ih]

lemma gaussV13_lin3 (a b c : O13) :
    gaussV13 (MvPolynomial.C (a : Qbar) * MvPolynomial.X (0 : Fin 3) +
      MvPolynomial.C (b : Qbar) * MvPolynomial.X 1 +
      MvPolynomial.C (c : Qbar) * MvPolynomial.X 2) = minVal3_13 a b c := by
  let P := MvPolynomial.C (a : Qbar) * MvPolynomial.X (0 : Fin 3) +
      MvPolynomial.C (b : Qbar) * MvPolynomial.X 1 +
      MvPolynomial.C (c : Qbar) * MvPolynomial.X 2
  have hc0 : P.coeff (Finsupp.single 0 1) = (a : Qbar) := by
    simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff, Fin.isValue, one_ne_zero, and_false, or_false]
    norm_num
  have hc1 : P.coeff (Finsupp.single 1 1) = (b : Qbar) := by
    simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff, Fin.isValue, one_ne_zero, and_false, or_false]
    norm_num
  have hc2 : P.coeff (Finsupp.single 2 1) = (c : Qbar) := by
    simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff, Fin.isValue, one_ne_zero, and_false, or_false]
    norm_num
  apply le_antisymm
  · rw [gaussV13_le_iff]; intro m
    by_cases h0 : m = Finsupp.single 0 1
    · rw [h0, hc0]; exact le_max_left _ _
    by_cases h1 : m = Finsupp.single 1 1
    · rw [h1, hc1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    by_cases h2 : m = Finsupp.single 2 1
    · rw [h2, hc2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hcm : P.coeff m = 0 := by
      simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), mul_zero, add_zero]
    rw [hcm, map_zero]; exact zero_le
  · exact max_le (by have h := v13_coeff_le_gaussV13 P (Finsupp.single 0 1); rwa [hc0] at h)
      (max_le (by have h := v13_coeff_le_gaussV13 P (Finsupp.single 1 1); rwa [hc1] at h)
        (by have h := v13_coeff_le_gaussV13 P (Finsupp.single 2 1); rwa [hc2] at h))

lemma gaussV13_lin2 (a b : O13) :
    gaussV13 (MvPolynomial.C (a : Qbar) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (b : Qbar) * MvPolynomial.X 1) = max (v13 (a : Qbar)) (v13 (b : Qbar)) := by
  let P := MvPolynomial.C (a : Qbar) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (b : Qbar) * MvPolynomial.X 1
  have hc0 : P.coeff (Finsupp.single 0 1) = (a : Qbar) := by
    simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff, Fin.isValue, one_ne_zero, and_false, or_false]
    norm_num
  have hc1 : P.coeff (Finsupp.single 1 1) = (b : Qbar) := by
    simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff, Fin.isValue, one_ne_zero, and_false, or_false]
    norm_num
  apply le_antisymm
  · rw [gaussV13_le_iff]; intro m
    by_cases h0 : m = Finsupp.single 0 1
    · rw [h0, hc0]; exact le_max_left _ _
    by_cases h1 : m = Finsupp.single 1 1
    · rw [h1, hc1]; exact le_max_right _ _
    have hcm : P.coeff m = 0 := by
      simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        if_neg (Ne.symm h0), if_neg (Ne.symm h1), mul_zero, add_zero]
    rw [hcm, map_zero]; exact zero_le
  · exact max_le (by have h := v13_coeff_le_gaussV13 P (Finsupp.single 0 1); rwa [hc0] at h)
      (by have h := v13_coeff_le_gaussV13 P (Finsupp.single 1 1); rwa [hc1] at h)

lemma gaussV13_sum_monomial {σ ι : Type*} [Fintype ι] (e : ι → (σ →₀ ℕ)) (he : Function.Injective e)
    (c : ι → Qbar) :
    gaussV13 (∑ i : ι, MvPolynomial.monomial (e i) (c i)) =
      Finset.univ.sup (fun i => v13 (c i)) := by
  let P := ∑ i : ι, MvPolynomial.monomial (e i) (c i)
  have hce : ∀ i, P.coeff (e i) = c i := fun i => by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single i (fun j _ hne => if_neg (fun h => hne (he h))) (fun h => absurd (Finset.mem_univ i) h),
      if_pos rfl]
  apply le_antisymm
  · rw [gaussV13_le_iff]; intro m
    by_cases hm : ∃ i, e i = m
    · rcases hm with ⟨i, rfl⟩; rw [hce i]; exact Finset.le_sup (f := fun i => v13 (c i)) (Finset.mem_univ i)
    · push Not at hm
      have h0 : P.coeff m = 0 := by
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun i _ => if_neg (hm i)
      rw [h0, map_zero]; exact zero_le
  · exact Finset.sup_le fun i _ => by rw [← hce i]; exact v13_coeff_le_gaussV13 P (e i)

/-! ## Section 3: Smooth Transversal Linear Form and `v13_evalV_eq_pairS13` -/

/-- Cramer's rule valuation identity for a smooth 2×2 system over `O13`. -/
lemma v13_lin_eq_max_of_smooth_system {a b c d u v e1 e2 : O13}
    (hdet : IsUnit (a * d - b * c))
    (hu : v13 (u : Qbar) < 1) (hv : v13 (v : Qbar) < 1)
    (he1 : v13 (e1 : Qbar) ≤ max (v13 (u : Qbar)) (v13 (v : Qbar)) ^ 2)
    (h1 : a * u + b * v + e1 = 0) (h2 : c * u + d * v = e2) :
    v13 (e2 : Qbar) = max (v13 (u : Qbar)) (v13 (v : Qbar)) := by
  set M := max (v13 (u : Qbar)) (v13 (v : Qbar))
  have hle : v13 (e2 : Qbar) ≤ M := by
    have h2' : (e2 : Qbar) = (c : Qbar) * (u : Qbar) + (d : Qbar) * (v : Qbar) := by
      simpa using congrArg Subtype.val h2.symm
    rw [h2']
    refine le_trans (v13.map_add _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one c)) (le_max_left _ _)
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one d)) (le_max_right _ _)
  have hdet1 : v13 ((a * d - b * c : O13) : Qbar) = 1 := (isUnit_O13_iff_v13_eq_one _).mp hdet
  have hcu : (a * d - b * c) * u = -(b * e2 + d * e1) := by linear_combination d * h1 - b * h2
  have hcv : (a * d - b * c) * v = a * e2 + c * e1 := by linear_combination -c * h1 + a * h2
  have hMu : v13 (u : Qbar) ≤ max (v13 (e2 : Qbar)) (M ^ 2) := by
    have h := congrArg (fun x : O13 => v13 (x : Qbar)) hcu
    rw [coe_mul13, map_mul, hdet1, one_mul, coe_neg13, Valuation.map_neg, coe_add13] at h
    rw [h]
    refine le_trans (v13.map_add _ _) (max_le ?_ ?_)
    · rw [coe_mul13, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one b)) (le_max_left _ _)
    · rw [coe_mul13, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one d)) (le_trans he1 (le_max_right _ _))
  have hMv : v13 (v : Qbar) ≤ max (v13 (e2 : Qbar)) (M ^ 2) := by
    have h := congrArg (fun x : O13 => v13 (x : Qbar)) hcv
    rw [coe_mul13, map_mul, hdet1, one_mul, coe_add13] at h
    rw [h]
    refine le_trans (v13.map_add _ _) (max_le ?_ ?_)
    · rw [coe_mul13, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one a)) (le_max_left _ _)
    · rw [coe_mul13, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one c)) (le_trans he1 (le_max_right _ _))
  have hMle : M ≤ max (v13 (e2 : Qbar)) (M ^ 2) := max_le hMu hMv
  by_cases hM0 : M = 0
  · rw [hM0] at hle ⊢; exact le_antisymm hle zero_le
  · have hMlt : M < 1 := max_lt hu hv
    have hM2lt : M ^ 2 < M := by
      rw [sq]; exact mul_lt_of_lt_one_right (lt_of_le_of_ne zero_le (Ne.symm hM0)) hMlt
    rcases max_choice (v13 (e2 : Qbar)) (M ^ 2) with hmax | hmax
    · rw [hmax] at hMle; exact le_antisymm hle hMle
    · rw [hmax] at hMle; exact absurd (lt_of_le_of_lt hMle hM2lt) (lt_irrefl _)

/-- Over `O13`, if `g ∈ O13[X]` has `g_bar ≠ 0` and `ψ13 (g.coeff 0) = 0`, then `g` has a root in `Qbar`
with `v13 < 1`. -/
private lemma exists_small_root_of_poly_O13 (g : Polynomial O13)
    (hg_bar : g.map ψ13 ≠ 0) (hg0 : ψ13 (g.coeff 0) = 0) :
    ∃ t : Qbar, (g.map iO13).eval t = 0 ∧ v13 t < 1 := by
  let gK : Polynomial Qbar := g.map iO13
  have hgK_ne : gK ≠ 0 := fun h0 => hg_bar (by
    ext n; rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    have h := congrArg (fun p : Polynomial Qbar => p.coeff n) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h
    rw [show g.coeff n = 0 from Subtype.ext h, map_zero])
  have h0_lt : v13 (gK.coeff 0) < 1 := by
    rw [Polynomial.coeff_map]; exact (ψ13_eq_zero_iff (g.coeff 0)).mp hg0
  have hpos_deg : 0 < gK.natDegree := by
    by_contra h0; push Not at h0
    have hd0 : gK.natDegree = 0 := Nat.le_zero.mp h0
    apply hg_bar; ext n; rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n = 0
    · subst hn; exact hg0
    · have hc : gK.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_map] at hc
      rw [show g.coeff n = 0 from Subtype.ext hc, map_zero]
  have hsplit : gK.Splits := IsAlgClosed.splits gK
  obtain ⟨r, hr⟩ : ∃ r ∈ gK.roots, v13 r < 1 := by
    by_contra hall; push Not at hall
    have hge : ∀ r ∈ gK.roots, (1 : O13.ValueGroup) ≤ v13 r := hall
    have hprod_ge : (1 : O13.ValueGroup) ≤ (gK.roots.map v13).prod := by
      have : ∀ s : Multiset Qbar, (∀ r ∈ s, (1 : O13.ValueGroup) ≤ v13 r) → (1 : O13.ValueGroup) ≤ (s.map v13).prod := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h; rw [Multiset.map_cons, Multiset.prod_cons]
          exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a s)) (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
      exact this gK.roots hge
    -- Factor `gK = C lc * ∏ (X - C r)`: evaluate at 0!
    have hfac := Polynomial.Splits.eq_prod_roots hsplit
    have hc0_eq : gK.coeff 0 = gK.leadingCoeff * (gK.roots.map (fun r => -r)).prod := by
      have hev := congrArg (Polynomial.eval 0) hfac
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map] at hev
      simpa [Function.comp_def] using hev
    have hv_prod : v13 ((gK.roots.map (fun r => -r)).prod) = (gK.roots.map v13).prod := by
      have : ∀ s : Multiset Qbar, v13 ((s.map (fun r => -r)).prod) = (s.map v13).prod := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Valuation.map_neg, ih, Multiset.map_cons, Multiset.prod_cons]
      exact this gK.roots
    --Wait: what if `v13 lc < 1`? Then we divide by `lc`? No: `g_bar ≠ 0` means SOME coeff `k` has `v13 = 1`!
    -- Better: by `v13_coeff_k = 1`, `gK.coeff k = lc * (-1)^(deg-k) * e_{deg-k}(roots)`!
    -- Since every `r ∈ roots` has `v13 r ≥ 1`, `v13(e_{deg-k}) ≤ v13(∏ r)`!
    -- So `1 = v13(gK.coeff k) = v13(lc) * v13(e_{deg-k}) ≤ v13(lc) * (roots.map v13).prod = v13(gK.coeff 0) < 1`, CONTRADICTION!
    have hex_u : ∃ k, v13 (gK.coeff k) = 1 := by
      by_contra hnu; push Not at hnu
      apply hg_bar; ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero, ψ13_eq_zero_iff]
      exact lt_of_le_of_ne (O13.valuation_le_one (g.coeff k)) (by simpa [gK, Polynomial.coeff_map] using hnu k)
    obtain ⟨k, hk⟩ := hex_u
    have hcoeff_le : ∀ (s : Multiset Qbar), (∀ r ∈ s, (1 : O13.ValueGroup) ≤ v13 r) →
        ∀ j : ℕ, v13 ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff j) ≤ (s.map v13).prod := by
      intro s; induction s using Multiset.induction_on with
      | empty =>
        intro _ j; simp only [Multiset.map_zero, Multiset.prod_zero]
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Polynomial.coeff_one, hj]
      | cons a s ih =>
        intro h j
        have ha1 : (1 : O13.ValueGroup) ≤ v13 a := h a (Multiset.mem_cons_self a s)
        have hs1 : ∀ r ∈ s, (1 : O13.ValueGroup) ≤ v13 r := fun r hr => h r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        refine le_trans (v13_sub_le_max _ _) (max_le ?_ ?_)
        · cases j with
          | zero => simp
          | succ j' =>
            rw [Polynomial.coeff_X_mul]
            exact le_trans (ih hs1 j') (le_mul_of_one_le_left zero_le ha1)
        · rw [map_mul]; exact mul_le_mul_of_nonneg_left (ih hs1 j) zero_le
    have h1 : (1 : O13.ValueGroup) ≤ v13 (gK.coeff 0) := by
      calc (1 : O13.ValueGroup) = v13 (gK.coeff k) := hk.symm
        _ = v13 gK.leadingCoeff * v13 ((gK.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff k) := by
            conv_lhs => rw [hfac, Polynomial.coeff_C_mul, map_mul]
        _ ≤ v13 gK.leadingCoeff * (gK.roots.map v13).prod :=
            mul_le_mul_of_nonneg_left (hcoeff_le gK.roots hge k) zero_le
        _ = v13 (gK.coeff 0) := by rw [hc0_eq, map_mul, hv_prod]
    exact absurd (lt_of_le_of_lt h1 h0_lt) (lt_irrefl _)
  exact ⟨r, (Polynomial.mem_roots hgK_ne).mp hr.1, hr.2⟩

/-- Explicit Taylor remainder identity for `qfPoly` along `(a + u, b + v, 1)` over any CommRing. -/
private lemma qfPoly_taylor_z1 {R : Type*} [CommRing R] (a b u v : R) :
    ∃ r2 r11 r02 : R,
      qfPoly (a + u) (b + v) 1 - qfPoly a b 1 =
      qfDx a b 1 * u + qfDy a b 1 * v + (r2 * u ^ 2 + r11 * u * v + r02 * v ^ 2) := by
  refine ⟨3 * a - b ^ 2 - 2 * b * v + u - v ^ 2 - 3,
    -4 * a * b + 3 * b ^ 2 + v ^ 2 + v * (-2 * a + 3 * b) + 2,
    -a ^ 2 + 3 * a * b + a * v + 1, ?_⟩
  simp only [qfPoly, qfDx, qfDy]; ring

/-- Explicit Taylor remainder identity for `qfPoly` along `(a + u, 1, c + w)` over any CommRing. -/
private lemma qfPoly_taylor_y1 {R : Type*} [CommRing R] (a c u w : R) :
    ∃ r2 r11 r02 : R,
      qfPoly (a + u) 1 (c + w) - qfPoly a 1 c =
      qfDx a 1 c * u + qfDz a 1 c * w + (r2 * u ^ 2 + r11 * u * w + r02 * w ^ 2) := by
  refine ⟨3 * a * c - 3 * c ^ 2 + c * u + u * w - 3 * w ^ 2 + w * (3 * a - 6 * c) - 1,
    3 * a ^ 2 - 12 * a * c + 3 * c ^ 2 + 4 * c + w ^ 2 + w * (-6 * a + 3 * c + 2),
    -3 * a ^ 2 + 3 * a * c + 2 * a + 6 * c ^ 2 - 9 * c + w ^ 2 + w * (a + 4 * c - 3) + 1, ?_⟩
  simp only [qfPoly, qfDx, qfDz]; ring

/-- Explicit Taylor remainder identity for `qfPoly` along `(1, b + v, c + w)` over any CommRing. -/
private lemma qfPoly_taylor_x1 {R : Type*} [CommRing R] (b c v w : R) :
    ∃ r2 r11 r02 : R,
      qfPoly 1 (b + v) (c + w) - qfPoly 1 b c =
      qfDy 1 b c * v + qfDz 1 b c * w + (r2 * v ^ 2 + r11 * v * w + r02 * w ^ 2) := by
  refine ⟨3 * b + c ^ 2 + 2 * c * w + v + w ^ 2 - 1,
    4 * b * c - 9 * c ^ 2 + 4 * c - 3 * w ^ 2 + w * (2 * b - 9 * c + 2),
    b ^ 2 - 9 * b * c + 2 * b + 6 * c ^ 2 + 3 * c + w ^ 2 + w * (-3 * b + 4 * c + 1) - 3, ?_⟩
  simp only [qfPoly, qfDy, qfDz]; ring

private lemma v13_quad_rem_le (r2 r11 r02 u v : O13) :
    v13 ((r2 * u ^ 2 + r11 * u * v + r02 * v ^ 2 : O13) : Qbar) ≤
      max (v13 (u : Qbar)) (v13 (v : Qbar)) ^ 2 := by
  set M := max (v13 (u : Qbar)) (v13 (v : Qbar))
  have hu : v13 (u : Qbar) ≤ M := le_max_left _ _
  have hv : v13 (v : Qbar) ≤ M := le_max_right _ _
  simp only [coe_add13, coe_mul13, coe_pow13]
  refine le_trans (v13.map_add _ _) (max_le (le_trans (v13.map_add _ _) (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one r2)) (pow_le_pow_left₀ zero_le hu 2)
  · rw [map_mul, map_mul, sq]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le (O13.valuation_le_one r11)) zero_le)
      (mul_le_mul hu hv zero_le zero_le)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one r02)) (pow_le_pow_left₀ zero_le hv 2)

/-- Any transversal linear form `L : V 1 O13` from `exists_transversal_linForm_O13` at a smooth point
`Q` (`redPt13 Q ≠ S13_pt`) satisfies `v13 (evalV 1 L p.x p.y p.z) = ptInter13 Q P` for every `P`
in the mod-13 disk of `Q`! -/
theorem v13_evalV_transversal_eq_ptInter13 {Q : QfPoint Qbar} (hQ_sm : redPt13 Q ≠ S13_pt)
    {L : V 1 O13} (hLK : mapV 1 iO13 L ≠ 0) (hL_bar : mapV 1 ψ13 L ≠ 0)
    (hL_mult1 : divHom 1 (mapV 1 iO13 L) hLK (ptPlace Q) = 1)
    (hL_uniq : ∀ P : QfPoint Qbar, ptPlace P ∈ (divHom 1 (mapV 1 iO13 L) hLK).support →
      redPt13 P = redPt13 Q → P = Q)
    {P : QfPoint Qbar} (p : PrimPt13 P) (hPred : redPt13 P = redPt13 Q) :
    v13 ((evalV 1 L p.x p.y p.z : O13) : Qbar) = ptInter13 Q P := by
  let cX : O13 := L ⟨(1, 0, 0), by decide⟩
  let cY : O13 := L ⟨(0, 1, 0), by decide⟩
  let cZ : O13 := L ⟨(0, 0, 1), by decide⟩
  have hL_eq : L = linFormV1 cX cY cZ := by
    ext m
    have hm : m = ⟨(1, 0, 0), by decide⟩ ∨ m = ⟨(0, 1, 0), by decide⟩ ∨ m = ⟨(0, 0, 1), by decide⟩ := by
      revert m; decide
    rcases hm with rfl | rfl | rfl <;> simp [linFormV1, monToV, redMonCoeff, cX, cY, cZ]
  have hc_bar : ψ13 cX ≠ 0 ∨ ψ13 cY ≠ 0 ∨ ψ13 cZ ≠ 0 := by
    by_contra h0; push Not at h0
    apply hL_bar; rw [hL_eq, mapV_linFormV1, h0.1, h0.2.1, h0.2.2]
    ext m; simp [linFormV1]
  have hevL : ∀ (x y z : O13), qfPoly x y z = 0 → evalV 1 L x y z = cX * x + cY * y + cZ * z :=
    fun x y z hQ => by rw [hL_eq]; exact evalV_linFormV1 cX cY cZ x y z hQ
  obtain ⟨q⟩ := exists_primPt13 Q
  have hLq0 : cX * q.x + cY * q.y + cZ * q.z = 0 := by
    have hmem : ptPlace Q ∈ (divHom 1 (mapV 1 iO13 L) hLK).support :=
      Finsupp.mem_support_iff.mpr (by rw [hL_mult1]; decide)
    have hz := evalVZero_of_ptPlace_mem_divHom hLK hmem
    rw [q.hP, evalVZero_mkPt, mapV_evalV_O13, hevL q.x q.y q.z q.hQ] at hz
    exact Subtype.ext hz
  have hψLq0 : ψ13 cX * ψ13 q.x + ψ13 cY * ψ13 q.y + ψ13 cZ * ψ13 q.z = 0 := by
    simpa [map_add, map_mul] using congrArg ψ13 hLq0
  -- Helper: given unit-normalized coords, a direction `v` on `L` with `L(v) = 0`, `q × v` primitive mod 13,
  -- we prove `ψ13 (∇Q(q) · v) ≠ 0`!
  have hdet_unit : ∀ (vx vy vz : O13),
      cX * vx + cY * vy + cZ * vz = 0 →
      (ψ13 (q.y * vz - q.z * vy) ≠ 0 ∨ ψ13 (q.z * vx - q.x * vz) ≠ 0 ∨ ψ13 (q.x * vy - q.y * vx) ≠ 0) →
      IsUnit (qfDx q.x q.y q.z * vx + qfDy q.x q.y q.z * vy + qfDz q.x q.y q.z * vz) := by
    intro vx vy vz hLv hprim_v
    rw [isUnit_O13_iff_ψ13_ne_zero]
    intro htan_bar
    let px : Polynomial O13 := Polynomial.C q.x + Polynomial.C vx * Polynomial.X
    let py : Polynomial O13 := Polynomial.C q.y + Polynomial.C vy * Polynomial.X
    let pz : Polynomial O13 := Polynomial.C q.z + Polynomial.C vz * Polynomial.X
    let f : Polynomial O13 := qfPoly px py pz
    have hf_ev : ∀ (R : Type) [CommRing R] (φ : O13 →+* R) (t : R),
        (f.map φ).eval t = qfPoly (φ q.x + φ vx * t) (φ q.y + φ vy * t) (φ q.z + φ vz * t) := by
      intro R _ φ t
      simp only [f, px, py, pz, qfPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hf0 : f.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have h1 := hf_ev O13 (RingHom.id O13) 0
      simpa [Polynomial.map_id, q.hQ] using h1
    have hf1 : f.coeff 1 = qfDx q.x q.y q.z * vx + qfDy q.x q.y q.z * vy + qfDz q.x q.y q.z * vz := by
      have hder : f.coeff 1 = f.derivative.eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [hder]
      dsimp only [f, px, py, pz, qfPoly, qfDx, qfDy, qfDz]
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.derivative_ofNat, Polynomial.eval_zero, Polynomial.eval_one,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat]
      ring
    -- Factor `f = X * g` in `O13[X]`:
    let g : Polynomial O13 := f.divX
    have hfg : f = Polynomial.X * g := by
      have := Polynomial.X_mul_divX_add f
      rw [hf0, map_zero, add_zero] at this; exact this.symm
    have hg0 : ψ13 (g.coeff 0) = 0 := by
      have h1 : g.coeff 0 = f.coeff 1 := by simp [g, Polynomial.coeff_divX]
      rw [h1, hf1]; exact htan_bar
    have hg_bar : g.map ψ13 ≠ 0 := by
      intro h0
      have hf_bar : f.map ψ13 = 0 := by rw [hfg, Polynomial.map_mul, h0, mul_zero]
      -- Then EVERY `t : k13` gives a distinct zero of `L_bar` on `Q_f(k13)`, contradicting `finite_zeros_evalV_k13`!
      have hne_t : ∀ t : k13, ψ13 q.x + ψ13 vx * t ≠ 0 ∨ ψ13 q.y + ψ13 vy * t ≠ 0 ∨ ψ13 q.z + ψ13 vz * t ≠ 0 := fun t => by
        by_cases ht : t = 0
        · simpa [ht] using q.hred
        · by_contra h; push Not at h
          rcases hprim_v with hm | hm | hm
          · apply hm; apply mul_left_cancel₀ ht; simp only [map_sub, map_mul]
            linear_combination ψ13 q.y * h.2.2 - ψ13 q.z * h.2.1
          · apply hm; apply mul_left_cancel₀ ht; simp only [map_sub, map_mul]
            linear_combination ψ13 q.z * h.1 - ψ13 q.x * h.2.2
          · apply hm; apply mul_left_cancel₀ ht; simp only [map_sub, map_mul]
            linear_combination ψ13 q.x * h.2.1 - ψ13 q.y * h.1
      have hQ_t : ∀ t : k13, qfPoly (ψ13 q.x + ψ13 vx * t) (ψ13 q.y + ψ13 vy * t) (ψ13 q.z + ψ13 vz * t) = 0 := fun t => by
        rw [← hf_ev k13 ψ13 t, hf_bar, Polynomial.eval_zero]
      let pt : k13 → QfPoint k13 := fun t => mkPt _ _ _ (hne_t t) (hQ_t t)
      have hpt_inj : Function.Injective pt := fun t1 t2 heq => by
        rcases mkPt_eq_iff.mp heq with ⟨c, _, hx, hy, hz⟩
        have hcr1 : (t1 - t2) * ψ13 (q.y * vz - q.z * vy) = 0 := by
          simp only [map_sub, map_mul]
          have h1 : (ψ13 q.y + ψ13 vy * t1) * (ψ13 q.z + ψ13 vz * t2) = (ψ13 q.z + ψ13 vz * t1) * (ψ13 q.y + ψ13 vy * t2) := by
            rw [hy, hz]; ring
          linear_combination -h1
        have hcr2 : (t1 - t2) * ψ13 (q.z * vx - q.x * vz) = 0 := by
          simp only [map_sub, map_mul]
          have h1 : (ψ13 q.z + ψ13 vz * t1) * (ψ13 q.x + ψ13 vx * t2) = (ψ13 q.x + ψ13 vx * t1) * (ψ13 q.z + ψ13 vz * t2) := by
            rw [hz, hx]; ring
          linear_combination -h1
        have hcr3 : (t1 - t2) * ψ13 (q.x * vy - q.y * vx) = 0 := by
          simp only [map_sub, map_mul]
          have h1 : (ψ13 q.x + ψ13 vx * t1) * (ψ13 q.y + ψ13 vy * t2) = (ψ13 q.y + ψ13 vy * t1) * (ψ13 q.x + ψ13 vx * t2) := by
            rw [hx, hy]; ring
          linear_combination -h1
        rcases hprim_v with hm | hm | hm
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hcr1).resolve_right hm)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hcr2).resolve_right hm)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hcr3).resolve_right hm)
      have hsub : pt '' Set.univ ⊆ {R : QfPoint k13 | evalVZero (mapV 1 ψ13 L) R} := by
        rintro _ ⟨t, _, rfl⟩
        rw [Set.mem_setOf_eq, evalVZero_mkPt, hL_eq, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (hQ_t t)]
        have hLv_bar : ψ13 cX * ψ13 vx + ψ13 cY * ψ13 vy + ψ13 cZ * ψ13 vz = 0 := by
          simpa [map_add, map_mul] using congrArg ψ13 hLv
        linear_combination hψLq0 + t * hLv_bar
      have hinf : (Set.univ : Set k13).Infinite := Set.infinite_univ
      exact hinf (Set.Finite.of_finite_image ((finite_zeros_evalV_k13 hL_bar).subset hsub) hpt_inj.injOn)
    obtain ⟨t1, ht1_root, ht1_lt⟩ := exists_small_root_of_poly_O13 g hg_bar hg0
    by_cases ht10 : t1 = 0
    · -- `t1 = 0` means `det = f.coeff 1 = 0` in `Qbar`, so `L` is proportional to `tanLineV1 Q`!
      set gx : Qbar := qfDx (q.x : Qbar) (q.y : Qbar) (q.z : Qbar)
      set gy : Qbar := qfDy (q.x : Qbar) (q.y : Qbar) (q.z : Qbar)
      set gz : Qbar := qfDz (q.x : Qbar) (q.y : Qbar) (q.z : Qbar)
      have hdet0 : gx * (vx : Qbar) + gy * (vy : Qbar) + gz * (vz : Qbar) = 0 := by
        rw [ht10, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at ht1_root
        have h1 : g.coeff 0 = f.coeff 1 := by simp [g, Polynomial.coeff_divX]
        rw [h1, hf1] at ht1_root
        simpa [gx, gy, gz, qfDx, qfDy, qfDz, coe_add13, coe_sub13, coe_mul13, coe_pow13, coe_neg13,
          coe_two13, coe_three13, coe_four13, coe_six13, coe_nine13] using ht1_root
      have hprim_K : (q.y : Qbar) * (vz : Qbar) - (q.z : Qbar) * (vy : Qbar) ≠ 0 ∨
          (q.z : Qbar) * (vx : Qbar) - (q.x : Qbar) * (vz : Qbar) ≠ 0 ∨
          (q.x : Qbar) * (vy : Qbar) - (q.y : Qbar) * (vx : Qbar) ≠ 0 := by
        rcases hprim_v with h | h | h
        · exact Or.inl fun h0 => h (by rw [show q.y * vz - q.z * vy = 0 from Subtype.ext h0, map_zero])
        · exact Or.inr (Or.inl fun h0 => h (by rw [show q.z * vx - q.x * vz = 0 from Subtype.ext h0, map_zero]))
        · exact Or.inr (Or.inr fun h0 => h (by rw [show q.x * vy - q.y * vx = 0 from Subtype.ext h0, map_zero]))
      have hEul : gx * (q.x : Qbar) + gy * (q.y : Qbar) + gz * (q.z : Qbar) = 0 := by
        have h := qf_euler (q.x : Qbar) (q.y : Qbar) (q.z : Qbar); rw [q.hQK, mul_zero] at h
        change 0 = (q.x : Qbar) * gx + (q.y : Qbar) * gy + (q.z : Qbar) * gz at h; linear_combination -h
      have hL_qK : (cX : Qbar) * (q.x : Qbar) + (cY : Qbar) * (q.y : Qbar) + (cZ : Qbar) * (q.z : Qbar) = 0 := by
        simpa [coe_add13, coe_mul13] using congrArg Subtype.val hLq0
      have hL_vK : (cX : Qbar) * (vx : Qbar) + (cY : Qbar) * (vy : Qbar) + (cZ : Qbar) * (vz : Qbar) = 0 := by
        simpa [coe_add13, coe_mul13] using congrArg Subtype.val hLv
      let m1 : Qbar := (q.y : Qbar) * (vz : Qbar) - (q.z : Qbar) * (vy : Qbar)
      let m2 : Qbar := (q.z : Qbar) * (vx : Qbar) - (q.x : Qbar) * (vz : Qbar)
      let m3 : Qbar := (q.x : Qbar) * (vy : Qbar) - (q.y : Qbar) * (vx : Qbar)
      have htan_eq : ∀ (a1 a2 a3 : Qbar),
          a1 * (q.x : Qbar) + a2 * (q.y : Qbar) + a3 * (q.z : Qbar) = 0 →
          a1 * (vx : Qbar) + a2 * (vy : Qbar) + a3 * (vz : Qbar) = 0 →
          a1 * m2 = a2 * m1 ∧ a1 * m3 = a3 * m1 ∧ a2 * m3 = a3 * m2 := fun a1 a2 a3 ha1 ha2 =>
        ⟨by dsimp only [m1, m2]; linear_combination (q.z : Qbar) * ha2 - (vz : Qbar) * ha1,
         by dsimp only [m1, m3]; linear_combination -(q.y : Qbar) * ha2 + (vy : Qbar) * ha1,
         by dsimp only [m2, m3]; linear_combination (q.x : Qbar) * ha2 - (vx : Qbar) * ha1⟩
      have hcm := htan_eq cX cY cZ hL_qK hL_vK
      have hdm := htan_eq gx gy gz hEul hdet0
      have hgrad_ne : gx ≠ 0 ∨ gy ≠ 0 ∨ gz ≠ 0 := by
        have hsm := qf_smooth_mod13_of_ne_S13 (by rwa [q.hP, redPt13_mkPt_primitive q.hQ q.hred] at hQ_sm)
        rcases hsm with h | h | h
        · exact Or.inl fun h0 => h (by simpa [qfDx, map_ofNat] using congrArg ψ13 (Subtype.ext h0 : qfDx q.x q.y q.z = 0))
        · exact Or.inr (Or.inl fun h0 => h (by simpa [qfDy, map_ofNat] using congrArg ψ13 (Subtype.ext h0 : qfDy q.x q.y q.z = 0)))
        · exact Or.inr (Or.inr fun h0 => h (by simpa [qfDz, map_ofNat] using congrArg ψ13 (Subtype.ext h0 : qfDz q.x q.y q.z = 0)))
      have hcK_ne : (cX : Qbar) ≠ 0 ∨ (cY : Qbar) ≠ 0 ∨ (cZ : Qbar) ≠ 0 := by
        rcases hc_bar with h | h | h
        · exact Or.inl fun h0 => h (by rw [show cX = 0 from Subtype.ext h0, map_zero])
        · exact Or.inr (Or.inl fun h0 => h (by rw [show cY = 0 from Subtype.ext h0, map_zero]))
        · exact Or.inr (Or.inr fun h0 => h (by rw [show cZ = 0 from Subtype.ext h0, map_zero]))
      have hprop : ∃ μ : Qbar, μ ≠ 0 ∧ (cX : Qbar) = μ * gx ∧ (cY : Qbar) = μ * gy ∧ (cZ : Qbar) = μ * gz := by
        rcases hprim_K with hm1 | hm2 | hm3
        · have hm1' : m1 ≠ 0 := hm1
          have hd1 : gx ≠ 0 := fun h0 => by
            simp only [h0, zero_mul] at hdm
            have h2 := (mul_eq_zero.mp hdm.1.symm).resolve_right hm1'
            have h3 := (mul_eq_zero.mp hdm.2.1.symm).resolve_right hm1'
            rcases hgrad_ne with h | h | h <;> exact h (by assumption)
          have hc1 : (cX : Qbar) ≠ 0 := fun h0 => by
            simp only [h0, zero_mul] at hcm
            have h2 := (mul_eq_zero.mp hcm.1.symm).resolve_right hm1'
            have h3 := (mul_eq_zero.mp hcm.2.1.symm).resolve_right hm1'
            rcases hcK_ne with h | h | h <;> exact h (by assumption)
          refine ⟨(cX : Qbar) / gx, div_ne_zero hc1 hd1, by field_simp [hd1], ?_, ?_⟩
          · have h : (cY : Qbar) * gx * m1 = (cX : Qbar) * gy * m1 := by linear_combination -hcm.1 * gx + (cX : Qbar) * hdm.1
            have h' := mul_right_cancel₀ hm1' h; field_simp [hd1]; linear_combination h'
          · have h : (cZ : Qbar) * gx * m1 = (cX : Qbar) * gz * m1 := by linear_combination -hcm.2.1 * gx + (cX : Qbar) * hdm.2.1
            have h' := mul_right_cancel₀ hm1' h; field_simp [hd1]; linear_combination h'
        · have hm2' : m2 ≠ 0 := hm2
          have hd2 : gy ≠ 0 := fun h0 => by
            simp only [h0, zero_mul] at hdm
            have h1 := (mul_eq_zero.mp hdm.1).resolve_right hm2'
            have h3 := (mul_eq_zero.mp hdm.2.2.symm).resolve_right hm2'
            rcases hgrad_ne with h | h | h <;> exact h (by assumption)
          have hc2 : (cY : Qbar) ≠ 0 := fun h0 => by
            simp only [h0, zero_mul] at hcm
            have h1 := (mul_eq_zero.mp hcm.1).resolve_right hm2'
            have h3 := (mul_eq_zero.mp hcm.2.2.symm).resolve_right hm2'
            rcases hcK_ne with h | h | h <;> exact h (by assumption)
          refine ⟨(cY : Qbar) / gy, div_ne_zero hc2 hd2, ?_, by field_simp [hd2], ?_⟩
          · have h : (cX : Qbar) * gy * m2 = (cY : Qbar) * gx * m2 := by linear_combination hcm.1 * gy - (cY : Qbar) * hdm.1
            have h' := mul_right_cancel₀ hm2' h; field_simp [hd2]; linear_combination h'
          · have h : (cZ : Qbar) * gy * m2 = (cY : Qbar) * gz * m2 := by linear_combination -hcm.2.2 * gy + (cY : Qbar) * hdm.2.2
            have h' := mul_right_cancel₀ hm2' h; field_simp [hd2]; linear_combination h'
        · have hm3' : m3 ≠ 0 := hm3
          have hd3 : gz ≠ 0 := fun h0 => by
            simp only [h0, zero_mul] at hdm
            have h1 := (mul_eq_zero.mp hdm.2.1).resolve_right hm3'
            have h2 := (mul_eq_zero.mp hdm.2.2).resolve_right hm3'
            rcases hgrad_ne with h | h | h <;> exact h (by assumption)
          have hc3 : (cZ : Qbar) ≠ 0 := fun h0 => by
            simp only [h0, zero_mul] at hcm
            have h1 := (mul_eq_zero.mp hcm.2.1).resolve_right hm3'
            have h2 := (mul_eq_zero.mp hcm.2.2).resolve_right hm3'
            rcases hcK_ne with h | h | h <;> exact h (by assumption)
          refine ⟨(cZ : Qbar) / gz, div_ne_zero hc3 hd3, ?_, ?_, by field_simp [hd3]⟩
          · have h : (cX : Qbar) * gz * m3 = (cZ : Qbar) * gx * m3 := by linear_combination hcm.2.1 * gz - (cZ : Qbar) * hdm.2.1
            have h' := mul_right_cancel₀ hm3' h; field_simp [hd3]; linear_combination h'
          · have h : (cY : Qbar) * gz * m3 = (cZ : Qbar) * gy * m3 := by linear_combination hcm.2.2 * gz - (cZ : Qbar) * hdm.2.2
            have h' := mul_right_cancel₀ hm3' h; field_simp [hd3]; linear_combination h'
      rcases hprop with ⟨μ, hμ, h1, h2, h3⟩
      have htan_ne : linFormV1 gx gy gz ≠ 0 := by
        rcases hgrad_ne with h | h | h
        · exact fun e => h (by simpa [linFormV1, monToV, redMonCoeff] using congrFun e ⟨(1, 0, 0), by decide⟩)
        · exact fun e => h (by simpa [linFormV1, monToV, redMonCoeff] using congrFun e ⟨(0, 1, 0), by decide⟩)
        · exact fun e => h (by simpa [linFormV1, monToV, redMonCoeff] using congrFun e ⟨(0, 0, 1), by decide⟩)
      have hL_sc : mapV 1 iO13 L = μ • linFormV1 gx gy gz := by
        rw [hL_eq, mapV_linFormV1]
        change linFormV1 (cX : Qbar) (cY : Qbar) (cZ : Qbar) = μ • linFormV1 gx gy gz
        rw [h1, h2, h3]; ext m; simp [linFormV1, monToV, mul_assoc]; ring
      have hge2 : (2 : ℤ) ≤ divHom 1 (mapV 1 iO13 L) hLK (ptPlace Q) := by
        rw [divHom_congr hL_sc hLK (smul_ne_zero hμ htan_ne), divHom_smul 1 hμ htan_ne,
          ← divHom_tanLineV1_eq q.hneK q.hQK htan_ne, ← q.hP]
        exact tanLine_ord_ge_two Q
      omega
    · -- `t1 ≠ 0` with `v13 t1 < 1`: gives a distinct point `P1 ∈ divHom 1 L` with `redPt13 P1 = redPt13 Q`!
      have ht1_O : t1 ∈ O13 := (O13.valuation_le_one_iff t1).mp (le_of_lt ht1_lt)
      let t1O : O13 := ⟨t1, ht1_O⟩
      have ht1_bar : ψ13 t1O = 0 := (ψ13_eq_zero_iff t1O).mpr ht1_lt
      let x1 : O13 := q.x + vx * t1O
      let y1 : O13 := q.y + vy * t1O
      let z1 : O13 := q.z + vz * t1O
      have hQ1 : qfPoly x1 y1 z1 = 0 := by
        apply Subtype.ext
        rw [coe_qfPoly13, coe_zero13]
        have hf1_eq : (f.map iO13).eval t1 = 0 := by
          rw [hfg, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, ht1_root, mul_zero]
        simpa [x1, y1, z1, t1O, coe_add13, coe_mul13, hf_ev Qbar iO13 t1] using hf1_eq
      have hred1 : ψ13 x1 ≠ 0 ∨ ψ13 y1 ≠ 0 ∨ ψ13 z1 ≠ 0 := by
        simpa [x1, y1, z1, map_add, map_mul, ht1_bar] using q.hred
      have hne1 : (x1 : Qbar) ≠ 0 ∨ (y1 : Qbar) ≠ 0 ∨ (z1 : Qbar) ≠ 0 := by
        rcases hred1 with h | h | h
        · exact Or.inl fun h0 => h (by rw [show x1 = 0 from Subtype.ext h0, map_zero])
        · exact Or.inr (Or.inl fun h0 => h (by rw [show y1 = 0 from Subtype.ext h0, map_zero]))
        · exact Or.inr (Or.inr fun h0 => h (by rw [show z1 = 0 from Subtype.ext h0, map_zero]))
      have hQ1K : qfPoly (x1 : Qbar) (y1 : Qbar) (z1 : Qbar) = 0 := by
        rw [← coe_qfPoly13, hQ1, coe_zero13]
      let P1 : QfPoint Qbar := mkPt (x1 : Qbar) (y1 : Qbar) (z1 : Qbar) hne1 hQ1K
      have hP1_red : redPt13 P1 = redPt13 Q := by
        rw [redPt13_mkPt_primitive hQ1 hred1, q.hP, redPt13_mkPt_primitive q.hQ q.hred, mkPt_eq_iff]
        exact ⟨1, one_ne_zero, by simp [x1, ht1_bar], by simp [y1, ht1_bar], by simp [z1, ht1_bar]⟩
      have hP1_mem : ptPlace P1 ∈ (divHom 1 (mapV 1 iO13 L) hLK).support := by
        refine ptPlace_mem_divHom_of_evalVZero hLK ?_
        rw [evalVZero_mkPt, mapV_evalV_O13, hevL x1 y1 z1 hQ1]
        have hO : cX * x1 + cY * y1 + cZ * z1 = 0 := by
          dsimp only [x1, y1, z1]; linear_combination hLq0 + t1O * hLv
        rw [hO]; rfl
      have hP1_eq := hL_uniq P1 hP1_mem hP1_red
      rw [q.hP, mkPt_eq_iff] at hP1_eq
      rcases hP1_eq with ⟨c, _, hx, hy, hz⟩
      have hc1 : t1 * ((q.y : Qbar) * (vz : Qbar) - (q.z : Qbar) * (vy : Qbar)) = 0 := by
        have h := congrArg (fun a => a * (q.z : Qbar)) hy
        have h' := congrArg (fun a => a * (q.y : Qbar)) hz
        dsimp only [y1, z1, t1O] at h h'; simp only [coe_add13, coe_mul13] at h h'
        linear_combination h' - h
      have hc2 : t1 * ((q.z : Qbar) * (vx : Qbar) - (q.x : Qbar) * (vz : Qbar)) = 0 := by
        have h := congrArg (fun a => a * (q.x : Qbar)) hz
        have h' := congrArg (fun a => a * (q.z : Qbar)) hx
        dsimp only [z1, x1, t1O] at h h'; simp only [coe_add13, coe_mul13] at h h'
        linear_combination h' - h
      have hc3 : t1 * ((q.x : Qbar) * (vy : Qbar) - (q.y : Qbar) * (vx : Qbar)) = 0 := by
        have h := congrArg (fun a => a * (q.y : Qbar)) hx
        have h' := congrArg (fun a => a * (q.x : Qbar)) hy
        dsimp only [x1, y1, t1O] at h h'; simp only [coe_add13, coe_mul13] at h h'
        linear_combination h' - h
      rcases hprim_v with hm | hm | hm
      · exact hm (by rw [show q.y * vz - q.z * vy = 0 from Subtype.ext ((mul_eq_zero.mp hc1).resolve_left ht10), map_zero])
      · exact hm (by rw [show q.z * vx - q.x * vz = 0 from Subtype.ext ((mul_eq_zero.mp hc2).resolve_left ht10), map_zero])
      · exact hm (by rw [show q.x * vy - q.y * vx = 0 from Subtype.ext ((mul_eq_zero.mp hc3).resolve_left ht10), map_zero])
  -- Now apply Cramer's rule in whichever chart of `Q` has unit coordinate!
  rw [p.hP, q.hP, redPt13_mkPt_primitive p.hQ p.hred, redPt13_mkPt_primitive q.hQ q.hred] at hPred
  rcases mkPt_eq_iff.mp hPred with ⟨u_bar, hu_bar, hux_bar, huy_bar, huz_bar⟩
  rw [ptInter13_eq_of_primPt13 q p, hevL p.x p.y p.z p.hQ]
  rcases q.hred with hqx | hqy | hqz
  · -- Chart X (`ψ13 q.x ≠ 0`, `ψ13 p.x ≠ 0`)
    have hpx : ψ13 p.x ≠ 0 := by rw [hux_bar]; exact mul_ne_zero hu_bar hqx
    obtain ⟨uq, huq⟩ := (isUnit_O13_iff_ψ13_ne_zero q.x).mpr hqx
    obtain ⟨up, hup⟩ := (isUnit_O13_iff_ψ13_ne_zero p.x).mpr hpx
    let b0 : O13 := uq⁻¹.1 * q.y; let c0 : O13 := uq⁻¹.1 * q.z
    let b1 : O13 := up⁻¹.1 * p.y; let c1 : O13 := up⁻¹.1 * p.z
    have hqy_eq : q.y = uq.1 * b0 := by simp [b0, ← mul_assoc, ← huq]
    have hqz_eq : q.z = uq.1 * c0 := by simp [c0, ← mul_assoc, ← huq]
    have hpy_eq : p.y = up.1 * b1 := by simp [b1, ← mul_assoc, ← hup]
    have hpz_eq : p.z = up.1 * c1 := by simp [c1, ← mul_assoc, ← hup]
    have hQ0 : qfPoly 1 b0 c0 = 0 := by
      have h := qfPoly_homog uq.1 1 b0 c0; rw [mul_one, ← hqy_eq, ← hqz_eq] at h
      rw [show qfPoly uq.1 q.y q.z = 0 by rw [huq]; exact q.hQ] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 uq.ne_zero)
    have hQ1 : qfPoly 1 b1 c1 = 0 := by
      have h := qfPoly_homog up.1 1 b1 c1; rw [mul_one, ← hpy_eq, ← hpz_eq] at h
      rw [show qfPoly up.1 p.y p.z = 0 by rw [hup]; exact p.hQ] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 up.ne_zero)
    let dv : O13 := b1 - b0; let dw : O13 := c1 - c0
    have hdv_lt : v13 (dv : Qbar) < 1 := (ψ13_eq_zero_iff dv).mp (by
      have h1 : ψ13 up.1 * ψ13 b1 = ψ13 p.y := by rw [← map_mul, ← hpy_eq]
      have h2 : ψ13 uq.1 * ψ13 b0 = ψ13 q.y := by rw [← map_mul, ← hqy_eq]
      rw [hup, huy_bar] at h1; rw [huq] at h2
      have h3 : u_bar * ψ13 q.x * (ψ13 b1 - ψ13 b0) = 0 := by linear_combination h1 - u_bar * h2 - (hux_bar) * ψ13 b1
      simpa [dv] using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu_bar hqx))
    have hdw_lt : v13 (dw : Qbar) < 1 := (ψ13_eq_zero_iff dw).mp (by
      have h1 : ψ13 up.1 * ψ13 c1 = ψ13 p.z := by rw [← map_mul, ← hpz_eq]
      have h2 : ψ13 uq.1 * ψ13 c0 = ψ13 q.z := by rw [← map_mul, ← hqz_eq]
      rw [hup, huz_bar] at h1; rw [huq] at h2
      have h3 : u_bar * ψ13 q.x * (ψ13 c1 - ψ13 c0) = 0 := by linear_combination h1 - u_bar * h2 - hux_bar * ψ13 c1
      simpa [dw] using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu_bar hqx))
    have hdet : IsUnit (qfDy 1 b0 c0 * cZ - qfDz 1 b0 c0 * cY) := by
      have hc_yz : ψ13 cY ≠ 0 ∨ ψ13 cZ ≠ 0 := by
        rcases hc_bar with hx | hy | hz
        · by_contra h; push Not at h; rw [h.1, h.2, zero_mul, zero_mul, add_zero, add_zero] at hψLq0
          exact hx ((mul_eq_zero.mp hψLq0).resolve_right hqx)
        · exact Or.inl hy
        · exact Or.inr hz
      have hU := hdet_unit (0 : O13) (-cZ) cY (by ring) (by
        rcases hc_yz with hy | hz
        · exact Or.inr (Or.inl (by simp only [mul_zero, zero_sub, map_neg, neg_ne_zero, map_mul]; exact mul_ne_zero hqx hy))
        · exact Or.inr (Or.inr (by simp only [mul_zero, sub_zero, mul_neg, map_neg, neg_ne_zero, map_mul]; exact mul_ne_zero hqx hz)))
      have hsc : qfDx q.x q.y q.z * 0 + qfDy q.x q.y q.z * (-cZ) + qfDz q.x q.y q.z * cY =
          (-(uq.1 ^ 3)) * (qfDy 1 b0 c0 * cZ - qfDz 1 b0 c0 * cY) := by
        have hdy := qfDy_homog uq.1 1 b0 c0; rw [mul_one, ← hqy_eq, ← hqz_eq] at hdy
        have hdz := qfDz_homog uq.1 1 b0 c0; rw [mul_one, ← hqy_eq, ← hqz_eq] at hdz
        rw [← huq, hdy, hdz]; ring
      rw [hsc] at hU
      exact isUnit_of_mul_isUnit_right hU
    obtain ⟨r2, r11, r02, htay⟩ := qfPoly_taylor_x1 b0 c0 dv dw
    rw [show b0 + dv = b1 by dsimp [dv]; ring, show c0 + dw = c1 by dsimp [dw]; ring, hQ0, hQ1, sub_self] at htay
    have hL0 : cX + cY * b0 + cZ * c0 = 0 := by
      have h : uq.1 * (cX + cY * b0 + cZ * c0) = 0 := by
        rw [← huq, hqy_eq, hqz_eq] at hLq0; linear_combination hLq0
      exact (mul_eq_zero.mp h).resolve_left uq.ne_zero
    have hLp : cX * p.x + cY * p.y + cZ * p.z = up.1 * (cY * dv + cZ * dw) := by
      rw [← hup, hpy_eq, hpz_eq]; dsimp only [dv, dw]; linear_combination up.1 * hL0
    rw [hLp, coe_mul13, map_mul, (isUnit_O13_iff_v13_eq_one up.1).mp up.isUnit, one_mul]
    rw [v13_lin_eq_max_of_smooth_system hdet hdv_lt hdw_lt (v13_quad_rem_le r2 r11 r02 dv dw) htay.symm rfl]
    -- Show `minVal3_13 (q × p) = max (v13 dv) (v13 dw)`!
    have hm1 : q.y * p.z - q.z * p.y = (uq * up).1 * (b0 * dw - c0 * dv) := by
      rw [hqy_eq, hqz_eq, hpy_eq, hpz_eq, Units.val_mul]; dsimp only [dv, dw]; ring
    have hm2 : q.z * p.x - q.x * p.z = (uq * up).1 * (-dw) := by
      rw [← huq, ← hup, hqz_eq, hpz_eq, Units.val_mul]; dsimp only [dw]; ring
    have hm3 : q.x * p.y - q.y * p.x = (uq * up).1 * dv := by
      rw [← huq, ← hup, hqy_eq, hpy_eq, Units.val_mul]; dsimp only [dv]; ring
    rw [hm1, hm2, hm3, minVal3_13_smul_unit, minVal3_13, coe_neg13, Valuation.map_neg, max_comm (v13 (dw : Qbar))]
    symm; apply max_eq_right
    have hle : v13 ((b0 * dw - c0 * dv : O13) : Qbar) ≤ max (v13 (dv : Qbar)) (v13 (dw : Qbar)) := by
      rw [coe_sub13]
      refine le_trans (v13_sub_le_max _ _) (max_le ?_ ?_)
      · rw [coe_mul13, map_mul]
        exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one b0)) (le_max_right _ _)
      · rw [coe_mul13, map_mul]
        exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one c0)) (le_max_left _ _)
    exact hle
  · -- Chart Y (`ψ13 q.y ≠ 0`, `ψ13 p.y ≠ 0`)
    have hpy : ψ13 p.y ≠ 0 := by rw [huy_bar]; exact mul_ne_zero hu_bar hqy
    obtain ⟨uq, huq⟩ := (isUnit_O13_iff_ψ13_ne_zero q.y).mpr hqy
    obtain ⟨up, hup⟩ := (isUnit_O13_iff_ψ13_ne_zero p.y).mpr hpy
    let a0 : O13 := uq⁻¹.1 * q.x; let c0 : O13 := uq⁻¹.1 * q.z
    let a1 : O13 := up⁻¹.1 * p.x; let c1 : O13 := up⁻¹.1 * p.z
    have hqx_eq : q.x = uq.1 * a0 := by simp [a0, ← mul_assoc, ← huq]
    have hqz_eq : q.z = uq.1 * c0 := by simp [c0, ← mul_assoc, ← huq]
    have hpx_eq : p.x = up.1 * a1 := by simp [a1, ← mul_assoc, ← hup]
    have hpz_eq : p.z = up.1 * c1 := by simp [c1, ← mul_assoc, ← hup]
    have hQ0 : qfPoly a0 1 c0 = 0 := by
      have h := qfPoly_homog uq.1 a0 1 c0; rw [mul_one, ← hqx_eq, ← hqz_eq] at h
      rw [show qfPoly q.x uq.1 q.z = 0 by rw [huq]; exact q.hQ] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 uq.ne_zero)
    have hQ1 : qfPoly a1 1 c1 = 0 := by
      have h := qfPoly_homog up.1 a1 1 c1; rw [mul_one, ← hpx_eq, ← hpz_eq] at h
      rw [show qfPoly p.x up.1 p.z = 0 by rw [hup]; exact p.hQ] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 up.ne_zero)
    let du : O13 := a1 - a0; let dw : O13 := c1 - c0
    have hdu_lt : v13 (du : Qbar) < 1 := (ψ13_eq_zero_iff du).mp (by
      have h1 : ψ13 up.1 * ψ13 a1 = ψ13 p.x := by rw [← map_mul, ← hpx_eq]
      have h2 : ψ13 uq.1 * ψ13 a0 = ψ13 q.x := by rw [← map_mul, ← hqx_eq]
      rw [hup, hux_bar] at h1; rw [huq] at h2
      have h3 : u_bar * ψ13 q.y * (ψ13 a1 - ψ13 a0) = 0 := by linear_combination h1 - u_bar * h2 - huy_bar * ψ13 a1
      simpa [du] using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu_bar hqy))
    have hdw_lt : v13 (dw : Qbar) < 1 := (ψ13_eq_zero_iff dw).mp (by
      have h1 : ψ13 up.1 * ψ13 c1 = ψ13 p.z := by rw [← map_mul, ← hpz_eq]
      have h2 : ψ13 uq.1 * ψ13 c0 = ψ13 q.z := by rw [← map_mul, ← hqz_eq]
      rw [hup, huz_bar] at h1; rw [huq] at h2
      have h3 : u_bar * ψ13 q.y * (ψ13 c1 - ψ13 c0) = 0 := by linear_combination h1 - u_bar * h2 - huy_bar * ψ13 c1
      simpa [dw] using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu_bar hqy))
    have hdet : IsUnit (qfDx a0 1 c0 * cZ - qfDz a0 1 c0 * cX) := by
      have hc_xz : ψ13 cX ≠ 0 ∨ ψ13 cZ ≠ 0 := by
        rcases hc_bar with hx | hy | hz
        · exact Or.inl hx
        · by_contra h; push Not at h; rw [h.1, h.2, zero_mul, zero_mul, zero_add, add_zero] at hψLq0
          exact hy ((mul_eq_zero.mp hψLq0).resolve_right hqy)
        · exact Or.inr hz
      have hU := hdet_unit (-cZ) (0 : O13) cX (by ring) (by
        rcases hc_xz with hx | hz
        · exact Or.inl (by simp only [mul_zero, sub_zero, map_mul]; exact mul_ne_zero hqy hx)
        · exact Or.inr (Or.inr (by simp only [mul_zero, zero_sub, mul_neg, neg_neg, map_mul]; exact mul_ne_zero hqy hz)))
      have hsc : qfDx q.x q.y q.z * (-cZ) + qfDy q.x q.y q.z * 0 + qfDz q.x q.y q.z * cX =
          (-(uq.1 ^ 3)) * (qfDx a0 1 c0 * cZ - qfDz a0 1 c0 * cX) := by
        have hdx := qfDx_homog uq.1 a0 1 c0; rw [mul_one, ← hqx_eq, ← hqz_eq] at hdx
        have hdz := qfDz_homog uq.1 a0 1 c0; rw [mul_one, ← hqx_eq, ← hqz_eq] at hdz
        rw [← huq, hdx, hdz]; ring
      rw [hsc] at hU
      exact isUnit_of_mul_isUnit_right hU
    obtain ⟨r2, r11, r02, htay⟩ := qfPoly_taylor_y1 a0 c0 du dw
    rw [show a0 + du = a1 by dsimp [du]; ring, show c0 + dw = c1 by dsimp [dw]; ring, hQ0, hQ1, sub_self] at htay
    have hL0 : cX * a0 + cY + cZ * c0 = 0 := by
      have h : uq.1 * (cX * a0 + cY + cZ * c0) = 0 := by
        rw [← huq, hqx_eq, hqz_eq] at hLq0; linear_combination hLq0
      exact (mul_eq_zero.mp h).resolve_left uq.ne_zero
    have hLp : cX * p.x + cY * p.y + cZ * p.z = up.1 * (cX * du + cZ * dw) := by
      rw [← hup, hpx_eq, hpz_eq]; dsimp only [du, dw]; linear_combination up.1 * hL0
    rw [hLp, coe_mul13, map_mul, (isUnit_O13_iff_v13_eq_one up.1).mp up.isUnit, one_mul]
    rw [v13_lin_eq_max_of_smooth_system hdet hdu_lt hdw_lt (v13_quad_rem_le r2 r11 r02 du dw) htay.symm rfl]
    have hm1 : q.y * p.z - q.z * p.y = (uq * up).1 * dw := by
      rw [← huq, ← hup, hqz_eq, hpz_eq, Units.val_mul]; dsimp only [dw]; ring
    have hm2 : q.z * p.x - q.x * p.z = (uq * up).1 * (c0 * du - a0 * dw) := by
      rw [hqx_eq, hqz_eq, hpx_eq, hpz_eq, Units.val_mul]; dsimp only [du, dw]; ring
    have hm3 : q.x * p.y - q.y * p.x = (uq * up).1 * (-du) := by
      rw [← huq, ← hup, hqx_eq, hpx_eq, Units.val_mul]; dsimp only [du]; ring
    rw [hm1, hm2, hm3, minVal3_13_smul_unit, minVal3_13, coe_neg13, Valuation.map_neg]
    have hle : v13 ((c0 * du - a0 * dw : O13) : Qbar) ≤ max (v13 (du : Qbar)) (v13 (dw : Qbar)) := by
      rw [coe_sub13]
      refine le_trans (v13_sub_le_max _ _) (max_le ?_ ?_)
      · rw [coe_mul13, map_mul]
        exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one c0)) (le_max_left _ _)
      · rw [coe_mul13, map_mul]
        exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one a0)) (le_max_right _ _)
    apply le_antisymm
    · exact max_le (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact max_le (le_max_right _ _) (max_le hle (le_max_left _ _))
  · -- Chart Z (`ψ13 q.z ≠ 0`, `ψ13 p.z ≠ 0`)
    have hpz : ψ13 p.z ≠ 0 := by rw [huz_bar]; exact mul_ne_zero hu_bar hqz
    obtain ⟨uq, huq⟩ := (isUnit_O13_iff_ψ13_ne_zero q.z).mpr hqz
    obtain ⟨up, hup⟩ := (isUnit_O13_iff_ψ13_ne_zero p.z).mpr hpz
    let a0 : O13 := uq⁻¹.1 * q.x; let b0 : O13 := uq⁻¹.1 * q.y
    let a1 : O13 := up⁻¹.1 * p.x; let b1 : O13 := up⁻¹.1 * p.y
    have hqx_eq : q.x = uq.1 * a0 := by simp [a0, ← mul_assoc, ← huq]
    have hqy_eq : q.y = uq.1 * b0 := by simp [b0, ← mul_assoc, ← huq]
    have hpx_eq : p.x = up.1 * a1 := by simp [a1, ← mul_assoc, ← hup]
    have hpy_eq : p.y = up.1 * b1 := by simp [b1, ← mul_assoc, ← hup]
    have hQ0 : qfPoly a0 b0 1 = 0 := by
      have h := qfPoly_homog uq.1 a0 b0 1; rw [mul_one, ← hqx_eq, ← hqy_eq] at h
      rw [show qfPoly q.x q.y uq.1 = 0 by rw [huq]; exact q.hQ] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 uq.ne_zero)
    have hQ1 : qfPoly a1 b1 1 = 0 := by
      have h := qfPoly_homog up.1 a1 b1 1; rw [mul_one, ← hpx_eq, ← hpy_eq] at h
      rw [show qfPoly p.x p.y up.1 = 0 by rw [hup]; exact p.hQ] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 up.ne_zero)
    let du : O13 := a1 - a0; let dv : O13 := b1 - b0
    have hdu_lt : v13 (du : Qbar) < 1 := (ψ13_eq_zero_iff du).mp (by
      have h1 : ψ13 up.1 * ψ13 a1 = ψ13 p.x := by rw [← map_mul, ← hpx_eq]
      have h2 : ψ13 uq.1 * ψ13 a0 = ψ13 q.x := by rw [← map_mul, ← hqx_eq]
      rw [hup, hux_bar] at h1; rw [huq] at h2
      have h3 : u_bar * ψ13 q.z * (ψ13 a1 - ψ13 a0) = 0 := by linear_combination h1 - u_bar * h2 - huz_bar * ψ13 a1
      simpa [du] using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu_bar hqz))
    have hdv_lt : v13 (dv : Qbar) < 1 := (ψ13_eq_zero_iff dv).mp (by
      have h1 : ψ13 up.1 * ψ13 b1 = ψ13 p.y := by rw [← map_mul, ← hpy_eq]
      have h2 : ψ13 uq.1 * ψ13 b0 = ψ13 q.y := by rw [← map_mul, ← hqy_eq]
      rw [hup, huy_bar] at h1; rw [huq] at h2
      have h3 : u_bar * ψ13 q.z * (ψ13 b1 - ψ13 b0) = 0 := by linear_combination h1 - u_bar * h2 - huz_bar * ψ13 b1
      simpa [dv] using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu_bar hqz))
    have hdet : IsUnit (qfDx a0 b0 1 * cY - qfDy a0 b0 1 * cX) := by
      have hc_xy : ψ13 cX ≠ 0 ∨ ψ13 cY ≠ 0 := by
        rcases hc_bar with hx | hy | hz
        · exact Or.inl hx
        · exact Or.inr hy
        · by_contra h; push Not at h; rw [h.1, h.2, zero_mul, zero_mul, zero_add, zero_add] at hψLq0
          exact hz ((mul_eq_zero.mp hψLq0).resolve_right hqz)
      have hU := hdet_unit (-cY) cX (0 : O13) (by ring) (by
        rcases hc_xy with hx | hy
        · exact Or.inl (by simp only [mul_zero, zero_sub, map_neg, neg_ne_zero, map_mul]; exact mul_ne_zero hqz hx)
        · exact Or.inr (Or.inl (by simp only [mul_zero, sub_zero, mul_neg, map_neg, neg_ne_zero, map_mul]; exact mul_ne_zero hqz hy)))
      have hsc : qfDx q.x q.y q.z * (-cY) + qfDy q.x q.y q.z * cX + qfDz q.x q.y q.z * 0 =
          (-(uq.1 ^ 3)) * (qfDx a0 b0 1 * cY - qfDy a0 b0 1 * cX) := by
        have hdx := qfDx_homog uq.1 a0 b0 1; rw [mul_one, ← hqx_eq, ← hqy_eq] at hdx
        have hdy := qfDy_homog uq.1 a0 b0 1; rw [mul_one, ← hqx_eq, ← hqy_eq] at hdy
        rw [← huq, hdx, hdy]; ring
      rw [hsc] at hU
      exact isUnit_of_mul_isUnit_right hU
    obtain ⟨r2, r11, r02, htay⟩ := qfPoly_taylor_z1 a0 b0 du dv
    rw [show a0 + du = a1 by dsimp [du]; ring, show b0 + dv = b1 by dsimp [dv]; ring, hQ0, hQ1, sub_self] at htay
    have hL0 : cX * a0 + cY * b0 + cZ = 0 := by
      have h : uq.1 * (cX * a0 + cY * b0 + cZ) = 0 := by
        rw [← huq, hqx_eq, hqy_eq] at hLq0; linear_combination hLq0
      exact (mul_eq_zero.mp h).resolve_left uq.ne_zero
    have hLp : cX * p.x + cY * p.y + cZ * p.z = up.1 * (cX * du + cY * dv) := by
      rw [← hup, hpx_eq, hpy_eq]; dsimp only [du, dv]; linear_combination up.1 * hL0
    rw [hLp, coe_mul13, map_mul, (isUnit_O13_iff_v13_eq_one up.1).mp up.isUnit, one_mul]
    rw [v13_lin_eq_max_of_smooth_system hdet hdu_lt hdv_lt (v13_quad_rem_le r2 r11 r02 du dv) htay.symm rfl]
    have hm1 : q.y * p.z - q.z * p.y = (uq * up).1 * (-dv) := by
      rw [← huq, ← hup, hqy_eq, hpy_eq, Units.val_mul]; dsimp only [dv]; ring
    have hm2 : q.z * p.x - q.x * p.z = (uq * up).1 * du := by
      rw [← huq, ← hup, hqx_eq, hpx_eq, Units.val_mul]; dsimp only [du]; ring
    have hm3 : q.x * p.y - q.y * p.x = (uq * up).1 * (a0 * dv - b0 * du) := by
      rw [hqx_eq, hqy_eq, hpx_eq, hpy_eq, Units.val_mul]; dsimp only [du, dv]; ring
    rw [hm1, hm2, hm3, minVal3_13_smul_unit, minVal3_13, coe_neg13, Valuation.map_neg]
    have hle : v13 ((a0 * dv - b0 * du : O13) : Qbar) ≤ max (v13 (du : Qbar)) (v13 (dv : Qbar)) := by
      rw [coe_sub13]
      refine le_trans (v13_sub_le_max _ _) (max_le ?_ ?_)
      · rw [coe_mul13, map_mul]
        exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one a0)) (le_max_right _ _)
      · rw [coe_mul13, map_mul]
        exact le_trans (mul_le_of_le_one_left zero_le (O13.valuation_le_one b0)) (le_max_left _ _)
    apply le_antisymm
    · exact max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact max_le (le_max_right _ _) (max_le (le_max_left _ _) hle)

/-- **Key `q = 13` Local Evaluation Formula**: for ANY smooth `P : QfPoint Qbar` (`redPt13 P ≠ S13_pt`),
`p : PrimPt13 P`, and ANY primitive form `F : V d O13` (`mapV d ψ13 F ≠ 0`) with `evalV d F p.x p.y p.z ≠ 0`:
`v13 (evalV d F p.x p.y p.z) = pairS13 P (divHom d FK hFK)` (EVEN when `S13_pt ∈ redPts13 (divHom d F)`!). -/
theorem v13_evalV_eq_pairS13 {d : ℕ} {F : V d O13} (hF_bar : mapV d ψ13 F ≠ 0)
    (hFK : mapV d iO13 F ≠ 0) {P : QfPoint Qbar} (hP_sm : redPt13 P ≠ S13_pt)
    (p : PrimPt13 P) (hFp : evalV d F p.x p.y p.z ≠ 0) :
    v13 ((evalV d F p.x p.y p.z : O13) : Qbar) = pairS13 P (divHom d (mapV d iO13 F) hFK) := by
  let FK := mapV d iO13 F
  let ZF : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hF_bar).toFinset
  let SF : Finset (QfPoint k13) := ((divHom d FK hFK).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let S_av1 : Finset (QfPoint k13) := (ZF ∪ SF).erase (redPt13 P)
  obtain ⟨L1, hL1K, hL1_bar, hL1_av, hL1_mult1, hL1_uniq⟩ :=
    exists_transversal_linForm_O13 P hP_sm S_av1 (Finset.notMem_erase _ _)
  let SL1 : Finset (QfPoint k13) :=
    ((divHom 1 (mapV 1 iO13 L1) hL1K).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let ZL1 : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hL1_bar).toFinset
  obtain ⟨L2, hL2_bar, hL2_av⟩ := exists_linForm_avoiding_O13 (ZF ∪ SF ∪ SL1 ∪ ZL1 ∪ {redPt13 P})
  have hL2K : mapV 1 iO13 L2 ≠ 0 := fun h0 => hL2_bar (by
    ext j; have := congrFun h0 j; change ψ13 (L2 j) = 0; rw [show L2 j = 0 from Subtype.ext this, map_zero])
  let SL2 : Finset (QfPoint k13) :=
    ((divHom 1 (mapV 1 iO13 L2) hL2K).support).image (fun v => redPt13 (ptOfPlaceQbar v))
  let ZL2 : Finset (QfPoint k13) := (finite_zeros_evalV_k13 hL2_bar).toFinset
  obtain ⟨L3, hL3_bar, hL3_av⟩ := exists_linForm_avoiding_O13 (ZF ∪ SF ∪ SL1 ∪ ZL1 ∪ SL2 ∪ ZL2 ∪ {redPt13 P})
  have hL3K : mapV 1 iO13 L3 ≠ 0 := fun h0 => hL3_bar (by
    ext j; have := congrFun h0 j; change ψ13 (L3 j) = 0; rw [show L3 j = 0 from Subtype.ext this, map_zero])
  let L3d : V d O13 := powV d L3
  have hL3d_bar : mapV d ψ13 L3d ≠ 0 := by
    rw [mapV_powV]; exact powV_ne_zero d hL3_bar
  have hL3dK : mapV d iO13 L3d ≠ 0 := by
    rw [mapV_powV]; exact powV_ne_zero d hL3K
  let f : (QfFuncField Qbar)ˣ := toFuncFieldUnit d FK hFK / toFuncFieldUnit d (mapV d iO13 L3d) hL3dK
  let g : (QfFuncField Qbar)ˣ := toFuncFieldUnit 1 (mapV 1 iO13 L1) hL1K / toFuncFieldUnit 1 (mapV 1 iO13 L2) hL2K
  have hdiv_f : divFuncRaw f = divHom d FK hFK - (d : ℤ) • divHom 1 (mapV 1 iO13 L3) hL3K := by
    have hpow := divHom_powV (F := Qbar) d (mapV 1 iO13 L3) hL3K
    have hcongr : divHom d (mapV d iO13 L3d) hL3dK = divHom d (powV d (mapV 1 iO13 L3)) (powV_ne_zero d hL3K) :=
      divHom_congr (mapV_powV iO13 d L3) hL3dK _
    have h1 : divFuncRaw f = divHom d FK hFK - divHom d (mapV d iO13 L3d) hL3dK := by
      ext v; simp [f, divHom, divFuncRaw_apply, ordAt_div]
    rw [h1, hcongr, hpow, natCast_zsmul]
  have hdiv_g : divFuncRaw g = divHom 1 (mapV 1 iO13 L1) hL1K - divHom 1 (mapV 1 iO13 L2) hL2K := by
    ext v; simp [g, divHom, divFuncRaw_apply, ordAt_div]
  have hP_not_F : ptPlace P ∉ (divHom d FK hFK).support := fun hm =>
    hFp (Subtype.ext (by
      have hz := evalVZero_of_ptPlace_mem_divHom hFK hm
      rwa [p.hP, evalVZero_mkPt, mapV_evalV_O13] at hz))
  have hred_ne_of_av : ∀ {m : ℕ} {A : V m O13} (hAK : mapV m iO13 A ≠ 0) {S : Finset (QfPoint k13)},
      (∀ Q ∈ S, ¬ evalVZero (mapV m ψ13 A) Q) →
      ∀ v ∈ (divHom m (mapV m iO13 A) hAK).support, redPt13 (ptOfPlaceQbar v) ∉ S := by
    intro m A hAK S hAv v hv hmem
    have hz := evalVZero_of_ptPlace_mem_divHom hAK (by rwa [ptPlace_ptOfPlaceQbar])
    exact hAv _ hmem (evalVZero_redPt13_of_evalVZero _ hz)
  have hdisj_F_L1 : Disjoint (divHom d FK hFK).support (divHom 1 (mapV 1 iO13 L1) hL1K).support := by
    refine Finset.disjoint_left.mpr fun v hvF hvL1 => ?_
    by_cases heq : redPt13 (ptOfPlaceQbar v) = redPt13 P
    · have hvp : ptOfPlaceQbar v = P := hL1_uniq (ptOfPlaceQbar v) (by rw [ptPlace_ptOfPlaceQbar]; exact hvL1) heq
      exact hP_not_F (by rw [← hvp, ptPlace_ptOfPlaceQbar]; exact hvF)
    · have hmem : redPt13 (ptOfPlaceQbar v) ∈ S_av1 := Finset.mem_erase.mpr
        ⟨heq, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvF)⟩
      exact hred_ne_of_av hL1K hL1_av v hvL1 hmem
  have hL2_av_SF : ∀ Q ∈ SF, ¬ evalVZero (mapV 1 ψ13 L2) Q := fun Q hQ =>
    hL2_av Q (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hQ))))
  have hL2_av_ZF : ∀ Q ∈ ZF, ¬ evalVZero (mapV 1 ψ13 L2) Q := fun Q hQ =>
    hL2_av Q (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hQ))))
  have hL3_av_SL1 : ∀ Q ∈ SL1, ¬ evalVZero (mapV 1 ψ13 L3) Q := fun Q hQ =>
    hL3_av Q (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hQ)))))
  have hL3_av_ZL1 : ∀ Q ∈ ZL1, ¬ evalVZero (mapV 1 ψ13 L3) Q := fun Q hQ =>
    hL3_av Q (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hQ))))
  have hL3_av_SL2 : ∀ Q ∈ SL2, ¬ evalVZero (mapV 1 ψ13 L3) Q := fun Q hQ =>
    hL3_av Q (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hQ)))
  have hL3_av_ZL2 : ∀ Q ∈ ZL2, ¬ evalVZero (mapV 1 ψ13 L3) Q := fun Q hQ =>
    hL3_av Q (Finset.mem_union_left _ (Finset.mem_union_right _ hQ))
  have hdisj_F_L2 : Disjoint (divHom d FK hFK).support (divHom 1 (mapV 1 iO13 L2) hL2K).support :=
    Finset.disjoint_left.mpr fun v hvF hvL2 =>
      hred_ne_of_av hL2K hL2_av_SF v hvL2 (Finset.mem_image_of_mem _ hvF)
  have hdisj_L3_L1 : Disjoint (divHom 1 (mapV 1 iO13 L3) hL3K).support (divHom 1 (mapV 1 iO13 L1) hL1K).support :=
    Finset.disjoint_left.mpr fun v hvL3 hvL1 =>
      hred_ne_of_av hL3K hL3_av_SL1 v hvL3 (Finset.mem_image_of_mem _ hvL1)
  have hdisj_L3_L2 : Disjoint (divHom 1 (mapV 1 iO13 L3) hL3K).support (divHom 1 (mapV 1 iO13 L2) hL2K).support :=
    Finset.disjoint_left.mpr fun v hvL3 hvL2 =>
      hred_ne_of_av hL3K hL3_av_SL2 v hvL3 (Finset.mem_image_of_mem _ hvL2)
  have hdisj_fg : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by
    rw [hdiv_f, hdiv_g]
    refine Disjoint.mono (Finsupp.support_sub.trans (Finset.union_subset_union (Finset.Subset.refl _) Finsupp.support_smul))
      Finsupp.support_sub ?_
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_F_L1, hdisj_F_L2⟩,
      Finset.disjoint_union_right.mpr ⟨hdisj_L3_L1, hdisj_L3_L2⟩⟩
  have hweil := weil_reciprocity (f := f) (g := g) hdisj_fg
  have hord_f : ∀ v ∈ (divHom 1 (mapV 1 iO13 L1) hL1K).support ∪ (divHom 1 (mapV 1 iO13 L2) hL2K).support, ordAt v f = 0 := by
    intro v hv
    have hnot : v ∉ (divFuncRaw f).support := by
      rw [hdiv_f]
      intro hm
      rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h2
      · rcases Finset.mem_union.mp hv with h | h
        · exact Finset.disjoint_left.mp hdisj_F_L1 h1 h
        · exact Finset.disjoint_left.mp hdisj_F_L2 h1 h
      · have h2' := Finsupp.support_smul h2
        rcases Finset.mem_union.mp hv with h | h
        · exact Finset.disjoint_left.mp hdisj_L3_L1 h2' h
        · exact Finset.disjoint_left.mp hdisj_L3_L2 h2' h
    simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
  have hord_g : ∀ v ∈ (divHom d FK hFK).support ∪ (divHom 1 (mapV 1 iO13 L3) hL3K).support, ordAt v g = 0 := by
    intro v hv
    have hnot : v ∉ (divFuncRaw g).support := by
      rw [hdiv_g]
      intro hm
      rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h2
      · rcases Finset.mem_union.mp hv with h | h
        · exact Finset.disjoint_left.mp hdisj_F_L1 h h1
        · exact Finset.disjoint_left.mp hdisj_L3_L1 h h1
      · rcases Finset.mem_union.mp hv with h | h
        · exact Finset.disjoint_left.mp hdisj_F_L2 h h2
        · exact Finset.disjoint_left.mp hdisj_L3_L2 h h2
    simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
  have hv_unit_av : ∀ {m : ℕ} {A : V m O13} {Q : QfPoint Qbar} (q : PrimPt13 Q),
      ¬ evalVZero (mapV m ψ13 A) (redPt13 Q) → v13 ((evalV m A q.x q.y q.z : O13) : Qbar) = 1 := fun q hnav => by
    apply (isUnit_O13_iff_v13_eq_one _).mp
    rw [isUnit_O13_iff_ψ13_ne_zero]; intro h0; apply hnav
    rw [q.hP, redPt13_mkPt_primitive q.hQ q.hred, evalVZero_mkPt, ← mapV_evalV]; exact h0
  have hv_f_at : ∀ (Q : QfPoint Qbar) (q : PrimPt13 Q),
      ¬ evalVZero (mapV 1 ψ13 L3) (redPt13 Q) →
      v13 (normRes (ptPlace Q) f.val) = v13 ((evalV d F q.x q.y q.z : O13) : Qbar) := fun Q q hnav3 => by
    have hL3u : v13 ((evalV 1 L3 q.x q.y q.z : O13) : Qbar) = 1 := hv_unit_av q hnav3
    have hL3du : v13 ((evalV d L3d q.x q.y q.z : O13) : Qbar) = 1 := by
      dsimp only [L3d]; rw [evalV_powV d L3 q.hQ, coe_pow13, map_pow, hL3u, one_pow]
    have hL3d_ne : evalV d (mapV d iO13 L3d) (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) ≠ 0 := by
      rw [mapV_evalV_O13]; exact (Valuation.ne_zero_iff v13).mp (by rw [hL3du]; exact one_ne_zero)
    have hnr : normRes (ptPlace Q) f.val =
        evalV d FK (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) /
        evalV d (mapV d iO13 L3d) (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) := by
      dsimp only [f]; rw [Units.val_div_eq_div_val]; conv_lhs => rw [q.hP]
      exact normRes_ptPlace_divHomRatio FK (mapV d iO13 L3d) q.hneK q.hQK hL3d_ne
    rw [hnr, map_div₀, mapV_evalV_O13, mapV_evalV_O13, hL3du, div_one]
  have evalDiv_sub : ∀ (u : (QfFuncField Qbar)ˣ) {D1 D2 : Stage2.Div Qbar},
      (∀ v ∈ D1.support, ordAt v u = 0) → (∀ v ∈ D2.support, ordAt v u = 0) →
      evalDiv u (D1 - D2) = evalDiv u D1 / evalDiv u D2 := fun u {D1 D2} h1 h2 => by
    rw [sub_eq_add_neg, show -D2 = (-1 : ℤ) • D2 by simp,
      evalDiv_add u h1 (fun v hv => h2 v (Finsupp.support_smul hv)),
      evalDiv_zsmul u (-1) h2, zpow_neg_one, ← div_eq_mul_inv]
  -- Evaluate `v13 (evalDiv f (divFuncRaw g))`:
  have hLHS : v13 (evalDiv f (divFuncRaw g)) = v13 ((evalV d F p.x p.y p.z : O13) : Qbar) := by
    rw [hdiv_g, evalDiv_sub f (fun v hv => hord_f v (Finset.mem_union_left _ hv))
      (fun v hv => hord_f v (Finset.mem_union_right _ hv)), map_div₀]
    have hvL2 : v13 (evalDiv f (divHom 1 (mapV 1 iO13 L2) hL2K)) = 1 := by
      unfold evalDiv; rw [map_prod]
      refine Finset.prod_eq_one fun v hv => ?_
      rw [map_zpow₀, ← ptPlace_ptOfPlaceQbar v]
      obtain ⟨q⟩ := exists_primPt13 (ptOfPlaceQbar v)
      have hnav3 : ¬ evalVZero (mapV 1 ψ13 L3) (redPt13 (ptOfPlaceQbar v)) :=
        hL3_av_SL2 _ (Finset.mem_image_of_mem _ hv)
      have hnavF : ¬ evalVZero (mapV d ψ13 F) (redPt13 (ptOfPlaceQbar v)) := fun hz =>
        hred_ne_of_av hL2K hL2_av_ZF v hv ((Set.Finite.mem_toFinset _).mpr hz)
      rw [hv_f_at _ q hnav3, hv_unit_av q hnavF, one_zpow]
    have hvL1 : v13 (evalDiv f (divHom 1 (mapV 1 iO13 L1) hL1K)) = v13 ((evalV d F p.x p.y p.z : O13) : Qbar) := by
      unfold evalDiv; rw [map_prod]
      have hP_in : ptPlace P ∈ (divHom 1 (mapV 1 iO13 L1) hL1K).support :=
        Finsupp.mem_support_iff.mpr (by rw [hL1_mult1]; decide)
      rw [Finset.prod_eq_single (ptPlace P)]
      · rw [hL1_mult1, zpow_one]
        exact hv_f_at P p (hL3_av _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · intro v hv hne
        rw [map_zpow₀, ← ptPlace_ptOfPlaceQbar v]
        obtain ⟨q⟩ := exists_primPt13 (ptOfPlaceQbar v)
        have hnav3 : ¬ evalVZero (mapV 1 ψ13 L3) (redPt13 (ptOfPlaceQbar v)) :=
          hL3_av_SL1 _ (Finset.mem_image_of_mem _ hv)
        have hnavF : ¬ evalVZero (mapV d ψ13 F) (redPt13 (ptOfPlaceQbar v)) := fun hz => by
          by_cases hred : redPt13 (ptOfPlaceQbar v) = redPt13 P
          · exact hne ((ptPlace_ptOfPlaceQbar v).symm.trans (congrArg ptPlace (hL1_uniq _ (by rwa [ptPlace_ptOfPlaceQbar]) hred)))
          · exact hred_ne_of_av hL1K hL1_av v hv (Finset.mem_erase.mpr ⟨hred, Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hz)⟩)
        rw [hv_f_at _ q hnav3, hv_unit_av q hnavF, one_zpow]
      · intro hnot; exact absurd hP_in hnot
    rw [hvL1, hvL2, div_one]
  -- Evaluate `v13 (evalDiv g (divFuncRaw f))`:
  have hv_g_at : ∀ (Q : QfPoint Qbar) (q : PrimPt13 Q),
      ¬ evalVZero (mapV 1 ψ13 L2) (redPt13 Q) →
      v13 (normRes (ptPlace Q) g.val) = v13 ((evalV 1 L1 q.x q.y q.z : O13) : Qbar) := fun Q q hnav2 => by
    have hL2u : v13 ((evalV 1 L2 q.x q.y q.z : O13) : Qbar) = 1 := hv_unit_av q hnav2
    have hL2_ne : evalV 1 (mapV 1 iO13 L2) (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) ≠ 0 := by
      rw [mapV_evalV_O13]; exact (Valuation.ne_zero_iff v13).mp (by rw [hL2u]; exact one_ne_zero)
    have hnr : normRes (ptPlace Q) g.val =
        evalV 1 (mapV 1 iO13 L1) (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) /
        evalV 1 (mapV 1 iO13 L2) (q.x : Qbar) (q.y : Qbar) (q.z : Qbar) := by
      dsimp only [g]; rw [Units.val_div_eq_div_val]; conv_lhs => rw [q.hP]
      exact normRes_ptPlace_divHomRatio _ _ q.hneK q.hQK hL2_ne
    rw [hnr, map_div₀, mapV_evalV_O13, mapV_evalV_O13, hL2u, div_one]
  have hRHS : v13 (evalDiv g (divFuncRaw f)) = pairS13 P (divHom d FK hFK) := by
    rw [hdiv_f, evalDiv_sub g (fun v hv => hord_g v (Finset.mem_union_left _ hv))
      (fun v hv => hord_g v (Finset.mem_union_right _ (Finsupp.support_smul hv))),
      evalDiv_zsmul g (d : ℤ) (fun v hv => hord_g v (Finset.mem_union_right _ hv)), map_div₀, map_zpow₀]
    have hvL3 : v13 (evalDiv g (divHom 1 (mapV 1 iO13 L3) hL3K)) = 1 := by
      unfold evalDiv; rw [map_prod]
      refine Finset.prod_eq_one fun v hv => ?_
      rw [map_zpow₀, ← ptPlace_ptOfPlaceQbar v]
      obtain ⟨q⟩ := exists_primPt13 (ptOfPlaceQbar v)
      have hnav2 : ¬ evalVZero (mapV 1 ψ13 L2) (redPt13 (ptOfPlaceQbar v)) := fun hz =>
        hred_ne_of_av hL3K hL3_av_ZL2 v hv ((Set.Finite.mem_toFinset _).mpr hz)
      have hnav1 : ¬ evalVZero (mapV 1 ψ13 L1) (redPt13 (ptOfPlaceQbar v)) := fun hz =>
        hred_ne_of_av hL3K hL3_av_ZL1 v hv ((Set.Finite.mem_toFinset _).mpr hz)
      rw [hv_g_at _ q hnav2, hv_unit_av q hnav1, one_zpow]
    rw [hvL3, one_zpow, div_one]
    unfold evalDiv pairS13; rw [map_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [map_zpow₀, ← ptPlace_ptOfPlaceQbar v]
    congr 1
    rw [ptOfPlaceQbar_ptPlace]
    obtain ⟨q⟩ := exists_primPt13 (ptOfPlaceQbar v)
    have hnav2 : ¬ evalVZero (mapV 1 ψ13 L2) (redPt13 (ptOfPlaceQbar v)) :=
      hL2_av_SF _ (Finset.mem_image_of_mem _ hv)
    rw [hv_g_at _ q hnav2]
    by_cases hred : redPt13 (ptOfPlaceQbar v) = redPt13 P
    · exact v13_evalV_transversal_eq_ptInter13 hP_sm hL1K hL1_bar hL1_mult1 hL1_uniq q hred
    · have hnav1 : ¬ evalVZero (mapV 1 ψ13 L1) (redPt13 (ptOfPlaceQbar v)) :=
        hL1_av _ (Finset.mem_erase.mpr ⟨hred, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩)
      rw [hv_unit_av q hnav1, (ptInter13_eq_one_iff P (ptOfPlaceQbar v)).mpr (Ne.symm hred)]
  rw [← hLHS, hweil, hRHS]

/-- Upper bound `v13 (evalV d F p) ≤ pairS13 P (divHom d F)` for ANY nonzero `F : V d O13` (not necessarily primitive mod 13). -/
theorem v13_evalV_le_pairS13 {d : ℕ} {F : V d O13} (hFK : mapV d iO13 F ≠ 0)
    {P : QfPoint Qbar} (hP_sm : redPt13 P ≠ S13_pt) (p : PrimPt13 P) (hFp : evalV d F p.x p.y p.z ≠ 0) :
    v13 ((evalV d F p.x p.y p.z : O13) : Qbar) ≤ pairS13 P (divHom d (mapV d iO13 F) hFK) := by
  have hS_ne : (Finset.univ.filter (fun m : ReducedMon d => F m ≠ 0)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hFK; ext m
    have hm : F m = 0 := by by_contra hne; exact Finset.notMem_empty m (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
    simp [mapV, hm]
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image _ (fun m : ReducedMon d => v13 ((F m : O13) : Qbar)) hS_ne
  have hm0_ne : (F m0 : Qbar) ≠ 0 := fun h0 => (Finset.mem_filter.mp hm0).2 (Subtype.ext h0)
  let c : O13 := F m0
  have hc_ne : (c : Qbar) ≠ 0 := hm0_ne
  have hmem : ∀ m, (F m : Qbar) / (c : Qbar) ∈ O13 := fun m => by
    rw [← O13.valuation_le_one_iff, map_div₀]
    by_cases h0 : F m = 0
    · rw [h0]; simp
    · exact div_le_one_of_le₀ (hmax m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h0⟩)) zero_le
  let G : V d O13 := fun m => ⟨(F m : Qbar) / (c : Qbar), hmem m⟩
  have hF_sc : F = c • G := by
    ext m; change (F m : Qbar) = (c : Qbar) * ((F m : Qbar) / (c : Qbar))
    field_simp [hc_ne]
  have hG_bar : mapV d ψ13 G ≠ 0 := fun h0 => by
    have h1 := congrFun h0 m0
    have hGm0 : G m0 = 1 := Subtype.ext (div_self hc_ne)
    change ψ13 (G m0) = 0 at h1; rw [hGm0, map_one] at h1; exact one_ne_zero h1
  have hGK : mapV d iO13 G ≠ 0 := fun h0 => hFK (by rw [hF_sc, mapV_smul, h0, smul_zero])
  have hdiv_eq : divHom d (mapV d iO13 F) hFK = divHom d (mapV d iO13 G) hGK := by
    have h1 : mapV d iO13 F = (c : Qbar) • mapV d iO13 G := by rw [hF_sc, mapV_smul]; rfl
    exact (divHom_congr h1 hFK (smul_ne_zero hc_ne hGK)).trans (divHom_smul d hc_ne hGK)
  have hev_eq : evalV d F p.x p.y p.z = c * evalV d G p.x p.y p.z := by
    rw [hF_sc]; simp [evalV, Finset.mul_sum, mul_assoc]
  have hGp_ne : evalV d G p.x p.y p.z ≠ 0 := fun h0 => hFp (by rw [hev_eq, h0, mul_zero])
  rw [hdiv_eq, ← v13_evalV_eq_pairS13 hG_bar hGK hP_sm p hGp_ne, hev_eq, coe_mul13, map_mul]
  exact mul_le_of_le_one_left zero_le (O13.valuation_le_one c)

end BdmtvSplitCartan13.Stage4
