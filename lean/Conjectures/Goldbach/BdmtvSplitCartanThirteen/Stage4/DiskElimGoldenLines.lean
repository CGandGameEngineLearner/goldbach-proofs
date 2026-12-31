import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ColemanGrossHeight
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimThirdKind
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimChowEngine

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination: Companion Determinants and the 4 Golden Lines

1. **Logarithm Constants**: `log7 2`, `log7 3`, `log7 (81/2)`, `log7 (4/9)` mod `7^5`.
2. **Vandermonde Companion-Matrix Determinant & Residual Line Evaluation (`evalDiv_RLine_eq_det`)**:
   Proves `(quotMulMat p f).det = ∏ i, evalQuot f (r i)` and computes `evalDiv (uA / uB) R_L`
   for any degree-3 residual line divisor `R_L` via a `3 × 3` companion-matrix determinant.
3. **Universal Simple-Multiplicity Lemmas & The 4 Golden Basis Lines**:
   `L0 = Y + 3Z`, `M1 = X - 3Z`, `M2 = X - Y + Z`, `M4 = X + Y - 2Z`, defining
   `WBasisQ k = R_L0 - R_Mk = D_k + div(L0 / Mk)`, their mod-`7^5` companion-matrix readout
   `toZModPow5_log7_evalDiv_WBasisQ7`, and mod-7 avoidance `redDiv7_RLineQ7_disk_eq_zero`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix Polynomial

/-! ## Section 1: 7-adic Logarithm Constants mod `7^5` -/

theorem toZModPow5_log7_two : PadicInt.toZModPow 5 (log7 (2 : ℚ_[7])) = 10570 := by
  have h := toZModPow5_log7_unit (u := (2 : ℤ_[7])) (by rw [map_ofNat]; decide)
  rw [show ((2 : ℤ_[7]) : ℚ_[7]) = 2 from by norm_cast] at h
  rw [h, map_ofNat]; decide +kernel

theorem toZModPow5_log7_three : PadicInt.toZModPow 5 (log7 (3 : ℚ_[7])) = 15295 := by
  have h := toZModPow5_log7_unit (u := (3 : ℤ_[7])) (by rw [map_ofNat]; decide)
  rw [show ((3 : ℤ_[7]) : ℚ_[7]) = 3 from by norm_cast] at h
  rw [h, map_ofNat]; decide +kernel

theorem toZModPow5_log7_81_div_2 : PadicInt.toZModPow 5 (log7 ((81 : ℚ_[7]) / 2)) = 189 := by
  rw [log7_div (by norm_num) (by norm_num), show (81 : ℚ_[7]) = 3 ^ 4 by norm_num,
    log7_pow (by norm_num), map_sub, map_mul, map_natCast, toZModPow5_log7_three, toZModPow5_log7_two]
  decide +kernel

theorem toZModPow5_log7_4_div_9 : PadicInt.toZModPow 5 (log7 ((4 : ℚ_[7]) / 9)) = 7357 := by
  rw [log7_div (by norm_num) (by norm_num), show (4 : ℚ_[7]) = 2 ^ 2 by norm_num,
    show (9 : ℚ_[7]) = 3 ^ 2 by norm_num, log7_pow (by norm_num), log7_pow (by norm_num),
    map_sub, map_mul, map_mul, map_natCast, toZModPow5_log7_two, toZModPow5_log7_three]
  decide +kernel

/-! ## Section 2: Companion-Matrix Determinant & Residual Line Evaluation (`evalDiv_RLine_eq_det`) -/

/-- **Vandermonde Companion-Matrix Determinant Identity**:
if `r : Fin d → K` are pairwise distinct roots of the monic polynomial `p`, then
`(quotMulMat p f).det = ∏ i, evalQuot f (r i)` for every `f : Fin d → K`. -/
theorem det_quotMulMat_eq_prod_evalQuot {d : ℕ} (hd : 0 < d) {K : Type*} [Field K]
    (p f : Fin d → K) (r : Fin d → K)
    (hr : ∀ i, evalMonic p (r i) = 0) (hinj : Function.Injective r) :
    (quotMulMat p f).det = ∏ i : Fin d, evalQuot f (r i) := by
  let V : Matrix (Fin d) (Fin d) K := Matrix.vandermonde r
  have hVM : V * quotMulMat p f = Matrix.diagonal (fun i => evalQuot f (r i)) * V := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, V, Matrix.vandermonde_apply, quotMulMat, Matrix.of_apply]
    have hL : ∑ k : Fin d, r i ^ k.1 * quotMul p f (fun s => if s = j then 1 else 0) k =
        evalQuot (quotMul p f (fun s => if s = j then 1 else 0)) (r i) := by
      unfold evalQuot; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hEj : evalQuot (fun s : Fin d => if s = j then (1 : K) else 0) (r i) = r i ^ j.1 := by
      unfold evalQuot
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hL, evalQuot_quotMul hd p f _ (r i) (hr i), hEj]
  have hV_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hinj h))
  have hdet := congrArg Matrix.det hVM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  exact mul_left_cancel₀ hV_ne (by linear_combination hdet)

/-- Evaluate a general degree-`m` homogeneous polynomial `e : V m R` in the quotient algebra
`R[w] / (P(w))` at coordinates `(xQ, yQ, zQ)`. -/
def evalVd_quot {d m : ℕ} {R : Type*} [CommRing R]
    (p : Fin d → R) (e : Stage2.V m R) (xQ yQ zQ : Fin d → R) : Fin d → R :=
  fun i => ∑ t : Stage2.ReducedMon m, e t *
    quotMul p (quotMul p (quotPow p xQ t.1.1) (quotPow p yQ t.1.2.1)) (quotPow p zQ t.1.2.2) i

lemma map_evalVd_quot {d m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin d → R) (e : Stage2.V m R) (xQ yQ zQ : Fin d → R) :
    (fun i => φ (evalVd_quot p e xQ yQ zQ i)) =
      evalVd_quot (φ ∘ p) (Stage2.mapV m φ e) (φ ∘ xQ) (φ ∘ yQ) (φ ∘ zQ) := by
  ext i
  simp only [evalVd_quot, Stage2.mapV, map_sum, map_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  have h1 := congrFun (map_quotMul φ p (quotMul p (quotPow p xQ t.1.1) (quotPow p yQ t.1.2.1))
    (quotPow p zQ t.1.2.2)) i
  rw [h1]
  have h2 : φ ∘ quotMul p (quotPow p xQ t.1.1) (quotPow p yQ t.1.2.1) =
      quotMul (φ ∘ p) (quotPow (φ ∘ p) (φ ∘ xQ) t.1.1) (quotPow (φ ∘ p) (φ ∘ yQ) t.1.2.1) := by
    rw [show (φ ∘ quotMul p _ _) = fun j => φ (quotMul p _ _ j) from rfl, map_quotMul,
      show (φ ∘ quotPow p xQ t.1.1) = fun j => φ (quotPow p xQ t.1.1 j) from rfl,
      show (φ ∘ quotPow p yQ t.1.2.1) = fun j => φ (quotPow p yQ t.1.2.1 j) from rfl,
      map_quotPow, map_quotPow]
  have h3 : φ ∘ quotPow p zQ t.1.2.2 = quotPow (φ ∘ p) (φ ∘ zQ) t.1.2.2 := map_quotPow φ p zQ t.1.2.2
  rw [h2, h3]

lemma evalQuot_evalVd_quot {d m : ℕ} (hd : 0 < d) {R : Type*} [CommRing R]
    (p : Fin d → R) (e : Stage2.V m R) (xQ yQ zQ : Fin d → R) (w : R) (hw : evalMonic p w = 0) :
    evalQuot (evalVd_quot p e xQ yQ zQ) w =
      Stage2.evalV m e (evalQuot xQ w) (evalQuot yQ w) (evalQuot zQ w) := by
  unfold evalQuot evalVd_quot Stage2.evalV
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc ∑ i : Fin d, e t * quotMul p (quotMul p (quotPow p xQ t.1.1) (quotPow p yQ t.1.2.1))
          (quotPow p zQ t.1.2.2) i * w ^ i.1
      = e t * evalQuot (quotMul p (quotMul p (quotPow p xQ t.1.1) (quotPow p yQ t.1.2.1))
          (quotPow p zQ t.1.2.2)) w := by
          unfold evalQuot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = e t * (evalQuot xQ w ^ t.1.1 * evalQuot yQ w ^ t.1.2.1 * evalQuot zQ w ^ t.1.2.2) := by
          rw [evalQuot_quotMul hd p _ _ w hw, evalQuot_quotMul hd p _ _ w hw,
            evalQuot_quotPow hd p xQ _ w hw, evalQuot_quotPow hd p yQ _ w hw,
            evalQuot_quotPow hd p zQ _ w hw]
    _ = e t * evalQuot xQ w ^ t.1.1 * evalQuot yQ w ^ t.1.2.1 * evalQuot zQ w ^ t.1.2.2 := by ring

/-- Computable `evalVd_quot` over `ZMod (7^5)` from a list of `V m` coefficients. -/
def evalVdList_quot {d : ℕ} (m : ℕ) (p : Fin d → ZMod (7 ^ 5)) (cs : List ℕ)
    (xQ yQ zQ : Fin d → ZMod (7 ^ 5)) : Fin d → ZMod (7 ^ 5) :=
  evalVd_quot p (vecOfFin m fun j => (cs.getD j.1 0 : ZMod (7 ^ 5))) xQ yQ zQ

private lemma det_quotMulMat_evalVd_ne_zero_imp {m : ℕ} {F : Type*} [Field F]
    (p xL yL : Fin 3 → F) (A : Stage2.V m F)
    (hdetA : (quotMulMat p (evalVd_quot p A xL yL (quotOne : Fin 3 → F))).det ≠ 0) : A ≠ 0 := by
  intro h0; apply hdetA
  have hz : evalVd_quot p A xL yL (quotOne : Fin 3 → F) = 0 := by ext i; simp [evalVd_quot, h0]
  have hm : quotMulMat p (evalVd_quot p A xL yL (quotOne : Fin 3 → F)) = 0 := by
    ext i j; simp [quotMulMat, hz, quotMul]
  rw [hm]; exact Matrix.det_zero

private lemma monic_cubic_three_distinct_roots {K : Type*} [Field K] [IsAlgClosed K]
    (p : Fin 3 → K) (hsep : ∀ w : K, evalMonic p w = 0 → evalQuot (quotDeriv p) w ≠ 0) :
    ∃ r : Fin 3 → K, (∀ i, evalMonic p (r i) = 0) ∧ Function.Injective r := by
  let P : Polynomial K := Polynomial.X ^ 3 + ∑ i : Fin 3, Polynomial.C (p i) * Polynomial.X ^ i.1
  have hP_eval : ∀ w : K, P.eval w = evalMonic p w := fun w => by
    change Polynomial.evalRingHom w P = evalMonic p w
    simp only [P, evalMonic, map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C]
  have hlt : (∑ i : Fin 3, Polynomial.C (p i) * Polynomial.X ^ i.1).degree < (Polynomial.X ^ 3 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 3)]
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le i.1 (p i)).trans_lt (WithBot.coe_lt_coe.mpr i.2)
  have hP_deg : P.natDegree = 3 := by
    rw [← Polynomial.degree_eq_iff_natDegree_eq_of_pos (by omega)]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  have hP_monic : P.Monic := (Polynomial.monic_X_pow 3).add_of_left hlt
  have hsplit := IsAlgClosed.splits P
  have hcard : P.roots.card = 3 := by
    rw [← hsplit.natDegree_eq_card_roots, hP_deg]
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro w
    by_cases hw : P.eval w = 0
    · have hnd : (Polynomial.derivative P).eval w ≠ 0 := by
        rw [← evalQuot_quotDeriv (by omega) p w]; exact hsep w (hP_eval w ▸ hw)
      have hnot2 : ¬ ((Polynomial.X - Polynomial.C w) ^ 2 ∣ P) := by
        rintro ⟨Q, hQ⟩
        have hd := congrArg (fun q => (Polynomial.derivative q).eval w) hQ
        simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 2 - 1 ≠ 0)] at hd
        ring_nf at hd; exact hnd hd
      have hmult : P.rootMultiplicity w ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hnot2 (dvd_trans (pow_dvd_pow _ hgt) (Polynomial.pow_rootMultiplicity_dvd P w))
      rwa [Polynomial.count_roots]
    · have h0 : P.roots.count w = 0 := by
        rw [Multiset.count_eq_zero, Polynomial.mem_roots hP_monic.ne_zero]; exact hw
      omega
  have hlen : P.roots.toList.length = 3 := by rw [Multiset.length_toList, hcard]
  let r : Fin 3 → K := fun i => P.roots.toList.get ⟨i.1, by omega⟩
  refine ⟨r, fun i => ?_, fun i j hij => ?_⟩
  · have hm : r i ∈ P.roots := by
      rw [← Multiset.mem_toList]; exact List.get_mem _ _
    exact (hP_eval (r i)).symm.trans ((Polynomial.mem_roots hP_monic.ne_zero).mp hm)
  · have hndL : P.roots.toList.Nodup := Multiset.coe_nodup.mp (by rwa [Multiset.coe_toList])
    have hidx : (⟨i.1, by omega⟩ : Fin P.roots.toList.length) = ⟨j.1, by omega⟩ :=
      (List.nodup_iff_injective_get.mp hndL) hij
    exact Fin.ext (congrArg (Fin.val : Fin P.roots.toList.length → ℕ) hidx)

private lemma disjoint_of_mapDiv_disjoint {F K : Type*} [Field F] [Field K]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : K) ≠ 0)] (φ : F →+* K)
    (u : (Stage2.QfFuncField F)ˣ) {R_L : Stage2.Div F} (hR_nn : 0 ≤ R_L)
    (hdisjK : Disjoint (Stage2.divFuncRaw (mapFuncFieldUnit φ u)).support (Stage2.mapDiv φ R_L).support) :
    Disjoint (Stage2.divFuncRaw u).support R_L.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have hsupp_ne : (Stage2.mapDiv φ (Finsupp.single v (1 : ℤ))).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h0
    have hd := Stage2.degDiv_mapDiv φ (Finsupp.single v (1 : ℤ))
    rw [h0, map_zero, Stage2.degDiv_single, mul_one] at hd
    have := Stage2.placeDeg_pos v; omega
  obtain ⟨w, hw⟩ := hsupp_ne
  have hnn_v : 0 ≤ Finsupp.single v (1 : ℤ) := Finsupp.single_nonneg.mpr (by norm_num)
  have hw_pos : 0 < Stage2.mapDiv φ (Finsupp.single v 1) w :=
    lt_of_le_of_ne (mapDiv_nonneg φ hnn_v w) (Ne.symm (Finsupp.mem_support_iff.mp hw))
  have hle_R : Finsupp.single v (1 : ℤ) ≤ R_L := fun s => by
    by_cases hsv : s = v
    · subst hsv
      have h1 : 0 ≤ R_L s := hR_nn s
      have h2 : R_L s ≠ 0 := Finsupp.mem_support_iff.mp hv2
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hsv]; exact hR_nn s
  have hw_R : w ∈ (Stage2.mapDiv φ R_L).support := by
    have hm : 0 ≤ Stage2.mapDiv φ (R_L - Finsupp.single v 1) w := mapDiv_nonneg φ (sub_nonneg.mpr hle_R) w
    rw [map_sub, Finsupp.sub_apply] at hm
    rw [Finsupp.mem_support_iff]; omega
  have hdisj_pn : Disjoint (Stage2.mapDiv φ (Stage2.divPosPart (Stage2.divFuncRaw u))).support
      (Stage2.mapDiv φ (Stage2.divNegPart (Stage2.divFuncRaw u))).support :=
    disjoint_mapDiv_eff φ (Stage2.divPosPart_nonneg _) (Stage2.divNegPart_nonneg _)
      (Finset.disjoint_left.mpr fun s hs1 hs2 => by
        rw [Finsupp.mem_support_iff, Stage2.divPosPart, Finsupp.mapRange_apply] at hs1
        rw [Finsupp.mem_support_iff, Stage2.divNegPart, Finsupp.mapRange_apply] at hs2
        omega)
  have hpn_v : v ∈ (Stage2.divPosPart (Stage2.divFuncRaw u)).support ∨
      v ∈ (Stage2.divNegPart (Stage2.divFuncRaw u)).support := by
    have h := Finsupp.mem_support_iff.mp hv1
    simp only [Finsupp.mem_support_iff, Stage2.divPosPart, Stage2.divNegPart, Finsupp.mapRange_apply]
    omega
  have hw_u : w ∈ (Stage2.divFuncRaw (mapFuncFieldUnit φ u)).support := by
    rw [← mapDiv_divFuncRaw φ u, ← Stage2.divPosPart_sub_divNegPart (Stage2.divFuncRaw u), map_sub,
      Finsupp.mem_support_iff, Finsupp.sub_apply]
    rcases hpn_v with hv_p | hv_n
    · have hle : Finsupp.single v (1 : ℤ) ≤ Stage2.divPosPart (Stage2.divFuncRaw u) := fun s => by
        by_cases hsv : s = v
        · subst hsv
          have h1 : 0 ≤ Stage2.divPosPart (Stage2.divFuncRaw u) s := Stage2.divPosPart_nonneg _ s
          have h2 : Stage2.divPosPart (Stage2.divFuncRaw u) s ≠ 0 := Finsupp.mem_support_iff.mp hv_p
          rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hsv]; exact Stage2.divPosPart_nonneg _ s
      have hwp : 0 < Stage2.mapDiv φ (Stage2.divPosPart (Stage2.divFuncRaw u)) w := by
        have hm : 0 ≤ Stage2.mapDiv φ (Stage2.divPosPart (Stage2.divFuncRaw u) - Finsupp.single v 1) w :=
          mapDiv_nonneg φ (sub_nonneg.mpr hle) w
        rw [map_sub, Finsupp.sub_apply] at hm; omega
      have hwn : Stage2.mapDiv φ (Stage2.divNegPart (Stage2.divFuncRaw u)) w = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_pn (Finsupp.mem_support_iff.mpr (by omega)))
      omega
    · have hle : Finsupp.single v (1 : ℤ) ≤ Stage2.divNegPart (Stage2.divFuncRaw u) := fun s => by
        by_cases hsv : s = v
        · subst hsv
          have h1 : 0 ≤ Stage2.divNegPart (Stage2.divFuncRaw u) s := Stage2.divNegPart_nonneg _ s
          have h2 : Stage2.divNegPart (Stage2.divFuncRaw u) s ≠ 0 := Finsupp.mem_support_iff.mp hv_n
          rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hsv]; exact Stage2.divNegPart_nonneg _ s
      have hwn : 0 < Stage2.mapDiv φ (Stage2.divNegPart (Stage2.divFuncRaw u)) w := by
        have hm : 0 ≤ Stage2.mapDiv φ (Stage2.divNegPart (Stage2.divFuncRaw u) - Finsupp.single v 1) w :=
          mapDiv_nonneg φ (sub_nonneg.mpr hle) w
        rw [map_sub, Finsupp.sub_apply] at hm; omega
      have hwp : Stage2.mapDiv φ (Stage2.divPosPart (Stage2.divFuncRaw u)) w = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_pn (Finsupp.mem_support_iff.mpr (by omega)))
      omega
  exact Finset.disjoint_left.mp hdisjK hw_u hw_R

/-- **Universal Companion-Matrix Determinant Evaluation on a Residual Line Divisor `R_L`**:
if `R_L = divHom 1 L - [Pbase]` (`0 ≤ R_L`, `degDiv R_L = 3`) has monic cubic `p` with
separable roots and affine linear parametrization `(xL, yL, quotOne)` covering `R_L` over
`AlgebraicClosure F`, then for ANY `m : ℕ` and `A, B : V m F` with nonzero companion-matrix
determinants `detA, detB`, `div(A/B)` is disjoint from `R_L` AND `evalDiv (uA / uB) R_L = detA / detB`! -/
theorem evalDiv_RLine_eq_det {F : Type} [Field F] [CharZero F] [Fact ((13 : F) ≠ 0)]
    {L : Stage2.V 1 F} (hL : L ≠ 0) {Pbase : Stage2.QfPoint F}
    (hR_nn : 0 ≤ Stage2.divHom 1 L hL - Finsupp.single (Stage2.ptPlace Pbase) (1 : ℤ))
    (p xL yL : Fin 3 → F)
    (hsep : (quotMulMat p (quotDeriv p)).det ≠ 0)
    (hQf : ∀ (K : Type) [Field K] (φ : F →+* K) (w : K), evalMonic (φ ∘ p) w = 0 →
      qfPoly (evalQuot (φ ∘ xL) w) (evalQuot (φ ∘ yL) w) 1 = 0)
    (hLv : ∀ (K : Type) [Field K] (φ : F →+* K) (w : K), evalMonic (φ ∘ p) w = 0 →
      Stage2.evalV 1 (Stage2.mapV 1 φ L) (evalQuot (φ ∘ xL) w) (evalQuot (φ ∘ yL) w) 1 = 0)
    (hcoord_inj : ∀ (K : Type) [Field K] (φ : F →+* K) (w1 w2 : K),
      evalQuot (φ ∘ xL) w1 = evalQuot (φ ∘ xL) w2 →
      evalQuot (φ ∘ yL) w1 = evalQuot (φ ∘ yL) w2 → w1 = w2)
    (hnot_base : ∀ (K : Type) [Field K] [CharZero K] [Fact ((13 : K) ≠ 0)] (φ : F →+* K) (w : K)
      (hw : evalMonic (φ ∘ p) w = 0),
      Stage2.mkAffPt (evalQuot (φ ∘ xL) w) (evalQuot (φ ∘ yL) w) (hQf K φ w hw) ≠
        Stage2.mapPt φ Pbase)
    {m : ℕ} (A B : Stage2.V m F)
    (hdetA : (quotMulMat p (evalVd_quot p A xL yL (quotOne : Fin 3 → F))).det ≠ 0)
    (hdetB : (quotMulMat p (evalVd_quot p B xL yL (quotOne : Fin 3 → F))).det ≠ 0) :
    let R_L := Stage2.divHom 1 L hL - Finsupp.single (Stage2.ptPlace Pbase) (1 : ℤ)
    let u := Stage2.toFuncFieldUnit m A (det_quotMulMat_evalVd_ne_zero_imp p xL yL A hdetA) /
             Stage2.toFuncFieldUnit m B (det_quotMulMat_evalVd_ne_zero_imp p xL yL B hdetB)
    Disjoint (Stage2.divFuncRaw u).support R_L.support ∧
    Stage2.evalDiv u R_L =
      (quotMulMat p (evalVd_quot p A xL yL (quotOne : Fin 3 → F))).det /
      (quotMulMat p (evalVd_quot p B xL yL (quotOne : Fin 3 → F))).det := by
  intro R_L u
  let K : Type := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  have : Fact ((13 : K) ≠ 0) := ⟨by norm_num⟩
  have hsepK : ∀ w : K, evalMonic (φ ∘ p) w = 0 → evalQuot (quotDeriv (φ ∘ p)) w ≠ 0 := by
    intro w hw h0
    have hdetK : (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).det ≠ 0 := by
      have hm : φ.mapMatrix (quotMulMat p (quotDeriv p)) = quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p)) := by
        change (quotMulMat p (quotDeriv p)).map φ = _
        rw [map_quotMulMat, show φ ∘ quotDeriv p = fun i => φ (quotDeriv p i) from rfl, map_quotDeriv]
      rw [← hm, ← RingHom.map_det]
      exact fun hz => hsep (φ.injective (hz.trans (map_zero φ).symm))
    have h1 := quotMul_quotAdj (φ ∘ p) (quotDeriv (φ ∘ p)) (quotOne : Fin 3 → K)
    have hev := congrArg (fun v => evalQuot v w) h1
    rw [evalQuot_quotMul (by omega) _ _ _ w hw, h0, zero_mul, evalQuot_smul, evalQuot_one (by omega),
      mul_one] at hev
    exact hdetK hev.symm
  obtain ⟨r, hr, hrinj⟩ := monic_cubic_three_distinct_roots (φ ∘ p) hsepK
  let Q : Fin 3 → Stage2.QfPoint K := fun i =>
    Stage2.mkAffPt (evalQuot (φ ∘ xL) (r i)) (evalQuot (φ ∘ yL) (r i)) (hQf K φ (r i) (hr i))
  have hQ_inj : Function.Injective Q := fun i j hij => by
    rcases Stage2.mkPt_eq_iff.mp hij with ⟨c, _, hx, hy, hz⟩
    have hc : c = 1 := by linear_combination -hz
    subst hc; rw [one_mul] at hx hy
    exact hrinj (hcoord_inj K φ (r i) (r j) hx hy)
  let RLK : Stage2.Div K := Stage2.mapDiv φ R_L
  have hRLK_nn : 0 ≤ RLK := mapDiv_nonneg φ hR_nn
  have hLK_ne : Stage2.mapV 1 φ L ≠ 0 := fun h0 =>
    hL (by ext t; exact φ.injective ((congrFun h0 t).trans (map_zero φ).symm))
  have hRLK_eq : RLK = Stage2.divHom 1 (Stage2.mapV 1 φ L) hLK_ne -
      Finsupp.single (Stage2.ptPlace (Stage2.mapPt φ Pbase)) (1 : ℤ) := by
    dsimp only [RLK, R_L]; rw [map_sub, Stage2.mapDiv_divHom, Stage2.mapDiv_ptPlace]
  have hQ_pos : ∀ i : Fin 3, 1 ≤ RLK (Stage2.ptPlace (Q i)) := fun i => by
    have hLpos : 0 < Stage2.divHom 1 (Stage2.mapV 1 φ L) hLK_ne (Stage2.ptPlace (Q i)) := by
      change 0 < Stage2.divHom 1 (Stage2.mapV 1 φ L) hLK_ne
        (Stage2.ptPlace (Stage2.mkPt _ _ 1 (Or.inr (Or.inr one_ne_zero)) _))
      rw [Stage2.divHom_ptPlace_pos_iff]; exact hLv K φ (r i) (hr i)
    have hne : Stage2.ptPlace (Q i) ≠ Stage2.ptPlace (Stage2.mapPt φ Pbase) :=
      fun h => hnot_base K φ (r i) (hr i) (Stage2.ptPlace_injective K h)
    rw [hRLK_eq, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; omega
  let sumQ : Stage2.Div K := ∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)
  have hsumQ_le : sumQ ≤ RLK := fun v => by
    have happ : (∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) v =
        ∑ i : Fin 3, (Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)) v := by simp [Fin.sum_univ_three]
    dsimp only [sumQ]; rw [happ]
    by_cases hv : ∃ i : Fin 3, Stage2.ptPlace (Q i) = v
    · rcases hv with ⟨i, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp; exact hQ_pos i
      · intro j _ hji; rw [Finsupp.single_eq_of_ne (fun h => hji (hQ_inj (Stage2.ptPlace_injective K h.symm)))]
      · intro h; exact absurd (Finset.mem_univ i) h
    · push Not at hv
      rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (hv i).symm]
      exact hRLK_nn v
  have hRLK_deg : Stage2.degDiv RLK = 3 := by
    dsimp only [RLK, R_L]
    rw [Stage2.degDiv_mapDiv, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
    norm_num
  have hsumQ_deg : Stage2.degDiv sumQ = 3 := by
    dsimp only [sumQ]; rw [map_sum]; simp [Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hRLK_sum : RLK = sumQ :=
    (Stage2.eq_of_le_of_degDiv_eq hsumQ_le (by rw [hsumQ_deg, hRLK_deg])).symm
  have hdet_eval : ∀ (E : Stage2.V m F),
      φ ((quotMulMat p (evalVd_quot p E xL yL (quotOne : Fin 3 → F))).det) =
        ∏ i : Fin 3, Stage2.evalV m (Stage2.mapV m φ E)
          (evalQuot (φ ∘ xL) (r i)) (evalQuot (φ ∘ yL) (r i)) 1 := fun E => by
    have hmap : φ ∘ evalVd_quot p E xL yL (quotOne : Fin 3 → F) =
        evalVd_quot (φ ∘ p) (Stage2.mapV m φ E) (φ ∘ xL) (φ ∘ yL) (quotOne : Fin 3 → K) := by
      have h1 := map_evalVd_quot φ p E xL yL (quotOne : Fin 3 → F)
      have hq1 : φ ∘ (quotOne : Fin 3 → F) = (quotOne : Fin 3 → K) := map_quotOne φ
      rw [hq1] at h1; exact h1
    have hmat : φ.mapMatrix (quotMulMat p (evalVd_quot p E xL yL (quotOne : Fin 3 → F))) =
        quotMulMat (φ ∘ p) (evalVd_quot (φ ∘ p) (Stage2.mapV m φ E) (φ ∘ xL) (φ ∘ yL) (quotOne : Fin 3 → K)) := by
      change (quotMulMat p (evalVd_quot p E xL yL (quotOne : Fin 3 → F))).map φ = _
      rw [map_quotMulMat, hmap]
    rw [RingHom.map_det, hmat, det_quotMulMat_eq_prod_evalQuot (by omega) _ _ r hr hrinj]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [evalQuot_evalVd_quot (by omega) _ _ _ _ _ (r i) (hr i), evalQuot_one (by omega)]
  have hA_nz : ∀ i : Fin 3, Stage2.evalV m (Stage2.mapV m φ A)
      (evalQuot (φ ∘ xL) (r i)) (evalQuot (φ ∘ yL) (r i)) 1 ≠ 0 := by
    intro i h0
    have hp0 : ∏ j : Fin 3, Stage2.evalV m (Stage2.mapV m φ A)
        (evalQuot (φ ∘ xL) (r j)) (evalQuot (φ ∘ yL) (r j)) 1 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [← hdet_eval A] at hp0; exact hdetA (φ.injective (hp0.trans (map_zero φ).symm))
  have hB_nz : ∀ i : Fin 3, Stage2.evalV m (Stage2.mapV m φ B)
      (evalQuot (φ ∘ xL) (r i)) (evalQuot (φ ∘ yL) (r i)) 1 ≠ 0 := by
    intro i h0
    have hp0 : ∏ j : Fin 3, Stage2.evalV m (Stage2.mapV m φ B)
        (evalQuot (φ ∘ xL) (r j)) (evalQuot (φ ∘ yL) (r j)) 1 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [← hdet_eval B] at hp0; exact hdetB (φ.injective (hp0.trans (map_zero φ).symm))
  have hAK : Stage2.mapV m φ A ≠ 0 := fun h0 => hA_nz 0 (by rw [h0, Stage2.evalV_zero])
  have hBK : Stage2.mapV m φ B ≠ 0 := fun h0 => hB_nz 0 (by rw [h0, Stage2.evalV_zero])
  have hmap_u : mapFuncFieldUnit φ u =
      Stage2.toFuncFieldUnit m (Stage2.mapV m φ A) hAK /
      Stage2.toFuncFieldUnit m (Stage2.mapV m φ B) hBK := by
    ext
    simp only [mapFuncFieldUnit, u, Units.coe_map, Units.val_div_eq_div_val,
      Units.val_mk0, Stage2.toFuncFieldUnit]
    change mapFuncField φ (Stage2.toFuncField m A / Stage2.toFuncField m B) = _
    rw [map_div₀, mapFuncField_toFuncField, mapFuncField_toFuncField]
  have hordK : ∀ i : Fin 3, Stage2.ordAt (Stage2.ptPlace (Q i)) (mapFuncFieldUnit φ u) = 0 := fun i => by
    rw [hmap_u, Stage2.ordAt_div]
    have hord_of_nz : ∀ (E : Stage2.V m K) (hE : E ≠ 0),
        Stage2.evalV m E (evalQuot (φ ∘ xL) (r i)) (evalQuot (φ ∘ yL) (r i)) 1 ≠ 0 →
        Stage2.ordAt (Stage2.ptPlace (Q i)) (Stage2.toFuncFieldUnit m E hE) = 0 := fun E hE hnz => by
      have h0 : Stage2.divHom m E hE (Stage2.ptPlace (Q i)) = 0 := by
        by_contra hne
        have hpos : 0 < Stage2.divHom m E hE
            (Stage2.ptPlace (Stage2.mkPt (evalQuot (φ ∘ xL) (r i)) (evalQuot (φ ∘ yL) (r i)) 1
              (Or.inr (Or.inr one_ne_zero)) (hQf K φ (r i) (hr i)))) :=
          lt_of_le_of_ne (Stage2.divHom_nonneg m E hE _) (Ne.symm hne)
        rw [Stage2.divHom_ptPlace_pos_iff] at hpos
        exact hnz hpos
      have hH0 : Stage2.H_Z K (Stage2.ptPlace (Q i)) = 0 := by rw [Stage2.ptPlace_mkAffPt, Stage2.H_Z_apply_fin]
      simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply,
        hH0, smul_zero, add_zero] at h0; exact h0
    rw [hord_of_nz _ hAK (hA_nz i), hord_of_nz _ hBK (hB_nz i), sub_self]
  have hdisjK : Disjoint (Stage2.divFuncRaw (mapFuncFieldUnit φ u)).support RLK.support := by
    rw [hRLK_sum, Finset.disjoint_left]; intro v hv1 hv2
    have hvQ : ∃ i : Fin 3, v = Stage2.ptPlace (Q i) := by
      by_contra hnot; push Not at hnot
      rw [Finsupp.mem_support_iff] at hv2; apply hv2
      simp only [sumQ, Fin.sum_univ_three, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (hnot 0), Finsupp.single_eq_of_ne (hnot 1),
        Finsupp.single_eq_of_ne (hnot 2), add_zero]
    rcases hvQ with ⟨i, rfl⟩
    rw [Finsupp.mem_support_iff, Stage2.divFuncRaw_apply] at hv1; exact hv1 (hordK i)
  have hdisjF : Disjoint (Stage2.divFuncRaw u).support R_L.support :=
    disjoint_of_mapDiv_disjoint φ u hR_nn hdisjK
  refine ⟨hdisjF, φ.injective ?_⟩
  rw [← evalDiv_mapDiv φ u hdisjF, map_div₀, hdet_eval A, hdet_eval B]
  change Stage2.evalDiv (mapFuncFieldUnit φ u) RLK = _
  rw [hRLK_sum]
  have hsum_eval : Stage2.evalDiv (mapFuncFieldUnit φ u) sumQ =
      ∏ i : Fin 3, Stage2.normRes (Stage2.ptPlace (Q i)) (mapFuncFieldUnit φ u).val := by
    have hsp : sumQ = Finsupp.single (Stage2.ptPlace (Q 0)) 1 +
        (Finsupp.single (Stage2.ptPlace (Q 1)) 1 + Finsupp.single (Stage2.ptPlace (Q 2)) 1) := by
      dsimp only [sumQ]; rw [Fin.sum_univ_three]; abel
    have ho : ∀ i : Fin 3, ∀ v ∈ (Finsupp.single (Stage2.ptPlace (Q i)) (1 : ℤ)).support,
        Stage2.ordAt v (mapFuncFieldUnit φ u) = 0 := fun i v hv => by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hordK i
    have ho12 : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (Q 1)) (1 : ℤ) +
        Finsupp.single (Stage2.ptPlace (Q 2)) 1).support,
        Stage2.ordAt v (mapFuncFieldUnit φ u) = 0 := fun v hv => by
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
      · exact ho 1 v h1
      · exact ho 2 v h2
    rw [hsp, Stage2.evalDiv_add _ (ho 0) ho12, Stage2.evalDiv_add _ (ho 1) (ho 2),
      Stage2.evalDiv_single, Stage2.evalDiv_single, Stage2.evalDiv_single,
      zpow_one, zpow_one, zpow_one, Fin.prod_univ_three]
    ring
  rw [hsum_eval, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hmap_u]
  change Stage2.normRes (Stage2.ptPlace (Q i))
    (Stage2.toFuncField m (Stage2.mapV m φ A) / Stage2.toFuncField m (Stage2.mapV m φ B)) = _
  exact Stage2.normRes_ptPlace_divHomRatio (Stage2.mapV m φ A) (Stage2.mapV m φ B)
    (Or.inr (Or.inr one_ne_zero)) (hQf K φ (r i) (hr i)) (hB_nz i)

/-! ## Section 3: Universal Simple-Multiplicity Lemmas & The 4 Golden Basis Lines `L0, M1, M2, M4` -/

lemma w2Z_coeff_one : PowerSeries.coeff 1 Stage2.w2Z = 1 := by
  have h := congrArg (PowerSeries.coeff 1) Stage2.w2Z_eq
  have h0 := Stage2.w2Z_coeff_zero
  have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ) = 0 := by simp
  have hX1 : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℤ) = 1 := by simp
  have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by rw [sq, coeff0_mul_ps, hX0, mul_zero]
  have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by rw [sq, coeff1_mul_ps, hX0]; ring
  have hX3_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ) ^ 3) = 0 := by rw [pow_succ, coeff0_mul_ps, hX2_0, zero_mul]
  have hX3_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ 3) = 0 := by rw [pow_succ, coeff1_mul_ps, hX2_0, hX2_1, hX0]; ring
  have hX4_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ 4) = 0 := by rw [pow_succ, coeff1_mul_ps, hX3_0, hX3_1, hX0]; ring
  have hw10 : PowerSeries.coeff 0 (1 + Stage2.w2Z) = 1 := by rw [map_add, PowerSeries.coeff_one, h0]; simp
  have hw11 : PowerSeries.coeff 1 (1 + Stage2.w2Z) = PowerSeries.coeff 1 Stage2.w2Z := by rw [map_add, PowerSeries.coeff_one]; simp
  have hw20 : PowerSeries.coeff 0 ((1 + Stage2.w2Z) ^ 2) = 1 := by rw [sq, coeff0_mul_ps, hw10, mul_one]
  have hw21 : PowerSeries.coeff 1 ((1 + Stage2.w2Z) ^ 2) = 2 * PowerSeries.coeff 1 Stage2.w2Z := by
    rw [sq, coeff1_mul_ps, hw10, hw11]; ring
  have hw30 : PowerSeries.coeff 0 ((1 + Stage2.w2Z) ^ 3) = 1 := by rw [pow_succ, coeff0_mul_ps, hw20, hw10, mul_one]
  have h2 : ∀ f : PowerSeries ℤ, PowerSeries.coeff 1 (2 * f) = 2 * PowerSeries.coeff 1 f := fun f => by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  have h3 : ∀ f : PowerSeries ℤ, PowerSeries.coeff 1 (3 * f) = 3 * PowerSeries.coeff 1 f := fun f => by
    rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
  have h30 : ∀ f : PowerSeries ℤ, PowerSeries.coeff 0 (3 * f) = 3 * PowerSeries.coeff 0 f := fun f => by
    rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
  have h20 : ∀ f : PowerSeries ℤ, PowerSeries.coeff 0 (2 * f) = 2 * PowerSeries.coeff 0 f := fun f => by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  simp only [map_add, map_sub, map_zero, coeff1_mul_ps, hX0, hX1, hX2_0, hX2_1, hX3_0, hX3_1,
    hX4_1, hw10, hw11, hw20, hw21, hw30, h2, h3, h20, h30, PowerSeries.coeff_one] at h
  norm_num at h; linear_combination -h

/-- Exact `infEmb` formula for any linear form `linFormV1 a b c` at `p : InfPlace`. -/
lemma infEmb_linFormV1 {F : Type*} [Field F] (a b c : F) (p : Stage2.InfPlace) :
    Stage2.infEmb F p (Stage2.toFuncField 1 (Stage2.linFormV1 a b c)) =
      HahnSeries.C a * Stage2.infAlpha F p + HahnSeries.C b * Stage2.laurentTInv F + HahnSeries.C c := by
  have heq : Stage2.toFuncField 1 (Stage2.linFormV1 a b c) =
      algebraMap F (Stage2.QfFuncField F) a * Stage2.affToFuncField F (Stage2.affX F) +
      algebraMap F (Stage2.QfFuncField F) b * Stage2.affToFuncField F (Stage2.affY F) +
      algebraMap F (Stage2.QfFuncField F) c := by
    rw [Stage2.toFuncField_eq_evalV]
    have hmap : Stage2.mapV 1 (algebraMap F (Stage2.QfFuncField F)) (Stage2.linFormV1 a b c) =
        Stage2.linFormV1 (algebraMap F (Stage2.QfFuncField F) a)
          (algebraMap F (Stage2.QfFuncField F) b) (algebraMap F (Stage2.QfFuncField F) c) := by
      simp [Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV]
    rw [hmap, Stage2.evalV_linFormV1 _ _ _ _ _ _ (Stage2.qfPoly_affXK_affYK F)]
    change _ = algebraMap F (Stage2.QfFuncField F) a * Stage2.affXK F +
      algebraMap F (Stage2.QfFuncField F) b * Stage2.affYK F + algebraMap F (Stage2.QfFuncField F) c
    ring
  rw [heq, map_add, map_add, map_mul, map_mul,
    Stage2.infEmb_algebraMap_F, Stage2.infEmb_algebraMap_F, Stage2.infEmb_algebraMap_F]
  change HahnSeries.C a * Stage2.infEmb F p (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) (Stage2.affX F)) +
    HahnSeries.C b * Stage2.infEmb F p (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) (Stage2.affY F)) +
    HahnSeries.C c = _
  rw [Stage2.infEmb_affX, Stage2.infEmb_affY]

lemma infEmb_lin_P0_order {F : Type*} [Field F] (b c : F) (hb : b ≠ 0) :
    let s := Stage2.infEmb F .P0 (Stage2.toFuncField 1 (Stage2.linFormV1 0 b c))
    s.order = -1 ∧ s.coeff (-1) = b := by
  intro s
  have hs : s = HahnSeries.single (-1 : ℤ) b + HahnSeries.single (0 : ℤ) c := by
    dsimp only [s]; rw [infEmb_linFormV1, map_zero, zero_mul, zero_add]
    simp [Stage2.laurentTInv, HahnSeries.C_apply, HahnSeries.single_mul_single]
  have hc : s.coeff (-1) = b := by rw [hs]; simp
  refine ⟨Stage2.laurent_order_eq (by rw [hc]; exact hb) fun j hj => ?_, hc⟩
  rw [hs, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (ne_of_lt hj),
    HahnSeries.coeff_single_of_ne (by omega), add_zero]

lemma infEmb_lin_P1_order {F : Type*} [Field F] (a c : F) (hc : c ≠ 0) :
    let s := Stage2.infEmb F .P1 (Stage2.toFuncField 1 (Stage2.linFormV1 a 0 c))
    s.order = 0 ∧ s.coeff 0 = c := by
  intro s
  have hs : s = HahnSeries.C a * Stage2.psIntToLaurent F Stage2.w1Z + HahnSeries.C c := by
    dsimp only [s]; rw [infEmb_linFormV1, map_zero, zero_mul, add_zero, Stage2.infAlpha]
  have hw0 : (Stage2.psIntToLaurent F Stage2.w1Z).coeff 0 = 0 := by
    have h := Stage2.psIntToLaurent_coeff_ofNat F Stage2.w1Z 0
    rw [Nat.cast_zero, Stage2.w1Z_coeff_zero, Int.cast_zero] at h; exact h
  have hc0 : s.coeff 0 = c := by
    rw [hs, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, hw0, mul_zero, zero_add]
    simp [HahnSeries.C_apply]
  refine ⟨Stage2.laurent_order_eq (by rw [hc0]; exact hc) fun j hj => ?_, hc0⟩
  rw [hs, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
    Stage2.psIntToLaurent_coeff_neg F Stage2.w1Z hj, mul_zero, zero_add,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hj)]

lemma infEmb_lin_P2_order {F : Type*} [Field F] (a c : F) (hac : a + c ≠ 0) :
    let s := Stage2.infEmb F .P2 (Stage2.toFuncField 1 (Stage2.linFormV1 a (-a) c))
    s.order = 0 ∧ s.coeff 0 = a + c := by
  intro s
  have hs : s = HahnSeries.C a * (Stage2.laurentTInv F * Stage2.psIntToLaurent F Stage2.w2Z) + HahnSeries.C c := by
    dsimp only [s]; rw [infEmb_linFormV1, Stage2.infAlpha, map_neg]; ring
  have hw0 : (Stage2.psIntToLaurent F Stage2.w2Z).coeff 0 = 0 := by
    have h := Stage2.psIntToLaurent_coeff_ofNat F Stage2.w2Z 0
    rw [Nat.cast_zero, Stage2.w2Z_coeff_zero, Int.cast_zero] at h; exact h
  have hw1 : (Stage2.psIntToLaurent F Stage2.w2Z).coeff 1 = 1 := by
    have h := Stage2.psIntToLaurent_coeff_ofNat F Stage2.w2Z 1
    rw [Nat.cast_one, w2Z_coeff_one, Int.cast_one] at h; exact h
  have htw : ∀ j : ℤ, (Stage2.laurentTInv F * Stage2.psIntToLaurent F Stage2.w2Z).coeff j =
      (Stage2.psIntToLaurent F Stage2.w2Z).coeff (j + 1) := fun j => by
    rw [Stage2.laurentTInv, HahnSeries.coeff_single_mul, one_mul]; congr 1
  have hc0 : s.coeff 0 = a + c := by
    rw [hs, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
      htw 0, zero_add, hw1, mul_one, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  refine ⟨Stage2.laurent_order_eq (by rw [hc0]; exact hac) fun j hj => ?_, hc0⟩
  rw [hs, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, htw j]
  have hwj : (Stage2.psIntToLaurent F Stage2.w2Z).coeff (j + 1) = 0 := by
    by_cases h1 : j + 1 < 0
    · exact Stage2.psIntToLaurent_coeff_neg F Stage2.w2Z h1
    · have hj1 : j + 1 = 0 := by omega
      rw [hj1]; exact hw0
  rw [hwj, mul_zero, zero_add, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hj)]

lemma divHom_lin_at_P0_eq_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (b c : F) (hb : b ≠ 0)
    (hne : Stage2.linFormV1 0 b c ≠ 0) :
    Stage2.divHom 1 (Stage2.linFormV1 0 b c) hne (Stage2.ptPlace (Stage2.P0_pt F)) = 1 := by
  rw [Stage2.ptPlace_P0]
  simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply,
    one_smul, Stage2.H_Z_apply_P0]
  change (Stage2.infEmb F .P0 (Stage2.toFuncField 1 (Stage2.linFormV1 0 b c))).order + 2 = 1
  rw [(infEmb_lin_P0_order b c hb).1]; norm_num

lemma divHom_lin_at_P1_eq_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (a c : F) (hc : c ≠ 0)
    (hne : Stage2.linFormV1 a 0 c ≠ 0) :
    Stage2.divHom 1 (Stage2.linFormV1 a 0 c) hne (Stage2.ptPlace (Stage2.P1_pt F)) = 1 := by
  rw [Stage2.ptPlace_P1]
  simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply,
    one_smul, Stage2.H_Z_apply_P1]
  change (Stage2.infEmb F .P1 (Stage2.toFuncField 1 (Stage2.linFormV1 a 0 c))).order + 1 = 1
  rw [(infEmb_lin_P1_order a c hc).1]; norm_num

lemma divHom_lin_at_P2_eq_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (a c : F) (hac : a + c ≠ 0)
    (hne : Stage2.linFormV1 a (-a) c ≠ 0) :
    Stage2.divHom 1 (Stage2.linFormV1 a (-a) c) hne (Stage2.ptPlace (Stage2.P2_pt F)) = 1 := by
  rw [Stage2.ptPlace_P2]
  simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply,
    one_smul, Stage2.H_Z_apply_P2]
  change (Stage2.infEmb F .P2 (Stage2.toFuncField 1 (Stage2.linFormV1 a (-a) c))).order + 1 = 1
  rw [(infEmb_lin_P2_order a c hac).1]; norm_num

/-- At `P4 = (1, 1, 1)` over ANY field `F` with `[Fact ((13 : F) ≠ 0)]`, the maximal ideal
`w4 = affPtSpectrum 1 1` is generated by `affX - 1` and `affY - 1`, and satisfies
`2 * (affY - 1) - (affX - 1) ∈ w4^2`. -/
lemma w4_ideal_span_and_tan {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    let hQ4 : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
    let w4 := Stage2.affPtSpectrum (1 : F) 1 hQ4
    let u := Stage2.affX F - 1
    let v := Stage2.affY F - 1
    w4.asIdeal = Ideal.span ({u, v} : Set (Stage2.QfAffRing F)) ∧
    2 * v - u ∈ w4.asIdeal ^ 2 := by
  intro hQ4 w4 u v
  have hu : u ∈ w4.asIdeal := by
    change Stage2.evAffPt 1 1 hQ4 (Stage2.affX F - 1) = 0
    rw [map_sub, Stage2.evAffPt_affX, map_one, sub_self]
  have hv : v ∈ w4.asIdeal := by
    change Stage2.evAffPt 1 1 hQ4 (Stage2.affY F - 1) = 0
    rw [map_sub, Stage2.evAffPt_affY, map_one, sub_self]
  have hspan : w4.asIdeal = Ideal.span ({u, v} : Set (Stage2.QfAffRing F)) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (by intro x hx; rcases hx with rfl | rfl <;> assumption))
    intro r hr
    have hev0 : Stage2.evAffPt (1 : F) 1 hQ4 r = 0 := hr
    let pbA := AdjoinRoot.powerBasis' (Stage2.qfPolyY_monic F)
    have hdim : pbA.dim = 3 := by simp [pbA, Stage2.qfPolyY_natDegree]
    let p0 : Polynomial F := pbA.basis.repr r ⟨0, by omega⟩
    let p1 : Polynomial F := pbA.basis.repr r ⟨1, by omega⟩
    let p2 : Polynomial F := pbA.basis.repr r ⟨2, by omega⟩
    have hr_eq : r = AdjoinRoot.of (Stage2.qfPolyY F) p0 +
        AdjoinRoot.of (Stage2.qfPolyY F) p1 * Stage2.affX F +
        AdjoinRoot.of (Stage2.qfPolyY F) p2 * (Stage2.affX F) ^ 2 := by
      have hsum := (pbA.basis.sum_repr r).symm
      have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr r i • pbA.basis i) =
          ∑ i : Fin 3, pbA.basis.repr r ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hdim) (fun _ => by simp) (fun _ _ => rfl)
      rw [h3, Fin.sum_univ_three] at hsum
      have hgen : pbA.gen = Stage2.affX F := AdjoinRoot.powerBasis'_gen (Stage2.qfPolyY_monic F)
      simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
    have hmem_u : u ∈ Ideal.span ({u, v} : Set (Stage2.QfAffRing F)) := Ideal.subset_span (by simp)
    have hmem_v : v ∈ Ideal.span ({u, v} : Set (Stage2.QfAffRing F)) := Ideal.subset_span (by simp)
    have hpoly_sub : ∀ p : Polynomial F,
        AdjoinRoot.of (Stage2.qfPolyY F) p - algebraMap F (Stage2.QfAffRing F) (p.eval 1) ∈
          Ideal.span ({u, v} : Set (Stage2.QfAffRing F)) := fun p => by
      have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C (1 : F))
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
      have hmap := congrArg (AdjoinRoot.of (Stage2.qfPolyY F)) hdiv
      rw [map_add, map_mul, map_sub] at hmap
      have heq : AdjoinRoot.of (Stage2.qfPolyY F) p - algebraMap F (Stage2.QfAffRing F) (p.eval 1) =
          v * AdjoinRoot.of (Stage2.qfPolyY F) (p /ₘ (Polynomial.X - Polynomial.C 1)) := by
        change AdjoinRoot.of (Stage2.qfPolyY F) p - AdjoinRoot.of (Stage2.qfPolyY F) (Polynomial.C (p.eval 1)) =
          (AdjoinRoot.of (Stage2.qfPolyY F) Polynomial.X - AdjoinRoot.of (Stage2.qfPolyY F) (Polynomial.C 1)) * _
        linear_combination -hmap
      rw [heq]; exact Ideal.mul_mem_right _ _ hmem_v
    have hev_p : ∀ p : Polynomial F,
        Stage2.evAffPt (1 : F) 1 hQ4 (AdjoinRoot.of (Stage2.qfPolyY F) p) = p.eval 1 := fun p => by
      induction p using Polynomial.induction_on' with
      | add q1 q2 ih1 ih2 => simp [map_add, ih1, ih2]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        change Stage2.evAffPt 1 1 hQ4 (algebraMap F (Stage2.QfAffRing F) c) *
            Stage2.evAffPt 1 1 hQ4 (Stage2.affY F) ^ n = c * 1 ^ n
        rw [AlgHom.commutes, Stage2.evAffPt_affY]; rfl
    have hev_r : p0.eval 1 + p1.eval 1 + p2.eval 1 = 0 := by
      rw [hr_eq, map_add, map_add, map_mul, map_mul, map_pow, hev_p, hev_p, hev_p, Stage2.evAffPt_affX] at hev0
      simpa using hev0
    have hdecomp : r =
        (AdjoinRoot.of (Stage2.qfPolyY F) p0 - algebraMap F (Stage2.QfAffRing F) (p0.eval 1)) +
        (AdjoinRoot.of (Stage2.qfPolyY F) p1 - algebraMap F (Stage2.QfAffRing F) (p1.eval 1)) * Stage2.affX F +
        algebraMap F (Stage2.QfAffRing F) (p1.eval 1) * u +
        (AdjoinRoot.of (Stage2.qfPolyY F) p2 - algebraMap F (Stage2.QfAffRing F) (p2.eval 1)) * (Stage2.affX F) ^ 2 +
        algebraMap F (Stage2.QfAffRing F) (p2.eval 1) * (Stage2.affX F + 1) * u := by
      have hz : algebraMap F (Stage2.QfAffRing F) (p0.eval 1 + p1.eval 1 + p2.eval 1) = 0 := by
        rw [hev_r, map_zero]
      simp only [map_add] at hz; rw [hr_eq]; dsimp only [u]; linear_combination hz
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (hpoly_sub p0) (Ideal.mul_mem_right _ _ (hpoly_sub p1)))
      (Ideal.mul_mem_left _ _ hmem_u))
      (Ideal.mul_mem_right _ _ (hpoly_sub p2)))
      (Ideal.mul_mem_left _ _ hmem_u)
  refine ⟨hspan, ?_⟩
  have hQ := Stage2.qfPoly_affX_affY F
  have hid : 2 * v - u =
      -(u ^ 3 - u ^ 2 * v ^ 2 - 2 * u ^ 2 * v - u ^ 2 + u * v ^ 3 + u * v ^ 2 + u * v + v ^ 3 + 3 * v ^ 2) := by
    unfold qfPoly at hQ; dsimp only [u, v]; linear_combination hQ
  rw [hid]
  have hsq_mem : ∀ a b : Stage2.QfAffRing F, a ∈ w4.asIdeal → b ∈ w4.asIdeal → a * b ∈ w4.asIdeal ^ 2 :=
    fun a b ha hb => by rw [sq]; exact Ideal.mul_mem_mul ha hb
  have hu2 : u ^ 2 ∈ w4.asIdeal ^ 2 := by rw [show u ^ 2 = u * u from sq u]; exact hsq_mem u u hu hu
  have hv2 : v ^ 2 ∈ w4.asIdeal ^ 2 := by rw [show v ^ 2 = v * v from sq v]; exact hsq_mem v v hv hv
  have huv : u * v ∈ w4.asIdeal ^ 2 := hsq_mem u v hu hv
  have hu3 : u ^ 3 ∈ w4.asIdeal ^ 2 := by rw [show u ^ 3 = u ^ 2 * u by ring]; exact Ideal.mul_mem_right _ _ hu2
  have hv3 : v ^ 3 ∈ w4.asIdeal ^ 2 := by rw [show v ^ 3 = v ^ 2 * v by ring]; exact Ideal.mul_mem_right _ _ hv2
  have h_sub1 : u ^ 3 - u ^ 2 * v ^ 2 ∈ w4.asIdeal ^ 2 :=
    Ideal.sub_mem _ hu3 (Ideal.mul_mem_right _ _ hu2)
  have h_sub2 : u ^ 3 - u ^ 2 * v ^ 2 - 2 * u ^ 2 * v ∈ w4.asIdeal ^ 2 :=
    Ideal.sub_mem _ h_sub1 (by rw [mul_assoc, mul_comm (u ^ 2)]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hu2))
  have h_sub3 : u ^ 3 - u ^ 2 * v ^ 2 - 2 * u ^ 2 * v - u ^ 2 ∈ w4.asIdeal ^ 2 :=
    Ideal.sub_mem _ h_sub2 hu2
  exact (w4.asIdeal ^ 2).neg_mem
    (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h_sub3
      (Ideal.mul_mem_left _ _ hv3)) (Ideal.mul_mem_left _ _ hv2)) huv) hv3) (Ideal.mul_mem_left _ _ hv2))

lemma divHom_lin_at_P4_eq_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (a b : F)
    (hab : 2 * a + b ≠ 0) (hne : Stage2.linFormV1 a b (-(a + b)) ≠ 0) :
    Stage2.divHom 1 (Stage2.linFormV1 a b (-(a + b))) hne (Stage2.ptPlace (Stage2.P4_pt F)) = 1 := by
  have hQ4 : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
  let w4 := Stage2.affPtSpectrum (1 : F) 1 hQ4
  have hP4 : Stage2.ptPlace (Stage2.P4_pt F) = Stage2.Place.fin w4 := Stage2.ptPlace_mkAffPt (1 : F) 1 hQ4
  rw [hP4]
  simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply,
    Stage2.H_Z_apply_fin, smul_zero, add_zero]
  set f := Stage2.toAffFunc 1 (Stage2.linFormV1 a b (-(a + b)))
  have hf_ne : f ≠ 0 := fun h0 => hne (Stage2.toAffFunc_injective 1 (h0.trans (map_zero _).symm))
  have hord : Stage2.ordAt (Stage2.Place.fin w4) (Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a b (-(a + b))) hne) =
      (multiplicity w4.asIdeal (Ideal.span ({f} : Set (Stage2.QfAffRing F))) : ℤ) := by
    have hu : Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 a b (-(a + b))) hne =
        Units.mk0 (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) f)
          (fun h0 => hf_ne (Stage2.affToFuncField_injective F (h0.trans (map_zero _).symm))) := by ext; rfl
    rw [hu]; exact Stage2.ordAt_fin_algebraMap w4 hf_ne
  rw [hord]; norm_cast
  have hf_eq : f = algebraMap F (Stage2.QfAffRing F) a * (Stage2.affX F - 1) +
      algebraMap F (Stage2.QfAffRing F) b * (Stage2.affY F - 1) := by
    dsimp only [f]
    have h := Stage2.toFuncField_eq_evalV (Stage2.linFormV1 a b (-(a + b)))
    apply Stage2.affToFuncField_injective F
    change Stage2.toFuncField 1 (Stage2.linFormV1 a b (-(a + b))) = _
    rw [h]
    have hmap : Stage2.mapV 1 (algebraMap F (Stage2.QfFuncField F)) (Stage2.linFormV1 a b (-(a + b))) =
        Stage2.linFormV1 (algebraMap F (Stage2.QfFuncField F) a)
          (algebraMap F (Stage2.QfFuncField F) b) (algebraMap F (Stage2.QfFuncField F) (-(a + b))) := by
      simp [Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV]
    rw [hmap, Stage2.evalV_linFormV1 _ _ _ _ _ _ (Stage2.qfPoly_affXK_affYK F)]
    simp only [map_add, map_sub, map_mul, map_neg, map_one]
    have hcomp : ∀ c : F, Stage2.affToFuncField F (algebraMap F (Stage2.QfAffRing F) c) =
        algebraMap F (Stage2.QfFuncField F) c := fun c =>
      (IsScalarTower.algebraMap_apply F (Stage2.QfAffRing F) (Stage2.QfFuncField F) c).symm
    rw [hcomp a, hcomp b]
    change _ = algebraMap F (Stage2.QfFuncField F) a * (Stage2.affXK F - 1) +
      algebraMap F (Stage2.QfFuncField F) b * (Stage2.affYK F - 1)
    ring
  rcases w4_ideal_span_and_tan (F := F) with ⟨hspan, htan⟩
  have hf_mem : f ∈ w4.asIdeal := by
    change Stage2.evAffPt 1 1 hQ4 f = 0
    rw [hf_eq, map_add, map_mul, map_mul, map_sub, map_sub, Stage2.evAffPt_affX, Stage2.evAffPt_affY, map_one]; ring
  have hf_not2 : f ∉ w4.asIdeal ^ 2 := by
    intro hf2
    have hcomb : algebraMap F (Stage2.QfAffRing F) (2 * a + b) * (Stage2.affY F - 1) =
        f + algebraMap F (Stage2.QfAffRing F) a * (2 * (Stage2.affY F - 1) - (Stage2.affX F - 1)) := by
      rw [hf_eq, map_add, map_mul, map_ofNat]; ring
    have hv_mem2 : Stage2.affY F - 1 ∈ w4.asIdeal ^ 2 := by
      have h1 : algebraMap F (Stage2.QfAffRing F) (2 * a + b) * (Stage2.affY F - 1) ∈ w4.asIdeal ^ 2 := by
        rw [hcomb]; exact Ideal.add_mem _ hf2 (Ideal.mul_mem_left _ _ htan)
      have h2 := Ideal.mul_mem_left _ (algebraMap F (Stage2.QfAffRing F) (2 * a + b)⁻¹) h1
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hab, map_one, one_mul] at h2; exact h2
    have hu_mem2 : Stage2.affX F - 1 ∈ w4.asIdeal ^ 2 := by
      have heq : Stage2.affX F - 1 = 2 * (Stage2.affY F - 1) - (2 * (Stage2.affY F - 1) - (Stage2.affX F - 1)) := by ring
      rw [heq]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hv_mem2) htan
    have hle : w4.asIdeal ≤ w4.asIdeal ^ 2 := by
      rw [hspan]; refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hspan ▸ hu_mem2
      · exact hspan ▸ hv_mem2
    rcases Ideal.dvd_iff_le.mpr hle with ⟨I, hI⟩
    have hw4_ne0 : (w4.asIdeal : Ideal (Stage2.QfAffRing F)) ≠ 0 := by
      rw [Ideal.zero_eq_bot]; exact w4.ne_bot
    have h1 : w4.asIdeal * 1 = w4.asIdeal * (w4.asIdeal * I) := by
      rw [mul_one, ← mul_assoc, ← sq]; exact hI
    have hu_w4 : IsUnit w4.asIdeal := isUnit_iff_exists_inv.mpr ⟨I, (mul_left_cancel₀ hw4_ne0 h1).symm⟩
    exact (Ideal.prime_of_isPrime w4.ne_bot w4.isPrime).not_isUnit hu_w4
  have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w4.ne_bot w4.isPrime)
    (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hf_ne)
  have hge1 : 1 ≤ multiplicity w4.asIdeal (Ideal.span ({f} : Set (Stage2.QfAffRing F))) :=
    hfm.le_multiplicity_of_pow_dvd (by rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hf_mem)
  have hlt2 : ¬ (2 ≤ multiplicity w4.asIdeal (Ideal.span ({f} : Set (Stage2.QfAffRing F)))) := fun h2 => by
    have hd := hfm.pow_dvd_iff_le_multiplicity.mpr h2
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd; exact hf_not2 hd
  omega

/-- The 4 golden lines over `ℤ`: `L0 = Y + 3Z`, `M1 = X - 3Z`, `M2 = X - Y + Z`, `M4 = X + Y - 2Z`. -/
def goldLineZ : Fin 4 → Stage2.V 1 ℤ
  | 0 => Stage2.linFormV1 0 1 3
  | 1 => Stage2.linFormV1 1 0 (-3)
  | 2 => Stage2.linFormV1 1 (-1) 1
  | 3 => Stage2.linFormV1 1 1 (-2)

def goldLine {R : Type*} [CommRing R] (l : Fin 4) : Stage2.V 1 R :=
  Stage2.mapV 1 (Int.castRingHom R) (goldLineZ l)

lemma goldLine_eq {R : Type*} [CommRing R] (l : Fin 4) :
    goldLine (R := R) l =
      match l with
      | 0 => Stage2.linFormV1 0 1 3
      | 1 => Stage2.linFormV1 1 0 (-3)
      | 2 => Stage2.linFormV1 1 (-1) 1
      | 3 => Stage2.linFormV1 1 1 (-2) := by
  fin_cases l <;>
    (ext t; simp [goldLine, goldLineZ, Stage2.mapV, Stage2.linFormV1, Stage2.monToV])

lemma goldLine_ne_zero {F : Type*} [Field F] (l : Fin 4) : goldLine (R := F) l ≠ 0 := by
  intro h0
  match l with
  | 0 =>
    have h := Stage2.evalV_linFormV1 (0 : F) 1 3 0 1 0 (by unfold qfPoly; ring)
    have he : goldLine (R := F) 0 = Stage2.linFormV1 0 1 3 := goldLine_eq 0
    rw [← he, h0, Stage2.evalV_zero] at h; simp at h
  | 1 =>
    have h := Stage2.evalV_linFormV1 (1 : F) 0 (-3) 1 0 0 (by unfold qfPoly; ring)
    have he : goldLine (R := F) 1 = Stage2.linFormV1 1 0 (-3) := goldLine_eq 1
    rw [← he, h0, Stage2.evalV_zero] at h; simp at h
  | 2 =>
    have h := Stage2.evalV_linFormV1 (1 : F) (-1) 1 1 0 0 (by unfold qfPoly; ring)
    have he : goldLine (R := F) 2 = Stage2.linFormV1 1 (-1) 1 := goldLine_eq 2
    rw [← he, h0, Stage2.evalV_zero] at h; simp at h
  | 3 =>
    have h := Stage2.evalV_linFormV1 (1 : F) 1 (-2) 1 0 0 (by unfold qfPoly; ring)
    have he : goldLine (R := F) 3 = Stage2.linFormV1 1 1 (-2) := goldLine_eq 3
    rw [← he, h0, Stage2.evalV_zero] at h; simp at h

/-- Base point `P0, P1, P2, P4` of each golden line `l : Fin 4`. -/
noncomputable def goldBasePt (F : Type*) [Field F] : Fin 4 → Stage2.QfPoint F
  | 0 => Stage2.P0_pt F
  | 1 => Stage2.P1_pt F
  | 2 => Stage2.P2_pt F
  | 3 => Stage2.P4_pt F

/-- Degree-3 residual divisor `R_l = divHom 1 (goldLine l) - [goldBasePt l]` over any field `F`. -/
noncomputable def RLineF (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] (l : Fin 4) : Stage2.Div F :=
  Stage2.divHom 1 (goldLine l) (goldLine_ne_zero l) - Finsupp.single (Stage2.ptPlace (goldBasePt F l)) 1

lemma RLineF_nonneg {F : Type*} [Field F] [CharZero F] [Fact ((13 : F) ≠ 0)] (l : Fin 4) :
    0 ≤ RLineF F l := by
  intro v
  dsimp only [RLineF, Finsupp.sub_apply, Finsupp.zero_apply]
  by_cases hv : v = Stage2.ptPlace (goldBasePt F l)
  · subst hv; rw [Finsupp.single_eq_same]
    have hpos : 0 < Stage2.divHom 1 (goldLine l) (goldLine_ne_zero l) (Stage2.ptPlace (goldBasePt F l)) := by
      match l with
      | 0 =>
        dsimp only [goldBasePt]
        rw [Stage2.P0_pt, Stage2.divHom_ptPlace_pos_iff, goldLine_eq 0,
          Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
      | 1 =>
        dsimp only [goldBasePt]
        rw [Stage2.P1_pt, Stage2.divHom_ptPlace_pos_iff, goldLine_eq 1,
          Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
      | 2 =>
        dsimp only [goldBasePt]
        rw [Stage2.P2_pt, Stage2.divHom_ptPlace_pos_iff, goldLine_eq 2,
          Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
      | 3 =>
        dsimp only [goldBasePt]
        rw [Stage2.P4_pt, Stage2.divHom_ptPlace_pos_iff, goldLine_eq 3,
          Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
    omega
  · rw [Finsupp.single_eq_of_ne hv, sub_zero]
    exact Stage2.divHom_nonneg 1 _ _ v

/-- The 3 golden basis divisors `W_k = R_{L0} - R_{Mk} = D_k + div(L0 / Mk)` over `ℚ` and `ℚ_[7]`. -/
noncomputable def WBasisQ (k : Fin 3) : Stage2.Div0 ℚ :=
  ⟨RLineF ℚ 0 - RLineF ℚ k.succ, by
    change Stage2.degDiv _ = 0
    simp only [RLineF, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
    ring⟩

noncomputable def WBasisQ7 (k : Fin 3) : Stage2.Div0 ℚ_[7] :=
  ⟨RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ, by
    change Stage2.degDiv _ = 0
    simp only [RLineF, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
    ring⟩

noncomputable def uGoldRatioF (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] (k : Fin 3) :
    (Stage2.QfFuncField F)ˣ :=
  Stage2.toFuncFieldUnit 1 (goldLine 0) (goldLine_ne_zero 0) /
  Stage2.toFuncFieldUnit 1 (goldLine k.succ) (goldLine_ne_zero k.succ)

lemma mapDiv_RLineQ (l : Fin 4) : mapDivQ7 (RLineF ℚ l) = RLineF ℚ_[7] l := by
  dsimp only [RLineF, mapDivQ7]
  rw [map_sub, Stage2.mapDiv_divHom, Stage2.mapDiv_ptPlace]
  have hm : Stage2.mapV 1 ratToQ7 (goldLine (R := ℚ) l) = goldLine (R := ℚ_[7]) l := by
    ext t; simp [goldLine, Stage2.mapV, ratToQ7]
  have hp : Stage2.mapPt ratToQ7 (goldBasePt ℚ l) = goldBasePt ℚ_[7] l := by
    match l with
    | 0 => exact Stage2.mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    | 1 => exact Stage2.mapPt_P1 ratToQ7
    | 2 => exact Stage2.mapPt_P2 ratToQ7
    | 3 => exact Stage2.mapPt_P4 ratToQ7
  rw [hp]; congr 1

theorem mapDiv0Q7_WBasisQ (k : Fin 3) : mapDiv0Q7 (WBasisQ k) = WBasisQ7 k :=
  Subtype.ext (by
    change mapDivQ7 (RLineF ℚ 0 - RLineF ℚ k.succ) = RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ
    rw [map_sub, mapDiv_RLineQ, mapDiv_RLineQ])

theorem WBasisQ7_eq_add_divFunc (k : Fin 3) :
    (WBasisQ7 k).1 = (basisDiv0Q7 k).1 + Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k) := by
  have hdiv : Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k) =
      Stage2.divHom 1 (goldLine 0) (goldLine_ne_zero 0) -
      Stage2.divHom 1 (goldLine k.succ) (goldLine_ne_zero k.succ) := by
    ext v
    simp only [uGoldRatioF, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div,
      Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hbase : Stage2.ptPlace (goldBasePt ℚ_[7] k.succ) = Stage2.ptPlace (basisPtQ7 k) := by
    fin_cases k <;> rfl
  have h0 : Stage2.ptPlace (goldBasePt ℚ_[7] 0) = Stage2.Place.inf .P0 := Stage2.ptPlace_P0 ℚ_[7]
  change RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ =
    (Finsupp.single (Stage2.ptPlace (basisPtQ7 k)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) +
      Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k)
  rw [RLineF, RLineF, h0, hbase, hdiv]; abel

/-- Monic cubics `p_l`, coordinates `x_l, y_l` for `RLineF F l` over any field `F` with `2, 3 ≠ 0`. -/
noncomputable def goldCubicP (F : Type*) [Field F] : Fin 4 → Fin 3 → F
  | 0 => ![19, -32, -12]
  | 1 => ![4 / 3, 1, -8 / 3]
  | 2 => ![-2, 5 / 2, -2]
  | 3 => ![-1 / 2, -1 / 2, -3 / 2]

def goldCubicX (F : Type*) [Field F] : Fin 4 → Fin 3 → F
  | 0 => ![0, 1, 0]
  | 1 => ![3, 0, 0]
  | 2 => ![-1, 1, 0]
  | 3 => ![2, -1, 0]

def goldCubicY (F : Type*) [Field F] : Fin 4 → Fin 3 → F
  | 0 => ![-3, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 1, 0]

/-- Computable mod-`7^5` monic cubic data for the 4 golden lines. -/
def goldCubicP5 : Fin 4 → Fin 3 → ZMod (7 ^ 5)
  | 0 => ![19, 16775, 16795]
  | 1 => ![11206, 1, 11202]
  | 2 => ![16805, 8406, 16805]
  | 3 => ![8403, 8403, 8402]

def goldCubicX5 : Fin 4 → Fin 3 → ZMod (7 ^ 5)
  | 0 => ![0, 1, 0]
  | 1 => ![3, 0, 0]
  | 2 => ![16806, 1, 0]
  | 3 => ![2, 16806, 0]

def goldCubicY5 : Fin 4 → Fin 3 → ZMod (7 ^ 5)
  | 0 => ![16804, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 1, 0]

/-- Exact `ℤ_[7]` monic cubics for the 4 golden lines (since `2, 3 ∈ ℤ_[7]ˣ`). -/
noncomputable def goldCubicPZ7 : Fin 4 → Fin 3 → ℤ_[7]
  | 0 => ![19, -32, -12]
  | 1 => ![4 * invOfToZModNeZero 3 (by rw [map_ofNat]; decide), 1,
           -8 * invOfToZModNeZero 3 (by rw [map_ofNat]; decide)]
  | 2 => ![-2, 5 * invOfToZModNeZero 2 (by rw [map_ofNat]; decide), -2]
  | 3 => ![-invOfToZModNeZero 2 (by rw [map_ofNat]; decide),
           -invOfToZModNeZero 2 (by rw [map_ofNat]; decide),
           -3 * invOfToZModNeZero 2 (by rw [map_ofNat]; decide)]

noncomputable def goldCubicXZ7 : Fin 4 → Fin 3 → ℤ_[7]
  | 0 => ![0, 1, 0]
  | 1 => ![3, 0, 0]
  | 2 => ![-1, 1, 0]
  | 3 => ![2, -1, 0]

noncomputable def goldCubicYZ7 : Fin 4 → Fin 3 → ℤ_[7]
  | 0 => ![-3, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 1, 0]

private lemma invOfToZModNeZero_coe {u : ℤ_[7]} (hu : PadicInt.toZMod u ≠ 0) :
    ((invOfToZModNeZero u hu : ℤ_[7]) : ℚ_[7]) = ((u : ℚ_[7]))⁻¹ := by
  have hm := congrArg (algebraMap ℤ_[7] ℚ_[7]) (invOfToZModNeZero_mul u hu)
  rw [map_mul, map_one] at hm
  exact eq_inv_of_mul_eq_one_left hm

lemma goldCubicPZ7_coe (l : Fin 4) :
    (algebraMap ℤ_[7] ℚ_[7]) ∘ goldCubicPZ7 l = goldCubicP ℚ_[7] l := by
  have h2 : ((invOfToZModNeZero (2 : ℤ_[7]) (by rw [map_ofNat]; decide) : ℤ_[7]) : ℚ_[7]) = (2 : ℚ_[7])⁻¹ := by
    rw [invOfToZModNeZero_coe, show ((2 : ℤ_[7]) : ℚ_[7]) = 2 from by norm_cast]
  have h3 : ((invOfToZModNeZero (3 : ℤ_[7]) (by rw [map_ofNat]; decide) : ℤ_[7]) : ℚ_[7]) = (3 : ℚ_[7])⁻¹ := by
    rw [invOfToZModNeZero_coe, show ((3 : ℤ_[7]) : ℚ_[7]) = 3 from by norm_cast]
  ext i
  fin_cases l <;> fin_cases i <;>
    simp [goldCubicPZ7, goldCubicP, h2, h3, div_eq_mul_inv] <;> norm_cast

lemma goldCubicPZ7_mod5 (l : Fin 4) :
    PadicInt.toZModPow 5 ∘ goldCubicPZ7 l = goldCubicP5 l := by
  have h2 : PadicInt.toZModPow 5 (invOfToZModNeZero (2 : ℤ_[7]) (by rw [map_ofNat]; decide)) = 8404 := by
    have hm := congrArg (PadicInt.toZModPow 5) (invOfToZModNeZero_mul (2 : ℤ_[7]) (by rw [map_ofNat]; decide))
    rw [map_mul, map_ofNat (PadicInt.toZModPow 5) 2, map_one] at hm
    have h2i : (2 : ZMod (7 ^ 5)) * 8404 = 1 := by decide
    linear_combination 8404 * hm - PadicInt.toZModPow 5 (invOfToZModNeZero 2 (by rw [map_ofNat]; decide)) * h2i
  have h3 : PadicInt.toZModPow 5 (invOfToZModNeZero (3 : ℤ_[7]) (by rw [map_ofNat]; decide)) = 11205 := by
    have hm := congrArg (PadicInt.toZModPow 5) (invOfToZModNeZero_mul (3 : ℤ_[7]) (by rw [map_ofNat]; decide))
    rw [map_mul, map_ofNat (PadicInt.toZModPow 5) 3, map_one] at hm
    have h3i : (3 : ZMod (7 ^ 5)) * 11205 = 1 := by decide
    linear_combination 11205 * hm - PadicInt.toZModPow 5 (invOfToZModNeZero 3 (by rw [map_ofNat]; decide)) * h3i
  ext i
  match l, i with
  | 0, 0 | 1, 1 =>
    simp only [Function.comp_apply, goldCubicPZ7, goldCubicP5, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, map_ofNat]
  | 0, 1 | 0, 2 =>
    simp only [Function.comp_apply, goldCubicPZ7, goldCubicP5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_neg, map_ofNat]; decide
  | 1, 0 | 1, 2 =>
    simp only [Function.comp_apply, goldCubicPZ7, goldCubicP5, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_neg, map_mul, map_ofNat, h3]; decide
  | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 =>
    simp only [Function.comp_apply, goldCubicPZ7, goldCubicP5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_neg, map_mul, map_ofNat, h2]; decide

lemma goldCubicXZ7_mod5 (l : Fin 4) :
    PadicInt.toZModPow 5 ∘ goldCubicXZ7 l = goldCubicX5 l := by
  ext i
  match l, i with
  | 2, 0 | 3, 1 =>
    simp only [Function.comp_apply, goldCubicXZ7, goldCubicX5, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, map_one]; decide
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 3, 0 | 3, 2 =>
    simp only [Function.comp_apply, goldCubicXZ7, goldCubicX5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_zero, map_one, map_ofNat]

lemma goldCubicYZ7_mod5 (l : Fin 4) :
    PadicInt.toZModPow 5 ∘ goldCubicYZ7 l = goldCubicY5 l := by
  ext i
  match l, i with
  | 0, 0 =>
    simp only [Function.comp_apply, goldCubicYZ7, goldCubicY5, Matrix.cons_val_zero, map_neg, map_ofNat]; decide
  | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 =>
    simp only [Function.comp_apply, goldCubicYZ7, goldCubicY5, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_zero, map_one]

lemma goldCubicXZ7_coe (l : Fin 4) :
    (algebraMap ℤ_[7] ℚ_[7]) ∘ goldCubicXZ7 l = goldCubicX ℚ_[7] l := by
  ext i; fin_cases l <;> fin_cases i <;> simp [goldCubicXZ7, goldCubicX] <;> norm_cast

lemma goldCubicYZ7_coe (l : Fin 4) :
    (algebraMap ℤ_[7] ℚ_[7]) ∘ goldCubicYZ7 l = goldCubicY ℚ_[7] l := by
  ext i
  match l, i with
  | 0, 0 => simp [goldCubicYZ7, goldCubicY]; norm_cast
  | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 =>
    simp [goldCubicYZ7, goldCubicY]

/-- Specialized `evalDiv_RLine_eq_det` for all 4 golden lines over `ℚ_[7]`. -/
theorem evalDiv_RLineQ7_eq_det (l : Fin 4) {m : ℕ} (A B : Stage2.V m ℚ_[7])
    (hdetA : (quotMulMat (goldCubicP ℚ_[7] l) (evalVd_quot (goldCubicP ℚ_[7] l) A (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7]))).det ≠ 0)
    (hdetB : (quotMulMat (goldCubicP ℚ_[7] l) (evalVd_quot (goldCubicP ℚ_[7] l) B (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7]))).det ≠ 0) :
    let u := Stage2.toFuncFieldUnit m A (det_quotMulMat_evalVd_ne_zero_imp _ _ _ A hdetA) /
             Stage2.toFuncFieldUnit m B (det_quotMulMat_evalVd_ne_zero_imp _ _ _ B hdetB)
    Disjoint (Stage2.divFuncRaw u).support (RLineF ℚ_[7] l).support ∧
    Stage2.evalDiv u (RLineF ℚ_[7] l) =
      (quotMulMat (goldCubicP ℚ_[7] l) (evalVd_quot (goldCubicP ℚ_[7] l) A (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7]))).det /
      (quotMulMat (goldCubicP ℚ_[7] l) (evalVd_quot (goldCubicP ℚ_[7] l) B (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7]))).det := by
  have hsep : (quotMulMat (goldCubicP ℚ_[7] l) (quotDeriv (goldCubicP ℚ_[7] l))).det ≠ 0 := by
    have hmat : (algebraMap ℤ_[7] ℚ_[7]).mapMatrix (quotMulMat (goldCubicPZ7 l) (quotDeriv (goldCubicPZ7 l))) =
        quotMulMat (goldCubicP ℚ_[7] l) (quotDeriv (goldCubicP ℚ_[7] l)) := by
      change (quotMulMat (goldCubicPZ7 l) (quotDeriv (goldCubicPZ7 l))).map (algebraMap ℤ_[7] ℚ_[7]) = _
      rw [map_quotMulMat, show (algebraMap ℤ_[7] ℚ_[7]) ∘ quotDeriv (goldCubicPZ7 l) =
        fun i => algebraMap ℤ_[7] ℚ_[7] (quotDeriv (goldCubicPZ7 l) i) from rfl,
        map_quotDeriv, goldCubicPZ7_coe]
    rw [← hmat, ← RingHom.map_det]
    intro h0
    have hz : (quotMulMat (goldCubicPZ7 l) (quotDeriv (goldCubicPZ7 l))).det = 0 :=
      PadicInt.coe_inj.mp (by simpa using h0)
    have h5 := congrArg (PadicInt.toZModPow 5) hz
    have hmat5 : (PadicInt.toZModPow 5).mapMatrix (quotMulMat (goldCubicPZ7 l) (quotDeriv (goldCubicPZ7 l))) =
        quotMulMat (goldCubicP5 l) (quotDeriv (goldCubicP5 l)) := by
      change (quotMulMat (goldCubicPZ7 l) (quotDeriv (goldCubicPZ7 l))).map (PadicInt.toZModPow 5) = _
      rw [map_quotMulMat, show (PadicInt.toZModPow 5) ∘ quotDeriv (goldCubicPZ7 l) =
        fun i => PadicInt.toZModPow 5 (quotDeriv (goldCubicPZ7 l) i) from rfl,
        map_quotDeriv, goldCubicPZ7_mod5]
    rw [RingHom.map_det, hmat5, map_zero] at h5
    fin_cases l
    · exact (by decide +kernel : (quotMulMat (goldCubicP5 0) (quotDeriv (goldCubicP5 0))).det ≠ 0) h5
    · exact (by decide +kernel : (quotMulMat (goldCubicP5 1) (quotDeriv (goldCubicP5 1))).det ≠ 0) h5
    · exact (by decide +kernel : (quotMulMat (goldCubicP5 2) (quotDeriv (goldCubicP5 2))).det ≠ 0) h5
    · exact (by decide +kernel : (quotMulMat (goldCubicP5 3) (quotDeriv (goldCubicP5 3))).det ≠ 0) h5
  refine evalDiv_RLine_eq_det (goldLine_ne_zero l) (RLineF_nonneg l)
    (goldCubicP ℚ_[7] l) (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) hsep ?_ ?_ ?_ ?_ A B hdetA hdetB
  · intro K _ φ w hw
    fin_cases l
    · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
      linear_combination hw
    · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
      have h3 : (3 : K) ≠ 0 := by
        have := congrArg φ (by norm_num : (3 : ℚ_[7]) * (3 : ℚ_[7])⁻¹ = 1)
        rw [map_mul, map_ofNat, map_one] at this; intro h; rw [h, zero_mul] at this; exact zero_ne_one this
      have hw' : 3 * w ^ 3 - 8 * w ^ 2 + 3 * w + 4 = 0 := by
        have h := congrArg (3 * ·) hw; field_simp [h3] at h; linear_combination h
      linear_combination hw'
    · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
      have h2 : (2 : K) ≠ 0 := by
        have := congrArg φ (by norm_num : (2 : ℚ_[7]) * (2 : ℚ_[7])⁻¹ = 1)
        rw [map_mul, map_ofNat, map_one] at this; intro h; rw [h, zero_mul] at this; exact zero_ne_one this
      have hw' : 2 * w ^ 3 - 4 * w ^ 2 + 5 * w - 4 = 0 := by
        have h := congrArg (2 * ·) hw; field_simp [h2] at h; linear_combination h
      linear_combination hw'
    · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
      have h2 : (2 : K) ≠ 0 := by
        have := congrArg φ (by norm_num : (2 : ℚ_[7]) * (2 : ℚ_[7])⁻¹ = 1)
        rw [map_mul, map_ofNat, map_one] at this; intro h; rw [h, zero_mul] at this; exact zero_ne_one this
      have hw' : 2 * w ^ 3 - 3 * w ^ 2 - w - 1 = 0 := by
        have h := congrArg (2 * ·) hw; field_simp [h2] at h; linear_combination h
      linear_combination (-w + 1) * hw'
  · intro K _ φ w hw
    have hQf_w : qfPoly (evalQuot (φ ∘ goldCubicX ℚ_[7] l) w) (evalQuot (φ ∘ goldCubicY ℚ_[7] l) w) 1 = 0 := by
      fin_cases l
      · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
        linear_combination hw
      · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
        have h3 : (3 : K) ≠ 0 := by
          have := congrArg φ (by norm_num : (3 : ℚ_[7]) * (3 : ℚ_[7])⁻¹ = 1)
          rw [map_mul, map_ofNat, map_one] at this; intro h; rw [h, zero_mul] at this; exact zero_ne_one this
        have hw' : 3 * w ^ 3 - 8 * w ^ 2 + 3 * w + 4 = 0 := by
          have h := congrArg (3 * ·) hw; field_simp [h3] at h; linear_combination h
        linear_combination hw'
      · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
        have h2 : (2 : K) ≠ 0 := by
          have := congrArg φ (by norm_num : (2 : ℚ_[7]) * (2 : ℚ_[7])⁻¹ = 1)
          rw [map_mul, map_ofNat, map_one] at this; intro h; rw [h, zero_mul] at this; exact zero_ne_one this
        have hw' : 2 * w ^ 3 - 4 * w ^ 2 + 5 * w - 4 = 0 := by
          have h := congrArg (2 * ·) hw; field_simp [h2] at h; linear_combination h
        linear_combination hw'
      · simp only [evalMonic, evalQuot, goldCubicP, goldCubicX, goldCubicY, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_zero, map_ofNat, qfPoly] at hw ⊢
        have h2 : (2 : K) ≠ 0 := by
          have := congrArg φ (by norm_num : (2 : ℚ_[7]) * (2 : ℚ_[7])⁻¹ = 1)
          rw [map_mul, map_ofNat, map_one] at this; intro h; rw [h, zero_mul] at this; exact zero_ne_one this
        have hw' : 2 * w ^ 3 - 3 * w ^ 2 - w - 1 = 0 := by
          have h := congrArg (2 * ·) hw; field_simp [h2] at h; linear_combination h
        linear_combination (-w + 1) * hw'
    have hm : Stage2.mapV 1 φ (goldLine (R := ℚ_[7]) l) = goldLine (R := K) l := by
      ext t; simp [goldLine, Stage2.mapV]
    rw [hm, goldLine_eq l]
    fin_cases l <;>
      (rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQf_w];
       simp only [evalQuot, goldCubicX, goldCubicY, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_neg, map_one, map_zero, map_ofNat]; ring)
  · intro K _ φ w1 w2 hx hy
    fin_cases l
    · simp only [evalQuot, goldCubicX, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_zero] at hx; linear_combination hx
    · simp only [evalQuot, goldCubicY, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_zero] at hy; linear_combination hy
    · simp only [evalQuot, goldCubicY, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_zero] at hy; linear_combination hy
    · simp only [evalQuot, goldCubicY, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_zero] at hy; linear_combination hy
  · intro K _ _ _ φ w hw heq
    fin_cases l
    · rcases Stage2.mkPt_eq_iff.mp heq with ⟨c, _, _, _, hz⟩
      change (1 : K) = c * φ 0 at hz; rw [map_zero, mul_zero] at hz; exact one_ne_zero hz
    · rcases Stage2.mkPt_eq_iff.mp heq with ⟨c, _, _, _, hz⟩
      change (1 : K) = c * φ 0 at hz; rw [map_zero, mul_zero] at hz; exact one_ne_zero hz
    · rcases Stage2.mkPt_eq_iff.mp heq with ⟨c, _, _, _, hz⟩
      change (1 : K) = c * φ 0 at hz; rw [map_zero, mul_zero] at hz; exact one_ne_zero hz
    · rcases Stage2.mkPt_eq_iff.mp heq with ⟨c, _, _, hy, hz⟩
      change (1 : K) = c * φ 1 at hz; rw [map_one, mul_one] at hz
      have hc : c = 1 := hz.symm; subst hc
      change evalQuot (φ ∘ goldCubicY ℚ_[7] 3) w = 1 * φ 1 at hy
      simp only [evalQuot, goldCubicY, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, one_mul] at hy
      have hw1 : w = 1 := by linear_combination hy
      subst hw1
      simp only [evalMonic, goldCubicP, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_div₀, map_neg, map_one, map_ofNat] at hw
      have h3 : (3 : K) = 0 := by linear_combination -2 * hw
      norm_num at h3

/-- Direct `ZMod (7^5)` readout for `log7 (evalDiv (uA / uB) (WBasisQ7 k))` from `ℤ_[7]` lifts `A, B`. -/
def log7RatioW5 (m : ℕ) (A5 B5 : List ℕ) (k : Fin 3) : ZMod (7 ^ 5) :=
  let detOn (l : Fin 4) :=
    let dA := (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) A5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det
    let dB := (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) B5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det
    dA * invMod5Tk dB
  log7Mod5 (detOn 0 * invMod5Tk (detOn k.succ))

private lemma mul_invMod5Tk_eq_one (x : ZMod (7 ^ 5)) (hx : mod5To7 x ≠ 0) :
    x * invMod5Tk x = 1 := by
  unfold invMod5Tk
  set a0 := (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) x)⁻¹
  have h7 : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) x * a0 = 1 := mul_inv_cancel₀ hx
  set x0 : ZMod (7 ^ 5) := (a0.val : ZMod (7 ^ 5))
  have hd : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (1 - x * x0) = 0 := by
    rw [map_sub, map_one, map_mul, map_natCast, ZMod.natCast_zmod_val, h7, sub_self]
  have hd7 : (7 : ℕ) ∣ (1 - x * x0).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)),
      ZMod.natCast_zmod_val]; exact hd
  rcases hd7 with ⟨q, hq⟩
  have heq : 1 - x * x0 = 7 * (q : ZMod (7 ^ 5)) := by
    have hcast := (ZMod.natCast_zmod_val (1 - x * x0)).symm
    rw [hq, Nat.cast_mul] at hcast; simpa using hcast
  have h16 : (1 - x * x0) ^ 16 = 0 := by
    rw [heq, mul_pow, show (7 : ZMod (7 ^ 5)) ^ 16 = 0 by decide, zero_mul]
  linear_combination -h16

theorem toZModPow5_log7_evalDiv_WBasisQ7 {m : ℕ} {A B : Stage2.V m ℤ_[7]} {A5 B5 : List ℕ}
    (hA5 : ∀ i : Fin (Stage2.reducedMonList m).length,
      PadicInt.toZModPow 5 (finOfVec m A i) = (A5.getD i.1 0 : ZMod (7 ^ 5)))
    (hB5 : ∀ i : Fin (Stage2.reducedMonList m).length,
      PadicInt.toZModPow 5 (finOfVec m B i) = (B5.getD i.1 0 : ZMod (7 ^ 5)))
    (k : Fin 3)
    (huA0 : mod5To7 (quotMulMat (goldCubicP5 0) (evalVdList_quot m (goldCubicP5 0) A5 (goldCubicX5 0) (goldCubicY5 0) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ≠ 0)
    (huB0 : mod5To7 (quotMulMat (goldCubicP5 0) (evalVdList_quot m (goldCubicP5 0) B5 (goldCubicX5 0) (goldCubicY5 0) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ≠ 0)
    (huAk : mod5To7 (quotMulMat (goldCubicP5 k.succ) (evalVdList_quot m (goldCubicP5 k.succ) A5 (goldCubicX5 k.succ) (goldCubicY5 k.succ) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ≠ 0)
    (huBk : mod5To7 (quotMulMat (goldCubicP5 k.succ) (evalVdList_quot m (goldCubicP5 k.succ) B5 (goldCubicX5 k.succ) (goldCubicY5 k.succ) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ≠ 0)
    (hAQ : Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hBQ : Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0) :
    let u := Stage2.toFuncFieldUnit m (Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) A) hAQ /
             Stage2.toFuncFieldUnit m (Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) B) hBQ
    Disjoint (Stage2.divFuncRaw u).support (WBasisQ7 k).1.support ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv u (WBasisQ7 k).1)) = log7RatioW5 m A5 B5 k := by
  intro u
  have hmap_vec : ∀ (E : Stage2.V m ℤ_[7]) (E5 : List ℕ),
      (∀ i : Fin (Stage2.reducedMonList m).length,
        PadicInt.toZModPow 5 (finOfVec m E i) = (E5.getD i.1 0 : ZMod (7 ^ 5))) →
      Stage2.mapV m (PadicInt.toZModPow 5) E = vecOfFin m fun j => (E5.getD j.1 0 : ZMod (7 ^ 5)) := fun E E5 hE5 => by
    ext t; have h1 := hE5 (Stage2.reducedMonEquivFin m t); simpa [Stage2.mapV, finOfVec, vecOfFin] using h1
  have hdet_map5 : ∀ (l : Fin 4) (E : Stage2.V m ℤ_[7]) (E5 : List ℕ),
      (∀ i : Fin (Stage2.reducedMonList m).length,
        PadicInt.toZModPow 5 (finOfVec m E i) = (E5.getD i.1 0 : ZMod (7 ^ 5))) →
      PadicInt.toZModPow 5 (quotMulMat (goldCubicPZ7 l) (evalVd_quot (goldCubicPZ7 l) E (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7]))).det =
        (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) E5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det := by
    intro l E E5 hE5
    have hmat : (PadicInt.toZModPow 5).mapMatrix
        (quotMulMat (goldCubicPZ7 l) (evalVd_quot (goldCubicPZ7 l) E (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7]))) =
        quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) E5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5))) := by
      change (quotMulMat (goldCubicPZ7 l) _).map (PadicInt.toZModPow 5) = _
      rw [map_quotMulMat]
      have hm := map_evalVd_quot (PadicInt.toZModPow 5) (goldCubicPZ7 l) E (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7])
      have hq1 : PadicInt.toZModPow 5 ∘ (quotOne : Fin 3 → ℤ_[7]) = (quotOne : Fin 3 → ZMod (7 ^ 5)) := map_quotOne _
      rw [hq1] at hm
      rw [show PadicInt.toZModPow 5 ∘ evalVd_quot _ _ _ _ _ = _ from hm,
        goldCubicPZ7_mod5, goldCubicXZ7_mod5, goldCubicYZ7_mod5, hmap_vec E E5 hE5]; rfl
    rw [RingHom.map_det, hmat]
  have hdet_coe : ∀ (l : Fin 4) (E : Stage2.V m ℤ_[7]),
      (quotMulMat (goldCubicP ℚ_[7] l)
        (evalVd_quot (goldCubicP ℚ_[7] l) (Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) E)
          (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7]))).det =
      ((quotMulMat (goldCubicPZ7 l) (evalVd_quot (goldCubicPZ7 l) E (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7]))).det : ℚ_[7]) := by
    intro l E
    have hmat : (algebraMap ℤ_[7] ℚ_[7]).mapMatrix
        (quotMulMat (goldCubicPZ7 l) (evalVd_quot (goldCubicPZ7 l) E (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7]))) =
        quotMulMat (goldCubicP ℚ_[7] l)
          (evalVd_quot (goldCubicP ℚ_[7] l) (Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) E)
            (goldCubicX ℚ_[7] l) (goldCubicY ℚ_[7] l) (quotOne : Fin 3 → ℚ_[7])) := by
      change (quotMulMat (goldCubicPZ7 l) _).map (algebraMap ℤ_[7] ℚ_[7]) = _
      rw [map_quotMulMat]
      have hm := map_evalVd_quot (algebraMap ℤ_[7] ℚ_[7]) (goldCubicPZ7 l) E (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7])
      have hq1 : (algebraMap ℤ_[7] ℚ_[7]) ∘ (quotOne : Fin 3 → ℤ_[7]) = (quotOne : Fin 3 → ℚ_[7]) := map_quotOne _
      rw [hq1] at hm
      rw [show (algebraMap ℤ_[7] ℚ_[7]) ∘ evalVd_quot _ _ _ _ _ = _ from hm,
        goldCubicPZ7_coe, goldCubicXZ7_coe, goldCubicYZ7_coe]
    rw [← hmat, ← RingHom.map_det]; rfl
  have hline : ∀ (l : Fin 4),
      mod5To7 (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) A5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ≠ 0 →
      mod5To7 (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) B5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ≠ 0 →
      Disjoint (Stage2.divFuncRaw u).support (RLineF ℚ_[7] l).support ∧
      ∃ zA zB : ℤ_[7], PadicInt.toZMod zA ≠ 0 ∧ PadicInt.toZMod zB ≠ 0 ∧
        PadicInt.toZModPow 5 zA = (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) A5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ∧
        PadicInt.toZModPow 5 zB = (quotMulMat (goldCubicP5 l) (evalVdList_quot m (goldCubicP5 l) B5 (goldCubicX5 l) (goldCubicY5 l) (quotOne : Fin 3 → ZMod (7 ^ 5)))).det ∧
        Stage2.evalDiv u (RLineF ℚ_[7] l) = (zA : ℚ_[7]) / (zB : ℚ_[7]) := by
    intro l hAu hBu
    let zA := (quotMulMat (goldCubicPZ7 l) (evalVd_quot (goldCubicPZ7 l) A (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7]))).det
    let zB := (quotMulMat (goldCubicPZ7 l) (evalVd_quot (goldCubicPZ7 l) B (goldCubicXZ7 l) (goldCubicYZ7 l) (quotOne : Fin 3 → ℤ_[7]))).det
    have hzA5 := hdet_map5 l A A5 hA5
    have hzB5 := hdet_map5 l B B5 hB5
    have hzAu : PadicInt.toZMod zA ≠ 0 := by rw [← toZMod_comp_toZModPow 5 (by omega)]; exact hzA5.symm ▸ hAu
    have hzBu : PadicInt.toZMod zB ≠ 0 := by rw [← toZMod_comp_toZModPow 5 (by omega)]; exact hzB5.symm ▸ hBu
    have hA_ne : (zA : ℚ_[7]) ≠ 0 := fun h0 => hzAu (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
    have hB_ne : (zB : ℚ_[7]) ≠ 0 := fun h0 => hzBu (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
    obtain ⟨hdisj, hev⟩ := evalDiv_RLineQ7_eq_det l
      (Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) A) (Stage2.mapV m (algebraMap ℤ_[7] ℚ_[7]) B)
      ((hdet_coe l A).symm ▸ hA_ne) ((hdet_coe l B).symm ▸ hB_ne)
    have hev' : Stage2.evalDiv u (RLineF ℚ_[7] l) = (zA : ℚ_[7]) / (zB : ℚ_[7]) := by
      rw [← hdet_coe l A, ← hdet_coe l B]; exact hev
    exact ⟨hdisj, zA, zB, hzAu, hzBu, hzA5, hzB5, hev'⟩
  obtain ⟨hd0, zA0, zB0, huA0', huB0', hA0_5, hB0_5, hev0⟩ := hline 0 huA0 huB0
  obtain ⟨hdk, zAk, zBk, huAk', huBk', hAk_5, hBk_5, hevk⟩ := hline k.succ huAk huBk
  have hdisjW : Disjoint (Stage2.divFuncRaw u).support (WBasisQ7 k).1.support :=
    Disjoint.mono_right Finsupp.support_sub (Finset.disjoint_union_right.mpr ⟨hd0, hdk⟩)
  refine ⟨hdisjW, ?_⟩
  have hord0 : ∀ v ∈ (RLineF ℚ_[7] 0).support, Stage2.ordAt v u = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd0 hv)
  have hordk : ∀ v ∈ (RLineF ℚ_[7] k.succ).support, Stage2.ordAt v u = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdk hv)
  have hordkn : ∀ v ∈ (-(RLineF ℚ_[7] k.succ)).support, Stage2.ordAt v u = 0 := fun v hv =>
    hordk v (by rwa [Finsupp.support_neg] at hv)
  have hevW : Stage2.evalDiv u (WBasisQ7 k).1 =
      ((zA0 : ℚ_[7]) / (zB0 : ℚ_[7])) / ((zAk : ℚ_[7]) / (zBk : ℚ_[7])) := by
    change Stage2.evalDiv u (RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ) = _
    rw [sub_eq_add_neg, Stage2.evalDiv_add u hord0 hordkn,
      show -(RLineF ℚ_[7] k.succ) = (-1 : ℤ) • RLineF ℚ_[7] k.succ by simp,
      Stage2.evalDiv_zsmul u (-1) hordk, zpow_neg_one, hev0, hevk, div_eq_mul_inv]
    ring
  have hnz : ∀ z : ℤ_[7], PadicInt.toZMod z ≠ 0 → (z : ℚ_[7]) ≠ 0 := fun z hz h0 =>
    hz (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  let invB0 := invOfToZModNeZero zB0 huB0'
  let invAk := invOfToZModNeZero zAk huAk'
  let ratioZ : ℤ_[7] := (zA0 * invB0) * (zBk * invAk)
  have hratio_u : PadicInt.toZMod ratioZ ≠ 0 := by
    have hi : ∀ (z : ℤ_[7]) (hz : PadicInt.toZMod z ≠ 0), PadicInt.toZMod (invOfToZModNeZero z hz) ≠ 0 := fun z hz h0 => by
      have hm := congrArg PadicInt.toZMod (invOfToZModNeZero_mul z hz)
      rw [map_mul, map_one, h0, zero_mul] at hm; exact zero_ne_one hm
    simp only [ratioZ, map_mul]
    exact mul_ne_zero (mul_ne_zero huA0' (hi zB0 huB0')) (mul_ne_zero huBk' (hi zAk huAk'))
  have hev_coe : Stage2.evalDiv u (WBasisQ7 k).1 = (ratioZ : ℚ_[7]) := by
    rw [hevW]; dsimp only [ratioZ, invB0, invAk]
    simp only [PadicInt.coe_mul, invOfToZModNeZero_coe]
    have h1 := hnz zB0 huB0'; have h2 := hnz zAk huAk'; have h3 := hnz zBk huBk'
    field_simp [h1, h2, h3]
  have hinv_mod5 : ∀ (z : ℤ_[7]) (hz : PadicInt.toZMod z ≠ 0),
      PadicInt.toZModPow 5 (invOfToZModNeZero z hz) = invMod5Tk (PadicInt.toZModPow 5 z) := fun z hz => by
    have hm := congrArg (PadicInt.toZModPow 5) (invOfToZModNeZero_mul z hz)
    rw [map_mul, map_one] at hm
    have htk := mul_invMod5Tk_eq_one (PadicInt.toZModPow 5 z) (by
      change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (PadicInt.toZModPow 5 z) ≠ 0
      rwa [toZMod_comp_toZModPow 5 (by omega)])
    linear_combination invMod5Tk (PadicInt.toZModPow 5 z) * hm -
      PadicInt.toZModPow 5 (invOfToZModNeZero z hz) * htk
  have hinv_prod : ∀ (a b : ZMod (7 ^ 5)), mod5To7 a ≠ 0 → mod5To7 b ≠ 0 →
      invMod5Tk (a * invMod5Tk b) = b * invMod5Tk a := fun a b ha hb => by
    have ha1 := mul_invMod5Tk_eq_one a ha
    have hb1 := mul_invMod5Tk_eq_one b hb
    have hab_u : mod5To7 (a * invMod5Tk b) ≠ 0 := by
      rw [map_mul]; refine mul_ne_zero ha fun h0 => ?_
      have h1 := congrArg mod5To7 hb1; rw [map_mul, map_one, h0, mul_zero] at h1; exact zero_ne_one h1
    have hab1 := mul_invMod5Tk_eq_one (a * invMod5Tk b) hab_u
    have hmul : (a * invMod5Tk b) * (b * invMod5Tk a) = 1 := by
      linear_combination b * invMod5Tk b * ha1 + hb1
    linear_combination (b * invMod5Tk a) * hab1 - invMod5Tk (a * invMod5Tk b) * hmul
  rw [hev_coe, toZModPow5_log7_unit hratio_u]
  dsimp only [ratioZ, invB0, invAk, log7RatioW5]
  rw [map_mul, map_mul, map_mul, hinv_mod5 zB0 huB0', hinv_mod5 zAk huAk',
    hA0_5, hB0_5, hAk_5, hBk_5, hinv_prod _ _ huAk huBk]

/-- Base disk of each golden line `l : Fin 4`. -/
def goldBaseDisk : Fin 4 → Disk11
  | 0 => .P0
  | 1 => .P1
  | 2 => .P2
  | 3 => .P4

/-- All 4 golden residual divisors avoid ALL 11 `𝔽_7`-disks modulo 7! -/
theorem redDiv7_RLineQ7_disk_eq_zero (l : Fin 4) (Q : Disk11) :
    redDiv7 (RLineF ℚ_[7] l) (Stage2.ptPlace (diskPt7 Q)) = 0 := by
  have hR_red : redDiv7 (RLineF ℚ_[7] l) =
      Stage2.divHom 1 (goldLine (R := ZMod 7) l) (goldLine_ne_zero l) -
      Finsupp.single (Stage2.ptPlace (goldBasePt (ZMod 7) l)) (1 : ℤ) := by
    rw [← mapDiv_RLineQ, redDiv7_mapDivQ7]
    dsimp only [RLineF]; rw [map_sub]
    have hdiv : Stage2.redDiv_ZMod 7 (Stage2.divHom 1 (goldLine (R := ℚ) l) (goldLine_ne_zero l)) =
        Stage2.divHom 1 (goldLine (R := ZMod 7) l) (goldLine_ne_zero l) :=
      Stage2.specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 7)) (goldLineZ l) (goldLine_ne_zero l)
    have hpt : Stage2.redDiv_ZMod 7 (Finsupp.single (Stage2.ptPlace (goldBasePt ℚ l)) (1 : ℤ)) =
        Finsupp.single (Stage2.ptPlace (goldBasePt (ZMod 7) l)) (1 : ℤ) := by
      rw [Stage2.redDiv_ZMod, Stage2.specDiv_ptPlace]; congr 2
      fin_cases l
      · exact Stage2.specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 7))
          (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 0 0 = 0) (Or.inl (by decide))
      · exact Stage2.specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 7))
          (by unfold qfPoly; norm_num : qfPoly (0 : ℤ) 1 0 = 0) (Or.inr (Or.inl (by decide)))
      · exact Stage2.specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 7))
          (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 1 0 = 0) (Or.inl (by decide))
      · exact Stage2.specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 7))
          (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 1 1 = 0) (Or.inl (by decide))
    rw [hdiv, hpt]
  rw [hR_red, Finsupp.sub_apply]
  have hbase_disk : goldBasePt (ZMod 7) l = diskPt7 (goldBaseDisk l) := by
    match l with
    | 0 | 1 | 2 | 3 =>
      change Stage2.mkPt _ _ _ _ _ = Stage2.mkPt _ _ _ _ _
      rw [Stage2.mkPt_eq_iff]; exact ⟨1, by decide, by decide, by decide, by decide⟩
  by_cases hQ_eq : Q = goldBaseDisk l
  · subst hQ_eq
    rw [← hbase_disk, Finsupp.single_eq_same]
    have h1 : Stage2.divHom 1 (goldLine (R := ZMod 7) l) (goldLine_ne_zero l)
        (Stage2.ptPlace (goldBasePt (ZMod 7) l)) = 1 := by
      match l with
      | 0 =>
        have he : goldLine (R := ZMod 7) 0 = Stage2.linFormV1 0 1 3 := goldLine_eq 0
        have hc : Stage2.divHom 1 (goldLine (R := ZMod 7) 0) (goldLine_ne_zero 0) =
            Stage2.divHom 1 (Stage2.linFormV1 0 1 3) (he ▸ goldLine_ne_zero 0) := by congr 1
        rw [hc]; exact divHom_lin_at_P0_eq_one 1 3 (by decide) _
      | 1 =>
        have he : goldLine (R := ZMod 7) 1 = Stage2.linFormV1 1 0 (-3) := goldLine_eq 1
        have hc : Stage2.divHom 1 (goldLine (R := ZMod 7) 1) (goldLine_ne_zero 1) =
            Stage2.divHom 1 (Stage2.linFormV1 1 0 (-3)) (he ▸ goldLine_ne_zero 1) := by congr 1
        rw [hc]; exact divHom_lin_at_P1_eq_one 1 (-3) (by decide) _
      | 2 =>
        have he : goldLine (R := ZMod 7) 2 = Stage2.linFormV1 1 (-1) 1 := goldLine_eq 2
        have hc : Stage2.divHom 1 (goldLine (R := ZMod 7) 2) (goldLine_ne_zero 2) =
            Stage2.divHom 1 (Stage2.linFormV1 1 (-1) 1) (he ▸ goldLine_ne_zero 2) := by congr 1
        rw [hc]; exact divHom_lin_at_P2_eq_one 1 1 (by decide) _
      | 3 =>
        have he : goldLine (R := ZMod 7) 3 = Stage2.linFormV1 1 1 (-(1 + 1)) := by rw [goldLine_eq 3]; norm_num
        have hc : Stage2.divHom 1 (goldLine (R := ZMod 7) 3) (goldLine_ne_zero 3) =
            Stage2.divHom 1 (Stage2.linFormV1 1 1 (-(1 + 1))) (he ▸ goldLine_ne_zero 3) := by congr 1
        rw [hc]; exact divHom_lin_at_P4_eq_one 1 1 (by decide) _
    rw [h1, sub_self]
  · have hpt_ne : Stage2.ptPlace (diskPt7 Q) ≠ Stage2.ptPlace (goldBasePt (ZMod 7) l) := by
      rw [hbase_disk]; intro h; exact hQ_eq (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h))
    rw [Finsupp.single_eq_of_ne hpt_ne, sub_zero]
    by_contra hnz
    have hpos : 0 < Stage2.divHom 1 (goldLine (R := ZMod 7) l) (goldLine_ne_zero l) (Stage2.ptPlace (diskPt7 Q)) :=
      lt_of_le_of_ne (Stage2.divHom_nonneg 1 _ _ _) (Ne.symm hnz)
    fin_cases l <;> cases Q <;> first
      | exact hQ_eq rfl
      | (rw [diskPt7, Stage2.divHom_ptPlace_pos_iff, goldLine_eq] at hpos;
         rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; decide)] at hpos;
         exact (by decide : _ ≠ (0 : ZMod 7)) hpos)

end BdmtvSplitCartan13.Stage4
