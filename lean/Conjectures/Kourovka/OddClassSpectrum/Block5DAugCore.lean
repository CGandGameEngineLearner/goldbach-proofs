import Conjectures.Kourovka.OddClassSpectrum.Block5DAugBase

namespace OddSpectrum.Block5DAug

open scoped BigOperators Matrix

private theorem dropRed_card_core {k : ℕ} (P : Params5) (Q : AugParams k) (ir : Fin 40) (y : Fin 3 → K) :
    let X := ray4 ir; let x := xExt X; let h1 := Q.h0.castSucc; let h2 := Q.h0.succ
    let cF := (if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)
    (isDrop x h1 = false ∧ isDrop x h2 = false →
      Nat.card (DropRed P Q X y) = 3 ^ cF * Pmul Q X * Nat.card (DropCoreMask P x y (isDrop x))) ∧
    (∀ idrop : Fin 5, (idrop = h1 ∨ idrop = h2) → isDrop x idrop = true →
      let v : Fin k → K := if idrop = h1 then fun r => Q.L r ⬝ᵥ X else fun r => Q.M r ⬝ᵥ X
      ((∃ s0 : Fin (k + 2) → K, augMat Q false X *ᵥ s0 = v) →
        Qmul Q X = Pmul Q X ∧
        Nat.card (DropRed P Q X y) = 3 ^ cF * Pmul Q X * Nat.card (DropCoreMask P x y (isDrop x))) ∧
      ((¬∃ s0 : Fin (k + 2) → K, augMat Q false X *ᵥ s0 = v) →
        Pmul Q X = 9 * Qmul Q X ∧
        3 * Nat.card (DropRed P Q X y) = 3 ^ cF * Pmul Q X *
          Nat.card (DropCoreMask P x y (fun i => isDrop x i && decide (i ≠ idrop))))) := by
  dsimp only
  set X := ray4 ir; set x := xExt X; set h1 := Q.h0.castSucc; set h2 := Q.h0.succ
  set M0 := augMat Q false X; set M1 := augMat Q true X
  have hxdef : xExt X = x := rfl; have h1def : Q.h0.castSucc = h1 := rfl; have h2def : Q.h0.succ = h2 := rfl
  have haug_mv := augMat_mulVec_eq Q X; rw [hxdef, h1def, h2def] at haug_mv
  have hlk_false := mem_leftKer_augMat_false Q X; rw [hxdef, h1def, h2def] at hlk_false
  have hS0_card := card_S0_mul_leftKer Q X; rw [hxdef, h1def, h2def] at hS0_card
  have hS0_1 : ∀ p : S0Type Q X, isFree x h1 = false → p.val.val ⟨k, by omega⟩ = 0 := fun p => p.property.1
  have hS0_2 : ∀ p : S0Type Q X, isFree x h2 = false → p.val.val ⟨k + 1, by omega⟩ = 0 := fun p => p.property.2
  let mkS0 : ∀ (s : rightKer M0), (isFree x h1 = false → s.val ⟨k, by omega⟩ = 0) →
      (isFree x h2 = false → s.val ⟨k + 1, by omega⟩ = 0) → S0Type Q X := fun s a1 a2 => ⟨s, a1, a2⟩
  have hDR_prop : ∀ q : DropRed P Q X y,
      (∀ i, x i ≠ 0 → q.val.1 i = 0) ∧ (∀ i, isFree x i = true → i ≠ h1 → i ≠ h2 → q.val.1 i = 0) ∧
      (∀ s, ∑ r, (Q.N r s ⬝ᵥ X) * q.val.2.2.1 r = 0) ∧
      (∀ r, (∑ s, (Q.N r s ⬝ᵥ X) * q.val.2.2.2 s) + (Q.L r ⬝ᵥ X) * q.val.1 h1 + (Q.M r ⬝ᵥ X) * q.val.1 h2 = 0) ∧
      (∀ i, isFree x i = true → (if i = h1 then ∑ r, (Q.L r ⬝ᵥ X) * q.val.2.2.1 r else 0) +
        (if i = h2 then ∑ r, (Q.M r ⬝ᵥ X) * q.val.2.2.1 r else 0) = 0) ∧
      (∀ i, isDrop x i = true → xPrev x i * (P.d i ⬝ᵥ q.val.2.1) =
        (if i = h1 then ∑ r, (Q.L r ⬝ᵥ X) * q.val.2.2.1 r else 0) +
        (if i = h2 then ∑ r, (Q.M r ⬝ᵥ X) * q.val.2.2.1 r else 0)) ∧
      E5 y *ᵥ q.val.2.1 = ∑ i, (xPrev x i * q.val.1 i) • P.d i := fun q => q.property
  let mkDR : ∀ q : (Fin 5 → K) × (Fin 5 → K) × (Fin k → K) × (Fin k → K),
      (∀ i, x i ≠ 0 → q.1 i = 0) → (∀ i, isFree x i = true → i ≠ h1 → i ≠ h2 → q.1 i = 0) →
      (∀ s, ∑ r, (Q.N r s ⬝ᵥ X) * q.2.2.1 r = 0) →
      (∀ r, (∑ s, (Q.N r s ⬝ᵥ X) * q.2.2.2 s) + (Q.L r ⬝ᵥ X) * q.1 h1 + (Q.M r ⬝ᵥ X) * q.1 h2 = 0) →
      (∀ i, isFree x i = true → (if i = h1 then ∑ r, (Q.L r ⬝ᵥ X) * q.2.2.1 r else 0) +
        (if i = h2 then ∑ r, (Q.M r ⬝ᵥ X) * q.2.2.1 r else 0) = 0) →
      (∀ i, isDrop x i = true → xPrev x i * (P.d i ⬝ᵥ q.2.1) =
        (if i = h1 then ∑ r, (Q.L r ⬝ᵥ X) * q.2.2.1 r else 0) +
        (if i = h2 then ∑ r, (Q.M r ⬝ᵥ X) * q.2.2.1 r else 0)) →
      E5 y *ᵥ q.2.1 = ∑ i, (xPrev x i * q.1 i) • P.d i → DropRed P Q X y :=
    fun q a1 a2 a3 a4 a5 a6 a7 => ⟨q, a1, a2, a3, a4, a5, a6, a7⟩
  have h12 : h1 ≠ h2 := Fin.ne_of_lt (by change Q.h0.val < Q.h0.val + 1; omega)
  have hnotboth : ¬(isDrop x h1 = true ∧ isDrop x h2 = true) := (ray4_att_props ir Q.h0).1
  have hfree_not_drop : ∀ i, isDrop x i = true → isFree x i = false := fun i hd => by
    have h := of_decide_eq_true hd; exact decide_eq_false fun hf => h.2 hf.2
  have hzero_iff : ∀ i, decide (x i = 0) = (isFree x i || isDrop x i) := fun i => by
    by_cases hx : x i = 0 <;> by_cases hp : xPrev x i = 0 <;> simp [isFree, isDrop, hx, hp]
  let hmk_s : (Fin 5 → K) → (Fin k → K) → Fin (k + 2) → K := fun A T j =>
    if hj : j.val < k then T ⟨j.val, hj⟩
    else if j.val = k then (if isFree x h1 then A h1 else 0) else (if isFree x h2 then A h2 else 0)
  have hmk_eq : ∀ (A : Fin 5 → K) (T : Fin k → K) (r : Fin k),
      (M0 *ᵥ hmk_s A T) r = (∑ s : Fin k, (Q.N r s ⬝ᵥ X) * T s) +
        (if isFree x h1 then (Q.L r ⬝ᵥ X) * A h1 else 0) + (if isFree x h2 then (Q.M r ⬝ᵥ X) * A h2 else 0) := fun A T r => by
    rw [haug_mv]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun s _ => by simp [hmk_s, s.isLt]
      · dsimp only [hmk_s]; cases isFree x h1 <;> simp
    · dsimp only [hmk_s]; cases isFree x h2 <;> simp [show ¬(k + 1 < k) by omega]
  have hU_free_iff : ∀ U : Fin k → K,
      (∀ i : Fin 5, isFree x i = true → (if i = h1 then ∑ r, (Q.L r ⬝ᵥ X) * U r else 0) +
        (if i = h2 then ∑ r, (Q.M r ⬝ᵥ X) * U r else 0) = 0) ↔
      ((isFree x h1 = true → ∑ r, (Q.L r ⬝ᵥ X) * U r = 0) ∧ (isFree x h2 = true → ∑ r, (Q.M r ⬝ᵥ X) * U r = 0)) := fun U =>
    ⟨fun h => ⟨fun hf1 => by simpa [h12] using h h1 hf1, fun hf2 => by simpa [h12.symm] using h h2 hf2⟩,
     fun ⟨hL, hM⟩ i hf => by
       by_cases hi1 : i = h1
       · subst hi1; simp [h12, hL hf]
       · by_cases hi2 : i = h2
         · subst hi2; simp [hi1, hM hf]
         · simp [hi1, hi2]⟩
  have hA_zero_of_not_free_drop : ∀ (A : Fin 5 → K), (∀ i, x i ≠ 0 → A i = 0) →
      ∀ i, isFree x i = false → isDrop x i = false → A i = 0 := fun A hA i hf hd =>
    hA i fun hx => by
      have := hzero_iff i; rw [decide_eq_true hx, hf, hd] at this; exact Bool.noConfusion this
  have hCardEquiv : ∀ (hs : ∀ q : DropRed P Q X y, True),
      (isDrop x h1 = false ∧ isDrop x h2 = false →
        Nat.card (DropRed P Q X y) =
          3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)) *
          Pmul Q X * Nat.card (DropCoreMask P x y (isDrop x))) := fun _ ⟨hnd1, hnd2⟩ => by
    let e : DropRed P Q X y ≃ S0Type Q X × leftKer M0 × DropCoreMask P x y (isDrop x) :=
      { toFun := fun q =>
          have hq := hDR_prop q
          have hA_nfree : ∀ i, isFree x i = false → isDrop x i = false → q.val.1 i = 0 := hA_zero_of_not_free_drop q.val.1 hq.1
          have hS0 : hmk_s q.val.1 q.val.2.2.2 ∈ rightKer M0 := LinearMap.mem_ker.mpr (by
            ext r; rw [Matrix.mulVecLin_apply, hmk_eq, Pi.zero_apply]
            have hr := hq.2.2.2.1 r
            have h1e : (if isFree x h1 then (Q.L r ⬝ᵥ X) * q.val.1 h1 else 0) = (Q.L r ⬝ᵥ X) * q.val.1 h1 := by
              cases hf1 : isFree x h1
              · rw [hA_nfree h1 hf1 hnd1, mul_zero]; rfl
              · rfl
            have h2e : (if isFree x h2 then (Q.M r ⬝ᵥ X) * q.val.1 h2 else 0) = (Q.M r ⬝ᵥ X) * q.val.1 h2 := by
              cases hf2 : isFree x h2
              · rw [hA_nfree h2 hf2 hnd2, mul_zero]; rfl
              · rfl
            rw [h1e, h2e]; exact hr)
          (mkS0 ⟨hmk_s q.val.1 q.val.2.2.2, hS0⟩ (fun hf => by simp [hmk_s, hf]) (fun hf => by simp [hmk_s, hf, show ¬(k + 1 < k) by omega]),
           ⟨q.val.2.2.1, (hlk_false _).mpr ⟨hq.2.2.1, ((hU_free_iff _).mp hq.2.2.2.2.1).1, ((hU_free_iff _).mp hq.2.2.2.2.1).2⟩⟩,
           ⟨(fun i => if isDrop x i then q.val.1 i else 0, q.val.2.1), fun i hf => by simp [hf],
            fun i hd => by
              have hne1 : i ≠ h1 := fun h => by rw [h, hnd1] at hd; exact Bool.noConfusion hd
              have hne2 : i ≠ h2 := fun h => by rw [h, hnd2] at hd; exact Bool.noConfusion hd
              have h4 := hq.2.2.2.2.2.1 i hd; simp only [hne1, hne2, ite_false, add_zero] at h4
              exact (mul_eq_zero.mp h4).resolve_left (of_decide_eq_true hd).2,
            by rw [hq.2.2.2.2.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
               by_cases hdi : isDrop x i = true
               · simp [hdi]
               · have hf := Bool.eq_false_iff.mpr hdi
                 by_cases hxi : x i = 0
                 · have hp0 : xPrev x i = 0 := by by_contra hp; exact hdi (decide_eq_true ⟨hxi, hp⟩)
                   simp [hf, hp0]
                 · simp [hf, hq.1 i hxi]⟩),
        invFun := fun p =>
          let s := p.1.val.val; let U := p.2.1.val; let dc := p.2.2.val
          let A : Fin 5 → K := fun i =>
            if isDrop x i then dc.1 i else if i = h1 then s ⟨k, by omega⟩ else if i = h2 then s ⟨k + 1, by omega⟩ else 0
          let T : Fin k → K := fun j => s j.castSucc.castSucc
          have hlk := (hlk_false U).mp p.2.1.property
          have hA1 : A h1 = s ⟨k, by omega⟩ := by simp [A, hnd1]
          have hA2 : A h2 = s ⟨k + 1, by omega⟩ := by simp [A, hnd2, h12.symm]
          mkDR (A, dc.2, U, T)
            (fun i hxi => by
              have hnd : isDrop x i = false := decide_eq_false fun h => hxi h.1
              have hnf : isFree x i = false := decide_eq_false fun h => hxi h.1
              simp only [A, hnd, Bool.false_eq_true, ite_false]
              split_ifs with hi1 hi2
              · subst hi1; exact hS0_1 p.1 hnf
              · subst hi2; exact hS0_2 p.1 hnf
              · rfl)
            (fun i hf hn1 hn2 => by
              have hnd : isDrop x i = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf).2
              simp [A, hnd, hn1, hn2])
            hlk.1
            (fun r => by
              have hr := congrFun (LinearMap.mem_ker.mp p.1.val.property) r
              rw [Matrix.mulVecLin_apply, haug_mv, Pi.zero_apply] at hr
              dsimp only; rw [hA1, hA2]
              have h1e : (if isFree x h1 then Q.L r ⬝ᵥ X else 0) * s ⟨k, by omega⟩ = (Q.L r ⬝ᵥ X) * s ⟨k, by omega⟩ := by
                cases hf1 : isFree x h1
                · simp [s, hS0_1 p.1 hf1]
                · rfl
              have h2e : (if isFree x h2 then Q.M r ⬝ᵥ X else 0) * s ⟨k + 1, by omega⟩ = (Q.M r ⬝ᵥ X) * s ⟨k + 1, by omega⟩ := by
                cases hf2 : isFree x h2
                · simp [s, hS0_2 p.1 hf2]
                · rfl
              rw [h1e, h2e] at hr; exact hr)
            ((hU_free_iff U).mpr ⟨hlk.2.1, hlk.2.2⟩)
            (fun i hdi => by
              have hne1 : i ≠ h1 := fun h => by rw [h, hnd1] at hdi; exact Bool.noConfusion hdi
              have hne2 : i ≠ h2 := fun h => by rw [h, hnd2] at hdi; exact Bool.noConfusion hdi
              dsimp only; simp only [dc, hne1, hne2, ite_false, add_zero, p.2.2.property.2.1 i hdi, mul_zero])
            (by dsimp only; rw [p.2.2.property.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hdi : isDrop x i = true
                · simp [A, dc, hdi]
                · have hdi' := Bool.eq_false_iff.mpr hdi
                  rw [p.2.2.property.1 i hdi', mul_zero, zero_smul]
                  by_cases hi1 : i = h1
                  · subst hi1; cases hf1 : isFree x h1
                    · simp [A, s, hnd1, hS0_1 p.1 hf1]
                    · simp [(of_decide_eq_true hf1).2]
                  · by_cases hi2 : i = h2
                    · subst hi2; cases hf2 : isFree x h2
                      · simp [A, s, hnd2, hi1, hS0_2 p.1 hf2]
                      · simp [(of_decide_eq_true hf2).2]
                    · simp [A, hdi', hi1, hi2]),
        left_inv := fun q => Subtype.ext (by
          have hq := hDR_prop q; rcases q with ⟨⟨A, R, U, T⟩, _⟩
          refine Prod.ext (by
            ext i; by_cases hdi : isDrop x i = true
            · simp [mkDR, hdi]
            · have hdi' := Bool.eq_false_iff.mpr hdi
              by_cases hi1 : i = h1
              · subst hi1; simp only [mkDR, mkS0, hdi', Bool.false_eq_true, ite_false, ite_true, hmk_s, lt_self_iff_false, dite_false]
                cases hf1 : isFree x h1
                · exact (hA_zero_of_not_free_drop A hq.1 h1 hf1 hdi').symm
                · rfl
              · by_cases hi2 : i = h2
                · subst hi2; simp only [mkDR, mkS0, hdi', Bool.false_eq_true, ite_false, ite_true, hi1, hmk_s,
                    show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega]
                  cases hf2 : isFree x h2
                  · exact (hA_zero_of_not_free_drop A hq.1 h2 hf2 hdi').symm
                  · rfl
                · simp only [mkDR, hdi', Bool.false_eq_true, ite_false, hi1, hi2]
                  by_cases hxi : x i = 0
                  · have hfi : isFree x i = true := by
                      have := hzero_iff i; rw [decide_eq_true hxi, hdi', Bool.or_false] at this; exact this.symm
                    exact (hq.2.1 i hfi hi1 hi2).symm
                  · exact (hq.1 i hxi).symm)
            (Prod.ext rfl (Prod.ext rfl (by ext j; simp [mkDR, mkS0, hmk_s, j.isLt])))),
        right_inv := fun ⟨p1, ⟨U, hU⟩, ⟨⟨Ad, R⟩, hAd⟩⟩ => Prod.ext
          (Subtype.ext (Subtype.ext (by
            have hs1 := hS0_1 p1; have hs2 := hS0_2 p1; rcases p1 with ⟨⟨s, hs⟩, _, _⟩
            ext j; by_cases hj : j.val < k
            · simp [mkDR, mkS0, hmk_s, hj]
            · by_cases hjk : j.val = k
              · rw [(Fin.ext hjk : j = ⟨k, by omega⟩)]
                simp only [mkDR, mkS0, hmk_s, lt_self_iff_false, dite_false, ite_true, hnd1, Bool.false_eq_true, ite_false]
                cases hf1 : isFree x h1
                · exact (hs1 hf1).symm
                · rfl
              · have hjk1 : j.val = k + 1 := by have := j.isLt; omega
                rw [(Fin.ext hjk1 : j = ⟨k + 1, by omega⟩)]
                simp only [mkDR, mkS0, hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega, ite_false,
                  hnd2, Bool.false_eq_true, h12.symm, ite_true]
                cases hf2 : isFree x h2
                · exact (hs2 hf2).symm
                · rfl)))
          (Prod.ext rfl (Subtype.ext (Prod.ext (by
            ext i; by_cases hdi : isDrop x i = true
            · simp [mkDR, hdi]
            · simp only [mkDR, Bool.eq_false_iff.mpr hdi, Bool.false_eq_true, ite_false]
              exact (hAd.1 i (Bool.eq_false_iff.mpr hdi)).symm) rfl))) }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc, hS0_card]
  refine ⟨hCardEquiv (fun _ => trivial), fun idrop hidrop hdid => ?_⟩
  set v : Fin k → K := if idrop = h1 then fun r => Q.L r ⬝ᵥ X else fun r => Q.M r ⬝ᵥ X
  have hfid : isFree x idrop = false := hfree_not_drop idrop hdid
  have hoth_nd : ∀ j, (j = h1 ∨ j = h2) → j ≠ idrop → isDrop x j = false := fun j hj hne =>
    Bool.eq_false_iff.mpr fun hdj => by
      rcases hidrop with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact hne rfl | exact hnotboth ⟨hdid, hdj⟩ | exact hnotboth ⟨hdj, hdid⟩
  have hlk1 : ∀ U : Fin k → K, U ∈ leftKer M1 ↔ U ∈ leftKer M0 ∧ U ⬝ᵥ v = 0 := fun U => by
    rw [mem_leftKer_iff, hlk_false]; constructor
    · intro h
      have hN : ∀ s : Fin k, ∑ r : Fin k, (Q.N r s ⬝ᵥ X) * U r = 0 := fun s => by
        simpa [M1, augMat, s.isLt, mul_comm] using h s.castSucc.castSucc
      have h1z : x h1 = 0 → ∑ r : Fin k, (Q.L r ⬝ᵥ X) * U r = 0 := fun hx1 => by
        simpa [M1, augMat, selCol, hxdef, h1def, hx1, mul_comm] using h ⟨k, by omega⟩
      have h2z : x h2 = 0 → ∑ r : Fin k, (Q.M r ⬝ᵥ X) * U r = 0 := fun hx2 => by
        simpa [M1, augMat, selCol, hxdef, h2def, hx2, show k + 1 ≠ k by omega, show ¬(k + 1 < k) by omega, mul_comm] using h ⟨k + 1, by omega⟩
      refine ⟨⟨hN, fun hf1 => h1z (of_decide_eq_true hf1).1, fun hf2 => h2z (of_decide_eq_true hf2).1⟩, ?_⟩
      rcases hidrop with rfl | rfl
      · simpa [v, dotProduct, mul_comm] using h1z (of_decide_eq_true hdid).1
      · simpa [v, h12.symm, dotProduct, mul_comm] using h2z (of_decide_eq_true hdid).1
    · rintro ⟨⟨hN, hL, hM⟩, hv⟩ j
      by_cases hj : j.val < k
      · simpa [M1, augMat, hj, mul_comm] using hN ⟨j.val, hj⟩
      · by_cases hjk : j.val = k
        · by_cases hx1 : x h1 = 0
          · simp only [M1, augMat, selCol, hxdef, h1def, hjk, ite_true, hx1, decide_true]
            by_cases hid1 : idrop = h1
            · simpa [v, hid1, dotProduct, mul_comm] using hv
            · have hf1 : isFree x h1 = true := by
                have := hzero_iff h1; rw [decide_eq_true hx1, hoth_nd h1 (Or.inl rfl) (Ne.symm hid1), Bool.or_false] at this; exact this.symm
              simpa [mul_comm] using hL hf1
          · simp [M1, augMat, selCol, hxdef, h1def, hjk, hx1]
        · by_cases hx2 : x h2 = 0
          · simp only [M1, augMat, selCol, hxdef, h2def, hj, hjk, dite_false, ite_false, hx2, decide_true, ite_true]
            by_cases hid2 : idrop = h2
            · simpa [v, hid2, h12.symm, dotProduct, mul_comm] using hv
            · have hf2 : isFree x h2 = true := by
                have := hzero_iff h2; rw [decide_eq_true hx2, hoth_nd h2 (Or.inr rfl) (Ne.symm hid2), Bool.or_false] at this; exact this.symm
              simpa [mul_comm] using hM hf2
          · simp [M1, augMat, selCol, hxdef, h2def, hj, hjk, hx2]
  have hrhs_id : ∀ (U : Fin k → K),
      (if idrop = h1 then ∑ r, (Q.L r ⬝ᵥ X) * U r else 0) + (if idrop = h2 then ∑ r, (Q.M r ⬝ᵥ X) * U r else 0) = U ⬝ᵥ v := fun U => by
    rcases hidrop with rfl | rfl
    · simp [v, h12, dotProduct, mul_comm]
    · simp [v, h12.symm, dotProduct, mul_comm]
  have hcond4_eq : ∀ (A : Fin 5 → K) (T : Fin k → K) (r : Fin k),
      (∀ i, x i ≠ 0 → A i = 0) →
      (∑ s : Fin k, (Q.N r s ⬝ᵥ X) * T s) + (Q.L r ⬝ᵥ X) * A h1 + (Q.M r ⬝ᵥ X) * A h2 =
        (M0 *ᵥ hmk_s A T) r + A idrop * v r := fun A T r hA => by
    rw [hmk_eq]
    rcases hidrop with rfl | rfl
    · have hnd2 := hoth_nd h2 (Or.inr rfl) h12.symm
      have h2e : (if isFree x h2 then (Q.M r ⬝ᵥ X) * A h2 else 0) = (Q.M r ⬝ᵥ X) * A h2 := by
        cases hf2 : isFree x h2
        · rw [hA_zero_of_not_free_drop A hA h2 hf2 hnd2, mul_zero]; rfl
        · rfl
      simp only [hfid, Bool.false_eq_true, ite_false, add_zero, h2e, v, ite_true]; ring
    · have hnd1 := hoth_nd h1 (Or.inl rfl) h12
      have h1e : (if isFree x h1 then (Q.L r ⬝ᵥ X) * A h1 else 0) = (Q.L r ⬝ᵥ X) * A h1 := by
        cases hf1 : isFree x h1
        · rw [hA_zero_of_not_free_drop A hA h1 hf1 hnd1, mul_zero]; rfl
        · rfl
      simp only [hfid, Bool.false_eq_true, ite_false, add_zero, h1e, v, h12.symm]; ring
  constructor
  · rintro ⟨s0raw, hs0raw⟩
    have hv_orth : ∀ U ∈ leftKer M0, U ⬝ᵥ v = 0 := (mem_range_iff_ortho_leftKer M0 v).mp ⟨s0raw, hs0raw⟩
    have hQeqP : Qmul Q X = Pmul Q X := by
      have hker : leftKer M1 = leftKer M0 := by
        ext U; rw [hlk1]; exact ⟨fun h => h.1, fun h => ⟨h, hv_orth U h⟩⟩
      unfold Qmul Pmul; change Nat.card (leftKer M1) ^ 2 = Nat.card (leftKer M0) ^ 2; rw [hker]
    let s0 : Fin (k + 2) → K := fun j =>
      if j.val = k ∧ isFree x h1 = false then 0 else if j.val = k + 1 ∧ isFree x h2 = false then 0 else s0raw j
    have hs0 : M0 *ᵥ s0 = v := by
      rw [← hs0raw]; ext r; simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1c : j.val = k ∧ isFree x h1 = false
      · have h0 : M0 r j = 0 := by simp [M0, augMat, selCol, hxdef, h1def, h1c.1, h1c.2]
        rw [h0, zero_mul, zero_mul]
      · by_cases h2c : j.val = k + 1 ∧ isFree x h2 = false
        · have h0 : M0 r j = 0 := by simp [M0, augMat, selCol, hxdef, h2def, h2c.1, h2c.2]
          rw [h0, zero_mul, zero_mul]
        · simp [s0, h1c, h2c]
    have hs0_1 : isFree x h1 = false → s0 ⟨k, by omega⟩ = 0 := fun h => by simp [s0, h]
    have hs0_2 : isFree x h2 = false → s0 ⟨k + 1, by omega⟩ = 0 := fun h => by simp [s0, h]
    let e : DropRed P Q X y ≃ S0Type Q X × leftKer M0 × DropCoreMask P x y (isDrop x) :=
      { toFun := fun q =>
          have hq := hDR_prop q
          have hU : q.val.2.2.1 ∈ leftKer M0 :=
            (hlk_false _).mpr ⟨hq.2.2.1, ((hU_free_iff _).mp hq.2.2.2.2.1).1, ((hU_free_iff _).mp hq.2.2.2.2.1).2⟩
          have hshift : hmk_s q.val.1 q.val.2.2.2 + q.val.1 idrop • s0 ∈ rightKer M0 := LinearMap.mem_ker.mpr (by
            ext r; rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hs0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              ← hcond4_eq q.val.1 q.val.2.2.2 r hq.1]; exact hq.2.2.2.1 r)
          (mkS0 ⟨hmk_s q.val.1 q.val.2.2.2 + q.val.1 idrop • s0, hshift⟩
            (fun hf => by simp [hmk_s, hf, hs0_1 hf])
            (fun hf => by simp [hmk_s, hf, hs0_2 hf, show ¬(k + 1 < k) by omega]),
           ⟨q.val.2.2.1, hU⟩,
           ⟨(fun i => if isDrop x i then q.val.1 i else 0, q.val.2.1), fun i hf => by simp [hf],
            fun i hdi => by
              have h4 := hq.2.2.2.2.2.1 i hdi
              have hr0 : (if i = h1 then ∑ r, (Q.L r ⬝ᵥ X) * q.val.2.2.1 r else 0) +
                  (if i = h2 then ∑ r, (Q.M r ⬝ᵥ X) * q.val.2.2.1 r else 0) = 0 := by
                by_cases hi : i = idrop
                · subst hi; rw [hrhs_id, hv_orth _ hU]
                · have hn1 : i ≠ h1 := fun h => by rw [h, hoth_nd h1 (Or.inl rfl) (h ▸ hi)] at hdi; exact Bool.noConfusion hdi
                  have hn2 : i ≠ h2 := fun h => by rw [h, hoth_nd h2 (Or.inr rfl) (h ▸ hi)] at hdi; exact Bool.noConfusion hdi
                  simp [hn1, hn2]
              rw [hr0] at h4; exact (mul_eq_zero.mp h4).resolve_left (of_decide_eq_true hdi).2,
            by rw [hq.2.2.2.2.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
               by_cases hdi : isDrop x i = true
               · simp [hdi]
               · have hf := Bool.eq_false_iff.mpr hdi
                 by_cases hxi : x i = 0
                 · have hp0 : xPrev x i = 0 := by by_contra hp; exact hdi (decide_eq_true ⟨hxi, hp⟩)
                   simp [hf, hp0]
                 · simp [hf, hq.1 i hxi]⟩),
        invFun := fun p =>
          let s := p.1.val.val - p.2.2.val.1 idrop • s0; let U := p.2.1.val; let dc := p.2.2.val
          let A : Fin 5 → K := fun i =>
            if isDrop x i then dc.1 i else if i = h1 then s ⟨k, by omega⟩ else if i = h2 then s ⟨k + 1, by omega⟩ else 0
          let T : Fin k → K := fun j => s j.castSucc.castSucc
          have hlk := (hlk_false U).mp p.2.1.property
          have hs_f1 : isFree x h1 = false → s ⟨k, by omega⟩ = 0 := fun h => by simp [s, hS0_1 p.1 h, hs0_1 h]
          have hs_f2 : isFree x h2 = false → s ⟨k + 1, by omega⟩ = 0 := fun h => by simp [s, hS0_2 p.1 h, hs0_2 h]
          have hAx : ∀ i, x i ≠ 0 → A i = 0 := fun i hxi => by
            have hnd : isDrop x i = false := decide_eq_false fun h => hxi h.1
            have hnf : isFree x i = false := decide_eq_false fun h => hxi h.1
            simp only [A, hnd, Bool.false_eq_true, ite_false]
            split_ifs with hi1 hi2
            · subst hi1; exact hs_f1 hnf
            · subst hi2; exact hs_f2 hnf
            · rfl
          have hmk_s_eq : hmk_s A T = s := by
            ext j; by_cases hj : j.val < k
            · simp [hmk_s, T, hj]
            · by_cases hjk : j.val = k
              · rw [(Fin.ext hjk : j = ⟨k, by omega⟩)]; simp only [hmk_s, lt_self_iff_false, dite_false, ite_true]
                cases hf1 : isFree x h1
                · exact (hs_f1 hf1).symm
                · have hnd1 : isDrop x h1 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf1).2
                  simp [A, hnd1]
              · have hjk1 : j.val = k + 1 := by have := j.isLt; omega
                rw [(Fin.ext hjk1 : j = ⟨k + 1, by omega⟩)]
                simp only [hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega, ite_false]
                cases hf2 : isFree x h2
                · exact (hs_f2 hf2).symm
                · have hnd2 : isDrop x h2 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf2).2
                  simp [A, hnd2, h12.symm]
          mkDR (A, dc.2, U, T) hAx
            (fun i hf hn1 hn2 => by
              have hnd : isDrop x i = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf).2
              simp [A, hnd, hn1, hn2])
            hlk.1
            (fun r => by
              dsimp only; rw [hcond4_eq A T r hAx, hmk_s_eq]
              have hAi : A idrop = dc.1 idrop := by simp [A, hdid]
              rw [hAi]
              have hm : (M0 *ᵥ s) r = -(dc.1 idrop * v r) := by
                have hker := congrFun (LinearMap.mem_ker.mp p.1.val.property) r
                simp only [s, Matrix.mulVec_sub, Matrix.mulVec_smul, hs0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                rw [Matrix.mulVecLin_apply] at hker; rw [hker, Pi.zero_apply, zero_sub]
              rw [hm, neg_add_cancel])
            ((hU_free_iff U).mpr ⟨hlk.2.1, hlk.2.2⟩)
            (fun i hdi => by
              dsimp only; rw [p.2.2.property.2.1 i hdi, mul_zero]; symm
              by_cases hi : i = idrop
              · subst hi; rw [hrhs_id, hv_orth _ p.2.1.property]
              · have hn1 : i ≠ h1 := fun h => by rw [h, hoth_nd h1 (Or.inl rfl) (h ▸ hi)] at hdi; exact Bool.noConfusion hdi
                have hn2 : i ≠ h2 := fun h => by rw [h, hoth_nd h2 (Or.inr rfl) (h ▸ hi)] at hdi; exact Bool.noConfusion hdi
                simp [hn1, hn2])
            (by dsimp only; rw [p.2.2.property.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hdi : isDrop x i = true
                · simp [A, dc, hdi]
                · have hdi' := Bool.eq_false_iff.mpr hdi
                  rw [p.2.2.property.1 i hdi', mul_zero, zero_smul]
                  by_cases hi1 : i = h1
                  · subst hi1; cases hf1 : isFree x h1
                    · simp [A, hdi', hs_f1 hf1]
                    · simp [(of_decide_eq_true hf1).2]
                  · by_cases hi2 : i = h2
                    · subst hi2; cases hf2 : isFree x h2
                      · simp [A, hdi', hi1, hs_f2 hf2]
                      · simp [(of_decide_eq_true hf2).2]
                    · simp [A, hdi', hi1, hi2]),
        left_inv := fun q => Subtype.ext (by
          have hq := hDR_prop q; rcases q with ⟨⟨A, R, U, T⟩, _⟩
          have hsub : hmk_s A T + A idrop • s0 - (if isDrop x idrop then A idrop else 0) • s0 = hmk_s A T := by
            simp [hdid]
          refine Prod.ext (by
            ext i; by_cases hdi : isDrop x i = true
            · simp [mkDR, hdi]
            · have hdi' := Bool.eq_false_iff.mpr hdi
              simp only [mkDR, mkS0, hsub, hdi', Bool.false_eq_true, ite_false]
              by_cases hi1 : i = h1
              · subst hi1; simp only [ite_true, hmk_s, lt_self_iff_false, dite_false]
                cases hf1 : isFree x h1
                · exact (hA_zero_of_not_free_drop A hq.1 h1 hf1 hdi').symm
                · rfl
              · by_cases hi2 : i = h2
                · subst hi2; simp only [hi1, ite_false, ite_true, hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega]
                  cases hf2 : isFree x h2
                  · exact (hA_zero_of_not_free_drop A hq.1 h2 hf2 hdi').symm
                  · rfl
                · simp only [hi1, hi2, ite_false]
                  by_cases hxi : x i = 0
                  · have hfi : isFree x i = true := by
                      have := hzero_iff i; rw [decide_eq_true hxi, hdi', Bool.or_false] at this; exact this.symm
                    exact (hq.2.1 i hfi hi1 hi2).symm
                  · exact (hq.1 i hxi).symm)
            (Prod.ext rfl (Prod.ext rfl (by
              ext j; dsimp only [mkDR, mkS0]
              simp only [hmk_s, Fin.val_castSucc, j.isLt, dite_true, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdid, ite_true]; ring)))),
        right_inv := fun ⟨p1, ⟨U, hU⟩, ⟨⟨Ad, R⟩, hAd⟩⟩ => Prod.ext
          (Subtype.ext (Subtype.ext (by
            have hs1 := hS0_1 p1; have hs2 := hS0_2 p1; rcases p1 with ⟨⟨s, hs⟩, _, _⟩
            ext j; by_cases hj : j.val < k
            · simp [mkDR, mkS0, hmk_s, hj, hdid]
            · by_cases hjk : j.val = k
              · rw [(Fin.ext hjk : j = ⟨k, by omega⟩)]
                simp only [mkDR, mkS0, Pi.add_apply, Pi.smul_apply, hmk_s, lt_self_iff_false, dite_false, ite_true, hdid]
                cases hf1 : isFree x h1
                · simp [hs0_1 hf1]; exact (hs1 hf1).symm
                · have hnd1 : isDrop x h1 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf1).2
                  simp [hnd1]
              · have hjk1 : j.val = k + 1 := by have := j.isLt; omega
                rw [(Fin.ext hjk1 : j = ⟨k + 1, by omega⟩)]
                simp only [mkDR, mkS0, Pi.add_apply, Pi.smul_apply, hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega, ite_false, hdid]
                cases hf2 : isFree x h2
                · simp [hs0_2 hf2]; exact (hs2 hf2).symm
                · have hnd2 : isDrop x h2 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf2).2
                  simp [hnd2, h12.symm])))
          (Prod.ext rfl (Subtype.ext (Prod.ext (by
            ext i; by_cases hdi : isDrop x i = true
            · simp [mkDR, hdi]
            · simp only [mkDR, Bool.eq_false_iff.mpr hdi, Bool.false_eq_true, ite_false]
              exact (hAd.1 i (Bool.eq_false_iff.mpr hdi)).symm) rfl))) }
    exact ⟨hQeqP, by rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc, hS0_card]⟩
  · intro hnot
    let eL1 : leftKer M1 ≃ {u : leftKer M0 // u.val ⬝ᵥ v = 0} :=
      { toFun := fun u => ⟨⟨u.val, ((hlk1 u.val).mp u.property).1⟩, ((hlk1 u.val).mp u.property).2⟩,
        invFun := fun u => ⟨u.val.val, (hlk1 u.val.val).mpr ⟨u.val.property, u.property⟩⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hL1 : 3 * Nat.card (leftKer M1) = Nat.card (leftKer M0) := by
      rw [Nat.card_congr eL1]; exact card_leftKer_fiber_of_not_mem_range M0 v hnot 0
    have hP9Q : Pmul Q X = 9 * Qmul Q X := by
      unfold Pmul Qmul; change Nat.card (leftKer M0) ^ 2 = 9 * Nat.card (leftKer M1) ^ 2; rw [← hL1]; ring
    let maskDel : Fin 5 → Bool := fun i => isDrop x i && decide (i ≠ idrop)
    let Fib (p : DropCoreMask P x y maskDel) := {u : leftKer M0 // u.val ⬝ᵥ v = xPrev x idrop * (P.d idrop ⬝ᵥ p.val.2)}
    let e : DropRed P Q X y ≃ S0Type Q X × Σ p : DropCoreMask P x y maskDel, Fib p :=
      { toFun := fun q =>
          have hq := hDR_prop q
          have hAid0 : q.val.1 idrop = 0 := by
            by_contra hne
            have hM : M0 *ᵥ (-(q.val.1 idrop) • hmk_s q.val.1 q.val.2.2.2) = v := by
              ext r; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              have h4 := hq.2.2.2.1 r; rw [hcond4_eq q.val.1 q.val.2.2.2 r hq.1] at h4
              have hsq := mul_self_of_ne_zero _ hne; linear_combination -(q.val.1 idrop) * h4 + v r * hsq
            exact hnot ⟨_, hM⟩
          have hS0 : hmk_s q.val.1 q.val.2.2.2 ∈ rightKer M0 := LinearMap.mem_ker.mpr (by
            ext r; have h4 := hq.2.2.2.1 r; rw [hcond4_eq q.val.1 q.val.2.2.2 r hq.1, hAid0, zero_mul, add_zero] at h4
            exact h4)
          have hU : q.val.2.2.1 ∈ leftKer M0 :=
            (hlk_false _).mpr ⟨hq.2.2.1, ((hU_free_iff _).mp hq.2.2.2.2.1).1, ((hU_free_iff _).mp hq.2.2.2.2.1).2⟩
          let pDC : DropCoreMask P x y maskDel :=
            ⟨(fun i => if maskDel i then q.val.1 i else 0, q.val.2.1), fun i hf => by simp [hf],
             fun i hm => by
               have hdi : isDrop x i = true := (Bool.and_eq_true _ _).mp hm |>.1
               have hni : i ≠ idrop := of_decide_eq_true ((Bool.and_eq_true _ _).mp hm |>.2)
               have hn1 : i ≠ h1 := fun h => by rw [h, hoth_nd h1 (Or.inl rfl) (h ▸ hni)] at hdi; exact Bool.noConfusion hdi
               have hn2 : i ≠ h2 := fun h => by rw [h, hoth_nd h2 (Or.inr rfl) (h ▸ hni)] at hdi; exact Bool.noConfusion hdi
               have h4 := hq.2.2.2.2.2.1 i hdi; simp only [hn1, hn2, ite_false, add_zero] at h4
               exact (mul_eq_zero.mp h4).resolve_left (of_decide_eq_true hdi).2,
             by rw [hq.2.2.2.2.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hdi : isDrop x i = true
                · by_cases hi : i = idrop
                  · subst hi; simp [maskDel, hAid0]
                  · simp [maskDel, hdi, hi]
                · have hdi' := Bool.eq_false_iff.mpr hdi
                  by_cases hxi : x i = 0
                  · have hp0 : xPrev x i = 0 := by by_contra hp; exact hdi (decide_eq_true ⟨hxi, hp⟩)
                    simp [maskDel, hdi', hp0]
                  · simp [maskDel, hdi', hq.1 i hxi]⟩
          (mkS0 ⟨hmk_s q.val.1 q.val.2.2.2, hS0⟩ (fun hf => by simp [hmk_s, hf])
            (fun hf => by simp [hmk_s, hf, show ¬(k + 1 < k) by omega]),
           ⟨pDC, ⟨⟨q.val.2.2.1, hU⟩, by have h4 := hq.2.2.2.2.2.1 idrop hdid; rw [hrhs_id] at h4; exact h4.symm⟩⟩),
        invFun := fun p =>
          let s := p.1.val.val; let dc := p.2.1.val; let U := p.2.2.val.val
          let A : Fin 5 → K := fun i =>
            if maskDel i then dc.1 i else if i = h1 then s ⟨k, by omega⟩ else if i = h2 then s ⟨k + 1, by omega⟩ else 0
          let T : Fin k → K := fun j => s j.castSucc.castSucc
          have hlk := (hlk_false U).mp p.2.2.val.property
          have hAid0 : A idrop = 0 := by
            simp only [A, maskDel, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
            rcases hidrop with rfl | rfl
            · simp only [ite_true]; exact hS0_1 p.1 hfid
            · simp only [h12.symm, ite_false, ite_true]; exact hS0_2 p.1 hfid
          have hAx : ∀ i, x i ≠ 0 → A i = 0 := fun i hxi => by
            have hnd : isDrop x i = false := decide_eq_false fun h => hxi h.1
            have hnf : isFree x i = false := decide_eq_false fun h => hxi h.1
            simp only [A, maskDel, hnd, Bool.false_and, Bool.false_eq_true, ite_false]
            split_ifs with hi1 hi2
            · subst hi1; exact hS0_1 p.1 hnf
            · subst hi2; exact hS0_2 p.1 hnf
            · rfl
          have hmk_s_eq : hmk_s A T = s := by
            ext j; by_cases hj : j.val < k
            · simp [hmk_s, T, hj]
            · by_cases hjk : j.val = k
              · rw [(Fin.ext hjk : j = ⟨k, by omega⟩)]; simp only [hmk_s, lt_self_iff_false, dite_false, ite_true]
                cases hf1 : isFree x h1
                · exact (hS0_1 p.1 hf1).symm
                · have hnd1 : isDrop x h1 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf1).2
                  simp [A, maskDel, hnd1]
              · have hjk1 : j.val = k + 1 := by have := j.isLt; omega
                rw [(Fin.ext hjk1 : j = ⟨k + 1, by omega⟩)]
                simp only [hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega, ite_false]
                cases hf2 : isFree x h2
                · exact (hS0_2 p.1 hf2).symm
                · have hnd2 : isDrop x h2 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf2).2
                  simp [A, maskDel, hnd2, h12.symm]
          mkDR (A, dc.2, U, T) hAx
            (fun i hf hn1 hn2 => by
              have hnd : isDrop x i = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf).2
              simp [A, maskDel, hnd, hn1, hn2])
            hlk.1
            (fun r => by
              dsimp only; rw [hcond4_eq A T r hAx, hmk_s_eq, hAid0, zero_mul, add_zero]
              exact congrFun (LinearMap.mem_ker.mp p.1.val.property) r)
            ((hU_free_iff U).mpr ⟨hlk.2.1, hlk.2.2⟩)
            (fun i hdi => by
              dsimp only; by_cases hi : i = idrop
              · subst hi; rw [hrhs_id]; exact p.2.2.property.symm
              · have hm : maskDel i = true := by simp [maskDel, hdi, hi]
                have hn1 : i ≠ h1 := fun h => by rw [h, hoth_nd h1 (Or.inl rfl) (h ▸ hi)] at hdi; exact Bool.noConfusion hdi
                have hn2 : i ≠ h2 := fun h => by rw [h, hoth_nd h2 (Or.inr rfl) (h ▸ hi)] at hdi; exact Bool.noConfusion hdi
                simp [dc, hn1, hn2, p.2.1.property.2.1 i hm])
            (by dsimp only; rw [p.2.1.property.2.2]; refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hm : maskDel i = true
                · simp [A, dc, hm]
                · have hm' := Bool.eq_false_iff.mpr hm
                  rw [p.2.1.property.1 i hm', mul_zero, zero_smul]
                  by_cases hi : i = idrop
                  · subst hi; rw [hAid0, mul_zero, zero_smul]
                  · by_cases hi1 : i = h1
                    · subst hi1; cases hf1 : isFree x h1
                      · simp [A, s, hm', hS0_1 p.1 hf1]
                      · simp [(of_decide_eq_true hf1).2]
                    · by_cases hi2 : i = h2
                      · subst hi2; cases hf2 : isFree x h2
                        · simp [A, s, hm', hi1, hS0_2 p.1 hf2]
                        · simp [(of_decide_eq_true hf2).2]
                      · simp [A, hm', hi1, hi2]),
        left_inv := fun q => Subtype.ext (by
          have hq := hDR_prop q; rcases q with ⟨⟨A, R, U, T⟩, _⟩
          have hAid0 : A idrop = 0 := by
            by_contra hne
            have hM : M0 *ᵥ (-(A idrop) • hmk_s A T) = v := by
              ext r; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              have h4 := hq.2.2.2.1 r; rw [hcond4_eq A T r hq.1] at h4
              have hsq := mul_self_of_ne_zero _ hne; linear_combination -(A idrop) * h4 + v r * hsq
            exact hnot ⟨_, hM⟩
          refine Prod.ext (by
            ext i; by_cases hm : maskDel i = true
            · simp [mkDR, hm]
            · have hm' := Bool.eq_false_iff.mpr hm
              simp only [mkDR, mkS0, hm', Bool.false_eq_true, ite_false]
              by_cases hi : i = idrop
              · subst hi; rcases hidrop with rfl | rfl
                · simp [hmk_s, hfid, hAid0]
                · simp [hmk_s, hfid, hAid0, h12.symm, show ¬(k + 1 < k) by omega]
              · have hdi' : isDrop x i = false := by
                  by_contra h; exact hm (by simp [maskDel, Bool.eq_true_of_not_eq_false h, hi])
                by_cases hi1 : i = h1
                · subst hi1; simp only [ite_true, hmk_s, lt_self_iff_false, dite_false]
                  cases hf1 : isFree x h1
                  · exact (hA_zero_of_not_free_drop A hq.1 h1 hf1 hdi').symm
                  · rfl
                · by_cases hi2 : i = h2
                  · subst hi2; simp only [hi1, ite_false, ite_true, hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega]
                    cases hf2 : isFree x h2
                    · exact (hA_zero_of_not_free_drop A hq.1 h2 hf2 hdi').symm
                    · rfl
                  · simp only [hi1, hi2, ite_false]
                    by_cases hxi : x i = 0
                    · have hfi : isFree x i = true := by
                        have := hzero_iff i; rw [decide_eq_true hxi, hdi', Bool.or_false] at this; exact this.symm
                      exact (hq.2.1 i hfi hi1 hi2).symm
                    · exact (hq.1 i hxi).symm)
            (Prod.ext rfl (Prod.ext rfl (by ext j; simp [mkDR, mkS0, hmk_s, j.isLt])))),
        right_inv := fun ⟨p1, ⟨⟨⟨Ad, R⟩, hAd⟩, ⟨⟨U, hU⟩, hUv⟩⟩⟩ => Prod.ext
          (Subtype.ext (Subtype.ext (by
            have hs1 := hS0_1 p1; have hs2 := hS0_2 p1; rcases p1 with ⟨⟨s, hs⟩, _, _⟩
            ext j; by_cases hj : j.val < k
            · simp [mkDR, mkS0, hmk_s, hj]
            · by_cases hjk : j.val = k
              · rw [(Fin.ext hjk : j = ⟨k, by omega⟩)]; simp only [mkDR, mkS0, hmk_s, lt_self_iff_false, dite_false, ite_true]
                cases hf1 : isFree x h1
                · exact (hs1 hf1).symm
                · have hnd1 : isDrop x h1 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf1).2
                  simp [maskDel, hnd1]
              · have hjk1 : j.val = k + 1 := by have := j.isLt; omega
                rw [(Fin.ext hjk1 : j = ⟨k + 1, by omega⟩)]
                simp only [mkDR, mkS0, hmk_s, show ¬(k + 1 < k) by omega, dite_false, show k + 1 ≠ k by omega, ite_false]
                cases hf2 : isFree x h2
                · exact (hs2 hf2).symm
                · have hnd2 : isDrop x h2 = false := decide_eq_false fun h => h.2 (of_decide_eq_true hf2).2
                  simp [maskDel, hnd2, h12.symm])))
          (Sigma.ext (Subtype.ext (Prod.ext (by
            ext i; by_cases hm : maskDel i = true
            · simp [mkDR, hm]
            · simp only [mkDR, Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ite_false]
              exact (hAd.1 i (Bool.eq_false_iff.mpr hm)).symm) rfl)) (heq_of_eq rfl)) }
    refine ⟨hP9Q, ?_⟩
    let : Fintype (DropCoreMask P x y maskDel) := Fintype.ofFinite _
    let : ∀ p, Fintype (Fib p) := fun _ => Fintype.ofFinite _
    have hsig := card_sigma_mul (α := DropCoreMask P x y maskDel) (β := Fib)
      (fun p => card_leftKer_fiber_of_not_mem_range M0 v hnot _)
    calc 3 * Nat.card (DropRed P Q X y)
        = Nat.card (S0Type Q X) * (3 * Nat.card (Σ p : DropCoreMask P x y maskDel, Fib p)) := by
          rw [Nat.card_congr e, Nat.card_prod]; ring
      _ = Nat.card (S0Type Q X) * (Nat.card (DropCoreMask P x y maskDel) * Nat.card (leftKer M0)) := by rw [hsig]
      _ = Nat.card (S0Type Q X) * Nat.card (leftKer M0) * Nat.card (DropCoreMask P x y maskDel) := by ring
      _ = _ := by rw [hS0_card]

theorem sum_y_aug_ray {k : ℕ} (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4) (Q : AugParams k) (ir : Fin 40) :
    (∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (xExt (ray4 ir), y))) =
      (wRay (zCount (P.d 3)) (zCount (P.d 4)) ir - mRay Q.h0 (zCount (P.d 3)) (zCount (P.d 4)) ir) * Pmul Q (ray4 ir) +
      mRay Q.h0 (zCount (P.d 3)) (zCount (P.d 4)) ir * Qmul Q (ray4 ir) := by
  set X := ray4 ir; set x := xExt X; set z4 := zCount (P.d 3); set z5 := zCount (P.d 4)
  set h1 := Q.h0.castSucc; set h2 := Q.h0.succ; set u := 9 ^ (zeroCount x - 1)
  have hpr := ray4_drop_props ir; have hat := ray4_att_props ir Q.h0
  dsimp only at hpr hat
  have hXdef : ray4 ir = X := rfl; have hxdef : xExt X = x := rfl
  have h1def : Q.h0.castSucc = h1 := rfl; have h2def : Q.h0.succ = h2 := rfl
  rw [hXdef, hxdef] at hpr; rw [hXdef, hxdef, h1def, h2def] at hat
  have hnotboth := hat.1
  have hrad := fun y => rad_drop_card_eq P Q ir y
  have hcore := fun y => dropRed_card_core P Q ir y
  dsimp only at hrad hcore
  simp_rw [hXdef, hxdef, h1def, h2def] at hrad hcore
  have hd_ne : ∀ d : Fin 5, d ≠ 0 → P.d d ≠ 0 := fun d hd0 => by
    fin_cases d
    · exact absurd rfl hd0
    · exact compat5_ne_left hV.2.1
    · exact compat5_ne_left hV.2.2.2
    · exact compat5_ne_right hV.2.1
    · exact compat5_ne_right hV.2.2.2
  have hzVal : ∀ d : Fin 5, d ≠ 0 → zVal5 z4 z5 d = zCount (P.d d) := fun d hd0 => by
    fin_cases d <;> simp [zVal5, hz1, hz2, z4, z5] at hd0 ⊢
  have hcompat_pair : dropCount x = 2 → Compat5 (P.d (firstDrop x)) (P.d (lastDrop x)) := fun h2d => by
    rcases hpr.2.2.2.2.2.2.2.1 h2d with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩ <;> rw [h1e, h2e]
    · exact hV.2.1
    · exact hV.2.2.1
    · exact hV.2.2.2
  have hpow1 : dropCount x = 1 → 3 ^ (zeroCount x - 1) * 3 ^ freeCount x = u := fun h1d => by
    have hfc : freeCount x = zeroCount x - 1 := by have := hpr.2.2.1; omega
    change _ = 9 ^ (zeroCount x - 1)
    rw [hfc, ← pow_add, show zeroCount x - 1 + (zeroCount x - 1) = 2 * (zeroCount x - 1) by omega, pow_mul]; norm_num
  have hpow2 : dropCount x = 2 → 3 * (3 ^ (zeroCount x - 1) * 3 ^ freeCount x) = u := fun h2d => by
    have hfc : freeCount x = zeroCount x - 2 := by have := hpr.2.2.1; omega
    have hzc : 2 ≤ zeroCount x := by have := hpr.2.2.1; omega
    change _ = 9 ^ (zeroCount x - 1)
    rw [hfc, ← mul_assoc, ← pow_succ', ← pow_add, show zeroCount x - 1 + 1 + (zeroCount x - 2) = 2 * (zeroCount x - 1) by omega, pow_mul]; norm_num
  have hsum_b1 : ∀ d : Fin 5, d ≠ 0 → (∑ y : Fin 3 → K, Nat.card (Border1 y (P.d d))) = 107 + 16 * zCount (P.d d) := fun d hd0 => by
    have hpt : ∀ y : Fin 3 → K, Nat.card (Border1 y (P.d d)) =
        (if y = 0 then 81 else 1) + 8 * (if y ≠ 0 ∧ P.d d ⬝ᵥ g5 y = 0 then 1 else 0) := fun y => by
      by_cases hy : y = 0
      · subst hy; rw [(card_border1_y_zero_ne (P.d d) (hd_ne d hd0)).1]; simp
      · by_cases hg : P.d d ⬝ᵥ g5 y = 0
        · rw [(card_border1_y_ne_zero_zero y hy (P.d d) hg).1]; simp [hy, hg]
        · rw [(card_border1_y_ne_zero_ne y hy (P.d d) hg).1]; simp [hy, hg]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_y_const_ite]
    rw [sum_y_ind_even (fun y => P.d d ⬝ᵥ g5 y = 0) (fun y => by simp [g5_neg])]; unfold zCount; ring
  have hsum_b2 : ∀ h2d : dropCount x = 2,
      (∑ y : Fin 3 → K, Nat.card (Border2 y (P.d (firstDrop x)) (P.d (lastDrop x)))) = 105 := fun h2d => by
    have hpt : ∀ y : Fin 3 → K, Nat.card (Border2 y (P.d (firstDrop x)) (P.d (lastDrop x))) = if y = 0 then 27 else 3 := fun y => by
      by_cases hy : y = 0
      · subst hy; exact card_border2_y_zero (hcompat_pair h2d)
      · rw [ite_eq_right hy]; exact card_border2_y_ne_zero (hcompat_pair h2d) y hy
    simp_rw [hpt, sum_y_const_ite]
  have hsum_core : (∑ y : Fin 3 → K, 3 ^ (zeroCount x - 1) * 3 ^ freeCount x * Nat.card (DropCoreMask P x y (isDrop x))) = wRay z4 z5 ir := by
    rw [← Finset.mul_sum]; unfold wRay; dsimp only; rw [hXdef, hxdef]
    rcases (by have := hpr.1; have := hpr.2.1; omega : dropCount x = 1 ∨ dropCount x = 2) with h1d | h2d
    · rw [ite_eq_right (by omega : dropCount x ≠ 2), hpow1 h1d, mul_comm u]
      refine congrArg (· * u) ?_
      have hfd := hpr.2.2.2.1; have hfd0 := hpr.2.2.2.2.1
      rw [Finset.sum_congr rfl fun y _ => card_dropCoreMask_one P x y (isDrop x) (firstDrop x) (of_decide_eq_true hfd).2
        (fun i => ⟨hpr.2.2.2.2.2.1 h1d i, fun h => h ▸ hfd⟩), hsum_b1 (firstDrop x) hfd0, hzVal (firstDrop x) hfd0]
    · rw [ite_eq_left h2d]
      have h2s := hpr.2.2.2.2.2.2.1 h2d
      have hsc : (∑ y : Fin 3 → K, Nat.card (DropCoreMask P x y (isDrop x))) = 105 := by
        rw [Finset.sum_congr rfl fun y _ => card_dropCoreMask_two P x y (isDrop x) (firstDrop x) (lastDrop x)
          (ne_of_lt h2s.2.1) (of_decide_eq_true hpr.2.2.2.1).2 (of_decide_eq_true h2s.1).2
          (fun i => ⟨h2s.2.2 i, fun h => h.elim (fun e => e ▸ hpr.2.2.2.1) (fun e => e ▸ h2s.1)⟩), hsum_b2 h2d]
      rw [hsc]; have hp2 := hpow2 h2d; change _ = 35 * u; omega
  have hfc_eq : ∀ a : ℕ, 3 ^ (zeroCount x - 1) * 3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
      (3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)) * a) =
      3 ^ (zeroCount x - 1) * 3 ^ freeCount x * a := fun a => by
    have hpow : 3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
        3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)) = 3 ^ freeCount x := by
      rw [← pow_add, hat.2]
    calc _ = 3 ^ (zeroCount x - 1) * (3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
          3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0))) * a := by ring
      _ = _ := by rw [hpow]
  have hcontrib0 : ∀ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (x, y)) =
      Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y))) := fun y => by simp [Orthog.contribution]
  simp_rw [hcontrib0]
  by_cases hnd : isDrop x h1 = false ∧ isDrop x h2 = false
  · have hm0 : mRay Q.h0 z4 z5 ir = 0 := by
      unfold mRay isAtt; dsimp only; rw [hXdef, hxdef, h1def, h2def]
      have hna : ∀ d : Fin 5, isDrop x d = true → decide (d = h1 ∨ d = h2) = false := fun d hdd =>
        decide_eq_false fun h => h.elim (fun e => by rw [e, hnd.1] at hdd; exact Bool.noConfusion hdd)
          (fun e => by rw [e, hnd.2] at hdd; exact Bool.noConfusion hdd)
      by_cases h2d : dropCount x = 2
      · rw [ite_eq_left h2d, hna _ hpr.2.2.2.1, hna _ (hpr.2.2.2.2.2.2.1 h2d).1]; rfl
      · rw [ite_eq_right h2d, hna _ hpr.2.2.2.1]; rfl
    rw [hm0, Nat.sub_zero, zero_mul, add_zero, ← hsum_core, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))
        = 3 ^ (zeroCount x - 1) * 3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
            (3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)) * (Pmul Q X * Nat.card (DropCoreMask P x y (isDrop x)))) := by
          rw [hrad y, (hcore y).1 hnd]; ring
      _ = _ := by rw [hfc_eq]; ring
  · have hex : ∃ idrop : Fin 5, (idrop = h1 ∨ idrop = h2) ∧ isDrop x idrop = true := by
      by_cases hd1 : isDrop x h1 = true
      · exact ⟨h1, Or.inl rfl, hd1⟩
      · by_cases hd2 : isDrop x h2 = true
        · exact ⟨h2, Or.inr rfl, hd2⟩
        · exact absurd ⟨Bool.eq_false_iff.mpr hd1, Bool.eq_false_iff.mpr hd2⟩ hnd
    obtain ⟨idrop, hidrop, hdid⟩ := hex
    let v : Fin k → K := if idrop = h1 then fun r => Q.L r ⬝ᵥ X else fun r => Q.M r ⬝ᵥ X
    by_cases hmem : ∃ s0 : Fin (k + 2) → K, augMat Q false X *ᵥ s0 = v
    · have hQP := (((hcore 0).2 idrop hidrop hdid).1 hmem).1
      rw [hQP, ← add_mul, Nat.sub_add_cancel (mRay_le_wRay Q.h0 (zCount_le_13 _) (zCount_le_13 _) ir), ← hsum_core, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))
          = 3 ^ (zeroCount x - 1) * 3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
              (3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)) * (Pmul Q X * Nat.card (DropCoreMask P x y (isDrop x)))) := by
            rw [hrad y, (((hcore y).2 idrop hidrop hdid).1 hmem).2]; ring
        _ = _ := by rw [hfc_eq]; ring
    · have hP9Q := (((hcore 0).2 idrop hidrop hdid).2 hmem).1
      have h3rad : ∀ y : Fin 3 → K,
          3 * Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y))) =
            3 ^ (zeroCount x - 1) * 3 ^ freeCount x * Pmul Q X *
              Nat.card (DropCoreMask P x y (fun i => isDrop x i && decide (i ≠ idrop))) := fun y => by
        have h3 := (((hcore y).2 idrop hidrop hdid).2 hmem).2
        calc 3 * Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))
            = 3 ^ (zeroCount x - 1) * 3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
                (3 ^ ((if isFree x h1 then 1 else 0) + (if isFree x h2 then 1 else 0)) *
                  (Pmul Q X * Nat.card (DropCoreMask P x y (fun i => isDrop x i && decide (i ≠ idrop))))) := by
              have hr := hrad y; calc 3 * Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))
                  = 3 ^ (zeroCount x - 1) * 3 ^ Fintype.card {i : Fin 5 // isFree x i = true ∧ i ≠ h1 ∧ i ≠ h2} *
                      (3 * Nat.card (DropRed P Q X y)) := by rw [hr]; ring
                _ = _ := by rw [h3]; ring
          _ = _ := by rw [hfc_eq]; ring
      have hsum3 : 3 * (∑ y : Fin 3 → K, Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))) =
          3 ^ (zeroCount x - 1) * 3 ^ freeCount x * Pmul Q X *
            ∑ y : Fin 3 → K, Nat.card (DropCoreMask P x y (fun i => isDrop x i && decide (i ≠ idrop))) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => h3rad y
      have hatt_id : isAtt Q.h0 idrop = true := decide_eq_true hidrop
      rcases (by have := hpr.1; have := hpr.2.1; omega : dropCount x = 1 ∨ dropCount x = 2) with h1d | h2d
      · have hid_eq : idrop = firstDrop x := hpr.2.2.2.2.2.1 h1d idrop hdid
        have hm0 : ∀ i : Fin 5, (isDrop x i && decide (i ≠ idrop)) = false := fun i => by
          by_cases hdi : isDrop x i = true
          · rw [hpr.2.2.2.2.2.1 h1d i hdi, ← hid_eq]; simp
          · simp [Bool.eq_false_iff.mpr hdi]
        have hdel : (∑ y : Fin 3 → K, Nat.card (DropCoreMask P x y (fun i => isDrop x i && decide (i ≠ idrop)))) = 321 := by
          rw [Finset.sum_congr rfl fun y _ => card_dropCoreMask_zero P x y _ hm0, sum_y_const_ite]
        rw [hdel, hpow1 h1d] at hsum3
        unfold wRay mRay; dsimp only; rw [hXdef, hxdef]
        have hnd2 : dropCount x ≠ 2 := by omega
        rw [ite_eq_right hnd2, ite_eq_right hnd2, ← hid_eq, hatt_id, ite_eq_left rfl]
        have hzle : zVal5 z4 z5 idrop ≤ 13 := by
          rw [hzVal idrop (hid_eq ▸ hpr.2.2.2.2.1)]; exact zCount_le_13 _
        have hsub : (107 + 16 * zVal5 z4 z5 idrop) * u - 18 * zVal5 z4 z5 idrop * u = (107 - 2 * zVal5 z4 z5 idrop) * u := by
          rw [← Nat.sub_mul]; exact congrArg (· * u) (by omega)
        change _ = ((107 + 16 * zVal5 z4 z5 idrop) * u - 18 * zVal5 z4 z5 idrop * u) * Pmul Q X +
          18 * zVal5 z4 z5 idrop * u * Qmul Q X
        rw [hsub]
        have hmul3 : 3 * ((107 - 2 * zVal5 z4 z5 idrop) * u * Pmul Q X + 18 * zVal5 z4 z5 idrop * u * Qmul Q X) =
            u * Pmul Q X * 321 := by
          rw [hP9Q]; generalize zVal5 z4 z5 idrop = zv at hzle ⊢
          have h3 : 3 * ((107 - 2 * zv) * 9 + 18 * zv) = 9 * 321 := by omega
          calc 3 * ((107 - 2 * zv) * u * (9 * Qmul Q X) + 18 * zv * u * Qmul Q X)
              = (3 * ((107 - 2 * zv) * 9 + 18 * zv)) * (u * Qmul Q X) := by ring
            _ = (9 * 321) * (u * Qmul Q X) := by rw [h3]
            _ = u * (9 * Qmul Q X) * 321 := by ring
        exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (hsum3.trans hmul3.symm)
      · have h2s := hpr.2.2.2.2.2.2.1 h2d
        have hne_fl : firstDrop x ≠ lastDrop x := ne_of_lt h2s.2.1
        have hcases : (idrop = firstDrop x ∧ isAtt Q.h0 (firstDrop x) = true) ∨
            (idrop = lastDrop x ∧ isAtt Q.h0 (firstDrop x) = false ∧ isAtt Q.h0 (lastDrop x) = true) := by
          rcases h2s.2.2 idrop hdid with heq | heq
          · exact Or.inl ⟨heq, heq ▸ hatt_id⟩
          · refine Or.inr ⟨heq, ?_, heq ▸ hatt_id⟩
            refine decide_eq_false fun h => ?_
            rcases h with hf1 | hf2
            · rw [h1def] at hf1
              rcases hidrop with h1e | h2e
              · exact hne_fl (hf1.trans (heq ▸ h1e).symm)
              · exact hnotboth ⟨hf1 ▸ hpr.2.2.2.1, h2e ▸ hdid⟩
            · rw [h2def] at hf2
              rcases hidrop with h1e | h2e
              · exact hnotboth ⟨h1e ▸ hdid, hf2 ▸ hpr.2.2.2.1⟩
              · exact hne_fl (hf2.trans (heq ▸ h2e).symm)
        have hsolve_double : ∀ (iother : Fin 5), iother ≠ 0 → isDrop x iother = true → idrop ≠ iother →
            (∀ i, (isDrop x i && decide (i ≠ idrop)) = true ↔ i = iother) →
            (∑ y : Fin 3 → K, Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))) =
              (35 * u - (26 - 2 * zVal5 z4 z5 iother) * u) * Pmul Q X + (26 - 2 * zVal5 z4 z5 iother) * u * Qmul Q X :=
          fun iother ho0 hdo hneo hmask => by
            have hdel : (∑ y : Fin 3 → K, Nat.card (DropCoreMask P x y (fun i => isDrop x i && decide (i ≠ idrop)))) =
                107 + 16 * zVal5 z4 z5 iother := by
              rw [Finset.sum_congr rfl fun y _ => card_dropCoreMask_one P x y _ iother (of_decide_eq_true hdo).2 hmask,
                hsum_b1 iother ho0, hzVal iother ho0]
            rw [hdel] at hsum3
            have hp2 := hpow2 h2d
            have h9 : 9 * (∑ y : Fin 3 → K, Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y)))) =
                u * Pmul Q X * (107 + 16 * zVal5 z4 z5 iother) := by
              calc 9 * (∑ y : Fin 3 → K, Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y))))
                  = 3 * (3 * (∑ y : Fin 3 → K, Nat.card (Orthog.radical (B5Aug P Q) (dualOf (x, y))))) := by ring
                _ = 3 * (3 ^ (zeroCount x - 1) * 3 ^ freeCount x) * Pmul Q X * (107 + 16 * zVal5 z4 z5 iother) := by rw [hsum3]; ring
                _ = _ := by rw [hp2]
            have hzle : zVal5 z4 z5 iother ≤ 13 := by rw [hzVal iother ho0]; exact zCount_le_13 _
            have hsub : 35 * u - (26 - 2 * zVal5 z4 z5 iother) * u = (9 + 2 * zVal5 z4 z5 iother) * u := by
              rw [← Nat.sub_mul]; exact congrArg (· * u) (by omega)
            rw [hsub]
            have hmul9 : 9 * ((9 + 2 * zVal5 z4 z5 iother) * u * Pmul Q X + (26 - 2 * zVal5 z4 z5 iother) * u * Qmul Q X) =
                u * Pmul Q X * (107 + 16 * zVal5 z4 z5 iother) := by
              rw [hP9Q]; generalize zVal5 z4 z5 iother = zv at hzle ⊢
              have h9z : 9 * ((9 + 2 * zv) * 9 + (26 - 2 * zv)) = 9 * (107 + 16 * zv) := by omega
              calc 9 * ((9 + 2 * zv) * u * (9 * Qmul Q X) + (26 - 2 * zv) * u * Qmul Q X)
                  = (9 * ((9 + 2 * zv) * 9 + (26 - 2 * zv))) * (u * Qmul Q X) := by ring
                _ = (9 * (107 + 16 * zv)) * (u * Qmul Q X) := by rw [h9z]
                _ = u * (9 * Qmul Q X) * (107 + 16 * zv) := by ring
            exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9) (h9.trans hmul9.symm)
        unfold wRay mRay; dsimp only; rw [hXdef, hxdef]
        rw [ite_eq_left h2d, ite_eq_left h2d]
        rcases hcases with ⟨heq, ha1⟩ | ⟨heq, ha1, ha2⟩
        · rw [ha1, ite_eq_left rfl]
          have ho0 : lastDrop x ≠ 0 := fun h => by have := h2s.2.1; rw [h] at this; exact absurd this (Fin.not_lt_zero _)
          exact hsolve_double (lastDrop x) ho0 h2s.1 (heq ▸ hne_fl) fun i => by
            constructor
            · intro hm; have h1' := (Bool.and_eq_true _ _).mp hm
              rcases h2s.2.2 i h1'.1 with rfl | rfl
              · exact absurd heq.symm (of_decide_eq_true h1'.2)
              · rfl
            · rintro rfl; simp [h2s.1, heq, hne_fl.symm]
        · rw [ha1, ite_eq_right Bool.false_ne_true, ha2, ite_eq_left rfl]
          exact hsolve_double (firstDrop x) hpr.2.2.2.2.1 hpr.2.2.2.1 (heq ▸ hne_fl.symm) fun i => by
            constructor
            · intro hm; have h1' := (Bool.and_eq_true _ _).mp hm
              rcases h2s.2.2 i h1'.1 with rfl | rfl
              · rfl
              · exact absurd heq.symm (of_decide_eq_true h1'.2)
            · rintro rfl; simp [hpr.2.2.2.1, heq, hne_fl]

private theorem sum_x4_zero_nonzero {k : ℕ} (P : Params5) (Q : AugParams k) (a : K) :
    (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then
      ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y)) else 0) =
    2 * ∑ ir : Fin 40, ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (xExt (ray4 ir), y)) := by
  let f (x : Fin 5 → K) : ℕ := ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y))
  have hfneg : ∀ x, f (-x) = f x := fun x =>
    (Fintype.sum_equiv (Equiv.neg (Fin 3 → K))
      (fun y => Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y)))
      (fun y => Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (-x, y)))
      fun y => (contribution_neg P Q a (x, y)).symm).symm
  let e : {x : Fin 5 → K // x 4 = 0 ∧ x ≠ 0} ≃ {X : Fin 4 → K // X ≠ 0} :=
    { toFun := fun x => ⟨xHead x.val, fun h0 => x.property.2 (by rw [← xExt_xHead x.property.1, h0]; ext i; simp [xExt])⟩,
      invFun := fun X => ⟨xExt X.val, xExt_last X.val, fun h0 => X.property (by rw [← xHead_xExt X.val, h0]; rfl)⟩,
      left_inv := fun x => Subtype.ext (xExt_xHead x.property.1), right_inv := fun X => Subtype.ext (xHead_xExt X.val) }
  have h1 : (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then f x else 0) = ∑ x : {x : Fin 5 → K // x 4 = 0 ∧ x ≠ 0}, f x.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin 5 → K => x 4 = 0 ∧ x ≠ 0) (fun _ => by simp), Finset.sum_filter]
  rw [h1, ← Fintype.sum_equiv (equivNonzero4.trans e.symm) (fun p => f (e.symm (equivNonzero4 p)).val) (fun x => f x.val) (fun _ => rfl),
    Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, equivNonzero4, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false]
  have hneg_ext : ∀ ir : Fin 40, xExt (-ray4 ir) = -xExt (ray4 ir) := fun ir => by
    ext i; by_cases h : i.val < 4 <;> simp [xExt, h]
  simp only [e, Equiv.symm, Equiv.coe_fn_mk, hneg_ext, hfneg, two_mul]
  rfl

private theorem mass_split3 {k : ℕ} (P : Params5) (Q : AugParams k) (a : K) :
    Orthog.mass (B5Aug P Q) (h5Aug P k) a =
      (∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (0, y))) +
      (∑ x : Fin 5 → K, if x 4 ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y)) else 0) +
      (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y)) else 0) := by
  rw [Orthog.mass_reindex dualOf, Fintype.sum_prod_type]
  let f (x : Fin 5 → K) : ℕ := ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y))
  have hpt : ∀ x : Fin 5 → K, f x = (if x = 0 then f x else 0) + (if x 4 ≠ 0 then f x else 0) + (if x 4 = 0 ∧ x ≠ 0 then f x else 0) := fun x => by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hx4 : x 4 = 0 <;> simp [hx0, hx4]
  change (∑ x : Fin 5 → K, f x) = _
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : Fin 5 → K) f, ite_eq_left (Finset.mem_univ _)]

theorem mass0_aug5 {k : ℕ} (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4) (Q : AugParams k) :
    Orthog.mass (B5Aug P Q) (h5Aug P k) 0 + 2 * W0 (zCount (P.d 3)) (zCount (P.d 4)) =
      Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0 + (9 ^ k - 1) * 59049 * (755 + 16 * kappa P) +
      2 * Rsum Q (zCount (P.d 3)) (zCount (P.d 4)) := by
  rw [mass_split3 P Q 0, mass_split3 P augZero 0]
  have h1 : (∑ x : Fin 5 → K, if x 4 ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (x, y)) else 0) =
      ∑ x : Fin 5 → K, if x 4 ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (x, y)) else 0 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases hx4 : x 4 = 0
      · rw [ite_eq_right (not_not.mpr hx4), ite_eq_right (not_not.mpr hx4)]
      · rw [ite_eq_left hx4, ite_eq_left hx4]; exact Finset.sum_congr rfl fun y _ => contrib_aug_x4_ne P Q 0 x hx4 y
  have h2 : (∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (0, y))) =
      9 ^ k * (59049 * (755 + 16 * kappa P)) := by
    rw [Finset.sum_congr rfl fun y _ => contrib_aug_x_zero P Q 0 y, ← Finset.mul_sum, sum_base_x_zero_0]
  have h3Q : (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (x, y)) else 0) =
      2 * Rsum Q (zCount (P.d 3)) (zCount (P.d 4)) := by
    rw [sum_x4_zero_nonzero]; refine congrArg (2 * ·) (Finset.sum_congr rfl fun ir _ => sum_y_aug_ray P hV hz1 hz2 Q ir)
  have h30 : (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (x, y)) else 0) =
      2 * W0 (zCount (P.d 3)) (zCount (P.d 4)) := by
    rw [sum_x4_zero_nonzero, ← Rsum_augZero (zCount_le_13 (P.d 3)) (zCount_le_13 (P.d 4))]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun ir _ => sum_y_aug_ray P hV hz1 hz2 augZero ir)
  have h9ge : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by norm_num)
  rw [h1, h2, h3Q, h30, sum_base_x_zero_0]
  zify [h9ge]; ring

theorem mass0_aug5_int {k : ℕ} (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4) (Q : AugParams k) (D : ℤ)
    (hD : 24 * D + 9 * (W0 (zCount (P.d 3)) (zCount (P.d 4)) : ℤ) = (Rsum Q (zCount (P.d 3)) (zCount (P.d 4)) : ℤ)) :
    (Orthog.mass (B5Aug P Q) (h5Aug P k) 0 : ℤ) =
      (Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0 : ℤ) +
      ((9 ^ k - 1) * 59049 * (755 + 16 * kappa P) : ℕ) +
      16 * (W0 (zCount (P.d 3)) (zCount (P.d 4)) : ℤ) + 48 * D := by
  have hm := mass0_aug5 P hV hz1 hz2 Q
  zify at hm; push_cast; linarith

theorem mass1_aug5 {k : ℕ} (P : Params5) (Q : AugParams k) {J0 : ℕ}
    (hJ0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 1 + 18 * J0 = Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0) :
    Orthog.mass (B5Aug P Q) (h5Aug P k) 1 + 18 * (J0 + (9 ^ k - 1) * 59049 * u0 P) =
      Orthog.mass (B5Aug P Q) (h5Aug P k) 0 := by
  rw [mass_split3 P Q 1, mass_split3 P Q 0]
  rw [mass_split3 P augZero 1, mass_split3 P augZero 0] at hJ0
  have h1a : ∀ a : K, (∑ x : Fin 5 → K, if x 4 ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (x, y)) else 0) =
      ∑ x : Fin 5 → K, if x 4 ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) a (dualOf (x, y)) else 0 := fun a =>
    Finset.sum_congr rfl fun x _ => by
      by_cases hx4 : x 4 = 0
      · rw [ite_eq_right (not_not.mpr hx4), ite_eq_right (not_not.mpr hx4)]
      · rw [ite_eq_left hx4, ite_eq_left hx4]; exact Finset.sum_congr rfl fun y _ => contrib_aug_x4_ne P Q a x hx4 y
  have h2a : ∀ a : K, (∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) a (dualOf (0, y))) =
      9 ^ k * ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) a (dualOf (0, y)) := fun a => by
    rw [Finset.sum_congr rfl fun y _ => contrib_aug_x_zero P Q a y, ← Finset.mul_sum]
  have h3Q : (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 1 (dualOf (x, y)) else 0) =
      ∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P Q) (h5Aug P k) 0 (dualOf (x, y)) else 0 := by
    rw [sum_x4_zero_nonzero, sum_x4_zero_nonzero]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun ir _ => Finset.sum_congr rfl fun y _ => contrib1_eq_contrib0_of_ray P Q ir y)
  have h30 : (∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 1 (dualOf (x, y)) else 0) =
      ∑ x : Fin 5 → K, if x 4 = 0 ∧ x ≠ 0 then ∑ y : Fin 3 → K, Orthog.contribution (B5Aug P augZero) (h5Aug P 0) 0 (dualOf (x, y)) else 0 := by
    rw [sum_x4_zero_nonzero, sum_x4_zero_nonzero]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun ir _ => Finset.sum_congr rfl fun y _ => contrib1_eq_contrib0_of_ray P augZero ir y)
  have hx0_1 := sum_base_x_zero_1 P; have hx0_0 := sum_base_x_zero_0 P
  have h9ge : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by norm_num)
  rw [h1a 1, h1a 0, h2a 1, h2a 0, h3Q]; rw [h30] at hJ0
  zify [h9ge] at hJ0 hx0_1 hx0_0 ⊢; nlinarith

theorem hasCount_aug5_dPos {k : ℕ} (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4) (Q : AugParams k)
    {A0 J0 dPos : ℕ}
    (hA0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0 = A0)
    (hJ0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 1 + 18 * J0 = A0)
    (hdPos : Rsum Q (zCount (P.d 3)) (zCount (P.d 4)) = 24 * dPos)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {Ahat t : ℕ}
    (hAhat : Ahat + 2 * W0 (zCount (P.d 3)) (zCount (P.d 4)) =
      A0 + (9 ^ k - 1) * 59049 * (755 + 16 * kappa P) + 48 * dPos)
    (ht : t + 48 * f * (J0 + (9 ^ k - 1) * 59049 * u0 P) = m * Ahat) :
    HasCount t := by
  have hm0 := mass0_aug5 P hV hz1 hz2 Q
  rw [hA0, hdPos] at hm0
  have hA : Orthog.mass (B5Aug P Q) (h5Aug P k) 0 = Ahat := by omega
  have hJ : Orthog.mass (B5Aug P Q) (h5Aug P k) 1 + 18 * (J0 + (9 ^ k - 1) * 59049 * u0 P) = Ahat := by
    rw [← hA]; exact mass1_aug5 P Q (hA0 ▸ hJ0)
  exact hasCount_prime_aux_central (B5Aug P Q) (h5Aug P k) (B5Aug_alt P Q) (Or.inl (B5Aug_ne_zero P Q))
    m f hm hf hlt hq hA hJ ht

theorem hasCount_aug5 {k : ℕ} (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4) (Q : AugParams k)
    {A0 J0 : ℕ} (D : ℤ)
    (hA0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0 = A0)
    (hJ0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 1 + 18 * J0 = A0)
    (hD : 24 * D + 9 * (W0 (zCount (P.d 3)) (zCount (P.d 4)) : ℤ) = (Rsum Q (zCount (P.d 3)) (zCount (P.d 4)) : ℤ))
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {Ahat t : ℕ}
    (hAhat : (Ahat : ℤ) = (A0 : ℤ) + ((9 ^ k - 1) * 59049 * (755 + 16 * kappa P) : ℕ) +
      16 * (W0 (zCount (P.d 3)) (zCount (P.d 4)) : ℤ) + 48 * D)
    (ht : t + 48 * f * (J0 + (9 ^ k - 1) * 59049 * u0 P) = m * Ahat) :
    HasCount t := by
  have hm0 := mass0_aug5_int P hV hz1 hz2 Q D hD
  rw [hA0] at hm0
  have hA : Orthog.mass (B5Aug P Q) (h5Aug P k) 0 = Ahat := by omega
  have hJ : Orthog.mass (B5Aug P Q) (h5Aug P k) 1 + 18 * (J0 + (9 ^ k - 1) * 59049 * u0 P) = Ahat := by
    rw [← hA]; exact mass1_aug5 P Q (hA0 ▸ hJ0)
  exact hasCount_prime_aux_central (B5Aug P Q) (h5Aug P k) (B5Aug_alt P Q) (Or.inl (B5Aug_ne_zero P Q))
    m f hm hf hlt hq hA hJ ht

end OddSpectrum.Block5DAug
