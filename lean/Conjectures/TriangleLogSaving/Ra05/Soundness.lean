import Conjectures.TriangleLogSaving.Ra05.Cert


namespace Ra05Data

open Finset Ra05Graph Ra05Aux JG11 Conjectures.TriangleLogSaving.Rg01Aux

section Soundness

open scoped Classical

lemma pnVal_zero : pnVal pnZero = 0 := by simp [pnVal, pnZero]
lemma pnVal_ofNat (n : ℕ) : pnVal (pnOfNat n) = (n : ℤ) := by simp [pnVal, pnOfNat]
lemma pnVal_ofS (w : ℕ) : pnVal (pnOfS w) = unpackS w := by
  unfold pnVal pnOfS unpackS
  split_ifs <;> simp
lemma pnVal_add (a b : PN) : pnVal (pnAdd a b) = pnVal a + pnVal b := by
  simp [pnVal, pnAdd]; ring
lemma pnVal_sub (a b : PN) : pnVal (pnSub a b) = pnVal a - pnVal b := by
  simp [pnVal, pnSub]; ring
lemma pnVal_neg (a : PN) : pnVal (pnNeg a) = -pnVal a := by
  simp [pnVal, pnNeg]
lemma pnVal_mulN (k : ℕ) (a : PN) : pnVal (pnMulN k a) = (k : ℤ) * pnVal a := by
  simp [pnVal, pnMulN]; ring
lemma pnVal_mul (a b : PN) : pnVal (pnMul a b) = pnVal a * pnVal b := by
  simp [pnVal, pnMul]; ring
lemma pnSq_cast (a : PN) : (pnSq a : ℤ) = pnVal a ^ 2 := by
  unfold pnSq pnVal
  by_cases h : a.1 ≤ a.2
  · have hb : Nat.ble a.1 a.2 = true := Nat.ble_eq.mpr h
    rw [if_pos hb]
    have hsub : ((a.2 - a.1 : ℕ) : ℤ) = (a.2 : ℤ) - (a.1 : ℤ) := Int.ofNat_sub h
    push_cast [hsub]; ring
  · have hb : Nat.ble a.1 a.2 = false := by
      cases h' : Nat.ble a.1 a.2
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    rw [if_neg (by rw [hb]; decide)]
    have hle : a.2 ≤ a.1 := by omega
    have hsub : ((a.1 - a.2 : ℕ) : ℤ) = (a.1 : ℤ) - (a.2 : ℤ) := Int.ofNat_sub hle
    push_cast [hsub]; ring
lemma pnLt_sound {a b : PN} (h : pnLt a b = true) : pnVal a < pnVal b := by
  unfold pnLt at h
  have h' : a.1 + b.2 < b.1 + a.2 := Nat.blt_eq.mp h
  unfold pnVal; omega
lemma pnEqZ_sound {a : PN} (h : pnEqZ a = true) : pnVal a = 0 := by
  have h' : a.1 = a.2 := beq_iff_eq.mp h
  unfold pnVal; omega
lemma natAbsDiff_cast (a b : ℕ) : (natAbsDiff a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold natAbsDiff
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [if_pos hb, Int.ofNat_sub h, abs_of_nonpos (by omega)]; ring
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h') h
    rw [if_neg (by rw [hb]; decide), Int.ofNat_sub (by omega), abs_of_nonneg (by omega)]

lemma unpackU6_len : ∀ k m, (unpackU6 k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [unpackU6, unpackU6_len k (m / 64)]

lemma unpackU6_getD : ∀ k m j, j < k → (unpackU6 k m).getD j 0 = getU6 m j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, 0, _ => by simp [unpackU6, getU6]
  | k + 1, m, j + 1, hj => by
    simp only [unpackU6, List.getD_cons_succ]
    rw [unpackU6_getD k (m / 64) j (by omega)]
    simp only [getU6, div_pow_succ]

lemma unpackS16_len : ∀ k m, (unpackS16 k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [unpackS16, unpackS16_len k (m / 65536)]

lemma unpackS16_getD : ∀ k m j, j < k → pnVal ((unpackS16 k m).getD j pnZero) = getS16 m j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, 0, _ => by simp [unpackS16, getS16, pnVal_ofS]
  | k + 1, m, j + 1, hj => by
    simp only [unpackS16, List.getD_cons_succ]
    rw [unpackS16_getD k (m / 65536) j (by omega)]
    simp only [getS16, div_pow_succ]

lemma testBit_div_two_pow (m s t : ℕ) : (m / 2 ^ s).testBit t = m.testBit (t + s) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.testBit_succ, ih]
    congr 1; omega

lemma mod_two_eq_ite_testBit (m : ℕ) : m % 2 = if m.testBit 0 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.testBit_zero, h]

lemma div_pow_mod_two_eq (m j : ℕ) : (m / 2 ^ j) % 2 = if m.testBit j then 1 else 0 := by
  rw [mod_two_eq_ite_testBit, testBit_div_two_pow, zero_add]

lemma list_getD_map_div (L : List ℕ) (k i : ℕ) :
    (L.map (· / k)).getD i 0 = L.getD i 0 / k := by
  induction L generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

lemma chkIrreflGo_sound : ∀ (k s : ℕ) (L : List ℕ),
    chkIrreflGo k (L.map (· / 2 ^ s)) = true →
    ∀ i < k, (L.getD i 0).testBit (i + s) = false
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, s, [], h, _, _ => by simp [chkIrreflGo] at h
  | k + 1, s, x :: xs, h, i, hi => by
    simp only [List.map_cons, chkIrreflGo, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, zero_add]
      have h1 := h.1
      rw [div_pow_mod_two_eq] at h1
      cases ht : x.testBit s
      · rfl
      · simp [ht] at h1
    | succ i =>
      have hmap : (xs.map (· / 2 ^ s)).map (· / 2) = xs.map (· / 2 ^ (s + 1)) := by
        rw [List.map_map]; refine List.map_congr_left fun a _ => ?_
        simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ]
      rw [hmap] at h
      have ih := chkIrreflGo_sound k (s + 1) xs h.2 i (by omega)
      simp only [List.getD_cons_succ]
      rw [show i + 1 + s = i + (s + 1) by omega]
      exact ih

lemma chkSymRow_sound : ∀ (gi : ℕ) (s t : ℕ) (cur : List ℕ),
    chkSymRow (gi / 2 ^ t) (cur.map (· / 2 ^ s)) = true →
    ∀ j < cur.length, gi.testBit (j + t) = (cur.getD j 0).testBit s
  | _, _, _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | gi, s, t, y :: ys, h, j, hj => by
    simp only [List.map_cons, chkSymRow, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, zero_add]
      have h1 := h.1
      rw [div_pow_mod_two_eq, div_pow_mod_two_eq] at h1
      cases hgi : gi.testBit t <;> cases hy : y.testBit s <;> simp [hgi, hy] at h1 ⊢
    | succ j =>
      have hdiv : (gi / 2 ^ t) / 2 = gi / 2 ^ (t + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv] at h
      have ih := chkSymRow_sound gi s (t + 1) ys h.2 j (by simp at hj; omega)
      simp only [List.getD_cons_succ]
      rw [show j + 1 + t = j + (t + 1) by omega]
      exact ih

lemma chkSymRowsGo_sound : ∀ (k s : ℕ) (L cur : List ℕ),
    chkSymRowsGo k L (cur.map (· / 2 ^ s)) = true →
    ∀ i < k, ∀ j < cur.length, (L.getD i 0).testBit j = (cur.getD j 0).testBit (i + s)
  | 0, _, _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, s, [], _, h, _, _, _, _ => by simp [chkSymRowsGo] at h
  | k + 1, s, x :: xs, cur, h, i, hi, j, hj => by
    simp only [chkSymRowsGo, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, zero_add]
      have h0 := chkSymRow_sound x s 0 cur (by simpa using h.1) j hj
      simpa using h0
    | succ i =>
      have hmap : (cur.map (· / 2 ^ s)).map (· / 2) = cur.map (· / 2 ^ (s + 1)) := by
        rw [List.map_map]; refine List.map_congr_left fun a _ => ?_
        simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ]
      rw [hmap] at h
      have ih := chkSymRowsGo_sound k (s + 1) xs cur h.2 i (by omega) j hj
      simp only [List.getD_cons_succ]
      rw [show i + 1 + s = i + (s + 1) by omega]
      exact ih

lemma popAndGo_eq : ∀ (k a b acc : ℕ),
    popAndGo k a b acc = acc + ∑ t : Fin k, if a.testBit t.1 && b.testBit t.1 then 1 else 0
  | 0, _, _, acc => by simp [popAndGo]
  | k + 1, a, b, acc => by
    rw [popAndGo, popAndGo_eq k (a / 2) (b / 2), Fin.sum_univ_succ]
    have h0 : (a % 2) * (b % 2) = if a.testBit 0 && b.testBit 0 then 1 else 0 := by
      rw [mod_two_eq_ite_testBit a, mod_two_eq_ite_testBit b]
      cases a.testBit 0 <;> cases b.testBit 0 <;> simp
    rw [h0, add_assoc]
    congr 1; congr 1
    refine sum_congr rfl fun t _ => by
      simp only [Fin.val_succ, ← Nat.testBit_succ]

lemma sum_fin_list_cons {α β : Type*} [AddCommMonoid β] (x : α) (xs : List α) (f : ℕ → β) :
    ∑ i : Fin (x :: xs).length, f i.1 = f 0 + ∑ i : Fin xs.length, f (i.1 + 1) := by
  have h := Finset.sum_equiv (Fin.castOrderIso (List.length_cons (a := x) (as := xs))).toEquiv
    (s := univ) (t := univ) (f := fun i : Fin (x :: xs).length => f i.1)
    (g := fun i : Fin (xs.length + 1) => f i.1) (by simp) (fun i _ => rfl)
  rw [h, Fin.sum_univ_succ]; rfl

lemma dotBitsD1_eq : ∀ (ds : List ℕ) (gm s : ℕ),
    dotBitsD1 (gm / 2 ^ s) ds =
      ∑ j : Fin ds.length, if gm.testBit (j.1 + s) then 2 * ds.getD j.1 0 - 1 else 0
  | [], _, _ => by simp [dotBitsD1]
  | d :: ds, gm, s => by
    rw [dotBitsD1, sum_fin_list_cons (f := fun j => if gm.testBit (j + s) then 2 * (d :: ds).getD j 0 - 1 else 0)]
    have hdiv : (gm / 2 ^ s) / 2 = gm / 2 ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv, dotBitsD1_eq ds gm (s + 1)]
    have h0 : (if (gm / 2 ^ s) % 2 == 1 then 2 * d - 1 else 0) =
        if gm.testBit s then 2 * d - 1 else 0 := by
      rw [div_pow_mod_two_eq]
      cases gm.testBit s <;> simp
    simp only [Fin.val_zero, zero_add, List.getD_cons_zero, h0, Fin.val_succ, List.getD_cons_succ]
    congr 1
    refine sum_congr rfl fun j _ => by
      rw [show j.1 + 1 + s = j.1 + (s + 1) by omega]

lemma sumDegProd_eq : ∀ (ds : List ℕ),
    sumDegProd ds = ∑ i : Fin ds.length, ds.getD i.1 0 * (ds.getD i.1 0 - 1)
  | [] => by simp [sumDegProd]
  | d :: ds => by
    rw [sumDegProd, sum_fin_list_cons (f := fun i => (d :: ds).getD i 0 * ((d :: ds).getD i 0 - 1)), sumDegProd_eq ds]
    simp

lemma chkM2Row_sound (n gi : ℕ) : ∀ (gjs m2s : List ℕ),
    chkM2Row n gi gjs m2s = true →
    ∀ j < gjs.length, m2s.getD j 0 = popAndGo n gi (gjs.getD j 0) 0
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _ => by simp [chkM2Row] at h
  | gj :: gjs, m :: ms, h, j, hj => by
    simp only [chkM2Row, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simp [h.1]
    | succ j => exact chkM2Row_sound n gi gjs ms h.2 j (by simp at hj; omega)

lemma chkDegD1M2Rows_sound' (n : ℕ) (allG allDeg : List ℕ) (hallLen : allG.length = n) :
    ∀ (gs ds d1s m2ps : List ℕ),
    chkDegD1M2Rows n allG allDeg gs ds d1s m2ps = true →
    ∀ i < gs.length,
      ds.getD i 0 = popMask n (gs.getD i 0) ∧
      d1s.getD i 0 = dotBitsD1 (gs.getD i 0) allDeg ∧
      (∀ j < n, getU6 (m2ps.getD i 0) j = popAndGo n (gs.getD i 0) (allG.getD j 0) 0)
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => by simp [chkDegD1M2Rows] at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp [chkDegD1M2Rows] at h
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => by simp [chkDegD1M2Rows] at h
  | gi :: gs, di :: ds, d1i :: d1s, m2p :: m2ps, h, i, hi => by
    simp only [chkDegD1M2Rows, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      refine ⟨h.1.1.1.symm, h.1.1.2.symm, fun j hj => ?_⟩
      have hm := chkM2Row_sound n gi allG (unpackU6 n m2p) h.1.2 j (by omega)
      rw [unpackU6_getD n m2p j hj] at hm
      exact hm
    | succ i =>
      exact chkDegD1M2Rows_sound' n allG allDeg hallLen gs ds d1s m2ps h.2 i (by simp at hi; omega)

def gFn (gMasks : List ℕ) (n : ℕ) : Fin n → Fin n → Bool :=
  fun i j => (gMasks.getD i.1 0).testBit j.1

lemma tot2T1_eq (s2 : ℕ) : ∀ (ds d1s : List ℕ) (acc : PN),
    ds.length = d1s.length →
    pnVal (tot2T1 s2 ds d1s acc) = pnVal acc +
      ∑ i : Fin ds.length,
        let du : ℤ := (ds.getD i.1 0 : ℤ)
        let d1u : ℤ := (d1s.getD i.1 0 : ℤ)
        du * (du - 1) * ((s2 : ℤ) - d1u + du - (du - 2) * (du - 3))
  | [], [], acc, _ => by simp [tot2T1]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | du :: ds, d1u :: d1s, acc, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    unfold tot2T1
    rw [tot2T1_eq s2 ds d1s _ h, sum_fin_list_cons (f := fun i => ((du :: ds).getD i 0 : ℤ) * (((du :: ds).getD i 0 : ℤ) - 1) * ((s2 : ℤ) - ((d1u :: d1s).getD i 0 : ℤ) + ((du :: ds).getD i 0 : ℤ) - (((du :: ds).getD i 0 : ℤ) - 2) * (((du :: ds).getD i 0 : ℤ) - 3)))]
    simp only [pnVal_add, pnVal_mul, pnVal_sub, pnVal_ofNat, List.getD_cons_zero, List.getD_cons_succ,
      Fin.val_zero, Fin.val_succ, nat_mul_pred_cast]
    ring

lemma tot2T2Row_eq (du : ℕ) : ∀ (dvs d1vs m2vs : List ℕ) (gu s : ℕ) (acc : PN),
    dvs.length = d1vs.length → dvs.length = m2vs.length →
    pnVal (tot2T2Row du (gu / 2 ^ s) dvs d1vs m2vs acc) = pnVal acc +
      ∑ j : Fin dvs.length,
        let gv : ℤ := if gu.testBit (j.1 + s) then 1 else 0
        let dv : ℤ := (dvs.getD j.1 0 : ℤ)
        let d1v : ℤ := (d1vs.getD j.1 0 : ℤ)
        let m2 : ℤ := (m2vs.getD j.1 0 : ℤ)
        gv * ((du : ℤ) - 1) * (dv - d1v + 2 * m2 - (dv - 1) * (dv - 2))
  | [], [], [], _, _, acc, _, _ => by simp [tot2T2Row]
  | [], _ :: _, _, _, _, _, h, _ => by simp at h
  | [], _, _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h => by simp at h
  | dv :: dvs, d1v :: d1vs, m2 :: m2vs, gu, s, acc, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    unfold tot2T2Row
    have hdiv : (gu / 2 ^ s) / 2 = gu / 2 ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv, tot2T2Row_eq du dvs d1vs m2vs gu (s + 1) _ h1 h2, sum_fin_list_cons (f := fun j => (if gu.testBit (j + s) then (1 : ℤ) else 0) * ((du : ℤ) - 1) * (((dv :: dvs).getD j 0 : ℤ) - ((d1v :: d1vs).getD j 0 : ℤ) + 2 * ((m2 :: m2vs).getD j 0 : ℤ) - (((dv :: dvs).getD j 0 : ℤ) - 1) * (((dv :: dvs).getD j 0 : ℤ) - 2)))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
    have hsum : (∑ j : Fin dvs.length,
        (if gu.testBit (j.1 + (s + 1)) then (1 : ℤ) else 0) * ((du : ℤ) - 1) *
          ((dvs.getD j.1 0 : ℤ) - (d1vs.getD j.1 0 : ℤ) + 2 * (m2vs.getD j.1 0 : ℤ) -
            ((dvs.getD j.1 0 : ℤ) - 1) * ((dvs.getD j.1 0 : ℤ) - 2))) =
        ∑ j : Fin dvs.length,
        (if gu.testBit (j.1 + 1 + s) then (1 : ℤ) else 0) * ((du : ℤ) - 1) *
          ((dvs.getD j.1 0 : ℤ) - (d1vs.getD j.1 0 : ℤ) + 2 * (m2vs.getD j.1 0 : ℤ) -
            ((dvs.getD j.1 0 : ℤ) - 1) * ((dvs.getD j.1 0 : ℤ) - 2)) :=
      sum_congr rfl fun j _ => by rw [show j.1 + (s + 1) = j.1 + 1 + s by omega]
    rw [hsum, div_pow_mod_two_eq]
    cases hb : gu.testBit s
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, zero_ne_one, zero_mul, zero_add]
    · simp only [hb, ↓reduceIte, beq_self_eq_true, pnVal_add, pnVal_mul, pnVal_sub, pnVal_ofNat,
        Nat.cast_mul, Nat.cast_ofNat, one_mul]
      ring

lemma tot2T2_eq (n : ℕ) (allDeg allD1 : List ℕ) (hL1 : allDeg.length = n) (hL2 : allD1.length = n) :
    ∀ (gs dus m2ps : List ℕ) (acc : PN),
    gs.length = dus.length → gs.length = m2ps.length →
    pnVal (tot2T2 n allDeg allD1 gs dus m2ps acc) = pnVal acc +
      ∑ i : Fin gs.length, ∑ j : Fin n,
        let gv : ℤ := if (gs.getD i.1 0).testBit j.1 then 1 else 0
        let du : ℤ := (dus.getD i.1 0 : ℤ)
        let dv : ℤ := (allDeg.getD j.1 0 : ℤ)
        let d1v : ℤ := (allD1.getD j.1 0 : ℤ)
        let m2 : ℤ := (getU6 (m2ps.getD i.1 0) j.1 : ℤ)
        gv * (du - 1) * (dv - d1v + 2 * m2 - (dv - 1) * (dv - 2))
  | [], [], [], acc, _, _ => by simp [tot2T2]
  | [], _ :: _, _, _, h, _ => by simp at h
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | gu :: gs, du :: dus, m2p :: m2ps, acc, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    unfold tot2T2
    rw [tot2T2_eq n allDeg allD1 hL1 hL2 gs dus m2ps _ h1 h2, sum_fin_list_cons (f := fun i => ∑ j : Fin n, (if ((gu :: gs).getD i 0).testBit j.1 then (1 : ℤ) else 0) * (((du :: dus).getD i 0 : ℤ) - 1) * ((allDeg.getD j.1 0 : ℤ) - (allD1.getD j.1 0 : ℤ) + 2 * (getU6 ((m2p :: m2ps).getD i 0) j.1 : ℤ) - ((allDeg.getD j.1 0 : ℤ) - 1) * ((allDeg.getD j.1 0 : ℤ) - 2)))]
    have hrow := tot2T2Row_eq du allDeg allD1 (unpackU6 n m2p) gu 0 pnZero
      (by omega) (by rw [unpackU6_len, hL1])
    simp only [pow_zero, Nat.div_one, pnVal_zero, zero_add, add_zero] at hrow
    have hrow2 : pnVal (tot2T2Row du gu allDeg allD1 (unpackU6 n m2p) pnZero) =
        ∑ j : Fin n,
          (if gu.testBit j.1 then (1 : ℤ) else 0) * ((du : ℤ) - 1) *
            ((allDeg.getD j.1 0 : ℤ) - (allD1.getD j.1 0 : ℤ) + 2 * (getU6 m2p j.1 : ℤ) -
              ((allDeg.getD j.1 0 : ℤ) - 1) * ((allDeg.getD j.1 0 : ℤ) - 2)) := by
      rw [hrow]
      refine Finset.sum_equiv (Fin.castOrderIso hL1).toEquiv (by simp) fun j _ => ?_
      have hj : j.1 < n := by omega
      simp only [RelIso.coe_fn_toEquiv, Fin.coe_orderIso_apply, Fin.val_cast, unpackU6_getD n m2p j.1 hj]
    simp only [pnVal_add, hrow2, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    ring

lemma tot2T3Row_eq (v dv : ℕ) : ∀ (dws m2vs : List ℕ) (gv s : ℕ) (acc : PN),
    dws.length = m2vs.length →
    pnVal (tot2T3Row v dv s (gv / 2 ^ s) dws m2vs acc) = pnVal acc +
      ∑ j : Fin dws.length,
        if v = j.1 + s then (0 : ℤ)
        else
          let m2 : ℤ := (m2vs.getD j.1 0 : ℤ)
          let gvw : ℤ := if gv.testBit (j.1 + s) then 1 else 0
          let dw : ℤ := (dws.getD j.1 0 : ℤ)
          m2 * (m2 + gvw * ((dv : ℤ) + dw - 4))
  | [], [], _, _, acc, _ => by simp [tot2T3Row]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | dw :: dws, m2 :: m2vs, gv, s, acc, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    unfold tot2T3Row
    have hdiv : (gv / 2 ^ s) / 2 = gv / 2 ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv, tot2T3Row_eq v dv dws m2vs gv (s + 1) _ h, sum_fin_list_cons (f := fun j => if v = j + s then (0 : ℤ) else ((m2 :: m2vs).getD j 0 : ℤ) * (((m2 :: m2vs).getD j 0 : ℤ) + (if gv.testBit (j + s) then (1 : ℤ) else 0) * ((dv : ℤ) + ((dw :: dws).getD j 0 : ℤ) - 4)))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
    have hsum : (∑ j : Fin dws.length,
        if v = j.1 + (s + 1) then (0 : ℤ) else
          (m2vs.getD j.1 0 : ℤ) * ((m2vs.getD j.1 0 : ℤ) +
            (if gv.testBit (j.1 + (s + 1)) then (1 : ℤ) else 0) * ((dv : ℤ) + (dws.getD j.1 0 : ℤ) - 4))) =
        ∑ j : Fin dws.length,
        if v = j.1 + 1 + s then (0 : ℤ) else
          (m2vs.getD j.1 0 : ℤ) * ((m2vs.getD j.1 0 : ℤ) +
            (if gv.testBit (j.1 + 1 + s) then (1 : ℤ) else 0) * ((dv : ℤ) + (dws.getD j.1 0 : ℤ) - 4)) :=
      sum_congr rfl fun j _ => by rw [show j.1 + (s + 1) = j.1 + 1 + s by omega]
    rw [hsum]
    by_cases hvs : v = s
    · simp only [hvs, beq_self_eq_true, ↓reduceIte, zero_add]
    · have hbn : (v == s) = false := beq_false_of_ne hvs
      rw [if_neg (by rw [hbn]; decide), if_neg hvs, div_pow_mod_two_eq]
      cases hb : gv.testBit s
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, zero_ne_one, pnVal_add,
          pnVal_mulN, pnVal_ofNat, zero_mul, add_zero]
        ring
      · simp only [hb, ↓reduceIte, beq_self_eq_true, pnVal_add, pnVal_mulN, pnVal_sub, pnVal_ofNat,
          Nat.cast_add, one_mul]
        ring

lemma tot2T3_eq (n : ℕ) (allDeg : List ℕ) (hL : allDeg.length = n) :
    ∀ (gs dvs m2ps : List ℕ) (v0 : ℕ) (acc : PN),
    gs.length = dvs.length → gs.length = m2ps.length →
    pnVal (tot2T3 n allDeg v0 gs dvs m2ps acc) = pnVal acc +
      ∑ i : Fin gs.length, ∑ j : Fin n,
        if i.1 + v0 = j.1 then (0 : ℤ)
        else
          let m2 : ℤ := (getU6 (m2ps.getD i.1 0) j.1 : ℤ)
          let gvw : ℤ := if (gs.getD i.1 0).testBit j.1 then 1 else 0
          let dv : ℤ := (dvs.getD i.1 0 : ℤ)
          let dw : ℤ := (allDeg.getD j.1 0 : ℤ)
          m2 * (m2 + gvw * (dv + dw - 4))
  | [], [], [], _, acc, _, _ => by simp [tot2T3]
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | [], _, _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, h => by simp at h
  | gv :: gs, dv :: dvs, m2p :: m2ps, v0, acc, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    unfold tot2T3
    rw [tot2T3_eq n allDeg hL gs dvs m2ps (v0 + 1) _ h1 h2, sum_fin_list_cons (f := fun i => ∑ j : Fin n, if i + v0 = j.1 then (0 : ℤ) else (getU6 ((m2p :: m2ps).getD i 0) j.1 : ℤ) * ((getU6 ((m2p :: m2ps).getD i 0) j.1 : ℤ) + (if ((gv :: gs).getD i 0).testBit j.1 then (1 : ℤ) else 0) * (((dv :: dvs).getD i 0 : ℤ) + (allDeg.getD j.1 0 : ℤ) - 4)))]
    have hrow := tot2T3Row_eq v0 dv allDeg (unpackU6 n m2p) gv 0 pnZero (by rw [unpackU6_len, hL])
    simp only [pow_zero, Nat.div_one, pnVal_zero, zero_add, add_zero] at hrow
    have hrow2 : pnVal (tot2T3Row v0 dv 0 gv allDeg (unpackU6 n m2p) pnZero) =
        ∑ j : Fin n,
          if v0 = j.1 then (0 : ℤ)
          else (getU6 m2p j.1 : ℤ) * ((getU6 m2p j.1 : ℤ) +
            (if gv.testBit j.1 then (1 : ℤ) else 0) * ((dv : ℤ) + (allDeg.getD j.1 0 : ℤ) - 4)) := by
      rw [hrow]
      refine Finset.sum_equiv (Fin.castOrderIso hL).toEquiv (by simp) fun j _ => ?_
      have hj : j.1 < n := by omega
      simp only [RelIso.coe_fn_toEquiv, Fin.coe_orderIso_apply, Fin.val_cast, unpackU6_getD n m2p j.1 hj]
    have htail : (∑ i : Fin gs.length, ∑ j : Fin n,
        if i.1 + (v0 + 1) = j.1 then (0 : ℤ) else
          (getU6 (m2ps.getD i.1 0) j.1 : ℤ) * ((getU6 (m2ps.getD i.1 0) j.1 : ℤ) +
            (if (gs.getD i.1 0).testBit j.1 then (1 : ℤ) else 0) * ((dvs.getD i.1 0 : ℤ) + (allDeg.getD j.1 0 : ℤ) - 4))) =
        ∑ i : Fin gs.length, ∑ j : Fin n,
        if i.1 + 1 + v0 = j.1 then (0 : ℤ) else
          (getU6 (m2ps.getD i.1 0) j.1 : ℤ) * ((getU6 (m2ps.getD i.1 0) j.1 : ℤ) +
            (if (gs.getD i.1 0).testBit j.1 then (1 : ℤ) else 0) * ((dvs.getD i.1 0 : ℤ) + (allDeg.getD j.1 0 : ℤ) - 4)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [show i.1 + (v0 + 1) = i.1 + 1 + v0 by omega]
    simp only [pnVal_add, hrow2, htail, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero,
      Fin.val_succ, zero_add]
    ring

lemma sumPN_eq : ∀ (L : List PN) (acc : PN),
    pnVal (sumPN L acc) = pnVal acc + ∑ i : Fin L.length, pnVal (L.getD i.1 pnZero)
  | [], acc => by simp [sumPN]
  | x :: xs, acc => by
    rw [sumPN, sumPN_eq xs, sum_fin_list_cons (f := fun i => pnVal ((x :: xs).getD i pnZero)), pnVal_add]
    simp; ring

lemma buildV1L_len : ∀ α β (ds d1s : List ℕ), ds.length = d1s.length → (buildV1L α β ds d1s).length = ds.length
  | _, _, [], [], _ => rfl
  | _, _, [], _ :: _, h => by simp at h
  | _, _, _ :: _, [], h => by simp at h
  | α, β, _ :: ds, _ :: d1s, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [buildV1L, buildV1L_len α β ds d1s h]

lemma buildV1L_getD (α β : ℕ) : ∀ (ds d1s : List ℕ) (i : ℕ),
    ds.length = d1s.length → i < ds.length →
    pnVal ((buildV1L α β ds d1s).getD i pnZero) =
      -(d1s.getD i 0 : ℤ) + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * (ds.getD i 0 : ℤ)
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | d :: ds, d1 :: d1s, i, h, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    cases i with
    | zero =>
      simp only [buildV1L, List.getD_cons_zero, pnVal_sub, pnVal_mulN, pnVal_ofNat]
      push_cast; ring
    | succ i =>
      simp only [buildV1L, List.getD_cons_succ]
      exact buildV1L_getD α β ds d1s i h (by simp at hi; omega)

lemma q1RowSumGo_eq (i β c2 di : ℕ) : ∀ (m2s : List ℕ) (gi s : ℕ) (acc : PN),
    pnVal (q1RowSumGo i β c2 di s (gi / 2 ^ s) m2s acc) = pnVal acc +
      ∑ j : Fin m2s.length,
        if i = j.1 + s then -((β : ℤ) * (di : ℤ))
        else (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + s) then 1 else 0)
  | [], _, _, acc => by simp [q1RowSumGo]
  | m2 :: m2s, gi, s, acc => by
    unfold q1RowSumGo
    have hdiv : (gi / 2 ^ s) / 2 = gi / 2 ^ (s + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv, q1RowSumGo_eq i β c2 di m2s gi (s + 1) _, sum_fin_list_cons (f := fun j => if i = j + s then -((β : ℤ) * (di : ℤ)) else ((m2 :: m2s).getD j 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j + s) then 1 else 0))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
    have htail : (∑ j : Fin m2s.length,
        if i = j.1 + (s + 1) then -((β : ℤ) * (di : ℤ))
        else (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + (s + 1)) then 1 else 0)) =
        ∑ j : Fin m2s.length,
        if i = j.1 + 1 + s then -((β : ℤ) * (di : ℤ))
        else (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + 1 + s) then 1 else 0) :=
      sum_congr rfl fun j _ => by rw [show j.1 + (s + 1) = j.1 + 1 + s by omega]
    rw [htail]
    by_cases his : i = s
    · simp only [his, beq_self_eq_true, ↓reduceIte, pnVal_add, pnVal_neg, pnVal_ofNat, Nat.cast_mul]
      ring
    · have hbn : (i == s) = false := beq_false_of_ne his
      rw [if_neg (by rw [hbn]; decide), if_neg his, div_pow_mod_two_eq]
      simp only [pnVal_add, pnVal_ofNat, Nat.cast_add, Nat.cast_mul]
      cases gi.testBit s <;> simp <;> ring

lemma buildQ1RowSums_len (n β c2 : ℕ) : ∀ (i0 : ℕ) (gs ds m2ps : List ℕ),
    gs.length = ds.length → gs.length = m2ps.length →
    (buildQ1RowSums n β c2 i0 gs ds m2ps).length = gs.length
  | _, [], [], [], _, _ => rfl
  | _, [], _ :: _, _, h, _ => by simp at h
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h
  | i0, _ :: gs, _ :: ds, _ :: m2ps, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp [buildQ1RowSums, buildQ1RowSums_len n β c2 (i0 + 1) gs ds m2ps h1 h2]

lemma buildQ1RowSums_getD (n β c2 : ℕ) : ∀ (i0 : ℕ) (gs ds m2ps : List ℕ) (i : ℕ),
    gs.length = ds.length → gs.length = m2ps.length → i < gs.length →
    pnVal ((buildQ1RowSums n β c2 i0 gs ds m2ps).getD i pnZero) =
      ∑ j : Fin n,
        if i + i0 = j.1 then -((β : ℤ) * (ds.getD i 0 : ℤ))
        else (getU6 (m2ps.getD i 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i 0).testBit j.1 then 1 else 0)
  | _, [], [], [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, [], _ :: _, _, _, h, _, _ => by simp at h
  | _, [], _, _ :: _, _, _, h, _ => by simp at h
  | _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, h, _ => by simp at h
  | i0, gi :: gs, di :: ds, m2p :: m2ps, i, h1, h2, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    cases i with
    | zero =>
      simp only [buildQ1RowSums, List.getD_cons_zero, zero_add]
      have hq := q1RowSumGo_eq i0 β c2 di (unpackU6 n m2p) gi 0 pnZero
      simp only [pow_zero, Nat.div_one, pnVal_zero, zero_add, add_zero] at hq
      rw [hq]
      refine Finset.sum_equiv (Fin.castOrderIso (unpackU6_len n m2p)).toEquiv (by simp) fun j _ => ?_
      have hj : j.1 < n := by simpa [unpackU6_len] using j.2
      simp only [RelIso.coe_fn_toEquiv, Fin.coe_orderIso_apply, Fin.val_cast, unpackU6_getD n m2p j.1 hj]
    | succ i =>
      simp only [buildQ1RowSums, List.getD_cons_succ]
      have ih := buildQ1RowSums_getD n β c2 (i0 + 1) gs ds m2ps i h1 h2 (by simp at hi; omega)
      rw [ih]
      refine sum_congr rfl fun j _ => by rw [show i + 1 + i0 = i + (i0 + 1) by omega]

lemma q1RowDotU_eq (i β c2 di : ℕ) : ∀ (m2s : List ℕ) (us : List PN) (gi s : ℕ) (acc : PN),
    m2s.length = us.length →
    pnVal (q1RowDotU i β c2 di s (gi / 2 ^ s) m2s us acc) = pnVal acc +
      ∑ j : Fin m2s.length,
        (if i = j.1 + s then -((β : ℤ) * (di : ℤ))
         else (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + s) then 1 else 0)) *
        pnVal (us.getD j.1 pnZero)
  | [], [], _, _, acc, _ => by simp [q1RowDotU]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | m2 :: m2s, uj :: us, gi, s, acc, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    unfold q1RowDotU
    have hdiv : (gi / 2 ^ s) / 2 = gi / 2 ^ (s + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv, q1RowDotU_eq i β c2 di m2s us gi (s + 1) _ h, sum_fin_list_cons (f := fun j => (if i = j + s then -((β : ℤ) * (di : ℤ)) else ((m2 :: m2s).getD j 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j + s) then 1 else 0)) * pnVal ((uj :: us).getD j pnZero))]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
    have htail : (∑ j : Fin m2s.length,
        (if i = j.1 + (s + 1) then -((β : ℤ) * (di : ℤ))
         else (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + (s + 1)) then 1 else 0)) *
        pnVal (us.getD j.1 pnZero)) =
        ∑ j : Fin m2s.length,
        (if i = j.1 + 1 + s then -((β : ℤ) * (di : ℤ))
         else (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + 1 + s) then 1 else 0)) *
        pnVal (us.getD j.1 pnZero) :=
      sum_congr rfl fun j _ => by rw [show j.1 + (s + 1) = j.1 + 1 + s by omega]
    rw [htail]
    by_cases his : i = s
    · simp only [his, beq_self_eq_true, ↓reduceIte, pnVal_add, pnVal_mul, pnVal_neg, pnVal_ofNat, Nat.cast_mul]
      ring
    · have hbn : (i == s) = false := beq_false_of_ne his
      rw [if_neg (by rw [hbn]; decide), if_neg his, div_pow_mod_two_eq]
      simp only [pnVal_add, pnVal_mul, pnVal_ofNat, Nat.cast_add, Nat.cast_mul]
      cases gi.testBit s <;> simp <;> ring

lemma stepAccumGo_eq (n β c2 lam k : ℕ) (crPN : PN) (allU : List PN) (hallU : allU.length = n) :
    ∀ (i0 : ℕ) (gs ds m2ps : List ℕ) (v1s qrs us : List PN) (uMu : PN) (errSq : ℕ),
    gs.length = ds.length → gs.length = m2ps.length →
    gs.length = v1s.length → gs.length = qrs.length → gs.length = us.length →
    let res := stepAccumGo n β c2 lam k crPN allU i0 gs ds m2ps v1s qrs us uMu errSq
    (pnVal res.1 = pnVal uMu +
      ∑ i : Fin gs.length,
        let q1u : ℤ := ∑ j : Fin n,
          (if i.1 + i0 = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
           else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
          pnVal (allU.getD j.1 pnZero)
        let ui : ℤ := pnVal (us.getD i.1 pnZero)
        ui * ((lam : ℤ) * ui - q1u)) ∧
    (res.2 : ℤ) = (errSq : ℤ) +
      ∑ i : Fin gs.length,
        let q1u : ℤ := ∑ j : Fin n,
          (if i.1 + i0 = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
           else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
          pnVal (allU.getD j.1 pnZero)
        let ui : ℤ := pnVal (us.getD i.1 pnZero)
        let lki : ℤ := (n : ℤ) * pnVal (v1s.getD i.1 pnZero) + 2 * (k : ℤ) * pnVal (qrs.getD i.1 pnZero)
        (10 * lki - 2 * ((lam : ℤ) * ui - q1u) - pnVal crPN) ^ 2
  | _, [], [], [], [], [], [], uMu, errSq, _, _, _, _, _ => by simp [stepAccumGo]
  | _, [], _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _, [], _, _ :: _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | _, [], _, _, _ :: _, _, _, _, _, _, _, h, _, _ => by simp at h
  | _, [], _, _, _, _ :: _, _, _, _, _, _, _, h, _ => by simp at h
  | _, [], _, _, _, _, _ :: _, _, _, _, _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, _, _, _, _, h, _, _, _ => by simp at h
  | _, _ :: _, _, _, [], _, _, _, _, _, _, h, _, _ => by simp at h
  | _, _ :: _, _, _, _, [], _, _, _, _, _, _, h, _ => by simp at h
  | _, _ :: _, _, _, _, _, [], _, _, _, _, _, _, h => by simp at h
  | i0, gi :: gs, di :: ds, m2p :: m2ps, v1i :: v1s, qri :: qrs, ui :: us, uMu, errSq,
      h1, h2, h3, h4, h5 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3 h4 h5
    unfold stepAccumGo
    have hdot := q1RowDotU_eq i0 β c2 di (unpackU6 n m2p) allU gi 0 pnZero
      (by rw [unpackU6_len, hallU])
    simp only [pow_zero, Nat.div_one, pnVal_zero, zero_add, add_zero] at hdot
    have hdot2 : pnVal (q1RowDotU i0 β c2 di 0 gi (unpackU6 n m2p) allU pnZero) =
        ∑ j : Fin n,
          (if i0 = j.1 then -((β : ℤ) * (di : ℤ))
           else (getU6 m2p j.1 : ℤ) + (c2 : ℤ) * (if gi.testBit j.1 then 1 else 0)) *
          pnVal (allU.getD j.1 pnZero) := by
      rw [hdot]
      refine Finset.sum_equiv (Fin.castOrderIso (unpackU6_len n m2p)).toEquiv (by simp) fun j _ => ?_
      have hj : j.1 < n := by simpa [unpackU6_len] using j.2
      simp only [RelIso.coe_fn_toEquiv, Fin.coe_orderIso_apply, Fin.val_cast, unpackU6_getD n m2p j.1 hj]
    obtain ⟨ih1, ih2⟩ := stepAccumGo_eq n β c2 lam k crPN allU hallU (i0 + 1)
      gs ds m2ps v1s qrs us
      (pnAdd uMu (pnMul ui (pnSub (pnMulN lam ui) (q1RowDotU i0 β c2 di 0 gi (unpackU6 n m2p) allU pnZero))))
      (errSq + pnSq (pnSub (pnSub (pnMulN 10 (pnAdd (pnMulN n v1i) (pnMulN (2 * k) qri)))
        (pnMulN 2 (pnSub (pnMulN lam ui) (q1RowDotU i0 β c2 di 0 gi (unpackU6 n m2p) allU pnZero)))) crPN))
      h1 h2 h3 h4 h5
    constructor
    · rw [ih1, sum_fin_list_cons (f := fun i => pnVal ((ui :: us).getD i pnZero) * ((lam : ℤ) * pnVal ((ui :: us).getD i pnZero) - ∑ j : Fin n, (if i + i0 = j.1 then -((β : ℤ) * ((di :: ds).getD i 0 : ℤ)) else (getU6 ((m2p :: m2ps).getD i 0) j.1 : ℤ) + (c2 : ℤ) * (if ((gi :: gs).getD i 0).testBit j.1 then 1 else 0)) * pnVal (allU.getD j.1 pnZero)))]
      simp only [pnVal_add, pnVal_mul, pnVal_sub, pnVal_mulN, hdot2,
        List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
      have htl : (∑ i : Fin gs.length, pnVal (us.getD i.1 pnZero) *
          ((lam : ℤ) * pnVal (us.getD i.1 pnZero) -
            ∑ j : Fin n, (if i.1 + (i0 + 1) = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
              else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
            pnVal (allU.getD j.1 pnZero))) =
          ∑ i : Fin gs.length, pnVal (us.getD i.1 pnZero) *
          ((lam : ℤ) * pnVal (us.getD i.1 pnZero) -
            ∑ j : Fin n, (if i.1 + 1 + i0 = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
              else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
            pnVal (allU.getD j.1 pnZero)) :=
        sum_congr rfl fun i _ => by
          congr 2; refine sum_congr rfl fun j _ => by rw [show i.1 + (i0 + 1) = i.1 + 1 + i0 by omega]
      rw [htl]; ring
    · rw [ih2, sum_fin_list_cons (f := fun i => (10 * ((n : ℤ) * pnVal ((v1i :: v1s).getD i pnZero) + 2 * (k : ℤ) * pnVal ((qri :: qrs).getD i pnZero)) - 2 * ((lam : ℤ) * pnVal ((ui :: us).getD i pnZero) - ∑ j : Fin n, (if i + i0 = j.1 then -((β : ℤ) * ((di :: ds).getD i 0 : ℤ)) else (getU6 ((m2p :: m2ps).getD i 0) j.1 : ℤ) + (c2 : ℤ) * (if ((gi :: gs).getD i 0).testBit j.1 then 1 else 0)) * pnVal (allU.getD j.1 pnZero)) - pnVal crPN) ^ 2), Nat.cast_add, pnSq_cast]
      simp only [pnVal_sub, pnVal_mulN, pnVal_add, hdot2,
        List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ, zero_add,
        Nat.cast_mul, Nat.cast_ofNat]
      have htl : (∑ i : Fin gs.length,
          (10 * ((n : ℤ) * pnVal (v1s.getD i.1 pnZero) + 2 * (k : ℤ) * pnVal (qrs.getD i.1 pnZero)) -
            2 * ((lam : ℤ) * pnVal (us.getD i.1 pnZero) -
              ∑ j : Fin n, (if i.1 + (i0 + 1) = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
                else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
              pnVal (allU.getD j.1 pnZero)) - pnVal crPN) ^ 2) =
          ∑ i : Fin gs.length,
          (10 * ((n : ℤ) * pnVal (v1s.getD i.1 pnZero) + 2 * (k : ℤ) * pnVal (qrs.getD i.1 pnZero)) -
            2 * ((lam : ℤ) * pnVal (us.getD i.1 pnZero) -
              ∑ j : Fin n, (if i.1 + 1 + i0 = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
                else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
              pnVal (allU.getD j.1 pnZero)) - pnVal crPN) ^ 2 :=
        sum_congr rfl fun i _ => by
          have hj : (∑ j : Fin n, (if i.1 + (i0 + 1) = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
              else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
            pnVal (allU.getD j.1 pnZero)) =
            ∑ j : Fin n, (if i.1 + 1 + i0 = j.1 then -((β : ℤ) * (ds.getD i.1 0 : ℤ))
              else (getU6 (m2ps.getD i.1 0) j.1 : ℤ) + (c2 : ℤ) * (if (gs.getD i.1 0).testBit j.1 then 1 else 0)) *
            pnVal (allU.getD j.1 pnZero) :=
            sum_congr rfl fun j _ => by rw [show i.1 + (i0 + 1) = i.1 + 1 + i0 by omega]
          rw [hj]
      rw [htl]; ring

lemma div4096Zero_sound : ∀ k x, div4096Zero k x = true → ∀ t ≥ k, getS12 x t = 0
  | 0, x, h, t, _ => by
    have hx : x = 0 := beq_iff_eq.mp h
    simp [hx, getS12, unpackS]
  | k + 1, x, h, t, ht => by
    cases t with
    | zero => omega
    | succ t =>
      have ih := div4096Zero_sound k (x / 4096) h t (by omega)
      simpa only [getS12, div_pow_succ] using ih

lemma dotP12_full_of_zero {n : ℕ} {li lj : ℕ} {i j : Fin n}
    (hli : ∀ t ≥ i.1 + 1, getS12 li t = 0)
    (hlj : ∀ t ≥ j.1 + 1, getS12 lj t = 0) :
    ∑ t : Fin n, getS12 li t.1 * getS12 lj t.1 =
      ((dotP12 (Nat.min i.1 j.1 + 1) li lj).1 : ℤ) - ((dotP12 (Nat.min i.1 j.1 + 1) li lj).2 : ℤ) := by
  rw [dotP12_eq]
  have hml : Nat.min i.1 j.1 ≤ i.1 := Nat.min_le_left i.1 j.1
  have hmr : Nat.min i.1 j.1 ≤ j.1 := Nat.min_le_right i.1 j.1
  have hm : Nat.min i.1 j.1 + 1 ≤ n := by omega
  have hsplit : (∑ t : Fin n, getS12 li t.1 * getS12 lj t.1) =
      ∑ t ∈ univ.filter (fun t : Fin n => t.1 < Nat.min i.1 j.1 + 1), getS12 li t.1 * getS12 lj t.1 := by
    symm
    refine sum_subset (subset_univ _) fun t _ ht => ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at ht
    rcases le_total i.1 j.1 with hle | hle
    · have heq : Nat.min i.1 j.1 = i.1 := Nat.min_eq_left hle
      rw [heq] at ht; rw [hli t.1 ht, zero_mul]
    · have heq : Nat.min i.1 j.1 = j.1 := Nat.min_eq_right hle
      rw [heq] at ht; rw [hlj t.1 ht, mul_zero]
  rw [hsplit]
  refine Finset.sum_bij (fun t ht => ⟨t.1, (mem_filter.mp ht).2⟩) (fun _ _ => mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun t _ => ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩, mem_filter.mpr ⟨mem_univ _, t.2⟩, rfl⟩)
    (fun _ _ => rfl)

lemma chkMatDDRow_sound (i c2 li : ℕ) (hli : ∀ t ≥ i + 1, getS12 li t = 0) :
    ∀ (m2s lps : List ℕ) (gi s acc offSum : ℕ),
    m2s.length = lps.length →
    (∀ k < lps.length, ∀ t ≥ (k + s) + 1, getS12 (lps.getD k 0) t = 0) →
    chkMatDDRow i c2 li s (gi / 2 ^ s) m2s lps acc = some offSum →
    (offSum : ℤ) = (acc : ℤ) +
      ∑ j : Fin m2s.length,
        if i = j.1 + s then (0 : ℤ)
        else
          let q1ij : ℤ := (m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + s) then 1 else 0)
          let d := dotP12 (Nat.min i (j.1 + s) + 1) li (lps.getD j.1 0)
          |1000 * (100 - q1ij) - ((d.1 : ℤ) - (d.2 : ℤ))|
  | [], [], _, _, acc, offSum, _, _, h => by
    simp only [chkMatDDRow, Option.some.injEq] at h
    subst h; simp
  | [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | m2 :: m2s, lj :: lps, gi, s, acc, offSum, hlen, hzero, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [chkMatDDRow] at h
    have hdiv : (gi / 2 ^ s) / 2 = gi / 2 ^ (s + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv] at h
    have hzero' : ∀ k < lps.length, ∀ t ≥ k + (s + 1) + 1, getS12 (lps.getD k 0) t = 0 := by
      intro k hk t ht
      have := hzero (k + 1) (by simp; omega) t (by omega)
      simpa using this
    rw [sum_fin_list_cons (f := fun j => if i = j + s then (0 : ℤ) else |1000 * (100 - (((m2 :: m2s).getD j 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j + s) then 1 else 0))) - (((dotP12 (Nat.min i (j + s) + 1) li ((lj :: lps).getD j 0)).1 : ℤ) - ((dotP12 (Nat.min i (j + s) + 1) li ((lj :: lps).getD j 0)).2 : ℤ))|)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, zero_add]
    have htail : (∑ j : Fin m2s.length,
        if i = j.1 + (s + 1) then (0 : ℤ) else
          |1000 * (100 - ((m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + (s + 1)) then 1 else 0))) -
            (((dotP12 (Nat.min i (j.1 + (s + 1)) + 1) li (lps.getD j.1 0)).1 : ℤ) -
             ((dotP12 (Nat.min i (j.1 + (s + 1)) + 1) li (lps.getD j.1 0)).2 : ℤ))|) =
        ∑ j : Fin m2s.length,
        if i = j.1 + 1 + s then (0 : ℤ) else
          |1000 * (100 - ((m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + 1 + s) then 1 else 0))) -
            (((dotP12 (Nat.min i (j.1 + 1 + s) + 1) li (lps.getD j.1 0)).1 : ℤ) -
             ((dotP12 (Nat.min i (j.1 + 1 + s) + 1) li (lps.getD j.1 0)).2 : ℤ))| :=
      sum_congr rfl fun j _ => by rw [show j.1 + (s + 1) = j.1 + 1 + s by omega]
    by_cases his : i = s
    · simp only [his, beq_self_eq_true, ↓reduceIte] at h ⊢
      have ih := chkMatDDRow_sound s c2 li (by simpa [his] using hli) m2s lps gi (s + 1) acc offSum hlen hzero' h
      rw [ih]
      have htail' : (∑ j : Fin m2s.length,
          if s = j.1 + (s + 1) then (0 : ℤ) else
            |1000 * (100 - ((m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + (s + 1)) then 1 else 0))) -
              (((dotP12 (Nat.min s (j.1 + (s + 1)) + 1) li (lps.getD j.1 0)).1 : ℤ) -
               ((dotP12 (Nat.min s (j.1 + (s + 1)) + 1) li (lps.getD j.1 0)).2 : ℤ))|) =
          ∑ j : Fin m2s.length,
          if s = j.1 + 1 + s then (0 : ℤ) else
            |1000 * (100 - ((m2s.getD j.1 0 : ℤ) + (c2 : ℤ) * (if gi.testBit (j.1 + 1 + s) then 1 else 0))) -
              (((dotP12 (Nat.min s (j.1 + 1 + s) + 1) li (lps.getD j.1 0)).1 : ℤ) -
               ((dotP12 (Nat.min s (j.1 + 1 + s) + 1) li (lps.getD j.1 0)).2 : ℤ))| :=
        sum_congr rfl fun j _ => by rw [show j.1 + (s + 1) = j.1 + 1 + s by omega]
      rw [htail']; ring
    · have hbn : (i == s) = false := beq_false_of_ne his
      rw [if_neg (by rw [hbn]; decide)] at h
      rw [if_neg his]
      split_ifs at h with hle
      · have hle' : m2 + c2 * ((gi / 2 ^ s) % 2) ≤ 100 := Nat.ble_eq.mp hle
        have ih := chkMatDDRow_sound i c2 li hli m2s lps gi (s + 1) _ offSum hlen hzero' h
        rw [ih, htail, Nat.cast_add, natAbsDiff_cast, div_pow_mod_two_eq]
        have hsub : ((100 - (m2 + c2 * (if gi.testBit s then 1 else 0)) : ℕ) : ℤ) =
            100 - ((m2 : ℤ) + (c2 : ℤ) * (if gi.testBit s then 1 else 0)) := by
          rw [div_pow_mod_two_eq] at hle'
          rw [Int.ofNat_sub hle']
          cases gi.testBit s <;> simp
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hsub]
        have habs : |1000 * (100 - ((m2 : ℤ) + (c2 : ℤ) * (if gi.testBit s then 1 else 0))) +
              ((dotP12 (Nat.min i s + 1) li lj).2 : ℤ) - ((dotP12 (Nat.min i s + 1) li lj).1 : ℤ)| =
            |1000 * (100 - ((m2 : ℤ) + (c2 : ℤ) * (if gi.testBit s then 1 else 0))) -
              (((dotP12 (Nat.min i s + 1) li lj).1 : ℤ) - ((dotP12 (Nat.min i s + 1) li lj).2 : ℤ))| := by
          congr 1; ring
        rw [habs]; ring

lemma chkMatDDGo_div4096 (n c2 β lam : ℕ) (allLP : List ℕ) :
    ∀ (i0 : ℕ) (gs ds m2ps lps : List ℕ),
    gs.length = lps.length →
    chkMatDDGo n c2 β lam allLP i0 gs ds m2ps lps = true →
    ∀ k < lps.length, ∀ t ≥ (k + i0) + 1, getS12 (lps.getD k 0) t = 0
  | _, [], _, _, [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, [], _, _, _ :: _, hlen, _, _, _ => by simp at hlen
  | _, _ :: _, _, _, [], hlen, _, _, _ => by simp at hlen
  | _, _ :: _, [], _, _ :: _, _, h, _, _ => by simp [chkMatDDGo] at h
  | _, _ :: _, _ :: _, [], _ :: _, _, h, _, _ => by simp [chkMatDDGo] at h
  | i0, gi :: gs, di :: ds, m2p :: m2ps, li :: lps, hlen, h, k, hk => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [chkMatDDGo, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, zero_add]
      exact div4096Zero_sound (i0 + 1) li h.1.1
    | succ k =>
      simp only [List.getD_cons_succ]
      intro t ht
      exact chkMatDDGo_div4096 n c2 β lam allLP (i0 + 1) gs ds m2ps lps hlen h.2 k (by simp at hk; omega) t (by omega)

lemma chkMatDDGo_sound (n c2 β lam : ℕ) (allLP : List ℕ) (hallLen : allLP.length = n)
    (hzeroAll : ∀ j < n, ∀ t ≥ j + 1, getS12 (allLP.getD j 0) t = 0) :
    ∀ (i0 : ℕ) (gs ds m2ps lps : List ℕ),
    gs.length = ds.length → gs.length = m2ps.length → gs.length = lps.length →
    chkMatDDGo n c2 β lam allLP i0 gs ds m2ps lps = true →
    ∀ i < gs.length,
      let li := lps.getD i 0
      let di := ds.getD i 0
      let gi := gs.getD i 0
      let m2p := m2ps.getD i 0
      let ddiag := dotP12 (i + i0 + 1) li li
      (∑ j : Fin n,
        if i + i0 = j.1 then (0 : ℤ)
        else
          let q1ij : ℤ := (getU6 m2p j.1 : ℤ) + (c2 : ℤ) * (if gi.testBit j.1 then 1 else 0)
          let d := dotP12 (Nat.min (i + i0) j.1 + 1) li (allLP.getD j.1 0)
          |1000 * (100 - q1ij) - ((d.1 : ℤ) - (d.2 : ℤ))|) ≤
      1000 * ((lam : ℤ) + (β : ℤ) * (di : ℤ) + 100) - ((ddiag.1 : ℤ) - (ddiag.2 : ℤ))
  | _, [], [], [], [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, [], _ :: _, _, _, h, _, _, _, _, _ => by simp at h
  | _, [], _, _ :: _, _, _, h, _, _, _, _ => by simp at h
  | _, [], _, _, _ :: _, _, _, h, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, h, _, _, _, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, h, _, _, _, _ => by simp at h
  | _, _ :: _, _, _, [], _, _, h, _, _, _ => by simp at h
  | i0, gi :: gs, di :: ds, m2p :: m2ps, li :: lps, h1, h2, h3, h, i, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    simp only [chkMatDDGo, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, zero_add]
      have hli : ∀ t ≥ i0 + 1, getS12 li t = 0 := div4096Zero_sound (i0 + 1) li h.1.1
      cases hopt : chkMatDDRow i0 c2 li 0 gi (unpackU6 n m2p) allLP 0 with
      | none => rw [hopt] at h; simp at h
      | some offSum =>
        rw [hopt] at h
        have hle : (dotP12 (i0 + 1) li li).1 + offSum ≤ 1000 * (lam + β * di + 100) + (dotP12 (i0 + 1) li li).2 :=
          Nat.ble_eq.mp h.1.2
        have hrow := chkMatDDRow_sound i0 c2 li hli (unpackU6 n m2p) allLP gi 0 0 offSum
          (by rw [unpackU6_len, hallLen]) (fun k hk t ht => hzeroAll k (by omega) t (by omega))
          (by simpa using hopt)
        have hsum_eq : (∑ j : Fin n,
            if i0 = j.1 then (0 : ℤ) else
              |1000 * (100 - ((getU6 m2p j.1 : ℤ) + (c2 : ℤ) * (if gi.testBit j.1 then 1 else 0))) -
                (((dotP12 (Nat.min i0 j.1 + 1) li (allLP.getD j.1 0)).1 : ℤ) -
                 ((dotP12 (Nat.min i0 j.1 + 1) li (allLP.getD j.1 0)).2 : ℤ))|) = (offSum : ℤ) := by
          rw [hrow, Nat.cast_zero, zero_add]
          symm
          refine Finset.sum_equiv (Fin.castOrderIso (unpackU6_len n m2p)).toEquiv (by simp) fun j _ => ?_
          have hj : j.1 < n := by simpa [unpackU6_len] using j.2
          simp only [RelIso.coe_fn_toEquiv, Fin.coe_orderIso_apply, Fin.val_cast,
            unpackU6_getD n m2p j.1 hj, add_zero]
        rw [hsum_eq]
        have hleZ : ((dotP12 (i0 + 1) li li).1 : ℤ) + (offSum : ℤ) ≤
            1000 * ((lam : ℤ) + (β : ℤ) * (di : ℤ) + 100) + ((dotP12 (i0 + 1) li li).2 : ℤ) := by
          exact_mod_cast hle
        linarith
    | succ i =>
      simp only [List.getD_cons_succ]
      have ih := chkMatDDGo_sound n c2 β lam allLP hallLen hzeroAll (i0 + 1) gs ds m2ps lps h1 h2 h3 h.2 i (by simp at hi; omega)
      have heq : i + 1 + i0 = i + (i0 + 1) := by omega
      simpa only [heq] using ih

lemma chkStepsList_mem {n s2 α β lam : ℕ} {gMasks degL M2P : List ℕ}
    {v1L q1RowSums : List PN} {sumV1 sumQ1 : PN} :
    ∀ {steps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)},
      chkStepsList n s2 α β lam gMasks degL M2P v1L q1RowSums sumV1 sumQ1 steps = true →
      ∀ st ∈ steps, chkOneStep n s2 α β lam gMasks degL M2P v1L q1RowSums sumV1 sumQ1 st = true
  | [], _, _, hm => nomatch hm
  | st :: sts, h, x, hm => by
    simp only [chkStepsList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact chkStepsList_mem h.2 x hm

lemma canonGoodPerms_congr {n : ℕ} {G : Fin n → Fin n → Bool} {r1 r2 : ℕ} (h : r1 = r2)
    (h1 : 3 * r1 ≤ n) (h2 : 3 * r2 ≤ n) :
    (canonGoodPerms G r1 h1).card = (canonGoodPerms G r2 h2).card := by subst h; rfl

lemma class_cert_sound {n s2 tot2 α β lam dmax maxR : ℕ}
    {gMasks degL D1L M2P LP snum : List ℕ}
    {steps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hCore : chkClassCore n s2 tot2 α β lam dmax maxR gMasks degL D1L M2P LP snum steps = true)
    (hDD : chkMatDDGo n (2 * α - 1) β lam LP 0 gMasks degL M2P LP = true) :
    let G := gFn gMasks n
    (∀ i, G i i = false) ∧
    (∀ i j, G i j = G j i) ∧
    0 < dmax ∧
    ∀ r (hr : r ≤ maxR) (hr3 : 3 * r ≤ n),
      (canonGoodPerms G r hr3).card * dmax ≤ snum.getD r 0 * n.factorial := by
  intro G
  simp only [chkClassCore, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hCore
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLenG, hLenD⟩, hLenD1⟩, hLenM2⟩, hLenLP⟩, hLenSt⟩, hn6⟩, hdmaxPos⟩, hαPos⟩,
    hIrreflB⟩, hSymB⟩, hs2Eq⟩, hRowsB⟩, hTot2B⟩, hStepsB⟩, hsnum0⟩, hsnum1⟩, hsnum2⟩, hsnumSt⟩ := hCore
  have hIrr : ∀ i : Fin n, G i i = false := fun i => by
    have h0 := chkIrreflGo_sound n 0 gMasks (by simpa using hIrreflB) i.1 i.2
    simpa [G, gFn] using h0
  have hSym : ∀ i j : Fin n, G i j = G j i := fun i j => by
    have h0 := chkSymRowsGo_sound n 0 gMasks gMasks (by simpa using hSymB) i.1 i.2 j.1 (by omega)
    simpa [G, gFn] using h0
  have hRows := chkDegD1M2Rows_sound' n gMasks degL hLenG gMasks degL D1L M2P hRowsB
  have hdegZ : ∀ i : Fin n, (degL.getD i.1 0 : ℤ) = degZ G i := fun i => by
    have h1 := (hRows i.1 (by omega)).1
    rw [h1, popMask_eq, degZ, Nat.cast_sum]
    refine sum_congr rfl fun j _ => by simp [G, gFn, gVal]
  have hD1Z : ∀ i : Fin n, (D1L.getD i.1 0 : ℤ) = D1Z G i := fun i => by
    have h1 := (hRows i.1 (by omega)).2.1
    rw [h1]
    have h2 := dotBitsD1_eq degL (gMasks.getD i.1 0) 0
    simp only [pow_zero, Nat.div_one, add_zero] at h2
    rw [h2, Nat.cast_sum, D1Z]
    refine Finset.sum_equiv (Fin.castOrderIso hLenD).toEquiv (by simp) fun j _ => ?_
    let jf : Fin n := (Fin.castOrderIso hLenD) j
    have hjv : jf.1 = j.1 := rfl
    change ((if (gMasks.getD i.1 0).testBit j.1 then 2 * degL.getD j.1 0 - 1 else 0 : ℕ) : ℤ) =
      (2 * degZ G jf - 1) * gVal G jf i
    rw [gVal_symm G hSym jf i, ← hdegZ jf, hjv]
    have hgi : G i jf = (gMasks.getD i.1 0).testBit j.1 := rfl
    cases hb : (gMasks.getD i.1 0).testBit j.1
    · unfold gVal; rw [hgi, hb]; simp
    · have hdj_pos : 1 ≤ degL.getD j.1 0 := by
        have hpos : (1 : ℤ) ≤ degZ G jf := by
          unfold degZ
          calc (1 : ℤ) = gVal G jf i := by rw [gVal_symm G hSym jf i]; unfold gVal; rw [hgi, hb]; simp
            _ ≤ ∑ k : Fin n, gVal G jf k :=
                single_le_sum (fun k _ => by unfold gVal; split_ifs <;> norm_num) (mem_univ i)
        rw [← hdegZ jf, hjv] at hpos; omega
      have hsub : ((2 * degL.getD j.1 0 - 1 : ℕ) : ℤ) = 2 * (degL.getD j.1 0 : ℤ) - 1 := by
        rw [Int.ofNat_sub (by omega)]; push_cast; ring
      unfold gVal; rw [hgi, hb]; simp only [↓reduceIte, mul_one]; exact hsub
  have hM2Z : ∀ i j : Fin n, (getU6 (M2P.getD i.1 0) j.1 : ℤ) = M2Z G i j := fun i j => by
    have h1 := (hRows i.1 (by omega)).2.2 j.1 j.2
    rw [h1, popAndGo_eq, zero_add, Nat.cast_sum, M2Z]
    refine sum_congr rfl fun t _ => ?_
    rw [gVal_symm G hSym t i, gVal_symm G hSym t j]
    simp only [G, gFn, gVal]
    cases (gMasks.getD i.1 0).testBit t.1 <;> cases (gMasks.getD j.1 0).testBit t.1 <;> simp
  have hs2Z : (s2 : ℤ) = s2Z G := by
    rw [hs2Eq, sumDegProd_eq, Nat.cast_sum, s2Z]
    refine Finset.sum_equiv (Fin.castOrderIso hLenD).toEquiv (by simp) fun i _ => ?_
    have hi : i.1 < n := by omega
    rw [nat_mul_pred_cast, hdegZ ⟨i.1, hi⟩]; rfl
  have htot2Eq : tot2 = ∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) := by
    have htotZ := pnEqZ_sound hTot2B
    rw [pnVal_sub, pnVal_add, pnVal_add, pnVal_mulN, pnVal_mulN, pnVal_ofNat] at htotZ
    have ht1 := tot2T1_eq s2 degL D1L pnZero (by omega)
    have ht2 := tot2T2_eq n degL D1L hLenD hLenD1 gMasks degL M2P pnZero (by omega) (by omega)
    have ht3 := tot2T3_eq n degL hLenD gMasks degL M2P 0 pnZero (by omega) (by omega)
    simp only [pnVal_zero, zero_add, add_zero] at ht1 ht2 ht3
    have ht1' : pnVal (tot2T1 s2 degL D1L pnZero) =
        ∑ u : Fin n, degZ G u * (degZ G u - 1) * (s2Z G - D1Z G u + degZ G u - (degZ G u - 2) * (degZ G u - 3)) := by
      rw [ht1]
      refine Finset.sum_equiv (Fin.castOrderIso hLenD).toEquiv (by simp) fun u _ => ?_
      let uf : Fin n := (Fin.castOrderIso hLenD) u
      have huv : uf.1 = u.1 := rfl
      change (degL.getD u.1 0 : ℤ) * ((degL.getD u.1 0 : ℤ) - 1) *
        ((s2 : ℤ) - (D1L.getD u.1 0 : ℤ) + (degL.getD u.1 0 : ℤ) -
          ((degL.getD u.1 0 : ℤ) - 2) * ((degL.getD u.1 0 : ℤ) - 3)) = _
      rw [← huv, hdegZ uf, hD1Z uf, hs2Z]; rfl
    have ht2' : pnVal (tot2T2 n degL D1L gMasks degL M2P pnZero) =
        ∑ u : Fin n, ∑ v : Fin n, gVal G u v * (degZ G u - 1) *
          (degZ G v - D1Z G v + 2 * M2Z G u v - (degZ G v - 1) * (degZ G v - 2)) := by
      rw [ht2]
      refine Finset.sum_equiv (Fin.castOrderIso hLenG).toEquiv (by simp) fun u _ => ?_
      let uf : Fin n := (Fin.castOrderIso hLenG) u
      have huv : uf.1 = u.1 := rfl
      refine sum_congr rfl fun v _ => ?_
      change (if (gMasks.getD u.1 0).testBit v.1 then (1 : ℤ) else 0) * ((degL.getD u.1 0 : ℤ) - 1) *
        ((degL.getD v.1 0 : ℤ) - (D1L.getD v.1 0 : ℤ) + 2 * (getU6 (M2P.getD u.1 0) v.1 : ℤ) -
          ((degL.getD v.1 0 : ℤ) - 1) * ((degL.getD v.1 0 : ℤ) - 2)) = _
      rw [← huv, hdegZ uf, hdegZ v, hD1Z v, hM2Z uf v]; rfl
    have ht3' : pnVal (tot2T3 n degL 0 gMasks degL M2P pnZero) =
        ∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else
          M2Z G v w * (M2Z G v w + gVal G v w * (degZ G v + degZ G w - 4)) := by
      rw [ht3]
      refine Finset.sum_equiv (Fin.castOrderIso hLenG).toEquiv (by simp) fun v _ => ?_
      let vf : Fin n := (Fin.castOrderIso hLenG) v
      have hvv : vf.1 = v.1 := rfl
      refine sum_congr rfl fun w _ => ?_
      change (if v.1 = w.1 then (0 : ℤ) else (getU6 (M2P.getD v.1 0) w.1 : ℤ) *
        ((getU6 (M2P.getD v.1 0) w.1 : ℤ) + (if (gMasks.getD v.1 0).testBit w.1 then (1 : ℤ) else 0) *
          ((degL.getD v.1 0 : ℤ) + (degL.getD w.1 0 : ℤ) - 4))) =
        if vf = w then 0 else M2Z G vf w * (M2Z G vf w + gVal G vf w * (degZ G vf + degZ G w - 4))
      have hvw : (v.1 = w.1) ↔ vf = w := ⟨fun h => Fin.ext (hvv.trans h), fun h => hvv.symm.trans (congrArg Fin.val h)⟩
      by_cases h : v.1 = w.1
      · rw [if_pos h, if_pos (hvw.mp h)]
      · rw [if_neg h, if_neg (fun he => h (hvw.mpr he)), ← hvv, hM2Z vf w, hdegZ vf, hdegZ w]; rfl
    have hsum_ch := sum_cherries_B_compl_eq_n2 G hSym hIrr
    change ((∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) : ℕ) : ℤ) = _ at hsum_ch
    rw [ht1', ht2', ht3'] at htotZ
    have heqZ : (tot2 : ℤ) = ((∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) : ℕ) : ℤ) := by
      rw [hsum_ch]; push_cast at htotZ; linarith
    exact_mod_cast heqZ
  -- Prove PSD for M = lam*I - Q1 + 100*J
  let Q1 : Fin n → Fin n → ℤ := fun i j =>
    if i = j then -(β : ℤ) * degZ G i else M2Z G i j + (2 * (α : ℤ) - 1) * gVal G i j
  have hQ1_sym : ∀ i j, Q1 i j = Q1 j i := fun i j => by
    dsimp only [Q1]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, gVal_symm G hSym i j]
      congr 1; unfold M2Z; refine sum_congr rfl fun _ _ => mul_comm _ _
  have hPSD : ∀ z : Fin n → ℤ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then (lam : ℤ) else 0) - Q1 i j + 100) * z i * z j := by
    let M : Fin n → Fin n → ℤ := fun i j => (if i = j then (lam : ℤ) else 0) - Q1 i j + 100
    let L : Fin n → Fin n → ℤ := fun i t => getS12 (LP.getD i.1 0) t.1
    have hzeroLP : ∀ j < n, ∀ t ≥ j + 1, getS12 (LP.getD j 0) t = 0 := by
      have hz := chkMatDDGo_div4096 n (2 * α - 1) β lam LP 0 gMasks degL M2P LP (by omega) hDD
      intro j hj t ht; exact hz j (by omega) t (by omega)
    have hDD_rows := chkMatDDGo_sound n (2 * α - 1) β lam LP hLenLP hzeroLP 0 gMasks degL M2P LP
      (by omega) (by omega) (by omega) hDD
    have hαpos : 1 ≤ 2 * α := by omega
    refine psd_of_cholesky_dd (M := M) (L := L) (S_scale := 1000) (by norm_num)
      (fun i j => by dsimp only [M]; rw [hQ1_sym i j]; by_cases hij : i = j <;> simp [hij, Ne.symm]) ?_
    intro i
    have hrow := hDD_rows i.1 (by omega)
    simp only [add_zero] at hrow
    have hdiag_dot : ∑ t : Fin n, L i t * L i t =
        ((dotP12 (i.1 + 1) (LP.getD i.1 0) (LP.getD i.1 0)).1 : ℤ) -
        ((dotP12 (i.1 + 1) (LP.getD i.1 0) (LP.getD i.1 0)).2 : ℤ) := by
      have h0 := dotP12_full_of_zero (n := n) (i := i) (j := i) (hzeroLP i.1 i.2) (hzeroLP i.1 i.2)
      simpa [L] using h0
    have hMii : M i i = (lam : ℤ) + (β : ℤ) * degZ G i + 100 := by
      simp [M, Q1]
    have hsum_er : (∑ j ∈ univ.erase i, |1000 * M i j - ∑ t : Fin n, L i t * L j t|) =
        ∑ j : Fin n, if i.1 = j.1 then (0 : ℤ) else
          |1000 * (100 - ((getU6 (M2P.getD i.1 0) j.1 : ℤ) + ((2 * α - 1 : ℕ) : ℤ) * (if (gMasks.getD i.1 0).testBit j.1 then 1 else 0))) -
            (((dotP12 (Nat.min i.1 j.1 + 1) (LP.getD i.1 0) (LP.getD j.1 0)).1 : ℤ) -
             ((dotP12 (Nat.min i.1 j.1 + 1) (LP.getD i.1 0) (LP.getD j.1 0)).2 : ℤ))| := by
      have h1 : (∑ j ∈ univ.erase i, |1000 * M i j - ∑ t : Fin n, L i t * L j t|) =
          ∑ j : Fin n, if i = j then (0 : ℤ) else |1000 * M i j - ∑ t : Fin n, L i t * L j t| := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        congr 1; ext j; simp [Finset.mem_erase, ne_comm]
      rw [h1]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rw [if_neg hij, if_neg hne]
        have hdot := dotP12_full_of_zero (n := n) (i := i) (j := j) (hzeroLP i.1 i.2) (hzeroLP j.1 j.2)
        have hc2 : ((2 * α - 1 : ℕ) : ℤ) = 2 * (α : ℤ) - 1 := by
          rw [Int.ofNat_sub hαpos]; push_cast; ring
        have hMij : M i j = 100 - ((getU6 (M2P.getD i.1 0) j.1 : ℤ) +
            ((2 * α - 1 : ℕ) : ℤ) * (if (gMasks.getD i.1 0).testBit j.1 then 1 else 0)) := by
          simp only [M, Q1, hij, ↓reduceIte, hc2, ← hM2Z i j, G, gFn, gVal]; ring
        change |1000 * M i j - ∑ t : Fin n, getS12 (LP.getD i.1 0) t.1 * getS12 (LP.getD j.1 0) t.1| = _
        rw [hMij, hdot]
    rw [hsum_er, hMii, hdiag_dot, ← hdegZ i]
    exact hrow
  -- Now prove per-step bound and induction on r
  refine ⟨hIrr, hSym, hdmaxPos, ?_⟩
  have hStepBound : ∀ st ∈ steps,
      let (_, k, w, _, _, bHat, _) := st
      ∀ W : Finset (Fin n), W.card = w → B G W ≤ bHat := by
    intro st hst
    rcases st with ⟨r, k, w, crW, tErr, bHat, uPacked⟩
    have hOne := chkStepsList_mem hStepsB _ hst
    simp only [chkOneStep, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hOne
    obtain ⟨⟨⟨hkw, htPos⟩, huSumB⟩, hLtB⟩ := hOne
    let u : Fin n → ℤ := fun i => getS16 uPacked i.1
    have hu_sum : ∑ i : Fin n, u i = 0 := by
      have hs := pnEqZ_sound huSumB
      rw [sumPN_eq, pnVal_zero, zero_add] at hs
      rw [← hs]
      symm
      refine Finset.sum_equiv (Fin.castOrderIso (unpackS16_len n uPacked)).toEquiv (by simp) fun i _ => ?_
      have hi : i.1 < n := by simpa [unpackS16_len] using i.2
      simp only [RelIso.coe_fn_toEquiv, Fin.coe_orderIso_apply, Fin.val_cast,
        unpackS16_getD n uPacked i.1 hi, u]
    have hαpos : 1 ≤ 2 * α := by omega
    have hc2 : ((2 * α - 1 : ℕ) : ℤ) = 2 * (α : ℤ) - 1 := by rw [Int.ofNat_sub hαpos]; push_cast; ring
    have hCert_lt := pnLt_sound hLtB
    let v1L := buildV1L α β degL D1L
    let q1RS := buildQ1RowSums n β (2 * α - 1) 0 gMasks degL M2P
    let uL := unpackS16 n uPacked
    have hv1Len : v1L.length = n := by rw [buildV1L_len α β degL D1L (by omega), hLenD]
    have hq1Len : q1RS.length = n := by rw [buildQ1RowSums_len n β (2 * α - 1) 0 gMasks degL M2P (by omega) (by omega), hLenG]
    have huLen : uL.length = n := unpackS16_len n uPacked
    have hv1_eq : ∀ i : Fin n, pnVal (v1L.getD i.1 pnZero) = -D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i := fun i => by
      rw [buildV1L_getD α β degL D1L i.1 (by omega) (by omega), hD1Z i, hdegZ i]
    have hq1_eq : ∀ i : Fin n, pnVal (q1RS.getD i.1 pnZero) = ∑ j : Fin n, Q1 i j := fun i => by
      rw [buildQ1RowSums_getD n β (2 * α - 1) 0 gMasks degL M2P i.1 (by omega) (by omega) (by omega)]
      refine sum_congr rfl fun j _ => ?_
      simp only [add_zero, Q1, hc2, ← hM2Z i j, ← hdegZ i]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hne, G, gFn, gVal]
    have hsumV1 : pnVal (sumPN v1L pnZero) = ∑ i : Fin n, (-D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i) := by
      rw [sumPN_eq, pnVal_zero, zero_add]
      refine Finset.sum_equiv (Fin.castOrderIso hv1Len).toEquiv (by simp) fun i _ => ?_
      have hi : i.1 < n := by omega
      exact hv1_eq ⟨i.1, hi⟩
    have hsumQ1 : pnVal (sumPN q1RS pnZero) = ∑ i : Fin n, ∑ j : Fin n, Q1 i j := by
      rw [sumPN_eq, pnVal_zero, zero_add]
      refine Finset.sum_equiv (Fin.castOrderIso hq1Len).toEquiv (by simp) fun i _ => ?_
      have hi : i.1 < n := by omega
      exact hq1_eq ⟨i.1, hi⟩
    have hacc := stepAccumGo_eq n β (2 * α - 1) lam k (pnOfS crW) uL huLen 0 gMasks degL M2P v1L q1RS uL pnZero 0
      (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [pnVal_zero, zero_add, Nat.cast_zero, add_zero] at hacc
    have huMu_eq : pnVal (stepAccumGo n β (2 * α - 1) lam k (pnOfS crW) uL 0 gMasks degL M2P v1L q1RS uL pnZero 0).1 =
        ∑ i : Fin n, u i * ((lam : ℤ) * u i - ∑ j : Fin n, Q1 i j * u j) := by
      rw [hacc.1]
      refine Finset.sum_equiv (Fin.castOrderIso hLenG).toEquiv (by simp) fun i _ => ?_
      let i' : Fin n := (Fin.castOrderIso hLenG) i
      have hiv : i'.1 = i.1 := rfl
      have hq1u : (∑ j : Fin n, (if i.1 = j.1 then -((β : ℤ) * (degL.getD i.1 0 : ℤ))
          else (getU6 (M2P.getD i.1 0) j.1 : ℤ) + ((2 * α - 1 : ℕ) : ℤ) * (if (gMasks.getD i.1 0).testBit j.1 then 1 else 0)) *
          pnVal (uL.getD j.1 pnZero)) = ∑ j : Fin n, Q1 i' j * u j := by
        refine sum_congr rfl fun j _ => ?_
        rw [unpackS16_getD n uPacked j.1 j.2]
        congr 1
        simp only [Q1, hc2, ← hM2Z i' j, ← hdegZ i', hiv]
        by_cases hij : i' = j
        · subst hij; simp [hiv]
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext (hiv.trans h))
          simp [hij, hne, G, gFn, gVal, hiv]
      change pnVal (uL.getD i.1 pnZero) * ((lam : ℤ) * pnVal (uL.getD i.1 pnZero) - _) =
        u i' * ((lam : ℤ) * u i' - ∑ j : Fin n, Q1 i' j * u j)
      rw [hq1u, unpackS16_getD n uPacked i.1 i'.2]; rfl
    have herr_eq : ((stepAccumGo n β (2 * α - 1) lam k (pnOfS crW) uL 0 gMasks degL M2P v1L q1RS uL pnZero 0).2 : ℤ) =
        ∑ i : Fin n, (10 * ((n : ℤ) * (-D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i) +
            2 * (k : ℤ) * (∑ j : Fin n, Q1 i j)) -
          2 * ((lam : ℤ) * u i - ∑ j : Fin n, Q1 i j * u j) - unpackS crW) ^ 2 := by
      rw [hacc.2]
      refine Finset.sum_equiv (Fin.castOrderIso hLenG).toEquiv (by simp) fun i _ => ?_
      let i' : Fin n := (Fin.castOrderIso hLenG) i
      have hiv : i'.1 = i.1 := rfl
      have hq1u : (∑ j : Fin n, (if i.1 = j.1 then -((β : ℤ) * (degL.getD i.1 0 : ℤ))
          else (getU6 (M2P.getD i.1 0) j.1 : ℤ) + ((2 * α - 1 : ℕ) : ℤ) * (if (gMasks.getD i.1 0).testBit j.1 then 1 else 0)) *
          pnVal (uL.getD j.1 pnZero)) = ∑ j : Fin n, Q1 i' j * u j := by
        refine sum_congr rfl fun j _ => ?_
        rw [unpackS16_getD n uPacked j.1 j.2]
        congr 1
        simp only [Q1, hc2, ← hM2Z i' j, ← hdegZ i', hiv]
        by_cases hij : i' = j
        · subst hij; simp [hiv]
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext (hiv.trans h))
          simp [hij, hne, G, gFn, gVal, hiv]
      change (10 * ((n : ℤ) * pnVal (v1L.getD i.1 pnZero) + 2 * (k : ℤ) * pnVal (q1RS.getD i.1 pnZero)) -
        2 * ((lam : ℤ) * pnVal (uL.getD i.1 pnZero) - _) - pnVal (pnOfS crW)) ^ 2 = _
      rw [hq1u, unpackS16_getD n uPacked i.1 i'.2, ← hiv, hv1_eq i', hq1_eq i', pnVal_ofS]; rfl
    refine B_le_of_cert G hSym hIrr (α := α) (β := β) (lam := lam) (cJ := 100) (Du := 10)
      (tErr := tErr) (cR := unpackS crW) (k := k) (w := w) (B_hat := bHat) (u := u)
      hkw (by omega) (by norm_num) (Int.natCast_pos.mpr htPos) hu_sum Q1 (fun _ _ => rfl) hPSD ?_
    dsimp only
    change pnVal (pnAdd (pnAdd
      (pnMulN (2 * tErr * 100) (pnAdd (pnAdd
        (pnOfNat (n * n * (s2 + k * α * α)))
        (pnMulN (n * k) (sumPN v1L pnZero)))
        (pnMulN (k * k) (sumPN q1RS pnZero))))
      (pnOfNat ((2 * tErr * 100 * lam + tErr * tErr) * (n * k * w) +
        100 * (stepAccumGo n β (2 * α - 1) lam k (pnOfS crW) uL 0 gMasks degL M2P v1L q1RS uL pnZero 0).2)))
      (pnMulN (2 * tErr) (stepAccumGo n β (2 * α - 1) lam k (pnOfS crW) uL 0 gMasks degL M2P v1L q1RS uL pnZero 0).1)) <
      pnVal (pnOfNat (2 * tErr * 100 * n * n * (bHat + 1))) at hCert_lt
    simp only [pnVal_add, pnVal_mulN, pnVal_ofNat, hsumV1, hsumQ1, huMu_eq] at hCert_lt
    push_cast at hCert_lt
    rw [herr_eq] at hCert_lt
    rw [← hs2Z]
    have hL :
        2 * (tErr : ℤ) * 10 ^ 2 * ((n : ℤ) ^ 2 * ((s2 : ℤ) + (k : ℤ) * (α : ℤ) ^ 2) +
          (n : ℤ) * (k : ℤ) * (∑ i : Fin n, (-D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i)) +
          (k : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j)) +
        (2 * (tErr : ℤ) * 10 ^ 2 * (lam : ℤ) + (tErr : ℤ) ^ 2) * ((n : ℤ) * (k : ℤ) * (w : ℤ)) +
        2 * (tErr : ℤ) * (∑ i : Fin n, u i * ((lam : ℤ) * u i - ∑ j : Fin n, Q1 i j * u j)) +
        10 ^ 2 * (∑ i : Fin n, (10 * ((n : ℤ) * (-D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i) +
            2 * (k : ℤ) * (∑ j : Fin n, Q1 i j)) -
          2 * ((lam : ℤ) * u i - ∑ j : Fin n, Q1 i j * u j) - unpackS crW) ^ 2) =
        2 * (tErr : ℤ) * 100 * ((n : ℤ) * (n : ℤ) * ((s2 : ℤ) + (k : ℤ) * (α : ℤ) * (α : ℤ)) +
          (n : ℤ) * (k : ℤ) * (∑ i : Fin n, (-D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i)) +
          (k : ℤ) * (k : ℤ) * (∑ i : Fin n, ∑ j : Fin n, Q1 i j)) +
        ((2 * (tErr : ℤ) * 100 * (lam : ℤ) + (tErr : ℤ) * (tErr : ℤ)) * ((n : ℤ) * (k : ℤ) * (w : ℤ)) +
          100 * (∑ i : Fin n, (10 * ((n : ℤ) * (-D1Z G i + (1 - (2 * (α : ℤ) - 1) + (β : ℤ)) * degZ G i) +
            2 * (k : ℤ) * (∑ j : Fin n, Q1 i j)) -
          2 * ((lam : ℤ) * u i - ∑ j : Fin n, Q1 i j * u j) - unpackS crW) ^ 2)) +
        2 * (tErr : ℤ) * (∑ i : Fin n, u i * ((lam : ℤ) * u i - ∑ j : Fin n, Q1 i j * u j)) := by ring
    have hR : 2 * (tErr : ℤ) * 10 ^ 2 * (n : ℤ) ^ 2 * ((bHat : ℤ) + 1) =
        2 * (tErr : ℤ) * 100 * (n : ℤ) * (n : ℤ) * ((bHat : ℤ) + 1) := by ring
    rw [hL, hR]
    exact hCert_lt
  -- Now prove the induction for all r ≤ maxR
  have hSnumWalk : ∀ (expR : ℕ) (sts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      chkSnumSteps n snum expR sts = true →
      (∀ st ∈ sts, ∀ W : Finset (Fin n), W.card = st.2.2.1 → B G W ≤ st.2.2.2.2.2.1) →
      (∀ hr0 : 3 * (expR - 1) ≤ n, (canonGoodPerms G (expR - 1) hr0).card * dmax ≤ snum.getD (expR - 1) 0 * n.factorial) →
      1 ≤ expR →
      ∀ j ≤ sts.length, ∀ (hr : 3 * (expR - 1 + j) ≤ n),
        (canonGoodPerms G (expR - 1 + j) hr).card * dmax ≤ snum.getD (expR - 1 + j) 0 * n.factorial := by
    intro expR sts
    induction sts generalizing expR with
    | nil =>
      intro _ _ hbase _ j hj hr
      have hj0 : j = 0 := by simpa using hj
      subst hj0; simpa using hbase hr
    | cons st sts ih =>
      intro hchk hB hbase hexp j hj hr
      rcases st with ⟨r, k, w, crW, tErr, bHat, uPacked⟩
      simp only [chkSnumSteps, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hrEq, hkEq⟩, hkw⟩, hw3⟩, hsnumStep⟩, hchkTail⟩ := hchk
      cases j with
      | zero => simpa using hbase hr
      | succ j =>
        have hstep1 : ∀ hr1 : 3 * expR ≤ n,
            (canonGoodPerms G expR hr1).card * dmax ≤ snum.getD expR 0 * n.factorial := by
          intro hr1
          have hprev := hbase (by omega)
          have hw_eq : n - 3 * (expR - 1) = w := by omega
          have hsucc := canonGoodPerms_succ G hIrr (expR - 1) (by omega)
            (B_hat := bHat) (fun W hW => hB _ List.mem_cons_self W (by dsimp only; omega))
          have hexp_eq : expR - 1 + 1 = expR := by omega
          dsimp only at hsucc
          rw [hw_eq] at hsucc
          have hcard_eq : (canonGoodPerms G (expR - 1 + 1) (by omega)).card = (canonGoodPerms G expR hr1).card :=
            canonGoodPerms_congr hexp_eq _ _
          rw [hcard_eq] at hsucc
          have hposW : 0 < w * (w - 1) * (w - 2) := by
            have h1 : 0 < w := by omega
            have h2 : 0 < w - 1 := by omega
            have h3 : 0 < w - 2 := by omega
            exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
          have hmul : w * (w - 1) * (w - 2) * ((canonGoodPerms G expR hr1).card * dmax) ≤
              w * (w - 1) * (w - 2) * (snum.getD expR 0 * n.factorial) := by
            calc w * (w - 1) * (w - 2) * ((canonGoodPerms G expR hr1).card * dmax)
                = (w * (w - 1) * (w - 2) * (canonGoodPerms G expR hr1).card) * dmax := by ring
              _ ≤ (bHat * (canonGoodPerms G (expR - 1) (by omega)).card) * dmax :=
                  Nat.mul_le_mul_right dmax hsucc
              _ = bHat * ((canonGoodPerms G (expR - 1) (by omega)).card * dmax) := by ring
              _ ≤ bHat * (snum.getD (expR - 1) 0 * n.factorial) := Nat.mul_le_mul_left bHat hprev
              _ = (bHat * snum.getD (expR - 1) 0) * n.factorial := by ring
              _ = (snum.getD expR 0 * (w * (w - 1) * (w - 2))) * n.factorial := by rw [← hrEq, ← hsnumStep]
              _ = w * (w - 1) * (w - 2) * (snum.getD expR 0 * n.factorial) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hposW
        have hih := ih (expR + 1) hchkTail
          (fun x hx => hB x (List.mem_cons_of_mem _ hx))
          (fun hr1 => by simpa using hstep1 hr1)
          (by omega) j (by simp at hj; omega) (by omega)
        have heq : expR - 1 + (j + 1) = expR + 1 - 1 + j := by omega
        have hce : (canonGoodPerms G (expR - 1 + (j + 1)) hr).card =
            (canonGoodPerms G (expR + 1 - 1 + j) (by omega)).card := canonGoodPerms_congr heq _ _
        rw [hce, heq]
        exact hih
  intro r hr hr3
  match r with
  | 0 =>
    rw [canonGoodPerms_zero, hsnum0, mul_comm]
  | 1 =>
    have h1 := canonGoodPerms_one G hIrr (by omega)
    have hBu : B G univ = s2 := by
      have := B_univ_cast G
      rw [← hs2Z] at this
      exact_mod_cast this
    rw [hBu] at h1
    have hpos : 0 < n * (n - 1) * (n - 2) := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hmul : n * (n - 1) * (n - 2) * ((canonGoodPerms G 1 hr3).card * dmax) =
        n * (n - 1) * (n - 2) * (snum.getD 1 0 * n.factorial) := by
      calc n * (n - 1) * (n - 2) * ((canonGoodPerms G 1 hr3).card * dmax)
          = (n * (n - 1) * (n - 2) * (canonGoodPerms G 1 hr3).card) * dmax := by ring
        _ = (s2 * n.factorial) * dmax := by rw [h1]
        _ = (s2 * dmax) * n.factorial := by ring
        _ = (snum.getD 1 0 * (n * (n - 1) * (n - 2))) * n.factorial := by rw [hsnum1]
        _ = n * (n - 1) * (n - 2) * (snum.getD 1 0 * n.factorial) := by ring
    exact le_of_eq (Nat.eq_of_mul_eq_mul_left hpos hmul)
  | 2 =>
    have h2 := canonGoodPerms_two G hIrr hn6
    rw [← htot2Eq] at h2
    have hpos : 0 < n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    have hmul : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * ((canonGoodPerms G 2 hr3).card * dmax) =
        n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (snum.getD 2 0 * n.factorial) := by
      calc n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * ((canonGoodPerms G 2 hr3).card * dmax)
          = (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (canonGoodPerms G 2 hr3).card) * dmax := by ring
        _ = (tot2 * n.factorial) * dmax := by rw [h2]
        _ = (tot2 * dmax) * n.factorial := by ring
        _ = (snum.getD 2 0 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5))) * n.factorial := by rw [hsnum2]
        _ = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (snum.getD 2 0 * n.factorial) := by ring
    exact le_of_eq (Nat.eq_of_mul_eq_mul_left hpos hmul)
  | r + 3 =>
    have hbase2 : ∀ hr2 : 3 * 2 ≤ n, (canonGoodPerms G 2 hr2).card * dmax ≤ snum.getD 2 0 * n.factorial := by
      intro hr2
      have h2 := canonGoodPerms_two G hIrr hn6
      rw [← htot2Eq] at h2
      have hpos : 0 < n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      have hmul : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * ((canonGoodPerms G 2 hr2).card * dmax) =
          n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (snum.getD 2 0 * n.factorial) := by
        calc n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * ((canonGoodPerms G 2 hr2).card * dmax)
            = (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (canonGoodPerms G 2 hr2).card) * dmax := by ring
          _ = (tot2 * n.factorial) * dmax := by rw [h2]
          _ = (tot2 * dmax) * n.factorial := by ring
          _ = (snum.getD 2 0 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5))) * n.factorial := by rw [hsnum2]
          _ = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (snum.getD 2 0 * n.factorial) := by ring
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left hpos hmul)
    have hw := hSnumWalk 3 steps hsnumSt hStepBound (fun hr2 => hbase2 hr2) (by omega) (r + 1) (by omega) (by omega)
    have heq : 3 - 1 + (r + 1) = r + 3 := by omega
    have hce : (canonGoodPerms G (r + 3) hr3).card = (canonGoodPerms G (3 - 1 + (r + 1)) (by omega)).card :=
      canonGoodPerms_congr heq.symm _ _
    rw [hce, ← heq]
    exact hw

-- GT soundness: shortTag → gFn
lemma shiftMaskBy_eq : ∀ k m, shiftMaskBy k m = m / 2 ^ k
  | 0, m => by simp [shiftMaskBy]
  | k + 1, m => by
    rw [shiftMaskBy, shiftMaskBy_eq k (m / 2), Nat.div_div_eq_div_mul, pow_succ']

lemma chkGTIRow_sound (ti ker : ℕ) : ∀ (tjs : List ℕ) (gi s : ℕ),
    chkGTIRow ti ker (gi / 2 ^ s) tjs = true →
    ∀ j < tjs.length, gi.testBit (j + s) = false → notShortPairFast ti (tjs.getD j 0) ker = true
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | tj :: tjs, gi, s, h, j, hj, hbit => by
    simp only [chkGTIRow, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [zero_add] at hbit
      simp only [List.getD_cons_zero]
      have h1 := h.1
      rw [div_pow_mod_two_eq, hbit] at h1
      simpa using h1
    | succ j =>
      have hdiv : (gi / 2 ^ s) / 2 = gi / 2 ^ (s + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv] at h
      exact chkGTIRow_sound ti ker tjs gi (s + 1) h.2 j (by simp at hj; omega)
        (by rw [show j + (s + 1) = j + 1 + s by omega]; exact hbit)

lemma chkGTIGo_sound (ker : ℕ) : ∀ (i0 : ℕ) (gs ts : List ℕ),
    gs.length = ts.length →
    chkGTIGo ker i0 gs ts = true →
    ∀ i j, i < j → j < gs.length → (gs.getD i 0).testBit (j + i0) = false →
      notShortPairFast (ts.getD i 0) (ts.getD j 0) ker = true
  | _, [], [], _, _, _, _, hij, hj, _ => by simp at hj
  | _, [], _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | i0, gi :: gs, ti :: ts, hlen, h, i, j, hij, hj, hbit => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [chkGTIGo, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hbit ⊢
        rw [shiftMaskBy_eq] at h
        exact chkGTIRow_sound ti ker ts gi (i0 + 1) h.1 j (by simp at hj; omega)
          (by rw [show j + (i0 + 1) = j + 1 + i0 by omega]; exact hbit)
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getD_cons_succ] at hbit ⊢
        exact chkGTIGo_sound ker (i0 + 1) gs ts hlen h.2 i j (by omega) (by simp at hj; omega)
          (by rw [show j + (i0 + 1) = j + 1 + i0 by omega]; exact hbit)

lemma popcnt169_eq_sum_fin (m : ℕ) :
    popcnt169 m = ∑ i : Fin 169, if m.testBit i.1 then 1 else 0 := by
  rw [popcnt169_eq, card_filter, ← Fin.sum_univ_eq_sum_range]

lemma notShortPairFast_sound {a b : ℕ} (h : notShortPairFast a b JG11.ker = true) :
    ¬ (popcnt169 (a ^^^ b) ≤ 80 ∨ popcnt169 ((a ^^^ b) ^^^ JG11.ker) ≤ 80) := by
  unfold notShortPairFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := popXor2Go_eq 169 a b JG11.ker 0 0
  rw [zero_add, ← popcnt169_eq_sum_fin] at h1 h2
  rw [h1, h2] at h
  omega

lemma short_implies_gFn {n : ℕ} {clsL clsTags gMasks : List ℕ}
    (hSym : ∀ i j : Fin n, gFn gMasks n i j = gFn gMasks n j i)
    (hGT : chkGTI n clsL clsTags gMasks = true)
    {i j : Fin n} (hij : i ≠ j)
    (hsh : popcnt169 (JG11.tag (clsL.getD i.1 0) ^^^ JG11.tag (clsL.getD j.1 0)) ≤ 80 ∨
           popcnt169 ((JG11.tag (clsL.getD i.1 0) ^^^ JG11.tag (clsL.getD j.1 0)) ^^^ JG11.ker) ≤ 80) :
    gFn gMasks n i j = true := by
  simp only [chkGTI, Bool.and_eq_true, beq_iff_eq] at hGT
  obtain ⟨⟨⟨hLenT, hLenG⟩, hTags⟩, hGo⟩ := hGT
  have hti : clsTags.getD i.1 0 = JG11.tag (clsL.getD i.1 0) :=
    beq_iff_eq.mp (allFinAux_sound hTags i.1 i.2)
  have htj : clsTags.getD j.1 0 = JG11.tag (clsL.getD j.1 0) :=
    beq_iff_eq.mp (allFinAux_sound hTags j.1 j.2)
  cases hgb : gFn gMasks n i j
  · exfalso
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hns := chkGTIGo_sound JG11.ker 0 gMasks clsTags (by omega) hGo i.1 j.1 hlt (by omega)
        (by simpa [gFn] using hgb)
      rw [hti, htj] at hns
      exact notShortPairFast_sound hns hsh
    · have hgb' : gFn gMasks n j i = false := by rw [hSym j i, hgb]
      have hns := chkGTIGo_sound JG11.ker 0 gMasks clsTags (by omega) hGo j.1 i.1 hgt (by omega)
        (by simpa [gFn] using hgb')
      rw [hti, htj] at hns
      rw [Nat.xor_comm] at hsh
      exact notShortPairFast_sound hns hsh
  · rfl

lemma choose_22_13 : Nat.choose 22 13 = 497420 := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega)]
  decide

lemma ch16_eq (r : ℕ) (hr : r ≤ 16) : ch16.getD r 0 = Nat.choose 16 r := by
  have h : allFinAux (fun k => ch16.getD k 0 == Nat.choose 16 k) 17 = true := by decide
  exact beq_iff_eq.mp (allFinAux_sound h r (by omega))

lemma ch8_eq (r : ℕ) (hr : r ≤ 8) : ch8.getD r 0 = Nat.choose 8 r := by
  have h : allFinAux (fun k => ch8.getD k 0 == Nat.choose 8 k) 9 = true := by decide
  exact beq_iff_eq.mp (allFinAux_sound h r (by omega))

end Soundness

end Ra05Data

