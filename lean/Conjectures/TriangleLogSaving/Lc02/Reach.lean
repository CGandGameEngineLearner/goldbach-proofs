import Conjectures.TriangleLogSaving.Lc02.Resid

namespace LC02

private lemma geom_complete (p : ℕ) (hp : 0 < p) (k : ℕ) :
    ∃ q : ℕ, 2^(k*p) = (2^p-1)*q + 1 ∧ ∀ i, i < k*p → p ∣ i → q.testBit i = true := by
  have hpow : 1 < (2:ℕ)^p := Nat.one_lt_two_pow hp.ne'
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨q,hq,hbit⟩ := ih
    refine ⟨2^p*q+1,?_,?_⟩
    · rw [Nat.succ_mul,pow_add,hq]
      have h : (2:ℕ)^p-1+1=2^p := Nat.sub_add_cancel hpow.le
      calc
        _ = (2^p-1)*(2^p*q) + 2^p := by ring
        _ = _ := by rw [mul_add,mul_one,add_assoc,h]
    · intro i hi hd
      rw [Nat.succ_mul] at hi
      rw [Nat.testBit_two_pow_mul_add q hpow]
      split
      next h =>
        apply Nat.testBit_one_eq_true_iff_self_eq_zero.mpr
        by_contra hne
        exact h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
      next h =>
        exact hbit (i-p) (by omega) (Nat.dvd_sub hd (dvd_refl p))

private lemma pulse_complete (p i : ℕ) (hp : 0 < p) (hi : i < (width / p + 3)*p)
    (hd : p ∣ i) : (pulse p).testBit i = true := by
  obtain ⟨q,hq,hq'⟩ := geom_complete p hp (width / p + 3)
  have hpow : 1 < (2:ℕ)^p := Nat.one_lt_two_pow hp.ne'
  have he : pulse p = q := by
    rw [pulse,Nat.one_shiftLeft,Nat.one_shiftLeft,hq,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left q (by omega)
  rw [he]
  exact hq' i hi hd

private lemma low_fold (f : ℕ → ℕ) (l : List ℕ) (m b : ℕ) :
    (l.foldl (fun a z => a ||| f z) b).testBit m = true ↔
      b.testBit m = true ∨ ∃ z ∈ l, (f z).testBit m = true := by
  induction l generalizing b with
  | nil => simp
  | cons z l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, or_assoc]
    simp

private lemma low_member {r m : ℕ} {cert : List ℕ}
    (hm : (mask r).testBit m = true) (hb : (marks r).testBit m = true)
    (hc : checkR r cert = true) : ∃ c ∈ cert, c % 262144 = m ∧ recordR r c = true := by
  rw [checkR, Bool.and_eq_true] at hc
  obtain ⟨hz,ha⟩ := hc
  have he := congrArg (fun w : ℕ => w.testBit m) (eq_of_beq hz)
  simp only [Nat.testBit_and, Nat.testBit_xor, hm, hb, Nat.zero_testBit] at he
  have hf : (flags cert).testBit m = true := by
    cases ht : (flags cert).testBit m <;> simp_all only [Bool.true_and, Bool.true_xor,
      Bool.not_false]
  have hw := (low_fold (fun c => 1 <<< (c % 262144)) cert m 0).mp hf
  rcases hw with h | ⟨c,hc,hbit⟩
  · simp at h
  · refine ⟨c,hc,?_,List.all_eq_true.mp ha c hc⟩
    simpa [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm] using hbit

private lemma exactHit (p u m : ℕ)
    (hp : 0 < p) (hu : u < p) (hm : m < width) (hd : p ∣ u+m) :
    (if p < width then pulse p >>> u
      else if u = 0 then (1 : ℕ) else if p-u < width then 1 <<< (p-u) else 0).testBit m = true := by
  split
  · rw [Nat.testBit_shiftRight]
    apply pulse_complete p _ hp _ hd
    have h₁ := Nat.mod_add_div width p
    have h₂ := Nat.mod_lt width hp
    rw [add_mul (width / p) 3, mul_comm (width / p)]
    omega
  next h =>
    by_cases he : u+m = 0
    · rw [ite_eq_left (by omega : u = 0)]
      exact Nat.testBit_one_eq_true_iff_self_eq_zero.mpr (by omega)
    have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd
    have heq : u+m = p := by
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < u+m-p) (Nat.dvd_sub hd (dvd_refl p))
      omega
    rw [ite_eq_right (by omega : u ≠ 0), ite_eq_left (by omega : p-u < width)]
    simp [Nat.one_shiftLeft,(by omega : p-u=m)]

private lemma markHit {r m z i : ℕ} (hz : z ∈ allKey) (hm : m < width)
    (hd : pk z ∣ cell (r+15015*m) i) : (markAt r z i).testBit m = true := by
  obtain ⟨hp,hv⟩ := keyGood hz
  have hp0 : 0 < pk z := by omega
  apply exactHit _ _ _ hp0 (Nat.mod_lt _ hp0) hm
  have hu : cell r i * invKey z % pk z ≡ cell r i * invKey z [MOD pk z] := Nat.mod_mod _ _
  have hm' : m ≡ m*(2*15015*invKey z) [MOD pk z] := by
    simpa only [mul_one] using hv.symm.mul_left m
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    _ ≡ cell r i * invKey z + m*(2*15015*invKey z) [MOD pk z] := hu.add hm'
    _ = cell (r+15015*m) i * invKey z := by unfold cell; ring
    _ ≡ 0 [MOD pk z] := (dvd_mul_of_dvd_left hd (invKey z)).modEq_zero_nat

private lemma bigHit {r m i z : ℕ} (hr : r < 15015) (hm : m < width) (hi : i < 3)
    (hz : z ∈ extr) (hd : pk z ∣ cell (r+15015*m) i) (hl : D*pk z < cell (r+15015*m) i) :
    (markLast r z).testBit m = true := by
  have ha : z ∈ allKey := List.mem_append_right _ hz
  have hp := (keyGood ha).1
  have hh := Nat.mul_le_mul_left D hp
  have hi' : i = 2 := by
    unfold width at hm
    unfold D at hh hl
    unfold cell N k at hl
    omega
  subst i
  have hb : cutAt z ≤ m := by
    unfold cutAt cell N k
    unfold cell N k at hl
    omega
  rw [markLast,Nat.testBit_shiftLeft,decide_eq_true hb,Bool.true_and,Nat.testBit_shiftRight,
    Nat.add_sub_of_le hb]
  exact markHit ha hm hd

private lemma reached {r m i : ℕ} (hr : r < 15015) (hm : m < width)
    (hj : r + 15015*m ∈ A) (hi : i < 3) (hw : W weight (cell (r+15015*m) i) ≠ 0) :
    (marks r).testBit m = true := by
  rw [marks,Nat.testBit_or,Bool.or_eq_true,low_fold,low_fold]
  rcases trigger (goodCell hj hi) hw with ⟨z,hz,hd⟩|⟨z,hz,hd,hx⟩
  · have hx := markHit (List.mem_append_left extr hz) hm hd
    refine .inl <| .inr ⟨z,hz,?_⟩
    simp only [markAny,Nat.testBit_or,Bool.or_eq_true]
    interval_cases i
    · exact .inl (.inl hx)
    · exact .inl (.inr hx)
    · exact .inr hx
  · exact .inr <| .inr ⟨z,hz,bigHit hr hm hi hz hd hx⟩

private lemma rpass {r m : ℕ} {cert : List ℕ} (hr : r < 15015) (hm : m < width)
    (hj : r + 15015*m ∈ A) (hu : (mask r).testBit m = true)
    (hc : checkR r cert = true) : Residual (r + 15015*m) := by
  by_cases hw : ∀ i < 3, W weight (cell (r+15015*m) i) = 0
  · rw [Residual,rthree,hw 0 (by decide),hw 1 (by decide),hw 2 (by decide),add_zero,add_zero,
      abs_zero]
    split <;> decide
  push Not at hw
  obtain ⟨i,hi,hi'⟩ := hw
  obtain ⟨c,_,he,h⟩ := low_member hu (reached hr hm hj hi hi') hc
  rw [← he] at hj ⊢
  exact fromRecord hj h

def Clears (lo hi : ℕ) : Prop :=
  ∀ r, lo ≤ r → r < hi → wheel r = true → ∃ cert, checkR r cert = true

lemma fromBlock {lo hi : ℕ} {f : ℕ → List ℕ}
    (h : blockOK lo hi f = true) : Clears lo hi := by
  intro r hr hs hw
  have hh := List.all_eq_true.mp h r (List.mem_range'_1.mpr ⟨hr,by omega⟩)
  exact ⟨f r,by simpa only [hw,Bool.not_true,Bool.false_or] using hh⟩

lemma mergeClear {lo mid hi : ℕ} (a : Clears lo mid) (b : Clears mid hi) :
    Clears lo hi := by
  intro r hr hs hw
  by_cases h : r < mid
  · exact a r hr h hw
  · exact b r (by omega) hs hw

lemma solveUpper (h : Clears 0 15015) : ∀ (r : ℕ) (S T : Fin r → Finset ℕ), valid r S T → r ≤ 12 := by
  refine upper weight (fun p hp => by rw [weight,ite_eq_left hp]) excepts.toFinset
    (excepts.toFinset_card_le.trans (by decide +kernel)) ?_
  intro j hj
  have hr := Nat.mod_lt j (by decide : 0 < 15015)
  obtain ⟨hm,hu⟩ := coverA hj
  obtain ⟨c,hc⟩ := h _ (Nat.zero_le _) hr (wheelA hj)
  have hj' : j % 15015+15015*(j/15015) ∈ A := by rw [Nat.mod_add_div];exact hj
  have hw := rpass hr hm hj' hu hc
  rw [Nat.mod_add_div] at hw
  exact hw

end LC02
