import Conjectures.TriangleLogSaving.Dn03.NearData
import Conjectures.TriangleLogSaving.Dn03.Sieve


namespace DN03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def lowCodes : List ℕ :=
  [35743822,35824745,35972575,36023805,36122413,36219339,36236171,36382340,
    36431568,36465325,36513250,36565031,36711851,36727749,36809176]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def lowPulse (r z : ℕ) : ℕ :=
  let p := z / 8192
  let v := z % 8192
  three p v base >>> (2*r*v % p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def lowBits (r : ℕ) : ℕ :=
  lowCodes.foldl (fun b z => b ||| lowPulse r z) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def lowEntry (r c : ℕ) : Bool :=
  let j := r + 15015 * (c % 262144)
  let a := c / 262144
  if a = 0 then
    lowCodes.all fun z =>
      let p := z / 8192
      [0,1,2].all fun i =>
        let x := cell j i
        if x % p = 0 then
          let q := x / p
          if D < q then endList.contains (endKey p j)
          else nearList.contains (nearKey p q j)
        else true
  else
    let d := a / 3
    let x := N - cell j (a % 3)
    decide (2 ≤ d ∧ d < x ∧ x % d = 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def lowFlags (cert : List ℕ) : ℕ :=
  cert.foldl (fun b c => b ||| (1 <<< (c % 262144))) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def lowOK (r : ℕ) (cert : List ℕ) : Bool :=
  ((mask r &&& lowBits r &&& (lowBits r ^^^ lowFlags cert)) == 0) &&
    cert.all (lowEntry r)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma lowCodes_ok :
    ((List.range 139).all fun i =>
      let p := 4363+i
      (lowCodes.any fun z => decide (z / 8192 = p ∧ 2*15015*(z % 8192) % p = 1)) ||
      [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67].any fun d =>
        decide (2 ≤ d ∧ d < p ∧ p % d = 0)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma low_code {p : ℕ} (hp : 4363 ≤ p) (hp' : p ≤ 4501) (hpp : p.Prime) :
    ∃ z ∈ lowCodes, z / 8192 = p ∧ 2*15015*(z % 8192) ≡ 1 [MOD p] := by
  have h := List.all_eq_true.mp lowCodes_ok (p-4363) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [Nat.add_sub_of_le hp, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨z,hz,he⟩ | ⟨d,_,hd⟩
  · obtain ⟨he₁,he₂⟩ := of_decide_eq_true he
    exact ⟨z,hz,he₁,he₂.trans (Nat.mod_eq_of_lt hpp.one_lt).symm⟩
  · obtain ⟨hd₁,hd₂,hd₃⟩ := of_decide_eq_true hd
    have h := Nat.minFac_le_of_dvd hd₁ (Nat.dvd_of_mod_eq_zero hd₃)
    rw [hpp.minFac_eq] at h
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma pulse_complete (p i : ℕ) (hp : 0 < p) (hi : i < (width / p + 3)*p)
    (hd : p ∣ i) : (pulse p).testBit i = true := by
  obtain ⟨q,hq,hq'⟩ := geom_complete p hp (width / p + 3)
  have hpow : 1 < (2:ℕ)^p := Nat.one_lt_two_pow hp.ne'
  have he : pulse p = q := by
    rw [pulse,Nat.one_shiftLeft,Nat.one_shiftLeft,hq,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left q (by omega)
  rw [he]
  exact hq' i hi hd

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma low_hit (r m p v i : ℕ) (hp : 0 < p)
    (hv : 2*15015*v ≡ 1 [MOD p])
    (hm : m < width) (hi : i < 3) (hd : p ∣ cell (r+15015*m) i) :
    (three p v base >>> (2*r*v % p)).testBit m = true := by
  let a := base + i*jump
  have hform : cell (r+15015*m) i = a + 2*(r+15015*m) := by
    unfold cell N k a base jump
    ring
  have hbit : (pulse p).testBit (a*v % p + (2*r*v % p + m)) = true := by
    apply pulse_complete p _ hp
    · have h₁ := Nat.mod_lt (a*v) hp
      have h₂ := Nat.mod_lt (2*r*v) hp
      have h₃ := Nat.mod_add_div width p
      have h₄ := Nat.mod_lt width hp
      rw [add_mul (width / p) 3, mul_comm (width / p)]
      omega
    · have h₁ : a*v % p ≡ a*v [MOD p] := Nat.mod_mod _ _
      have h₂ : 2*r*v % p ≡ 2*r*v [MOD p] := Nat.mod_mod _ _
      have h₃ : m ≡ m*(2*15015*v) [MOD p] := by
        simpa only [mul_one] using hv.symm.mul_left m
      apply Nat.modEq_zero_iff_dvd.mp
      calc
        _ ≡ a*v+(2*r*v+m*(2*15015*v)) [MOD p] := h₁.add (h₂.add h₃)
        _ = cell (r+15015*m) i * v := by rw [hform]; ring
        _ ≡ 0 [MOD p] := (dvd_mul_of_dvd_left hd v).modEq_zero_nat
  simp only [three, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
  unfold a at hbit
  interval_cases i
  · exact Or.inl (Or.inl (by simpa only [zero_mul,add_zero] using hbit))
  · exact Or.inl (Or.inr (by simpa only [one_mul] using hbit))
  · exact Or.inr hbit

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma low_fold (f : ℕ → ℕ) (l : List ℕ) (m b : ℕ) :
    (l.foldl (fun a z => a ||| f z) b).testBit m = true ↔
      b.testBit m = true ∨ ∃ z ∈ l, (f z).testBit m = true := by
  induction l generalizing b with
  | nil => simp
  | cons z l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, or_assoc]
    simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma low_member {r m : ℕ} {cert : List ℕ}
    (hm : (mask r).testBit m = true) (hb : (lowBits r).testBit m = true)
    (hc : lowOK r cert = true) : ∃ c ∈ cert, c % 262144 = m ∧ lowEntry r c = true := by
  rw [lowOK, Bool.and_eq_true] at hc
  obtain ⟨hz,ha⟩ := hc
  have he := congrArg (fun w : ℕ => w.testBit m) (eq_of_beq hz)
  simp only [Nat.testBit_and, Nat.testBit_xor, hm, hb, Nat.zero_testBit] at he
  have hf : (lowFlags cert).testBit m = true := by
    cases ht : (lowFlags cert).testBit m <;> simp_all only [Bool.true_and, Bool.true_xor,
      Bool.not_false]
  have hw := (low_fold (fun c => 1 <<< (c % 262144)) cert m 0).mp hf
  rcases hw with h | ⟨c,hc,hbit⟩
  · simp at h
  · refine ⟨c,hc,?_,List.all_eq_true.mp ha c hc⟩
    simpa [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm] using hbit

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma low_entry_good {j p q i r c z : ℕ} (hj : j ∈ A) (hp : 0 < p)
    (hz : z ∈ lowCodes) (hzp : z / 8192 = p) (hi : i < 3) (he : cell j i = p*q)
    (hc : lowEntry r c = true) (hr : r + 15015*(c % 262144) = j) :
    (D < q → endKey p j ∈ endList) ∧ (q ≤ D → nearKey p q j ∈ nearList) := by
  unfold lowEntry at hc
  dsimp only at hc
  rw [hr] at hc
  split at hc
  · have h := List.all_eq_true.mp hc z hz
    rw [hzp] at h
    have hi' : i ∈ ([0,1,2] : List ℕ) := by interval_cases i <;> simp
    have ha := List.all_eq_true.mp h i hi'
    rw [he, Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left q hp] at ha
    constructor
    · intro hq
      rw [ite_eq_left hq] at ha
      exact List.contains_iff_mem.mp ha
    · intro hq
      rw [ite_eq_right hq.not_gt] at ha
      exact List.contains_iff_mem.mp ha
  · have hm : cell j (c / 262144 % 3) ∈ col j :=
      Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
    have hpr := ((Finset.mem_filter.mp hj).2 _ hm).2.2.1
    obtain ⟨hd₁,hd₂,hd₃⟩ := of_decide_eq_true hc
    have h := Nat.minFac_le_of_dvd hd₁ (Nat.dvd_of_mod_eq_zero hd₃)
    rw [hpr.minFac_eq] at h
    exact False.elim (hd₂.not_ge h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma low_sound {j p q i : ℕ} (hj : j ∈ A) (hp : 4363 ≤ p) (hp' : p ≤ 4501)
    (hpp : p.Prime) (hi : i < 3) (he : cell j i = p*q) {cert : List ℕ}
    (hc : lowOK (j % 15015) cert = true) :
    (D < q → endKey p j ∈ endList) ∧ (q ≤ D → nearKey p q j ∈ nearList) := by
  obtain ⟨z,hz,hzp,hv⟩ := low_code hp hp' hpp
  obtain ⟨hw,hm⟩ := coverA hj
  have hb : (lowBits (j % 15015)).testBit (j / 15015) = true := by
    apply (low_fold (lowPulse (j % 15015)) lowCodes (j / 15015) 0).mpr
    refine Or.inr ⟨z,hz,?_⟩
    unfold lowPulse
    dsimp only
    rw [hzp]
    apply low_hit _ _ _ _ _ hpp.pos hv hw hi
    rw [Nat.mod_add_div, he]
    exact dvd_mul_right _ _
  obtain ⟨c,_,hc₁,hc₂⟩ := low_member hm hb hc
  exact low_entry_good hj hpp.pos hz hzp hi he hc₂ (by rw [hc₁,Nat.mod_add_div])

end DN03
