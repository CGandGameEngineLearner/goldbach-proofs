import Mathlib
import Conjectures.TriangleLogSaving.Hj05.TableProof
import Conjectures.TriangleLogSaving.Hj05.Negative
import Conjectures.TriangleLogSaving.Hj05.DataChecked

namespace H5

def tile (A B : Finset ℕ) : Prop :=
  A.card = 64 ∧ B.card = 64 ∧
  ∀ r ∈ Finset.range 4096, ((A ×ˢ B).filter fun z => (z.1+z.2) % 4096 = r).card = 1

def splitAt (A : Finset ℕ) (i : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x % 2^i = y % 2^i ∧ x % 2^(i+1) ≠ y % 2^(i+1)

def ok (n m : ℕ) (A : Finset ℕ) : Prop :=
  ∀ i < n, splitAt A i → m.testBit i = true

end H5

namespace H5

private def startAt (i : ℕ) : ℕ :=
  if i = 0 then 0 else primeAt (i - 1) + 1

private def scanAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scanAll f n

private theorem scanAll_iff (f : ℕ → Bool) (n : ℕ) :
    scanAll f n = true ↔ ∀ j < n, f j = true := by
  induction n with
  | zero => simp [scanAll]
  | succ n ih =>
    rw [scanAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,h⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact h j hj'
      · exact hn
    · intro h
      exact ⟨h n (by omega), fun j hj => h j (by omega)⟩

private def testPrime (x : ℕ) : Bool :=
  decide (2 ≤ x) && scanAll (fun j => decide (j+2 < x → x % (j+2) ≠ 0)) 25

private theorem testPrime_iff (x : ℕ) (hx : x ≤ 709) :
    testPrime x = true ↔ x.Prime := by
  simp only [testPrime, Bool.and_eq_true, scanAll_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hx2, h⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hx2, ?_⟩
    intro d hd hds hdiv
    have h1 : x.sqrt < 27 := Nat.sqrt_lt.mpr (by omega)
    have h2 : x.sqrt < x := Nat.sqrt_lt_self (by omega)
    have hw := h (d-2) (by omega)
    rw [Nat.sub_add_cancel hd] at hw
    exact hw (by omega) (Nat.mod_eq_zero_of_dvd hdiv)
  · intro hp
    obtain ⟨hx2,h⟩ := Nat.prime_def_lt'.mp hp
    refine ⟨hx2, ?_⟩
    intro j _ hj he
    exact h (j+2) (by omega) hj (Nat.dvd_of_mod_eq_zero he)

private def gapCheck (i : ℕ) : Bool :=
  testPrime (primeAt i) && decide (primeAt i ≤ 709) &&
  decide (startAt i ≤ primeAt i) &&
  scanAll (fun j => !testPrime (startAt i + j)) (primeAt i - startAt i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem gapChecks : scanAll gapCheck 127 = true := by
  decide +kernel

private theorem primeAt_checks (i : ℕ) (hi : i < 127) :
    (primeAt i).Prime ∧ primeAt i ≤ 709 ∧ startAt i ≤ primeAt i ∧
      ∀ j : Fin (primeAt i - startAt i), ¬ (startAt i + j).Prime := by
  have h := (scanAll_iff _ _).mp gapChecks i hi
  simp only [gapCheck, Bool.and_eq_true, decide_eq_true_eq, scanAll_iff] at h
  obtain ⟨⟨⟨hp, hb⟩, hs⟩, ht⟩ := h
  refine ⟨(testPrime_iff _ hb).mp hp, hb, hs, ?_⟩
  intro j hj
  have hn := ht j.val j.isLt
  rw [(testPrime_iff _ (by omega)).mpr hj] at hn
  contradiction

private theorem count_gap {a b : ℕ} (h : a ≤ b)
    (hn : ∀ j : Fin (b-a), ¬ (a + j).Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hb : ¬ b.Prime := by
      simpa only [Nat.add_sub_of_le hab] using hn ⟨b-a,by omega⟩
    rw [Nat.count_succ, ite_eq_right hb, Nat.add_zero]
    exact ih (fun j => hn ⟨j.val,by omega⟩)

private theorem primeAt_count (i : ℕ) (hi : i < 127) : Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero =>
    obtain ⟨_,_,hs,hg⟩ := primeAt_checks 0 hi
    rw [count_gap hs hg]
    exact Nat.count_zero Nat.Prime
  | succ i ih =>
    obtain ⟨_,_,hs,hg⟩ := primeAt_checks (i+1) hi
    have hi' : i < 127 := by omega
    have hp := (primeAt_checks i hi').1
    rw [count_gap hs hg, show startAt (i+1) = primeAt i + 1 by simp [startAt],
      Nat.count_succ, ite_eq_left hp, ih hi']

theorem primeAt_spec (i : ℕ) (hi : i < 127) :
    primeAt i = Nat.nth Nat.Prime i ∧ (primeAt i).Prime ∧ primeAt i ≤ 709 := by
  obtain ⟨hp,hb,_⟩ := primeAt_checks i hi
  refine ⟨?_,hp,hb⟩
  have hn : Nat.nth Nat.Prime (Nat.count Nat.Prime (primeAt i)) = primeAt i :=
    Nat.nth_count hp
  rw [primeAt_count i hi] at hn
  exact hn.symm

end H5

namespace H5
open scoped Classical

noncomputable def bit (q l : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0:ℕ) else 1

noncomputable def sign (q l : ℕ) : Bool :=
  if l = 2 then decide (q % 8 = 3 ∨ q % 8 = 5)
  else (decide (bit l q = 1)) ^^ (decide (l % 4 = 3 ∧ q % 4 = 3))

theorem bit_le (q l : ℕ) : bit q l ≤ 1 := by
  unfold bit
  split <;> decide

private theorem bit_nonresidue (q l : ℕ) [Fact q.Prime] :
    bit q l = 1 ↔ ¬ IsSquare (l : ZMod q) := by
  have hs : (∃ x : ℕ, x < q ∧ (x*x) % q = l % q) ↔ IsSquare (l : ZMod q) := by
    constructor
    · rintro ⟨x,_,hx⟩
      refine ⟨(x : ZMod q), ?_⟩
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff l (x*x) q).mpr hx.symm
    · rintro ⟨x,hx⟩
      refine ⟨x.val,x.val_lt,?_⟩
      apply (ZMod.natCast_eq_natCast_iff (x.val*x.val) l q).mp
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,hx]
  unfold bit
  split
  · rename_i h
    simp [hs.mp h]
  · rename_i h
    simp [mt hs.mpr h]

theorem qr (q l : ℕ) (hq : q.Prime) (hl : l.Prime) (hq2 : 2 < q) (h : l < q) :
    (bit q l = 1 ↔ sign q l = true) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have hqne : q ≠ 2 := by omega
  have qo := hq.eq_two_or_odd.resolve_left hqne
  by_cases h2 : l = 2
  · subst l
    rw [bit_nonresidue, Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff hqne]
    simp only [sign, ↓reduceIte, decide_eq_true_eq]
    omega
  have lo := hl.eq_two_or_odd.resolve_left h2
  rw [bit_nonresidue, sign, ite_eq_right h2]
  by_cases both : l % 4 = 3 ∧ q % 4 = 3
  · have hh := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      both.2 both.1 (by omega)
    simp [both, bit_nonresidue, hh]
  · have hh : IsSquare (l : ZMod q) ↔ IsSquare (q : ZMod l) := by
      by_cases hq1 : q % 4 = 1
      · exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 h2
      · exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
          (show l % 4 = 1 by omega) hqne).symm
    simp [both, bit_nonresidue, hh]

end H5

namespace H5

theorem ones_eq (n : ℕ) : ones n = 2^n-1 := by
  rw [ones, Nat.shiftLeft_eq, one_mul]

private theorem rep_add (d k : ℕ) :
    ones (d*(k+1)) = 2^d * ones (d*k) + ones d := by
  rw [ones_eq, ones_eq, ones_eq, Nat.mul_succ, pow_add, Nat.mul_sub, mul_one]
  have ht : 0 < 2^(d*k) := by positivity
  have ht' : 0 < 2^d := by positivity
  rw [mul_comm (2^d) (2^(d*k))]
  have hx : 2^d ≤ 2^(d*k)*2^d := Nat.le_mul_of_pos_left _ ht
  omega

private theorem rep_div (d k : ℕ) : ones d ∣ ones (d*k) := by
  induction k with
  | zero => simp [ones_eq]
  | succ k ih =>
    rw [rep_add]
    exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl

private theorem rep_next (d k : ℕ) (hd : 0 < d) :
    ones (d*(k+1)) / ones d = 2^d * (ones (d*k) / ones d) + 1 := by
  have h : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  have h' : 0 < ones d := by rw [ones_eq]; omega
  apply Nat.eq_of_mul_eq_mul_left h'
  rw [Nat.mul_div_cancel' (rep_div d (k+1)), mul_add (ones d), mul_one (ones d), mul_left_comm (ones d),
    Nat.mul_div_cancel' (rep_div d k), rep_add]

private theorem rep_aux (d v : ℕ) (hd : 0 < d) (hv : v < 2^d) (k i : ℕ)
    (hi : i < d*k) :
    (ones (d*k) / ones d * v).testBit i = v.testBit (i % d) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [rep_next d k hd, add_mul, mul_assoc, one_mul, Nat.testBit_two_pow_mul_add _ hv]
    split
    · next hi' => rw [Nat.mod_eq_of_lt hi']
    · next hi' =>
      rw [Nat.mul_succ] at hi
      rw [ih _ (by omega)]
      have h := Nat.add_mod_right (i-d) d
      rw [Nat.sub_add_cancel (by omega : d ≤ i)] at h
      rw [h]

theorem per (N d v i : ℕ) (hd : 0 < d) (hv : v < 2^d) (hi : i < N) :
    (repeatBits N d v).testBit i = v.testBit (i % d) := by
  apply rep_aux d v hd hv (N/d+1)
  have h₀ := Nat.mod_lt N hd
  have h₁ := Nat.mod_add_div N d
  rw [Nat.mul_succ]
  omega

end H5

namespace H5

private def slot (N : ℕ) (rev : Bool) (j : ℕ) := if rev then N-1-j else j

private theorem slot_mod (N : ℕ) (rev : Bool) (u j d : ℕ) (hj : j < N) (hu : u < N) :
    slot N rev u % d = j % d ↔ slot N rev j ≡ u [MOD d] := by
  cases rev
  · simp only [slot, Bool.false_eq_true, ite_false, Nat.ModEq]
    exact eq_comm
  · change N-1-u ≡ j [MOD d] ↔ N-1-j ≡ u [MOD d]
    rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
    rw [show (j : ℤ) - ((N-1-u : ℕ) : ℤ) = (u : ℤ) - ((N-1-j : ℕ) : ℤ) by omega]

private theorem slot_dvd (z u : ℕ) :
    z ≡ u+1 [MOD 2*u+3] ↔ 2*u+3 ∣ 2*z+1 := by
  have h0 : 2*(u+1)+1 ≡ 0 [MOD 2*u+3] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show 2*(u+1)+1 = 2*u+3 by omega])
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 2).add_right 1).trans h0)
  · intro h
    have he := (Nat.modEq_zero_iff_dvd.mpr h).trans h0.symm
    apply Nat.ModEq.cancel_left_of_coprime (c := 2)
      (Nat.coprime_two_right.mpr ⟨u+1, by omega⟩)
    exact Nat.ModEq.add_right_cancel' 1 he

private theorem oddSieve (z m : ℕ) (hz : 2 ≤ z) (hb : 2*z+1 < (2*m+3)^2) :
    (¬ ∃ u < m, 2*u+3 ∣ 2*z+1 ∧ z ≠ u+1) ↔ (2*z+1).Prime := by
  constructor
  · intro h
    by_contra hn
    let d := (2*z+1).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdv : d ∣ 2*z+1 := Nat.minFac_dvd _
    have hne : ¬ 2 ∣ d := fun h => (show ¬ 2 ∣ 2*z+1 by omega) (h.trans hdv)
    have h2 := hd.two_le
    have hsq : d^2 ≤ 2*z+1 := Nat.minFac_sq_le_self (by omega) hn
    have hlt : d < 2*m+3 := lt_of_not_ge fun he => (hsq.trans_lt hb).not_ge
      (Nat.pow_le_pow_left he 2)
    have hd' : 2*(d/2-1)+3 = d := by omega
    refine h ⟨d/2-1, by omega, by rw [hd']; exact hdv, ?_⟩
    intro he
    have hz' : d = 2*z+1 := by omega
    rw [hz'] at hsq
    nlinarith
  · rintro hp ⟨u,_,hd,hne⟩
    have := hp.eq_one_or_self_of_dvd _ hd
    omega

private theorem one_mask (N j : ℕ) (hj : j < N) : (ones N).testBit j = true := by
  rw [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hj]

private theorem one_mask_drop (N j : ℕ) (hN : 2 ≤ N) (hj : j < N) :
    (ones N - 3).testBit j = true ↔ 2 ≤ j := by
  have h3 : 3 < 2^N := lt_of_lt_of_le (show 3 < 2^2 by decide)
    (Nat.pow_le_pow_right (by decide) hN)
  have hb : (3:ℕ).testBit j = decide (j < 2) := Nat.testBit_two_pow_sub_one 2 j
  rw [ones, Nat.one_shiftLeft, Nat.sub_sub, show 1+3=3+1 by rfl,
    Nat.testBit_two_pow_sub_succ h3, decide_eq_true hj, Bool.true_and, hb]
  simp
  omega

section
variable (per : ∀ (N d v i : ℕ), 0 < d → v < 2^d → i < N →
  (repeatBits N d v).testBit i = v.testBit (i % d))
include per

private theorem multiple_bit (N : ℕ) (rev : Bool) (u j : ℕ) (hj : j < N) (hu : u+1 < N) :
    (multiple N rev u).testBit j = true ↔
      2*u+3 ∣ 2*(slot N rev j)+1 ∧ slot N rev j ≠ u+1 := by
  let d := 2*u+3
  let i := slot N rev (u+1)
  have hp : 0 < d := by unfold d; omega
  have ht : 2^(i % d) < 2^d :=
    Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hp)
  change (repeatBits N d (1 <<< (i % d)) ^^^ (1 <<< i)).testBit j = true ↔ _
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.one_shiftLeft, per _ _ _ _ hp ht hj,
      Nat.testBit_two_pow, Nat.testBit_two_pow, ← slot_dvd, ← slot_mod N rev (u+1) j (2*u+3) hj hu]
  have he : i = j ↔ slot N rev j = u+1 := by
    unfold i slot
    split <;> omega
  by_cases hij : i = j
  · have hf := he.mp hij
    rw [hij, hf]
    simp
  · have hf := mt he.mpr hij
    rw [decide_eq_false hij, Bool.xor_false, decide_eq_true_eq]
    exact (and_iff_left hf).symm

private theorem excludes_bit (N : ℕ) (rev : Bool) (m j : ℕ) (hj : j < N) (hm : m < N) :
    (excludes N rev m).testBit j = true ↔
      ∃ u < m, 2*u+3 ∣ 2*(slot N rev j)+1 ∧ slot N rev j ≠ u+1 := by
  induction m with
  | zero => simp [excludes]
  | succ m ih =>
    rw [excludes, Nat.testBit_or, Bool.or_eq_true, ih (by omega),
      multiple_bit per N rev m j hj hm]
    constructor
    · rintro (⟨u,hu,h⟩|h)
      · exact ⟨u,by omega,h⟩
      · exact ⟨m,by omega,h⟩
    · rintro ⟨u, hu, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with he|rfl
      · exact Or.inl ⟨u,he,h⟩
      · exact Or.inr h

private theorem sieve_bit (N : ℕ) (rev : Bool) (m j : ℕ) (hj : j < N) (hm : m < N)
    (hz : 2 ≤ slot N rev j) (hb : 2*(slot N rev j)+1 < (2*m+3)^2) :
    (ones N ^^^ (excludes N rev m &&& ones N)).testBit j = true ↔
      (2*(slot N rev j)+1).Prime := by
  rw [Nat.testBit_xor, Nat.testBit_and, one_mask N j hj, Bool.and_true,
    ← oddSieve _ m hz hb, ← excludes_bit per N rev m j hj hm]
  cases (excludes N rev m).testBit j <;> decide

theorem sieveP_spec (j : ℕ) (hj : j < 262144) :
    sieveP.testBit j = true ↔ 5 ≤ 2*j+1 ∧ (2*j+1).Prime := by
  rw [sieveP, Nat.testBit_and, Bool.and_eq_true, one_mask_drop _ _ (by decide) hj]
  by_cases h : 2 ≤ j
  · have hz : 2 ≤ slot 262144 false j := h
    rw [sieve_bit per _ _ _ _ hj (by decide) hz
      (by change 2*j+1 < (2*362+3)^2; omega)]
    exact ⟨fun ht => ⟨by omega, ht.1⟩, fun ht => ⟨ht.2,h⟩⟩
  · exact ⟨fun ht => (h ht.2).elim, fun ht => (h (by omega)).elim⟩

theorem sieveQ_spec (k : ℕ) (hk : k < 786432) :
    sieveQ.testBit k = true ↔ (qAt k).Prime := by
  exact sieve_bit per 1048576 true 724 k (by omega) (by decide)
    (by change 2 ≤ 1048576-1-k; omega)
    (by change 2*(1048576-1-k)+1 < (2*724+3)^2; omega)

end
end H5

namespace H5

private theorem sqs_hit (p t i : ℕ) :
    (sqs p t).testBit i = true ↔ ∃ x < t, x*x % p = i := by
  induction t with
  | zero => simp [sqs]
  | succ t ih =>
    rw [sqs, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨x,hx,h⟩|h)
      · exact ⟨x,by omega,h⟩
      · exact ⟨t,by omega,h⟩
    · rintro ⟨x,hx,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with ht|rfl
      · exact Or.inl ⟨x,ht,h⟩
      · exact Or.inr h

private theorem sqs_bit (p q : ℕ) :
    (!(sqs p p).testBit (q % p)) = decide (bit p q = 1) := by
  classical
  by_cases h : ∃ x < p, x*x % p = q % p
  · rw [bit, ite_eq_left h, (sqs_hit p p (q % p)).mpr h]
    rfl
  · have ht : (sqs p p).testBit (q % p) = false :=
      Bool.eq_false_iff.mpr (mt (sqs_hit p p (q % p)).mp h)
    rw [bit, ite_eq_right h, ht]
    rfl

private theorem word_bit (p u t i : ℕ) :
    (word p u t).testBit i = true ↔ i < t ∧ signal p u i = true := by
  induction t with
  | zero => simp [word]
  | succ t ih =>
    rw [word, Nat.testBit_or, Bool.or_eq_true, ih]
    have step :
        (if signal p u t then 1 <<< t else (0:ℕ)).testBit i = true ↔
        t = i ∧ signal p u t = true := by
      cases h : signal p u t <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow]
    rw [step]
    constructor
    · rintro (⟨ht,h⟩|⟨rfl,h⟩) <;> exact ⟨by omega,h⟩
    · rintro ⟨ht,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hi|rfl
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨rfl,h⟩

private theorem word_lt (p u t : ℕ) : word p u t < 2^t := by
  induction t with
  | zero => simp [word]
  | succ t ih =>
    have hp : 2^t < 2^(t+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [word]
    apply Nat.or_lt_two_pow (ih.trans hp)
    split
    · rw [Nat.one_shiftLeft]; exact hp
    · exact Nat.two_pow_pos _

private theorem signal_slot (p k : ℕ) (hk : k < 786432) :
    signal p (sqs p p) (k % (2*p)) = sign (qAt k) p := by
  let d := k / (2*p)
  have hdiv : k % (2*p) + 2*p*d = k := Nat.mod_add_div k (2*p)
  have he : qAt (k % (2*p)) = qAt k + 4*p*d := by
    unfold qAt
    rw [show 4*p*d = 2*(2*p*d) by ring]
    omega
  have hp : qAt (k % (2*p)) % p = qAt k % p := by
    rw [he, show 4*p*d = p*(4*d) by ring, Nat.add_mul_mod_self_left]
  have h4 : qAt (k % (2*p)) % 4 = qAt k % 4 := by
    rw [he, mul_assoc 4 p d, Nat.add_mul_mod_self_left]
  by_cases h2 : p = 2
  · have h8 : qAt (k % (2*p)) % 8 = qAt k % 8 := by
      rw [he,h2,show 4*2=8 by rfl, Nat.add_mul_mod_self_left]
    rw [signal, sign, ite_eq_left h2, ite_eq_left h2, h8]
  · rw [signal, sign, ite_eq_right h2, ite_eq_right h2, hp, h4, sqs_bit]

theorem column_spec (p : ℕ) (hp : p.Prime) (hp' : p ≤ 709) (k : ℕ)
    (hk : k < 786432) (hq : (qAt k).Prime) :
    (columns p).testBit k = true ↔ bit (qAt k) p = 1 := by
  have hd : 0 < 2*p := by have := hp.pos; omega
  have hlarge : 709 < qAt k := by unfold qAt; omega
  rw [columns, periodWord, per _ _ _ _ hd (word_lt _ _ _) (by omega),
    word_bit, and_iff_right (Nat.mod_lt k hd), signal_slot p k hk,
    qr _ _ hq hp (by omega) (by omega)]

end H5

namespace H5

open Finset

private def projectLo (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.image (fun a => a % 2^n)

private def liftBoth (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B ∪ B.image (fun b => 2^n + b)

private theorem lowBound (n : ℕ) (A : Finset ℕ) :
    ∀ b ∈ projectLo n A, b < 2^n := by
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  exact Nat.mod_lt _ (by positivity)

private theorem okLow (n m : ℕ) (A : Finset ℕ) (ho : ok (n+1) m A) :
    ok n m (projectLo n A) := by
  intro i hi hs
  obtain ⟨x,hx,y,hy,e,d⟩ := hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [Nat.mod_mod_of_dvd a (pow_dvd_pow 2 hi.le),
    Nat.mod_mod_of_dvd b (pow_dvd_pow 2 hi.le)] at e
  rw [Nat.mod_mod_of_dvd a (pow_dvd_pow 2 hi),
    Nat.mod_mod_of_dvd b (pow_dvd_pow 2 hi)] at d
  exact ho i (by omega) ⟨a,ha,b,hb,e,d⟩

private theorem okLift (n m : ℕ) (A B : Finset ℕ) (ho : ok n m B)
    (hs : ∀ a ∈ A, a % 2^n ∈ B)
    (ht : m.testBit n = true ∨ Set.InjOn (fun a => a % 2^n) ↑A) :
    ok (n+1) m A := by
  intro i hi h
  obtain ⟨a,ha,b,hb,e,d⟩ := h
  rcases (show i < n ∨ i = n by omega) with hlt|rfl
  · apply ho i hlt
    refine ⟨_,hs a ha,_,hs b hb,?_,?_⟩
    · rwa [Nat.mod_mod_of_dvd a (pow_dvd_pow 2 hlt.le),
        Nat.mod_mod_of_dvd b (pow_dvd_pow 2 hlt.le)]
    · rwa [Nat.mod_mod_of_dvd a (pow_dvd_pow 2 hlt),
        Nat.mod_mod_of_dvd b (pow_dvd_pow 2 hlt)]
  · exact ht.resolve_right (fun inj => d (congrArg (fun z => z % 2^(i+1)) (inj ha hb e)))

private theorem noTop (n m : ℕ) (A : Finset ℕ)
    (ha : ∀ a ∈ A, a < 2^(n+1)) (ho : ok (n+1) m A)
    (ht : m.testBit n = false) : (projectLo n A).card = A.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  by_contra ne
  have h := ho n (by omega) ⟨x,hx,y,hy,eq,by
    rwa [Nat.mod_eq_of_lt (ha x hx),Nat.mod_eq_of_lt (ha y hy)]⟩
  simp [ht] at h

private theorem halves (n a : ℕ) (ha : a < 2^(n+1)) :
    a = a % 2^n ∨ a = 2^n + a % 2^n := by
  rw [pow_succ] at ha
  by_cases h : a < 2^n
  · left
    exact (Nat.mod_eq_of_lt h).symm
  · right
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt
      (show a - 2^n < 2^n by omega)]
    omega

private theorem bothCard (n : ℕ) (B : Finset ℕ) (hb : ∀ b ∈ B, b < 2^n) :
    (liftBoth n B).card = B.card * 2 := by
  have hdis : Disjoint B (B.image (fun b => 2^n + b)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have := hb _ hx
    omega
  unfold liftBoth
  rw [card_union_of_disjoint hdis, card_image_of_injective _
    (fun _ _ h => add_left_cancel h),mul_two]

private theorem bothCover (n : ℕ) (A : Finset ℕ)
    (ha : ∀ a ∈ A, a < 2^(n+1)) : A ⊆ liftBoth n (projectLo n A) := by
  intro a h
  have hb : a % 2^n ∈ projectLo n A := mem_image.mpr ⟨a,h,rfl⟩
  apply mem_union.mpr
  rcases halves n a (ha a h) with he|he
  · exact .inl (he.symm ▸ hb)
  · exact .inr (mem_image.mpr ⟨_,hb,he.symm⟩)

theorem card_bound (n m : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a < 2^n)
    (ho : ok n m A) : A.card ≤ 2^(bits n m) := by
  induction n generalizing A with
  | zero =>
    simp only [bits,pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    have := hA a ha
    have := hA b hb
    simp only [pow_zero] at *
    omega
  | succ n ih =>
    have hlo := lowBound n A
    have h := ih _ hlo (okLow n m A ho)
    cases ht : m.testBit n with
    | false =>
      rw [noTop n m A hA ho ht] at h
      simpa [bits,ht] using h
    | true =>
      have hc := card_le_card (bothCover n A hA)
      rw [bothCard n _ hlo] at hc
      simp only [bits,ht,ite_true,pow_succ]
      exact hc.trans (Nat.mul_le_mul_right 2 h)

private def fullChoice (n m v : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, a < 2^n ∧ v.testBit a = true) ∧
    ok n m A ∧ A.card = 2^(bits n m)

private theorem fullBoth (n m v : ℕ) (ht : m.testBit n = true) :
    fullChoice n m (v &&& (v >>> (2^n))) ↔ fullChoice (n+1) m v := by
  constructor
  · rintro ⟨B,hB,ho,hc⟩
    have below (b : ℕ) (hb : b ∈ B) := (hB b hb).1
    have test (b : ℕ) (hb : b ∈ B) :
        v.testBit b = true ∧ v.testBit (2^n+b) = true := by
      simpa only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] using
        (hB b hb).2
    refine ⟨liftBoth n B,?_,okLift n m _ B ho ?_ (.inl ht),?_⟩
    · intro a ha
      rw [pow_succ]
      rcases mem_union.mp ha with h|h
      · have := below a h
        exact ⟨by omega,(test a h).1⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        have := below b hb
        exact ⟨by omega,(test b hb).2⟩
    · intro a ha
      rcases mem_union.mp ha with h|h
      · rwa [Nat.mod_eq_of_lt (below a h)]
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        rwa [Nat.add_mod_left,Nat.mod_eq_of_lt (below b hb)]
    · simp only [bits,ht,ite_true,pow_succ,bothCard n B below,hc]
  · rintro ⟨A,hA,ho,hc⟩
    have ha (a : ℕ) (h : a ∈ A) := (hA a h).1
    have hlo := lowBound n A
    have hcov := bothCover n A ha
    have hol := okLow n m A ho
    have hsize := card_bound n m _ hlo hol
    have hall : A = liftBoth n (projectLo n A) := by
      apply eq_of_subset_of_card_le hcov
      rw [bothCard n _ hlo,hc]
      simp only [bits,ht,ite_true,pow_succ]
      exact Nat.mul_le_mul_right 2 hsize
    have heq : A.card = (projectLo n A).card * 2 :=
      (congrArg Finset.card hall).trans (bothCard n _ hlo)
    refine ⟨projectLo n A,?_,hol,?_⟩
    · intro b hb
      have hlow : b ∈ A := hall.symm ▸ mem_union.mpr (.inl hb)
      have hhigh : 2^n + b ∈ A :=
        hall.symm ▸ mem_union.mpr (.inr (mem_image.mpr ⟨b,hb,rfl⟩))
      refine ⟨hlo _ hb,?_⟩
      rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
      exact ⟨(hA b hlow).2,(hA _ hhigh).2⟩
    · simp only [bits,ht,ite_true,pow_succ] at hc
      omega

private theorem fullPick (n m v : ℕ) (ht : m.testBit n = false) :
    fullChoice n m (v ||| (v >>> (2^n))) ↔ fullChoice (n+1) m v := by
  constructor
  · rintro ⟨B,hB,ho,hc⟩
    let pick := fun b : ℕ => if v.testBit b then b else 2^n + b
    have low (b : ℕ) (hb : b ∈ B) : pick b % 2^n = b := by
      unfold pick
      split
      · exact Nat.mod_eq_of_lt (hB b hb).1
      · rw [Nat.add_mod_left,Nat.mod_eq_of_lt (hB b hb).1]
    have ip : Set.InjOn pick ↑B := by
      intro a ha b hb eq
      exact (low a ha).symm.trans
        ((congrArg (fun x => x % 2^n) eq).trans (low b hb))
    refine ⟨B.image pick,?_,okLift n m _ B ho ?_ (.inr ?_),?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hlt,hbit⟩ := hB b hb
      rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hbit
      rw [pow_succ]
      unfold pick
      split
      · rename_i h
        exact ⟨by omega,h⟩
      · rename_i h
        exact ⟨by omega,hbit.resolve_left h⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      rwa [low b hb]
    · intro a ha b hb h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      change pick x % 2^n = pick y % 2^n at h
      rw [low x hx,low y hy] at h
      exact congrArg pick h
    · rw [card_image_of_injOn ip,hc]
      simp [bits,ht]
  · rintro ⟨A,hA,ho,hc⟩
    have ha (a : ℕ) (h : a ∈ A) := (hA a h).1
    refine ⟨projectLo n A,?_,okLow n m A ho,?_⟩
    · intro b hb
      refine ⟨lowBound n A b hb,?_⟩
      obtain ⟨a,h,rfl⟩ := mem_image.mp hb
      rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
      rcases halves n a (ha a h) with e|e
      · exact Or.inl ((congrArg v.testBit e).symm.trans (hA a h).2)
      · exact Or.inr ((congrArg v.testBit e).symm.trans (hA a h).2)
    · rw [noTop n m A ha ho ht,hc]
      simp [bits,ht]

theorem run_iff (n m v : ℕ) :
    run n m v = true ↔ ∃ A : Finset ℕ,
      (∀ a ∈ A, a < 2^n ∧ v.testBit a = true) ∧ ok n m A ∧ A.card = 2^(bits n m) := by
  change run n m v = true ↔ fullChoice n m v
  induction n generalizing v with
  | zero =>
    rw [run]
    constructor
    · intro h
      refine ⟨{0},?_,?_,by simp [bits]⟩
      · simpa using h
      · intro i hi
        omega
    · rintro ⟨A,hA,_,hc⟩
      have hp : 0 < A.card := by rw [hc]; positivity
      obtain ⟨a,ha⟩ := card_pos.mp hp
      obtain ⟨hlt,hbit⟩ := hA a ha
      rw [pow_zero] at hlt
      rwa [show a = 0 by omega] at hbit
  | succ n ih =>
    rw [run]
    cases ht : m.testBit n with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact (ih _).trans (fullPick n m v ht)
    | true =>
      simp only [ite_true]
      exact (ih _).trans (fullBoth n m v ht)

end H5

namespace H5
open Finset AddMonoidAlgebra

private abbrev Cyc := ZMod 4096
private abbrev Alg (p : ℕ) := AddMonoidAlgebra (ZMod p) Cyc

private def addr (d e : ℕ) (xy : ℕ × ℕ) : Cyc :=
  ((d * xy.1 + e * xy.2 : ℕ) : Cyc)

private def cover (A B : Finset ℕ) (d e : ℕ) : Prop :=
  ∀ r : Cyc, ∃ z ∈ A ×ˢ B, addr d e z = r

private theorem cover_start {A B : Finset ℕ} (ht : tile A B) : cover A B 1 1 := by
  intro r
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (ht.2.2 r.val (mem_range.mpr r.val_lt))
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp (show z ∈ _ from hz.symm ▸ mem_singleton_self z)
  refine ⟨z, hm, ?_⟩
  apply ZMod.val_injective
  simpa only [addr,one_mul,ZMod.val_natCast] using he

private theorem cover_inj {A B : Finset ℕ} {d e : ℕ}
    (ha : A.card = 64) (hb : B.card = 64) (hc : cover A B d e) :
    Set.InjOn (addr d e) (↑(A ×ˢ B) : Set (ℕ × ℕ)) := by
  refine Finset.injOn_of_surjOn_of_card_le (t := (univ : Finset Cyc)) _ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun r _ => hc r
  · rw [Finset.card_product,ha,hb,card_univ,ZMod.card]

private noncomputable def comb (p : ℕ) (A : Finset ℕ) (d : ℕ) : Alg p :=
  ∑ x ∈ A, single ((d*x : ℕ) : Cyc) (1 : ZMod p)

private noncomputable def uniform (p : ℕ) : Alg p :=
  ⟨Finsupp.equivFunOnFinite.symm (fun _ => (1 : ZMod p))⟩

private theorem uniform_coeff (p : ℕ) (r : Cyc) : (uniform p).coeff r = 1 := by
  simp [uniform]

private theorem comb_mul (p : ℕ) (A B : Finset ℕ) (d e : ℕ) :
    comb p A d * comb p B e =
      ∑ z ∈ A ×ˢ B, single (addr d e z) (1 : ZMod p) := by
  simp only [comb, Finset.sum_mul_sum, Finset.sum_product, single_mul_single,
    one_mul, addr, Nat.cast_add]

private theorem cover_eq {A B : Finset ℕ} {d e : ℕ} (p : ℕ)
    (ha : A.card = 64) (hb : B.card = 64) (hc : cover A B d e) :
    comb p A d * comb p B e = uniform p := by
  rw [comb_mul]
  apply AddMonoidAlgebra.ext
  ext r
  obtain ⟨z,hz,he⟩ := hc r
  rw [coeff_sum, Finsupp.finsetSum_apply, uniform_coeff]
  rw [Finset.sum_eq_single_of_mem z hz]
  · simp [he]
  · intro w hw hne
    rw [coeff_single, Finsupp.single_apply]
    exact ite_eq_right (fun h => hne (cover_inj ha hb hc hw hz (h.trans he.symm)))

private theorem comb_uniform (p : ℕ) (A : Finset ℕ) (d : ℕ) :
    comb p A d * uniform p = A.card • uniform p := by
  rw [comb, Finset.sum_mul]
  have hs (a : Cyc) : single a (1 : ZMod p) * uniform p = uniform p := by
    apply AddMonoidAlgebra.ext
    ext r
    rw [coeff_single_mul_apply, uniform_coeff, uniform_coeff, one_mul]
  simp only [hs, Finset.sum_const]

private theorem comb_pow_uniform (p : ℕ) (A : Finset ℕ) (d n : ℕ) :
    comb p A d ^ n * uniform p = (A.card ^ n) • uniform p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,mul_smul_comm,comb_uniform,pow_succ,Nat.mul_comm (A.card ^ n) A.card,
      mul_nsmul]

private theorem comb_frob (p : ℕ) (hp : p.Prime) (A : Finset ℕ) (d : ℕ) :
    comb p A d ^ p = comb p A (p*d) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (Alg p) p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) (Alg p)) p hp.ne_zero
  rw [← frobenius_def, comb, map_sum, comb]
  apply Finset.sum_congr rfl
  intro x _
  rw [frobenius_def, single_pow, one_pow, nsmul_eq_mul, ← Nat.cast_mul, mul_assoc]

private theorem cover_prime {A B : Finset ℕ} {d e : ℕ}
    (ha : A.card = 64) (hb : B.card = 64) (hc : cover A B d e)
    (p : ℕ) (hp : p.Prime) (ho : Odd p) : cover A B (p*d) e := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpow : comb p A (p*d) * comb p B e = (64^(p-1) : ℕ) • uniform p := by
    rw [← comb_frob p hp, show comb p A d ^ p =
      comb p A d ^ (p-1) * comb p A d by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le],
      mul_assoc, cover_eq p ha hb hc, comb_pow_uniform, ha]
  have hn : (↑(64 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hp2 := hp.dvd_of_dvd_pow (show p ∣ 2^6 by exact hd)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    rw [Nat.odd_iff, he] at ho
    contradiction
  intro r
  by_contra hnone
  rw [comb_mul] at hpow
  have h := congrArg (fun a : Alg p => a.coeff r) hpow
  rw [coeff_sum, Finsupp.finsetSum_apply,coeff_smul,Finsupp.smul_apply,
    uniform_coeff, nsmul_eq_mul, mul_one, Nat.cast_pow] at h
  have hz : (∑ z ∈ A ×ˢ B, (single (addr (p*d) e z) (1 : ZMod p)).coeff r) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [coeff_single, Finsupp.single_apply, ite_eq_right (fun he => hnone ⟨z,hz,he⟩)]
  exact pow_ne_zero _ hn (h.symm.trans hz)

private theorem cover_odd {A B : Finset ℕ} (ha : A.card = 64) (hb : B.card = 64)
    (a : ℕ) (ho : Odd a) {d e : ℕ} (hc : cover A B d e) : cover A B (a*d) e := by
  induction a using Nat.recOnMul generalizing d with
  | zero => rw [Nat.odd_iff] at ho; contradiction
  | one => simpa only [one_mul] using hc
  | prime p hp => exact cover_prime ha hb hc p hp ho
  | mul a b ia ib =>
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp ho
    rw [mul_assoc]
    exact ia hoa (ib hob hc)

private theorem cover_swap {A B : Finset ℕ} {d e : ℕ}
    (hc : cover A B d e) : cover B A e d := by
  intro r
  obtain ⟨⟨x,y⟩,hm,he⟩ := hc r
  exact ⟨(y,x), mem_product.mpr (mem_product.mp hm).symm, by
    simpa only [addr, add_comm] using he⟩

private theorem split_pair {A : Finset ℕ} {i : ℕ} (h : splitAt A i) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ u : ℕ, Odd u ∧ y = x + 2^i * u := by
  obtain ⟨x,hx,y,hy,he,hn⟩ := h
  have aux (a b : ℕ) (hab : a ≤ b) (h1 : a ≡ b [MOD 2^i])
      (h2 : ¬a ≡ b [MOD 2^(i+1)]) : ∃ u : ℕ, Odd u ∧ b = a + 2^i * u := by
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hab).mp h1
    refine ⟨u,Nat.not_even_iff_odd.mp ?_,by omega⟩
    intro hv
    apply h2
    rw [Nat.modEq_iff_dvd' hab, hu, pow_succ]
    exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp hv)
  rcases le_total x y with hxy | hyx
  · exact ⟨x,hx,y,hy,fun h => hn (h ▸ rfl),aux x y hxy he hn⟩
  · exact ⟨y,hy,x,hx,fun h => hn (h ▸ rfl),aux y x hyx he.symm (Ne.symm hn)⟩

theorem split_disjoint (A B : Finset ℕ) (ht : tile A B) (i : ℕ) (_hi : i < 12) :
    splitAt A i → ¬ splitAt B i := by
  intro hA hB
  obtain ⟨x,hx,y,hy,hxy,u,hu,ey⟩ := split_pair hA
  obtain ⟨s,hs,t,ht',_,v,hv,et⟩ := split_pair hB
  have hc := cover_odd ht.1 ht.2.1 v hv (cover_start ht)
  have hc' := cover_swap (cover_odd ht.2.1 ht.1 u hu (cover_swap hc))
  have hcol : addr (v*1) (u*1) (x,t) = addr (v*1) (u*1) (y,s) := by
    simp only [addr,et,ey]
    congr 1
    ring
  have he : (x,t) = (y,s) := cover_inj ht.1 ht.2.1 hc'
    (show (x,t) ∈ A ×ˢ B from mem_product.mpr ⟨hx,ht'⟩)
    (show (y,s) ∈ A ×ˢ B from mem_product.mpr ⟨hy,hs⟩) hcol
  exact hxy (congrArg Prod.fst he)

end H5

namespace H5

open Finset

private theorem buildMask (n : ℕ) (P : ℕ → Prop) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i < n, (m.testBit i = true ↔ P i) := by
  classical
  induction n generalizing P with
  | zero => exact ⟨0,by decide,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih (fun i => P (i+1))
    refine ⟨Nat.bit (decide (P 0)) m,?_,?_⟩
    · rw [pow_succ]
      cases decide (P 0) <;> simp only [Nat.bit_true,Nat.bit_false] <;> omega
    · intro i hi
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.testBit_bit_succ]
        exact he i (by omega)

private theorem maskComplement (n m r : ℕ) (h : m+r+1 = 2^n) :
    ∀ i < n, r.testBit i = !(m.testBit i) := by
  induction n generalizing m r with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pow_succ] at h
    intro i hi
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.testBit_zero]
      by_cases hm : m % 2 = 1
      · have hr : r % 2 ≠ 1 := by omega
        simp [hr,hm]
      · have hr : r % 2 = 1 := by omega
        simp [hr,hm]
    | succ i =>
      rw [Nat.testBit_succ,Nat.testBit_succ]
      exact ih (m/2) (r/2) (by omega) i (by omega)

private theorem bitsComplement (n m r : ℕ)
    (hc : ∀ i < n, r.testBit i = !(m.testBit i)) :
    bits n m + bits n r = n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    have e := ih fun i hi => hc i (by omega)
    simp only [bits,hc n (by omega)]
    cases m.testBit n <;> simp <;> omega

private theorem pairMod (n : ℕ) (A B : Finset ℕ)
    (hs : ∀ i < n, splitAt A i → ¬ splitAt B i)
    (a x b y : ℕ) (ha : a ∈ A) (hx : x ∈ A) (hb : b ∈ B) (hy : y ∈ B)
    (h : Nat.ModEq (2^n) (a+b) (x+y)) :
    Nat.ModEq (2^n) a x ∧ Nat.ModEq (2^n) b y := by
  induction n with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    obtain ⟨e₁,e₂⟩ := ih (fun i hi => hs i (by omega))
      (h.of_dvd (pow_dvd_pow 2 (by omega)))
    by_cases ea : Nat.ModEq (2^(n+1)) a x
    · exact ⟨ea,Nat.ModEq.add_left_cancel ea h⟩
    · have eb : Nat.ModEq (2^(n+1)) b y := by
        by_contra ne
        exact hs n (by omega) ⟨a,ha,x,hx,e₁,ea⟩ ⟨b,hb,y,hy,e₂,ne⟩
      exact ⟨Nat.ModEq.add_right_cancel eb h,eb⟩

private theorem tileFromSplit (A B : Finset ℕ)
    (hA : ∀ a ∈ A, a < 4096) (hB : ∀ b ∈ B, b < 4096)
    (ca : A.card = 64) (cb : B.card = 64)
    (hs : ∀ i < 12, splitAt A i → ¬ splitAt B i) : tile A B := by
  let S := A ×ˢ B
  let f := fun z : ℕ × ℕ => (z.1 + z.2) % 4096
  have hi : Set.InjOn f ↑S := by
    intro z hz w hw he
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    obtain ⟨e₁,e₂⟩ := pairMod 12 A B hs _ _ _ _ ha hx hb hy he
    change z.1 % 4096 = w.1 % 4096 at e₁
    change z.2 % 4096 = w.2 % 4096 at e₂
    rw [Nat.mod_eq_of_lt (hA _ ha),Nat.mod_eq_of_lt (hA _ hx)] at e₁
    rw [Nat.mod_eq_of_lt (hB _ hb),Nat.mod_eq_of_lt (hB _ hy)] at e₂
    exact Prod.ext e₁ e₂
  have cover : S.image f = range 4096 := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨z,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · rw [card_image_of_injOn hi,card_range]
      change 4096 ≤ (A ×ˢ B).card
      rw [card_product,ca,cb]
  refine ⟨ca,cb,?_⟩
  intro r hr
  rw [← cover] at hr
  obtain ⟨z,hz,he⟩ := mem_image.mp hr
  refine card_eq_one.mpr ⟨z,?_⟩
  ext w
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hw,ew⟩
    exact hi hw hz (ew.trans he.symm)
  · rintro rfl
    exact ⟨hz,he⟩

theorem tile_iff (hsep : ∀ A B : Finset ℕ, tile A B →
    ∀ i < 12, splitAt A i → ¬ splitAt B i) (v : ℕ) :
    (∃ A B : Finset ℕ, tile A B ∧
      ∀ x ∈ A ∪ B, x < 4096 ∧ v.testBit x = true) ↔
    ∃ m : ℕ, m < 4096 ∧ bits 12 m = 6 ∧ run 12 m v = true ∧
      run 12 (4095-m) v = true := by
  constructor
  · rintro ⟨A,B,ht,hv⟩
    obtain ⟨m,hm,hmask⟩ := buildMask 12 (splitAt A)
    change m < 4096 at hm
    have hc := maskComplement 12 m (4095-m) (by norm_num; omega)
    have hb := bitsComplement 12 m (4095-m) hc
    have va (x : ℕ) (hx : x ∈ A) : x < 2^12 ∧ v.testBit x = true :=
      hv x (mem_union.mpr (.inl hx))
    have vb (x : ℕ) (hx : x ∈ B) : x < 2^12 ∧ v.testBit x = true :=
      hv x (mem_union.mpr (.inr hx))
    have oa : ok 12 m A := fun i hi => (hmask i hi).mpr
    have ob : ok 12 (4095-m) B := by
      intro i hi hs
      rw [hc i hi]
      have no : m.testBit i ≠ true :=
        fun h => hsep A B ht i hi ((hmask i hi).mp h) hs
      cases h : m.testBit i with
      | false => rfl
      | true => exact (no h).elim
    have ca := card_bound 12 m A (fun a ha => (va a ha).1) oa
    have cb := card_bound 12 (4095-m) B (fun b hb' => (vb b hb').1) ob
    rw [ht.1] at ca
    rw [ht.2.1] at cb
    have la : 6 ≤ bits 12 m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ca
    have lb : 6 ≤ bits 12 (4095-m) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cb
    have ea : bits 12 m = 6 := by omega
    have eb : bits 12 (4095-m) = 6 := by omega
    refine ⟨m,hm,ea,(run_iff _ _ _).mpr ⟨A,va,oa,?_⟩,
      (run_iff _ _ _).mpr ⟨B,vb,ob,?_⟩⟩
    · norm_num [ht.1,ea]
    · norm_num [ht.2.1,eb]
  · rintro ⟨m,hm,ea,ra,rb⟩
    have hc := maskComplement 12 m (4095-m) (by norm_num; omega)
    have hb := bitsComplement 12 m (4095-m) hc
    have eb : bits 12 (4095-m) = 6 := by omega
    obtain ⟨A,va,oa,ca⟩ := (run_iff _ _ _).mp ra
    obtain ⟨B,vb,ob,cb⟩ := (run_iff _ _ _).mp rb
    have hs : ∀ i < 12, splitAt A i → ¬ splitAt B i := by
      intro i hi ha h
      have he := ob i hi h
      rw [hc i hi,oa i hi ha] at he
      contradiction
    rw [ea] at ca
    rw [eb] at cb
    refine ⟨A,B,tileFromSplit A B (fun a ha => (va a ha).1)
      (fun b hb' => (vb b hb').1) ca cb hs,?_⟩
    intro x hx
    exact (mem_union.mp hx).elim (va x) (vb x)

end H5

namespace H5

open Finset

private theorem availOnes (b j : ℕ) (h : j < b) : (ones b).testBit j = true := by
  rw [ones,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

private theorem halfBit (v b j : ℕ) (hj : j < b) :
    (reduceHalf v b).testBit j = true ↔ v.testBit j = true ∨ v.testBit (b+j) = true := by
  simp only [reduceHalf,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    availOnes b j hj,Bool.and_true,Bool.or_eq_true]

private theorem projectBits (k v x : ℕ) (hx : x < 4096) :
    (project k v).testBit x = true ↔
      ∃ j < 4096 * 2^k, j % 4096 = x ∧ v.testBit j = true := by
  induction k generalizing v with
  | zero =>
    simp only [project,pow_zero,mul_one]
    constructor
    · exact fun h => ⟨x,hx,Nat.mod_eq_of_lt hx,h⟩
    · rintro ⟨j,hj,e,h⟩
      rw [Nat.mod_eq_of_lt hj] at e
      exact e ▸ h
  | succ k ih =>
    rw [project,ih,Nat.shiftLeft_eq,pow_succ,← mul_assoc]
    let L := 4096 * 2^k
    have em (j : ℕ) : (L+j) % 4096 = j % 4096 := by
      rw [add_comm]
      exact Nat.add_mul_mod_self_left j 4096 (2^k)
    change (∃ j < L, j % 4096 = x ∧ (reduceHalf v L).testBit j = true) ↔
      ∃ j < L * 2, j % 4096 = x ∧ v.testBit j = true
    constructor
    · rintro ⟨j,hj,e,h⟩
      rcases (halfBit v L j hj).mp h with h|h
      · exact ⟨j,by omega,e,h⟩
      · exact ⟨L+j,by omega,(em j).trans e,h⟩
    · rintro ⟨j,hj,e,h⟩
      by_cases hlow : j < L
      · exact ⟨j,hlow,e,(halfBit v L j hlow).mpr (.inl h)⟩
      · have hsub : j-L < L := by omega
        have ej : L+(j-L) = j := by omega
        refine ⟨j-L,hsub,?_,(halfBit v L _ hsub).mpr (.inr ?_)⟩
        · rw [← em (j-L),ej,e]
        · rwa [ej]

private theorem parityBit (P Q : ℕ)
    (hP : ∀ j < 262144, P.testBit j = true ↔ 5 ≤ 2*j+1 ∧ (2*j+1).Prime)
    (hQ : ∀ k < 786432, Q.testBit k = true ↔ (qAt k).Prime)
    (n : ℕ) (hn : 1048576 ≤ n) (hn' : n < 2097152) (he : Even n)
    (S : ℕ) (f : ℕ → Prop)
    (hS : ∀ k < 786432, (qAt k).Prime → (S.testBit k = false ↔ f (qAt k)))
    (j : ℕ) (hj : j < 262144) :
    (parityMask P Q S n).testBit j = true ↔
      (5 ≤ 2*j+1 ∧ (2*j+1).Prime) ∧ (n-(2*j+1)).Prime ∧ f (n-(2*j+1)) := by
  let k := 1048576 - n/2 + j
  have hk : k < 786432 := by dsimp [k]; omega
  have eq : qAt k = n-(2*j+1) := by
    obtain ⟨u,hu⟩ := he
    dsimp [qAt,k]
    omega
  have sx : (S.testBit k ^^ true) = true ↔ S.testBit k = false := by
    cases S.testBit k <;> decide
  rw [parityMask,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and,
    Nat.testBit_xor,availOnes 1048576 k (by omega),Bool.and_eq_true,Bool.and_eq_true,
    hP j hj,hQ k hk,sx,← eq]
  exact and_congr_right (fun _ => and_congr_right (hS k hk))

theorem avail_spec
    (hP : ∀ j < 262144, sieveP.testBit j = true ↔ 5 ≤ 2*j+1 ∧ (2*j+1).Prime)
    (hQ : ∀ k < 786432, sieveQ.testBit k = true ↔ (qAt k).Prime)
    (n : ℕ) (hn : 1048576 ≤ n) (hn' : n < 2097152) (he : Even n)
    (S : ℕ) (f : ℕ → Prop)
    (hS : ∀ k < 786432, (qAt k).Prime → (S.testBit k = false ↔ f (qAt k))) (x : ℕ) :
    (x < 4096 ∧ (available sieveP sieveQ S n).testBit x = true) ↔
    ∃ p ∈ (Finset.Icc 5 524288).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p)),
      p / 2 % 4096 = x ∧ f (n-p) := by
  have bit := parityBit sieveP sieveQ hP hQ n hn hn' he S f hS
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨j,hj,ej,ok⟩ := (projectBits 6 (parityMask sieveP sieveQ S n) x hx).mp h
    change j < 262144 at hj
    obtain ⟨⟨h5,hp⟩,hq,hf⟩ := (bit j hj).mp ok
    refine ⟨2*j+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,by omega⟩,hp,hq⟩,?_,hf⟩
    rwa [show (2*j+1)/2 = j by omega]
  · rintro ⟨p,hp,ep,hf⟩
    obtain ⟨hi,hp',hq⟩ := mem_filter.mp hp
    obtain ⟨h5,hmax⟩ := mem_Icc.mp hi
    have hodd := hp'.eq_two_or_odd.resolve_left (by omega)
    have e : 2*(p/2)+1 = p := by omega
    have hj : p/2 < 262144 := by omega
    have hx : x < 4096 := ep ▸ Nat.mod_lt _ (by decide : 0 < 4096)
    refine ⟨hx,(projectBits 6 (parityMask sieveP sieveQ S n) x hx).mpr
      ⟨p/2,hj,ep,(bit _ hj).mpr ?_⟩⟩
    rw [e]
    exact ⟨⟨h5,hp'⟩,hq,hf⟩

end H5

namespace H5
open Finset

def entries (a b c : ℕ) : Finset ℕ := ({a,b,c} : Finset ℕ).erase 127

private theorem entries_one {a : ℕ} (ha : a < 127) :
    entries a 127 127 = {a} := by
  ext i
  simp [entries]
  omega

private theorem entries_two {a b : ℕ} (ha : a < 127) (hb : b < a) :
    entries a b 127 = {a,b} := by
  ext i
  simp [entries]
  omega

private theorem entries_three {a b c : ℕ} (ha : a < 127) (hb : b < a) (hc : c < b) :
    entries a b c = {a,b,c} := by
  ext i
  simp [entries]
  omega

theorem trio_spec (a b c : ℕ) (ht : trio a b c) :
    entries a b c ∈ (Finset.range 127).powerset ∧
    (entries a b c).Nonempty ∧ (entries a b c).card ≤ 3 := by
  obtain ⟨ha,ht⟩ := ht
  rcases ht with ⟨rfl,rfl⟩ | ⟨hb,rfl | hc⟩
  · simp [entries_one ha,ha]
  · rw [entries_two ha hb]
    simp [ne_of_gt hb]
    intro i hi
    simp at hi
    rw [mem_range]
    omega
  · rw [entries_three ha hb hc]
    simp [ne_of_gt hb,ne_of_gt hc,ne_of_gt (lt_trans hc hb)]
    intro i hi
    simp at hi
    rw [mem_range]
    omega

theorem pair_covers (U : Finset ℕ) (hu : U ∈ (Finset.range 127).powerset)
    (hne : U.Nonempty) (hc : U.card ≤ 2) :
    ∃ a b, pair a b ∧ U = entries a b 127 := by
  let a := U.max' hne
  have ha : a ∈ U := U.max'_mem hne
  have ha' := mem_range.mp (mem_powerset.mp hu ha)
  have hU : insert a (U.erase a) = U := insert_erase ha
  have hn : (U.erase a).card ≤ 1 := by
    rw [card_erase_of_mem ha]
    omega
  rcases Nat.eq_zero_or_pos (U.erase a).card with he | he
  · rw [card_eq_zero.mp he] at hU
    exact ⟨a,127,⟨ha',Or.inr rfl⟩,by rw [entries_one ha']; exact hU.symm⟩
  · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show (U.erase a).card = 1 by omega)
    obtain ⟨hba,hbU⟩ := mem_erase.mp (show b ∈ U.erase a by simp [hb])
    have hlt : b < a := lt_of_le_of_ne (U.le_max' b hbU) hba
    rw [hb] at hU
    exact ⟨a,b,⟨ha',Or.inl hlt⟩,by rw [entries_two ha' hlt]; exact hU.symm⟩

private theorem tripleEven (x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    ((decide (x = 1) ^^ decide (y = 1)) ^^ decide (z = 1)) = false ↔
      Even (x + (y + z)) := by
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide

theorem joint_spec (col : ℕ → ℕ) (h127 : col 127 = 0)
    (hs : ∀ i < 127, ∀ k < 786432, (qAt k).Prime →
      ((col i).testBit k = true ↔ bit (qAt k) (Nat.nth Nat.Prime i) = 1))
    (a b c : ℕ) (ht : trio a b c)
    (k : ℕ) (hk : k < 786432) (hq : (qAt k).Prime) :
    ((joint col a b c).testBit k = false ↔
      Even (∑ i ∈ entries a b c, bit (qAt k) (Nat.nth Nat.Prime i))) := by
  let f (i : ℕ) := bit (qAt k) (Nat.nth Nat.Prime i)
  have he (i : ℕ) (hi : i < 127) :
      (col i).testBit k = decide (f i = 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hs i hi k hk hq
  have h0 : (col 127).testBit k = false := by simp [h127]
  have hf (i : ℕ) : f i ≤ 1 := bit_le _ _
  change _ ↔ Even (∑ i ∈ entries a b c, f i)
  obtain ⟨ha,ht⟩ := ht
  rw [joint,Nat.testBit_xor,Nat.testBit_xor, he a ha]
  rcases ht with ⟨rfl,rfl⟩ | ⟨hb,rfl | hc⟩
  · rw [h0,entries_one ha,sum_singleton]
    simpa using tripleEven (f a) 0 0 (hf a) (by decide) (by decide)
  · rw [he b (lt_trans hb ha), h0, entries_two ha hb,
      sum_insert (by simp [ne_of_gt hb]),sum_singleton]
    simpa using tripleEven (f a) (f b) 0 (hf a) (hf b) (by decide)
  · rw [he b (lt_trans hb ha), he c (lt_trans hc (lt_trans hb ha)),
      entries_three ha hb hc,
      sum_insert (by simp [ne_of_gt hb,ne_of_gt (lt_trans hc hb)]),
      sum_insert (by simp [ne_of_gt hc]), sum_singleton]
    exact tripleEven (f a) (f b) (f c) (hf a) (hf b) (hf c)

end H5

namespace H5

private def basePos (m n : ℕ) := 2^n * (m / 2^n)

private theorem pos_step (m n : ℕ) :
    basePos m n = basePos m (n+1) + (if m.testBit n then 2^n else 0) := by
  have eq := Nat.mod_add_div (m / 2^n) 2
  rw [basePos, basePos, pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : m / 2^n % 2 = 1
  · simp only [h, decide_true, ite_true]
    calc
      _ = 2^n * (1 + 2 * (m / 2^n / 2)) := congrArg (2^n * ·) (by omega)
      _ = _ := by ring
  · simp only [h, decide_false]
    rw [mul_assoc]
    exact congrArg (2^n * ·) (by omega)

private theorem mod_step (m n : ℕ) :
    m % 2^(n+1) = m % 2^n + (if m.testBit n then 2^n else 0) := by
  have h : m % 2^n + basePos m n = m := Nat.mod_add_div _ _
  have g : m % 2^(n+1) + basePos m (n+1) = m := Nat.mod_add_div _ _
  rw [pos_step] at h
  omega

private theorem rankMask_bit (m n : ℕ) :
    (rankMask n (bits n m)).testBit (m % 2^n) = true := by
  induction n with
  | zero => rw [bits, rankMask, pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    rw [mod_step, bits, rankMask, Nat.testBit_or, Bool.or_eq_true]
    cases h : m.testBit n
    · left
      simpa only [Bool.false_eq_true, ite_false, add_zero] using ih
    · right
      simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
        Nat.testBit_shiftLeft, ih, Bool.and_true, decide_eq_true_eq]
      omega

private theorem loMask_eq (n : ℕ) (hn : n < 12) :
    loMask n = (2^(2^n)-1) ||| (((loMask n) <<< 2^(n+1)) &&& (2^4096-1)) := by
  interval_cases n <;> decide +kernel

private theorem loMask_bit (n : ℕ) (hn : n < 12) (k j : ℕ) (hj : j < 2^n)
    (hk : 2^(n+1) * k + j < 4096) :
    (loMask n).testBit (2^(n+1) * k + j) = true := by
  induction k with
  | zero =>
    rw [loMask_eq n hn, Nat.testBit_or, Bool.or_eq_true]
    left
    simpa only [mul_zero, zero_add, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hj
  | succ k ih =>
    rw [Nat.mul_succ] at hk ⊢
    rw [loMask_eq n hn, Nat.testBit_or, Bool.or_eq_true]
    right
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        Nat.testBit_two_pow_sub_one]
    refine ⟨⟨decide_eq_true (by omega),?_⟩,decide_eq_true hk⟩
    rw [show 2^(n+1)*k + 2^(n+1) + j - 2^(n+1) = 2^(n+1)*k + j by omega]
    exact ih (by omega)

private theorem block_lt (m n : ℕ) (hm : m < 4096) (hn : n ≤ 12) :
    basePos m n + 2^n ≤ 4096 := by
  have h : m < 2^n * 2^(12-n) := by rw [← pow_add, Nat.add_sub_of_le hn]; exact hm
  have hq : m / 2^n < 2^(12-n) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr
    (by rwa [mul_comm])
  unfold basePos
  rw [← Nat.mul_succ]
  apply le_trans (Nat.mul_le_mul_left _ hq)
  rw [← pow_add, Nat.add_sub_of_le hn]
  decide

private theorem combine_lift (x v b s j : ℕ) (a : Bool)
    (h₀ : x.testBit j = true → v.testBit (b+j) = true)
    (h₁ : x.testBit (j+s) = true → v.testBit (b+(j+s)) = true)
    (h : (combineBit a x (x >>> s)).testBit j = true) :
    (combineBit a v (v >>> s)).testBit (b+j) = true := by
  have r₁ : s+j = j+s := by omega
  have r₂ : s+(b+j) = b+(j+s) := by omega
  cases a
  · simp only [combineBit, Bool.false_eq_true, ite_false, Nat.testBit_or,
      Nat.testBit_shiftRight, Bool.or_eq_true] at h ⊢
    rw [r₁] at h
    rw [r₂]
    exact Or.imp h₀ h₁ h
  · simp only [combineBit, ite_true, Nat.testBit_and, Nat.testBit_shiftRight,
      Bool.and_eq_true] at h ⊢
    rw [r₁] at h
    rw [r₂]
    exact ⟨h₀ h.1, h₁ h.2⟩

private theorem wire_hit (a m : ℕ) (r : Bool) (hm : m < 4096)
    (ha : ∀ i < 12, a.testBit i = if m.testBit i then !r else r)
    (n : ℕ) (hn : n ≤ 12) (x v : ℕ)
    (hv : ∀ j < 2^n, x.testBit j = true → v.testBit (basePos m n + j) = true)
    (h : run n a x = true) : (wire r n v).testBit m = true := by
  induction n generalizing x v with
  | zero =>
    have h₀ := hv 0 (by decide) h
    simpa only [wire, basePos, pow_zero, Nat.div_one, one_mul, add_zero] using h₀
  | succ n ih =>
    rw [wire]
    rw [run] at h
    apply ih (by omega) (combineBit (a.testBit n) x (x >>> (2^n))) _ _ h
    intro j hj tx
    have hi : n < 12 := hn
    have hl : (loMask n).testBit (basePos m (n+1)+j) = true := by
      apply loMask_bit n hi _ _ hj
      have hq := block_lt m (n+1) hm hn
      change basePos m (n+1) + j < 4096
      rw [pow_succ] at hq
      omega
    have t := combine_lift x v (basePos m (n+1)) (2^n) j (a.testBit n)
      (hv j (by rw [pow_succ]; omega)) (hv (j+2^n) (by rw [pow_succ]; omega)) tx
    rw [ha n hi] at t
    rw [stage, Nat.testBit_or, Bool.or_eq_true, pos_step]
    cases hbit : m.testBit n
    · left
      simp only [hbit, Bool.false_eq_true, ite_false] at t
      simp only [Bool.false_eq_true, ite_false, add_zero, Nat.testBit_and, hl, t, Bool.and_true]
    · right
      simp only [hbit, ite_true] at t
      simp only [ite_true, Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true,
        decide_eq_true_eq]
      rw [show basePos m (n+1) + 2^n + j - 2^n = basePos m (n+1) + j by omega]
      exact ⟨by omega,t,hl⟩

theorem bad_ne (v m : ℕ) (hm : m < 4096) (hb : bits 12 m = 6)
    (h : run 12 m v = true) (hc : run 12 (4095 - m) v = true) :
    fastBad v ≠ 0 := by
  have hm' : m < 2^12 := hm
  have hv : ∀ j < 2^12, v.testBit j = true → v.testBit (basePos m 12+j) = true := by
    intro j _ hj
    simpa only [basePos, Nat.div_eq_of_lt hm', mul_zero, zero_add] using hj
  have t₁ := wire_hit m m false hm (by intro i _; cases m.testBit i <;> rfl) 12 le_rfl v v hv h
  have t₂ := wire_hit (4095-m) m true hm (by
    intro i hi
    rw [show 4095-m = 2^12-(m+1) by omega, Nat.testBit_two_pow_sub_succ hm',
      decide_eq_true hi, Bool.true_and]
    cases m.testBit i <;> rfl) 12 le_rfl v v hv hc
  have t₃ := rankMask_bit m 12
  rw [hb, Nat.mod_eq_of_lt hm'] at t₃
  have hs : (fastBad v).testBit m = true := by
    rw [fastBad, Nat.testBit_and, Nat.testBit_and, t₁, t₂, t₃]
    rfl
  intro H
  simp [H] at hs

end H5

namespace H5

open Finset

private theorem centerIndex (n : ℕ) (h : 1048576 ≤ n) (h' : n < 2097152)
    (he : Even n) (hd : ¬ 3 ∣ n) : ∃ i < 349525, center i = n := by
  obtain ⟨k,hk⟩ := he
  by_cases hz : (n-1048576) % 6 = 0
  · refine ⟨2*((n-1048576)/6),by omega,?_⟩
    unfold center
    omega
  · have hne : (n-1048576) % 6 ≠ 2 := by
      intro heq
      exact hd ⟨349526 + 2*((n-1048576)/6),by omega⟩
    have hfour : (n-1048576) % 6 = 4 := by omega
    refine ⟨2*((n-1048576)/6)+1,by omega,?_⟩
    unfold center
    omega

private theorem tileMasks (n S : ℕ) (U : Finset ℕ)
    (hn : 1048576 ≤ n) (hn' : n < 2097152) (he : Even n)
    (hS : ∀ k < 786432, (qAt k).Prime → (S.testBit k = false ↔
      Even (∑ i ∈ U, bit (qAt k) (Nat.nth Nat.Prime i)))) :
    (∃ A B : Finset ℕ, tile A B ∧ ∀ x ∈ A ∪ B,
      ∃ p ∈ (Finset.Icc 5 524288).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p)),
        p / 2 % 4096 = x ∧ Even (∑ i ∈ U, bit (n-p) (Nat.nth Nat.Prime i))) ↔
    ∃ m : ℕ, m < 4096 ∧ bits 12 m = 6 ∧
      run 12 m (available sieveP sieveQ S n) = true ∧
      run 12 (4095-m) (available sieveP sieveQ S n) = true := by
  refine Iff.trans ?_ (tile_iff split_disjoint _)
  apply exists_congr
  intro A
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  exact (avail_spec (sieveP_spec per) (sieveQ_spec per) n hn hn' he S
    (fun q => Even (∑ i ∈ U, bit q (Nat.nth Nat.Prime i))) hS x).symm

theorem solve (col : ℕ → ℕ) (h127 : col 127 = 0)
    (hs : ∀ i < 127, ∀ k < 786432, (qAt k).Prime →
      ((col i).testBit k = true ↔ bit (qAt k) (Nat.nth Nat.Prime i) = 1))
    (pos : ∀ i < 349525, ∃ a b c m : ℕ, trio a b c ∧ m < 4096 ∧ bits 12 m = 6 ∧
      let v := available sieveP sieveQ (joint col a b c) (center i)
      run 12 m v = true ∧ run 12 (4095 - m) v = true)
    (neg : ∀ a b, pair a b → fastBad (available sieveP sieveQ (joint col a b 127) 1534634) = 0) :
(open scoped Classical in
let bit := fun (q l : ℕ) =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1
let E := (Finset.Ico 1048576 2097152).filter fun n => Even n ∧ ¬ 3 ∣ n
let ps := fun (n : ℕ) => (Finset.Icc 5 524288).filter fun p =>
  Nat.Prime p ∧ Nat.Prime (n-p)
let lab := fun (p : ℕ) => p/2 % 4096
let test := fun (n p : ℕ) (U : Finset ℕ) =>
  Even (∑ i ∈ U, bit (n-p) (Nat.nth Nat.Prime i))
let tile := fun (A B : Finset ℕ) =>
  A.card = 64 ∧ B.card = 64 ∧
  ∀ r ∈ Finset.range 4096, ((A ×ˢ B).filter fun z => (z.1+z.2) % 4096 = r).card = 1
let short := fun n (r : ℕ) =>
  ∃ U ∈ (Finset.range 127).powerset, U.Nonempty ∧ U.card ≤ r ∧
    ∃ A B : Finset ℕ, tile A B ∧
      ∀ x ∈ A ∪ B, ∃ p ∈ ps n, lab p = x ∧ test n p U
(∀ n ∈ E, short n 3) ∧ ¬ short 1534634 2) := by
  classical
  intro bit' E ps lab test tile' short
  constructor
  · intro n hn
    obtain ⟨hi,he,hd⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    obtain ⟨i,hidx,rfl⟩ := centerIndex n h₁ h₂ he hd
    obtain ⟨a,b,c,m,ht,hm,hbits,hv⟩ := pos i hidx
    obtain ⟨hu,hne,hcard⟩ := trio_spec a b c ht
    refine ⟨entries a b c,hu,hne,hcard,?_⟩
    exact (tileMasks (center i) (joint col a b c) (entries a b c)
      h₁ h₂ he (joint_spec col h127 hs a b c ht)).mpr ⟨m,hm,hbits,hv⟩
  · rintro ⟨U,hu,hne,hcard,hAB⟩
    obtain ⟨a,b,hp,rfl⟩ := pair_covers U hu hne hcard
    have ht : trio a b 127 := by
      rcases hp.2 with h|h
      · exact ⟨hp.1,Or.inr ⟨h,Or.inl rfl⟩⟩
      · exact ⟨hp.1,Or.inl ⟨h,rfl⟩⟩
    obtain ⟨m,hm,hbits,hr,hr'⟩ := (tileMasks 1534634 (joint col a b 127)
      (entries a b 127) (by decide) (by decide) (by norm_num)
      (joint_spec col h127 hs a b 127 ht)).mp hAB
    exact bad_ne _ m hm hbits hr hr' (neg a b hp)

end H5
