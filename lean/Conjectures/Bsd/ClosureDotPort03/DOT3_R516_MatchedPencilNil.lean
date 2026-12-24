import Mathlib
/-! Pure finite determinant identities from BracketTests.lean 4b7edecd778d7fbae284c0b338a653d387425126 and C15/Brkt 01acb7ed023e63460cef6e684dead5d320ea314a. Actual nilpotent hypotheses and unit coordinates; no geometry or general evaluation claim. NEED-PC1. -/
noncomputable section
namespace Dot3Private

def detR516 {S : Type*} [CommRing S] (x y : Bool → S) : S :=
  x false * y true - x true * y false

private theorem detSymmR516 {S : Type*} [CommRing S] {x y : Bool → S} {k : ℕ}
    (h : detR516 x y ^ k = 0) : detR516 y x ^ k = 0 := by
  have e : detR516 y x = -(detR516 x y) := by unfold detR516; ring
  rw [e, ← neg_one_mul, mul_pow, h, mul_zero]

private theorem detChainR516 {S : Type*} [CommRing S] {x y z : Bool → S} {m n k : ℕ}
    (h₁ : detR516 x y ^ m = 0) (h₂ : detR516 y z ^ n = 0)
    (h : m+n ≤ k) (i : Bool) : (y i * detR516 x z)^k = 0 := by
  have he : y i * detR516 x z = detR516 x y * z i + detR516 y z * x i := by
    cases i <;> unfold detR516 <;> ring
  rw [he]
  apply (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
  · rw [mul_pow,h₁,zero_mul]
  · rw [mul_pow,h₂,zero_mul]
  · omega

private theorem detFrobR516 {S : Type*} [CommRing S] {x y : Bool → S} {q b m k : ℕ}
    (hq : q.Prime) (hb : (q : S)^b = 0)
    (hx : detR516 x y ^ (q*m) = 0) (hk : m+b ≤ k) :
    detR516 (x^q) (y^q)^k = 0 := by
  have aux {u v : S} (h : (u-v)^(q*m) = 0) : (u^q-v^q)^k = 0 := by
    obtain ⟨r,he⟩ := exists_add_pow_prime_eq hq (u-v) v
    rw [sub_add_cancel] at he
    rw [he,add_right_comm,add_sub_cancel_right]
    apply (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
    · rw [← pow_mul,h]
    · rw [mul_assoc,mul_assoc,mul_pow,hb,zero_mul]
    · omega
  simpa only [detR516,Pi.pow_apply,← mul_pow] using
    (show ((x false*y true)^q-(x true*y false)^q)^k = 0 from aux hx)

theorem matchedPencilNilR516 {S : Type*} [CommRing S] {A B x y : Bool → S}
    {u p s t r : ℕ} (hp : p.Prime) (hu : u=1 ∨ u=p) (hp' : (p:S)^s=0)
    (ha : ∃ i, IsUnit (A i)) (hb : ∃ i, IsUnit (B i))
    (hab : (p:S) ∣ detR516 A (B^u))
    (hx : detR516 A x ^ t=0) (hy : detR516 B y ^ (u*t)=0)
    (hr : t+s+(t+s)≤r) : detR516 x (y^u)^r=0 := by
  have hab' : detR516 A (B^u)^s=0 := by
    obtain ⟨c,hc⟩ := hab
    rw [hc,mul_pow,hp',zero_mul]
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hxy := detChainR516 (detSymmR516 hx) hab' le_rfl i
  rw [mul_pow,(hi.pow _).mul_right_eq_zero] at hxy
  have hy' : detR516 (B^u) (y^u)^(t+s)=0 := by
    rcases hu with rfl | rfl
    · rw [one_mul] at hy
      rw [pow_one,pow_one]
      exact pow_eq_zero_of_le (Nat.le_add_right t s) hy
    · exact detFrobR516 hp hp' hy le_rfl
  have h := detChainR516 hxy hy' hr j
  rw [Pi.pow_apply,mul_pow,((hj.pow _).pow _).mul_right_eq_zero] at h
  exact h
end Dot3Private
