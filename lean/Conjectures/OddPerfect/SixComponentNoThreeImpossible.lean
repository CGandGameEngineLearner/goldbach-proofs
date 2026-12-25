import Mathlib

private lemma sumLess {p a : ℕ} (hp : a + 1 ≤ p) (b : ℕ) :
    a * (∑ i ∈ Finset.range (b+1), p^i) < (a+1)*p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih,Nat.mul_le_mul_right (p^b) hp]

theorem Conjectures.OddPerfect.SixComponentNoThreeImpossible : (∀ p a q b r c s d t e u f : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → r % 2 = 1 → 2 ≤ c → c % 2 = 0 → Nat.Prime s → 5 ≤ s → s % 2 = 1 → 2 ≤ d → d % 2 = 0 → Nat.Prime t → 5 ≤ t → t % 2 = 1 → 2 ≤ e → e % 2 = 0 → Nat.Prime u → 5 ≤ u → u % 2 = 1 → 2 ≤ f → f % 2 = 0 → q < r → r < s → s < t → t < u → p ≠ q → p ≠ r → p ≠ s → p ≠ t → p ≠ u → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) * (∑ i ∈ Finset.range (d + 1), s ^ i) * (∑ i ∈ Finset.range (e + 1), t ^ i) * (∑ i ∈ Finset.range (f + 1), u ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c * s ^ d * t ^ e * u ^ f) := by
  intro p a q b r c s d t e u f hp pm _ hq lq oq _ _ hr lr or _ _ hs ls os _ _ ht lt ot _ _ hu lu ou _ _
    qr rs st tu pq pr ps pt pu he
  have low := hp.two_le
  have p9 : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
  have p15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hp)
  have q9 : q ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hq)
  have q15 : q ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hq)
  have r9 : r ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hr)
  have r15 : r ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hr)
  have s9 : s ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hs)
  have s15 : s ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hs)
  have t9 : t ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ ht)
  have t15 : t ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ ht)
  have u9 : u ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hu)
  have u15 : u ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hu)
  by_cases h0 : p < q
  · have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 4+1 ≤ p) a) (sumLess (by omega : 6+1 ≤ q) b)) (sumLess (by omega : 10+1 ≤ r) c)) (sumLess (by omega : 12+1 ≤ s) d)) (sumLess (by omega : 16+1 ≤ t) e)) (sumLess (by omega : 18+1 ≤ u) f))
    linarith only [U,he,Nat.zero_le (p^a*q^b*r^c*s^d*t^e*u^f)]
  by_cases h1 : p < r
  · have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 6+1 ≤ p) a) (sumLess (by omega : 4+1 ≤ q) b)) (sumLess (by omega : 10+1 ≤ r) c)) (sumLess (by omega : 12+1 ≤ s) d)) (sumLess (by omega : 16+1 ≤ t) e)) (sumLess (by omega : 18+1 ≤ u) f))
    linarith only [U,he,Nat.zero_le (p^a*q^b*r^c*s^d*t^e*u^f)]
  by_cases h2 : p < s
  · have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 10+1 ≤ p) a) (sumLess (by omega : 4+1 ≤ q) b)) (sumLess (by omega : 6+1 ≤ r) c)) (sumLess (by omega : 12+1 ≤ s) d)) (sumLess (by omega : 16+1 ≤ t) e)) (sumLess (by omega : 18+1 ≤ u) f))
    linarith only [U,he,Nat.zero_le (p^a*q^b*r^c*s^d*t^e*u^f)]
  by_cases h3 : p < t
  · have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 12+1 ≤ p) a) (sumLess (by omega : 4+1 ≤ q) b)) (sumLess (by omega : 6+1 ≤ r) c)) (sumLess (by omega : 10+1 ≤ s) d)) (sumLess (by omega : 16+1 ≤ t) e)) (sumLess (by omega : 18+1 ≤ u) f))
    linarith only [U,he,Nat.zero_le (p^a*q^b*r^c*s^d*t^e*u^f)]
  by_cases h4 : p < u
  · have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 16+1 ≤ p) a) (sumLess (by omega : 4+1 ≤ q) b)) (sumLess (by omega : 6+1 ≤ r) c)) (sumLess (by omega : 10+1 ≤ s) d)) (sumLess (by omega : 12+1 ≤ t) e)) (sumLess (by omega : 18+1 ≤ u) f))
    linarith only [U,he,Nat.zero_le (p^a*q^b*r^c*s^d*t^e*u^f)]
  · have U := (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (sumLess (by omega : 18+1 ≤ p) a) (sumLess (by omega : 4+1 ≤ q) b)) (sumLess (by omega : 6+1 ≤ r) c)) (sumLess (by omega : 10+1 ≤ s) d)) (sumLess (by omega : 12+1 ≤ t) e)) (sumLess (by omega : 16+1 ≤ u) f))
    linarith only [U,he,Nat.zero_le (p^a*q^b*r^c*s^d*t^e*u^f)]
