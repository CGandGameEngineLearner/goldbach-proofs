import Conjectures.TriangleLogSaving.Gu02.Complete

theorem Conjectures.TriangleLogSaving.Gu02 : (open scoped Classical in
∀ β : ℝ, 0 < β → β < 1 → β ≠ 1/4 →
(β < 1/4 ↔ ∀ k₀ : ℕ, ∃ k : ℕ, k₀ ≤ k ∧ 16 ≤ k ∧
let m := (2 : ℕ)^k
let h := Nat.sqrt k
let n := m*h
let inj := fun (X : Finset ℕ) => ∀ x ∈ X, ∀ y ∈ X, x % m = y % m → x = y
let corr := fun (X Y : Finset ℕ) (z : ℤ) =>
  ((X ×ˢ Y).filter fun p => (p.2 : ℤ) - (p.1 : ℤ) = z).card
let hit := fun (X Y : Finset ℕ) (j : ℤ) => corr X Y (j*m)
let pow := fun z : ℕ => (Finset.range (k+1)).sup fun j : ℕ =>
   if (2 : ℕ)^j ≤ z then (2 : ℕ)^j else 0
let d := pow (n / (k*k))
let e := pow (m / k)
let H := fun (X Y : Finset ℕ) => ((X ×ˢ Y).filter fun p =>
    p.1 % m = p.2 % m ∧ p.1 % (2*m) ≠ p.2 % (2*m)).card
let plus := fun (X Y : Finset ℕ) => X.filter fun x => x+m ∈ Y
let minus := fun (X Y : Finset ℕ) => X.filter fun x => m ≤ x ∧ x-m ∈ Y
let F := fun (X Y : Finset ℕ) (q : ℕ) => ∑ i ∈ Finset.range q,
    min (((plus X Y).filter fun x => x % q = i).card) (((minus X Y).filter fun x => x % q = i).card)
let rough := fun a : ℕ => Real.rpow (k : ℝ) β < Real.log a.minFac
∃ A B C X : Finset ℕ, ∃ b : ℕ,
  h < 2*b ∧ 10*b ≤ 7*h ∧ 210 ∣ b ∧
  B = X ∪ (X.image (fun x => x+210)) ∪ (X.image (fun x => x+420+b*m)) ∧
  C = X ∪ (X.image (fun x => x+210+b*m)) ∪ (X.image (fun x => x+420+b*m)) ∧
  (∀ x ∈ A, rough (n+x)) ∧
  (∀ x ∈ B ∪ C, rough (3*n-x)) ∧
  (∀ X ∈ ([A,B,C] : List (Finset ℕ)),
    X ⊆ Finset.range n ∧ (∀ x ∈ X, Odd x) ∧ inj X ∧ n ≤ 2*k*X.card ∧ k*X.card ≤ 2*n) ∧
  (∀ r ∈ Finset.range (2*m),
   (B.filter fun x => x % (2*m) = r).card = (C.filter fun x => x % (2*m) = r).card) ∧
  (∀ z : ℤ, corr B B z = corr C C z) ∧
  (∀ z : ℤ, ∀ s : ℤ, s = 1 ∨ s = -1 →
    ¬ (∀ x : ℤ, (∃ b ∈ B, x = s*(b:ℤ) + z) ↔ ∃ c ∈ C, x = (c:ℤ))) ∧
  (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 2*j.natAbs ≤ h) → hit A B j = hit A C j) ∧
  n ≤ k^2 * hit A B 1 ∧ n ≤ k^2 * hit A B (-1) ∧
  plus A B = plus A C ∧ minus A B = minus A C ∧
  m * H A B ≤ A.card * B.card + 2*m ∧ A.card * B.card ≤ m * H A B + 2*m ∧
  n ≤ k^2 * F A B d ∧ F A B e = 0 ∧
  hit A B 0 = 0 ∧ n ≤ k^2 * hit A C 0)) := by
  intro β hb hu hn
  constructor
  · exact ShiftR.construct β hb
  · intro h
    rcases hn.lt_or_gt with he|he
    · exact he
    obtain ⟨K,hK⟩ := ShiftR.obstruct β he hu
    obtain ⟨k,hk,_,h⟩ := h K
    exact (hK k hk (ShiftR.dy k ((2^k*Nat.sqrt k)/(k*k))) (ShiftR.dy k (2^k/k)) h).elim
