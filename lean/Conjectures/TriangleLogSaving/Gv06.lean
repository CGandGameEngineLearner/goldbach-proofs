import Conjectures.TriangleLogSaving.Gv06.Harvest
import Conjectures.TriangleLogSaving.Gv06.Transfer

theorem Conjectures.TriangleLogSaving.Gv06 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
let L := Real.log n
let Z := (n : ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let agree := fun (X S T : Finset ℕ) =>
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     count X S (j*m) = count X T (j*m)
let admissible := fun (C : Finset ℕ) =>
  good (Real.sqrt L) C ∧ hist B C ∧ agree A B C ∧
  (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C))
∃ C : Finset ℕ, admissible C ∧
  ((A ∩ B).card : ℝ)+c*Y ≤ ((A ∩ C).card : ℝ) ∧
  (∑ x ∈ B, x) = ∑ x ∈ C, x ∧
  (C \ B).card + (B \ C).card + 4*(A ∩ B).card = 4*(A ∩ C).card ∧
  (∀ q ∈ Finset.Icc 1 n, (q:ℝ) ≤ Real.log L → ∀ r ∈ Finset.range q,
    (B.filter fun x => x % q=r).card = (C.filter fun x => x % q=r).card)) := by
  obtain ⟨c,hc,h⟩ := PairG.harvest
  refine ⟨c,hc,?_⟩
  intro n₀
  obtain ⟨N,b,m,Q,n,E,hf,hn,hh,he,hl,hu,hb,hcount⟩ := h n₀
  refine ⟨n,hn,hh,he,?_⟩
  obtain ⟨C,ha,hgain,hs,hd,hist⟩ := PairG.transfer hf hl hu hb
  exact ⟨C,ha,(add_le_add_right hcount _).trans hgain,hs,hd,hist⟩
