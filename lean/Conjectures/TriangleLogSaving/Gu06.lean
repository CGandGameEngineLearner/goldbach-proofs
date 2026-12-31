import Conjectures.TriangleLogSaving.Gu06.Critical

theorem Conjectures.TriangleLogSaving.Gu06 : (open scoped Classical in
∀ β : ℝ, 0 < β → β < 1 →
(5/6 < β ↔ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n : ℝ) / L^2
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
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
let l := Real.rpow L β
let size := fun (S : Finset ℕ) =>
  (n:ℝ) ≤ 10*L*S.card ∧ L*S.card ≤ (n:ℝ) ∧
  ∀ x ∈ S, ∀ y ∈ S, x % m=y % m → x=y
∀ X S T : Finset ℕ, X ⊆ I → (∀ x ∈ X, l < Real.log x.minFac) →
  good l S → good l T → size X → size S → size T →
  hist S T → agree X S T → Disjoint X S → ((X ∩ T).card : ℝ) ≤ ε*Z)) := by
  intro β _ hb
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (RoughH.upper β h hb ε he)
    refine ⟨N, ?_⟩
    intro n hn _ _
    dsimp only
    intro X S T hX hP hS hT hx hs ht hm ha hd
    exact hN n hn X S T ⟨hX,hP,hS,hT,hx,hs,ht,hm,ha,hd⟩
  · intro h
    by_contra! hβ
    obtain ⟨ε, he, hε⟩ := RoughH.counter β hβ
    obtain ⟨N, hN⟩ := h ε he
    obtain ⟨n, hn, hn', he', X, S, T, ⟨hX,hP,hS,hT,hx,hs,ht,hm,ha,hd⟩, hgt⟩ := hε N
    exact hgt.not_ge (hN n hn hn' he' X S T hX hP hS hT hx hs ht hm ha hd)
