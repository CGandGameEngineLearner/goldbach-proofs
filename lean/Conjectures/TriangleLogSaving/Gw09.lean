import Conjectures.TriangleLogSaving.Gw09.Result

theorem Conjectures.TriangleLogSaving.Gw09 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n:ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ s : ℕ, n < 8*s → 5*s < n → 2*m ∣ s → 210 ∣ s →
 let E := A.filter fun x => x ∈ U ∧ x+s ∈ U ∧ ∀ a ∈ A, a % m=x % m → a=x
 let covers := fun F : Finset ℤ =>
   0 ∉ F ∧ (s:ℤ) ∉ F ∧ E.card ≤ 2*(E.filter fun x =>
     ∃ t ∈ F, ∃ y ∈ U, (y:ℤ)=(x:ℤ)+t).card
 c*Y ≤ (E.card:ℝ) ∧
 (∃ F, covers F ∧ (F.card:ℝ) ≤ L^((1:ℝ)/2+ε)) ∧
 (∀ F, covers F → L^((1:ℝ)/2-ε) ≤ (F.card:ℝ))) := by
  obtain ⟨c,hc,h⟩ := ExtraS.result
  refine ⟨c,hc,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((h ε he).and (Filter.eventually_ge_atTop 100000))
  refine ⟨N,?_⟩
  intro n hn _ hev L Z Y I A m U s sl sh hm sd
  exact (hN n hn).1 s ⟨(hN n hn).2,hev,sl,sh,hm,sd⟩
