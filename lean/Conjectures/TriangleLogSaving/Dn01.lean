import Conjectures.TriangleLogSaving.Dn01.Final46
import Conjectures.TriangleLogSaving.Dn01.Final47

theorem Conjectures.TriangleLogSaving.Dn01 : (open scoped Classical in
let good := fun n : ℕ =>
  let I := Finset.range n
  let C := fun (u : ℕ → ℕ) (h : ℕ) => ∑ x ∈ I, u x * u ((x+h) % n)
  0 < n ∧ ∃ v w : ℕ → ℕ, (∑ x ∈ I, v x) = 49 ∧ (∑ x ∈ I, w x) = 49 ∧
    v 0 = 7 ∧ (∀ x ∈ I, x ≠ 0 → v x ≤ 1) ∧ (∀ x ∈ I, w x ≤ 2) ∧
    ∀ h ∈ I, C v h = C w h
good 48 ∧ ∀ n : ℕ, good n → 48 ≤ n) := by
  intro good
  refine ⟨ex161,?_⟩
  intro n hn
  have h43 := small161 n hn
  by_contra! h48
  interval_cases n
  · exact lo4345.1 hn
  · obtain ⟨_,v,w,hv,hw,h0,h1,h2,hc⟩ := hn
    exact evNo44 v w hv hw h0 h1 h2 hc
  · exact lo4345.2 hn
  · obtain ⟨_,v,w,hv,hw,h0,h1,h2,hc⟩ := hn
    exact evNo46 v w hv hw h0 h1 h2 hc
  · obtain ⟨_,v,w,hv,hw,h0,h1,h2,hc⟩ := hn
    exact no47 v w hv hw h0 h1 h2 hc
