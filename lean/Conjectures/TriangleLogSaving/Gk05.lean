import Mathlib
import Conjectures.TriangleLogSaving.Gk05.Soundness
import Conjectures.TriangleLogSaving.Gk05.Verify

private lemma gk05_bridge :
    ∀ t ∈ Gk05.TGK,
    ∀ w, Gk05.validGK t.1 t.2 w → (∃ x ∈ Gk05.EGK t.1 t.2, w x = 1) →
      (∃ x ∈ Gk05.EGK t.1 t.2, 0 < w x ∧ w x < 1) →
      (∀ v, Gk05.validGK t.1 t.2 v → (Gk05.suppGK t.1 t.2 v).Nonempty →
        Gk05.suppGK t.1 t.2 v ⊆ Gk05.suppGK t.1 t.2 w →
        Gk05.suppGK t.1 t.2 w ⊆ Gk05.suppGK t.1 t.2 v) →
      Gk05.Gk05Conclusion t.1 t.2 w := by
  rintro ⟨P, s⟩ ht w hval h1 hfrac hmin
  obtain ⟨hs, hs_eq, hlo, hhi, hne⟩ := Gk05.s_even_of_mem_TGK ht
  obtain ⟨sCerts, hcert⟩ := Gk05.checkForSCert_all hs hlo hhi hne
  exact Gk05.soundness_checkForSCert ht hs_eq hval h1 hfrac hmin hcert

theorem Conjectures.TriangleLogSaving.Gk05 : (open scoped Classical in
let n : ℕ := 1024
let I : Finset ℕ := Finset.Ico 256 512
let A := I.filter Nat.Prime
let U := I.filter fun x => 13 < (n-x).minFac
let T := (U.powerset ×ˢ (Finset.Icc (-255:ℤ) 255)).filter fun t =>
  let P := t.1
  let s := t.2
  let Q := P.image fun x => ((x:ℤ)+s).toNat
  s ≠ 0 ∧ (P ∩ A).Nonempty ∧ Q ⊆ U ∧ Disjoint P Q ∧ Disjoint Q A
∀ t ∈ T,
let P := t.1
let s := t.2
let Q := P.image fun x => ((x:ℤ)+s).toNat
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let supp := fun w : ℕ → ℝ => E.filter fun x => 0 < w x
∀ w, valid w → (∃ x ∈ E, w x = 1) → (∃ x ∈ E, 0 < w x ∧ w x < 1) →
  (∀ v, valid v → (supp v).Nonempty → supp v ⊆ supp w → supp w ⊆ supp v) →
  ∃ C ⊆ P, ∃ d : ℕ, ∃ u v : ℤ,
    (d = 0 ∧ C = P ∨ 0 < d ∧ Disjoint C (C.image (fun x => x+d)) ∧
      P = C ∪ C.image (fun x => x+d)) ∧
    u < v ∧ u+v = s+(d:ℤ) ∧
    (∀ x ∈ C, ∀ j ∈ ({u,v} : Finset ℤ), ∃ y ∈ E, (y:ℤ) = (x:ℤ)+j) ∧
    ((E.filter fun x => w x = 1).card = 1) ∧
    ∀ x ∈ E, 2*w x =
      (if ∃ a ∈ C, (x:ℤ) = (a:ℤ)+u then (1:ℝ) else 0) +
      (if ∃ a ∈ C, (x:ℤ) = (a:ℤ)+v then (1:ℝ) else 0)) := by
  classical
  exact gk05_bridge
