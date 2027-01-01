import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Soundness
import Conjectures.TriangleLogSaving.Gk04.Verify

private lemma gk04_bridge :
    Gk04.extraGK.card = 1393 ∧ Gk04.lossGK.card = 122 ∧
    Gk04.extraGK ∩ Gk04.lossGK = {(({291, 321, 323, 383} : Finset ℕ), (114 : ℤ))} :=
  Gk04.gk04_main_from_certs
    Gk04.extraK0_exists_cert
    Gk04.extraKpos_exists_cert
    Gk04.loss_exists_cert
    Gk04.checkForSCert_all

theorem Conjectures.TriangleLogSaving.Gk04 : (open scoped Classical in
let n : ℕ := 1024
let I : Finset ℕ := Finset.Ico 256 512
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => 13 < (n-x).minFac
let T := (U.powerset ×ˢ (Finset.Icc (-255:ℤ) 255)).filter fun t =>
  let P := t.1
  let s := t.2
  let Q := P.image fun x => ((x:ℤ)+s).toNat
  s ≠ 0 ∧ (P ∩ A).Nonempty ∧ Q ⊆ U ∧ Disjoint P Q ∧ Disjoint Q A
let extra := T.filter fun t =>
  let P := t.1
  let s := t.2
  let Q := P.image fun x => ((x:ℤ)+s).toNat
  let E := U \ (A ∪ P ∪ Q)
  let M := fun (d x : ℕ) =>
     ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
     ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
  let J := Finset.Icc 1 n
  let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
  let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
    (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
    ∀ x ∈ E, w x = 0
  let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
    (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
    ∀ x ∈ E, Z (w x)
  ∃ F ⊆ E, recover F ∧ (∀ G ⊆ E, G.card ≤ F.card → ¬ saturate G)
let bad : Finset ℕ × ℤ → Prop := fun t =>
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
  ∃ w, valid w ∧ ∀ v, valid v → (∀ x ∈ E, v x = 0 ∨ v x = 1) →
      (∑ x ∈ E ∩ B, v x) < ∑ x ∈ E ∩ B, w x
let loss := @Finset.filter _ bad (fun t => Classical.propDecidable (bad t)) T
extra.card = 1393 ∧ loss.card = 122 ∧
  extra ∩ loss = {(({291,321,323,383} : Finset ℕ), (114:ℤ))}) :=
  Gk04.gk04_official_of_gk gk04_bridge
