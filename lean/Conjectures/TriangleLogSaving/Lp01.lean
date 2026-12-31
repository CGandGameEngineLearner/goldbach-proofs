import Conjectures.TriangleLogSaving.Lp01.BuildF
import Conjectures.TriangleLogSaving.Lp01.ProbeRead

theorem Conjectures.TriangleLogSaving.Lp01 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
let I := Finset.Icc 1 (k/2)
let b := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
let p := fun S U : Finset ℕ => (S ∩ U).card % 2
let ok := fun (F : Finset (Finset ℕ)) (U : Finset ℕ) =>
  ∀ S ∈ F, ∀ T ∈ F, same S T → (∀ h ∈ U, b S h = b T h) → G S = G T
∃ F : Finset (Finset ℕ), F.card ≤ 4692 ∧ (∀ S ∈ F, S ⊆ A) ∧
  (∀ J : Finset ℕ, J ⊆ A → J.card ≤ 12 → ∃ S ∈ F, ∃ T ∈ F, same S T ∧ S ∩ J = T ∩ J ∧ G S ≠ G T) ∧
  (∀ U : Finset ℕ, U ⊆ I → ok F U → 12 ≤ U.card) ∧
  ∃ (U : Finset ℕ) (L : ℕ → Finset ℕ) (t : ℕ), t ∈ U ∧ U ⊆ I ∧ U.card = 12 ∧ ok F U ∧
    (U.biUnion L).card = 13 ∧ (∀ h ∈ U, L h ⊆ A ∧ (L h).card = if h = t then 2 else 1) ∧
    (∀ h ∈ U, ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → same S T →
      (b S h = b T h ↔ p S (L h) = p T (L h))) ∧
    ∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ S ∉ F ∧ T ∉ F ∧ same S T ∧
      (∀ h ∈ U, b S h = b T h) ∧ G S = G T + 2) := by
  obtain ⟨F,hcard,hsub,hcut,hmin,hok,S,T,hs,ht,ns,nt,he,hp,hg⟩ :=
    LP01.buildF LP01.w_allowed LP01.readAt_eq LP01.read_eq
  refine ⟨F,hcard,hsub,hcut,hmin,LP01.probes,LP01.readAt,LP01.w 0,
    Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,LP01.probes_sub,LP01.probes_size,hok,
    LP01.union_read, LP01.probe_places LP01.pins_sub, LP01.read_using LP01.pins_sub,
    S,T,hs,ht,ns,nt,he,?_,hg⟩
  intro h hh
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hh
  exact (LP01.read_eq i S T hs ht he).mpr (hp i)
