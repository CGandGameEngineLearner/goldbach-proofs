import Mathlib
import Conjectures.SampleCompression.MissingWordDefect.Decoder
import Conjectures.SampleCompression.MissingWordDefect.Extension

theorem Conjectures.SampleCompression.MissingWordDefect : (by
  classical
  let M {X : Type} (U : Finset X) (d : ℕ) :=
    (U.powerset.filter fun T => T.card < d+1).card
  let G {X : Type} (H : Finset (Finset X)) (T : Finset X) :=
    T.powerset \ H.image (fun h => T ∩ h)
  exact
    (∀ (X : Type) (U : Finset X) (d : ℕ) (H : Finset (Finset X))
        (m : Finset X → Finset X),
      H ⊆ U.powerset → M U d ≤ H.card + 1 →
      (∀ T ⊆ U, T.card = d+1 → m T ∈ G H T) →
      ∀ S ⊆ U, d ≤ S.card → ∀ h : Finset X,
        (∀ T ⊆ S, T.card = d+1 → T ∩ h ≠ m T) →
        ∃ I ⊆ S, I.card = d ∧
          ∀ z ∈ S, z ∉ I → (z ∈ m (insert z I) ↔ z ∉ h)) ∧
    ∀ (X : Type) (U : Finset X) (d : ℕ), 3 ≤ d → d+2 ≤ U.card →
      ∃ (H : Finset (Finset X)) (h : Finset X),
        H ⊆ U.powerset ∧ H.card + 2 = M U d ∧ h ∈ H ∧
        (∀ T ⊆ U, T.card ≤ d → G H T = ∅) ∧
        (∀ T ⊆ U, T.card = d+1 → (G H T).card = 1) ∧
        (∀ a ⊆ U, a ∉ H → ∃ T ⊆ U, T.card = d+1 ∧ T ∩ a ∈ G H T) ∧
        ∀ I ⊆ U, I.card = d → ∃ z ∈ U, z ∉ I ∧
          ∃ w ∈ G H (insert z I), (z ∈ w ↔ z ∈ h)) := by
  classical
  constructor
  · intro X U d H m sub size chosen S s room h compat
    exact GapFaces.recover_sample (m := m) (d := d) (H := H) (h := h)
      (U := U) chosen sub size s room compat
  · intro X U d p room
    obtain ⟨H,h,_,sharp,n,t,bad,_⟩ := GapFaces.exists_seed p room
    exact ⟨H,h,sharp.1,n,t,fun T s r => sharp.2.1 T s (Nat.lt_succ_of_le r),
      sharp.2.2.1,sharp.2.2.2,fun I s r => bad I s (congrArg Nat.succ r)⟩
