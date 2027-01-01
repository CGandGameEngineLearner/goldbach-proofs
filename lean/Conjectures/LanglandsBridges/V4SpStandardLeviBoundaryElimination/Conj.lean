import Mathlib
import Conjectures.LanglandsBridges.V24Part7CuspidalSumWithAllMatrixTests
import Conjectures.LanglandsBridges.V24Part7ClassicalConjugacyAndExchange

set_option maxHeartbeats 400000 in
theorem V4Elim.conj {k H Y : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] [Group H] [TopologicalSpace H]
    {d : ℕ} (B : Matrix (Fin d) (Fin d) k) (δ A : H →* Matrix (Fin d) (Fin d) k)
    (F : Y → H) (S : Set Y) (hB : IsUnit B) (hBT : B.transpose = B)
    (hδ : Continuous δ) (hA : Continuous A)
    (hsδ : ∀ W : Submodule k (Fin d → k), (∀ g x, x ∈ W → (δ g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (δ g).mulVec x ∈ W') ∧ IsCompl W W')
    (hsA : ∀ W : Submodule k (Fin d → k), (∀ g x, x ∈ W → (A g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (A g).mulVec x ∈ W') ∧ IsCompl W W')
    (hiδ : ∀ g, (δ g).transpose * B * δ g = B) (hiA : ∀ g, (A g).transpose * B * A g = B)
    (hd : Dense {x : H | ∃ y ∈ S, ∃ g : H, x = g * F y * g⁻¹})
    (he : ∀ y ∈ S, ∀ j : Fin (d+1), (δ (F y)).charpoly.coeff j.val = (A (F y)).charpoly.coeff j.val) :
    ∃ P : Matrix (Fin d) (Fin d) k, IsUnit P ∧ P.transpose * B * P = B ∧ ∀ g, P * δ g = A g * P := by
  classical
  have htr : ∀ x, (δ x).trace = (A x).trace := by
    refine CuspidalSteps.traces δ A (fun y : S => F y.val) hδ hA ?_ ?_
    · apply hd.mono
      rintro _ ⟨y,hy,g,rfl⟩
      exact ⟨⟨y,hy⟩,g,rfl⟩
    · intro y a ha
      exact he y.val y.property ⟨a,Nat.lt_succ_of_le ha⟩
  obtain ⟨u,hu,hue⟩ := CuspidalSteps.matrix_equiv CuspidalSteps.trace_equiv δ A hsδ hsA htr
  have hh := Conjectures.LanglandsBridges.V24Part7ClassicalConjugacyAndExchange.1
    k H (Fin d) false B (1 : H →* kˣ) δ A u hB hBT
    (fun g => by simpa using hiδ g) (fun g => by simpa using hiA g) ⟨hu,hue⟩
  obtain ⟨Q,_,hi,hu',h'⟩ := hh.2.1
  exact ⟨_,hu',hi,h'⟩
