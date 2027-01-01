import Conjectures.LanglandsBridges.V4SpStandardLeviBoundaryElimination.Van
import Conjectures.LanglandsBridges.V4SpStandardLeviBoundaryElimination.Conj
import Conjectures.LanglandsBridges.V4SpStandardLeviBoundaryElimination.Move
import Conjectures.LanglandsBridges.V4SpStandardLeviBoundaryElimination.Weight

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SpStandardLeviBoundaryElimination : (by
  classical
  exact
    ∀ (k H X Y P Z : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
      [Group H] [TopologicalSpace H] [PartialOrder P] [WellFoundedLT P]
      (ι : k ≃+* ℂ) (n : ℕ),
    let d := 2*n+1
    let M := Matrix (Fin d) (Fin d) k
    let ss := fun A : H →* M => ∀ W : Submodule k (Fin d → k),
      (∀ g x, x ∈ W → (A g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (A g).mulVec x ∈ W') ∧ IsCompl W W'
    ∀ (B : M) (δ : H →* M) (F : Y → H) (f : X → ℂ)
      (T : Y → Fin (d+1) → Module.End ℂ (X → ℂ)) (N : Y → Fin (d+1) → ℕ)
      (ct : P → (X → ℂ) →ₗ[ℂ] (Z → ℂ))
      (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)] [∀ p, Algebra.FiniteType ℂ (R p)]
      (a : ∀ p, Y → Fin (d+1) → R p) (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)),
    let c := fun y (j : Fin (d+1)) => ι ((δ (F y)).charpoly.coeff j.val)
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    let gap := fun p y j => a p y j - algebraMap ℂ (R p) (c y j)
    IsUnit B → B.transpose = B → Continuous δ → ss δ →
    (∀ g, (δ g).transpose * B * δ g = B ∧ (δ g).det = 1) →
    Set.Finite {u : M | IsUnit u ∧ u.transpose * B * u = B ∧ u.det = 1 ∧ ∀ g, u * δ g = δ g * u} →
    (∀ y j, 0 < N y j ∧ ((T y j - c y j • 1) ^ N y j) f = 0) →
    (∀ p y j h, lower p h → lower p (T y j h) ∧ ct p (T y j h) = act p (a p y j) (ct p h)) →
    (∀ p (χ : R p →ₐ[ℂ] ℂ), ∃ (A : H →* M) (w : Fin d → ℤ) (S : Set Y),
      Continuous A ∧ ss A ∧ (∀ g, (A g).transpose * B * A g = B) ∧
      (∃ i, w i = 1) ∧ (∀ i j, B i j ≠ 0 → w i + w j = 0) ∧
      (∀ g i j, A g i j ≠ 0 → w i = w j) ∧
      Dense {x : H | ∃ y ∈ S, ∃ g : H, x = g * F y * g⁻¹} ∧
      ∀ y ∈ S, ∀ j : Fin (d+1), χ (a p y j) = ι ((A (F y)).charpoly.coeff j.val)) →
    (∀ p, ∃ (s : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
      ∑ i ∈ s, b i * gap p i.1 i.2 ^ N i.1 i.2 = 1) ∧
    ∀ p, ct p f = 0) := by
  classical
  intro k H X Y P Z _ _ _ _ _ _ _ _ _ _ ι n d M ss
  intro B δ F f T N ct R _ _ _ a act c lower gap hB hBT hδ hsδ hiδ hf hN hct hreal
  refine V4Elim.van d c f T N ct R a act hN hct ?_
  intro p χ he
  obtain ⟨A, w, S, hA, hsA, hiA, hw, hb, ha, hd, hc⟩ := hreal p χ
  obtain ⟨x, hx, ho, hi⟩ := V4Elim.conj B δ A F S hB hBT hδ hA hsδ hsA
    (fun g => (hiδ g).1) hiA hd (fun y hy j => ι.injective ((he y j).symm.trans (hc y hy j)))
  exact V4Elim.weight B A w hw hb ha
    (V4Elim.move B δ A (V4Elim.full n B δ hB hf) x hx ho hi)
