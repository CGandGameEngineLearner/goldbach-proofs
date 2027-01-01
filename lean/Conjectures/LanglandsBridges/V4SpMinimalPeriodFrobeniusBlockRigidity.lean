import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Select
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Trace
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Skew
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Limit
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.NoEmpty
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Pull
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Sums

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity : (by
  classical
  exact
    ∀ (k H X Y P Z : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [PartialOrder P] [WellFoundedLT P] (ι : k ≃+* ℂ) (n : ℕ),
    let I := Fin (2*n+1)
    let ss := fun {J : Type} [Fintype J] (A : H → Matrix J J k) =>
      let stable := fun W : Submodule k (J → k) => ∀ g, ∀ x ∈ W, (A g).mulVec x ∈ W
      ∀ W, stable W → ∃ W', stable W' ∧ IsCompl W W'
    ∀ (B : Matrix I I k) (δ : H →* Matrix I I k) (F : Y → H) (f : X → ℂ)
      (T : Y → Module.End ℂ (X → ℂ)) (N : Y → ℕ)
      (ct : P → (X → ℂ) →ₗ[ℂ] (Z → ℂ))
      (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)] [∀ p, Algebra.FiniteType ℂ (R p)]
      (a : ∀ p, Y → R p) (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)),
    let c := fun y => ι ((δ (F y)).trace + 2)
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    let plus := fun g => Matrix.fromBlocks (δ g) 0 0 (1 : Matrix (Fin 2) (Fin 2) k)
    2 ≤ n → IsUnit B → B.transpose = B → Continuous δ → ss δ →
    (∀ g, (δ g).transpose * B * δ g = B ∧ (δ g).det = 1) →
    (∀ x : I → k, (∀ g, (δ g).mulVec x = x) → x = 0) →
    Set.Finite {u : Matrix I I k | IsUnit u ∧ u.transpose * B * u = B ∧ u.det = 1 ∧
      ∀ g, u * δ g = δ g * u} →
    (∃ p, ct p f ≠ 0) → (∀ y, 0 < N y ∧ ((T y - c y • 1) ^ N y) f = 0) →
    (∀ p y h, lower p h → lower p (T y h) ∧ ct p (T y h) = act p (a p y) (ct p h)) →
    ∃ p, ct p f ≠ 0 ∧ lower p f ∧
      ∃ χ : R p →ₐ[ℂ] ℂ, (∀ b, act p b (ct p f) = 0 → χ b = 0) ∧ (∀ y, χ (a p y) = c y) ∧
      ∀ (l n₀ : ℕ) (d : Fin l → ℕ) (σ : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) k)
        (σ₀ : H →* Matrix (Fin (2*n₀+1)) (Fin (2*n₀+1)) k) (S : Set Y),
        let J := (Σ i : Fin l, Fin (d i) ⊕ Fin (d i)) ⊕ Fin (2*n₀+1)
        let levi := fun g : H => Matrix.fromBlocks
          (Matrix.blockDiagonal' (fun i : Fin l => Matrix.fromBlocks (σ i g) 0 0 (σ i g⁻¹).transpose))
          0 0 (σ₀ g)
        (∀ i, 0 < d i) → (∑ i, d i) + n₀ = n+1 →
        (∀ i, Continuous (σ i) ∧ ss (σ i)) → Continuous σ₀ → ss σ₀ →
        Dense {x : H | ∃ y ∈ S, ∃ g : H, x = g * F y * g⁻¹} →
        (∀ y ∈ S, χ (a p y) = ι ((σ₀ (F y)).trace +
          ∑ i, ((σ i (F y)).trace + (σ i ((F y)⁻¹)).trace))) →
        (∃ (D : Matrix J (I ⊕ Fin 2) k) (E : Matrix (I ⊕ Fin 2) J k),
          D * E = 1 ∧ E * D = 1 ∧ ∀ g, levi g * D = D * plus g) ∧
        ((l = 0 → ∀ x y : Fin (2*n₀+1) → k, x ≠ 0 →
            (∀ g, (σ₀ g).mulVec x = x) → (∀ g, (σ₀ g).mulVec y = y) → ∃ t : k, y = t • x) →
          l = 1 ∧ (∀ i, d i = 1 ∧ ∀ g, σ i g = 1) ∧ n₀ = n ∧
          ∃ (U : Matrix I (Fin (2*n₀+1)) k) (V : Matrix (Fin (2*n₀+1)) I k),
            U * V = 1 ∧ V * U = 1 ∧ ∀ g, δ g * U = U * σ₀ g)) := by
  classical
  intro k H X Y P Z _ _ _ _ _ _ _ _ _ _ _ ι n I ss B δ F f T N ct R _ _ _ a act c lower plus
  intro hn hB hb hδ hsδ hp hfix hf hex hN hct
  obtain ⟨p,hp',hl,χ,hχ,hc⟩ := MF.select c f T N ct R a act hex hN hct
  refine ⟨p,hp',hl,χ,hχ,hc,?_⟩
  intro l n₀ d σ σ₀ S J levi hd hsum hs hσ₀ hs₀ hdense he
  have ht := MF.allTraces δ F S σ σ₀ hδ (fun i => (hs i).1) hσ₀ hdense
    (fun y hy => ι.injective ((hc y).symm.trans (he y hy)))
  obtain ⟨D,E,hde,hed,hi⟩ := MF.blocks n δ l n₀ d σ σ₀ hsδ (fun i => (hs i).2) hs₀ ht
  refine ⟨⟨D,E,hde,hed,hi⟩,?_⟩
  intro h
  have hne := MF.noEmpty n δ l n₀ d σ σ₀ D E hde hed hi h
  have hv := MF.adj n B δ hB hb hp hf
  obtain ⟨hbound,htriv⟩ := MF.limit n δ l n₀ d σ σ₀ D E hde hed hi
    (MF.pull δ levi D hi (MF.noAlternating B δ hB hb hp hv) (MF.noMixed B δ hB hp hfix))
  have hle : l ≤ ∑ i, d i := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => (1 : ℕ))
      (g := d) (fun i _ => hd i))
  have hone : l = 1 := by omega
  have hdim (i : Fin l) : d i = 1 := by
    have hle' := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    have hi' := hd i
    omega
  refine ⟨hone,fun i => ⟨hdim i,htriv i⟩,by omega,?_⟩
  apply MF.equivMat σ₀ δ hs₀ hsδ
  intro g
  have h2 : (∑ i, ((σ i g).trace + (σ i g⁻¹).trace)) = 2 := by
    simp [htriv,Matrix.trace_one,hdim,hone,one_add_one_eq_two]
  have h' := ht g
  rw [h2] at h'
  exact (add_right_cancel h').symm
