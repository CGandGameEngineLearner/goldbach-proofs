import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09EdgesFeeAlgebra :
    (∀ {ι κ : Type} {M : Type} [AddCommMonoid M] [StarAddMonoid M] (E F G : Conjectures.Bsd.LowerWaveFV1.Edges ι M) (f : κ → ι) (g : ι → ι) (H : Conjectures.Bsd.LowerWaveFV1.Edges κ M) (p : ι → M) (x y : ι) (m : M), (E = F ↔ ∀ i j, E i j = F i j) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.addEdge E F = Conjectures.Bsd.LowerWaveFV1.Edges.addEdge F E ∧ Conjectures.Bsd.LowerWaveFV1.Edges.addEdge (Conjectures.Bsd.LowerWaveFV1.Edges.addEdge E F) G = Conjectures.Bsd.LowerWaveFV1.Edges.addEdge E (Conjectures.Bsd.LowerWaveFV1.Edges.addEdge F G) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.addEdge E Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge = E ∧ Conjectures.Bsd.LowerWaveFV1.Edges.addEdge Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge E = E ∧ (∀ i j, Conjectures.Bsd.LowerWaveFV1.Edges.addEdge E F i j = E i j + F i j) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.submatrix E id = E ∧ Conjectures.Bsd.LowerWaveFV1.Edges.submatrix (Conjectures.Bsd.LowerWaveFV1.Edges.submatrix E g) f = Conjectures.Bsd.LowerWaveFV1.Edges.submatrix E (g ∘ f) ∧ (∀ i j, Conjectures.Bsd.LowerWaveFV1.Edges.block E H (Sum.inl i) (Sum.inl j) = E i j) ∧ (∀ i j, Conjectures.Bsd.LowerWaveFV1.Edges.block E H (Sum.inr i) (Sum.inr j) = H i j) ∧ (∀ i j, Conjectures.Bsd.LowerWaveFV1.Edges.block E H (Sum.inl i) (Sum.inr j) = 0) ∧ (∀ i j, Conjectures.Bsd.LowerWaveFV1.Edges.block E H (Sum.inr i) (Sum.inl j) = 0) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.submatrix (Conjectures.Bsd.LowerWaveFV1.Edges.block E H) Sum.inl = E ∧ Conjectures.Bsd.LowerWaveFV1.Edges.submatrix (Conjectures.Bsd.LowerWaveFV1.Edges.block E H) Sum.inr = H ∧ (x ≠ y → Conjectures.Bsd.LowerWaveFV1.Edges.single x y m x y = m ∧ Conjectures.Bsd.LowerWaveFV1.Edges.single x y m y x = star m ∧ ∀ i j, ¬ (i = x ∧ j = y) → ¬ (i = y ∧ j = x) → Conjectures.Bsd.LowerWaveFV1.Edges.single x y m i j = 0) ∧ (x = y → Conjectures.Bsd.LowerWaveFV1.Edges.single x y m = Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge) ∧ (∀ i j, Conjectures.Bsd.LowerWaveFV1.Edges.aug E p (Sum.inl i) (Sum.inl j) = E i j) ∧ (∀ i, Conjectures.Bsd.LowerWaveFV1.Edges.aug E p (Sum.inl i) (Sum.inr ()) = p i) ∧ (∀ j, Conjectures.Bsd.LowerWaveFV1.Edges.aug E p (Sum.inr ()) (Sum.inl j) = star (p j)) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.aug E p (Sum.inr ()) (Sum.inr ()) = 0 ∧ (∀ P : M → Prop, (∀ a b, P a → P b → P (a + b)) → Conjectures.Bsd.LowerWaveFV1.Edges.All P E → Conjectures.Bsd.LowerWaveFV1.Edges.All P F → Conjectures.Bsd.LowerWaveFV1.Edges.All P (Conjectures.Bsd.LowerWaveFV1.Edges.addEdge E F)) ∧ (∀ P : M → Prop, P 0 → Conjectures.Bsd.LowerWaveFV1.Edges.All P (Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.Edges ι M)) ∧ (∀ P : M → Prop, Conjectures.Bsd.LowerWaveFV1.Edges.All P E → Conjectures.Bsd.LowerWaveFV1.Edges.All P (Conjectures.Bsd.LowerWaveFV1.Edges.submatrix E f)) ∧ (∀ P : M → Prop, Conjectures.Bsd.LowerWaveFV1.Edges.All P E → Conjectures.Bsd.LowerWaveFV1.Edges.All P H → P 0 → Conjectures.Bsd.LowerWaveFV1.Edges.All P (Conjectures.Bsd.LowerWaveFV1.Edges.block E H)) ∧ (∀ P : M → Prop, Conjectures.Bsd.LowerWaveFV1.Edges.All P E → (∀ i, P (p i)) → (∀ a, P a → P (star a)) → P 0 → Conjectures.Bsd.LowerWaveFV1.Edges.All P (Conjectures.Bsd.LowerWaveFV1.Edges.aug E p)) ∧ ∀ [Fintype ι] [Fintype κ] (B C : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (D : Conjectures.Bsd.LowerWaveFV1.Edges κ Conjectures.Bsd.LowerWaveFV1.Packet) (q : ι → Conjectures.Bsd.LowerWaveFV1.Packet) (r : ι → ℝ) (i : ι), Conjectures.Bsd.LowerWaveFV1.Edges.fee Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge i = 0 ∧ Conjectures.Bsd.LowerWaveFV1.Edges.fee (Conjectures.Bsd.LowerWaveFV1.Edges.addEdge B C) i = Conjectures.Bsd.LowerWaveFV1.Edges.fee B i + Conjectures.Bsd.LowerWaveFV1.Edges.fee C i ∧ Conjectures.Bsd.LowerWaveFV1.Edges.fee (Conjectures.Bsd.LowerWaveFV1.Edges.rescale B r) i = Real.exp (r i) * Conjectures.Bsd.LowerWaveFV1.Edges.fee B i ∧ Conjectures.Bsd.LowerWaveFV1.Edges.fee (Conjectures.Bsd.LowerWaveFV1.Edges.aug B q) (Sum.inr ()) = ∑ j, (Conjectures.Bsd.LowerWaveFV1.Packet.mass (q j)) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.fee (Conjectures.Bsd.LowerWaveFV1.Edges.block B D) (Sum.inl i) = Conjectures.Bsd.LowerWaveFV1.Edges.fee B i ∧ 0 ≤ Conjectures.Bsd.LowerWaveFV1.Edges.fee B i ∧ Conjectures.Bsd.LowerWaveFV1.Edges.fee B i = ∑ j, (Conjectures.Bsd.LowerWaveFV1.Packet.mass (B j i))) := by
  classical
  intro ι κ M _ _ E F G f g H p x y m
  have hext : ∀ {α : Type} {X Y : Edges α M},
      (∀ i j, X i j = Y i j) → X = Y := by
    intro α X Y h
    obtain ⟨x, hx1, hx2⟩ := X
    obtain ⟨y, hy1, hy2⟩ := Y
    simp only [Edges.mk.injEq]
    funext i j
    exact h i j
  have hmass_add : ∀ a b : Packet, (a + b).mass = a.mass + b.mass := by
    intro a b
    simp [Packet.mass, Packet.fold, Multiset.map_add, Multiset.sum_add]
  have hmass_zero : (0 : Packet).mass = 0 := by
    simp [Packet.mass, Packet.fold]
  have hmass_nonneg : ∀ a : Packet, 0 ≤ a.mass := by
    intro a
    induction a using Multiset.induction with
    | empty => simp [Packet.mass, Packet.fold]
    | cons w s ih =>
      have hw : 0 ≤ w.mass := by
        have hb : 0 ≤ w.b :=
          (by positivity : (0 : ℝ) ≤ 8 * ‖w.q‖).trans w.amp
        have hL : 0 < w.L := by unfold Wave.L; linarith [w.len]
        unfold Wave.mass
        apply div_nonneg _ hL.le
        apply mul_nonneg _ hb
        have hle : Real.exp (-w.right / 2) ≤ Real.exp (-w.left / 2) := by
          apply Real.exp_le_exp.mpr
          linarith [w.len]
        linarith
      rw [show (w ::ₘ s : Packet) = {w} + s from by simp]
      rw [hmass_add]
      have hsing : ({w} : Packet).mass = w.mass := by
        simp [Packet.mass, Packet.fold]
      rw [hsing]
      linarith
  have hmass_biscale : ∀ (u v : ℝ) (a : Packet),
      Packet.mass (Packet.biscale u v a) = Real.exp v * Packet.mass a := by
    intro u v a
    induction a using Multiset.induction with
    | empty => simp [Packet.biscale, Packet.mass, Packet.fold]
    | cons w s ih =>
      have hw : (w.biscale u v).mass = Real.exp v * w.mass := by
        simp only [Wave.biscale, Wave.mass, Wave.L]
        rw [show w.right + (u - v) - (w.left + (u - v)) = w.right - w.left
            by ring,
          show -(w.left + (u - v)) / 2 = -w.left / 2 + (v - u) / 2 by ring,
          show -(w.right + (u - v)) / 2 = -w.right / 2 + (v - u) / 2 by ring,
          Real.exp_add, Real.exp_add]
        have hexp : Real.exp ((v - u) / 2) * Real.exp ((u + v) / 2)
            = Real.exp v := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc 2 * (Real.exp (-w.left / 2) * Real.exp ((v - u) / 2)
              - Real.exp (-w.right / 2) * Real.exp ((v - u) / 2))
              * (Real.exp ((u + v) / 2) * w.b) / (w.right - w.left)
            = (Real.exp ((v - u) / 2) * Real.exp ((u + v) / 2))
              * (2 * (Real.exp (-w.left / 2) - Real.exp (-w.right / 2))
                * w.b / (w.right - w.left)) := by ring
          _ = Real.exp v * (2 * (Real.exp (-w.left / 2)
              - Real.exp (-w.right / 2)) * w.b / (w.right - w.left)) := by
              rw [hexp]
      rw [show Packet.biscale u v (w ::ₘ s)
          = {w.biscale u v} + Packet.biscale u v s from by
        simp [Packet.biscale, Packet.fold]]
      rw [hmass_add, ih]
      have hsing : ({w.biscale u v} : Packet).mass = (w.biscale u v).mass := by
        simp [Packet.mass, Packet.fold]
      have hsing2 : ({w} : Packet).mass = w.mass := by
        simp [Packet.mass, Packet.fold]
      rw [hsing, hw]
      have hcons : Packet.mass (w ::ₘ s) = w.mass + Packet.mass s := by
        rw [show (w ::ₘ s : Packet) = {w} + s from by simp, hmass_add, hsing2]
      rw [hcons]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h i j
      rw [h]
    · intro h
      exact hext h
  · apply hext
    intro i j
    show E i j + F i j = F i j + E i j
    abel
  · apply hext
    intro i j
    show E i j + F i j + G i j = E i j + (F i j + G i j)
    exact add_assoc _ _ _
  · apply hext
    intro i j
    show E i j + 0 = E i j
    simp
  · apply hext
    intro i j
    show 0 + E i j = E i j
    simp
  · intro i j
    rfl
  · apply hext
    intro i j
    rfl
  · apply hext
    intro i j
    rfl
  · intro i j
    rfl
  · intro i j
    rfl
  · intro i j
    rfl
  · intro i j
    rfl
  · apply hext
    intro i j
    rfl
  · apply hext
    intro i j
    rfl
  · intro hxy
    refine ⟨?_, ?_, ?_⟩
    · simp [Edges.single, hxy]
    · simp [Edges.single, hxy, Ne.symm hxy]
    · intro i j h1 h2
      simp only [Edges.single]
      rw [ite_eq_right, ite_eq_right]
      · rintro ⟨h3, h4, -⟩
        exact h2 ⟨h3, h4⟩
      · rintro ⟨h3, h4, -⟩
        exact h1 ⟨h3, h4⟩
  · intro hxy
    apply hext
    intro i j
    show Edges.single x y m i j = 0
    simp [Edges.single, hxy]
  · intro i j
    rfl
  · intro i
    rfl
  · intro j
    rfl
  · rfl
  · intro P hadd hE hF i j
    show P (E i j + F i j)
    exact hadd _ _ (hE i j) (hF i j)
  · intro P h0 i j
    show P 0
    exact h0
  · intro P hE i j
    show P (E (f i) (f j))
    exact hE _ _
  · intro P hE hH h0 a b
    match a, b with
    | Sum.inl i, Sum.inl j => exact hE i j
    | Sum.inr i, Sum.inr j => exact hH i j
    | Sum.inl _, Sum.inr _ => exact h0
    | Sum.inr _, Sum.inl _ => exact h0
  · intro P hE hp hstar h0 a b
    match a, b with
    | Sum.inl i, Sum.inl j => exact hE i j
    | Sum.inl i, Sum.inr () => exact hp i
    | Sum.inr (), Sum.inl j => exact hstar _ (hp j)
    | Sum.inr (), Sum.inr () => exact h0
  · intro _ _ B C D q r i
    have hfee : ∀ (X : Edges ι Packet) (k : ι),
        Edges.fee X k = ∑ j, (X j k).mass := by
      intro X k
      unfold Edges.fee
      exact finsum_eq_sum_of_fintype _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfee B i⟩
    · rw [hfee]
      simp [Edges.zeroEdge, Packet.mass, Packet.fold]
    · rw [hfee, hfee, hfee, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      show (B j i + C j i).mass = (B j i).mass + (C j i).mass
      exact hmass_add _ _
    · rw [hfee, hfee, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      show (Packet.biscale (r j) (r i) (B j i)).mass
          = Real.exp (r i) * (B j i).mass
      exact hmass_biscale _ _ _
    · unfold Edges.fee
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
      have h1 : ∀ a : ι, (Edges.aug B q) (Sum.inl a) (Sum.inr ()) = q a :=
        fun a => rfl
      have h2 : ∀ a : Unit,
          (Edges.aug B q) (Sum.inr a) (Sum.inr ()) = 0 := fun a => rfl
      simp only [h1, h2, hmass_zero, Finset.sum_const_zero]
      simp
    · rw [hfee B i]
      unfold Edges.fee
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
      show (∑ a, (B a i).mass) + (∑ a : κ, (0 : Packet).mass)
          = ∑ j, (B j i).mass
      simp [hmass_zero]
    · rw [hfee]
      apply Finset.sum_nonneg
      intro j _
      exact hmass_nonneg _
