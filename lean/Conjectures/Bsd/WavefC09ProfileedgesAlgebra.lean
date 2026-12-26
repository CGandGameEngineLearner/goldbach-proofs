import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09ProfileedgesAlgebra :
    (∀ {ι κ : Type} {G : Conjectures.Bsd.SeedC07.QGroup} (E F H : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) (K : Conjectures.Bsd.LowerWaveFV1.ProfileEdges κ G) (f : κ → ι) (g : ι → ι) (p : ι → Conjectures.Bsd.SeedC08.Profile G) (i : ι), (E = F ↔ ∀ a b, E a b = F a b) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E F = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge F E ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E F) H = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge F H) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge = E ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge E = E ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E F a b = E a b + F a b) ∧ (∀ a, E a a = 0) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix E id = E ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix E g) f = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix E (g ∘ f) ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K (Sum.inl a) (Sum.inl b) = E a b) ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K (Sum.inr a) (Sum.inr b) = K a b) ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K (Sum.inr a) (Sum.inl b) = 0) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K) Sum.inl = E ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K) Sum.inr = K ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p (Sum.inl a) (Sum.inl b) = E a b) ∧ (∀ a, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p (Sum.inl a) (Sum.inr ()) = p a) ∧ (∀ b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p (Sum.inr ()) (Sum.inl b) = p b) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p (Sum.inr ()) (Sum.inr ()) = 0 ∧ (∀ a b : {x // x ≠ i}, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase E i a b = E a.1 b.1) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase E i = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix E Subtype.val ∧ (∀ P : Conjectures.Bsd.SeedC08.Profile G → Prop, (∀ a b, P a → P b → P (a + b)) → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P F → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge E F)) ∧ (∀ P : Conjectures.Bsd.SeedC08.Profile G → Prop, P 0 → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G)) ∧ (∀ P : Conjectures.Bsd.SeedC08.Profile G → Prop, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix E f)) ∧ (∀ P : Conjectures.Bsd.SeedC08.Profile G → Prop, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P K → P 0 → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K)) ∧ (∀ P : Conjectures.Bsd.SeedC08.Profile G → Prop, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P E → (∀ a, P (p a)) → P 0 → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p)) ∧ (∀ P : Conjectures.Bsd.SeedC08.Profile G → Prop, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.All P (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase E i)) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) ∧ (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.submatrix E f)) ∧ (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc K → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.block E K)) ∧ (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc E → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.erase E i)) ∧ (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc E → (∀ a, (Conjectures.Bsd.SeedC08.Profile.Lsc (p a))) → Conjectures.Bsd.LowerWaveFV1.ProfileEdges.Lsc (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.aug E p)) ∧ ∀ [Fintype ι] (B C : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet), Conjectures.Bsd.LowerWaveFV1.ProfileEdges.cost (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G) i = 0 ∧ (∀ a b, Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets B G a b = Conjectures.Bsd.LowerWaveFV1.Packet.profile G (B a b)) ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets (Conjectures.Bsd.LowerWaveFV1.Edges.zeroEdge : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) G = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge ∧ Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets (Conjectures.Bsd.LowerWaveFV1.Edges.addEdge B C) G = Conjectures.Bsd.LowerWaveFV1.ProfileEdges.addEdge (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets B G) (Conjectures.Bsd.LowerWaveFV1.ProfileEdges.ofPackets C G) ∧ (∀ a b : {x // x ≠ i}, Conjectures.Bsd.LowerWaveFV1.Edges.erase B i a b = B a.1 b.1) ∧ Conjectures.Bsd.LowerWaveFV1.Edges.erase B i = Conjectures.Bsd.LowerWaveFV1.Edges.submatrix B Subtype.val ∧ Conjectures.Bsd.LowerWaveFV1.Packet.profile G 0 = 0 ∧ ∀ u v : Conjectures.Bsd.LowerWaveFV1.Packet, Conjectures.Bsd.LowerWaveFV1.Packet.profile G (u + v) = Conjectures.Bsd.LowerWaveFV1.Packet.profile G u + Conjectures.Bsd.LowerWaveFV1.Packet.profile G v) := by
  classical
  intro ι κ G E F H K f g p i
  have hext : ∀ {α : Type} {X Y : ProfileEdges α G},
      (∀ a b, X a b = Y a b) → X = Y := by
    intro α X Y h
    obtain ⟨x, hx⟩ := X
    obtain ⟨y, hy⟩ := Y
    simp only [ProfileEdges.mk.injEq]
    funext a b
    exact h a b
  have hprof_add : ∀ u v : Packet,
      Packet.profile G (u + v) = Packet.profile G u + Packet.profile G v := by
    intro u v
    simp [Packet.profile, Packet.fold, Multiset.map_add, Multiset.sum_add]
  have hprof_zero : Packet.profile G (0 : Packet) = 0 := by
    simp [Packet.profile, Packet.fold]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h a b
      rw [h]
    · intro h
      exact hext h
  · apply hext
    intro a b
    show E a b + F a b = F a b + E a b
    abel
  · apply hext
    intro a b
    show E a b + F a b + H a b = E a b + (F a b + H a b)
    exact add_assoc _ _ _
  · apply hext
    intro a b
    show E a b + 0 = E a b
    simp
  · apply hext
    intro a b
    show 0 + E a b = E a b
    simp
  · intro a b
    rfl
  · intro a
    exact E.diag a
  · apply hext
    intro a b
    rfl
  · apply hext
    intro a b
    rfl
  · intro a b
    rfl
  · intro a b
    rfl
  · intro a b
    rfl
  · intro a b
    rfl
  · apply hext
    intro a b
    rfl
  · apply hext
    intro a b
    rfl
  · intro a b
    rfl
  · intro a
    rfl
  · intro b
    rfl
  · rfl
  · intro a b
    rfl
  · apply hext
    intro a b
    rfl
  · intro P hadd hE hF a b
    exact hadd _ _ (hE a b) (hF a b)
  · intro P h0 a b
    exact h0
  · intro P hE a b
    exact hE (f a) (f b)
  · intro P hE hK h0 a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hE a b
      | inr b => exact h0
    | inr a =>
      cases b with
      | inl b => exact h0
      | inr b => exact hK a b
  · intro P hE hp h0 a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hE a b
      | inr b => cases b; exact hp a
    | inr a =>
      cases a
      cases b with
      | inl b => exact hp b
      | inr b => cases b; exact h0
  · intro P hE a b
    exact hE a.1 b.1
  · intro a b
    exact lowerSemicontinuous_const
  · intro hE a b
    exact hE (f a) (f b)
  · intro hE hK a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hE a b
      | inr b => exact lowerSemicontinuous_const
    | inr a =>
      cases b with
      | inl b => exact lowerSemicontinuous_const
      | inr b => exact hK a b
  · intro hE a b
    exact hE a.1 b.1
  · intro hE hp a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hE a b
      | inr b => cases b; exact hp a
    | inr a =>
      cases a
      cases b with
      | inl b => exact hp b
      | inr b => cases b; exact lowerSemicontinuous_const
  · intro _ B C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hprof_zero, hprof_add⟩
    · show (∑ᶠ j : ι, ((ProfileEdges.zeroEdge : ProfileEdges ι G).toFun j i).mass) = 0
      have hm0 : ∀ j : ι,
          ((ProfileEdges.zeroEdge : ProfileEdges ι G).toFun j i).mass = 0 := by
        intro j
        show (0 : Conjectures.Bsd.SeedC08.Profile G).mass = 0
        unfold Conjectures.Bsd.SeedC08.Profile.mass
        simp
      simp only [hm0, finsum_zero]
    · intro a b
      rfl
    · apply hext
      intro a b
      show Packet.profile G ((Edges.zeroEdge : Edges ι Packet) a b) = 0
      rw [show (Edges.zeroEdge : Edges ι Packet) a b = 0 from rfl]
      exact hprof_zero
    · apply hext
      intro a b
      show Packet.profile G (Edges.addEdge B C a b)
          = Packet.profile G (B a b) + Packet.profile G (C a b)
      rw [show Edges.addEdge B C a b = B a b + C a b from rfl]
      exact hprof_add _ _
    · intro a b
      rfl
    · obtain ⟨x, hx1, hx2⟩ := B
      apply Eq.mp (Edges.mk.injEq _ _ _ _ _ _).symm
      funext a b
      rfl
