import Conjectures.TriangleLogSaving.Oz02.Graph

namespace OZFinite
open Finset

def inBig (G : List ℕ) : Bool :=
  big.any fun F => G.all fun x => F.contains x

def growTest : ℕ → List ℕ → ℕ → Bool
  | 0, G, m => inBig G && (m == 0)
  | n+1, G, m => inBig G &&
      ouWalk (fun x => growTest n (x::G) (m &&& ouGN x)) 187 m

def extendTriple (i j k : ℕ) : Bool :=
  let m := ouGN i &&& ouGN j &&& ouGN k
  ouWalk (fun x => growTest 1 [x,i,j,k] (m &&& ouGN x)) 187 m

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem extendOK : allTriples extendTriple = true := by decide +kernel

private theorem contained (G : List ℕ) (h : inBig G = true) :
    ∃ F ∈ big, ∀ x ∈ G, x ∈ F := by
  simpa only [inBig, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] using h

private theorem extendSound (A : ℕ → Prop)
    (adj : ∀ i j : ℕ, i < 187 → j < 187 → i ≠ j → A i → A j → ouEdge i j)
    (n : ℕ) (G : List ℕ) (m : ℕ) (ht : growTest n G m = true)
    (hg : ∀ i < 187, A i → i ∉ G → m.testBit i = true) :
    ∃ F ∈ big, ∀ i < 187, A i → i ∈ F := by
  induction n generalizing G m with
  | zero =>
    simp only [growTest, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨F,hF,hsub⟩ := contained G ht.1
    refine ⟨F,hF,fun i hi ai => hsub i ?_⟩
    by_contra hn
    have hh := hg i hi ai hn
    simp [ht.2] at hh
  | succ n ih =>
    rw [growTest, Bool.and_eq_true] at ht
    by_cases h : ∃ x < 187, A x ∧ x ∉ G
    · obtain ⟨x,hx,ax,hn⟩ := h
      apply ih (x::G) (m &&& ouGN x) (ouWalk_sound _ _ _ ht.2 x (hg x hx ax hn))
      intro i hi ai hn'
      simp only [List.mem_cons, not_or] at hn'
      have he := adj x i hx hi (Ne.symm hn'.1) ax ai
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hg i hi ai hn'.2, he⟩
    · obtain ⟨F,hF,hsub⟩ := contained G ht.1
      refine ⟨F,hF,fun i hi ai => hsub i ?_⟩
      exact Classical.byContradiction fun hn => h ⟨i,hi,ai,hn⟩

theorem ouCover (f : ℕ → ℕ → ℕ → Bool) (hf : allTriples f = true)
    (m : ℕ → ℝ) (hm : ∀ x ∈ range 171, 0 < m x) :
    (∃ a b c : ℕ, a < b ∧ b < c ∧ c < 187 ∧ f a b c = true ∧
      ∀ i < 187, ouLin (ouRow i) m = 0 → i = a ∨ i = b ∨ i = c) ∨
    (∃ F ∈ big, ∀ i < 187, ouLin (ouRow i) m = 0 → i ∈ F) := by
  let A := fun i => ouLin (ouRow i) m = 0
  have adj : ∀ i j : ℕ, i < 187 → j < 187 → i ≠ j → A i → A j → ouEdge i j := by
    intro i j hi hj hne ai aj
    rcases lt_or_gt_of_ne hne with h|h
    · exact ouBalEdge m hm h hj ai aj
    · exact ouFlip hj hi (ouBalEdge m hm h hi aj ai)
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,hgrow⟩ := ouGrow A adj
  obtain ⟨i,j,k,hij,hjk,hk,ij,ik,jk,heq,hs⟩ := ouSorted a b c ha hb hc ab ac bc
  let msk := ouGN i &&& ouGN j &&& ouGN k
  have hg (x : ℕ) (hx : x < 187) (ax : A x) (hn : ¬(x = i ∨ x = j ∨ x = k)) :
      msk.testBit x = true := by
    rw [heq x] at hn
    obtain ⟨ax',bx,cx⟩ := hgrow x hx ax (fun h => hn (.inl h))
      (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr h)))
    obtain ⟨ix,jx,kx⟩ := hs x ax' bx cx
    unfold ouEdge at ix jx kx
    simp [msk,ix,jx,kx]
  by_cases h : ∃ x < 187, A x ∧ ¬(x = i ∨ x = j ∨ x = k)
  · right
    obtain ⟨x,hx,ax,hn⟩ := h
    have ht := ouTriples_sound _ extendOK i j k hij hjk hk ij ik jk
    unfold extendTriple at ht
    apply extendSound A adj 1 [x,i,j,k] (msk &&& ouGN x)
      (ouWalk_sound _ _ _ ht x (hg x hx ax hn))
    intro y hy ay hn'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    have he := adj x y hx hy (Ne.symm hn'.1) ax ay
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hg y hy ay (by omega), he⟩
  · left
    refine ⟨i,j,k,hij,hjk,hk,ouTriples_sound f hf i j k hij hjk hk ij ik jk,?_⟩
    intro x hx ax
    by_contra hn
    exact h ⟨x,hx,ax,hn⟩

end OZFinite
