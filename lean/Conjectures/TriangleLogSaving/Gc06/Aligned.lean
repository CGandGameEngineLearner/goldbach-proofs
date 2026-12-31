import Conjectures.TriangleLogSaving.Gc06.Rich
import Conjectures.TriangleLogSaving.Gc06.Prime
import Conjectures.TriangleLogSaving.Gc06.Align

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset Filter Real
open scoped Classical

private theorem cBounds {m : ℕ} (hm : 0 < m) (i : Fin m) :
    1/2 ≤ cellL m i ∧ cellL m i < cellR m i ∧ cellR m i ≤ 51/100 := by
  have hp : 0 < (100:ℝ)*m := by positivity
  unfold cellL cellR
  refine ⟨le_add_of_nonneg_right (by positivity),
    (add_lt_add_right (div_lt_div_of_pos_right (by linarith) hp) _), ?_⟩
  have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  linarith

theorem aligned (k : ℕ) (hk : 3 ≤ k) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ β ≤ 1 ∧ ∀ m : ℕ, 0 < m →
    ∃ θ : ℝ, 0 < θ ∧ ∀ w : ℕ, 5 ≤ w →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, N.Prime →
        c * log N ≤ selbergG (gtW w) (gtR k N) ∧ selbergG (gtW w) (gtR k N) ≤ C * log N) ∧
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ G : ℕ → ZMod N → ℝ, (∀ b x, 0 ≤ G b x ∧ G b x ≤ 1) →
      (∀ b, CutSmall (k-1) N (fun x => pw k w N b x - G b x) θ) →
    ∃ (t : ZMod N) (S : Finset (ZMod N)), α*N ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, 50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N ∧
      50*N ≤ 100*(x+t).val ∧ 100*(x+t).val ≤ 51*N ∧
      |((x+t).val:ℝ)-x.val| ≤ (N:ℝ)/m ∧ β ≤ G 1 x ∧ β ≤ G (gtW w - 1) (x+t) := by
  obtain ⟨δ, hd, hd1, hp⟩ := pntBox k hk
  obtain ⟨α, ha, hal⟩ := align δ hd
  refine ⟨α, δ/16, ha, by positivity, by linarith, ?_⟩
  intro m hm
  obtain ⟨n, hAlign⟩ := hal m hm
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩, mem_univ _⟩
  choose ε he hmod using fun i : Fin m =>
    modelRich hd hd1 _ _ (cBounds hm i).1 (cBounds hm i).2.1 (cBounds hm i).2.2
  choose nM hM using hmod
  obtain ⟨j, _, hj⟩ := exists_min_image univ ε ne
  refine ⟨ε j, he j, ?_⟩
  intro w hw
  have hw0 : 0 < gtW w := TZPS.primorial_pos w
  have hw2 : 2 ≤ gtW w := Nat.le_of_dvd hw0 ((TZPS.prime_dvd_primorial_iff
    (show Nat.Prime 2 by decide)).mpr (by omega))
  have h1 := hp w hw 1 (by omega) (by simp)
  have h2 := hp w hw (gtW w - 1) (by omega)
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ gtW w)).mpr (by simp))
  refine ⟨h1.1, ?_⟩
  have middle (i : Fin m) :
      1/2 ≤ (3*cellL m i+cellR m i)/4 ∧
      (3*cellL m i+cellR m i)/4 < (cellL m i+3*cellR m i)/4 ∧
      (cellL m i+3*cellR m i)/4 ≤ 51/100 := by
    obtain ⟨h,h',h''⟩ := cBounds hm i
    constructor <;> [linarith; constructor <;> linarith]
  choose n₁ hn₁ using fun i : Fin m =>
    h1.2 _ _ (middle i).1 (middle i).2.1 (middle i).2.2
  choose n₂ hn₂ using fun i : Fin m =>
    h2.2 _ _ (middle i).1 (middle i).2.1 (middle i).2.2
  let th (i : Fin m) := max (nM i) (max (n₁ i) (n₂ i))
  obtain ⟨l, _, hl⟩ := exists_max_image univ th ne
  refine ⟨max n (th l), ?_⟩
  intro N inst hN hlarge G hG hc
  apply hAlign N (le_trans (le_max_left _ _) hlarge) (G 1) (G (gtW w - 1))
  intro i hi h hh
  let d : Fin m := ⟨i,hi⟩
  have hnd := (hl d (mem_univ _)).trans ((le_max_right _ _).trans hlarge)
  unfold th at hnd
  simp only [max_le_iff] at hnd
  have cut (b : ℕ) : CutSmall (k-1) N (fun x => pw k w N b x - G b x) (ε d) :=
    fun u hu => (hc b u hu).trans (hj d (mem_univ _))
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact hM d N hnd.1 (k-1) (by omega) _ _ (fun x => (pwDom k w N 1 x).1)
      (hG 1) (hn₁ d N hN hnd.2.1) (cut 1)
  · exact hM d N hnd.1 (k-1) (by omega) _ _ (fun x => (pwDom k w N (gtW w - 1) x).1)
      (hG _) (hn₂ d N hN hnd.2.2) (cut _)

end TileC
