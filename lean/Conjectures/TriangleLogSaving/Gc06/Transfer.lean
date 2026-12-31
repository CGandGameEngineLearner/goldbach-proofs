import Conjectures.TriangleLogSaving.Gc06.Factors
import Conjectures.TriangleLogSaving.Gc06.FogCut
import Conjectures.TriangleLogSaving.Gc06.Profuse
import Conjectures.TriangleLogSaving.Gc06.Mass

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao
-- Adapting our previous GQ03 proof and the verified GreenTao relative counting argument.
private theorem fogAmount (k w N b : ℕ) [NeZero N] :
    (∑ x : ZMod N, fog k w N b x) =
    selbergG (fogV k w N) (gtR k N) *
      (((range N).filter fun x : ℕ => passP (gtW w) (cutY N) b x).card:ℝ) := by
  unfold fog
  rw [← sum_filter,sum_const, nsmul_eq_mul,mul_comm]
  congr 2
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact ZMod.val_injective _ h
  intro x hx
  obtain ⟨hl,h⟩ := mem_filter.mp hx
  have hv := ZMod.val_natCast_of_lt (mem_range.mp hl)
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [hv]; exact h⟩,hv⟩

theorem transfer (k : ℕ) (hk : 3 ≤ k) (R : Ridge k) (γ θ : ℝ) (hg : 0 < γ) (ht : 0 < θ) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
    ∀ F : ℕ → ZMod N → ℝ, (∀ b x, 0 ≤ F b x ∧ F b x ≤ gtNu k w N b x) →
    ∃ G : ℕ → ZMod N → ℝ, (∀ b x, 0 ≤ G b x ∧ G b x ≤ 1) ∧
      (∀ b, CutSmall (k-1) N (fun x => F b x - G b x) θ) ∧
      ∀ (b : Fin k → Bool × ℕ) (A : Finset (Fin k)) (u : Fin k → (Fin k → ZMod N) → ℝ),
      (∀ j, IndepOf j (u j)) → (∀ j x, 0 ≤ u j x ∧ u j x ≤ 1) →
      |(∑ x, factors R A (fun j => keyed F (fog k w N) (b j)) u x) / (N:ℝ)^k -
        (∑ x, factors R A (fun j => keyed G (fun _ _ => 1) (b j)) u x) / (N:ℝ)^k| ≤ γ := by
  obtain ⟨ε, η, M, he, hη, count⟩ := relative_counting k hk γ hg
  obtain ⟨ρ, hr, model⟩ := dense_model (k-1) (by omega) (min θ ε) (lt_min ht he)
  let μ := min ρ (ε/3)
  have hm : 0 < μ := lt_min hr (by positivity)
  obtain ⟨δ, hd, small⟩ := hlf_cut_small k (by omega) μ hm
  obtain ⟨w₀, hw₀⟩ := ridgeLF k hk R (min η δ) (lt_min hη hd)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (massPass k hk μ hm)
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨L, hL⟩ := hw₀ w hw
  refine ⟨L + M + k + 1 + J, ?_⟩
  intro N _ hp hn F hF
  let : Fact N.Prime := ⟨hp⟩
  have hkn : k < N := by omega
  have lf := hL N hp (by omega)
  have cut (V b : ℕ) (hv : gtW w ∣ V) :
      CutSmall (k-1) N (fun x => mixNu k w N V b x - 1) μ := by
    let j : Fin k := ⟨0,by omega⟩
    apply (cuts R hkn j (fun x => mixNu k w N V b x - 1) μ).mp
    have h := lf (fun _ => V) (fun _ => hv) (fun _ => b)
    exact small N (fun i x => mixNu k w N V b (lin R i x))
      ⟨h.1, h.2.1, fun S hs => (h.2.2 S hs).trans (min_le_right _ _)⟩ j
  have hmodel : ∀ b : ℕ, ∃ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      CutSmall (k-1) N (fun x => F b x - g x) (min θ ε) := by
    intro b
    exact model N (gtNu k w N b) (F b)
      (fun v hv => (cut (gtW w) b (dvd_refl _) v hv).trans (min_le_left _ _)) (hF b)
  choose G hG hc using hmodel
  refine ⟨G, hG, fun b v hv => (hc b v hv).trans (min_le_left _ _), ?_⟩
  intro b A u hi hu
  let V : Fin k → ℕ := fun j => if (b j).1 then fogV k w N else gtW w
  let F' := keyed F (fog k w N)
  let G' := keyed G (fun _ _ => 1)
  have hV (j : Fin k) : gtW w ∣ V j := by
    unfold V
    split
    · exact dividesV _ _ _
    exact dvd_refl _
  have wpos : 0 < gtW w := by
    unfold gtW
    exact prod_pos fun _ h => (mem_filter.mp h).2.pos
  refine count N (by omega) _
    (fun j x => if j ∈ A then F' (b j) (lin R j x) else u j x)
    (fun j x => if j ∈ A then G' (b j) (lin R j x) else u j x)
    (masked (lf V hV (fun j => (b j).2)) (min_le_left _ _) A) ?_ ?_ ?_ ?_ ?_
  · intro j x y hxy
    simp only [linInd R j (F' (b j)) x y hxy, hi j x y hxy]
  · intro j x y hxy
    simp only [linInd R j (G' (b j)) x y hxy, hi j x y hxy]
  · intro j x
    by_cases hj : j ∈ A
    · simp only [hj,↓reduceIte,F',keyed,V]
      split
      · exact fogDom k w N _ _
      · exact hF _ _
    · simpa only [hj, ite_false] using hu j x
  · intro j x
    split
    · simp only [G',keyed]
      split
      · exact ⟨zero_le_one,le_rfl⟩
      exact hG _ _
    · exact hu j x
  · intro j
    by_cases hj : j ∈ A
    · simp only [hj, ite_true]
      apply (cuts R hkn j (fun x => F' (b j) x - G' (b j) x) ε).mpr
      intro v hv
      by_cases t : (b j).1 = true
      · simp only [F',G',keyed,t,↓reduceIte]
        refine (fogCut (by omega : 1 ≤ k-1) _ _ (fogDom k w N (b j).2) μ hm
          (cut _ _ (dividesV _ _ _)) ?_ v hv).trans ?_
        · rw [fogAmount]
          exact hJ N (by omega) (gtW w) _ wpos
        · linarith only [show μ ≤ ε/3 from min_le_right _ _]
      simp only [F',G',keyed,t]
      exact (hc (b j).2 v hv).trans (min_le_right _ _)
    · intro v _ _ _
      simp [hj, he.le]
end TileC
