import Conjectures.TriangleLogSaving.Gl05.Cuts
import Conjectures.TriangleLogSaving.Gl05.LF
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.DenseModel
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.CountingDensify

-- Adapted from our GQ03 with original credits.
-- The cut-to-count argument adapts the verified GreenTao project,
-- Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.RelativeSzemeredi.
namespace PeakGL
noncomputable section
open GreenTao Finset

def factors {k N : ℕ} (R : Ridge k) (A : Finset (Fin k)) (f : Fin k → ZMod N → ℝ)
    (u : Fin k → (Fin k → ZMod N) → ℝ) (x : Fin k → ZMod N) :=
  ∏ j : Fin k, if j ∈ A then f j (lin R j x) else u j x

private theorem masked {k N : ℕ} [NeZero N] {ν : Fin k → (Fin k → ZMod N) → ℝ}
    {δ η : ℝ} (h : HLinearForms k N ν δ) (hle : δ ≤ η) (A : Finset (Fin k)) :
    HLinearForms k N (fun j x => if j ∈ A then ν j x else 1) η := by
  refine ⟨fun j x => ?_, fun j => ?_, fun S hs => ?_⟩
  · dsimp only
    split
    · exact h.1 j x
    · exact zero_le_one
  · intro x y hxy
    simp only [h.2.1 j x y hxy]
  · have e := (h.2.2 (S.filter fun s => s.1 ∈ A)
      (fun s hmem => hs s (mem_filter.mp hmem).1)).trans hle
    simpa only [Finset.prod_filter] using e

theorem transfer (k : ℕ) (hk : 3 ≤ k) (R : Ridge k) (γ θ : ℝ) (hg : 0 < γ) (ht : 0 < θ) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
    ∀ F : ℕ → ZMod N → ℝ, (∀ b x, 0 ≤ F b x ∧ F b x ≤ gtNu k w N b x) →
    ∃ G : ℕ → ZMod N → ℝ, (∀ b x, 0 ≤ G b x ∧ G b x ≤ 1) ∧
      (∀ b, CutSmall (k-1) N (fun x => F b x - G b x) θ) ∧
      ∀ (b : Fin k → ℕ) (A : Finset (Fin k)) (u : Fin k → (Fin k → ZMod N) → ℝ),
      (∀ j, IndepOf j (u j)) → (∀ j x, 0 ≤ u j x ∧ u j x ≤ 1) →
      |(∑ x, factors R A (fun j => F (b j)) u x) / (N:ℝ)^k -
        (∑ x, factors R A (fun j => G (b j)) u x) / (N:ℝ)^k| ≤ γ := by
  obtain ⟨ε, η, M, he, hη, count⟩ := relative_counting k hk γ hg
  obtain ⟨ρ, hr, model⟩ := dense_model (k-1) (by omega) (min θ ε) (lt_min ht he)
  obtain ⟨δ, hd, small⟩ := hlf_cut_small k (by omega) ρ hr
  obtain ⟨w₀, hw₀⟩ := ridgeLF k hk R (min η δ) (lt_min hη hd)
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨L, hL⟩ := hw₀ w hw
  refine ⟨L + M + k + 1, ?_⟩
  intro N _ hp hn F hF
  let : Fact N.Prime := ⟨hp⟩
  have hkn : k < N := by omega
  have lf := hL N hp (by omega)
  have hmodel : ∀ b : ℕ, ∃ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      CutSmall (k-1) N (fun x => F b x - g x) (min θ ε) := by
    intro b
    refine model N (gtNu k w N b) (F b) ?_ (hF b)
    let j : Fin k := ⟨0, by omega⟩
    apply (cuts R hkn j (fun x => gtNu k w N b x - 1) ρ).mp
    have h := lf (fun _ => b)
    exact small N (fun i x => gtNu k w N b (lin R i x))
      ⟨h.1, h.2.1, fun S hs => (h.2.2 S hs).trans (min_le_right _ _)⟩ j
  choose G hG hc using hmodel
  refine ⟨G, hG, fun b v hv => (hc b v hv).trans (min_le_left _ _), ?_⟩
  intro b A u hi hu
  refine count N (by omega) _
    (fun j x => if j ∈ A then F (b j) (lin R j x) else u j x)
    (fun j x => if j ∈ A then G (b j) (lin R j x) else u j x)
    (masked (lf b) (min_le_left _ _) A) ?_ ?_ ?_ ?_ ?_
  · intro j x y hxy
    simp only [linInd R j (F (b j)) x y hxy, hi j x y hxy]
  · intro j x y hxy
    simp only [linInd R j (G (b j)) x y hxy, hi j x y hxy]
  · intro j x
    by_cases hj : j ∈ A
    · simpa only [hj, ite_true] using hF (b j) (lin R j x)
    · simpa only [hj, ite_false] using hu j x
  · intro j x
    split
    · exact hG (b j) _
    · exact hu j x
  · intro j
    by_cases hj : j ∈ A
    · simp only [hj, ite_true]
      exact (cuts R hkn j (fun x => F (b j) x - G (b j) x) ε).mpr
        (fun v hv => (hc (b j) v hv).trans (min_le_right _ _))
    · intro v _ _ _
      simp [hj, he.le]

end
end PeakGL
