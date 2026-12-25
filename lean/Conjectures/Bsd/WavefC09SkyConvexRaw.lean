import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyConvexRaw : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Finite ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι) (x y : ℝ), S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i ((x + y) / 2)) ≤ (S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i x) + S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i y)) / 2) ∧ (∀ {ι : Type} [Finite ι] {E' F' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → F'.Lsc → (∀ i j, E' i j ≤ F' i j) → ∀ w : ι → ℝ, S.raw F' w ≤ S.raw E' w ∧ 0 ≤ S.raw F' w) ∧ (∀ {ι : Type} [Finite ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι) {s t : ℝ}, 0 ≤ s → s ≤ t → S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) - S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ∈ Set.Icc 0 ((t - s) * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) i))) ∧ (∀ {P : Conjectures.Bsd.SeedC08.Profile G}, S.regular P → P.Lsc) ∧ (∀ p : Conjectures.Bsd.LowerWaveFV1.Packet, (p.profile G).Lsc) ∧ 0 < a ∧ 0 ≤ S.C ∧ G.Full) := by
  intro G a S _
  refine ⟨?_,?_,?_,fun h => Sky.Basic.regular_lsc (S := S) h,
    fun p => Sky.Basic.regular_lsc (S := S) (Sky.Basic.regular_profile (S := S) p),
    Sky.Basic.pos' (S := S),Sky.Basic.C_nonneg' (S := S),Sky.Basic.full' (S := S)⟩
  · intro ι _ E h k i x y
    have t := (Sky.Basic.convex (S := S) h k i).2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1:ℝ)/2*x+1/2*y = (x+y)/2 by ring] at t
    linarith only [t]
  · intro ι _ E F hE hF le w
    exact ⟨Sky.Basic.raw_le (S := S) hE hF le w,Sky.Basic.nonneg (S := S) F _⟩
  · intro ι _ E h k i s t _ le
    have v := Sky.Basic.secant (S := S) h (k + atOne i s) i (sub_nonneg.mpr le)
    have eq : atOne i s + atOne i (t-s) = atOne i t := by
      funext j
      by_cases hj : j = i <;> simp [atOne,hj]
    rwa [add_assoc,eq] at v
