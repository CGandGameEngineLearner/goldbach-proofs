import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1

open Conjectures.Bsd.RcCoreP331V1.MwBallet

theorem Conjectures.Bsd.RcCoreP331MwTangoMarket : (Conjectures.Bsd.RcCoreP331V1.MwBallet.MwTangoMarketEpigraphProp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ y x z
    refine ⟨?_, ?_⟩
    · unfold br
      rw [dist_comm x z]
      ring
    · unfold br
      have h1 : dist x z ≤ dist y x + dist y z := by
        have := dist_triangle x y z
        rw [dist_comm x y] at this
        linarith
      have h2 : dist y z ≤ dist y x + dist x z := dist_triangle y x z
      have h3 : dist y x ≤ dist y z + dist x z := by
        have := dist_triangle y z x
        rw [dist_comm z x] at this
        linarith
      have a0 : 0 ≤ dist y x := dist_nonneg
      have b0 : 0 ≤ dist y z := dist_nonneg
      have c0 : 0 ≤ dist x z := dist_nonneg
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ dist y x + dist y z - dist x z)
          (by linarith : (0:ℝ) ≤ dist y x + dist y z + dist x z)]
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ dist x z - dist y x + dist y z)
          (by linarith : (0:ℝ) ≤ dist x z + dist y x - dist y z)]
  · intro ι _ _ X _ M W x hL
    have hE := M.epi hL.val
    obtain ⟨h0, hh0⟩ := hL.finite
    have hne : ({h | M.Price W x h} : Set ℝ).Nonempty := ⟨h0, hh0⟩
    have hbdd : BddBelow {h | M.Price W x h} := ⟨0, fun h hh => hE.nn hh⟩
    have hnn : 0 ≤ M.spot W x := le_csInf hne (fun h hh => hE.nn hh)
    have hP : M.Price W x (M.spot W x) := by
      apply hE.closed
      intro ε hε
      obtain ⟨k, hk, hk2⟩ := Real.lt_sInf_add_pos hne hε
      exact ⟨x, k, hk, by simpa using hε, hk2⟩
    refine ⟨hP, hnn, ?_⟩
    unfold NearLower
    intro q hq
    by_contra hcon
    push_neg at hcon
    have hPq : M.Price W x q := by
      apply hE.closed
      intro ε hε
      obtain ⟨x', h', hP', hd, hlt⟩ := hcon ε hε
      exact ⟨x', h', hP', hd, by linarith⟩
    have : M.spot W x ≤ q := csInf_le hbdd hPq
    linarith
  · intro ι _ _ X _ M W x h h' hV hP hle
    apply (M.epi hV).closed
    intro ε hε
    exact ⟨x, h, hP, by simpa using hε, by linarith⟩
  · intro ι _ _ R L z hz
    have key : Valid R (push L z) := by
      intro i j
      show 2 * ((L.vec i : ℝ) * z j) ∈ R
      have : 2 * ((L.vec i : ℝ) * z j) = (L.vec i : ℝ) * (2 * z j) := by ring
      rw [this]
      exact R.mul_mem (intCast_mem R (L.vec i)) (hz j)
    refine ⟨key, ?_⟩
    intro i j
    show 2 * ((-push L z) i j) ∈ R
    have : 2 * ((-push L z) i j) = -(2 * push L z i j) := by
      simp only [Pi.neg_apply]
      ring
    rw [this]
    exact R.neg_mem (key i j)
