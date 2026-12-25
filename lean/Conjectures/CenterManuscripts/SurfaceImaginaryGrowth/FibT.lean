import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.TStep

/-! (O4) at one complex parameter T: the zeros with coordinates in the order of norm at most H
form a finite set of size at most (C5 + log2 (c4 H) + 1)^3. -/

namespace SurfaceImaginaryGrowth

open SurfaceCore SurfaceDigitLength Polynomial SIO SurfaceGrowthGap

variable {D : Data}

lemma exp_bound (t c H : ℝ) (ht : 2 ≤ t) (n C5 : ℕ) (h : t ^ n ≤ c * t ^ C5 * H) :
    n ≤ C5 + Nat.log 2 ⌊c * H⌋₊ := by
  by_cases hn : n ≤ C5
  · omega
  have hsplit : t ^ n = t ^ (n - C5) * t ^ C5 := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < t ^ C5 := by positivity
  have h1 : t ^ (n - C5) ≤ c * H := by
    rw [hsplit] at h
    have : t ^ (n - C5) * t ^ C5 ≤ (c * H) * t ^ C5 := by linarith
    exact le_of_mul_le_mul_right this hpos
  have h2 : (2 : ℝ) ^ (n - C5) ≤ c * H := (pow_le_pow_left₀ (by norm_num) ht _).trans h1
  have h3 : 2 ^ (n - C5) ≤ ⌊c * H⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have h4 : n - C5 ≤ Nat.log 2 ⌊c * H⌋₊ := Nat.le_log_of_pow_le (by norm_num) h3
  omega

lemma growHyp_of {X : Aux D} {C2 : ℕ} {T : ℂ} (B : BigC D X C2 T) :
    GrowHypC (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) (seedC D T) := by
  refine ⟨?_, ?_⟩
  · rw [seedC_val]; intro j; fin_cases j
    · exact B.pos0
    · exact B.pos1
    · exact B.pos2
  · rw [seedC_val]; simpa using B.gbig

theorem fibreT {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) (L : LiftHyp D) (hc : Compat D X L)
    {C r C2 : ℕ}
    (hlift : ∀ (q : Qd) (e : ℕ) (w : List (Fin 3)) (t : ℂ), IsO q t →
      (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖t‖ →
      ODvd q (ev L.FX t) (ev (L.ν w 0) t) → ODvd q (ev L.FY t) (ev (L.ν w 1) t) →
      ODvd q (ev L.H t) (ev (L.Q e w) t) → D.Exact e w) :
    ∃ (c4 : ℝ) (C5 : ℕ), 1 ≤ c4 ∧ ∀ (q : Qd) (T : ℂ), IsO q T → BigC D X C2 T → 2 ≤ ‖T‖ →
      ∀ e : ℕ, (e : ℝ) ≤ ‖T‖ → ∀ H : ℝ, 1 ≤ H →
      {p : Fin 3 → ℂ | (∀ i, IsO q (p i) ∧ ‖p i‖ ≤ H) ∧
          evPC (pdOf X).P T e (p 0) (p 1) (p 2) = 0}.Finite ∧
      {p : Fin 3 → ℂ | (∀ i, IsO q (p i) ∧ ‖p i‖ ≤ H) ∧
          evPC (pdOf X).P T e (p 0) (p 1) (p 2) = 0}.ncard ≤ (C5 + Nat.log 2 ⌊c4 * H⌋₊ + 1) ^ 3 := by
  classical
  obtain ⟨c4, C5, hc4, hob⟩ := orbit_bound X
  refine ⟨c4, C5, hc4, fun q T hTO B hT2 e he H hH => ?_⟩
  set S := {p : Fin 3 → ℂ | (∀ i, IsO q (p i) ∧ ‖p i‖ ≤ H) ∧
          evPC (pdOf X).P T e (p 0) (p 1) (p 2) = 0} with hS
  set ids : (Fin 3 → ℂ) → List (Fin 3) → Prop := fun p w => Reduced w ∧
    ev D.α T + ev D.cX T * p 0 = ev (D.orb w 0) T ∧ ev D.β T + ev D.cY T * p 1 = ev (D.orb w 1) T ∧
    wnumC X T e (p 0) (p 1) (p 2) = (X.M : ℂ) * ev (D.orb w 2) T with hids
  have hex : ∀ p ∈ S, ∃ w, ids p w := by
    intro p hp
    obtain ⟨hb, h0⟩ := hp
    obtain ⟨w, hred, h1, h2, h3, -, -⟩ := structC hD X L hc hlift hTO B e he (p 0) (p 1) (p 2)
      (hb 0).1 (hb 1).1 (hb 2).1 h0
    exact ⟨w, hred, h1, h2, h3⟩
  let wd : (Fin 3 → ℂ) → List (Fin 3) := fun p => if h : ∃ w, ids p w then h.choose else []
  have hwd : ∀ p ∈ S, ids p (wd p) := by
    intro p hp
    have h := hex p hp
    simp only [wd, dite_eq_left_iff, h]
    exact h.choose_spec
  have hinj : Set.InjOn wd S := by
    intro p1 h1 p2 h2 heq
    obtain ⟨-, a1, b1, c1⟩ := hwd p1 h1
    obtain ⟨-, a2, b2, c2⟩ := hwd p2 h2
    rw [heq] at a1 b1 c1
    obtain ⟨e0, e1, e2⟩ := uniqC X B.g7 e (wd p2) a1 b1 c1 a2 b2 c2
    funext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
  set Lb := C5 + Nat.log 2 ⌊c4 * H⌋₊ with hLb
  set Sw := {w : List (Fin 3) | Reduced w ∧ ∀ j, expVec w j ≤ Lb} with hSw
  have hsub : wd '' S ⊆ Sw := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hred, a1, b1, c1⟩ := hwd p hp
    refine ⟨hred, fun j => ?_⟩
    have hT1 : (1 : ℝ) ≤ ‖T‖ := by linarith
    obtain ⟨o0, o1, o2⟩ := hob T e (p 0) (p 1) (p 2) H hT1 he hH (hp.1 0).2 (hp.1 1).2 (hp.1 2).2
    have hG := growHyp_of B
    have hk := expVecC hG (wd p) hred j
    have horb := congrFun (orbC (D := D) (wd p) T) j
    rw [← horb] at hk
    have hobj : ‖ev (D.orb (wd p) j) T‖ ≤ c4 * ‖T‖ ^ C5 * H := by
      fin_cases j
      · simpa [a1] using o0
      · simpa [b1] using o1
      · have hM : (1 : ℝ) ≤ (X.M : ℝ) := by exact_mod_cast X.Mpos
        have h1 : ‖(X.M : ℂ) * ev (D.orb (wd p) 2) T‖ ≤ c4 * ‖T‖ ^ C5 * H := by rw [← c1]; exact o2
        rw [norm_mul, Complex.norm_natCast] at h1
        have := norm_nonneg (ev (D.orb (wd p) 2) T)
        show ‖ev (D.orb (wd p) 2) T‖ ≤ c4 * ‖T‖ ^ C5 * H
        nlinarith
    have hTk : ‖T‖ ^ expVec (wd p) j ≤ (‖ev D.K T‖ / 2) ^ expVec (wd p) j :=
      pow_le_pow_left₀ (norm_nonneg _) B.gT _
    exact exp_bound ‖T‖ c4 H hT2 _ C5 (hTk.trans (hk.trans hobj))
  obtain ⟨hfin, hcard⟩ := words_count Lb Sw (fun w hw => hw)
  refine ⟨Set.Finite.of_finite_image (hfin.subset hsub) hinj, ?_⟩
  exact (Set.ncard_le_ncard_of_injOn wd (fun p hp => hsub ⟨p, hp, rfl⟩) hinj hfin).trans hcard

end SurfaceImaginaryGrowth
