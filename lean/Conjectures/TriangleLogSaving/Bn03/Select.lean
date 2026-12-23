import Conjectures.TriangleLogSaving.Bn03.Box
import Conjectures.TriangleLogSaving.Bn03.Kernel
import Conjectures.TriangleLogSaving.Bn03.Sparse
import Conjectures.TriangleLogSaving.Bn03.Energy

/-! An interval detecting each coefficient can be chosen within the
available height. The cost of the horizontal sides is kept explicitly. -/
noncomputable section
namespace WindowBN
open VariationBI

def Witness (D : ℂ → ℂ) (σ M C : ℝ) (P : ℕ → Bool) (n : ℕ) : Prop :=
  ∃ b c : ℝ, -(9/10)*(n:ℝ) ≤ b ∧ b ≤ c ∧ c ≤ 9/10*(n:ℝ) ∧
    (n:ℝ) * |delta P n| ≤ C *
      (‖∫ t in b..c, D (vert σ t) * (n : ℂ) ^ (vert σ t)‖ + M)

private theorem pick {D : ℂ → ℂ} {σ M C : ℝ} {P : ℕ → Bool} {n : ℕ}
    (hn : 1 ≤ n) (hC : 0 < C) (hm : 0 ≤ M)
    (h : ∀ L : ℝ, 0 ≤ L → LeftBound D σ n L → |delta P n| ≤ C * (L + M/(n:ℝ))) :
    Witness D σ M (2*C) P n := by
  unfold Witness
  by_contra! bad
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz := bad 0 0 (by linarith) le_rfl (by positivity)
  rw [intervalIntegral.integral_same, norm_zero, zero_add] at hz
  let L := ((n:ℝ) * |delta P n| / (2*C) - M) / (n:ℝ)
  have hpos : 0 < L := div_pos (sub_pos.mpr
    ((lt_div_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith))) hn'
  have hu : LeftBound D σ n L := by
    intro b c hb hbc hc
    unfold L
    rw [mul_div_cancel₀ _ hn'.ne', le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2*C)]
    exact (mul_comm _ _).le.trans (bad b c hb hbc hc).le
  have hb : C * (L + M / (n:ℝ)) = |delta P n| / 2 := by
    unfold L
    field_simp
    ring
  have hv := (h L hpos.le hu).trans_eq hb
  have he : |delta P n| = 0 := by linarith [abs_nonneg (delta P n)]
  rw [he, mul_zero] at hz
  exact (not_lt_of_ge (by positivity)) hz

def StripData (P : ℕ → Bool) (D : ℂ → ℂ) (σ M : ℝ) (X : ℕ) : Prop :=
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → |s.im| ≤ 9/10*(X:ℝ) →
    DifferentiableAt ℂ D s ∧ ‖D s‖ ≤ M) ∧
  LSeriesSummable (fun m => (delta P m : ℂ)) 4 ∧
  (∀ s : ℂ, s.re = 4 → |s.im| ≤ 9/10*(X:ℝ) →
    D s = LSeries (fun m => (delta P m : ℂ)) s)

theorem selector : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
    ∀ (P : ℕ → Bool) (D : ℂ → ℂ) (σ M : ℝ) (X : ℕ),
    0 < σ → σ ≤ 4 → 0 ≤ M → StripData P D σ M X →
    ∀ n : ℕ, n₀ ≤ n → n ≤ X → Witness D σ M C P n := by
  obtain ⟨a,c,ha,hc,n₀,hdet⟩ := detect sparse
  obtain ⟨A,hA,hbox⟩ := boxes a ha
  refine ⟨2*(c*A), by positivity, n₀+1, ?_⟩
  intro P D σ M X hs hs' hm hd n hn hnx
  obtain ⟨hd,hsum,he⟩ := hd
  have hu : 9/10*(n:ℝ) ≤ 9/10*(X:ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hnx) (by norm_num)
  refine pick (by omega) (by positivity) hm ?_
  intro L hL hb
  rw [mul_assoc]
  exact hdet P n (by omega) _ (by positivity)
    (hbox P D σ M L n hs hs' hm hL (by omega)
      (fun s h1 h2 hi => hd s h1 h2 (hi.trans hu)) hsum
      (fun s h1 hi => he s h1 (hi.trans hu)) hb)

end WindowBN
end
