import Conjectures.TriangleLogSaving.Gh08.Defs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs

-- OpenAI, Apache 2.0, JointDickman.Arithmetic.MertensDischarge via the community
-- module OaiDickmanMertensInputs supplies the reciprocal prime estimate.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

private def initial (x : ℕ) (a : ℝ) :=
  (Icc 2 ⌊exp (a * log x)⌋₊).filter Nat.Prime

private theorem init_iff {x p : ℕ} (hx : 0 < log x) (a : ℝ) :
    p ∈ initial x a ↔ p.Prime ∧ lv x p ≤ a := by
  simp only [initial, mem_filter, mem_Icc, Nat.le_floor_iff (exp_pos _).le, lv,
    div_le_iff₀ hx]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨hp, (log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)).2 h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp.two_le, (log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)).1 h⟩, hp⟩

theorem mert (ε : ℝ) (he : 0 < ε) : ∀ᶠ x : ℕ in atTop,
    ∀ a b : ℝ, 1/5 ≤ a → a ≤ b → b ≤ 3/5 →
    |(∑ p ∈ layer x a b, 1/(p:ℝ)) - ∫ t in a..b, (1:ℝ)/t| ≤ ε := by
  obtain ⟨M, C, _, h⟩ := Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.1
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (5 * log 2)),
    ht.eventually (eventually_ge_atTop (10 * C / ε))] with x h₂ hC
  change 5 * log 2 ≤ log x at h₂
  change 10 * C / ε ≤ log x at hC
  have hx : 0 < log x := lt_of_lt_of_le (by positivity) h₂
  have xp : 0 < (x : ℝ) := by
    by_contra! h'
    have := le_antisymm h' (Nat.cast_nonneg x)
    simp [this] at hx
  have est (t : ℝ) (ht' : 1/5 ≤ t) :
      |(∑ p ∈ initial x t, 1/(p:ℝ)) - log (t * log x) - M| ≤ ε/2 := by
    have hl : log x / 5 ≤ t * log x := by nlinarith
    have hh := h (exp (t * log x)) ((log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).1
      (by linarith))
    rw [log_exp] at hh
    refine hh.trans ((div_le_iff₀ (by linarith : 0 < t * log x)).2 ?_)
    nlinarith [(div_le_iff₀ he).1 hC, mul_le_mul_of_nonneg_left hl he.le]
  intro a b ha hab hb
  have sub : initial x a ⊆ initial x b := by
    intro p hp
    rw [init_iff hx] at hp ⊢
    exact ⟨hp.1, hp.2.trans hab⟩
  have eq : layer x a b = initial x b \ initial x a := by
    ext p
    simp only [layer, pool, mem_filter, mem_Icc, Finset.mem_sdiff, init_iff hx]
    constructor
    · rintro ⟨⟨_, hp⟩, hpa, hpb⟩
      exact ⟨⟨hp, hpb⟩, fun h' => hpa.not_ge h'.2⟩
    · rintro ⟨⟨hp, hpb⟩, hn⟩
      have hpx : p ≤ x := by
        have hl := (div_le_iff₀ hx).1 (show log p / log x ≤ b from hpb)
        have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
        exact_mod_cast (log_le_log_iff hp' xp).1 (by nlinarith)
      exact ⟨⟨⟨hp.two_le, by omega⟩, hp⟩, lt_of_not_ge (fun h' => hn ⟨hp, h'⟩), hpb⟩
  have ap : 0 < a := by linarith
  have bp := ap.trans_le hab
  rw [eq, sum_sdiff_eq_sub sub, integral_one_div_of_pos ap bp, log_div bp.ne' ap.ne']
  have ea := est a ha
  have eb := est b (ha.trans hab)
  rw [log_mul ap.ne' hx.ne', abs_le] at ea
  rw [log_mul bp.ne' hx.ne', abs_le] at eb
  rw [abs_le]
  constructor <;> linarith

end AreaH
