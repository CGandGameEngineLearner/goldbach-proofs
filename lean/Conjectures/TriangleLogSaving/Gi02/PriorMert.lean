import Conjectures.TriangleLogSaving.Gi02.PriorBase
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Adapted from our verified GH08 Mert.
-- OpenAI, Apache 2.0, JointDickman.Arithmetic.MertensDischarge via the community
-- module OaiDickmanMertensInputs supplies the reciprocal prime estimate.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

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

theorem mertQ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ l u : ℝ, 1/8 ≤ l → l ≤ u → u ≤ 3/4 →
    |(∑ p ∈ layer n l u, 1/(p:ℝ)) - ∫ z in l..u, 1/z| ≤ C/log n := by
  obtain ⟨M, C, hC, h⟩ := Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.1
  refine ⟨16*C+1, by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (8 * log 2))] with x h₂
  change 8 * log 2 ≤ log x at h₂
  have hx : 0 < log x := lt_of_lt_of_le (by positivity) h₂
  have xp : 0 < (x : ℝ) := by
    by_contra! h'
    have := le_antisymm h' (Nat.cast_nonneg x)
    simp [this] at hx
  have est (t : ℝ) (ht' : 1/8 ≤ t) :
      |(∑ p ∈ initial x t, 1/(p:ℝ)) - log (t * log x) - M| ≤ (16*C+1)/log x/2 := by
    have hl : log x / 8 ≤ t * log x := by nlinarith
    have hh := h (exp (t * log x)) ((log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).1
      (by linarith))
    rw [log_exp] at hh
    refine hh.trans ?_
    rw [div_right_comm, div_le_div_iff₀ (by linarith : 0 < t * log x) hx]
    nlinarith [mul_le_mul_of_nonneg_left hl hC]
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

theorem parts : ∀ᶠ n : ℕ in atTop, ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
    (∑ p ∈ part n hi η, 1/(p:ℝ)) ≤ 10 ∧
    ∀ p ∈ part n hi η, lv n p ∈ Set.Icc (3/10:ℝ) (13/25) ∧
      (∑ r ∈ mults n p η j, 1/(r:ℝ)) ≤ 10 := by
  obtain ⟨C, hC, h⟩ := mertQ
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (100 * log 8))] with n hn hnC h8
  change C ≤ log n at hnC
  change 100 * log 8 ≤ log n at h8
  have hl := hC.trans_le hnC
  have total (s : Finset ℕ) (hs : s ⊆ layer n (1/8) (3/4)) :
      (∑ p ∈ s, 1/(p:ℝ)) ≤ 10 := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    have he := (abs_le.mp (hn _ _ le_rfl (by norm_num) le_rfl)).2
    rw [integral_one_div_of_pos (by norm_num) (by norm_num)] at he
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/4)/(1/8)),
      (div_le_one hl).2 hnC]
  intro hi j η hη
  obtain ⟨elo, ehi⟩ := abs_le.mp (hη.trans
    (show margin n ≤ 1/100 from (div_le_iff₀ hl).2 (by linarith)))
  have loc (p : ℕ) (hp : p ∈ part n hi η) :
      lv n p ∈ Set.Icc (3/10:ℝ) (13/25) := by
    obtain ⟨_, ha, hb⟩ := mem_filter.mp hp
    cases hi <;> simp only [leftE, rightE, Bool.false_eq_true, ↓reduceIte] at ha hb <;>
      constructor <;> linarith
  constructor
  · apply total
    intro p hp
    obtain ⟨ha, hb⟩ := loc p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, by linarith, by linarith⟩
  intro p hp
  refine ⟨loc p hp, ?_⟩
  cases j
  · norm_num [mults]
  · apply total
    intro r hr
    simp only [mults, splitP, ↓reduceIte, layer, mem_filter] at hr
    obtain ⟨ha, hb⟩ := loc p hp
    exact mem_filter.mpr ⟨hr.1, by linarith [hr.2.1], by linarith [hr.2.2]⟩

end FArc
