import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.LawPoisson

noncomputable section
namespace TothWindowLaw
open MeasureTheory TothPTL

variable {d n M : ℕ} {β : ℝ}

def side (e : Fin d × Bool) (j : ℕ) : Edge d :=
  (fun _ => if e.2 then (j : ℤ) else -(j : ℤ) - 1, e.1)

lemma side_inj {e e' : Fin d × Bool} {j j' : ℕ}
    (h : side e j = side e' j') : e = e' ∧ j = j' := by
  have h₁ : e.1 = e'.1 := congrArg Prod.snd h
  have h₂ : (if e.2 then (j : ℤ) else -(j : ℤ) - 1) =
      (if e'.2 then (j' : ℤ) else -(j' : ℤ) - 1) :=
    congrArg (fun z => z.1 e.1) h
  rcases e with ⟨a,r⟩
  rcases e' with ⟨b,s⟩
  cases r <;> cases s <;> simp_all <;> omega

def clip (j : ℕ) (t : ℝ) := min 1 (max 0 (t - (j : ℝ)))

lemma clip_nonneg (j : ℕ) (t : ℝ) : 0 ≤ clip j t :=
  le_min zero_le_one (le_max_left _ _)

lemma clip_le (j : ℕ) (t : ℝ) : clip j t ≤ 1 := min_le_left _ _

lemma clip_mono (j : ℕ) : Monotone (clip j) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

lemma clip_zero {j : ℕ} {t : ℝ} (ht : t ≤ j) : clip j t = 0 := by
  rw [clip, max_eq_left (sub_nonpos.mpr ht), min_eq_right zero_le_one]

lemma sum_clip {t : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    (∑ j : Fin M, clip j t) = t := by
  let f := fun i : ℕ => max (0:ℝ) (t-i)
  have aux (i : ℕ) : clip i t = f i - f (i+1) := by
    unfold clip f
    push_cast
    rcases le_total t i with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (by linarith : t - (i + 1 : ℝ) ≤ 0),
        min_eq_right zero_le_one, sub_zero]
    rw [max_eq_right (sub_nonneg.mpr h)]
    rcases le_total t (i + 1 : ℝ) with h' | h'
    · rw [max_eq_left (by linarith : t - (i + 1 : ℝ) ≤ 0),
        min_eq_right (by linarith : t - i ≤ 1), sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ t - (i + 1 : ℝ)),
      min_eq_left (by linarith : 1 ≤ t - i)]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun j => clip j t)]
  simp_rw [aux]
  rw [Finset.sum_range_sub' f]
  simp [f, max_eq_right ht, max_eq_left (sub_nonpos.mpr htM)]

lemma bell_add (I : InterchangeData d β) (e : Edge d) (ω : I.Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    bellCount I e 0 a ω + bellCount I e a b ω = bellCount I e 0 b ω := by
  let s := (I.bells e ω).filter (fun v => 0 < v ∧ v ≤ b)
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun v => v ≤ a)
  have e₁ : s.filter (fun v => v ≤ a) =
      (I.bells e ω).filter (fun v => 0 < v ∧ v ≤ a) := by
    ext v
    simp only [s, Finset.mem_filter]
    exact ⟨fun g => ⟨g.1.1,g.1.2.1,g.2⟩, fun g =>
      ⟨⟨g.1,g.2.1,g.2.2.trans hab⟩,g.2.2⟩⟩
  have e₂ : s.filter (fun v => ¬ v ≤ a) =
      (I.bells e ω).filter (fun v => a < v ∧ v ≤ b) := by
    ext v
    simp only [s, Finset.mem_filter, not_le]
    exact ⟨fun g => ⟨g.1.1,g.2,g.1.2.2⟩, fun g =>
      ⟨⟨g.1,ha.trans_lt g.2.1,g.2.2⟩,g.2.1⟩⟩
  rw [e₁, e₂] at h
  exact h

def clock (I : InterchangeData d β) (e : Fin d × Bool) (t : ℝ) (ω : I.Ω) :=
  ∑ j ∈ Finset.range ⌈t⌉₊, bellCount I (side e j) 0 (clip j t) ω

lemma clock_meas (I : InterchangeData d β) (e : Fin d × Bool) (t : ℝ) :
    Measurable (clock I e t) := by
  unfold clock
  exact Finset.measurable_fun_sum _ fun _ _ => I.hcount_meas _ _ _

lemma clock_init (I : InterchangeData d β) (e : Fin d × Bool) (ω : I.Ω) :
    clock I e 0 ω = 0 := by simp [clock]

lemma clock_on (I : InterchangeData d β) (e : Fin d × Bool) (ω : I.Ω)
    {t : ℝ} (h : t ≤ M) :
    clock I e t ω = ∑ j : Fin M, bellCount I (side e j) 0 (clip j t) ω := by
  rw [Fin.sum_univ_eq_sum_range (fun j => bellCount I (side e j) 0 (clip j t) ω)]
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr h)) fun j _ hj => ?_
  have h' : t ≤ j := Nat.le_of_ceil_le (le_of_not_gt fun hlt => hj (Finset.mem_range.mpr hlt))
  rw [clip_zero h', count_empty]

lemma clock_add (I : InterchangeData d β) (e : Fin d × Bool) (ω : I.Ω)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ M) :
    clock I e s ω +
      (∑ j : Fin M, bellCount I (side e j) (clip j s) (clip j t) ω) = clock I e t ω := by
  rw [clock_on I e ω (hst.trans ht), clock_on I e ω ht, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => bell_add I _ _ (clip_nonneg _ _) (clip_mono _ hst)

lemma clock_mono (I : InterchangeData d β) (e : Fin d × Bool) (ω : I.Ω) :
    Monotone (fun t => clock I e t ω) := by
  intro s t hst
  have h := clock_add I e ω hst (Nat.le_ceil t)
  exact Nat.le.intro h

end TothWindowLaw
