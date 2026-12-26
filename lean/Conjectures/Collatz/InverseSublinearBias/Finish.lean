import Conjectures.Collatz.InverseSublinearBias.Absorb

noncomputable section
open Finset
namespace SubBias

variable {p c D : ℝ} {r B L q n N : ℕ}

lemma guard_intro (g : Regime p c r B L q) (h : Reserve p c D r)
    (weak : ∀ m x t, Level m x → Tick (residual x) t → t ≤ B → scaled p r n N (m+D) x ≤ 1)
    (mid : ∀ m x t, Level m x → Tick (residual x) t → L ≤ t → t ≤ B →
      scaled p r n N (m+D) x ≤ 1-50000*p)
    (long : ∀ m x t, Level m x → Tick (residual x) t → B < t →
      scaled p r n N (m+D) x ≤ barrier p (m+D) t) :
    Guard p D r B L n N := by
  refine ⟨?_,mid,long⟩
  intro m x hx
  obtain ⟨t,ht⟩ := hx.tick
  have hd := h.pos g
  apply (div_le_one (by positivity : 0 < (m+D)^2)).mp
  rcases le_or_gt t B with e|e
  · exact weak m x t hx ht e
  have ht' : (t:ℝ) ≤ 2*m := by exact_mod_cast ht.time_bound hx
  exact (long m x t hx ht e).trans (barrier_upper g.hp.le (by positivity) (by linarith))

lemma guard_start (g : Regime p c r B L q) (h : Reserve p c D r) (n : ℕ) :
    Guard p D r B L n 0 := by
  have hd := h.pos g
  have e (m : ℕ) (x : ℝ) : scaled p r n 0 (m+D) x ≤ 1/2 := by
    have hD : (1024:ℝ) ≤ D :=
      (by exact_mod_cast g.hr : (1024:ℝ) ≤ r).trans (h.size g)
    rw [scaled,V_zero,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  refine guard_intro g h (fun m x _ _ _ _ => (e m x).trans (by norm_num))
    (fun m x _ _ _ _ _ => (e m x).trans (by linarith [g.tiny])) ?_
  intro m x t _ _ _
  exact (e m x).trans (le_trans (by linarith [g.tiny]) (barrier_lower g.hp.le (by positivity) _))

lemma guard_next (g : Regime p c r B L q) (h : Reserve p c D r)
    (hs : Guard p D r B L n N) : Guard p D r B L n (N+1) := by
  have hd := h.pos g
  have hr : (1:ℝ) ≤ r := by exact_mod_cast g.rpos
  have h1 (m : ℕ) : D ≤ (m:ℝ)+D := le_add_of_nonneg_left (by positivity)
  have hh (m : ℕ) : (r:ℝ) ≤ m+D := (h.size g).trans (h1 m)
  have apply_step (m : ℕ) (x F : ℝ) (hf : F ≤ 1)
      (hk : kernel p r n (scaled p r n N (↑(m+r:ℕ)+D)) x ≤ F-4*r/(m+D)) :
      scaled p r n (N+1) (m+D) x ≤ F := by
    rw [scaled,div_le_iff₀ (by positivity),scaled_step p r n N m hd,mul_comm F]
    exact close_step hr (hh m) hf hk
  apply guard_intro g h
  · intro m x t hx ht hb
    apply apply_step m x 1 le_rfl
    exact (kernel_simple g hd hs.base hx).trans
      ((g.weak n x t ht hb).trans (sub_le_sub_left (h.margin g (h1 m)).1 _))
  · intro m x t hx ht hl hb
    apply apply_step m x _ (by linarith [g.hp])
    refine (kernel_simple g hd hs.base hx).trans ((g.strong n x t ht hl hb).trans ?_)
    linarith only [(h.margin g (h1 m)).2,g.hp]
  · intro m x t hx ht hb
    have ht' : (t:ℝ) ≤ 2*m := by exact_mod_cast ht.time_bound hx
    apply apply_step m x _ (barrier_upper g.hp.le (by positivity) (by linarith))
    refine (guard_sum g (h.size g) hs hx ht hb).trans ?_
    rw [Nat.cast_add,show (m:ℝ)+r+D=m+D+r by ring]
    exact absorb g h (h1 m) _

theorem uniform (g : Regime p c r B L q) (h : Reserve p c D r) : Uniform p D r := by
  intro n N
  have e : Guard p D r B L n N := by
    induction N with
    | zero => exact guard_start g h n
    | succ N ih => exact guard_next g h ih
  exact e.base

theorem result : Target := by
  obtain ⟨r,c,hr,hc,he⟩ := select_regime
  obtain ⟨K,hK,hk⟩ := choose_reserve r hc
  let C := (r:ℝ)*(3^(2*r)*(10*3^r*(r+K)^2*firstC r))
  have h0 : 0 ≤ C := by
    have := firstC_nonneg r
    unfold C
    positivity
  refine hard (by omega : 2 ≤ r) h0 ((he.and hk).mono ?_)
  rintro p hp ⟨⟨B,L,q,g⟩,h⟩
  exact combine hp g.hq g.rpos hK (uniform g h) (firstC_nonneg _)
    (first_estimate (by omega) hp.le g.hq)

end SubBias
