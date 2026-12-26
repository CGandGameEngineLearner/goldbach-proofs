import Conjectures.Collatz.InverseSublinearBias.Barrier

noncomputable section
open Finset
namespace SubBias

/-- 对同一截断阶数同时保持全域界、中间区域的严格界和长时间界。 -/
structure Guard (p D : ℝ) (r B L n N : ℕ) : Prop where
  base : Safe p D r n N
  mid : ∀ m x t, Level m x → Tick (residual x) t → L ≤ t → t ≤ B →
    scaled p r n N (m+D) x ≤ 1-50000*p
  long : ∀ m x t, Level m x → Tick (residual x) t → B < t →
    scaled p r n N (m+D) x ≤ barrier p (m+D) t

variable {p c x D S : ℝ} {r B L q n N m i t h u : ℕ}

lemma Guard.relax (g : Regime p c r B L q) (hd : 0 < D) (hs : Guard p D r B L n N)
    (hx : Level m x) (ht : Tick (residual x) t) (hl : L ≤ t) :
    scaled p r n N (m+D) x ≤ barrier p (m+D) t := by
  rcases le_or_gt t B with hb|hb
  · exact (hs.mid m x t hx ht hl hb).trans
      ((show 1-50000*p ≤ 1-100*p by linarith [g.hp]).trans
        (barrier_lower g.hp.le (by positivity) _))
  · exact hs.long m x t hx ht hb

lemma early_primary (g : Regime p c r B L q) (hd : 0 < D) (hs : Guard p D r B L n N)
    (hx : Level m x) (ht : Tick (residual x) t) (hb : B < t) (he : h ≤ edge r B t)
    (hi : Primary r (round (2*x)) i) :
    scaled p r n N (↑(m+r:ℕ)+D) (branch r h x i) ≤ line p (m+D) r q t h := by
  have h1 := g.delay
  unfold edge at he
  have hy := hx.branch r h i
  obtain ⟨u,hu⟩ := hy.tick
  have ⟨hu1,hu2⟩ := primary_time g.rpos ht (by omega : h ≤ t) hi hu
  refine (Guard.relax g hd hs hy hu (by omega)).trans ?_
  rw [Nat.cast_add,show (m:ℝ)+r+D=m+D+r by ring]
  exact (barrier_step g.hp.le (by positivity) u r).trans (line_next g.hp.le (by positivity) hu2 q)

lemma late_primary (g : Regime p c r B L q) (hs : Guard p D r B L n N)
    (hx : Level m x) (ht : Tick (residual x) t) (hb : B < t) (he : edge r B t < h)
    (hh : h+L ≤ t) (hi : Primary r (round (2*x)) i) :
    scaled p r n N (↑(m+r:ℕ)+D) (branch r h x i) ≤ 1-50000*p := by
  unfold edge at he
  have hy := hx.branch r h i
  obtain ⟨u,hu⟩ := hy.tick
  have ⟨hu1,hu2⟩ := primary_time g.rpos ht (by omega : h ≤ t) hi hu
  exact hs.mid _ _ _ hy hu (by omega) (by omega)

lemma guard_row (g : Regime p c r B L q) (hD : (r:ℝ) ≤ D) (hs : Guard p D r B L n N)
    (hx : Level m x) (ht : Tick (residual x) t) (hb : B < t) (h : ℕ) :
    wt p r h * row r h (scaled p r n N (↑(m+r:ℕ)+D)) x ≤
      prob p r h * mainFee p (m+D) r B L q t h +
      leak p r h * shade p r D (↑(m+r:ℕ)+D) t := by
  have hd : 0 < D := lt_of_lt_of_le (by exact_mod_cast g.rpos : (0:ℝ)<r) hD
  unfold mainFee
  split
  next e =>
    have hv := split_edge g hb
    exact charge_main g hD hs.base hx ht (by omega) (le_trans (by linarith [g.tiny])
      (line_lower g.hp.le (by positivity) (g.half.trans hb.le) _ _))
      (fun _ hi => early_primary g hd hs hx ht hb e hi)
  next e =>
    split
    next hh =>
      exact charge_main (C:=1-50000*p) g hD hs.base hx ht hh (by linarith [g.tiny])
        (fun _ hi => late_primary g hs hx ht hb (by omega) hh hi)
    · rw [mul_one]
      unfold edge at e
      exact charge_all g hD hs.base hx (by omega)

lemma guard_sum (g : Regime p c r B L q) (hD : (r:ℝ) ≤ D) (hs : Guard p D r B L n N)
    (hx : Level m x) (ht : Tick (residual x) t) (hb : B < t) :
    kernel p r n (scaled p r n N (↑(m+r:ℕ)+D)) x ≤
      barrier p (m+D) t - slope p (m+D) t * (r/(5*p)) +
      ledger r*p^6 * shade p r D (↑(m+r:ℕ)+D) t := by
  have hd : 0 < D := lt_of_lt_of_le (by exact_mod_cast g.rpos : (0:ℝ)<r) hD
  refine (sum_le_sum (s:=range (n+1)) (fun h _ => guard_row g hD hs hx ht hb h)).trans ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add (average_main g (by positivity) hb n)
    (mul_le_mul_of_nonneg_right (leak_sum g n) (shade_nonneg hd.le (by positivity) ..))

lemma scaled_step (p : ℝ) (r n N m : ℕ) (hd : 0 < D) (x : ℝ) :
    V p r n (N+1) (m+D) x = (m+D) + (m+D+r)^2 *
      kernel p r n (scaled p r n N (↑(m+r:ℕ)+D)) x := by
  rw [V_step,Nat.cast_add,show (m:ℝ)+r+D=m+D+r by ring]
  congr 1
  rw [kernel,kernel,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_left_comm ((m+D+r)^2)]
  congr 1
  rw [row,row,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_left_comm ((m+D+r)^2),scaled,mul_div_cancel₀ _ (by positivity)]

lemma kernel_simple (g : Regime p c r B L q) (hd : 0 < D) (hs : Safe p D r n N)
    (hx : Level m x) :
    kernel p r n (scaled p r n N (↑(m+r:ℕ)+D)) x ≤ U p r n 1 x := by
  rw [U,U,kernel,kernel]
  apply sum_le_sum
  intro h _
  rw [row_one,row]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg g.hp.le g.hq ..)
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (cap_nonneg ..) (hs.scaled_le hd (hx.branch r h i))

end SubBias
