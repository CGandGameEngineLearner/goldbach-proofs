import Conjectures.TriangleLogSaving.Gi02.PriorSpace

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

variable {n T : ℕ}

private theorem logRoom (g : big T n) :
    512 ≤ log n ∧ 0 < (n:ℝ) ∧ 0 < (T:ℝ) ∧ 1000000 * log T ≤ log n := by
  have ht : (1024:ℝ) ≤ T := by exact_mod_cast g.1
  have tp : (0:ℝ) < T := by linarith
  have hn : 512 ≤ log n := by linarith [g.2.2.1]
  have np : (0:ℝ) < n := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg n), log_zero] at hn
    norm_num at hn
  have h := log_le_log (by positivity) g.2.2.2
  rw [log_pow] at h
  exact ⟨hn, np, tp, by exact_mod_cast h⟩

private theorem tiny (g : big T n) {η : ℝ} (he : |η| ≤ margin n) :
    -(1/100) ≤ η ∧ η ≤ 1/100 := by
  have hn := (logRoom g).1
  have h8 : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact abs_le.mp (he.trans ((div_le_iff₀ (by linarith : 0 < log n)).2 (by linarith)))

theorem boundsLp (g : big T n) (hi : Bool) {η : ℝ} (he : |η| ≤ margin n)
    {p : ℕ} (hp : p ∈ part n hi η) : 3/10 ≤ lv n p ∧ lv n p ≤ 13/25 := by
  obtain ⟨lo, up⟩ := tiny g he
  obtain ⟨_, ha, hb⟩ := mem_filter.mp hp
  cases hi <;> simp only [leftE, rightE, Bool.false_eq_true, ↓reduceIte] at ha hb <;>
    constructor <;> linarith

private theorem smallPow {t b p k : ℕ} (ht : (0:ℝ) < t) (hp : (0:ℝ) < p)
    (hb : b ≤ t^k) (h : (k:ℝ)*log t < log p) : b < p := by
  rw [← log_pow] at h
  have he := (log_lt_log_iff (pow_pos ht k) hp).1 h
  have hl : t^k < p := by exact_mod_cast he
  exact hb.trans_lt hl

private theorem primeCop (g : big T n) {p : ℕ} (hp : p.Prime) (hl : 1/5 < lv n p)
    (b : ℕ) (hb : 1 ≤ b) (hu : b ≤ T^400) : p.Coprime b := by
  obtain ⟨hn, _, ht, hlog⟩ := logRoom g
  have h := (lt_div_iff₀ (by linarith : 0 < log n)).1 hl
  have hbp : b < p := by
    refine smallPow ht (by exact_mod_cast hp.pos) hu ?_
    norm_num
    linarith
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb hbp)

private theorem mkRoom (g : big T n) {H : ℕ} (hp : 0 < H)
    (gap : log n ≤ 8*log ((n:ℝ)/H))
    (cop : ∀ b : ℕ, 1 ≤ b → b ≤ T^400 → H.Coprime b) : Room T n H := by
  obtain ⟨hn, np, tp, hlog⟩ := logRoom g
  refine ⟨hp, ?_, gap, cop⟩
  apply (log_le_log_iff (by positivity) np).1
  rw [log_mul (by positivity) (by positivity), log_pow]
  rw [log_div np.ne' (by positivity)] at gap
  norm_num
  linarith

theorem roomOne (g : big T n) : Room T n 1 := by
  have hn := (logRoom g).1
  apply mkRoom g one_pos
  · simp only [Nat.cast_one, div_one]
    linarith
  · exact fun b _ _ => Nat.coprime_one_left b

theorem room (g : big T n) (hi j : Bool) {η : ℝ} (he : |η| ≤ margin n)
    {p r : ℕ} (hp : p ∈ part n hi η) (hr : r ∈ mults n p η j) :
    Room T n (p*r) ∧ 1/8 ≤ 1-lv n p-lv n r ∧
    log ((n:ℝ)/(p*r:ℕ)) = (1-lv n p-lv n r)*log n := by
  obtain ⟨hn, np, _, _⟩ := logRoom g
  have hl : 0 < log n := by linarith
  obtain ⟨lo, up⟩ := tiny g he
  obtain ⟨pa, pb⟩ := boundsLp g hi he hp
  have pp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have pp' := pp.pos
  have hr' : 0 < r ∧ 1/8 ≤ 1-lv n p-lv n r ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ T^400 → r.Coprime b := by
    cases j
    · simp only [mults, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hr
      subst r
      refine ⟨one_pos, ?_, fun b _ _ => Nat.coprime_one_left b⟩
      rw [show lv n 1 = 0 by simp [lv]]
      linarith
    · simp only [mults, ↓reduceIte, splitP, layer, mem_filter] at hr
      obtain ⟨hrp, ha, hb⟩ := hr
      have rp : r.Prime := (mem_filter.mp hrp).2
      exact ⟨rp.pos, by linarith, primeCop g rp (by linarith)⟩
  obtain ⟨rp, hgap, hc⟩ := hr'
  have eq : log ((n:ℝ)/(p*r:ℕ)) = (1-lv n p-lv n r)*log n := by
    rw [Nat.cast_mul, log_div np.ne' (by positivity), log_mul (by positivity) (by positivity)]
    unfold lv
    field_simp
    ring
  refine ⟨mkRoom g (Nat.mul_pos pp' rp) ?_ ?_, hgap, eq⟩
  · rw [eq]
    linarith [mul_le_mul_of_nonneg_right hgap hl.le]
  · intro b hb hu
    exact (primeCop g pp (by linarith) b hb hu).mul_left (hc b hb hu)

end FArc
