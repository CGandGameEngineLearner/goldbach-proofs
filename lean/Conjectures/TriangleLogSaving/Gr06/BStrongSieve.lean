import Conjectures.TriangleLogSaving.Gr05.Gather

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 StrongSieve with its original credits.
-- Adapted from our verified Gr05 Rates Filtered Gather.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV.StrongAux
open Crown

private theorem rateScale : ∀ᶠ N : ℕ in atTop,
    1 ≤ log (level N) ∧ 1000000000 * log (level N) ≤ root N ∧
    root N ≤ sqrt (log (23*N : ℝ)) ∧ sqrt (log (23*N : ℝ)) ≤ 2*root N := by
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (isLittleO_log_rpow_rpow_atTop (1:ℕ) (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ) < 1/1000000000)
  filter_upwards [ht.eventually hr, ht.eventually (eventually_ge_atTop 23),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with N h hl hl' hn
  change 1 ≤ log (level N) at hl'
  rw [rpow_natCast, pow_one, ← sqrt_eq_rpow, Real.norm_of_nonneg (by linarith only [hl']),
    Real.norm_of_nonneg (sqrt_nonneg _)] at h
  refine ⟨hl', by unfold root; linarith only [h], ?_, ?_⟩
  · exact sqrt_le_sqrt (log_le_log (by positivity) (by linarith))
  · rw [log_mul (by norm_num) (by positivity)]
    apply sqrt_le_iff.mpr
    refine ⟨by unfold root; positivity, ?_⟩
    rw [mul_pow,root, sq_sqrt (by linarith : 0 ≤ level N)]
    change log 23 + level N ≤ _
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 23 by norm_num)]

theorem ratesStrong : ∀ᶠ N : ℕ in atTop, (level N)^5000 ≤ (Y N:ℝ) ∧ Y N < N ∧
    ∃ k : ℕ, 0 < k ∧ (level N)^4102 ≤ (2:ℝ)^k ∧ (Y N:ℝ)^k ≤ rack N := by
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [rateScale, ht.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with N hh hl hn
  obtain ⟨ha,hb,hs,hu⟩ := hh
  have hp : 0 < level N := by linarith
  have ht' : 4 ≤ root N := by linarith
  have hsq : root N ^ 2 = level N := sq_sqrt hp.le
  have hn' : (0:ℝ) < N := by positivity
  let t := sqrt (log (23*N : ℝ))
  have hy : (Y N:ℝ) ≤ exp t := Nat.floor_le (exp_pos _).le
  have hlog (d : ℕ) : (level N)^d = exp (d * log (level N)) := by
    rw [exp_nat_mul, exp_log hp]
  let k := ⌈10000 * log (level N)⌉₊
  have hk : 10000 * log (level N) ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 10001 * log (level N) := by
    linarith only [ha, show (k:ℝ) < 10000 * log (level N) + 1 from
      Nat.ceil_lt_add_one (by linarith only [ha])]
  refine ⟨?_, ?_, k, by exact_mod_cast (show (0:ℝ) < k by linarith), ?_, ?_⟩
  · have h1 : 1 ≤ level N ^ 5000 := one_le_pow₀ hl
    have h2 : 2 * level N ^ 5000 ≤ exp t := by
      rw [hlog, ← exp_log (show (0:ℝ)<2 by norm_num), ← exp_add, exp_le_exp]
      norm_num
      unfold t
      linarith only [ha,hb,hs,log_two_lt_d9]
    have h3 : exp t < (Y N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h1,h2,h3]
  · have htN : t < level N := by nlinarith only [ht',hu,hsq,show t ≤ 2*root N from hu]
    have he : exp t < (N:ℝ) := (exp_lt_exp.mpr htN).trans_eq (exp_log hn')
    exact_mod_cast hy.trans_lt he
  · rw [hlog, ← exp_log (show (0:ℝ)<2 by norm_num), ← exp_nat_mul, exp_le_exp]
    norm_num
    linarith only [ha,hk,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  · refine (pow_le_pow_left₀ (by positivity) hy k).trans ?_
    rw [← exp_nat_mul,rack, Real.rpow_def_of_pos hn', exp_le_exp]
    change _ ≤ level N * _
    have hk2 : (k:ℝ) ≤ root N / 20000 := by linarith only [ha,hb,hk']
    have htu : t ≤ 2*root N := hu
    linarith only [mul_le_mul hk2 htu (by unfold t; positivity) (by linarith only [ht']),hsq]

private theorem sieveBoxStrong {N k : ℕ} (g : Bank N k) (cut : (level N)^4102 ≤ (2:ℝ)^k) {l h d b : ℕ} (hh : h ≤ 15*N)
    (hd : 0 < d) (hb : (d:ℝ) ≤ (rack N)^501)
    (α : ℝ) (Z : ℂ) (D : ℝ) (hz : ‖Z‖ ≤ 20*N) (hD : 0 ≤ D)
    (est : ∀ t a : ℕ, 0 < t → (t:ℝ) ≤ rack N →
       ‖(∑ z ∈ box l h (d*t) a, wave α z) - Z/((d*t:ℕ):ℂ)‖ ≤ D) :
    ‖(∑ z ∈ (box l h d b).filter (clean N), wave α z) -
        (if ok N d b then Z/d*(den (ban N d):ℂ) else 0)‖ ≤
      (N:ℝ)/((d:ℝ)*(level N)^4052) + rack N*D := by
  have hl := g.lp
  have hr := g.rp
  by_cases ho : ok N d b
  swap
  · rw [ite_eq_right ho, box_bad ho, sum_empty, sub_zero,norm_zero]
    positivity
  rw [ite_eq_left ho, box_cut ho]
  have hP : ban N d ⊆ (Y N).primesLE := filter_subset _ _
  have hA : ‖Z/(d:ℂ)‖ ≤ 20*(N:ℝ)/d := by
    rw [norm_div, Complex.norm_natCast]
    gcongr
  have sav := sieve (box l h d b) (ban N d) (fun z p => p ∣ z) k g.pos (wave α)
    (Z/d) (20*(N:ℝ)/d) 0 D hA le_rfl hD
  specialize sav (by
    intro s hs
    obtain ⟨ht,ht',_⟩ := g.shrunk hP hs
    obtain ⟨a,he⟩ := pairBox (l:=l) (h:=h) (b:=b) (mem_powerset.mp (mem_filter.mp hs).1)
    intro J
    have he' : J = box l h (d*qr s) a := by
      rw [← he]; ext z; simp only [J,mem_filter]
    rw [he', div_div, zero_div, zero_add]
    have hm : d*qr s ≤ N := by
      have : ((d*qr s:ℕ):ℝ) ≤ N := by
        rw [Nat.cast_mul]
        refine (mul_le_mul hb ht' (by positivity) (by positivity)).trans ?_
        rw [← pow_succ]
        exact g.budget (by decide)
      exact_mod_cast this
    constructor
    · simpa [div_div, Nat.cast_mul] using est (qr s) a ht ht'
    · simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one]
      have h := box_size (l:=l) (b:=a) hh (Nat.mul_pos hd ht) hm
      rw [Nat.cast_mul, ← div_div] at h
      exact h.trans (le_add_of_nonneg_right hD))
  refine le_trans ?_ (le_trans sav ?_)
  · apply le_of_eq
    congr 3
    ext z
    simp only [mem_filter]
  · refine add_le_add ?_ (mul_le_mul_of_nonneg_right (g.bill hP) hD)
    rw [zero_add]
    refine (mul_le_mul_of_nonneg_left (g.cost _ hP) (by positivity :
      0 ≤ 2*(20*(N:ℝ)/d)/2^k)).trans ?_
    calc
      _ ≤ 2*(20*(N:ℝ)/d)/(level N)^4102*(level N)^2 := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) cut) (by positivity)
      _ = (N:ℝ)/((d:ℝ)*(level N)^4052)*(40/(level N)^48) := by
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_iff₀ (by positivity), one_mul]
        exact le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide : (48:ℕ) ≠ 0))

private lemma decomp (l h m b N : ℕ) (α : ℝ) :
    (∑ z ∈ box l h m b, (delta N z:ℂ)*wave α z) =
      (cash N:ℂ)*(∑ z ∈ (box l h m b).filter (clean N), wave α z) -
      ∑ z ∈ box l h m b, (pw z:ℂ)*wave α z := by
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : clean N z <;> simp [delta,rough,h,sub_mul]

private lemma approx_delta (N m b : ℕ) (Z S T : ℂ) (A B : ℝ) (hc : 0 ≤ cash N)
    (hs : ‖S - (if ok N m b then Z/m*(den (ban N m):ℂ) else 0)‖ ≤ A)
    (ht : ‖T - (if b.Coprime m then Z/(m.totient:ℂ) else 0)‖ ≤ B) :
    ‖(cash N:ℂ)*S - T‖ ≤ ‖Z‖ * |deltaM N m b| + (cash N * A + B) := by
  let X := if ok N m b then Z/m*(den (ban N m):ℂ) else 0
  let Y := if b.Coprime m then Z/(m.totient:ℂ) else 0
  have e : (cash N:ℂ)*S - T = Z * (deltaM N m b:ℂ) + ((cash N:ℂ)*(S-X)-(T-Y)) := by
    dsimp only [X,Y,deltaM]
    split_ifs <;> push_cast <;> ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ht)))
  · simp
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hs hc

private lemma budget_delta {N k : ℕ} (g : Bank N k) (m : ℕ) (hm : 0 < m) (D : ℝ) (hd : 0 ≤ D) :
    cash N * ((N:ℝ)/((m:ℝ)*(level N)^4052) + rack N*D) + D ≤
      (N:ℝ)/((m:ℝ)*(level N)^4002) + (rack N)^3*D := by
  have hl := g.lp
  have hr := g.rp
  have h1 := g.l.trans g.r
  have h2 : (2:ℝ) ≤ rack N := le_trans (by norm_num) (g.lg.trans g.r)
  rw [mul_add, add_assoc]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right g.price.2 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (N:ℝ)*((m:ℝ)*(level N)^4003) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.l (by decide)) (by positivity)) (by positivity)
  · rw [← mul_assoc, ← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ hd
    have h := mul_le_mul_of_nonneg_right (g.price.2.trans g.r) hr.le
    rw [pow_succ, sq]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ rack N*rack N by positivity)]

theorem gatherStrong {N k : ℕ} (g : Bank N k) (cut : (level N)^4102 ≤ (2:ℝ)^k) {l h m b : ℕ} (hh : h ≤ 15*N)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ (rack N)^501)
    (α : ℝ) (Z : ℂ) (D : ℝ) (hz : ‖Z‖ ≤ 20*N) (hD : 0 ≤ D)
    (est : ∀ t a : ℕ, 0 < t → (t:ℝ) ≤ rack N →
       ‖(∑ z ∈ box l h (m*t) a, wave α z) - Z/((m*t:ℕ):ℂ)‖ ≤ D)
    (est' : ‖(∑ z ∈ box l h m b, (pw z : ℂ)*wave α z) -
      (if b.Coprime m then Z/(m.totient:ℂ) else 0)‖ ≤ D) :
    ‖∑ z ∈ box l h m b, (delta N z:ℂ)*wave α z‖ ≤
      20*N*|deltaM N m b| + ((N:ℝ)/((m:ℝ)*(level N)^4002) + (rack N)^3*D) := by
  rw [decomp]
  exact (approx_delta N m b Z _ _ _ _ g.price.1.le
    (sieveBoxStrong g cut hh hm hm' α Z D hz hD est) est').trans
    (add_le_add (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (budget_delta g m hm D hD))

end EngineV.StrongAux
