import Conjectures.Collatz.InverseSublinearBias.Leak

noncomputable section
open Finset
namespace SubBias

def barrier (p S : ℝ) (t : ℕ) :=
  1-100*p + 32*p*t/S + p^2*t/tau p t

def slope (p S : ℝ) (t : ℕ) := 32*p/S + p^2/(tau p t)^2

def baseline (p S : ℝ) (r q t : ℕ) :=
  barrier p S t + slope p S t*(2*r-(q:ℝ))

def line (p S : ℝ) (r q t h : ℕ) :=
  baseline p S r q t + if h < q then slope p S t*q else 0

def edge (r B t : ℕ) := t-B+2*r

def mainFee (p S : ℝ) (r B L q t h : ℕ) :=
  if h ≤ edge r B t then line p S r q t h else if h+L ≤ t then 1-50000*p else 1

variable {r B L q t h u n m : ℕ} {p S c : ℝ}

lemma slope_nonneg (hp : 0 ≤ p) (hS : 0 ≤ S) (t : ℕ) : 0 ≤ slope p S t := by
  unfold slope; positivity

lemma barrier_lower (hp : 0 ≤ p) (hS : 0 ≤ S) (t : ℕ) : 1-100*p ≤ barrier p S t :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ 32*p*t/S)).trans
    (le_add_of_nonneg_right (div_nonneg (by positivity) (tau_pos hp t).le))

lemma barrier_upper (hp : 0 ≤ p) (hS : 0 < S) (ht : (t:ℝ) ≤ 2*S) : barrier p S t ≤ 1 := by
  have e : 32*p*t/S ≤ 64*p := (div_le_iff₀ hS).mpr (by nlinarith)
  have g : p^2*t/tau p t ≤ p := (div_le_iff₀ (tau_pos hp t)).mpr (by unfold tau; linarith)
  unfold barrier
  linarith

lemma tangent (hp : 0 ≤ p) (hS : 0 < S) (t u : ℕ) :
    barrier p S u ≤ barrier p S t + slope p S t*((u:ℝ)-t) := by
  have hu := tau_pos hp u
  have ht := tau_pos hp t
  have e : barrier p S t + slope p S t*((u:ℝ)-t) - barrier p S u =
      p^3*((u:ℝ)-t)^2/(tau p u*(tau p t)^2) := by
    unfold barrier slope
    field_simp
    unfold tau
    ring
  exact sub_nonneg.mp ((show 0 ≤ p^3*((u:ℝ)-t)^2/(tau p u*(tau p t)^2) by positivity).trans_eq e.symm)

lemma barrier_step (hp : 0 ≤ p) (hS : 0 < S) (t r : ℕ) :
    barrier p (S+r) t ≤ barrier p S t := by
  unfold barrier
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left
    (by positivity) hS (by simp))) le_rfl

lemma base_lower (hp : 0 ≤ p) (hS : 0 < S) (hq : q ≤ t) (r : ℕ) :
    1-100*p ≤ baseline p S r q t := by
  have e := (barrier_lower hp hS.le 0).trans (tangent hp hS t 0)
  refine e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (slope_nonneg hp hS.le _)))
  rw [Nat.cast_zero]
  linarith [show (q:ℝ) ≤ t by exact_mod_cast hq,Nat.cast_nonneg (α:=ℝ) r]

lemma line_lower (hp : 0 ≤ p) (hS : 0 < S) (hq : q ≤ t) (r h : ℕ) :
    1-100*p ≤ line p S r q t h := by
  refine (base_lower hp hS hq r).trans (le_add_of_nonneg_right ?_)
  split
  · exact mul_nonneg (slope_nonneg hp hS.le _) (by positivity)
  · exact le_rfl

lemma line_next (hp : 0 ≤ p) (hS : 0 < S) (he : u+h ≤ t+2*r) (q : ℕ) :
    barrier p S u ≤ line p S r q t h := by
  have ht : (u:ℝ)+h ≤ t+2*(r:ℝ) := by exact_mod_cast he
  have hs := slope_nonneg hp hS.le t
  refine (tangent hp hS t u).trans ?_
  unfold line baseline
  split
  · rw [add_assoc,← mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α:=ℝ) h]) hs)
  next g =>
    rw [add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith [show (q:ℝ) ≤ h by exact_mod_cast le_of_not_gt g]) hs)

lemma first_half (g : Regime p c r B L q) (n : ℕ) :
    (∑ h ∈ range (n+1), if h < q then prob p r h else 0) ≤ 1/2 := by
  have he : 1-rest p q r ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<r by exact_mod_cast g.rpos)
    exact (rest_markov g.hp.le g.hq q r).trans (by linarith [g.qhi])
  rw [← prob_sum p g.rpos q] at he
  rw [← sum_filter]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (fun h hh =>
    mem_range.mpr (Nat.lt_succ_of_lt (mem_filter.mp hh).2))
    (fun _ _ _ => prob_nonneg g.hp.le g.hq ..)) he

lemma line_average (g : Regime p c r B L q) (hS : 0 < S) (ht : B < t) (n : ℕ) :
    ∑ h ∈ range (n+1), prob p r h * line p S r q t h ≤
      barrier p S t - slope p S t * (r/(5*p)) := by
  have hs := slope_nonneg g.hp.le hS.le t
  have hv : 0 ≤ baseline p S r q t :=
    le_trans (by linarith [g.tiny]) (base_lower g.hp.le hS (g.half.trans ht.le) _)
  have h1 := mul_le_of_le_one_left hv (prob_le g.hp.le g.hq g.rpos n)
  have h2 := mul_le_mul_of_nonneg_right (first_half g n)
    (mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) q))
  have hp := g.hp
  have h3 : (r:ℝ)/(5*p) ≤ (q:ℝ)/2-2*r :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [g.qlo])
  have e (h : ℕ) : prob p r h * line p S r q t h = prob p r h*baseline p S r q t +
      (if h < q then prob p r h else 0)*(slope p S t*q) := by unfold line; split <;> ring
  simp_rw [e]
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  refine (add_le_add h1 h2).trans ?_
  unfold baseline
  linarith only [mul_le_mul_of_nonneg_left h3 hs]

lemma cutoff_mass (g : Regime p c r B L q) (k n : ℕ) :
    (∑ h ∈ range (n+1), if k < h then prob p r h else 0) ≤
      100 * (∑ h ∈ range (n+1), if k < h ∧ h ≤ k+(B-L-2*r) then prob p r h else 0) := by
  let w := B-L-2*r
  by_cases hn : n ≤ k+w
  · have e (h : ℕ) (hh : h ∈ range (n+1)) :
        (if k < h ∧ h ≤ k+(B-L-2*r) then prob p r h else 0) =
        (if k < h then prob p r h else 0) := by
      have he : h ≤ k+(B-L-2*r) := (Nat.le_of_lt_succ (mem_range.mp hh)).trans hn
      simp only [he,and_true]
    rw [sum_congr rfl e]
    exact le_mul_of_one_le_left (sum_nonneg fun i _ => by
      split; exact prob_nonneg g.hp.le g.hq ..; exact le_rfl) (by norm_num)
  have ht : ((range (n+1)).filter fun h => k < h) = Ico (k+1) (n+1) := by
    ext; simp; omega
  have hu : ((range (n+1)).filter fun h => k < h ∧ h ≤ k+(B-L-2*r)) =
      Ico (k+1) (k+w+1) := by
    ext; simp; unfold w at *; omega
  rw [← sum_filter,← sum_filter,ht,hu,prob_interval p g.rpos (by omega),
    prob_interval p g.rpos (by omega)]
  have e := rest_mul g.hp.le g.hq k w r
  have a : 1/100 ≤ 1-rest p w r := g.chance
  linarith only [e,rest_nonneg g.hp.le g.hq n r,mul_le_mul_of_nonneg_left a
    (rest_nonneg g.hp.le g.hq k r)]

lemma split_edge (g : Regime p c r B L q) (ht : B < t) :
    edge r B t + (B-L-2*r) + L = t := by
  have := g.delay
  unfold edge
  omega

lemma average_main (g : Regime p c r B L q) (hS : 0 < S) (ht : B < t) (n : ℕ) :
    ∑ h ∈ range (n+1), prob p r h * mainFee p S r B L q t h ≤
      barrier p S t - slope p S t * (r/(5*p)) := by
  let k := edge r B t
  let f := fun h => if k < h then prob p r h else 0
  let d := fun h => if k < h ∧ h ≤ k+(B-L-2*r) then prob p r h else 0
  have hc : ∑ h ∈ range (n+1), f h ≤ 100 * ∑ h ∈ range (n+1), d h := cutoff_mass g k n
  have he : k + (B-L-2*r) + L = t := split_edge g ht
  have hd : 0 ≤ ∑ h ∈ range (n+1), d h := by
    apply sum_nonneg
    intro h _
    unfold d
    split
    · exact prob_nonneg g.hp.le g.hq ..
    · exact le_rfl
  have hw (h : ℕ) :
      prob p r h * mainFee p S r B L q t h ≤
        prob p r h*line p S r q t h + 100*p*f h - 50000*p*d h := by
    have h0 := prob_nonneg g.hp.le g.hq r h
    have hl := mul_le_mul_of_nonneg_left (line_lower g.hp.le hS (g.half.trans ht.le) r h) h0
    unfold mainFee f d
    change prob p r h * (if h ≤ k then _ else _) ≤ _
    by_cases hh : h ≤ k
    · simp only [ite_eq_left hh,not_lt.mpr hh,false_and,ite_false,mul_zero,add_zero,sub_zero,le_refl]
    rw [ite_eq_right hh,ite_eq_left (by omega : k < h)]
    by_cases hv : h+L ≤ t
    · rw [ite_eq_left hv,ite_eq_left (by omega)]
      linarith only [hl]
    · rw [ite_eq_right hv,ite_eq_right (by omega)]
      linarith only [hl]
  refine (sum_le_sum (fun h _ => hw h)).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum (a:=100*p),← mul_sum (a:=50000*p)]
  refine le_trans ?_ (line_average g hS ht n)
  linarith only [mul_le_mul_of_nonneg_left hc g.hp.le,mul_nonneg g.hp.le hd]

end SubBias
