import Conjectures.TriangleLogSaving.Gw08.Defs
import Conjectures.TriangleLogSaving.Gw08.Bias

-- Uses our GV03 sieve and the GRH development of Levent Alpöge with Claude.
open Finset Filter Real CellP
open scoped BigOperators Classical
noncomputable section
namespace ReflectP

private def targets (n q s : ℕ) : Finset ℕ := {n+q,n,n-s,n-q-s}

private theorem offsets {n q s : ℕ} (h : Params n q s) :
    (targets n q s).card = 4 ∧ ∀ i ∈ targets n q s, i % 30 = n % 30 := by
  have := h.hn
  have := h.hi
  have := h.sh
  have := h.sl
  have := h.lo
  have := h.qd
  have := h.sd
  constructor
  · unfold targets
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp; omega
  intro i hi
  simp only [targets, mem_insert, mem_singleton] at hi
  omega

private theorem admitPoint {n y b z : ℕ} {S : Finset ℕ}
    (hn : 100000 ≤ n) (hy : 2 < y) (hp : y.Prime) (hb : b ∈ S)
    (he : b % 2 = 0) (hz : n ≤ 4*z) (hz' : 2*z < n) (eq : b+z = n+y)
    (hg : good (oddP (boundP n)) 1 0 S y) : z ∈ U n := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz, hz'⟩, ?_⟩
  change tau n < _
  rw [lt_log_iff_exp_lt (by exact_mod_cast Nat.minFac_pos (n-z))]
  by_contra! hd
  let p := (n-z).minFac
  have hle : p ≤ boundP n := Nat.le_floor hd
  have hdiv : p ∣ n-z := Nat.minFac_dvd _
  have hne : p ≠ 2 := by
    intro e
    rw [e] at hdiv
    rcases hp.eq_two_or_odd with hh | hh <;> omega
  have hm : p ∈ oddP (boundP n) := mem_erase.mpr ⟨hne,
    Nat.mem_primesLE.mpr ⟨hle, Nat.minFac_prime (by omega : n-z ≠ 1)⟩⟩
  apply hg p hm b hb
  rw [zero_mul, add_zero, mul_one, show b = y + (n-z) by omega, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]

private theorem coverage {n q s : ℕ} (h : Params n q s) (y : ℕ)
    (hy : y ∈ Ico (n/4+1+q) (n/4+1+q+n/256)) (hp : y.Prime)
    (hg : good (oddP (boundP n)) 1 0 (targets n q s) y) :
    y ∈ shift (hits q (base n q s)) q := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hy
  have hn := h.hn
  have hq := h.hi
  have hs := h.sh
  obtain ⟨a,ha⟩ := h.he
  have hqd := h.qd
  have hsd := h.sd
  refine mem_image.mpr ⟨y-q, mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact admitPoint hn (by omega) hp (b := n+q) (by simp [targets])
      (by omega) (by omega) (by omega) (by omega) hg
  · exact admitPoint hn (by omega) hp (b := n) (by simp [targets])
      (by omega) (by omega) (by omega) (by omega) hg
  · exact admitPoint hn (by omega) hp (b := n-s) (by simp [targets])
      (by omega) (by omega) (by omega) (by omega) hg
  · exact admitPoint hn (by omega) hp (b := n-q-s) (by simp [targets])
      (by omega) (by omega) (by omega) (by omega) hg

private theorem coveredSum {n q s : ℕ} (h : Params n q s) :
    (∑ y ∈ (Ico (n/4+1+q) (n/4+1+q+n/256)).filter
      (good (oddP (boundP n)) 1 0 (targets n q s)), tw y) ≤
      tau n ^ 2 * (hits q (base n q s)).card := by
  let T := (Ico (n/4+1+q) (n/4+1+q+n/256)).filter
      (good (oddP (boundP n)) 1 0 (targets n q s))
  have hn := h.hn
  have hq := h.hi
  have e : tau n ^ 2 = Real.log n := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast show 1 ≤ n by omega))
  have hs : T.filter Nat.Prime ⊆ shift (hits q (base n q s)) q := by
    intro y hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    exact coverage h y (mem_filter.mp hy).1 hp (mem_filter.mp hy).2
  change (∑ y ∈ T, if y.Prime then Real.log y else 0) ≤ _
  rw [← sum_filter]
  calc
    _ ≤ ∑ _y ∈ T.filter Nat.Prime, tau n ^ 2 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hy,hp⟩ := mem_filter.mp hy
      have hu := (mem_Ico.mp (mem_filter.mp hy).1).2
      rw [e]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast show y ≤ n by omega)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (card_le_card hs).trans card_image_le)
        (sq_nonneg _)

private theorem absorbMain {t C N H E M W : ℝ} (ht : 2 ≤ t) (hc : 1 ≤ C)
    (htc : 1024*C ≤ t) (he : 0 ≤ E) (herr : E*(12*t)^4*(12*t)*t ≤ N)
    (hw : 0 ≤ W) (hw' : N ≤ 512*W) (hm : 1 ≤ C*t^4*M)
    (hmain : W*M ≤ t^2*H + E) : N ≤ 1024*C*t^6*H := by
  have ht0 : 0 ≤ t := by linarith
  have hc0 : 0 ≤ C := by linarith
  have e : 1024*C*t^4*E ≤ N := by
    calc
      _ ≤ t*t^4*E := by gcongr
      _ ≤ E*(12*t)^4*(12*t)*t := by
        nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ E*t^5 by positivity),
          show 0 ≤ E*t^5 by positivity]
      _ ≤ N := herr
  linarith only [e, hw', mul_le_mul_of_nonneg_left hm hw,
    mul_le_mul_of_nonneg_left hmain (show 0 ≤ C*t^4 by positivity)]

private theorem shortBound {n : ℕ} (hn : 100000 ≤ n) (ht : 4 ≤ tau n) :
    boundP n < n/4+1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have eq : tau n ^ 2 = Real.log n := Real.sq_sqrt (Real.log_nonneg hn')
  have h : 4*(boundP n:ℝ) ≤ n := by
    calc
      _ ≤ exp (tau n)*exp (tau n) := mul_le_mul
        (by linarith [Real.add_one_le_exp (tau n)]) (Nat.floor_le (exp_pos _).le)
        (by positivity) (exp_pos _).le
      _ = exp (tau n + tau n) := (exp_add _ _).symm
      _ ≤ exp (Real.log n) := exp_le_exp.mpr (by nlinarith)
      _ = _ := exp_log (by linarith)
  have hh : 4*boundP n ≤ n := by exact_mod_cast h
  omega

theorem abundant : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, Params n q s →
    (n:ℝ) ≤ C * Real.sqrt (Real.log n) ^ 6 * (hits q (base n q s)).card := by
  obtain ⟨C,hc,hbias⟩ := bias
  have htop : Tendsto tau atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨1024*C, by linarith, ?_⟩
  filter_upwards [CellP.sieve 4, htop.eventually (eventually_ge_atTop (1024*C))] with n hs ht
  intro q s h
  have hn := h.hn
  have hq := h.hi
  have ht' : 2 ≤ tau n := by linarith
  have hb := shortBound hn (by linarith)
  obtain ⟨E,he,he',hsieve⟩ := hs (by omega) ht'
  obtain ⟨hcard,hmod⟩ := offsets h
  have hm := hbias n ht' (targets n q s) hcard.le
    (fun i hi j hj => (hmod i hi).trans (hmod j hj).symm)
  let l := n/4+1+q
  have hl : boundP n < l := by unfold l; omega
  have hu : l+n/256 ≤ n := by unfold l; omega
  have hw : (n:ℝ) ≤ 512*((n/256:ℕ):ℝ) := by exact_mod_cast show n ≤ 512*(n/256) by omega
  have ha := hsieve 1 0 l (l+n/256) (targets n q s) ⟨0,rfl⟩ (by omega) hu hl hcard
  rw [Nat.add_sub_cancel_left] at ha
  apply absorbMain ht' hc ht he he' (Nat.cast_nonneg _) hw hm
  linarith only [(abs_le.mp ha).1, show (∑ y ∈ (Ico l (l+n/256)).filter
    (good (oddP (boundP n)) 1 0 (targets n q s)), tw y) ≤
    tau n ^ 2 * (hits q (base n q s)).card from coveredSum h]

end ReflectP
