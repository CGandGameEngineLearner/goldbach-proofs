import Conjectures.TriangleLogSaving.Gv06.Bias
import Conjectures.TriangleLogSaving.Gv06.Ap
import Conjectures.TriangleLogSaving.Gv06.Lot

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

private lemma amount {t N C q H L S E : ℝ} (hc : 1 ≤ C) (ht : 20000*C ≤ t)
    (hq : q ≤ t^12) (hp : 0 < q) (hs : t^20 ≤ N)
    (ha : N ≤ C*t*q*H) (he : E*t^18 ≤ N) (he0 : 0 ≤ E)
    (hl : |S-H| ≤ E) (hlo : L*t^2 ≤ 2*S) (hhi : S ≤ L*t^2) :
    H ≤ 2*t^2*L ∧ L*t^2 ≤ 4*H ∧ 10000*t ≤ L := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hc0 : 0 < C := by linarith
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right
    ((show 0 ≤ t^20 by positivity).trans (hs.trans ha)) (by positivity)
  have hN : N ≤ C*t^13 * H := by
    refine ha.trans (mul_le_mul_of_nonneg_right ?_ hh)
    exact (mul_le_mul_of_nonneg_left hq (show 0 ≤ C*t by positivity)).trans (by ring_nf; exact le_rfl)
  have hE : 2*E ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < C*t^13 by positivity)
    have hc5 : 2*C ≤ t^5 := le_trans (by linarith : 2*C ≤ t) (le_self_pow₀ ht1 (by decide))
    exact le_trans (by
      convert mul_le_mul_of_nonneg_right hc5 (show 0 ≤ E*t^13 by positivity) using 1 <;> ring)
      (he.trans hN)
  have hx : 20000*t^3 ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < C*t^13 by positivity)
    have hc4 : 20000*C ≤ t^4 := ht.trans (le_self_pow₀ ht1 (by decide))
    exact le_trans (by
      convert mul_le_mul_of_nonneg_right hc4 (show 0 ≤ t^16 by positivity) using 1 <;> ring)
      (hs.trans hN)
  obtain ⟨hle,hge⟩ := abs_le.mp hl
  refine ⟨by linarith,by linarith,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  linarith

theorem fair : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ b m Q,
    Frame N b m Q → Fair C N b := by
  obtain ⟨K,hk,hk'⟩ := lowerDens
  let C := 4000*K
  have hc : 1 ≤ C := by unfold C; linarith
  have htend : Tendsto tau atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨C,hc,?_⟩
  filter_upwards [ap, htend.eventually (eventually_ge_atTop (20000*C))] with N happ ht
  obtain ⟨E,hE,hE',happ⟩ := happ
  intro b m Q h l q r a c hb hu hq hqs hr harr
  have t0 := frame_t h
  have hmain : (N:ℝ) ≤ C*tau N*q*charge N b q a c := by
    have hp : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
    have hq' : (Nat.totient q:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have he := hk' N q a c (by linarith [h.tl])
    have hk0 : 0 < K := by linarith
    have hf : 0 ≤ dens N q a c := nonneg_of_mul_nonneg_right (zero_le_one.trans he) (by positivity)
    calc
      _ ≤ 4000 * (b:ℝ) := by exact_mod_cast h.hi
      _ ≤ 4000 * b * (K * tau N * dens N q a c) :=
        le_mul_of_one_le_right (by positivity) he
      _ = C * tau N * (Nat.totient q:ℝ) * charge N b q a c := by
        unfold charge C
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by
        have : 0 < C := by linarith
        positivity)) (by unfold charge; positivity)
  have hz := happ l (l+b) q r a c (h.yn.trans_le hb) (by omega) hu hq hqs hr harr
  rw [Nat.add_sub_cancel_left] at hz
  let Z := lot N b l q r a c
  have htZ : (∑ z ∈ residue N l (l+b) q r a c, tw z) = ∑ z ∈ Z, Real.log z := by
    unfold Z lot tw
    rw [sum_filter]
  rw [htZ] at hz
  refine ⟨hmain, amount hc ht hqs (by exact_mod_cast hq) h.size hmain hE' hE hz ?_ ?_⟩
  · rw [frame_sq h, mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz' => h.logs z (hb.trans ?_)
    exact (mem_Ico.mp (mem_filter.mp (mem_filter.mp hz').1).1).1
  · rw [frame_sq h, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz'
    have hp := (mem_filter.mp hz').2
    have hw := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hz').1).1).2
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hw.le.trans hu)

end PairG
