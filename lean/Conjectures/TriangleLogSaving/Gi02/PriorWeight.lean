import Conjectures.TriangleLogSaving.Gi02.PriorPulse
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses the character norm from our verified DC04 Fourier.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

def wint (n H : ℕ) (a : ℝ) :=
  ∑ x ∈ Ico ((n-1)/4+1) ((n-1)/2+1), (pulse H x:ℂ)*e (a*x)

variable {T n H : ℕ}

private theorem wintEq (g : big T n) (h : Room T n H) (a : ℝ) :
    (∑ q ∈ win n H, (H:ℂ)*(log q:ℂ)*e (a*(H*q:ℕ))) = wint n H a := by
  have hn := g.scale.xpos
  unfold wint
  refine sum_of_injOn (fun q => H*q) (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left h.pos he) ?_ ?_ ?_
  · intro q hq
    obtain ⟨_, _, hl, hu⟩ := mem_filter.mp hq
    exact mem_Ico.mpr (by dsimp only; omega)
  · intro x hx hn'
    apply mul_eq_zero_of_left
    apply Complex.ofReal_eq_zero.mpr
    unfold pulse
    split
    next hd =>
      obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ h.pos, wt]
      apply mul_eq_zero_of_right
      apply ite_eq_right
      intro hq
      obtain ⟨hl, hu⟩ := mem_Ico.mp hx
      have := Nat.le_mul_of_pos_left q h.pos
      exact hn' ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le, by omega⟩, hq, by omega, by omega⟩, rfl⟩
    next => rfl
  · intro q hq
    rw [pulse, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ h.pos, wt,
      ite_eq_left (mem_filter.mp hq).2.1]
    push_cast
    rfl

private theorem logSum (g : big T n) (h : Room T n H)
    (ap : ∀ X, Scale T X → AP T X) :
    (H:ℝ) * ∑ q ∈ win n H, log q ≤ 4*n := by
  obtain ⟨s, hc, _⟩ := roomCap g h
  have ha := ap _ s 1 0 0 (cap n H) le_rfl (pow_pos s.pos _) (Nat.zero_le _) le_rfl
  simp only [Nat.mod_one, filter_true, ite_eq_left (Nat.coprime_one_right 0), Nat.totient_one,
    Nat.cast_one, div_one, Nat.sub_zero] at ha
  have hb := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ s.one)).trans ha
  have hu : (∑ q ∈ win n H, log q) ≤ 2*(cap n H:ℝ) := by
    calc
      _ = ∑ q ∈ win n H, wt q := by
        exact sum_congr rfl (fun q hq => (ite_eq_left (mem_filter.mp hq).2.1).symm)
      _ ≤ ∑ q ∈ Ico 0 (cap n H), wt q := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          have := (mem_filter.mp hq).2.2.2
          exact mem_Ico.mpr ⟨Nat.zero_le _, (below h.pos).mpr (by omega)⟩
        · intro q _ _
          unfold wt
          split
          next hp => exact log_nonneg (by exact_mod_cast hp.one_lt.le)
          next => exact le_rfl
      _ ≤ _ := by linarith [(abs_le.mp hb).2]
  have hc' : (H:ℝ)*cap n H ≤ 2*n := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg H)]

private theorem termErr (g : big T n) (h : Room T n H) {q : ℕ} (hq : q ∈ win n H) :
    |log ((n:ℝ)/H) - log q| * log n ≤ 48 * log q := by
  obtain ⟨_, hp, hl, hu⟩ := mem_filter.mp hq
  have hh : (0:ℝ) < H := by exact_mod_cast h.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hn : 512 ≤ log n := by linarith [g.2.2.1, g.scale.huge]
  have lo : (q:ℝ) ≤ (n:ℝ)/H := by
    rw [le_div_iff₀ hh, mul_comm]
    exact_mod_cast (show H*q ≤ n by omega)
  have hi : (n:ℝ)/H ≤ 4*q := by
    rw [div_le_iff₀ hh, mul_assoc, mul_comm (q:ℝ)]
    exact_mod_cast hl
  have ht := log_le_log (hq'.trans_le lo) hi
  rw [log_mul (by norm_num) hq'.ne'] at ht
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hq' lo))]
  have hb : log ((n:ℝ)/H) - log q ≤ 3 := by linarith
  linarith [h.gap, mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ log n)]

theorem unwedge {T n H : ℕ} (g : big T n) (h : Room T n H)
    (ap : ∀ X, Scale T X → AP T X) (a : ℝ) :
    ‖(H:ℂ)*(log ((n:ℝ)/H):ℂ)*signal n H a - wint n H a‖*log n ≤ 1000*n := by
  have hn : 0 ≤ log n := by linarith [g.2.2.1, g.scale.huge]
  rw [signal, mul_sum, ← wintEq g h a, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hn).trans ?_
  rw [sum_mul]
  apply le_trans (b := ∑ q ∈ win n H, (H:ℝ)*(48*log q))
  · apply sum_le_sum
    intro q hq
    rw [← sub_mul, ← mul_sub, norm_mul, norm_e, mul_one, norm_mul, Complex.norm_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (termErr g h hq) (Nat.cast_nonneg _)
  · rw [← mul_sum, ← mul_sum]
    linarith [logSum g h ap, Nat.cast_nonneg (α := ℝ) n]

end FArc
