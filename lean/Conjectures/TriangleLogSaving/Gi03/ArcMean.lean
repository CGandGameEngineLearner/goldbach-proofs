import Conjectures.TriangleLogSaving.Gi03.Base
import Conjectures.TriangleLogSaving.Gi03.ArcGeometry
import Conjectures.TriangleLogSaving.Gi03.ArcVariance
import Conjectures.TriangleLogSaving.Fb11.Upper
import Conjectures.TriangleLogSaving.Fb11.Short

noncomputable section
namespace GIB.Arc
open Finset Filter FB11 MeasureTheory
open scoped Classical

def Decay (W : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ Y q : ℕ, 1 ≤ Y → 1 ≤ q → ∀ β : ℝ, |β| ≤ 1/2 →
    ‖M W Y q β‖ ≤ Y ∧ |β| * ‖M W Y q β‖ ≤ B

private theorem off_term {W : ℝ → ℝ} {B : ℝ} (hd : Decay W B)
    {Y q h : ℕ} (hY : 1 ≤ Y) (hq : 1 ≤ q) (hh : 1 ≤ h) (t : ℝ)
    (ht : ∀ w : ℤ, (1/(h:ℝ))/4 ≤ |t - w|) :
    ‖M W Y q t‖ ≤ 4 * B * h := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have eq : M W Y q (t - round t) = M W Y q t := by
    simpa only [sub_add_cancel] using (model_shift W Y q (t-round t) (round t)).symm
  have he := (hd Y q hY hq _ (abs_sub_round t)).2
  rw [eq] at he
  have hle := (mul_le_mul_of_nonneg_right (ht (round t)) (norm_nonneg _)).trans he
  calc
    _ = 4 * h * ((1/(h:ℝ))/4 * ‖M W Y q t‖) := by field_simp
    _ ≤ 4 * h * B := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

private theorem off_sum {W : ℝ → ℝ} {B : ℝ} (hb : 0 < B) (hd : Decay W B)
    {X Y : ℕ} (hY : 1 ≤ Y) (hh : 1 ≤ H X)
    {p : FB.Frac} (hp : p ∈ FB.packet (K X)) (t : ℝ)
    (ht : ∀ r ∈ FB.packet (K X), r ≠ p →
      ∀ w : ℤ, (1/(H X:ℝ))/4 ≤ |t - FB.freq r - w|) :
    ‖approx W X Y t - M W Y p.1 (t - FB.freq p)‖ ≤ 4 * B * (H X:ℝ)^2 := by
  let S := (FB.packet (K X)).erase p
  have hc : (S.card:ℝ) ≤ H X := by
    exact_mod_cast (card_erase_le.trans ((packet_count (K X)).trans (Nat.sqrt_le' (H X))) :
      S.card ≤ H X)
  unfold approx
  rw [← sum_erase_add _ _ hp, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ S, 4 * B * (H X:ℝ) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨ne,hm⟩ := mem_erase.mp hr
      exact off_term hd hY (mem_Icc.mp (mem_sigma.mp hm).1).1 hh _ (ht r hm ne)
    _ = (S.card:ℝ) * (4 * B * H X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (H X:ℝ) * (4 * B * H X) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem p_cont (W : ℝ → ℝ) (Y : ℕ) : Continuous (P W Y) := by
  unfold P e
  fun_prop

theorem m_cont (W : ℝ → ℝ) (Y q : ℕ) (u : ℝ) :
    Continuous (fun t => M W Y q (t-u)) := by
  unfold M e
  fun_prop

theorem approx_cont (W : ℝ → ℝ) (X Y : ℕ) : Continuous (approx W X Y) :=
  continuous_finsetSum _ (fun p _ => m_cont W Y p.1 (FB.freq p))

private theorem norm_comparison (p m a : ℂ) (D : ℝ) (hd : ‖a-m‖ ≤ D) :
    ‖p-a‖^2 ≤ 2 * ‖p-m‖^2 + 2 * D^2 := by
  have h : ‖p-a‖ ≤ ‖p-m‖ + D := by
    rw [norm_sub_rev a m] at hd
    exact (norm_sub_le_norm_sub_add_norm_sub p m a).trans (add_le_add_right hd _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖p-m‖ - D)]

private theorem integral_comparison {l u D : ℝ} (hlu : l ≤ u)
    {p m a : ℝ → ℂ} (hp : Continuous p) (hm : Continuous m) (ha : Continuous a)
    (hd : ∀ t ∈ Set.Icc l u, ‖a t - m t‖ ≤ D) :
    (∫ t in l..u, ‖p t - a t‖^2) ≤
       2 * (∫ t in l..u, ‖p t - m t‖^2) + (u-l) * (2 * D^2) := by
  have c₁ : Continuous (fun t => ‖p t - a t‖^2) := (hp.sub ha).norm.pow 2
  have c₂ : Continuous (fun t => 2 * ‖p t - m t‖^2) :=
    continuous_const.mul ((hp.sub hm).norm.pow 2)
  have c₃ : Continuous (fun _ : ℝ => 2 * D^2) := continuous_const
  calc
    _ ≤ ∫ t in l..u, 2 * ‖p t - m t‖^2 + 2 * D^2 := by
      apply intervalIntegral.integral_mono_on hlu (c₁.intervalIntegrable _ _)
        ((c₂.add c₃).intervalIntegrable _ _)
      exact fun t ht => norm_comparison _ _ _ D (hd t ht)
    _ = _ := by
      rw [intervalIntegral.integral_add (c₂.intervalIntegrable _ _) (c₃.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]

theorem half_grid {W : ℝ → ℝ} {B C : ℝ} (hb : 0 < B) (hd : Decay W B)
    {X Y : ℕ} (hY : 1 ≤ Y) (hk : 0 < K X) (hc : LocalBound W X Y C)
    {l u : ℝ} (hlu : l ≤ u) (hlen : u-l ≤ (1/(H X:ℝ))/2) :
    (∫ t in l..u, ‖P W Y t - approx W X Y t‖^2) ≤
      2 * (C * X * (L X)^2 / K X) + 16 * B^2 * (H X:ℝ)^3 := by
  have hh : 0 < H X := (Nat.mul_pos hk hk).trans_le (Nat.sqrt_le _)
  have hp' : 0 < (H X:ℝ) := by exact_mod_cast hh
  obtain ⟨p,hp,z,hnear,hfar⟩ := select_arc hk (Nat.sqrt_le _) hlen
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_sigma.mp hp).1
  obtain ⟨h₃,h₄⟩ := mem_filter.mp (mem_sigma.mp hp).2
  have hmain := hc p.1 p.2 z l u h₁ h₂ (mem_range.mp h₃).le h₄ hlu hnear
  have hoff := integral_comparison (D := 4 * B * (H X:ℝ)^2) hlu
    (p_cont W Y) (m_cont W Y p.1 (FB.freq p)) (approx_cont W X Y)
    (fun t ht => off_sum hb hd hY hh hp t (hfar t ht))
  apply hoff.trans
  refine add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num)) ?_
  refine (mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (4 * B * (H X:ℝ)^2)^2 by positivity)).trans_eq ?_
  field_simp
  ring

end GIB.Arc
end
