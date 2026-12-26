import Conjectures.Goldbach.SurplusAffineHingeMove.HBand
import Conjectures.Goldbach.SurplusAffineHingeMove.HPLow
import Mathlib.Algebra.Order.Field.GeomSum

/- Summation for the real-line movement modulus. Apply the geometric bound
   before passing to the Parseval limit. Finite summation in w therefore
   commutes with that limit without any uniformity assumption on w. -/
namespace NianAffineMove
noncomputable section
open Filter Finset
open scoped Topology

namespace Frame

def ratio : ℝ := (2:ℝ)^(-(1/40:ℝ))
lemma ratio_pos : 0 < ratio := by unfold ratio; positivity
lemma ratio_small : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma combine_factor (j : ℕ) (b : Bool) (h K : ℝ) :
    bill j b h * (K * ((2:ℝ)^(-(1/20:ℝ)))^j) =
      (2*K*gain b h) * ratio^j := by
  have he : ((2:ℝ)^(1/40:ℝ))^j * ((2:ℝ)^(-(1/20:ℝ)))^j = ratio^j := by
    rw [← mul_pow,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    unfold ratio
    norm_num
  unfold bill
  rw [← he]
  ring

lemma partial_bound {N s : ℕ} {S : Finset ℕ} {K : ℝ} (hk : 0 < K)
    (hn : 2 ≤ N) (hc : ∀ w ∈ S, w ≤ N ∧ 3 ≤ w.primeFactors.card)
    (hd : ∀ j : ℕ, (∑ w ∈ S, harmonic N s w * Real.sqrt (dyadicBlock (N^8) j w)) ≤
      K * ((2:ℝ)^(-(1/20:ℝ)))^j)
    (b : Bool) {h : ℝ} (hh : |h| ≤ 1) (J : ℕ) :
    (∑ w ∈ S, harmonic N s w * packet (profile (N^8) w b h) J)
     ≤ (2*K*gain b h) * (1-ratio)⁻¹ := by
  have hnn := Peel.gain_nn b h
  calc
    _ ≤ ∑ w ∈ S, harmonic N s w * (∑ j ∈ range J, bill j b h * Real.sqrt (dyadicBlock (N^8) j w)) := by
      refine sum_le_sum fun w hw => ?_
      exact mul_le_mul_of_nonneg_left (series_charge hn (hc w hw).1 (hc w hw).2 hh b J)
        (mul_nonneg (oddEuler_pos _).le (by positivity))
    _ = ∑ j ∈ range J, bill j b h * (∑ w ∈ S, harmonic N s w * Real.sqrt (dyadicBlock (N^8) j w)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
      ring
    _ ≤ ∑ j ∈ range J, bill j b h * (K*((2:ℝ)^(-(1/20:ℝ)))^j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd j) (bill_nonneg j b h)
    _ = (2*K*gain b h) * ∑ j ∈ range J, ratio^j := by simp_rw [combine_factor,mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu := geom_sum_Ico_le_of_lt_one (m:=0) (n:=J) ratio_pos.le ratio_small
      have he : Ico 0 J = range J := by ext i; simp
      simpa only [he,pow_zero,one_div] using hu

theorem high (inv : InvInput) (sin : SinInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (s : ℕ) (S : Finset ℕ) (b : Bool) (h : ℝ),
    1 ≤ s → (s:ℝ)^2 ≤ Real.log N → |h| ≤ 1 →
    (∀ w ∈ S, 1 ≤ w ∧ w ≤ N ∧ smooth N s w ∧ 3 ≤ w.primeFactors.card) →
    (∑ w ∈ S, harmonic N s w * ∫ t in (-4:ℝ)..4, swing b h (G N w) t) ≤ C * gain b h := by
  obtain ⟨K,hK,hD⟩ := harmonic_dyadic inv sin
  have hpos := sub_pos.mpr ratio_small
  refine ⟨128*K*(1-ratio)⁻¹, by positivity, ?_⟩
  filter_upwards [hD,eventually_ge_atTop 2] with N hd hn
  intro s S b h hs hs' hh hS
  have hpow : N ≤ N^8 := Nat.le_self_pow (by decide : 8 ≠ 0) _
  have hblock := hd s S hs hs' (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1,(hS w hw).2.2.1⟩) (N^8)
  have hc : ∀ w ∈ S, w ≤ N ∧ 3 ≤ w.primeFactors.card :=
    fun w hw => ⟨(hS w hw).2.1,(hS w hw).2.2.2⟩
  have ht : Tendsto (fun J : ℕ => ∑ w ∈ S, harmonic N s w * packet (profile (N^8) w b h) J)
       atTop (𝓝 (∑ w ∈ S, harmonic N s w * full (profile (N^8) w b h))) := by
    refine tendsto_finsetSum S fun w hw => Tendsto.const_mul _ ?_
    exact full_limit hn (hc w hw).1 (hc w hw).2 hh b
  have hf := le_of_tendsto ht (Eventually.of_forall
    (partial_bound hK hn hc (fun j => hblock j hpow) b hh))
  calc
    _ ≤ 64 * ∑ w ∈ S, harmonic N s w * full (profile (N^8) w b h) := by
      rw [mul_sum]
      refine sum_le_sum fun w hw => ?_
      rw [pull_integral (N:=N) (hc w hw).2,mul_left_comm (harmonic N s w) (64:ℝ)]
      have hnn : 0 ≤ harmonic N s w := mul_nonneg (oddEuler_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (l1_le_full (cont_profile ..)) hnn) (by norm_num)
    _ ≤ 64 * ((2*K*gain b h) * (1-ratio)⁻¹) := mul_le_mul_of_nonneg_left hf (by norm_num)
    _ = _ := by ring

end Frame

theorem integrated (inv : InvInput) (sin : SinInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (s : ℕ) (S : Finset ℕ) (b : Bool) (h : ℝ),
    1 ≤ s → (s:ℝ)^2 ≤ Real.log N → |h| ≤ 1 →
    (∀ w ∈ S, 1 ≤ w ∧ w ≤ N ∧ smooth N s w) →
    (∑ w ∈ S, harmonic N s w * ∫ t in (-4:ℝ)..4, swing b h (G N w) t) ≤ C * gain b h := by
  obtain ⟨C,hC,lo⟩ := integratedLow
  obtain ⟨D,hD,hi⟩ := Frame.high inv sin
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [lo,hi] with N hlow hhigh
  intro s S b h hs hs' hh hS
  let p := fun w : ℕ => w.primeFactors.card ≤ 2
  have hl := hlow s (S.filter p) b h hs hs' hh (fun w hw => by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hw
    obtain ⟨hm,hn,hc⟩ := hS w h₀
    exact ⟨hm,hn,hc,h₁⟩)
  have hu := hhigh s (S.filter (fun w => ¬ p w)) b h hs hs' hh (fun w hw => by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hw
    obtain ⟨hm,hn,hc⟩ := hS w h₀
    exact ⟨hm,hn,hc,Nat.lt_of_not_ge h₁⟩)
  rw [← sum_filter_add_sum_filter_not S p,add_mul]
  exact add_le_add hl hu

end
end NianAffineMove
