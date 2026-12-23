import Conjectures.CenterManuscripts.TreeDiameterRatio.Scale

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Filter Topology Finset

namespace TreeRatio
noncomputable section

variable {ρ C : ℝ}

def gapTerm (M m : ℕ) : ℝ :=
  1/((m:ℝ)+M+1) - 1/((m:ℝ)+M+2)

theorem gapTerm_nn (M m : ℕ) : 0 ≤ gapTerm M m := by
  unfold gapTerm
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem gapTerm_lower {M m : ℕ} (hM : 1 ≤ M) (hm : M ≤ m) :
    1 ≤ 12*(m:ℝ)^2*gapTerm M m := by
  have h0 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hh : (M:ℝ) ≤ m := by exact_mod_cast hm
  have he : gapTerm M m = 1/(((m:ℝ)+M+1)*((m:ℝ)+M+2)) := by
    unfold gapTerm
    field_simp
    ring
  rw [he,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul (show (m:ℝ)+M+1 ≤ 3*m by linarith)
    (show (m:ℝ)+M+2 ≤ 4*m by linarith) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem gapTerm_sum (M n : ℕ) :
    (∑ i ∈ range n, gapTerm M (n-(i+1))) ≤ 1/((M:ℝ)+1) := by
  have he : (∑ i ∈ range n, gapTerm M (n-(i+1))) = ∑ i ∈ range n, gapTerm M i := by
    simpa only [Nat.sub_sub,add_comm 1] using sum_range_reflect (gapTerm M) n
  rw [he]
  let f := fun i : ℕ => 1/((i:ℝ)+M+1)
  have hg (i : ℕ) : gapTerm M i = f i - f (i+1) := by
    unfold gapTerm f
    rw [Nat.cast_add,Nat.cast_one,show (i:ℝ)+1+M+1 = i+M+2 by ring]
  simp_rw [hg]
  have h := sum_range_sub f n
  rw [sum_sub_distrib] at h ⊢
  have h0 : f 0 = 1/((M:ℝ)+1) := by simp [f]
  linarith [show 0 ≤ f n by unfold f; positivity]

def longMass (ρ : ℝ) (m H : ℕ) := (longOdd m H : ℝ)*ρ^m

theorem long_le_free (h : Critical ρ) (m H : ℕ) : longMass ρ m H ≤ freeMass ρ m := by
  unfold longMass freeMass total
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (long_le m H)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))) (pow_nonneg h.pos.le _)

def excess (ρ C : ℝ) (n i : ℕ) : ℝ :=
  2*C^3*n * (Real.exp (-(1/(2*C))*z n) +
    12*C*Q ρ (middleOrder n) * gapTerm (middleOrder n) (n-(i+1)))

theorem excess_nn (h : Critical ρ) (hc : Estimates ρ C) (n i : ℕ) : 0 ≤ excess ρ C n i := by
  have hp : 0 < C := by linarith [hc.one]
  have hq := q_pos h (middleOrder n)
  have hg := gapTerm_nn (middleOrder n) (n-(i+1))
  unfold excess
  positivity

theorem long_error (h : Critical ρ) (hc : Estimates ρ C) {n : ℕ}
    (hn : 1 ≤ z n) (m : ℕ) :
    longMass ρ m (cutoff n) ≤ Real.exp (-(1/(2*C))*z n) +
      12*C*Q ρ (middleOrder n) * gapTerm (middleOrder n) m := by
  have hp : 0 < C := by linarith [hc.one]
  have hq := q_pos h (middleOrder n)
  have hg := gapTerm_nn (middleOrder n) m
  by_cases hm : m ≤ middleOrder n
  · exact (long_small h hc hn hm).trans (le_add_of_nonneg_right (by positivity))
  have h1 : 1 ≤ middleOrder n := by
    have hs : 1 ≤ scale n := by unfold z at hn; exact_mod_cast hn
    exact one_le_pow₀ hs
  have hu := (hc.fa m).trans (mul_le_mul_of_nonneg_left (q_dec h (le_of_not_ge hm)) hp.le)
  refine (long_le_free h m _).trans (le_add_of_nonneg_of_le (Real.exp_pos _).le ?_)
  have hv := le_mul_of_one_le_right (free_nn h m) (gapTerm_lower h1 (le_of_not_ge hm))
  linarith only [hv,mul_le_mul_of_nonneg_right hu hg]

theorem middle_limit (h : Critical ρ) :
    Tendsto (fun n : ℕ => (n:ℝ)*Q ρ (middleOrder n) * (1/((middleOrder n:ℝ)+1)))
      atTop (𝓝 0) := by
  have hm : 0 < sMass ρ := by linarith [sMass_ge h]
  have ht : Tendsto (fun n => ((2:ℝ)^14*sMass ρ) / z n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop z_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact .of_forall fun n => by have := q_pos h (middleOrder n); positivity
  filter_upwards [z_tend.eventually (eventually_ge_atTop 1)] with n hn
  have hq := q_pos h (middleOrder n)
  have hz : 0 < z n := by linarith
  have hu := q_hi h (middleOrder n)
  have hv := (mul_le_mul_of_nonneg_left (z_sqrt hn).1 hq.le).trans hu
  have he : (middleOrder n:ℝ) = z n^10 := by simp [middleOrder,z]
  rw [he,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hz]
  have h1 := mul_le_mul_of_nonneg_right (z_high n hn)
    (show 0 ≤ Q ρ (middleOrder n) * z n by positivity)
  have h2 := mul_le_mul_of_nonneg_right hv (show 0 ≤ (2:ℝ)^14 * z n^10 by positivity)
  linarith only [h1,h2,hm]

theorem excess_limit (h : Critical ρ) (hc : Estimates ρ C) :
    Tendsto (fun n => ∑ i ∈ range n, excess ρ C n i) atTop (𝓝 0) := by
  have hp : 0 < C := by linarith [hc.one]
  have ht := ((exp_decay 2 (show 0 < 1/(2*C) by positivity)).add
    ((middle_limit h).const_mul (12*C))).const_mul (2*C^3)
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => sum_nonneg (fun i _ => excess_nn h hc n i)) ?_
  intro n
  have hq := q_pos h (middleOrder n)
  simp only [excess,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (gapTerm_sum (middleOrder n) n)
    (show 0 ≤ 2*C^3*(n:ℝ)*(12*C*Q ρ (middleOrder n)) by positivity)
  linarith only [h1]

theorem dominate (h : Critical ρ) (hc : Estimates ρ C) :
    ∀ᶠ n in atTop, ∀ i ∈ range n,
      raw cutoff n i ≤ (4*C^3)*weight ρ i + excess ρ C n i := by
  filter_upwards [hc.fb,total_pos,z_tend.eventually (eventually_ge_atTop 1)] with n hn hp hz
  intro i hi
  let k := i+1
  let m := n-k
  have hk : k ≤ n := mem_range.mp hi
  have hmk : k+m=n := Nat.add_sub_of_le hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by have := mem_range.mp hi; omega)
  have hc' : 0<C := by linarith [hc.one]
  have hρ := h.pos
  have hf : 0 < freeMass ρ n := mul_pos hp (pow_pos h.pos n)
  have eq : raw cutoff n i * freeMass ρ n = mass ρ k * longMass ρ m (cutoff n) := by
    change ((rn k:ℝ)*longOdd m (cutoff n)/total n)*(total n *ρ^n) =
      ((rn k:ℝ)*ρ^k)*((longOdd m (cutoff n):ℝ)*ρ^m)
    have he : ρ^k * ρ^m = ρ^n := by rw [← pow_add,hmk]
    rw [← he]
    field_simp
  have near (j : ℕ) (hj : 2*j ≤ n) :
      Q ρ (n-j) ≤ C*(C*((n:ℝ)^2*freeMass ρ n)) :=
    (q_near h hj).trans (mul_le_mul hc.avg hn (q_pos h n).le hc'.le)
  by_cases hb : 2*k ≤ n
  · have hnm : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by omega)
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hnm 2
    have hu := (hc.fa m).trans (mul_le_mul_of_nonneg_left (near k hb) hc'.le)
    have hm : freeMass ρ m ≤ 4*C^3*freeMass ρ n := by
      apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
      linarith only [mul_le_mul_of_nonneg_right hs (free_nn h m),hu]
    refine le_add_of_le_of_nonneg ?_ (excess_nn h hc n i)
    apply le_of_mul_le_mul_right _ hf
    rw [eq]
    change _ ≤ 4*C^3*mass ρ k*freeMass ρ n
    exact (mul_le_mul_of_nonneg_left ((long_le_free h m _).trans hm)
      (mass_nonneg h k)).trans (le_of_eq (by ring))
  · have hnk : (n:ℝ) ≤ 2*k := by exact_mod_cast (show n ≤ 2*k by omega)
    have hq := near m (by omega)
    rw [show n-m=k by omega] at hq
    have hu := (hc.ra k).trans (mul_le_mul_of_nonneg_left hq hc'.le)
    have hm : mass ρ k ≤ 2*C^3*n*freeMass ρ n := by
      apply le_of_mul_le_mul_left _ hn'
      linarith only [mul_le_mul_of_nonneg_right hnk (mass_nonneg h k),hu]
    refine le_add_of_nonneg_of_le (by unfold weight; positivity) ?_
    apply le_of_mul_le_mul_right _ hf
    rw [eq]
    refine (mul_le_mul hm (long_error h hc hz m) (by unfold longMass; positivity)
      (by positivity)).trans (le_of_eq ?_)
    unfold excess m k
    ring

end
end TreeRatio
