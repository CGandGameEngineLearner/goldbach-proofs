import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.TriangleLogSaving.Fb08.Denominators
import Conjectures.TriangleLogSaving.Fb08.Sampling
import Conjectures.TriangleLogSaving.Fb08.FourierMeans

noncomputable section
namespace FB08
open Filter Finset
open scoped Classical

section
variable {N : ℕ} [NeZero N]

private theorem energy_adjoint (R : Finset (ZMod N)) (a b : ZMod N → ℝ) :
    (∑ t, a t * ∑ r ∈ R, b (t+r)) = ∑ u, b u * ∑ r ∈ R, a (u-r) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun t => ?_
  change a t * b (t+r) = b (t+r) * a (t+r-r)
  rw [add_sub_cancel_right, mul_comm]

private theorem energy_fibres (d : ℕ) (a : ZMod N → ℝ) (t : ZMod N) :
    (∑ r ∈ rats N d, ∑ s ∈ rats N d, a (t+r-s)) =
      ∑ z ∈ rats N (d^2), (mult N d z:ℝ) * a (t+z) := by
  let Y := rats N d ×ˢ rats N d
  have hm : ∀ w ∈ Y, w.1 - w.2 ∈ rats N (d^2) := fun _ hw =>
    mem_rats.mpr (rats_sub_order (mem_product.mp hw).1 (mem_product.mp hw).2)
  calc
    _ = ∑ w ∈ Y, a (t + (w.1 - w.2)) := by
      rw [sum_product]
      simp only [add_sub_assoc]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = ∑ _w ∈ Y with _w.1 - _w.2 = z, a (t+z) := by
          refine sum_congr rfl fun w hw => ?_
          rw [(mem_filter.mp hw).2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

private theorem energy_pair (d : ℕ) (a : ZMod N → ℝ) (U S : ℝ)
    (hu : 0 ≤ U) (hs : 0 ≤ S) (ha : ∀ t, 0 ≤ a t) (hau : ∀ t, a t ≤ U^2)
    (ht : ∀ t, (∑ z ∈ rats N (d^2), a (t+z)) ≤ S^2) (t : ZMod N) :
    (∑ r ∈ rats N d, ∑ s ∈ rats N d, a (t+r-s)) ≤
      (d:ℝ)^2 * (1 + Real.log ((d:ℝ)^2))^8 * U * S := by
  rw [energy_fibres]
  have hm : (∑ z ∈ rats N (d^2), (mult N d z:ℝ)^2) ≤
        (d:ℝ)^4 * (1 + Real.log ((d:ℝ)^2))^16 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
      (mult_energy N d)
  have ha' : (∑ z ∈ rats N (d^2), (a (t+z))^2) ≤ U^2 * S^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht t) (sq_nonneg U))
    rw [mul_sum]
    exact sum_le_sum fun z _ => by
      rw [sq (a _)]
      exact mul_le_mul_of_nonneg_right (hau _) (ha _)
  apply (sq_le_sq₀ (sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (ha _))
    (by positivity)).mp
  refine le_trans (sum_mul_sq_le_sq_mul_sq _ (fun z => (mult N d z:ℝ)) (fun z => a (t+z))) ?_
  refine le_trans (mul_le_mul hm ha' (by exact sum_nonneg fun z _ => sq_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

private theorem energy_walk (d : ℕ) (a : ZMod N → ℝ) (U S M : ℝ)
    (hu : 0 ≤ U) (hs : 0 ≤ S) (ha : ∀ t, 0 ≤ a t) (hau : ∀ t, a t ≤ U^2)
    (ham : (∑ t, a t) ≤ M)
    (ht : ∀ t, (∑ z ∈ rats N (d^2), a (t+z)) ≤ S^2) :
    (∑ u, (∑ s ∈ rats N d, a (u-s))^2) ≤
      M * ((d:ℝ)^2 * (1 + Real.log ((d:ℝ)^2))^8 * U * S) := by
  let J := fun u => ∑ s ∈ rats N d, a (u-s)
  calc
    _ = ∑ u, J u * ∑ s ∈ rats N d, a (u-s) := by simp only [J, sq]
    _ = ∑ t, a t * ∑ r ∈ rats N d, J (t+r) := (energy_adjoint _ _ _).symm
    _ ≤ _ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ham (by positivity))
      rw [sum_mul]
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (energy_pair d a U S hu hs ha hau ht t) (ha t)

private theorem energy_small (d : ℕ) (a b : ZMod N → ℝ) (U V S M : ℝ)
    (hu : 0 ≤ U) (hs : 0 ≤ S) (ha : ∀ t, 0 ≤ a t) (hau : ∀ t, a t ≤ U^2)
    (hbv : ∀ u, (b u)^2 ≤ V^2)
    (ham : (∑ t, a t) ≤ M) (hbm : (∑ u, (b u)^2) ≤ M)
    (ht : ∀ t, (∑ z ∈ rats N (d^2), a (t+z)) ≤ S^2) :
    (∑ t, a t * ∑ r ∈ rats N d, (b (t+r))^2)^2 ≤
      M * (V^2 * (M * ((d:ℝ)^2 * (1 + Real.log ((d:ℝ)^2))^8 * U * S))) := by
  let J := fun u => ∑ s ∈ rats N d, a (u-s)
  have hM : 0 ≤ M := (sum_nonneg fun u _ => sq_nonneg _).trans hbm
  have h : (∑ u, (b u * J u)^2) ≤
      V^2 * (M * ((d:ℝ)^2 * (1 + Real.log ((d:ℝ)^2))^8 * U * S)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_walk d a U S M hu hs ha hau ham ht)
      (sq_nonneg V))
    rw [mul_sum]
    exact sum_le_sum fun u _ => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hbv _) (sq_nonneg (J u))
  rw [energy_adjoint (rats N d) a (fun u => (b u)^2)]
  calc
    _ = (∑ u, b u * (b u * J u))^2 := by simp only [J, sq, mul_assoc]
    _ ≤ _ := le_trans (sum_mul_sq_le_sq_mul_sq _ b (fun u => b u * J u))
      (mul_le_mul hbm h (sum_nonneg fun u _ => sq_nonneg _) hM)

end

private theorem energy_amp_sq {X : ℕ} {c : ℝ} {v : ℕ → ℝ} (hv : ampCond X v c) :
    (∑ j ∈ Icc 1 (2*X), (v j)^2) ≤ 2*c^2*(X:ℝ) := by
  calc
    _ ≤ ∑ _j ∈ Icc 1 (2*X), c^2 := by
      exact sum_le_sum fun j hj => sq_le_sq.mpr ((hv _ hj).trans (le_abs_self c))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem energy_d_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ D X := by
  rw [D, Nat.le_nthRoot_iff (by decide : 4 ≠ 0), one_pow]
  omega

private theorem energy_d_four (X : ℕ) : ((D X:ℝ)^2)^2 ≤ 2*(X:ℝ) := by
  have h : (D X)^4 ≤ 2*X := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  rw [← pow_mul]
  exact_mod_cast h

private theorem energy_d_half (X : ℕ) : (D X:ℝ)^2 ≤ 2 * (X:ℝ)^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  refine le_trans (energy_d_four X) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg X)

private theorem energy_sieve {N X : ℕ} [NeZero N] {c : ℝ} {p : ℕ → ℝ}
    (hX : 1 ≤ X) (hp : ampCond X p c) (t : ZMod N) :
    (∑ z ∈ rats N ((D X)^2), ‖ft X p (t+z)‖^2) ≤ (3*c*(X:ℝ))^2 := by
  have hd : 1 ≤ D X ^ 2 := one_le_pow₀ (energy_d_pos hX)
  refine le_trans (shifted_sieve N X _ hX hd p t) ?_
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul (add_le_add_right (energy_d_four X) ((2:ℝ)*X))
    (energy_amp_sq hp) (by exact sum_nonneg fun j _ => sq_nonneg _) (by positivity)) ?_
  nlinarith only [sq_nonneg (c*(X:ℝ))]

private theorem energy_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧
      96*c^5 * (1 + Real.log ((D X:ℝ)^2))^8 ≤ (X:ℝ)^(4/100:ℝ) ∧
      8*c^2 ≤ (X:ℝ)^(1/100:ℝ) := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (((isLittleO_log_rpow_rpow_atTop (8:ℕ) (show (0:ℝ) < 4/100 by norm_num)).const_mul_left
    (96*c^5*2^8)).comp_tendsto ht).eventuallyLE
  have h₂ := ((tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).comp ht).eventually
    (eventually_ge_atTop (8*c^2))
  have h₃ := (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (2:ℕ), h₁, h₂, h₃] with X hX hm hb hl
  refine ⟨hX, ?_, hb⟩
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hd : (1:ℝ) ≤ (D X:ℝ)^2 := by
    have hda : (1:ℝ) ≤ D X := by exact_mod_cast energy_d_pos (show 1 ≤ X by omega)
    exact one_le_pow₀ hda
  have he : (D X:ℝ)^2 ≤ X := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq (X:ℝ)]
    exact (energy_d_four X).trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  have hlog : 1 + Real.log ((D X:ℝ)^2) ≤ 2 * Real.log X := by
    change 1 ≤ Real.log (X:ℝ) at hl
    rw [two_mul]
    exact add_le_add hl (Real.log_le_log (lt_of_lt_of_le zero_lt_one hd) he)
  have hnonneg : 0 ≤ 1 + Real.log ((D X:ℝ)^2) := add_nonneg zero_le_one (Real.log_nonneg hd)
  change ‖96*c^5*2^8 * (Real.log (X:ℝ))^((8:ℕ):ℝ)‖ ≤ ‖(X:ℝ)^(4/100:ℝ)‖ at hm
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hm
  calc
    _ ≤ 96*c^5 * (2*Real.log X)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hlog 8) (by positivity)
    _ = _ := by rw [mul_pow, ← mul_assoc]
    _ ≤ _ := hm

private theorem energy_large_cost {x d c n : ℝ}
    (hx : 0 < x) (hn : 0 ≤ n)
    (hd : d^2 ≤ 2*x^(1/2:ℝ)) (h : 8*c^2 ≤ x^(1/100:ℝ)) :
    n * (2*c^2*x) * (d^2 * (x^(74/100:ℝ))^2) ≤ n * x^(299/100:ℝ) / 2 := by
  have he : x^(299/100:ℝ) =
      x^(1/100:ℝ) * x * x^(1/2:ℝ) * x^(74/100:ℝ) * x^(74/100:ℝ) := by
    rw [show (299/100:ℝ) = 1/100 + 1 + 1/2 + 74/100 + 74/100 by norm_num]
    simp only [Real.rpow_add hx, Real.rpow_one]
  calc
    _ ≤ n * (2*c^2*x) * (2*x^(1/2:ℝ) * (x^(74/100:ℝ))^2) := by gcongr
    _ = n/2 * (8*c^2) * (x * x^(1/2:ℝ) * (x^(74/100:ℝ))^2) := by ring
    _ ≤ n/2 * x^(1/100:ℝ) * (x * x^(1/2:ℝ) * (x^(74/100:ℝ))^2) := by gcongr
    _ = _ := by rw [he]; ring

private theorem energy_small_cost {x d c n : ℝ}
    (hx : 0 < x) (hn : 0 ≤ n) (hc : 0 < c)
    (hd : d^2 ≤ 2*x^(1/2:ℝ))
    (h : 96*c^5 * (1 + Real.log (d^2))^8 ≤ x^(4/100:ℝ)) :
    n * (2*c^2*x) * ((x^(76/100:ℝ))^2 * (n * (2*c^2*x) *
        (d^2 * (1 + Real.log (d^2))^8 * x^(92/100:ℝ) * (3*c*x)))) ≤
      (n * x^(299/100:ℝ) / 2)^2 := by
  have he : (x^(299/100:ℝ))^2 =
      x^(4/100:ℝ) * x * x * x * x^(1/2:ℝ) * x^(92/100:ℝ) * x^(76/100:ℝ) * x^(76/100:ℝ) := by
    rw [sq, ← Real.rpow_add hx,
      show (299/100:ℝ) + 299/100 = 4/100 + 1 + 1 + 1 + 1/2 + 92/100 + 76/100 + 76/100 by norm_num]
    simp only [Real.rpow_add hx, Real.rpow_one]
  calc
    _ ≤ n * (2*c^2*x) * ((x^(76/100:ℝ))^2 * (n * (2*c^2*x) *
        (2*x^(1/2:ℝ) * (1 + Real.log (d^2))^8 * x^(92/100:ℝ) * (3*c*x)))) := by gcongr
    _ = (n^2/4 * (x^3 * x^(1/2:ℝ) * x^(92/100:ℝ) * (x^(76/100:ℝ))^2)) *
        (96*c^5 * (1 + Real.log (d^2))^8) := by ring
    _ ≤ (n^2/4 * (x^3 * x^(1/2:ℝ) * x^(92/100:ℝ) * (x^(76/100:ℝ))^2)) *
        x^(4/100:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [div_pow, mul_pow, he]; ring

private theorem energy_split {N : ℕ} [NeZero N] (d : ℕ) (p v : ZMod N → ℝ)
    (U V T S M B : ℝ) (hU : 0 ≤ U) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hp : ∀ t, 0 ≤ p t) (hV : ∀ t, (v t)^2 ≤ V^2)
    (hpm : (∑ t, (p t)^2) ≤ M) (hvm : (∑ t, (v t)^2) ≤ M)
    (ht : ∀ t, (∑ z ∈ rats N (d^2), (p (t+z))^2) ≤ S^2)
    (hbig : ∀ t, U < p t → ∀ r ∈ rats N d, (v (t+r))^2 ≤ T^2)
    (h₁ : M * (V^2 * (M * ((d:ℝ)^2 * (1 + Real.log ((d:ℝ)^2))^8 * U * S))) ≤ B^2)
    (h₂ : M * ((d:ℝ)^2 * T^2) ≤ B) :
    (∑ t, (p t)^2 * ∑ r ∈ rats N d, (v (t+r))^2) ≤ B + B := by
  let a := fun t => if p t ≤ U then (p t)^2 else 0
  have ha (t) : 0 ≤ a t := by
    unfold a
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hap (t) : a t ≤ (p t)^2 := by
    unfold a
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hau (t) : a t ≤ U^2 := by
    unfold a
    split
    · exact pow_le_pow_left₀ (hp t) (by assumption) 2
    · exact sq_nonneg _
  have haM := le_trans (sum_le_sum (s := univ) fun t _ => hap t) hpm
  have hat (t) := le_trans (sum_le_sum (s := rats N (d^2)) fun z _ => hap (t+z)) (ht t)
  have hs := (energy_small d a v U V S M hU hS ha hau hV haM hvm hat).trans h₁
  have hs' := (sq_le_sq₀ (sum_nonneg fun t _ => mul_nonneg (ha t)
    (sum_nonneg fun r _ => sq_nonneg _)) hB).mp hs
  calc
    _ ≤ (∑ t, a t * ∑ r ∈ rats N d, (v (t+r))^2) +
        ∑ t, (p t)^2 * ((d:ℝ)^2 * T^2) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases h : p t ≤ U
      · rw [show a t = (p t)^2 from ite_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [show a t = 0 from ite_eq_right h, zero_mul, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc
          _ ≤ ∑ _r ∈ rats N d, T^2 := sum_le_sum (hbig t (lt_of_not_ge h))
          _ = ((rats N d).card:ℝ) * T^2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast rats_card N d) (sq_nonneg _)
    _ ≤ _ := by
      refine add_le_add hs' ?_
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hpm (by positivity)).trans h₂

theorem energy_bound (C : ℝ) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ p v : ℕ → ℝ, ampCond X p C → ampCond X v C → PeakControl X p v →
    ∀ (N : ℕ) [NeZero N], 4*X < N →
      corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ) := by
  filter_upwards [energy_eventually C hc] with X h
  obtain ⟨hX,hsmall,hlarge⟩ := h
  intro p v hp hv hpeak N inst hN
  have hx : 1 ≤ X := by omega
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
  have hm (w : ℕ → ℝ) (hw : ampCond X w C) :
      (∑ t : ZMod N, ‖ft X w t‖^2) ≤ (N:ℝ) * (2*C^2*(X:ℝ)) := by
    rw [ft_parseval N X hN w]
    exact mul_le_mul_of_nonneg_left (energy_amp_sq hw) (Nat.cast_nonneg N)
  have hs (t : ZMod N) (hpt : (X:ℝ)^(92/100:ℝ) < ‖ft X p t‖) :
      ∀ r ∈ rats N (D X), ‖ft X v (t+r)‖^2 ≤ ((X:ℝ)^(74/100:ℝ))^2 := by
    intro r hr
    obtain ⟨a,q,hq,hqD,hf⟩ := ft_add_rat r (mem_rats.mp hr)
    rw [hf]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpeak.2 (ang t) hpt a q hq hqD) 2
  have ht (u : ZMod N) : ‖ft X v u‖^2 ≤ ((X:ℝ)^(76/100:ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hpeak.1 (ang u)) 2
  calc
    _ ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ) / 2 + (N:ℝ) * (X:ℝ)^(299/100:ℝ) / 2 :=
      energy_split (D X) (fun t : ZMod N => ‖ft X p t‖) (fun t => ‖ft X v t‖)
        ((X:ℝ)^(92/100:ℝ)) ((X:ℝ)^(76/100:ℝ)) ((X:ℝ)^(74/100:ℝ)) (3*C*(X:ℝ))
        ((N:ℝ) * (2*C^2*(X:ℝ))) _ (by positivity) (by positivity) (by positivity)
        (fun t => norm_nonneg _) ht (hm p hp) (hm v hv) (energy_sieve hx hp) hs
        (energy_small_cost hx' (Nat.cast_nonneg N) hc (energy_d_half X) hsmall)
        (energy_large_cost hx' (Nat.cast_nonneg N) (energy_d_half X) hlarge)
    _ = _ := by ring

end FB08
end
