import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecTerm

noncomputable section
namespace GSQ
open CQ

variable {n k : ℕ} {β : ℝ} {P : ℕ → ℝ → ℝ}

lemma spec_gaussian (hn : 2 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 2*n)
    (hb : 1 < β) (hb' : β < 201/100) :
    legKernelH (2*n) k ≤ (54:ℝ)^β * (n:ℝ)^β * sob β k := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hkp : (1:ℝ) ≤ k := by exact_mod_cast hk
  let y := (k:ℝ)^2 / (6*n)
  let u := 1+(k:ℝ)*((k:ℝ)+1)
  have hy : 0 ≤ y := by unfold y; positivity
  have hu : 0 < u := by unfold u; positivity
  have he : legKernelH (2*n) k ≤ Real.exp (-y) := by
    apply ((legKernelH_bounds (2*n) k).2.2.2 hk').2.trans
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    push_cast
    linarith
  have hu' : u ≤ 54*(n:ℝ) * Real.exp (y/3) := by
    calc
      _ ≤ 3*(k:ℝ)^2 := by unfold u; nlinarith
      _ = 54*(n:ℝ) * (y/3) := by unfold y; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y/3)]) (by positivity)
  have hs : u^β ≤ (54:ℝ)^β * (n:ℝ)^β * Real.exp y := by
    have h := Real.rpow_le_rpow hu.le hu' (by linarith : 0 ≤ β)
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity)
      (by positivity),← Real.exp_mul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith)
  change legKernelH _ _ ≤ _ * u^(-β)
  rw [Real.rpow_neg hu.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ Real.exp (-y) * ((54:ℝ)^β * (n:ℝ)^β * Real.exp y) :=
      mul_le_mul he hs (by positivity) (by positivity)
    _ = _ := by rw [Real.exp_neg]; field_simp

lemma spec_trace (h : Leg P) (x : Fin n → Y) (hn : 2 ≤ n) :
    1 ≤ ∑ l ∈ Finset.range (2*n),
      (2*(l:ℝ)+3) * legKernelH (2*n) (l+1) * quad (Z P (l+1)) x (fun _ => 1/(n:ℝ)) := by
  let w : Fin n → ℝ := fun _ => 1/(n:ℝ)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : (∑ i, w i) = 1 := by simp [w,hp.ne']
  have hh := h.trace x w n
  have he := h.expand_quad x w (2*n)
  rw [hw,one_pow] at he hh
  push_cast at he
  have hq : 0 ≤ quad (CQ.bump (2*n)) x w :=
    nonneg_of_mul_nonneg_right (zero_le_one.trans hh) hp
  dsimp [w] at he hh hq
  linarith only [he,hh,hq]

lemma spec_lower (h : Leg P) (x : Fin n → Y) (hn : 2 ≤ n)
    (hb : 1 < β) (hb' : β < 201/100)
    (hs : Summable (equalTerm β P x)) :
    (54:ℝ)^(-β) ≤ (∑' l, equalTerm β P x l) * (n:ℝ)^β := by
  have hc := spec_trace h x hn
  have he : 1 ≤ (54:ℝ)^β * (n:ℝ)^β *
      (∑ l ∈ Finset.range (2*n), equalTerm β P x l) := by
    rw [Finset.mul_sum]
    apply hc.trans
    apply Finset.sum_le_sum
    intro l hl
    have hk : l+1 ≤ 2*n := Finset.mem_range.mp hl
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (spec_gaussian hn (by omega : 1 ≤ l+1) hk hb hb')
        (by positivity : 0 ≤ 2*(l:ℝ)+3)) (h.psd _ _ _))
    unfold equalTerm
    exact le_of_eq (by ring)
  have ha := he.trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun i _ => equal_nn h β x i)) (by positivity))
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 54),← one_div]
  exact (div_le_iff₀ (by positivity)).mpr (ha.trans_eq (by ring))

end GSQ
