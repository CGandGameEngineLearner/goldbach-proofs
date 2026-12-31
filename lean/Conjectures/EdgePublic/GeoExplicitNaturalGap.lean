import Mathlib

noncomputable section

namespace X471

abbrev V := Fin 3 → ℝ
def sq (v : V) : ℝ := ∑ i, v i ^ 2
def d (v w : V) : ℝ := Real.sqrt (sq (v - w))

end X471

end

noncomputable section

namespace X471

def ctN : V := ![0,0,1]

def ctDot (v w : V) : ℝ := ∑ i, v i * w i

lemma ctN_sq : sq ctN = 1 := by simp [ctN, sq, Fin.sum_univ_succ]

lemma ct_ne {v : V} (hv : sq v = 1) (hne : ctN ≠ v) : 1 - v 2 ≠ 0 := by
  intro e
  have h : v 2 = 1 := by linarith
  simp [sq, Fin.sum_univ_succ, h] at hv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
  apply hne
  funext i
  fin_cases i <;> simp [ctN, h, h0, h1]

lemma ct_dist {v w : V} (hv : sq v = 1) (hw : sq w = 1) :
    d v w ^ 2 = 2 - 2 * ctDot v w := by
  rw [d, Real.sq_sqrt (show 0 ≤ sq (v - w) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [sq, ctDot, Pi.sub_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty] at *
  simp at *
  linarith

lemma ct_ref (x : V) (hx : sq x = 1) :
    ∃ R : V → V, R ctN = x ∧ (∀ v, sq (R v) = sq v) ∧
      ∀ v w, ctDot (R v) w = ctDot v (R w) := by
  by_cases h : ctN = x
  · exact ⟨id, h, fun _ => rfl, fun _ _ => rfl⟩
  have he := ct_ne hx h
  let u := ctN - x
  let c := fun v => ctDot u v / (1 - x 2)
  have hc (v) : c v * (1 - x 2) = ctDot u v := div_mul_cancel₀ _ he
  have hu : sq u = 2 * (1 - x 2) := by
    simp [u, ctN, sq, Fin.sum_univ_succ] at hx ⊢
    change x 0 ^ 2 + (x 1 ^ 2 + (1 - x 2) ^ 2) = 2 * (1 - x 2)
    linarith
  refine ⟨fun v => v - c v • u, ?_, ?_, ?_⟩
  · have hn : ctDot u ctN = 1 - x 2 := by simp [ctDot, u, ctN, Fin.sum_univ_succ]; rfl
    simp [c, hn, div_self he, u]
  · intro v
    calc
      _ = sq v - 2 * c v * ctDot u v + c v ^ 2 * sq u := by
        simp [sq, ctDot, Fin.sum_univ_succ]
        ring
      _ = _ := by rw [hu, ← hc]; ring
  · intro v w
    calc
      _ = ctDot v w - c v * ctDot u w := by
        simp [ctDot, Fin.sum_univ_succ]
        ring
      _ = ctDot v w - c w * ctDot u v := by rw [← hc, ← hc]; ring
      _ = _ := by
        simp [ctDot, Fin.sum_univ_succ]
        ring

def ctP (z : ℂ) : V :=
  ![2 * z.re / (1 + ‖z‖^2), 2 * z.im / (1 + ‖z‖^2), (1 - ‖z‖^2) / (1 + ‖z‖^2)]

def ctA (w : V) : ℂ := ⟨w 0 / (1 - w 2), -w 1 / (1 - w 2)⟩

lemma ctP_sq (z : ℂ) : sq (ctP z) = 1 := by
  simp [sq, ctP, Fin.sum_univ_succ]
  field_simp
  nlinarith [Complex.sq_norm_sub_sq_re z]

lemma ct_param (w : V) (hw : sq w = 1) (he : ctN ≠ w) :
    d ctN w ^ 2 * (1 + ‖ctA w‖^2) = 4 := by
  have hh := ct_ne hw he
  rw [ct_dist ctN_sq hw, Complex.sq_norm, Complex.normSq_apply]
  simp [ctDot, ctN, ctA, Fin.sum_univ_succ]
  simp [sq, Fin.sum_univ_succ] at hw
  field_simp
  linear_combination 2 * hw

lemma ct_id (z : ℂ) (w : V) (hw : sq w = 1) (he : ctN ≠ w) :
    d (ctP z) w ^ 2 * (1 + ‖z‖ ^ 2) = d ctN w ^ 2 * ‖1 - ctA w * z‖ ^ 2 := by
  have hh := ct_ne hw he
  have ha := ct_param w hw he
  rw [ct_dist ctN_sq hw] at ha
  have hn : ‖1 - ctA w * z‖ ^ 2 =
      1 - 2 * (ctA w * z).re + ‖ctA w‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [ct_dist (ctP_sq z) hw, ct_dist ctN_sq hw, hn]
  have hcalc : ctDot (ctP z) w * (1 + ‖z‖^2) =
      2 * z.re * w 0 + 2 * z.im * w 1 + (1 - ‖z‖^2) * w 2 := by
    simp [ctDot, ctP, Fin.sum_univ_succ]
    field_simp
    ring
  have hre : (1 - w 2) * (ctA w * z).re = w 0 * z.re + w 1 * z.im := by
    simp [ctA, Complex.mul_re]
    field_simp
    ring
  have hnw : ctDot ctN w = w 2 := by simp [ctN, ctDot, Fin.sum_univ_succ]
  rw [hnw] at ha ⊢
  linear_combination -2 * hcalc + 4 * hre - ‖z‖^2 * ha

theorem chart (x : V) (hx : sq x = 1) :
    ∃ (p : ℂ → V) (a : V → ℂ), (∀ z, sq (p z) = 1) ∧
    ∀ y : V, sq y = 1 → x ≠ y →
      (∀ z : ℂ, d (p z) y ^ 2 * (1 + ‖z‖ ^ 2) = d x y ^ 2 * ‖1 - a y * z‖ ^ 2) ∧
      d x y ^ 2 * (1 + ‖a y‖^2) = 4 := by
  obtain ⟨R, hn, hr, hd⟩ := ct_ref x hx
  refine ⟨fun z => R (ctP z), fun y => ctA (R y),
    fun z => (hr _).trans (ctP_sq z), ?_⟩
  intro y hy hxy
  have hw : sq (R y) = 1 := (hr _).trans hy
  have hdist (v : V) (hv : sq v = 1) : d (R v) y ^ 2 = d v (R y) ^ 2 := by
    rw [ct_dist ((hr v).trans hv) hy, ct_dist hv hw, hd]
  have hbase := hdist ctN ctN_sq
  rw [hn] at hbase
  have hne : ctN ≠ R y := by
    intro he
    apply hxy
    rw [← he, d, d, sub_self, Real.sq_sqrt (show 0 ≤ sq (x - y) from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbase
    have hs : sq (x - y) = 0 := by simpa [sq] using hbase
    apply sub_eq_zero.mp
    funext i
    have hb : (x - y) i ^ 2 ≤ sq (x - y) :=
      Finset.single_le_sum (f := fun j => (x - y) j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [hs] at hb
    exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
  rw [hbase]
  refine ⟨?_, ct_param _ hw hne⟩
  intro z
  rw [hdist _ (ctP_sq z)]
  exact ct_id z _ hw hne

end X471
end

namespace X471

theorem gap (I : Type) [Fintype I] (a : I → ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hi : Fintype.card I ≤ n)
    (h : ∀ z : ℂ, (∏ j, ‖1 - a j * z‖ ^ 2) ≤ (1 + ‖z‖ ^ 2) ^ Fintype.card I)
    (i : I) : 1 + ‖a i‖ ^ 2 ≤ 400 * (n : ℝ) := by
  classical
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  let R := (Real.sqrt n)⁻¹
  have hr : 0 < R := inv_pos.mpr hs
  let f := fun z : ℂ => ∏ j ∈ Finset.univ.erase i, (1 - a j * z)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  by_contra! bad
  have ha : 5 * Real.sqrt n < ‖a i‖ := by
    by_contra! hle
    have ht := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith
  have hc (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R)) : ‖f z‖ ≤ 1/2 := by
    rw [frontier_ball _ hr.ne',Metric.mem_sphere,dist_zero_right] at hz
    have hzn : ‖z‖ ^ 2 = (n : ℝ)⁻¹ := by rw [hz]; unfold R; rw [inv_pow,hsq]
    have hu : (1 + ‖z‖ ^ 2) ^ Fintype.card I < 3 := by
      calc
        _ ≤ (Real.exp (‖z‖ ^ 2)) ^ Fintype.card I :=
          pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
        _ ≤ Real.exp 1 := by
          rw [← Real.exp_nat_mul,Real.exp_le_exp,hzn,← div_eq_mul_inv]
          exact (div_le_one hn0).mpr (by exact_mod_cast hi)
        _ < 3 := Real.exp_one_lt_three
    have ht : 5 < ‖a i * z‖ := by
      rw [norm_mul,hz]
      unfold R
      rw [← div_eq_mul_inv,lt_div_iff₀ hs]
      exact ha
    have hb : 4 < ‖1 - a i * z‖ := by
      have hl := norm_sub_norm_le (a i * z) 1
      rw [norm_one,norm_sub_rev] at hl
      linarith
    have hp : (‖1 - a i * z‖ * ‖f z‖) ^ 2 < 3 := by
      unfold f
      rw [norm_prod, Finset.mul_prod_erase _ (fun j => ‖1 - a j * z‖) (Finset.mem_univ i),
        ← Finset.prod_pow]
      exact (h z).trans_lt hu
    by_contra! hfz
    have hc' := mul_lt_mul_of_pos_right hb (by linarith : 0 < ‖f z‖)
    nlinarith
  have h0 : ‖f 0‖ ≤ 1/2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf.diffContOnCl hc
      (subset_closure (Metric.mem_ball_self hr))
  norm_num [f] at h0

end X471

namespace X471

theorem logarithmic (I : Type) [Fintype I] (n : ℕ) (hn : 2 ≤ n) (hi : Fintype.card I ≤ n)
    (x : V) (y : I → V) (hx : sq x = 1) (hy : ∀ j, sq (y j) = 1)
    (hne : ∀ j, x ≠ y j)
    (hm : ∀ z : V, sq z = 1 → (∀ j, z ≠ y j) →
      (∑ j, -Real.log (d x (y j))) ≤ ∑ j, -Real.log (d z (y j)))
    (i : I) : 1 / (10 * Real.sqrt (n:ℝ)) ≤ d x (y i) := by
  classical
  obtain ⟨p, a, hp, hpa⟩ := chart x hx
  have hd (z : V) (j : I) (hz : z ≠ y j) : 0 < d z (y j) := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hz
    apply Real.sqrt_pos.mpr
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨l, Finset.mem_univ l, sq_pos_of_ne_zero (sub_ne_zero.mpr hl)⟩
  have hpx : 0 < ∏ j, d x (y j) := Finset.prod_pos fun j _ => hd x j (hne j)
  have hprod (z : ℂ) : (∏ j, d (p z) (y j)) ≤ ∏ j, d x (y j) := by
    by_cases hh : ∀ j, p z ≠ y j
    · have hpz : 0 < ∏ j, d (p z) (y j) := Finset.prod_pos fun j _ => hd (p z) j (hh j)
      apply (Real.log_le_log_iff hpz hpx).mp
      rw [Real.log_prod (fun j _ => (hd (p z) j (hh j)).ne'),
        Real.log_prod (fun j _ => (hd x j (hne j)).ne')]
      have hu := hm (p z) (hp z) hh
      simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hu
    · push Not at hh
      obtain ⟨j, hj⟩ := hh
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, d, sq])]
      exact hpx.le
  have hc (z : ℂ) :
      (∏ j, ‖1 - a (y j) * z‖ ^ 2) ≤ (1 + ‖z‖ ^ 2) ^ Fintype.card I := by
    have he := Finset.prod_congr (s₁ := Finset.univ) rfl
      (fun j _ => (hpa (y j) (hy j) (hne j)).1 z)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Finset.prod_pow, Finset.prod_pow] at he
    apply le_of_mul_le_mul_left _ (pow_pos hpx 2)
    rw [← he]
    have hpz : 0 ≤ ∏ j, d (p z) (y j) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpz (hprod z) 2) (by positivity)
  have hgap := gap I (fun j => a (y j)) n hn hi hc i
  have hb := mul_le_mul_of_nonneg_left hgap (sq_nonneg (d x (y i)))
  rw [(hpa (y i) (hy i) (hne i)).2] at hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ (by positivity : 0 < 10 * Real.sqrt (n:ℝ))]
  have hsq : 1 ^ 2 ≤ (d x (y i) * (10 * Real.sqrt (n:ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (hd x i (hne i)).le (by positivity))

end X471

namespace X471
open Finset

theorem row_min (n : ℕ) (k : ℝ → ℝ) (x : Fin n → V) (hx : ∀ i, sq (x i) = 1)
    (hi : Function.Injective x)
    (hm : ∀ y : Fin n → V, (∀ i, sq (y i) = 1) ∧ Function.Injective y →
      (∑ l, ∑ r, if l = r then (0:ℝ) else k (d (x l) (x r))) ≤
      ∑ l, ∑ r, if l = r then (0:ℝ) else k (d (y l) (y r)))
    (i : Fin n) (z : V) (hz : sq z = 1)
    (hne : ∀ j : ↥(univ.erase i), z ≠ x j) :
    (∑ j : ↥(univ.erase i), k (d (x i) (x j))) ≤ ∑ j : ↥(univ.erase i), k (d z (x j)) := by
  let y := Function.update x i z
  have yi : y i = z := Function.update_self ..
  have yj (j : Fin n) (h : j ≠ i) : y j = x j := Function.update_of_ne h ..
  have hz' (j : Fin n) (h : j ≠ i) : z ≠ x j :=
    hne ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  have hy : (∀ j, sq (y j) = 1) ∧ Function.Injective y := by
    constructor
    · intro j
      by_cases h : j = i
      · rwa [h,yi]
      · rw [yj _ h,hx]
    · intro l r he
      by_cases hl : l = i
      · by_contra hn
        subst l
        rw [yi,yj _ (Ne.symm hn)] at he
        exact hz' r (Ne.symm hn) he
      rw [yj _ hl] at he
      by_cases hr : r = i
      · rw [hr,yi] at he
        exact (hz' l hl he.symm).elim
      rw [yj _ hr] at he
      exact hi he
  have sym (a b : V) : d a b = d b a := by
    unfold d sq
    simp only [Pi.sub_apply]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  let J := univ.erase i
  let W := fun l r => if l = r then (0:ℝ) else k (d (x l) (x r))
  have cost (u : Fin n → V) (hu : ∀ j, j ≠ i → u j = x j) :
      (∑ l, ∑ r, if l = r then (0:ℝ) else k (d (u l) (u r))) =
      (∑ l ∈ J, ∑ r ∈ J, W l r) + (∑ j ∈ J, k (d (u i) (x j))) +
        (∑ j ∈ J, k (d (u i) (x j))) := by
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      have hli := (mem_erase.mp hl).1
      rw [← sum_erase_add _ _ (mem_univ i),ite_eq_right hli,hu l hli,sym (x l) (u i)]
      congr 1
      refine sum_congr rfl fun r hr => ?_
      rw [hu r (mem_erase.mp hr).1]
    · rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
      refine sum_congr rfl fun r hr => ?_
      have hri := (mem_erase.mp hr).1
      rw [ite_eq_right hri.symm,hu r hri]
  have h := hm y hy
  rw [cost x (fun _ _ => rfl),cost y yj,yi] at h
  change (∑ j ∈ J.attach, k (d (x i) (x j.val))) ≤ ∑ j ∈ J.attach, k (d z (x j.val))
  rw [sum_attach J (fun j => k (d (x i) (x j))),sum_attach J (fun j => k (d z (x j)))]
  linarith

end X471

namespace X471
open Filter Topology

noncomputable def remBall (a b v t : ℝ) : ℝ :=
  (2*v+t)^2 * (b+2*a) / (2*a^3*b*(a+b)^2) - 1/(2*a^3)

theorem remBallZero (a v : ℝ) (ha : 0 < a) :
    remBall a a v 0 = (3*v^2-a^2)/(2*a^5) := by
  unfold remBall
  field_simp
  ring

theorem remBallId (a b v t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : b^2 = a^2 + 2*v*t + t^2) :
    b⁻¹ = a⁻¹ - v*t/a^3 + t^2 * remBall a b v t := by
  have h0 : b-a = t*(2*v+t)/(a+b) := by
    apply (eq_div_iff (by positivity : a+b ≠ 0)).mpr
    nlinarith
  calc
    b⁻¹ = a⁻¹ - (b^2-a^2)/(2*a^3) + (b-a)^2 * (b+2*a)/(2*a^3*b) := by
      field_simp
      ring
    _ = _ := by
      rw [h0, hs]
      unfold remBall
      field_simp
      ring

noncomputable def slideBall (y : V) (i : Fin 3) (t : ℝ) : V :=
  fun j => y j + if j = i then t else 0

theorem slideBallZero (y : V) (i : Fin 3) : slideBall y i 0 = y := by
  funext j
  simp [slideBall]

theorem slideBallSq (y : V) (i : Fin 3) (t : ℝ) :
    sq (slideBall y i t) = sq y + 2*y i*t + t^2 := by
  fin_cases i <;> norm_num [sq, Fin.sum_univ_three, slideBall] <;> ring

theorem slideBallCont (y : V) (i : Fin 3) : Continuous (slideBall y i) := by
  refine continuous_pi fun j => ?_
  change Continuous (fun t : ℝ => y j + if j = i then t else 0)
  by_cases h : j = i
  · simp only [h, ite_true]
    exact continuous_const.add continuous_id
  · simp only [h, ite_false]
    exact continuous_const

theorem sqBallNonneg (y : V) : 0 ≤ sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqBallCont : Continuous sq := by unfold sq; fun_prop

theorem distBallCont (x : V) : Continuous (fun y : V => d y x) :=
  (sqBallCont.comp (continuous_id.sub continuous_const)).sqrt

theorem slideBallDist (x y : V) (i : Fin 3) (t : ℝ) :
    d (slideBall y i t) x ^ 2 = d y x ^ 2 + 2*(y i-x i)*t + t^2 := by
  have he : slideBall y i t - x = slideBall (y-x) i t := by
    funext j
    simp only [Pi.sub_apply, slideBall]
    ring
  rw [d, d, Real.sq_sqrt (sqBallNonneg _), Real.sq_sqrt (sqBallNonneg _), he, slideBallSq]
  rfl

noncomputable def potBall {I : Type} [Fintype I] (x : I → V) (y : V) : ℝ :=
  ∑ j, (d y (x j))⁻¹

theorem remBallCont (a v : ℝ) (ha : 0 < a) (b : ℝ → ℝ) (hb : Continuous b) (h : b 0 = a) :
    ContinuousAt (fun t => remBall a (b t) v t) 0 := by
  unfold remBall
  have hpos : 2 * a ^ 3 * b 0 * (a + b 0) ^ 2 ≠ 0 := by rw [h]; positivity
  fun_prop (disch := exact hpos)

theorem lineBall {I : Type} [Fintype I] (x : I → V) (y : V) (ε : ℝ)
    (hne : ∀ j, 0 < d y (x j))
    (hm : ∀ᶠ z in 𝓝 y, potBall x y - ε * sq y ≤ potBall x z - ε * sq z) (i : Fin 3) :
    ε ≤ ∑ j, (3*(y i-x j i)^2-d y (x j)^2)/(2*d y (x j)^5) := by
  let b (j : I) (t : ℝ) := d (slideBall y i t) (x j)
  let r (j : I) (t : ℝ) := remBall (d y (x j)) (b j t) (y i-x j i) t
  let R (t : ℝ) := ∑ j, r j t
  have hb (j : I) : Continuous (b j) := (distBallCont (x j)).comp (slideBallCont y i)
  have hb0 (j : I) : b j 0 = d y (x j) := by simp [b, slideBallZero]
  have hr (j : I) : ContinuousAt (r j) 0 :=
    remBallCont _ _ (hne j) _ (hb j) (hb0 j)
  have hc : Tendsto R (𝓝 0) (𝓝 (R 0)) :=
    tendsto_finsetSum (f := r) (a := fun j => r j 0) Finset.univ (fun j _ => hr j)
  have hsucc : Tendsto (slideBall y i) (𝓝 0) (𝓝 y) := by
    simpa only [slideBallZero] using (slideBallCont y i).tendsto 0
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, 0 < b j t :=
    eventually_all.mpr fun j => (hb j).continuousAt.eventually
      (lt_mem_nhds (show 0 < b j 0 by rw [hb0]; exact hne j))
  have hh := hpos.and (hsucc.eventually hm)
  have ht : Tendsto (fun t => -t) (𝓝 (0:ℝ)) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hR : 2 * ε ≤ R 0 + R 0 := by
    apply ge_of_tendsto ((hc.add (hc.comp ht)).mono_left (nhdsWithin_le_nhds
      (s := {(0:ℝ)}ᶜ)))
    filter_upwards [self_mem_nhdsWithin, (hh.and (ht.eventually hh)).filter_mono nhdsWithin_le_nhds]
      with t ht0 h
    change 2 * ε ≤ R t + R (-t)
    have eq : potBall x (slideBall y i t) + potBall x (slideBall y i (-t)) =
        2 * potBall x y + t^2 * (R t + R (-t)) := by
      unfold potBall R
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (b j t)⁻¹ + (b j (-t))⁻¹ = _
      rw [remBallId _ _ _ _ (hne j) (h.1.1 j) (slideBallDist _ _ _ _),
        remBallId _ _ _ _ (hne j) (h.2.1 j) (slideBallDist _ _ _ _)]
      unfold r
      ring
    have hp := h.1.2
    have hn := h.2.2
    rw [slideBallSq] at hp hn
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (show t ≠ 0 from ht0))
    linarith only [eq, hp, hn]
  have h0 : R 0 = ∑ j, (3*(y i-x j i)^2-d y (x j)^2)/(2*d y (x j)^5) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold r
    rw [hb0, remBallZero _ _ (hne j)]
  rw [← h0]
  linarith

theorem minContrBall {I : Type} [Fintype I] (x : I → V) (y : V) (ε : ℝ)
    (he : 0 < ε) (hne : ∀ j, 0 < d y (x j))
    (hm : ∀ᶠ z in 𝓝 y, potBall x y - ε * sq y ≤ potBall x z - ε * sq z) : False := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => lineBall x y ε hne hm i
  have heq (j : I) :
      (∑ i, (3*(y i-x j i)^2-d y (x j)^2)/(2*d y (x j)^5)) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d, Real.sq_sqrt (sqBallNonneg _)]
    simp [sq]
  rw [Finset.sum_comm, Finset.sum_eq_zero (fun j _ => heq j)] at hs
  exact (Finset.sum_pos (fun _ _ => he) (Finset.univ_nonempty (α := Fin 3))).not_ge hs

theorem compactBall : IsCompact {z : V | sq z ≤ 1} := by
  refine (isCompact_Icc (a := (fun _ : Fin 3 => (-1 : ℝ))) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le sqBallCont continuous_const) ?_
  intro y hy
  change sq y ≤ 1 at hy
  have h (i : Fin 3) : y i ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)) hy
  exact ⟨fun i => by change -1 ≤ y i; nlinarith [h i], fun i => by
    change y i ≤ 1
    nlinarith [h i]⟩

theorem neBall (y x : V) (h : y ≠ x) : 0 < d y x := by
  have hx : ∃ i, y i ≠ x i := by
    by_contra! he
    exact h (funext he)
  obtain ⟨i,hi⟩ := hx
  apply Real.sqrt_pos.mpr
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
    (Finset.single_le_sum (f := fun j => (y j - x j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

theorem ball (I : Type) [Fintype I] (x : I → V) (hx : ∀ j, sq (x j) = 1)
    (B : ℝ) (h : ∀ y : V, sq y = 1 → (∀ j, y ≠ x j) → B ≤ ∑ j, (d y (x j))⁻¹)
    (z : V) (hz : sq z < 1) : B ≤ ∑ j, (d z (x j))⁻¹ := by
  change B ≤ potBall x z
  by_contra! hbad
  let ε := (B - potBall x z) / 2
  have hε : 0 < ε := by unfold ε; linarith
  let m := (|B| + 1)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hcut : B < m⁻¹ := by
    unfold m
    rw [inv_inv]
    linarith [le_abs_self B]
  let T (y : V) := ∑ j, (max m (d y (x j)))⁻¹
  have hT : Continuous T := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.max (distBallCont (x j))).inv₀
      (fun y => (hm.trans_le (le_max_left m (d y (x j)))).ne')
  have raw (y : V) (hy : ∀ j, m < d y (x j)) : T y = potBall x y :=
    Finset.sum_congr rfl fun j _ => by rw [max_eq_right (hy j).le]
  have hzT : T z ≤ potBall x z := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hp := neBall z (x j) (fun he => hz.ne (he ▸ hx j))
    exact (inv_le_inv₀ (hm.trans_le (le_max_left _ _)) hp).mpr (le_max_right _ _)
  let F (y : V) := T y - ε * sq y
  have hF : Continuous F := hT.sub (continuous_const.mul sqBallCont)
  obtain ⟨y,hy,hmin⟩ := compactBall.exists_isMinOn ⟨z,hz.le⟩ hF.continuousOn
  change sq y ≤ 1 at hy
  have hyT : T y < B := by
    have hl : T y - ε * sq y ≤ T z - ε * sq z := hmin hz.le
    have hb : potBall x z + ε < B := by unfold ε; linarith
    nlinarith only [hl, hb, hzT, mul_nonneg hε.le (sqBallNonneg z),
      mul_le_of_le_one_right hε.le hy]
  have hycut (j : I) : m < d y (x j) := by
    by_contra! hd
    have hl : (max m (d y (x j)))⁻¹ ≤ T y := Finset.single_le_sum
      (f := fun i => (max m (d y (x i)))⁻¹)
      (fun i _ => inv_nonneg.mpr (hm.le.trans (le_max_left _ _))) (Finset.mem_univ j)
    rw [max_eq_left hd] at hl
    exact hyT.not_ge (hcut.le.trans hl)
  have hypos (j : I) : 0 < d y (x j) := hm.trans (hycut j)
  have hylt : sq y < 1 := by
    apply lt_of_le_of_ne hy
    intro hy1
    have hyne (j : I) : y ≠ x j := by
      intro e
      have hp := hypos j
      rw [e] at hp
      simp [d, sq] at hp
    exact hyT.not_ge ((raw y hycut).symm ▸ h y hy1 hyne)
  have hloc : ∀ᶠ u in 𝓝 y, F y ≤ F u := by
    have oh : ∀ᶠ u in 𝓝 y, sq u < 1 :=
      sqBallCont.continuousAt.eventually (gt_mem_nhds hylt)
    filter_upwards [oh] with u hu
    exact hmin (show u ∈ {z | sq z ≤ 1} from hu.le)
  have hnear : ∀ᶠ u in 𝓝 y, ∀ j, m < d u (x j) :=
    eventually_all.mpr fun j => (distBallCont (x j)).continuousAt.eventually (lt_mem_nhds (hycut j))
  apply minContrBall x y ε hε hypos
  filter_upwards [hloc, hnear] with u hu hnear'
  unfold F at hu
  rwa [raw y hycut, raw u hnear'] at hu

end X471

namespace X471

open Finset

theorem posD {v w : V} (h : v ≠ w) : 0 < d v w := by
  apply Real.sqrt_pos_of_pos
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)) (single_le_sum
    (f := fun i => (v i - w i)^2) (fun _ _ => sq_nonneg _) (mem_univ j))

theorem symD (v w : V) : d v w = d w v := by
  unfold d sq
  congr 1
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem diagD (v : V) : d v v = 0 := by simp [d, sq]

theorem squareD (v w : V) : d v w ^ 2 = sq (v-w) :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

end X471

namespace X471

open Finset

theorem inward_sq (x y : V) (hx : sq x = 1) (hy : sq y = 1) (t : ℝ) :
    d ((1-t) • x) y ^ 2 = (1-t)*d x y ^ 2 + t^2 := by
  rw [squareD, squareD]
  simp only [sq, Fin.sum_univ_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.univ_eq_empty, sum_empty, add_zero] at hx hy ⊢
  linear_combination (t^2-t) * hx + t * hy

theorem inward (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (x y : V) (hx : sq x = 1) (hy : sq y = 1) (hxy : x ≠ y) :
    t ≤ d ((1-t) • x) y ∧ (d ((1-t) • x) y)⁻¹ ≤ (1+2*t) * (d x y)⁻¹ := by
  have eq := inward_sq x y hx hy t
  have hd := posD hxy
  have ht1 : 0 ≤ 1 - t := by linarith
  have ht2 : 0 ≤ 1 - 2*t := by linarith
  have ha : 0 ≤ d ((1-t) • x) y := Real.sqrt_nonneg _
  have hb : t ≤ d ((1-t) • x) y := by
    nlinarith [mul_nonneg ht1 (sq_nonneg (d x y))]
  have hc : (1-t)*d x y ≤ d ((1-t) • x) y := by
    have hsq : (1-t)^2 ≤ 1-t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (d x y))]
  refine ⟨hb, ?_⟩
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (ht.trans_le hb) hd, one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+2*t))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hd.le (by nlinarith [mul_nonneg ht.le ht2])

end X471

namespace X471

open Finset

theorem coulomb (I : Type) [Fintype I] (n : ℕ) (hn : 2 ≤ n) (hi : Fintype.card I ≤ n)
    (x : V) (y : I → V) (hx : sq x = 1) (hy : ∀ j, sq (y j) = 1) (hne : ∀ j, x ≠ y j)
    (hm : ∀ z : V, sq z = 1 → (∀ j, z ≠ y j) →
      (∑ j, (d x (y j))⁻¹) ≤ ∑ j, (d z (y j))⁻¹) (i : I) :
    1 / (10 * Real.sqrt (n:ℝ)) ≤ d x (y i) := by
  classical
  let B := ∑ j, (d x (y j))⁻¹
  have h0 : sq (0 : V) < 1 := by simp [sq]
  have hB : B ≤ n := by
    have h := ball I y hy B hm 0 h0
    have hd (j : I) : d 0 (y j) = 1 := by
      rw [symD]
      simp [d, hy]
    simp only [hd, inv_one, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    exact h.trans (by exact_mod_cast hi)
  let R := Real.sqrt (n:ℝ)
  have hR2 : R ^ 2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hR : 1 ≤ R := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have hpos : 0 < R := by linarith
  let t := 1/(2*R)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  let z := (1-t) • x
  have hz : sq z < 1 := by
    have H : sq z = (1-t)^2 * sq x := by
      simp only [z, sq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [H, hx]
    nlinarith
  have hb := ball I y hy B hm z hz
  have inc (j : I) := inward t ht ht' x (y j) hx (hy j) (hne j)
  have h1 : (d z (y i))⁻¹ ≤ 2 * R := by
    have H := one_div_le_one_div_of_le ht (inc i).1
    simpa [z, t] using H
  have h2 : (∑ j ∈ univ.erase i, (d z (y j))⁻¹) ≤
      (1+2*t) * (∑ j ∈ univ.erase i, (d x (y j))⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (inc j).2
  have h3 : (∑ j ∈ univ.erase i, (d x (y j))⁻¹) + (d x (y i))⁻¹ = B :=
    sum_erase_add univ _ (mem_univ i)
  have h4 : 2 * t * B ≤ R := by
    calc
      _ ≤ 2 * t * n := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = R := by rw [← hR2]; unfold t; field_simp
  rw [← sum_erase_add univ (fun j => (d z (y j))⁻¹) (mem_univ i)] at hb
  have hd := posD (hne i)
  have h5 : (d x (y i))⁻¹ ≤ 10 * R := by
    linarith only [h1,h2,h3,h4,hb,hpos,congrArg (fun a : ℝ => 2 * t * a) h3,
      mul_nonneg ht.le (inv_nonneg.mpr hd.le)]
  rw [← one_div, div_le_iff₀ hd] at h5
  rw [div_le_iff₀ (by change 0 < 10*R; positivity), mul_comm]
  exact h5

end X471

theorem Conjectures.EdgePublic.GeoExplicitNaturalGap : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

∀ s : ℝ, s = 0 ∨ s = 1 → ∀ n : ℕ, 2 ≤ n → ∀ x, opt s n x →
 ∀ i j, i ≠ j → 1/(10*Real.sqrt (n:ℝ)) ≤ chord (x i) (x j))) := by
  classical
  intro X dot sphere chord good kernel cost opt s hs n hn x h i j hij
  let S := Finset.univ.erase i
  let y : ↥S → X471.V := fun l => x l.val
  have hx (l : Fin n) : X471.sq (x l) = 1 := by
    simpa only [sphere, dot, X471.sq, pow_two] using h.1.1 l
  have he (l : ↥S) : x i ≠ y l :=
    h.1.2.ne (Finset.mem_erase.mp l.property).1.symm
  have hS : Fintype.card ↥S ≤ n := by
    rw [Fintype.card_coe]
    simpa using S.card_le_univ
  have hm := X471.row_min n (kernel s) x hx h.1.2 (by
    intro v hv
    exact h.2 v ⟨(fun l => by
      simpa only [sphere, dot, X471.sq, pow_two] using hv.1 l), hv.2⟩) i
  let j' : ↥S := ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩
  rcases hs with rfl|rfl
  · refine X471.logarithmic ↥S n hn hS (x i) y (hx i) (fun l => hx l) he ?_ j'
    intro z hz hz'
    simpa only [kernel, lt_self_iff_false, ite_false, ite_true] using hm z hz hz'
  · refine X471.coulomb ↥S n hn hS (x i) y (hx i) (fun l => hx l) he ?_ j'
    intro z hz hz'
    simpa only [kernel, zero_lt_one, ite_true, Real.rpow_neg_one] using hm z hz hz'
