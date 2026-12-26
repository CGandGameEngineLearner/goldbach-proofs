import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

private def Law66 (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ h : ℕ, (∀ x ∈ Finset.range (3^h), 0 ≤ P h x) ∧
    (∑ x ∈ Finset.range (3^h), P h x) = 1 ∧
    (∀ x ∈ Finset.range (3^h), P h x = ∑ j ∈ Finset.range 3, P (h+1) (x + j*3^h))

private def Diff66 (h a b : ℕ) := (a + 3^h - b) % (3^h)
private noncomputable def Auto66 (R : ℕ → ℕ → ℝ) (h x : ℕ) :=
    ∑ a ∈ Finset.range (3^h), ∑ b ∈ Finset.range (3^h),
      if Diff66 h a b = x then R h a * R h b else 0
private def Origin66 (R : ℕ → ℕ → ℝ) : Prop :=
  ∀ h : ℕ, 1 / ((h : ℝ) + 1) ≤ R h 0
private def Bulk66 (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (h : ℕ) (A : Finset ℕ),
    A ⊆ Finset.range (3 ^ h) → (A.card : ℝ) ≤ δ * (3 : ℝ)^h → (∑ x ∈ A, P h x) < ε
private def Thin66 (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ h : ℕ, N ≤ h →
    (∀ x ∈ Finset.range (3 ^ h), P h x < ε) ∧
    (((((Finset.range (3 ^ h)).filter (fun x => 0 < P h x)).card : ℝ)) < ε * (3 : ℝ)^h)
private noncomputable def Phase66 (h k x : ℕ) :=
  2 * Real.pi * (k : ℝ) * (x : ℝ) / (3 : ℝ)^h
private noncomputable def K66 (P : ℕ → ℕ → ℝ) (h k : ℕ) :=
  ∑ x ∈ Finset.range (3^h), P h x * Real.cos (Phase66 h k x)

private theorem split66 (h : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range (3^(h+1)), f x) =
      ∑ a ∈ Finset.range (3^h), ∑ j ∈ Finset.range 3, f (a+j*3^h) := by
  rw [pow_succ, show 3^h*3 = 3^h+3^h+3^h by omega, Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_mul, Nat.one_mul,
    Nat.add_zero, zero_add, Nat.two_mul]
  rw [Nat.add_comm (3^h) i,Nat.add_comm (3^h+3^h) i]

private theorem project66 (h : ℕ) (R : ℕ → ℕ → ℝ) (hR : Law66 R) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range (3^(h+1)), R (h+1) a * f (a % (3^h))) =
      ∑ a ∈ Finset.range (3^h), R h a * f a := by
  rw [split66]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(hR h).2.2 a ha, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

private theorem diffMod66 (h a b : ℕ) (hb : b < 3^(h+1)) :
    Diff66 (h+1) a b % (3^h) = Diff66 h (a % 3^h) (b % 3^h) := by
  have hdiv : 3^h ∣ 3^(h+1) := pow_dvd_pow _ (by omega)
  unfold Diff66
  rw [Nat.mod_mod_of_dvd _ hdiv]
  have hp : 0<3^h := by positivity
  change Nat.ModEq (3^h) (a + 3^(h+1) - b) (a % 3^h + 3^h - b % 3^h)
  apply Nat.ModEq.add_right_cancel (Nat.mod_modEq b (3^h)).symm
  rw [Nat.sub_add_cancel (by omega : b ≤ a+3^(h+1)), Nat.sub_add_cancel
    (show b % 3^h ≤ a % 3^h + 3^h by have := Nat.mod_lt b hp;omega)]
  exact (Nat.mod_modEq a (3^h)).symm.add (hdiv.modEq_zero_nat.trans (dvd_refl (3^h)).modEq_zero_nat.symm)

private theorem sumFiber66 (h d x : ℕ) (hd : d < 3^(h+1)) (hx : x < 3^h) (w : ℝ) :
    (∑ j ∈ Finset.range 3, if d = x+j*3^h then w else 0) =
      if d % 3^h = x then w else 0 := by
  have hp : 0<3^h := by positivity
  by_cases he : d % 3^h=x
  · have hj : d / 3^h ∈ Finset.range 3 := by
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rwa [← pow_succ']
    have eq : d=x+d/3^h*3^h := by rw [← he,Nat.mul_comm,Nat.mod_add_div]
    rw [ite_eq_left he, Finset.sum_eq_single_of_mem _ hj]
    · rw [ite_eq_left eq]
    intro i _ hi
    have hne : d ≠ x+i*3^h := by
      intro h
      exact hi (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel (h.symm.trans eq)))
    rw [ite_eq_right hne]
  rw [ite_eq_right he]
  apply Finset.sum_eq_zero
  intro i _
  have hne : d ≠ x+i*3^h := by
    intro h
    apply he
    rw [h,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
  rw [ite_eq_right hne]

private theorem probability66 (R : ℕ → ℕ → ℝ) (hR : Law66 R) : Law66 (Auto66 R) := by
  intro h
  refine ⟨?_,?_,?_⟩
  · intro x _
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    split
    · exact mul_nonneg ((hR h).1 a ha) ((hR h).1 b hb)
    exact le_rfl
  · unfold Auto66
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ Finset.range (3^h), ∑ b ∈ Finset.range (3^h), R h a * R h b := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b hb
        have hmem : Diff66 h a b ∈ Finset.range (3^h) :=
          Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
        rw [Finset.sum_ite_eq, ite_eq_left hmem]
      _ = 1 := by simp only [← Finset.mul_sum,(hR h).2.1,mul_one]
  intro x hx
  unfold Auto66
  symm
  rw [Finset.sum_comm]
  calc
    _ = ∑ a ∈ Finset.range (3^(h+1)), R (h+1) a *
        (∑ b ∈ Finset.range (3^(h+1)), R (h+1) b *
          (if Diff66 h (a % 3^h) (b % 3^h) = x then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hd : Diff66 (h+1) a b < 3^(h+1) := Nat.mod_lt _ (by positivity)
      rw [sumFiber66 h _ x hd (Finset.mem_range.mp hx),diffMod66 h a b (Finset.mem_range.mp hb)]
      split <;> simp
    _ = ∑ a ∈ Finset.range (3^h), R h a *
        (∑ b ∈ Finset.range (3^h), R h b *
          (if Diff66 h a b = x then (1:ℝ) else 0)) := by
      rw [project66 h R hR (fun y => ∑ b ∈ Finset.range (3^(h+1)), R (h+1) b *
        (if Diff66 h y (b % 3^h) = x then (1:ℝ) else 0))]
      apply Finset.sum_congr rfl
      intro a _
      rw [project66 h R hR (fun z => if Diff66 h a z = x then (1:ℝ) else 0)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      split <;> simp

private theorem inj66 (h b : ℕ) (hb : b < 3 ^ h) :
    Set.InjOn (fun a => Diff66 h a b) (Finset.range (3^h)) := by
  have rev (a : ℕ) (ha : a ∈ Finset.range (3^h)) :
      (Diff66 h a b + b) % (3^h) = a := by
    unfold Diff66
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
  intro a ha d hd eq
  change Diff66 h a b = Diff66 h d b at eq
  simpa only [rev a ha, rev d hd] using congrArg (fun v => (v+b) % (3^h)) eq

private theorem originAuto66 (R : ℕ → ℕ → ℝ) (hR : Law66 R) (hz : Origin66 R) (h : ℕ) :
    (1 / ((h : ℝ) + 1))^2 ≤ Auto66 R h 0 := by
  have zero : 0 ∈ Finset.range (3^h) := Finset.mem_range.mpr (by positivity)
  have nn (a) (ha : a ∈ Finset.range (3^h)) (b) (hb : b ∈ Finset.range (3^h)) :
      0 ≤ if Diff66 h a b = 0 then R h a * R h b else 0 :=
    by split; exact mul_nonneg ((hR h).1 a ha) ((hR h).1 b hb); exact le_rfl
  unfold Auto66
  apply le_trans _ (Finset.single_le_sum (fun a ha => Finset.sum_nonneg (nn a ha)) zero)
  apply le_trans _ (Finset.single_le_sum (nn 0 zero) zero)
  simpa [Diff66,sq] using pow_le_pow_left₀ (by positivity) (hz h) 2

private theorem bulkAuto66 (R : ℕ → ℕ → ℝ) (hR : Law66 R) (hb : Bulk66 R) :
    Bulk66 (Auto66 R) := by
  intro ε he
  obtain ⟨δ, hd, cut⟩ := hb (ε / 2) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro h A _ha hsize
  let S := fun b => (Finset.range (3^h)).filter (fun a => Diff66 h a b ∈ A)
  have hS (b) (hmem : b ∈ Finset.range (3^h)) : ∑ a ∈ S b, R h a < ε / 2 := by
    have hcard : (S b).card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun a => Diff66 h a b)
        (fun _ ha => (Finset.mem_filter.mp ha).2)
        ((inj66 _ _ (Finset.mem_range.mp hmem)).mono (fun _ ha => (Finset.mem_filter.mp ha).1))
    exact cut h (S b) (Finset.filter_subset _ _) ((Nat.cast_le.mpr hcard).trans hsize)
  calc
    _ = ∑ b ∈ Finset.range (3^h), (∑ a ∈ S b, R h a) * R h b := by
      unfold Auto66
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      unfold S
      rw [Finset.sum_mul,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ ≤ ∑ b ∈ Finset.range (3^h), ε / 2 * R h b :=
      Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_right (hS b hb).le ((hR h).1 b hb))
    _ < ε := by rw [← Finset.mul_sum,(hR h).2.1,mul_one]; linarith

private theorem pair66 (R : ℕ → ℕ → ℝ) (h : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range (3^h), Auto66 R h x * f x) =
      ∑ a ∈ Finset.range (3^h), ∑ b ∈ Finset.range (3^h), R h a * R h b * f (Diff66 h a b) := by
  dsimp only [Auto66]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hx : Diff66 h a b ∈ Finset.range (3^h) := Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hx]

private theorem phases66 (h k a b : ℕ) (ha : a < 3^h) (hb : b < 3^h) :
    Real.cos (Phase66 h k (Diff66 h a b)) = Real.cos (Phase66 h k a - Phase66 h k b) ∧
    Real.sin (Phase66 h k (Diff66 h a b)) = Real.sin (Phase66 h k a - Phase66 h k b) := by
  by_cases e : b ≤ a
  · have he : Diff66 h a b = a - b := by
      unfold Diff66
      rw [show a + 3^h - b = (a-b)+3^h by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a-b < 3^h)]
    have ht : Phase66 h k (Diff66 h a b) = Phase66 h k a - Phase66 h k b := by
      unfold Phase66
      rw [he,Nat.cast_sub e]
      ring
    rw [ht]
    exact ⟨rfl,rfl⟩
  have he : Diff66 h a b = a + 3^h - b := Nat.mod_eq_of_lt (by omega)
  have ht : Phase66 h k (Diff66 h a b) =
      Phase66 h k a - Phase66 h k b + (k:ℝ) * (2 * Real.pi) := by
    unfold Phase66
    rw [he,Nat.cast_sub (by omega : b ≤ a+3^h)]
    push_cast
    field_simp
    ring
  rw [ht,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
  exact ⟨rfl,rfl⟩

private theorem positive66 (R : ℕ → ℕ → ℝ) (h k : ℕ) :
    0 ≤ K66 (Auto66 R) h k ∧
    (∑ x ∈ Finset.range (3^h), Auto66 R h x * Real.sin (Phase66 h k x)) = 0 := by
  let c := fun x => R h x * Real.cos (Phase66 h k x)
  let s := fun x => R h x * Real.sin (Phase66 h k x)
  let S := Finset.range (3^h)
  have hc : K66 (Auto66 R) h k = (∑ x ∈ S, c x)^2 + (∑ x ∈ S, s x)^2 := by
    unfold K66
    rw [pair66 R h (fun x => Real.cos (Phase66 h k x)),sq,sq,
      Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(phases66 h k a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).1, Real.cos_sub]
    dsimp only [c,s]
    ring
  refine ⟨hc.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  calc
    _ = (∑ x ∈ S, s x) * (∑ x ∈ S, c x) - (∑ x ∈ S, c x) * (∑ x ∈ S, s x) := by
      rw [pair66 R h (fun x => Real.sin (Phase66 h k x)),
        Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      rw [(phases66 h k a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).2, Real.sin_sub]
      dsimp only [c,s]
      ring
    _ = 0 := by ring

private theorem kernel66 (h x : ℕ) (hx : 0 < x) (hx' : x < 3^h) :
    ∑ k ∈ Finset.range (3^h), Real.cos (Phase66 h k x) = 0 := by
  let u := Real.pi * (x:ℝ) / (3:ℝ)^h
  have hu : 0 < u := by unfold u; positivity
  have hup : u < Real.pi := by
    unfold u
    rw [div_lt_iff₀ (by positivity : 0 < (3:ℝ)^h)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hx') Real.pi_pos
  let f := fun k : ℕ => Real.sin (2 * (k:ℝ) * u - u)
  have hf (k : ℕ) : 2 * Real.sin u * Real.cos (Phase66 h k x) = f (k+1) - f k := by
    have he : Phase66 h k x = 2 * (k:ℝ) * u := by unfold Phase66 u; ring
    dsimp only [f]
    rw [he, Nat.cast_add,Nat.cast_one,show 2 * ((k:ℝ)+1) * u - u = 2 * (k:ℝ) * u + u by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have he : f (3^h) = f 0 := by
    have ha : 2 * (((3:ℕ)^h:ℕ):ℝ) * u - u = -u + (x:ℝ) * (2 * Real.pi) := by
      unfold u
      push_cast
      field_simp
      ring
    dsimp only [f]
    rw [ha,Real.sin_add_nat_mul_two_pi]
    simp
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) (Real.sin_pos_of_pos_of_lt_pi hu hup)).ne'
  rw [Finset.mul_sum,mul_zero]
  simp_rw [hf]
  rw [Finset.sum_range_sub,he,sub_self]

private theorem dft66 (P : ℕ → ℕ → ℝ) (h : ℕ) :
    (∑ k ∈ Finset.range (3^h), K66 P h k) = (3 : ℝ)^h * P h 0 := by
  unfold K66
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by positivity))]
  · simp [Phase66,mul_comm]
  intro x hx hx0
  rw [kernel66 h x (Nat.pos_of_ne_zero hx0) (Finset.mem_range.mp hx),mul_zero]

private noncomputable def U66 (h : ℕ) : ℝ := (1 / ((h : ℝ) + 1))^2 / 2

open Filter in
private theorem rootLimit66 (p : ℝ) :
    Tendsto (fun h : ℕ => (3 : ℝ) * ((U66 h) ^ (1 / (h : ℝ))) ^ (p + 1))
      atTop (nhds 3) := by
  have ha : Tendsto (fun h : ℕ => (h : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun h => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun h : ℕ => ((h : ℝ) + 1) ^ (1 / (h : ℝ))) atTop (nhds 1) := by
    simpa only [Function.comp_def, one_mul, ← sub_eq_add_neg, add_sub_cancel_right] using
      (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp ha
  have hc : Tendsto (fun h : ℕ => 1 / (h : ℝ)) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun h : ℕ => (2 : ℝ) ^ (1 / (h : ℝ))) atTop (nhds 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).rpow hc (Or.inl (by norm_num))
  have he : Tendsto (fun h : ℕ => (U66 h) ^ (1 / (h : ℝ))) atTop (nhds 1) := by
    have he' := (((tendsto_const_nhds (x := (1 : ℝ))).div hb one_ne_zero).pow 2).div hd one_ne_zero
    simp only [div_one, one_pow] at he'
    refine he'.congr' (Eventually.of_forall fun h => ?_)
    dsimp [U66]
    have h0 : (0 : ℝ) ≤ 1 / ((h : ℝ) + 1) := by positivity
    rw [Real.div_rpow (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul h0, mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast h0,
      Real.div_rpow zero_le_one (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1), Real.one_rpow]
  simpa only [Real.one_rpow, mul_one] using
    (tendsto_const_nhds (x := (3 : ℝ))).mul (he.rpow_const (p := p + 1) (Or.inl one_ne_zero))

open Filter in
private theorem spectral66 (P : ℕ → ℕ → ℝ) (hp : Law66 P)
    (hz : ∀ h : ℕ, (1 / ((h : ℝ) + 1))^2 ≤ P h 0)
    (hk : ∀ h k : ℕ, 0 ≤ K66 P h k) :
    ∀ p : ℝ, 0 < p → Filter.Tendsto (fun h =>
      Real.rpow (∑ k ∈ Finset.range (3^h), Real.rpow (K66 P h k) p) (1 / (h : ℝ)))
      Filter.atTop (nhds 3) := by
  intro p hp'
  have hk1 : ∀ h k, K66 P h k ≤ 1 := by
    intro h k
    refine le_trans ?_ (hp h).2.1.le
    exact Finset.sum_le_sum fun x hx =>
      mul_le_of_le_one_right ((hp h).1 x hx) (Real.cos_le_one _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (rootLimit66 p) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with h hh
    let u := U66 h
    have hu : 0 < u := by unfold u U66; positivity
    have hu' : u ≤ P h 0 - u := by
      unfold u U66
      linarith [hz h]
    have hlow : (3 : ℝ)^h * u^(p + 1) ≤
        ∑ k ∈ Finset.range (3^h), (K66 P h k) ^ p := by
      calc
        _ = u^p * ((3 : ℝ)^h * u) := by rw [Real.rpow_add_one hu.ne']; ring
        _ ≤ u^p * ((3 : ℝ)^h * (P h 0 - u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (by positivity))
            (Real.rpow_nonneg hu.le _)
        _ = ∑ k ∈ Finset.range (3^h), u^p * (K66 P h k - u) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, dft66, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sub]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rcases le_total u (K66 P h k) with hlu | hlu
          · exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _)
              ((sub_le_self _ hu.le).trans (hk1 h k))).trans
              (Real.rpow_le_rpow hu.le hlu hp'.le)
          · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.le _)
              (sub_nonpos.mpr hlu)).trans (Real.rpow_nonneg (hk h k) _)
    have hb := Real.rpow_le_rpow (by positivity) hlow
      (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu.le _), one_div,
      Real.pow_rpow_inv_natCast (by norm_num) hh.ne', ← Real.rpow_mul hu.le,
      mul_comm (p + 1), Real.rpow_mul hu.le, ← one_div] at hb
    exact hb
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with h hh
    have hub : (∑ k ∈ Finset.range (3^h), (K66 P h k)^p) ≤ (3 : ℝ)^h := by
      calc
        _ ≤ ∑ _k ∈ Finset.range (3^h), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_one (hk h k) (hk1 h k) hp'.le
        _ = _ := by simp
    have hn : 0 ≤ ∑ k ∈ Finset.range (3^h), (K66 P h k)^p :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hk h k) _
    have hb := Real.rpow_le_rpow hn hub (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hh.ne', ← one_div] at hb
    exact hb

private theorem tiny66 (R : ℕ → ℕ → ℝ) (hr : Law66 R) (h : ℕ) (u : ℝ)
    (hu : ∀ x ∈ Finset.range (3^h), R h x ≤ u) :
    (∀ x ∈ Finset.range (3^h), Auto66 R h x ≤ u) ∧
    ((Finset.range (3^h)).filter (fun x => 0 < Auto66 R h x)).card ≤
      ((Finset.range (3^h)).filter (fun x => 0 < R h x)).card ^ 2 := by
  let S := Finset.range (3^h)
  have nn : ∀ a ∈ S, 0 ≤ R h a := (hr h).1
  have h0 : 0 ∈ S := Finset.mem_range.mpr (by positivity)
  have un : 0 ≤ u := (nn 0 h0).trans (hu 0 h0)
  constructor
  · intro x _
    unfold Auto66
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ b ∈ S, u * R h b := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases hs : ∃ a ∈ S, Diff66 h a b = x
        · obtain ⟨a,ha,he⟩ := hs
          rw [Finset.sum_eq_single_of_mem _ ha,ite_eq_left he]
          · exact mul_le_mul_of_nonneg_right (hu a ha) (nn b hb)
          intro c hc hne
          have hh : Diff66 h c b ≠ x := by
            intro hh
            exact hne (inj66 h b (Finset.mem_range.mp hb) hc ha (hh.trans he.symm))
          exact ite_eq_right hh
        rw [Finset.sum_eq_zero]
        · exact mul_nonneg un (nn b hb)
        intro a ha
        exact ite_eq_right (fun he => hs ⟨a,ha,he⟩)
      _ = u := by rw [← Finset.mul_sum, (hr h).2.1, mul_one]
  · let A := S.filter (fun a => 0 < R h a)
    let D := fun p : ℕ × ℕ => Diff66 h p.1 p.2
    have hsub : S.filter (fun x => 0 < Auto66 R h x) ⊆ (A ×ˢ A).image D := by
      intro x hx
      have hp := (Finset.mem_filter.mp hx).2
      by_contra hn
      have he : Auto66 R h x = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply Finset.sum_eq_zero
        intro b hb
        split
        next he =>
          by_cases hpa : 0 < R h a
          · by_cases hpb : 0 < R h b
            · exact (hn (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨ha,hpa⟩,Finset.mem_filter.mpr ⟨hb,hpb⟩⟩,he⟩)).elim
            rw [le_antisymm (le_of_not_gt hpb) (nn b hb),mul_zero]
          rw [le_antisymm (le_of_not_gt hpa) (nn a ha),zero_mul]
        exact rfl
      exact hp.ne' he
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (le_of_eq (by rw [Finset.card_product,sq])))

private noncomputable def a66 (h : ℕ) : ℝ := (((h+1) / 2 : ℕ) : ℝ) + 1

private noncomputable def thinR66 : ℕ → ℕ → ℝ
  | 0, _ => 1
  | h+1, x => thinR66 h (x % (3^h)) *
    (if x < 3^h then a66 h / a66 (h+1)
     else if x < 2 * 3^h then (a66 (h+1) - a66 h) / a66 (h+1) else 0)

private theorem stepA66 (h : ℕ) :
    1 ≤ a66 h ∧ a66 h ≤ a66 (h+1) ∧ a66 (h+1) ≤ 2 * a66 h := by
  unfold a66
  have hi : ((h+1)/2:ℕ) ≤ (h+1+1)/2 := by omega
  have hj : ((h+1+1)/2:ℕ) ≤ (h+1)/2 + 1 := by omega
  have hk : 0 ≤ ((((h+1)/2:ℕ) : ℝ)) := by positivity
  have hu : (((h+1+1)/2:ℕ) : ℝ) ≤ (((h+1)/2:ℕ) : ℝ) + 1 := by exact_mod_cast hj
  have hl : (((h+1)/2:ℕ) : ℝ) ≤ (((h+1+1)/2:ℕ) : ℝ) := by exact_mod_cast hi
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

private theorem thinStep66 (h x : ℕ) (hx : x < 3^h) :
    thinR66 (h+1) x = thinR66 h x * (a66 h / a66 (h+1)) ∧
    thinR66 (h+1) (x+3^h) = thinR66 h x * ((a66 (h+1)-a66 h) / a66 (h+1)) ∧
    thinR66 (h+1) (x+2*3^h) = 0 := by
  have hn : ¬ x + 3^h < 3^h := by omega
  have ht : x + 3^h < 2 * 3^h := by omega
  have hr : ¬ x + 2*3^h < 3^h := by omega
  have hr' : ¬ x + 2*3^h < 2*3^h := by omega
  simp [thinR66,hx,hn,ht,hr,hr',Nat.mod_eq_of_lt hx]

private theorem thinMax66 (h : ℕ) :
    thinR66 h 0 = 1 / a66 h ∧ ∀ x : ℕ, 0 ≤ thinR66 h x ∧ thinR66 h x ≤ 1 / a66 h := by
  induction h with
  | zero => norm_num [thinR66,a66]
  | succ h ih =>
    obtain ⟨hp,h1,h2⟩ := stepA66 h
    have hp0 : 0 < a66 h := by linarith
    have hp1 : 0 < a66 (h+1) := by linarith
    have hid : (1 / a66 h) * (a66 h / a66 (h+1)) = 1 / a66 (h+1) := by field_simp
    constructor
    · rw [(thinStep66 h 0 (by positivity)).1,ih.1,hid]
    intro x
    rw [thinR66, ← hid]
    obtain ⟨ht,hs⟩ := ih.2 (x % 3^h)
    have hd : 0 ≤ a66 (h+1) - a66 h := sub_nonneg.mpr h1
    have hle := div_le_div_of_nonneg_right (show a66 (h+1)-a66 h ≤ a66 h by linarith) hp1.le
    split_ifs
    · exact ⟨by positivity,mul_le_mul_of_nonneg_right hs (by positivity)⟩
    · exact ⟨by positivity,mul_le_mul hs hle (by positivity) (by positivity)⟩
    · simp only [mul_zero]
      exact ⟨le_rfl,by positivity⟩

private theorem thinLaw66 : Law66 thinR66 ∧ Origin66 thinR66 := by
  have hm (h x : ℕ) (hx : x ∈ Finset.range (3^h)) :
      thinR66 h x = ∑ j ∈ Finset.range 3, thinR66 (h+1) (x + j*3^h) := by
    obtain ⟨hf,hs,ht⟩ := thinStep66 h x (Finset.mem_range.mp hx)
    have hg : 0 < a66 (h+1) := by linarith [(stepA66 (h+1)).1]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,one_mul,
      zero_mul,add_zero,hf,hs,ht]
    field_simp
    ring
  constructor
  · intro h
    refine ⟨fun x _ => ((thinMax66 h).2 x).1,?_,hm h⟩
    induction h with
    | zero => simp [thinR66]
    | succ h ih =>
      rw [split66, ← ih]
      exact Finset.sum_congr rfl (fun x hx => (hm h x hx).symm)
  · intro h
    rw [(thinMax66 h).1]
    apply one_div_le_one_div_of_le (by linarith [(stepA66 h).1])
    unfold a66
    exact add_le_add_left (by exact_mod_cast (show (h+1)/2 ≤ h by omega)) _

private theorem thinCount66 (h : ℕ) :
    (((Finset.range (3^h)).filter (fun x => 0 < thinR66 h x)).card : ℝ) ≤
      (2:ℝ)^((h+1)/2) := by
  let f := fun h x => if 0 < thinR66 h x then (1:ℝ) else 0
  have e : (∑ x ∈ Finset.range (3^h), f h x) ≤ (2:ℝ)^((h+1)/2) := by
    induction h with
    | zero => simp [f,thinR66]
    | succ h ih =>
      let t := (h+1+1)/2 - (h+1)/2
      have et : (h+1+1)/2 = t + (h+1)/2 := by unfold t; omega
      rw [split66,et,pow_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (2:ℝ)^t))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨uf,us,ut⟩ := thinStep66 h x (Finset.mem_range.mp hx)
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,one_mul,
        zero_mul,add_zero,f,uf,us,ut]
      by_cases ht : 0 < thinR66 h x
      · have tt : t = 0 ∨ t = 1 := by unfold t;omega
        rcases tt with h0|h1
        · have hn : a66 (h+1) = a66 h := by unfold a66;rw [et,h0,zero_add]
          rw [hn,sub_self,zero_div,mul_zero,h0]
          split_ifs <;> norm_num <;> linarith
        · rw [h1]
          split_ifs <;> norm_num
          linarith
      · have hx0 := le_antisymm (le_of_not_gt ht) (((thinMax66 h).2 x).1)
        simp [hx0]
  simpa only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using e

private theorem thinWitness66 : ∃ R, Law66 R ∧ Origin66 R ∧ Thin66 (Auto66 R) := by
  obtain ⟨hr,hz⟩ := thinLaw66
  refine ⟨thinR66,hr,hz,?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have td := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2/3 by norm_num) (show (2:ℝ)/3 < 1 by norm_num)
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1
    (td.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  refine ⟨max (2*n) m, ?_⟩
  intro h hh
  obtain ⟨ht,hc⟩ := tiny66 thinR66 hr h (1 / a66 h) (fun x _ => ((thinMax66 h).2 x).2)
  constructor
  · intro x hx
    apply lt_of_le_of_lt (ht x hx)
    have hn' : n ≤ (h+1)/2 := by omega
    have hh' : (n:ℝ) ≤ (((h+1)/2:ℕ):ℝ) := by exact_mod_cast hn'
    have hug : 1/ε < a66 h := by unfold a66;linarith
    exact (div_lt_iff₀ (by linarith [(stepA66 h).1] : 0 < a66 h)).mpr
      (by linarith [(div_lt_iff₀ he).mp hug])
  · apply lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.mpr hc)
    rw [Nat.cast_pow]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) (thinCount66 h) 2)
    rw [← pow_mul]
    apply lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show (h+1)/2*2 ≤ h+1 by omega))
    have hs := hm h (by omega)
    rw [div_pow] at hs
    rw [pow_succ]
    linarith only [(div_lt_iff₀ (by positivity : 0 < (3:ℝ)^h)).mp hs]

private noncomputable def branch66 : ℕ → ℕ → ℝ
  | 0, _ => 1
  | h+1, x =>
      if x % (3^h) = 0 then
        if x = 0 then 1 / ((h:ℝ)+1+1)
        else if x = 3^h then 1 / ((h:ℝ)+1) - 1 / ((h:ℝ)+1+1) else 0
      else branch66 h (x % (3^h)) / 3

private theorem branchZero66 (h : ℕ) : branch66 h 0 = 1 / ((h:ℝ)+1) := by
  cases h with
  | zero => simp [branch66]
  | succ h => simp [branch66]

private theorem branchNonneg66 (h x : ℕ) : 0 ≤ branch66 h x := by
  induction h generalizing x with
  | zero => simp [branch66]
  | succ h ih =>
    rw [branch66]
    split
    · split
      · positivity
      split
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      exact le_rfl
    exact div_nonneg (ih _) (by norm_num)

private theorem branchOff66 (h a j : ℕ) (ha : a < 3^h) (ha' : a ≠ 0) :
    branch66 (h+1) (a+j*3^h) = branch66 h a / 3 := by
  rw [branch66,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,ite_eq_right ha']

private theorem branchSum66 (h a : ℕ) (ha : a < 3^h) :
    (∑ j ∈ Finset.range 3, branch66 (h+1) (a+j*3^h)) = branch66 h a := by
  by_cases e : a = 0
  · subst a
    have h3 : 0 < (3:ℕ)^h := by positivity
    have h1 : branch66 (h+1) (3^h) = 1 / ((h:ℝ)+1) - 1 / ((h:ℝ)+1+1) := by
      rw [branch66,Nat.mod_self,ite_eq_left rfl,ite_eq_right h3.ne',ite_eq_left rfl]
    have h2 : branch66 (h+1) (2*3^h) = 0 := by
      rw [branch66,Nat.mul_mod_left,ite_eq_left rfl,ite_eq_right (by omega : 2*3^h ≠ 0),
        ite_eq_right (by omega : 2*3^h ≠ 3^h)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_mul,Nat.one_mul,
      zero_add,h1,h2,branchZero66,Nat.cast_add,Nat.cast_one]
    ring
  simp only [branchOff66 h a _ ha e, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

private theorem branchLaw66 : Law66 branch66 := by
  have total (h : ℕ) : (∑ x ∈ Finset.range (3^h), branch66 h x) = 1 := by
    induction h with
    | zero => simp [branch66]
    | succ h ih =>
      rw [split66]
      exact (Finset.sum_congr rfl (fun a ha => branchSum66 h a (Finset.mem_range.mp ha))).trans ih
  exact fun h => ⟨fun x _ => branchNonneg66 h x,total h,
    fun x hx => (branchSum66 h x (Finset.mem_range.mp hx)).symm⟩

private theorem branchUpper66 (h x : ℕ) (hx : x ∈ Finset.range (3^h)) :
    branch66 h x ≤ 1 :=
  (Finset.single_le_sum (f := branch66 h) (fun y _ => branchNonneg66 h y) hx).trans_eq
    (branchLaw66 h).2.1

private theorem branchBound66 (k h : ℕ) (A : Finset ℕ) (ha : A ⊆ Finset.range (3^h)) :
    (∑ x ∈ A, branch66 h x) ≤ 1 / ((k:ℝ)+1) + A.card * ((3:ℝ)^k / 3^h) := by
  let u := fun n : ℕ => (3:ℝ)^k / 3^n
  let E := fun n x => if x = 0 then branch66 n x else max (branch66 n x - u n) 0
  have hu (n) : 0 < u n := by unfold u; positivity
  have hE (n x) : 0 ≤ E n x := by
    dsimp only [E]
    split
    · exact branchNonneg66 n x
    exact le_max_right _ _
  have hE' (n x) : E n x ≤ branch66 n x := by
    dsimp only [E]
    split
    · exact le_rfl
    exact max_le (sub_le_self _ (hu n).le) (branchNonneg66 n x)
  have less (n a : ℕ) (ha' : a ∈ Finset.range (3^n)) :
      (∑ j ∈ Finset.range 3, E (n+1) (a+j*3^n)) ≤ E n a := by
    have ha0 := Finset.mem_range.mp ha'
    by_cases e : a = 0
    · calc
        _ ≤ ∑ j ∈ Finset.range 3, branch66 (n+1) (a+j*3^n) :=
          Finset.sum_le_sum fun _ _ => hE' _ _
        _ = _ := by rw [branchSum66 n a ha0]; simp [E,e]
    have each (j : ℕ) : E (n+1) (a+j*3^n) ≤ E n a / 3 := by
      have hv : u (n+1) = u n / 3 := by unfold u;rw [pow_succ,div_div]
      have h₀ := hE n a
      have h₁ : branch66 n a - u n ≤ E n a := by
        dsimp only [E];rw [ite_eq_right e];exact le_max_left _ _
      change (if a+j*3^n = 0 then _ else _) ≤ _
      rw [ite_eq_right (show a+j*3^n ≠ 0 by omega),branchOff66 n a j ha0 e,hv]
      exact max_le (by linarith only [h₁]) (by linarith only [h₀])
    calc
      _ ≤ ∑ _j ∈ Finset.range 3, E n a / 3 := Finset.sum_le_sum fun j _ => each j
      _ = E n a := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];push_cast;ring
  have tot (n : ℕ) (hn : k ≤ n) :
      (∑ x ∈ Finset.range (3^n), E n x) ≤ 1 / ((k:ℝ)+1) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by positivity))]
      · simp [E,branchZero66]
      intro x hx hx0
      have hv : u k = 1 := div_self (by positivity)
      dsimp only [E]
      rw [ite_eq_right hx0,hv,max_eq_right (sub_nonpos.mpr (branchUpper66 k x hx))]
    | succ n hn ih =>
      rw [split66]
      exact (Finset.sum_le_sum (less n)).trans ih
  by_cases hle : k ≤ h
  · have sumA : (∑ x ∈ A, E h x) ≤ 1 / ((k:ℝ)+1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg ha (fun x _ _ => hE h x)).trans (tot h hle)
    calc
      _ ≤ ∑ x ∈ A, (E h x + u h) := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [E]
        split
        · exact le_add_of_nonneg_right (hu h).le
        exact sub_le_iff_le_add.mp (le_max_left _ _)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        exact add_le_add sumA le_rfl
  have hv : 1 ≤ u h := (one_le_div (by positivity : 0 < (3:ℝ)^h)).mpr
    (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hle))
  calc
    _ ≤ ∑ _x ∈ A, u h := Finset.sum_le_sum fun x hx => (branchUpper66 h x (ha hx)).trans hv
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact le_add_of_nonneg_left (by positivity)

private theorem bulkWitness66 : ∃ R, Law66 R ∧ Origin66 R ∧ Bulk66 R := by
  refine ⟨branch66,branchLaw66, fun h => (branchZero66 h).symm.le, ?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨ε / 2 / (3:ℝ)^k,by positivity,?_⟩
  intro h A ha hc
  have h₁ : (A.card:ℝ) * ((3:ℝ)^k / 3^h) ≤ ε / 2 := by
    calc
      _ ≤ ε / 2 / (3:ℝ)^k * 3^h * ((3:ℝ)^k / 3^h) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  exact (branchBound66 k h A ha).trans_lt (by linarith only [hk,h₁])

theorem Conjectures.Collatz.FourthFullSpectrum : (by
  classical
  exact (let D : ℕ → Finset ℕ := fun h => Finset.range (3^h)
let θ : ℕ → ℕ → ℕ → ℝ := fun h k x => 2 * Real.pi * k * x / (3 : ℝ)^h
let K : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun P h k => ∑ x ∈ D h, P h x * Real.cos (θ h k x)
let Good : (ℕ → ℕ → ℝ) → Prop := fun P =>
  (∀ h, (∀ x ∈ D h, 0 ≤ P h x) ∧ (∑ x ∈ D h, P h x) = 1 ∧
    (∀ x ∈ D h, P h x = ∑ j ∈ Finset.range 3, P (h+1) (x + j*3^h)) ∧
    (∀ k ∈ D h, 0 ≤ K P h k ∧ (∑ x ∈ D h, P h x * Real.sin (θ h k x)) = 0)) ∧
  (∀ p : ℝ, 0 < p → Filter.Tendsto (fun h => Real.rpow (∑ k ∈ D h, Real.rpow (K P h k) p) (1 / (h : ℝ))) Filter.atTop (nhds 3))
∃ P Q : ℕ → ℕ → ℝ, Good P ∧ Good Q ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (h : ℕ) (A : Finset ℕ), A ⊆ D h → (A.card : ℝ) ≤ δ * (3 : ℝ)^h → (∑ x ∈ A, P h x) < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ h : ℕ, N ≤ h →
    (∀ x ∈ D h, Q h x < ε) ∧ ((((D h).filter (fun x => 0 < Q h x)).card : ℝ) < ε * (3 : ℝ)^h)))) := by
  classical
  intro D θ K Good
  have good (R : ℕ → ℕ → ℝ) (hr : Law66 R) (hz : Origin66 R) : Good (Auto66 R) := by
    have hl := probability66 R hr
    constructor
    · intro h
      exact ⟨(hl h).1,(hl h).2.1,(hl h).2.2,fun k _ => positive66 R h k⟩
    · exact spectral66 _ hl (originAuto66 R hr hz) (fun h k => (positive66 R h k).1)
  obtain ⟨R, hR, zR, hb⟩ := bulkWitness66
  obtain ⟨S, hS, zS, ht⟩ := thinWitness66
  exact ⟨Auto66 R, Auto66 S, good R hR zR, good S hS zS, bulkAuto66 R hR hb, ht⟩
