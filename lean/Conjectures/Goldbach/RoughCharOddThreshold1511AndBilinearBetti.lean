import Mathlib


namespace RCOT1511

open Real Finset

noncomputable def HH' (x y : ℝ) : ℝ := x * Real.log x - y * Real.log y - (x - y) * Real.log (x - y)
noncomputable def Pf (x : ℝ) : ℝ := x * Real.log 2 + HH' (1 + x) (1 - x)
noncomputable def Mf (x y : ℝ) : ℝ := (x - y) * Real.log 2 + HH' x (x - y)
noncomputable def hf (a : ℝ) : ℝ := a * Real.log a - (a - 1) * Real.log (a - 1)

lemma tail (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) (N : ℕ) :
    0 ≤ Real.log ((1 + v) / (1 - v)) - 2 * ∑ j ∈ Finset.range N, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ∧
    Real.log ((1 + v) / (1 - v)) - 2 * ∑ j ∈ Finset.range N, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
      ≤ 2 * v ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - v ^ 2)) := by
  have hlow := Real.sum_range_le_log_div hv0 hv1 N
  refine ⟨by linarith, ?_⟩
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hv1⟩)
  have hlog : Real.log (1 + v) - Real.log (1 - v) = Real.log ((1 + v) / (1 - v)) :=
    (Real.log_div (by linarith) (by linarith)).symm
  rw [hlog] at hs
  have ht := (hasSum_nat_add_iff' N).mpr hs
  have hv2 : v ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg v) hv2).mul_left
    (2 * v ^ (2 * N + 1) / (2 * (N : ℝ) + 1))
  have hle := hasSum_le (fun k => ?_) ht hg
  · have hsum : ∑ i ∈ Finset.range N, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * v ^ (2 * i + 1)
        = 2 * ∑ j ∈ Finset.range N, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hsum] at hle
    have h1v : (0 : ℝ) < 1 - v ^ 2 := by linarith
    have : 2 * v ^ (2 * N + 1) / (2 * (N : ℝ) + 1) * (1 - v ^ 2)⁻¹
        = 2 * v ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - v ^ 2)) := by
      field_simp
    linarith
  · have hpow : v ^ (2 * (k + N) + 1) = v ^ (2 * N + 1) * (v ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    rw [hpow]
    push_cast
    have hA : 0 ≤ v ^ (2 * N + 1) * (v ^ 2) ^ k := by positivity
    have hk : 1 / (2 * ((k : ℝ) + N) + 1) ≤ 1 / (2 * (N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc 2 * (1 / (2 * ((k : ℝ) + N) + 1)) * (v ^ (2 * N + 1) * (v ^ 2) ^ k)
        ≤ 2 * (1 / (2 * (N : ℝ) + 1)) * (v ^ (2 * N + 1) * (v ^ 2) ^ k) := by gcongr
      _ = 2 * v ^ (2 * N + 1) / (2 * (N : ℝ) + 1) * (v ^ 2) ^ k := by ring

theorem part1 : ∀ (x : ℝ) (N : ℕ), 1 ≤ x → x ≤ 2 → 1 ≤ N →
      let v : ℝ := (x - 1) / (x + 1)
      let S : ℝ := 2 * ∑ j ∈ Finset.range N, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
      0 ≤ Real.log x - S ∧
      Real.log x - S ≤ 2 * v ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - v ^ 2)) := by
  intro x N h1 h2 _
  dsimp only
  have hx1 : 0 < x + 1 := by linarith
  have hv0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hx1.le
  have hv1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one hx1]; linarith
  have hx : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp
    ring
  have := tail _ hv0 hv1 N
  rw [hx] at this
  exact this

lemma logb (x : ℝ) (N : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ 2) (hN : 1 ≤ N) :
    2 * ∑ j ∈ Finset.range N, ((x - 1) / (x + 1)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤ Real.log x ∧
    Real.log x ≤ 2 * ∑ j ∈ Finset.range N, ((x - 1) / (x + 1)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
      + 2 * ((x - 1) / (x + 1)) ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - ((x - 1) / (x + 1)) ^ 2)) := by
  have := part1 x N h1 h2 hN
  dsimp only at this
  constructor <;> linarith [this.1, this.2]

lemma hf_deriv (a : ℝ) (ha : 1 < a) :
    HasDerivAt hf (Real.log a - Real.log (a - 1)) a := by
  have h0 : a ≠ 0 := by positivity
  have h1 : a - 1 ≠ 0 := by
    have : 0 < a - 1 := by linarith
    exact this.ne'
  have d1 := (hasDerivAt_id a).mul (Real.hasDerivAt_log h0)
  have d2 := ((hasDerivAt_id a).sub_const 1).mul
    ((Real.hasDerivAt_log h1).comp a ((hasDerivAt_id a).sub_const 1))
  have := d1.sub d2
  convert this using 1
  · funext y
    simp [hf]
  · simp only [id, Function.comp_apply]
    field_simp
    ring

lemma hf_strict : StrictMonoOn hf (Set.Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
  · intro x hx
    exact (hf_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : (1 : ℝ) < x := hx
    rw [(hf_deriv x hx').deriv]
    have := Real.log_lt_log (by linarith : (0 : ℝ) < x - 1) (by linarith : x - 1 < x)
    linarith

lemma HH_one (a : ℝ) : HH' a 1 = hf a := by
  simp [HH', hf]

lemma P_eq : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
    Pf θ / (1 - θ) = θ * Real.log 2 / (1 - θ) + HH' ((1 + θ) / (1 - θ)) 1 := by
  intro θ hθ
  obtain ⟨h0, h1⟩ := hθ
  have hn : (1 : ℝ) - θ ≠ 0 := by
    have : 0 < 1 - θ := by linarith
    exact this.ne'
  have hp : (1 : ℝ) + θ ≠ 0 := by
    have : 0 < 1 + θ := by linarith
    exact this.ne'
  have h2 : (2 : ℝ) * θ ≠ 0 := by positivity
  have e1 : Real.log ((1 + θ) / (1 - θ)) = Real.log (1 + θ) - Real.log (1 - θ) := Real.log_div hp hn
  have e2 : (1 + θ) / (1 - θ) - 1 = (2 * θ) / (1 - θ) := by
    field_simp
    ring
  have e3 : Real.log ((2 * θ) / (1 - θ)) = Real.log (2 * θ) - Real.log (1 - θ) := Real.log_div h2 hn
  simp only [Pf, HH']
  rw [show (1 + θ) - (1 - θ) = 2 * θ by ring, e2, e1, e3, Real.log_one]
  field_simp
  ring

lemma F_eq (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Pf θ / (1 - θ) = θ * Real.log 2 / (1 - θ) + hf ((1 + θ) / (1 - θ)) := by
  rw [P_eq θ hθ, HH_one]

lemma F_strict : StrictMonoOn (fun θ => Pf θ / (1 - θ)) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  simp only []
  rw [F_eq a ha, F_eq b hb]
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hpa : 0 < 1 - a := by linarith
  have hpb : 0 < 1 - b := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have k1 : a / (1 - a) < b / (1 - b) := by
    rw [div_lt_div_iff₀ hpa hpb]
    nlinarith
  have k2 : (1 + a) / (1 - a) < (1 + b) / (1 - b) := by
    rw [div_lt_div_iff₀ hpa hpb]
    nlinarith
  have m1 : (1 : ℝ) < (1 + a) / (1 - a) := by
    rw [one_lt_div hpa]
    linarith
  have m2 : (1 : ℝ) < (1 + b) / (1 - b) := by
    rw [one_lt_div hpb]
    linarith
  have k3 := hf_strict (show (1 + a) / (1 - a) ∈ Set.Ioi (1 : ℝ) from m1)
    (show (1 + b) / (1 - b) ∈ Set.Ioi (1 : ℝ) from m2) k2
  have k4 : a * Real.log 2 / (1 - a) < b * Real.log 2 / (1 - b) := by
    rw [mul_div_right_comm, mul_div_right_comm b]
    exact mul_lt_mul_of_pos_right k1 hl2
  linarith

lemma F_half : Pf (1 / 2) / (1 - 1 / 2) = Real.log (729 / 4) / 2 := by
  rw [F_eq (1 / 2) ⟨by norm_num, by norm_num⟩]
  rw [show ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 by norm_num,
    show (729 / 4 : ℝ) = 3 ^ 6 / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  simp only [hf]
  rw [show (3 : ℝ) - 1 = 2 by norm_num]
  push_cast
  ring

lemma q_bound : ∀ q θ : ℝ, 0 < q → 1 / 2 < θ → θ < 1 →
    Pf θ < (1 - θ) * (Real.log q / 2) → (729 : ℝ) / 4 < q := by
  intro q θ hq h1 h2 hP
  have hmem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs := F_strict hhalf hmem h1
  simp only [] at hs
  rw [F_half] at hs
  have hp : 0 < 1 - θ := by linarith
  have : Pf θ / (1 - θ) < Real.log q / 2 := by
    rw [div_lt_iff₀ hp]
    linarith
  have hl : Real.log (729 / 4) < Real.log q := by linarith
  exact (Real.log_lt_log_iff (by norm_num) hq).mp hl

lemma M_eq (θ y : ℝ) (hy : 0 < y) (hyθ : y < θ) :
    Mf θ (θ - y) / y = Real.log 2 + hf (θ / y) := by
  have hθ : 0 < θ := by linarith
  have e0 : θ - (θ - y) = y := by ring
  have e1 : θ / y - 1 = (θ - y) / y := by
    field_simp
  have hty : 0 < θ - y := by linarith
  have e2 : Real.log (θ / y) = Real.log θ - Real.log y := Real.log_div hθ.ne' hy.ne'
  have e3 : Real.log ((θ - y) / y) = Real.log (θ - y) - Real.log y := Real.log_div hty.ne' hy.ne'
  simp only [Mf, HH', hf]
  rw [e0, e1, e2, e3]
  field_simp
  ring

lemma M_strict : ∀ θ s0 : ℝ, 0 < θ → θ < 1 →
    StrictMonoOn (fun y => s0 - Mf θ (θ - y) / y) (Set.Ioo 0 θ) := by
  intro θ s0 hθ _ a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  simp only []
  rw [M_eq θ a ha0 ha1, M_eq θ b hb0 hb1]
  have m1 : (1 : ℝ) < θ / b := by rw [one_lt_div hb0]; exact hb1
  have m2 : (1 : ℝ) < θ / a := by rw [one_lt_div ha0]; exact ha1
  have k : θ / b < θ / a := div_lt_div_of_pos_left hθ ha0 hab
  have := hf_strict (show θ / b ∈ Set.Ioi (1 : ℝ) from m1) (show θ / a ∈ Set.Ioi (1 : ℝ) from m2) k
  linarith

lemma logdiv2 (a : ℝ) (k : ℕ) (ha : 0 < a) :
    Real.log (a / 2 ^ k) = Real.log a - k * Real.log 2 := by
  rw [Real.log_div ha.ne' (by positivity), Real.log_pow]

lemma part3 :
    (let s0 : ℝ := Real.log 1508 / 2
     let θ0 : ℝ := 643189 / 1000000
     let β0 : ℝ := 559095 / 1000000
     (9544 : ℝ) / 1000000000 < (1 - θ0) * s0 - Pf θ0 ∧
     (3634 : ℝ) / 1000000000 < (θ0 - β0) * s0 - Mf θ0 β0) := by
  dsimp only
  simp only [Pf, Mf, HH']
  have L2 := logb 2 13 (by norm_num) (by norm_num) (by norm_num)
  have L1 := logb (1643189 / 1000000) 10 (by norm_num) (by norm_num) (by norm_num)
  have La := logb (356811 / 250000) 8 (by norm_num) (by norm_num) (by norm_num)
  have Lb := logb (643189 / 500000) 7 (by norm_num) (by norm_num) (by norm_num)
  have Lc := logb (377 / 256) 9 (by norm_num) (by norm_num) (by norm_num)
  have Ld := logb (42047 / 31250) 8 (by norm_num) (by norm_num) (by norm_num)
  have Le := logb (111819 / 100000) 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at L2 L1 La Lb Lc Ld Le
  have r1 : Real.log (356811 / 1000000) = Real.log (356811 / 250000) - 2 * Real.log 2 := by
    rw [show (356811 / 1000000 : ℝ) = 356811 / 250000 / 2 ^ 2 by norm_num, logdiv2 _ 2 (by norm_num)]
    push_cast
    ring
  have r2 : Real.log (643189 / 1000000) = Real.log (643189 / 500000) - Real.log 2 := by
    rw [show (643189 / 1000000 : ℝ) = 643189 / 500000 / 2 ^ 1 by norm_num, logdiv2 _ 1 (by norm_num)]
    push_cast
    ring
  have r3 : Real.log 1508 = Real.log (377 / 256) + 10 * Real.log 2 := by
    rw [show (1508 : ℝ) = 377 / 256 * 2 ^ 10 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring
  have r4 : Real.log (42047 / 500000) = Real.log (42047 / 31250) - 4 * Real.log 2 := by
    rw [show (42047 / 500000 : ℝ) = 42047 / 31250 / 2 ^ 4 by norm_num, logdiv2 _ 4 (by norm_num)]
    push_cast
    ring
  have r5 : Real.log (111819 / 200000) = Real.log (111819 / 100000) - Real.log 2 := by
    rw [show (111819 / 200000 : ℝ) = 111819 / 100000 / 2 ^ 1 by norm_num, logdiv2 _ 1 (by norm_num)]
    push_cast
    ring
  norm_num
  rw [r1, r2, r3, r4, r5]
  constructor <;> nlinarith [L2.1, L2.2, L1.1, L1.2, La.1, La.2, Lb.1, Lb.2, Lc.1, Lc.2, Ld.1, Ld.2, Le.1, Le.2]

lemma part4a : ∀ {K : Type} [Field K] (u v : K),
      1 + u ≠ 0 → 1 + v ≠ 0 → 1 - u * v ≠ 0 →
      let x : K := -u / (1 + u)
      let y : K := -v / (1 + v)
      1 + x + y = (1 - u * v) / ((1 + u) * (1 + v)) ∧
      (x + y) / (1 + x + y) = -(u + v + 2 * u * v) / (1 - u * v) := by
  intro K _ u v hu hv huv
  dsimp only
  have h1 : (1 : K) + -u / (1 + u) + -v / (1 + v) = (1 - u * v) / ((1 + u) * (1 + v)) := by
    field_simp
    ring
  have h2 : -u / (1 + u) + -v / (1 + v) = -(u + v + 2 * u * v) / ((1 + u) * (1 + v)) := by
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  field_simp

lemma part4b : ∀ u v : ℝ, 0 < u → 0 < v → u * v < 1 →
        (1 + 2 * u) ^ 2 ≤ (u + v + 2 * u * v) / (v * (1 - u * v)) ∧
        ((u + v + 2 * u * v) / (v * (1 - u * v)) = (1 + 2 * u) ^ 2 ↔ v = 1 / (1 + 2 * u)) := by
  intro u v hu hv huv
  have h1 : 0 < 1 - u * v := by linarith
  have hd : 0 < v * (1 - u * v) := mul_pos hv h1
  have key : u + v + 2 * u * v - (1 + 2 * u) ^ 2 * (v * (1 - u * v)) = u * (1 - (1 + 2 * u) * v) ^ 2 := by
    ring
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hu.le (sq_nonneg (1 - (1 + 2 * u) * v))]
  · rw [div_eq_iff hd.ne']
    constructor
    · intro h
      have h0 : u * (1 - (1 + 2 * u) * v) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h3 | h3
      · linarith
      · have h4 : 1 - (1 + 2 * u) * v = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
        have hw : (1 + 2 * u) ≠ 0 := by positivity
        field_simp
        linarith
    · intro h
      have hw : (1 + 2 * u) ≠ 0 := by positivity
      have h4 : 1 - (1 + 2 * u) * v = 0 := by
        rw [h]
        field_simp
        ring
      have : u * (1 - (1 + 2 * u) * v) ^ 2 = 0 := by rw [h4]; ring
      linarith

lemma part4c : ∀ ρ : ℝ, (3 : ℝ) / 4 ≤ ρ →
        let u : ℝ := 1 / (4 * ρ - 2)
        0 < u ∧ u ≤ 1 ∧
        u⁻¹ * (1 + 2 * u) ^ (2 * ρ) = 2 * (2 * ρ - 1) * (2 * ρ / (2 * ρ - 1)) ^ (2 * ρ) := by
  intro ρ hρ
  dsimp only
  have h1 : 0 < 4 * ρ - 2 := by linarith
  have h2 : 0 < 2 * ρ - 1 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one h1]
    linarith
  · have e : 1 + 2 * (1 / (4 * ρ - 2)) = 2 * ρ / (2 * ρ - 1) := by
      field_simp
      ring
    rw [e, one_div, inv_inv]
    ring

end RCOT1511

theorem Conjectures.Goldbach.RoughCharOddThreshold1511AndBilinearBetti : (by
  classical
  let HH (x y : ℝ) : ℝ := x * Real.log x - y * Real.log y - (x - y) * Real.log (x - y)
  let Pfn (x : ℝ) : ℝ := x * Real.log 2 + HH (1 + x) (1 - x)
  let Mfn (x y : ℝ) : ℝ := (x - y) * Real.log 2 + HH x (x - y)
  exact
    (∀ (x : ℝ) (N : ℕ), 1 ≤ x → x ≤ 2 → 1 ≤ N →
      let v : ℝ := (x - 1) / (x + 1)
      let S : ℝ := 2 * ∑ j ∈ Finset.range N, v ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
      0 ≤ Real.log x - S ∧
      Real.log x - S ≤ 2 * v ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - v ^ 2))) ∧
    ((∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Pfn θ / (1 - θ) = θ * Real.log 2 / (1 - θ) + HH ((1 + θ) / (1 - θ)) 1) ∧
      StrictMonoOn (fun θ => Pfn θ / (1 - θ)) (Set.Ioo 0 1) ∧
      Pfn (1 / 2) / (1 - 1 / 2) = Real.log (729 / 4) / 2 ∧
      (∀ q θ : ℝ, 0 < q → 1 / 2 < θ → θ < 1 →
        Pfn θ < (1 - θ) * (Real.log q / 2) → (729 : ℝ) / 4 < q) ∧
      (∀ θ s0 : ℝ, 0 < θ → θ < 1 →
        StrictMonoOn (fun y => s0 - Mfn θ (θ - y) / y) (Set.Ioo 0 θ))) ∧
    (let s0 : ℝ := Real.log 1508 / 2
     let θ0 : ℝ := 643189 / 1000000
     let β0 : ℝ := 559095 / 1000000
     (9544 : ℝ) / 1000000000 < (1 - θ0) * s0 - Pfn θ0 ∧
     (3634 : ℝ) / 1000000000 < (θ0 - β0) * s0 - Mfn θ0 β0) ∧
    ((∀ {K : Type} [Field K] (u v : K),
      1 + u ≠ 0 → 1 + v ≠ 0 → 1 - u * v ≠ 0 →
      let x : K := -u / (1 + u)
      let y : K := -v / (1 + v)
      1 + x + y = (1 - u * v) / ((1 + u) * (1 + v)) ∧
      (x + y) / (1 + x + y) = -(u + v + 2 * u * v) / (1 - u * v)) ∧
      (∀ u v : ℝ, 0 < u → 0 < v → u * v < 1 →
        (1 + 2 * u) ^ 2 ≤ (u + v + 2 * u * v) / (v * (1 - u * v)) ∧
        ((u + v + 2 * u * v) / (v * (1 - u * v)) = (1 + 2 * u) ^ 2 ↔ v = 1 / (1 + 2 * u))) ∧
      (∀ ρ : ℝ, (3 : ℝ) / 4 ≤ ρ →
        let u : ℝ := 1 / (4 * ρ - 2)
        0 < u ∧ u ≤ 1 ∧
        u⁻¹ * (1 + 2 * u) ^ (2 * ρ) = 2 * (2 * ρ - 1) * (2 * ρ / (2 * ρ - 1)) ^ (2 * ρ)))) := by
  intro HH Pfn Mfn
  exact ⟨RCOT1511.part1, ⟨RCOT1511.P_eq, RCOT1511.F_strict, RCOT1511.F_half, RCOT1511.q_bound,
    RCOT1511.M_strict⟩, RCOT1511.part3, RCOT1511.part4a, RCOT1511.part4b, RCOT1511.part4c⟩
