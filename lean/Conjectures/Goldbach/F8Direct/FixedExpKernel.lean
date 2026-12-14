import Conjectures.Goldbach.F8Direct.FixedAutoIntervals

namespace F8Direct.FixedExp
open FixedPoint

section
def poly5Program (bs : List Bounds) : List Step := [
  ⟨.rational (-1) 120, bs.getD 0 zeroBound⟩,
  ⟨.mul 1 0, bs.getD 1 zeroBound⟩,
  ⟨.rational 1 24, bs.getD 2 zeroBound⟩,
  ⟨.add 0 1, bs.getD 3 zeroBound⟩,
  ⟨.mul 4 0, bs.getD 4 zeroBound⟩,
  ⟨.rational (-1) 6, bs.getD 5 zeroBound⟩,
  ⟨.add 0 1, bs.getD 6 zeroBound⟩,
  ⟨.mul 7 0, bs.getD 7 zeroBound⟩,
  ⟨.rational 1 2, bs.getD 8 zeroBound⟩,
  ⟨.add 0 1, bs.getD 9 zeroBound⟩,
  ⟨.mul 10 0, bs.getD 10 zeroBound⟩,
  ⟨.rational (-1) 1, bs.getD 11 zeroBound⟩,
  ⟨.add 0 1, bs.getD 12 zeroBound⟩,
  ⟨.mul 13 0, bs.getD 13 zeroBound⟩,
  ⟨.rational 1 1, bs.getD 14 zeroBound⟩,
  ⟨.add 0 1, bs.getD 15 zeroBound⟩
]

def poly6Program (bs : List Bounds) : List Step := [
  ⟨.rational 1 720, bs.getD 0 zeroBound⟩,
  ⟨.mul 1 0, bs.getD 1 zeroBound⟩,
  ⟨.rational (-1) 120, bs.getD 2 zeroBound⟩,
  ⟨.add 0 1, bs.getD 3 zeroBound⟩,
  ⟨.mul 4 0, bs.getD 4 zeroBound⟩,
  ⟨.rational 1 24, bs.getD 5 zeroBound⟩,
  ⟨.add 0 1, bs.getD 6 zeroBound⟩,
  ⟨.mul 7 0, bs.getD 7 zeroBound⟩,
  ⟨.rational (-1) 6, bs.getD 8 zeroBound⟩,
  ⟨.add 0 1, bs.getD 9 zeroBound⟩,
  ⟨.mul 10 0, bs.getD 10 zeroBound⟩,
  ⟨.rational 1 2, bs.getD 11 zeroBound⟩,
  ⟨.add 0 1, bs.getD 12 zeroBound⟩,
  ⟨.mul 13 0, bs.getD 13 zeroBound⟩,
  ⟨.rational (-1) 1, bs.getD 14 zeroBound⟩,
  ⟨.add 0 1, bs.getD 15 zeroBound⟩,
  ⟨.mul 16 0, bs.getD 16 zeroBound⟩,
  ⟨.rational 1 1, bs.getD 17 zeroBound⟩,
  ⟨.add 0 1, bs.getD 18 zeroBound⟩
]

def tracePoly5 (xhiB : Bounds) : List Bounds :=
  FixedAutoIntervals.traceBounds [xhiB] ((poly5Program []).map Step.op)

def tracePoly6 (xloB : Bounds) : List Bounds :=
  FixedAutoIntervals.traceBounds [xloB] ((poly6Program []).map Step.op)

def checkBase (logB uB vB : Bounds) : Bool :=
  let xlo := (3 * logB.lo) / 256
  let xhi := FixedAutoIntervals.ceilDiv (3 * logB.hi) 256
  let xloB : Bounds := ⟨xlo, xlo⟩
  let xhiB : Bounds := ⟨xhi, xhi⟩
  let bs5 := tracePoly5 xhiB
  let bs6 := tracePoly6 xloB
  decide (0 ≤ logB.lo ∧ 0 ≤ xlo ∧ 256 * xlo ≤ 3 * logB.lo ∧ 3 * logB.hi ≤ 256 * xhi) &&
  checkProgram FixedConstants.scale [xhiB] (poly5Program bs5) &&
  checkProgram FixedConstants.scale [xloB] (poly6Program bs6) &&
  decide (uB.lo ≤ (bs5.getD 15 zeroBound).lo ∧
    (bs6.getD 18 zeroBound).hi ≤ uB.hi ∧
    MulCheck FixedConstants.scale uB uB vB)
end

noncomputable section

theorem nonneg_of_zero_of_deriv_nonneg {f f' : ℝ → ℝ}
    (h0 : 0 ≤ f 0) (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hpos : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hd u (interior_subset hu)).deriv]
        exact hpos u (interior_subset hu))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

theorem exp_neg_sub_one_ge {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  refine nonneg_of_zero_of_deriv_nonneg (f := fun t => 1 - Real.exp (-t))
    (f' := fun t => Real.exp (-t)) (by norm_num) ?_ ?_ x hx
  · intro t _
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    convert (hasDerivAt_const t (1:ℝ)).sub hexp using 1
    ring
  · intro t _
    exact (Real.exp_pos (-t)).le

theorem exp_neg_ge_one_sub {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ Real.exp (-x) := by
  have h := nonneg_of_zero_of_deriv_nonneg
    (f := fun t => Real.exp (-t) - (1 - t))
    (f' := fun t => 1 - Real.exp (-t)) (by norm_num) ?_ (fun t ht => exp_neg_sub_one_ge ht) x hx
  · linarith
  · intro t _
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    have hp : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      have h0 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      simpa using h0
    convert hexp.sub hp using 1
    ring

theorem exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x^2/2 := by
  have h := nonneg_of_zero_of_deriv_nonneg
    (f := fun t => (1 - t + t^2/2) - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - (1 - t)) (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (exp_neg_ge_one_sub ht)) x hx
  · linarith
  · intro t _
    have h2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u^2/2) (-1 + t) t := by
      have h0 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      convert h0.add h2 using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    convert hp.sub hexp using 1
    ring

theorem exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) : 1 - x + x^2/2 - x^3/6 ≤ Real.exp (-x) := by
  have h := nonneg_of_zero_of_deriv_nonneg
    (f := fun t => Real.exp (-t) - (1 - t + t^2/2 - t^3/6))
    (f' := fun t => (1 - t + t^2/2) - Real.exp (-t)) (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (exp_neg_le_quad ht)) x hx
  · linarith
  · intro t _
    have h2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => u^3/6) (t^2/2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u^2/2 - u^3/6) (-1 + t - t^2/2) t := by
      have h0 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      convert (h0.add h2).sub h3 using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    convert hexp.sub hp using 1
    ring

theorem exp_neg_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2/2 - x^3/6 + x^4/24 := by
  have h := nonneg_of_zero_of_deriv_nonneg
    (f := fun t => (1 - t + t^2/2 - t^3/6 + t^4/24) - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - (1 - t + t^2/2 - t^3/6)) (by norm_num) ?_
    (fun t ht => sub_nonneg.mpr (exp_neg_ge_cubic ht)) x hx
  · linarith
  · intro t _
    have h2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => u^3/6) (t^2/2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
    have h4 : HasDerivAt (fun u : ℝ => u^4/24) (t^3/6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u^2/2 - u^3/6 + u^4/24)
        (-1 + t - t^2/2 + t^3/6) t := by
      have h0 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      convert ((h0.add h2).sub h3).add h4 using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    convert hp.sub hexp using 1
    ring

def expPoly5 (x : ℝ) : ℝ := 1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120

theorem exp_neg_ge_poly5 {x : ℝ} (hx : 0 ≤ x) : expPoly5 x ≤ Real.exp (-x) := by
  have h := nonneg_of_zero_of_deriv_nonneg
    (f := fun t => Real.exp (-t) - expPoly5 t)
    (f' := fun t => (1 - t + t^2/2 - t^3/6 + t^4/24) - Real.exp (-t)) (by norm_num [expPoly5]) ?_
    (fun t ht => sub_nonneg.mpr (exp_neg_le_quartic ht)) x hx
  · linarith
  · intro t _
    have h2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => u^3/6) (t^2/2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
    have h4 : HasDerivAt (fun u : ℝ => u^4/24) (t^3/6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
    have h5 : HasDerivAt (fun u : ℝ => u^5/120) (t^4/24) t := by
      convert (hasDerivAt_pow 5 t).div_const 120 using 1; ring
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u^2/2 - u^3/6 + u^4/24 - u^5/120)
        (-1 + t - t^2/2 + t^3/6 - t^4/24) t := by
      have h0 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      convert (((h0.add h2).sub h3).add h4).sub h5 using 1
      ring
    change HasDerivAt expPoly5 (-1 + t - t^2/2 + t^3/6 - t^4/24) t at hp
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    convert hexp.sub hp using 1
    ring

def expPoly6 (x : ℝ) : ℝ := 1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 + x^6/720

theorem exp_neg_le_poly6 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ expPoly6 x := by
  have h := nonneg_of_zero_of_deriv_nonneg
    (f := fun t => expPoly6 t - Real.exp (-t))
    (f' := fun t => Real.exp (-t) - expPoly5 t) (by norm_num [expPoly6]) ?_
    (fun t ht => sub_nonneg.mpr (exp_neg_ge_poly5 ht)) x hx
  · linarith
  · intro t _
    have h2 : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => u^3/6) (t^2/2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
    have h4 : HasDerivAt (fun u : ℝ => u^4/24) (t^3/6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
    have h5 : HasDerivAt (fun u : ℝ => u^5/120) (t^4/24) t := by
      convert (hasDerivAt_pow 5 t).div_const 120 using 1; ring
    have h6 : HasDerivAt (fun u : ℝ => u^6/720) (t^5/120) t := by
      convert (hasDerivAt_pow 6 t).div_const 720 using 1; ring
    have hp : HasDerivAt (fun u : ℝ => 1 - u + u^2/2 - u^3/6 + u^4/24 - u^5/120 + u^6/720)
        (-1 + t - t^2/2 + t^3/6 - t^4/24 + t^5/120) t := by
      have h0 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (0 - 1) t :=
        (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      convert ((((h0.add h2).sub h3).add h4).sub h5).add h6 using 1
      ring
    change HasDerivAt expPoly6 (-1 + t - t^2/2 + t^3/6 - t^4/24 + t^5/120) t at hp
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    convert hp.sub hexp using 1
    dsimp [expPoly5]; ring

theorem exp_neg_interval {x xlo xhi : ℝ} (h0 : 0 ≤ xlo) (hlo : xlo ≤ x) (hhi : x ≤ xhi) :
    expPoly5 xhi ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ expPoly6 xlo := by
  have hxhi0 : 0 ≤ xhi := h0.trans (hlo.trans hhi)
  constructor
  · exact (exp_neg_ge_poly5 hxhi0).trans (Real.exp_le_exp.mpr (neg_le_neg hhi))
  · exact (Real.exp_le_exp.mpr (neg_le_neg hlo)).trans (exp_neg_le_poly6 h0)

theorem poly5_value (bs : List Bounds) (x : ℝ) :
    (evalProgram [x] (poly5Program bs)).getD 0 0 = expPoly5 x := by
  simp [poly5Program, evalProgram, evalStep, expPoly5]
  ring

theorem poly6_value (bs : List Bounds) (x : ℝ) :
    (evalProgram [x] (poly6Program bs)).getD 0 0 = expPoly6 x := by
  simp [poly6Program, evalProgram, evalStep, expPoly6]
  ring

theorem poly5_bound (bs : List Bounds) (seed : Bounds) :
    (programBounds [seed] (poly5Program bs)).getD 0 zeroBound =
      bs.getD 15 zeroBound := rfl

theorem poly6_bound (bs : List Bounds) (seed : Bounds) :
    (programBounds [seed] (poly6Program bs)).getD 0 zeroBound =
      bs.getD 18 zeroBound := rfl

theorem poly5_contains (bs : List Bounds) {seed : Bounds} {x : ℝ}
    (hx : Contains FixedConstants.scale seed x)
    (hc : checkProgram FixedConstants.scale [seed] (poly5Program bs) = true) :
    Contains FixedConstants.scale (bs.getD 15 zeroBound) (expPoly5 x) := by
  have h := result_sound FixedConstants.scale_pos (poly5Program bs)
    (encloses_cons (encloses_nil FixedConstants.scale) hx) hc 0
  rw [poly5_value, poly5_bound] at h
  exact h

theorem poly6_contains (bs : List Bounds) {seed : Bounds} {x : ℝ}
    (hx : Contains FixedConstants.scale seed x)
    (hc : checkProgram FixedConstants.scale [seed] (poly6Program bs) = true) :
    Contains FixedConstants.scale (bs.getD 18 zeroBound) (expPoly6 x) := by
  have h := result_sound FixedConstants.scale_pos (poly6Program bs)
    (encloses_cons (encloses_nil FixedConstants.scale) hx) hc 0
  rw [poly6_value, poly6_bound] at h
  exact h

theorem point_contains (k : Int) :
    Contains FixedConstants.scale ⟨k, k⟩ ((k : ℝ) / (FixedConstants.scale : ℝ)) := by
  have hD : (0 : ℝ) < (FixedConstants.scale : ℝ) := by exact_mod_cast FixedConstants.scale_pos
  have hne : (FixedConstants.scale : ℝ) ≠ 0 := hD.ne'
  constructor <;> simp [mul_div_cancel₀ _ hne]

theorem checkBase_sound {logB uB vB : Bounds} {y : ℝ}
    (hy : Contains FixedConstants.scale logB y)
    (hc : checkBase logB uB vB = true) :
    Contains FixedConstants.scale uB (Real.exp (-((3 / 256 : ℝ) * y))) ∧
    Contains FixedConstants.scale vB (Real.exp (-((3 / 128 : ℝ) * y))) := by
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨_, hx0, hxlo_int, hxhi_int⟩, hc5⟩, hc6⟩, hulo, huhi, hmulv⟩
  set xlo : Int := (3 * logB.lo) / 256
  set xhi : Int := FixedAutoIntervals.ceilDiv (3 * logB.hi) 256
  set xloR : ℝ := (xlo : ℝ) / (FixedConstants.scale : ℝ)
  set xhiR : ℝ := (xhi : ℝ) / (FixedConstants.scale : ℝ)
  have hD : (0 : ℝ) < (FixedConstants.scale : ℝ) := by exact_mod_cast FixedConstants.scale_pos
  have hxlo_real : (xlo : ℝ) ≤ (FixedConstants.scale : ℝ) * ((3 / 256 : ℝ) * y) := by
    have h1 : ((256 : ℝ) * (xlo : ℝ)) ≤ (3 : ℝ) * (logB.lo : ℝ) := by exact_mod_cast hxlo_int
    have h2 : (logB.lo : ℝ) ≤ (FixedConstants.scale : ℝ) * y := hy.1
    linarith
  have hxhi_real : (FixedConstants.scale : ℝ) * ((3 / 256 : ℝ) * y) ≤ (xhi : ℝ) := by
    have h1 : (3 : ℝ) * (logB.hi : ℝ) ≤ (256 : ℝ) * (xhi : ℝ) := by exact_mod_cast hxhi_int
    have h2 : (FixedConstants.scale : ℝ) * y ≤ (logB.hi : ℝ) := hy.2
    linarith
  have h0R : 0 ≤ xloR := div_nonneg (by exact_mod_cast hx0) hD.le
  have hloR : xloR ≤ (3 / 256 : ℝ) * y := (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hxlo_real)
  have hhiR : (3 / 256 : ℝ) * y ≤ xhiR := (le_div_iff₀ hD).mpr (by simpa [mul_comm] using hxhi_real)
  obtain ⟨hexplo, hexphi⟩ := exp_neg_interval h0R hloR hhiR
  have h5 := poly5_contains (tracePoly5 ⟨xhi, xhi⟩) (point_contains xhi) hc5
  have h6 := poly6_contains (tracePoly6 ⟨xlo, xlo⟩) (point_contains xlo) hc6
  have hu : Contains FixedConstants.scale uB (Real.exp (-((3 / 256 : ℝ) * y))) := by
    constructor
    · have hu1 : (uB.lo : ℝ) ≤ ((tracePoly5 ⟨xhi, xhi⟩).getD 15 zeroBound).lo := by exact_mod_cast hulo
      have hu2 : (FixedConstants.scale : ℝ) * expPoly5 xhiR ≤ (FixedConstants.scale : ℝ) * Real.exp (-((3 / 256 : ℝ) * y)) :=
        mul_le_mul_of_nonneg_left hexplo hD.le
      exact hu1.trans (h5.1.trans hu2)
    · have hu1 : (((tracePoly6 ⟨xlo, xlo⟩).getD 18 zeroBound).hi : ℝ) ≤ uB.hi := by exact_mod_cast huhi
      have hu2 : (FixedConstants.scale : ℝ) * Real.exp (-((3 / 256 : ℝ) * y)) ≤ (FixedConstants.scale : ℝ) * expPoly6 xloR :=
        mul_le_mul_of_nonneg_left hexphi hD.le
      exact (hu2.trans h6.2).trans hu1
  have hv0 := mul_sound FixedConstants.scale_pos hu hu hmulv
  have hv : Contains FixedConstants.scale vB (Real.exp (-((3 / 128 : ℝ) * y))) := by
    have heq : Real.exp (-((3 / 256 : ℝ) * y)) * Real.exp (-((3 / 256 : ℝ) * y)) =
        Real.exp (-((3 / 128 : ℝ) * y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simpa only [heq] using hv0
  exact ⟨hu, hv⟩

end
end F8Direct.FixedExp
