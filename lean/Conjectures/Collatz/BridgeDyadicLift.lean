import Mathlib

/-!
Completing a subcoupling within report classes

The residual coupling is conditionally independent given the report. We keep
the logarithms of both residual fractions, paying for mixing by averaging
the binary entropy bounds from the two marginals.
-/

open Finset

namespace BridgeEntropy

/-- The inequality u ≤ sinh u for nonnegative u, applied to −log √y. -/
theorem neg_mul_log {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    -y * Real.log y ≤ √y * (1-y) := by
  rcases hy.eq_or_lt with h | h
  · simp [← h]
  have hpos := Real.sqrt_pos.mpr h
  have hl := Real.log_nonpos hpos.le (Real.sqrt_le_one.mpr hy1)
  have hs := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hl)
  rw [Real.sinh_neg, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, Real.log_sqrt hy] at hs
  have haux : -√y * Real.log y ≤ 1-y := by
    field_simp at hs
    nlinarith only [hs, Real.sq_sqrt hy]
  calc
    _ = √y * (-√y * Real.log y) := by rw [← mul_assoc, mul_neg, ← sq, Real.sq_sqrt hy]
    _ ≤ _ := mul_le_mul_of_nonneg_left haux hpos.le

/-- A scalar inequality for complementary fractions. -/
theorem fraction_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1) :
    x * Real.log x - y * Real.log y ≤ x / 4 := by
  have ht : x * Real.log x ≤ x * (x-1) := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hx
  have hu := neg_mul_log hy (show y ≤ 1 by linarith)
  rw [show 1-y = x by linarith] at hu
  have hv : √y - y ≤ 1 / 4 := by nlinarith only [sq_nonneg (√y - 1/2), Real.sq_sqrt hy]
  rw [show x-1 = -y by linarith] at ht
  nlinarith only [ht, hu, mul_le_mul_of_nonneg_left hv hx]

theorem marginal_bound {p a u : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hs : a+u = p) :
    a * Real.log (a/p) - u * Real.log (u/p) ≤ a / 4 := by
  have h := fraction_bound (div_nonneg ha hp.le) (div_nonneg hu hp.le)
    (by rw [← add_div, hs, div_self hp.ne'])
  convert mul_le_mul_of_nonneg_left h hp.le using 1 <;> field_simp

/-- A log tangent with a zero-mass branch. -/
theorem tangent {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : 0 < a → 0 < b ∧ 0 < x) :
    a * Real.log b + a * Real.log x - a * Real.log a ≤ b*x - a := by
  rcases ha.eq_or_lt with h0 | h0
  · simpa [← h0] using mul_nonneg hb hx
  obtain ⟨hb', hx'⟩ := h h0
  have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb' hx') h0)
  rw [Real.log_div (mul_pos hb' hx').ne' h0.ne', Real.log_mul hb'.ne' hx'.ne'] at ht
  have hu := mul_le_mul_of_nonneg_left ht ha
  rw [mul_sub a (_ / a), mul_div_cancel₀ _ h0.ne'] at hu
  linarith


/-- One marginal supplies a binary entropy upper bound on the cost of
merging two masses f,z. The hypotheses allow either mass to vanish. -/
theorem mix {f z p u a : ℝ} (hf : 0 ≤ f) (hz : 0 ≤ z) (hp : 0 < p)
    (hfu : f ≤ u) (hza : z ≤ a) (hs : a+u = p) :
    (f+z) * Real.log (f+z) ≤ f * Real.log f + z * Real.log z -
      f * Real.log (u/p) - z * Real.log (a/p) := by
  have h0 := add_nonneg hf hz
  have h1 := tangent hf h0 (div_nonneg (hf.trans hfu) hp.le)
    (fun h => ⟨add_pos_of_pos_of_nonneg h hz, div_pos (h.trans_le hfu) hp⟩)
  have h2 := tangent hz h0 (div_nonneg (hz.trans hza) hp.le)
    (fun h => ⟨add_pos_of_nonneg_of_pos hf h, div_pos (h.trans_le hza) hp⟩)
  have h3 : u/p + a/p = 1 := by rw [← add_div, add_comm, hs, div_self hp.ne']
  linarith only [h1, h2, congrArg (fun t : ℝ => (f+z)*t) h3]

theorem split_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x/y) = x * Real.log x - x * Real.log y := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  rw [Real.log_div h.ne' hy.ne', mul_sub]

/-- Average the row and column mixing estimates. The two remaining log
ratios are exactly the terms controlled by the scalar marginal bound. -/
theorem cell {f z p q u v a b g h : ℝ}
    (hf : 0 ≤ f) (hz : 0 ≤ z) (hp : 0 < p) (hq : 0 < q)
    (hfu : f ≤ u) (hfv : f ≤ v) (hza : z ≤ a) (hzb : z ≤ b)
    (hs : a+u = p) (ht : b+v = q) (hg : 0 < g) (hh : a ≤ h)
    (hz' : z = a*b/h) :
    (f+z) * Real.log ((f+z)/(p*q/g)) ≤ f * Real.log (f/(p*q/g)) +
      (z * Real.log (a/p) - f * Real.log (u/p))/2 +
      (z * Real.log (b/q) - f * Real.log (v/q))/2 + z * Real.log (g/h) := by
  have hbase := div_pos (mul_pos hp hq) hg
  have hratio : z * Real.log z - z * Real.log (p*q/g) =
      z * Real.log (a/p) + z * Real.log (b/q) + z * Real.log (g/h) := by
    rcases hz.eq_or_lt with he | he
    · simp [← he]
    have ha := he.trans_le hza
    have hb := he.trans_le hzb
    have hh' := ha.trans_le hh
    rw [hz', Real.log_div (mul_pos ha hb).ne' hh'.ne',
      Real.log_mul ha.ne' hb.ne', Real.log_div (mul_pos hp hq).ne' hg.ne',
      Real.log_mul hp.ne' hq.ne', Real.log_div ha.ne' hp.ne',
      Real.log_div hb.ne' hq.ne', Real.log_div hg.ne' hh'.ne']
    ring
  rw [split_log (add_nonneg hf hz) hbase, split_log hf hbase]
  linarith only [hratio, mix hf hz hp hfu hza hs, mix hf hz hq hfv hzb ht]

variable {ι κ τ : Type*}

/-- The normalized report residual has nonnegative relative entropy.
The proof also treats total residual mass zero. -/
theorem report_bound {S : Finset τ} {g h : τ → ℝ} {w : ℝ}
    (hg : ∀ t ∈ S, 0 < g t) (hh : ∀ t ∈ S, 0 ≤ h t)
    (hg1 : ∑ t ∈ S, g t = 1) (hhw : ∑ t ∈ S, h t = w) :
    (∑ t ∈ S, h t * Real.log (g t / h t)) ≤ -(w * Real.log w) := by
  have hw : 0 ≤ w := hhw ▸ sum_nonneg hh
  calc
    _ ≤ ∑ t ∈ S, (w * g t - h t - h t * Real.log w) := by
      refine sum_le_sum fun t ht => ?_
      have hle : h t ≤ w := hhw ▸ single_le_sum hh ht
      have htang := tangent (hh t ht) hw (hg t ht).le
        (fun hpos => ⟨hpos.trans_le hle, hg t ht⟩)
      rcases (hh t ht).eq_or_lt with h0 | h0
      · simpa [← h0] using mul_nonneg hw (hg t ht).le
      rw [Real.log_div (hg t ht).ne' h0.ne']
      linarith only [htang]
    _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hg1, hhw]; ring


variable [DecidableEq τ]

/-- Total mass carried by report t. -/
def mass (I : Finset ι) (r : ι → τ) (p : ι → ℝ) (t : τ) : ℝ :=
  ∑ i ∈ I, if r i = t then p i else 0

variable {I : Finset ι} {J : Finset κ} {r : ι → τ} {s : κ → τ}

theorem mass_nonneg {p : ι → ℝ} (hp : ∀ i ∈ I, 0 ≤ p i) (t : τ) :
    0 ≤ mass I r p t := by
  unfold mass
  rw [← sum_filter]
  exact sum_nonneg fun i hi => hp i (mem_filter.mp hi).1

theorem le_mass {p : ι → ℝ} (hp : ∀ i ∈ I, 0 ≤ p i) {i : ι} (hi : i ∈ I) :
    p i ≤ mass I r p (r i) := by
  unfold mass
  rw [← sum_filter]
  exact single_le_sum (fun j hj => hp j (mem_filter.mp hj).1) (mem_filter.mpr ⟨hi,rfl⟩)

theorem mass_total (I : Finset ι) (r : ι → τ) (p : ι → ℝ) :
    ∑ t ∈ I.image r, mass I r p t = ∑ i ∈ I, p i := by
  simp only [mass, ← sum_filter]
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem r hi) p

theorem mass_weight (I : Finset ι) (r : ι → τ) (p : ι → ℝ) (v : τ → ℝ) :
    (∑ i ∈ I, p i * v (r i)) = ∑ t ∈ I.image r, mass I r p t * v t := by
  rw [← sum_fiberwise_of_maps_to (t := I.image r) (g := r)
    (fun i hi => mem_image_of_mem r hi)]
  refine sum_congr rfl fun t ht => ?_
  rw [mass, ← sum_filter, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem mass_sub (I : Finset ι) (r : ι → τ) (p u : ι → ℝ) (t : τ) :
    mass I r (fun i => p i - u i) t = mass I r p t - mass I r u t := by
  simp only [mass, ← sum_filter, sum_sub_distrib]

theorem mass_rows (I : Finset ι) (J : Finset κ) (r : ι → τ) (f : ι → κ → ℝ) (t : τ) :
    mass I r (fun i => ∑ j ∈ J, f i j) t =
      ∑ i ∈ I, ∑ j ∈ J, if r i = t then f i j else 0 := by
  simp [mass, sum_ite_irrel]

/-- Subtracting a supported table removes the same mass on both sides
of every report. -/
theorem residual_mass {p : ι → ℝ} {q : κ → ℝ} {f : ι → κ → ℝ}
    (hg : ∀ t, mass I r p t = mass J s q t)
    (hf : ∀ i ∈ I, ∀ j ∈ J, r i ≠ s j → f i j = 0) (t : τ) :
    mass I r (fun i => p i - ∑ j ∈ J, f i j) t =
      mass J s (fun j => q j - ∑ i ∈ I, f i j) t := by
  rw [mass_sub, mass_sub, hg, mass_rows I J r f, mass_rows J I s (fun j i => f i j),
    sum_comm (s := J) (t := I)]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases h : r i = s j
  · rw [h]
  · simp [hf i hi j hj h]

/-- The product coupling inside each report. Total division is harmless
on reports with no residual mass. -/
noncomputable def couple (r : ι → τ) (s : κ → τ) (a : ι → ℝ) (b : κ → ℝ) (h : τ → ℝ)
    (i : ι) (j : κ) : ℝ :=
  if r i = s j then a i * b j / h (r i) else 0

theorem couple_swap (r : ι → τ) (s : κ → τ) (a : ι → ℝ) (b : κ → ℝ) (h : τ → ℝ)
    (i : ι) (j : κ) : couple r s a b h i j = couple s r b a h j i := by
  unfold couple
  by_cases he : r i = s j
  · simp [he, mul_comm]
  · simp [he, Ne.symm he]

theorem couple_rows {a : ι → ℝ} {b : κ → ℝ} {h : τ → ℝ}
    (ha : ∀ i ∈ I, 0 ≤ a i)
    (h1 : ∀ t, h t = mass I r a t) (h2 : ∀ t, h t = mass J s b t)
    (i : ι) (hi : i ∈ I) : ∑ j ∈ J, couple r s a b h i j = a i := by
  calc
    _ = a i * mass J s b (r i) / h (r i) := by
      rw [mass, mul_sum, sum_div]
      refine sum_congr rfl fun j _ => ?_
      by_cases he : r i = s j
      · simp [couple, he]
      · simp [couple, he, Ne.symm he]
    _ = a i := by
      rw [← h2]
      rcases (ha i hi).eq_or_lt with he | he
      · simp [← he]
      have hh : 0 < h (r i) := by rw [h1]; exact he.trans_le (le_mass ha hi)
      exact mul_div_cancel_right₀ _ hh.ne'

/-- Summing the row half of the mixing estimate incurs at most one
eighth of the residual mass. It applies to the transpose as well. -/
theorem sum_marginal {p a u : ι → ℝ} {z f : ι → κ → ℝ}
    (hp : ∀ i ∈ I, 0 < p i) (ha : ∀ i ∈ I, 0 ≤ a i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (h : ∀ i ∈ I, a i + u i = p i)
    (hz : ∀ i ∈ I, (∑ j ∈ J, z i j) = a i)
    (hf : ∀ i ∈ I, (∑ j ∈ J, f i j) = u i) :
    (∑ i ∈ I, ∑ j ∈ J, (z i j * Real.log (a i / p i) -
       f i j * Real.log (u i / p i))/2) ≤ (∑ i ∈ I, a i)/8 := by
  rw [sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_div, sum_sub_distrib, ← sum_mul, ← sum_mul, hz i hi, hf i hi]
  linarith only [marginal_bound (hp i hi) (ha i hi) (hu i hi) (h i hi)]


/-- A subcoupling can be completed within each report. The two
marginals each cost at most w/8, and the report term costs at most −w log w. -/
theorem complete {p : ι → ℝ} {q : κ → ℝ}
    (hp : ∀ i ∈ I, 0 < p i) (hq : ∀ j ∈ J, 0 < q j)
    (hp1 : (∑ i ∈ I, p i) = 1) (hq1 : (∑ j ∈ J, q j) = 1)
    (hg : ∀ t, mass I r p t = mass J s q t) (f : ι → κ → ℝ)
    (hf : (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ (r i ≠ s j → f i j = 0)) ∧
      (∀ i ∈ I, (∑ j ∈ J, f i j) ≤ p i) ∧ (∀ j ∈ J, (∑ i ∈ I, f i j) ≤ q j)) :
    let P := couple r s p q (mass I r p)
    let K := fun G : ι → κ → ℝ => ∑ i ∈ I, ∑ j ∈ J, G i j * Real.log (G i j / P i j)
    let w := 1 - ∑ i ∈ I, ∑ j ∈ J, f i j
    ∃ Q : ι → κ → ℝ, ((∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ (r i ≠ s j → Q i j = 0)) ∧
      (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j)) ∧
      (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ K Q ≤ K f + w * (1 / 4 - Real.log w) := by
  intro P K w
  obtain ⟨hf, hr, hc⟩ := hf
  let u i := ∑ j ∈ J, f i j
  let v j := ∑ i ∈ I, f i j
  let a i := p i - u i
  let b j := q j - v j
  let g := mass I r p
  let h := mass I r a
  let z := couple r s a b h
  let Q i j := f i j + z i j
  have hu : ∀ i ∈ I, 0 ≤ u i := fun i hi => sum_nonneg fun j hj => (hf i hi j hj).1
  have hv : ∀ j ∈ J, 0 ≤ v j := fun j hj => sum_nonneg fun i hi => (hf i hi j hj).1
  have ha : ∀ i ∈ I, 0 ≤ a i := fun i hi => sub_nonneg.mpr (hr i hi)
  have hb : ∀ j ∈ J, 0 ≤ b j := fun j hj => sub_nonneg.mpr (hc j hj)
  have hau : ∀ i ∈ I, a i + u i = p i := fun i _ => sub_add_cancel _ _
  have hbv : ∀ j ∈ J, b j + v j = q j := fun j _ => sub_add_cancel _ _
  have haw : (∑ i ∈ I, a i) = w := by dsimp only [a, u, w]; rw [sum_sub_distrib, hp1]
  have hbw : (∑ j ∈ J, b j) = w := by
    dsimp only [b, v, w]
    rw [sum_sub_distrib, hq1, sum_comm (s := J) (t := I)]
  have hgpos : ∀ i ∈ I, 0 < g (r i) := fun i hi =>
    (hp i hi).trans_le (le_mass (r := r) (fun k hk => (hp k hk).le) hi)
  have hab : ∀ t, h t = mass J s b t :=
    residual_mass (f := f) hg fun i hi j hj => (hf i hi j hj).2
  have hz : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ z i j := by
    intro i hi j hj
    unfold z couple
    split
    · exact div_nonneg (mul_nonneg (ha i hi) (hb j hj)) (mass_nonneg ha _)
    · exact le_rfl
  have hzrow : ∀ i ∈ I, (∑ j ∈ J, z i j) = a i :=
    couple_rows (r := r) (h := h) ha (fun _ => rfl) hab
  have hzcol : ∀ j ∈ J, (∑ i ∈ I, z i j) = b j := by
    intro j hj
    calc
      _ = ∑ i ∈ I, couple s r b a h j i :=
        sum_congr rfl fun i _ => couple_swap r s a b h i j
      _ = b j := couple_rows (s := r) (b := a) hb hab (fun _ => rfl) j hj
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi j hj
    refine ⟨add_nonneg (hf i hi j hj).1 (hz i hi j hj), fun he => ?_⟩
    simp [Q, z, couple, he, (hf i hi j hj).2 he]
  · intro i hi
    dsimp only [Q]
    rw [sum_add_distrib, hzrow i hi, add_comm]
    exact hau i hi
  · intro j hj
    dsimp only [Q]
    rw [sum_add_distrib, hzcol j hj, add_comm]
    exact hbv j hj
  · exact fun i hi j hj => le_add_of_nonneg_right (hz i hi j hj)
  let X i j := (z i j * Real.log (a i / p i) - f i j * Real.log (u i / p i))/2
  let Y i j := (z i j * Real.log (b j / q j) - f i j * Real.log (v j / q j))/2
  let D i j := z i j * Real.log (g (r i) / h (r i))
  have hcell : ∀ i ∈ I, ∀ j ∈ J, Q i j * Real.log (Q i j / P i j) ≤
      f i j * Real.log (f i j / P i j) + X i j + Y i j + D i j := by
    intro i hi j hj
    by_cases he : r i = s j
    · have hP : P i j = p i * q j / g (r i) := ite_eq_left he
      have hz' : z i j = a i * b j / h (r i) := ite_eq_left he
      have hza : z i j ≤ a i := (single_le_sum (hz i hi) hj).trans_eq (hzrow i hi)
      have hzb : z i j ≤ b j :=
        (single_le_sum (fun k hk => hz k hk j hj) hi).trans_eq (hzcol j hj)
      rw [hP]
      exact cell (hf i hi j hj).1 (hz i hi j hj) (hp i hi) (hq j hj)
        (single_le_sum (fun k hk => (hf i hi k hk).1) hj)
        (single_le_sum (fun k hk => (hf k hk j hj).1) hi)
        hza hzb (hau i hi) (hbv j hj) (hgpos i hi) (le_mass ha hi) hz'
    · have hz0 : z i j = 0 := ite_eq_right he
      simp [Q, X, Y, D, hz0, (hf i hi j hj).2 he]
  have hx : (∑ i ∈ I, ∑ j ∈ J, X i j) ≤ w/8 := by
    rw [← haw]
    exact sum_marginal (f := f) hp ha hu hau hzrow (fun _ _ => rfl)
  have hy : (∑ i ∈ I, ∑ j ∈ J, Y i j) ≤ w/8 := by
    rw [sum_comm, ← hbw]
    exact sum_marginal (f := fun j i => f i j) (z := fun j i => z i j)
      hq hb hv hbv hzcol (fun _ _ => rfl)
  have hd : (∑ i ∈ I, ∑ j ∈ J, D i j) ≤ -(w * Real.log w) := by
    calc
      _ = ∑ i ∈ I, a i * Real.log (g (r i) / h (r i)) := by
        refine sum_congr rfl fun i hi => ?_
        dsimp only [D]
        rw [← sum_mul, hzrow i hi]
      _ = ∑ t ∈ I.image r, h t * Real.log (g t / h t) :=
        mass_weight I r a (fun t => Real.log (g t / h t))
      _ ≤ _ := by
        refine report_bound (fun t ht => ?_) (fun t _ => mass_nonneg ha t)
          ((mass_total I r p).trans hp1) ((mass_total I r a).trans haw)
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        exact hgpos i hi
  have hsum := sum_le_sum (s := I) fun i hi => sum_le_sum (s := J) (hcell i hi)
  simp only [sum_add_distrib] at hsum
  unfold K
  linarith only [hsum, hx, hy, hd]

end BridgeEntropy

namespace DyadicControl

open Real Finset

theorem fee {w : ℝ} (hw : 0 ≤ w) :
    (1-w) * Real.log 2 + w * (1/4-Real.log w) ≤ 3/2 * Real.log 2 := by
  rcases hw.eq_or_lt with h | h
  · rw [← h]; linarith [Real.log_two_gt_d9]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 2*(2*w) by positivity))
  rw [Real.log_inv, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h.ne'] at ht
  have ha := mul_le_mul_of_nonneg_left ht hw
  have he : w * (2 * (2*w))⁻¹ = 1/4 := by field_simp; ring
  nlinarith only [ha, he, Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 3/4 by linarith [Real.log_two_lt_d9]) hw]

noncomputable def layers (N : ℕ) (x p : ℝ) :=
  ∑ k ∈ Finset.range N, max (x - 2^k * p) 0

theorem peel (N : ℕ) {x p : ℝ} (hp : p ≤ x) :
    layers (N+1) x p = layers N x (2*p) + (x-p) := by
  unfold layers
  rw [sum_range_succ', pow_zero, one_mul, max_eq_left (sub_nonneg.mpr hp)]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [pow_succ, mul_assoc])

theorem empty_layers (N : ℕ) {x p : ℝ} (hp : 0 ≤ p) (hl : x ≤ p) :
    layers N x p = 0 := by
  refine sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr ?_)
  exact hl.trans (le_mul_of_one_le_left hp (one_le_pow₀ (by norm_num)))

theorem shift_log {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log (x/p) = Real.log (x/(2*p)) + Real.log 2 := by
  rw [Real.log_div hx.ne' hp.ne', Real.log_div hx.ne' (by positivity),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  ring

theorem chord {x p : ℝ} (hp : 0 < p) (hl : p ≤ x) (hu : x ≤ 2*p) :
    x * Real.log (x/p) ≤ 2*(x-p)*Real.log 2 := by
  let u := x/p
  have h1 : 1 ≤ u := (one_le_div hp).mpr hl
  have h2 : u ≤ 2 := (div_le_iff₀ hp).mpr hu
  have h := Real.convexOn_mul_log.2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul, show (2-u)*1+(u-1)*2 = u by ring, Real.log_one] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  unfold u at h'
  field_simp at h'
  linarith

theorem upper_aux (N : ℕ) {x p : ℝ} (hp : 0 < p) (hl : p ≤ x) (hu : x ≤ 2^N * p) :
    x * Real.log (x/p) ≤ (layers N x p + x - p) * Real.log 2 := by
  induction N generalizing p with
  | zero =>
    rw [pow_zero, one_mul] at hu
    rw [le_antisymm hl hu, empty_layers 0 (hp.trans_le hl).le le_rfl,
      div_self (hp.trans_le hl).ne', Real.log_one]
    ring_nf
    exact le_rfl
  | succ N ih =>
    rw [peel N hl]
    rcases le_total x (2*p) with h | h
    · rw [empty_layers N (by positivity) h]
      linarith [chord hp hl h]
    · rw [pow_succ, mul_assoc] at hu
      rw [shift_log (hp.trans_le hl) hp]
      linarith only [ih (by positivity) h hu]

theorem upper (N : ℕ) {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hcap : x ≤ 2^N * p) :
    x * Real.log (x/p) ≤ ((∑ k ∈ Finset.range N, max (x - 2^k * p) 0) + x) * Real.log 2 := by
  change x * Real.log (x/p) ≤ (layers N x p + x) * Real.log 2
  rcases le_or_gt x p with hl | hl
  · rw [empty_layers N hp hl, zero_add]
    apply mul_le_mul_of_nonneg_left _ hx
    rcases hx.eq_or_lt with he | he
    · rw [← he, zero_div, Real.log_zero]; linarith [Real.log_two_gt_d9]
    have hp' := he.trans_le hl
    exact Real.log_le_log (by positivity) ((div_le_iff₀ (he.trans_le hl)).mpr (by linarith))
  have hp' : 0 < p := lt_of_le_of_ne hp fun e => by
    rw [← e, mul_zero] at hcap
    linarith
  exact (upper_aux N hp' hl.le hcap).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ hp) (by linarith [Real.log_two_gt_d9]))

theorem lower_aux (N : ℕ) {x p : ℝ} (hp : 0 < p) (hl : p ≤ x) :
    layers N x p * Real.log 2 ≤ x * Real.log (x/p) := by
  have hx := hp.trans_le hl
  induction N generalizing p with
  | zero =>
    simp only [layers, range_zero, sum_empty, zero_mul]
    exact mul_nonneg hx.le (Real.log_nonneg ((one_le_div hp).mpr hl))
  | succ N ih =>
    rw [peel N hl]
    rcases le_total x (2*p) with h | h
    · rw [empty_layers N (by positivity) h, zero_add]
      have hc := Real.log_le_sub_one_of_pos (div_pos hp hx)
      rw [Real.log_div hp.ne' hx.ne'] at hc
      have hh := mul_le_mul_of_nonneg_right hc hx.le
      rw [sub_mul _ 1, div_mul_cancel₀ _ hx.ne'] at hh
      rw [Real.log_div hx.ne' hp.ne']
      linarith only [hh, mul_le_mul_of_nonneg_left
        (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) (sub_nonneg.mpr hl)]
    · rw [shift_log hx hp]
      linarith only [ih (by positivity) h, mul_pos hp
        (show 0 < Real.log 2 by linarith [Real.log_two_gt_d9])]

theorem lower (N : ℕ) {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (habs : p = 0 → x = 0) :
    (∑ k ∈ Finset.range N, max (x - 2^k * p) 0) * Real.log 2 ≤
      x * Real.log (x/p) + p / Real.exp 1 := by
  change layers N x p * Real.log 2 ≤ _
  rcases hx.eq_or_lt with he | he
  · rw [← he, empty_layers N hp hp, zero_mul, zero_mul, zero_add]
    exact div_nonneg hp (Real.exp_pos _).le
  have hp' := lt_of_le_of_ne hp fun h => he.ne' (habs h.symm)
  rcases le_total p x with h | h
  · exact (lower_aux N hp' h).trans (le_add_of_nonneg_right (by positivity))
  have ht := Real.log_le_sub_one_of_pos (show 0 < p / Real.exp 1 / x by positivity)
  rw [Real.log_div (by positivity) he.ne', Real.log_div hp'.ne' (Real.exp_pos _).ne',
    Real.log_exp] at ht
  have hm := mul_le_mul_of_nonneg_right ht hx
  rw [sub_mul _ 1, div_mul_cancel₀ _ he.ne'] at hm
  rw [empty_layers N hp h, Real.log_div he.ne' hp'.ne']
  linarith only [hm]

end DyadicControl

open DyadicControl

theorem Conjectures.Collatz.BridgeDyadicLift : (by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ) (E : ℕ → ℕ → Prop), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let K : (ℕ → ℕ → ℝ) → ℝ := fun G => ∑ i ∈ I, ∑ j ∈ J, G i j * Real.log (G i j / P i j); let F : (ℕ → ℕ → ℝ) → Prop := fun f => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ (r i ≠ s j → f i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, f i j) ≤ p i) ∧ (∀ j ∈ J, (∑ i ∈ I, f i j) ≤ q j); let C : (ℕ → ℕ → ℝ) → Prop := fun Q => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ (r i ≠ s j → Q i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j); ∀ (N : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (∀ i ∈ I, ∀ j ∈ J, r i = s j → 1 ≤ (2 : ℝ) ^ N * P i j) → let B : (ℕ → ℕ → ℝ) → ℝ := fun f => ∑ i ∈ I, ∑ j ∈ J, ∑ n ∈ Finset.range N, max (f i j - (2 : ℝ) ^ n * P i j) 0; let A : (ℕ → ℕ → ℝ) → Prop := fun f => F f ∧ (∀ i ∈ I, ∀ j ∈ J, ¬ E i j → f i j = 0) ∧ (∑ i ∈ I, ∑ j ∈ J, f i j) = δ; let H : (ℕ → ℕ → ℝ) → Prop := fun Q => C Q ∧ δ ≤ ∑ i ∈ I, ∑ j ∈ J, if E i j then Q i j else 0; (∀ f, A f → ∃ Q, H Q ∧ (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ K Q / Real.log 2 ≤ B f + 3 / 2) ∧ (∀ Q, H Q → ∃ f, A f ∧ (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ B f ≤ K Q / Real.log 2 + 1 / (Real.exp 1 * Real.log 2)))) := by
  classical
  intro I J p q r s E hp hq hp1 hq1 g hg P K F C N δ hδ hδ1 hcap B A H
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : ∀ i ∈ I, 0 ≤ p i := fun i hi => (hp i hi).le
  have hP0 : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ P i j := by
    intro i hi j hj
    by_cases he : r i = s j
    · by_contra! hn
      exact (not_lt_of_ge ((show (0:ℝ) ≤ 1 by norm_num).trans (hcap i hi j hj he)))
        (mul_neg_of_pos_of_neg (by positivity) hn)
    · simp [P, he]
  have hPr : ∀ i ∈ I, (∑ j ∈ J, P i j) = p i :=
    BridgeEntropy.couple_rows (r := r) (s := s) (h := g) (b := q)
      hp0 (fun _ => rfl) hg
  have hP1 : (∑ i ∈ I, ∑ j ∈ J, P i j) = 1 := (sum_congr rfl hPr).trans hp1
  constructor
  · rintro f ⟨hf, he, hm⟩
    obtain ⟨Q, hQ, hdom, hfee⟩ :=
      BridgeEntropy.complete (r := r) (s := s) hp hq hp1 hq1 hg f hf
    refine ⟨Q, ⟨hQ, ?_⟩, hdom, ?_⟩
    · rw [← hm]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases h : E i j
      · simpa [h] using hdom i hi j hj
      · simp [h, he i hi j hj h]
    · have hu : K f ≤ (B f + δ) * Real.log 2 := by
        have hf1 : ∀ i ∈ I, ∀ j ∈ J, f i j ≤ 2^N * P i j := by
          intro i hi j hj
          by_cases h : r i = s j
          · have hn : f i j ≤ ∑ k ∈ J, f i k :=
              single_le_sum (fun k hk => (hf.1 i hi k hk).1) hj
            have hpi := (single_le_sum hp0 hi).trans_eq hp1
            exact hn.trans ((hf.2.1 i hi).trans (hpi.trans (hcap i hi j hj h)))
          · rw [(hf.1 i hi j hj).2 h]
            exact mul_nonneg (by positivity) (hP0 i hi j hj)
        have hu := sum_le_sum (s := I) fun i hi => sum_le_sum (s := J) fun j hj =>
          upper N (hf.1 i hi j hj).1 (hP0 i hi j hj) (hf1 i hi j hj)
        simp only [← sum_mul, sum_add_distrib] at hu
        rw [hm] at hu
        exact hu
      change K Q ≤ K f + (1 - ∑ i ∈ I, ∑ j ∈ J, f i j) *
        (1 / 4 - Real.log (1 - ∑ i ∈ I, ∑ j ∈ J, f i j)) at hfee
      rw [hm] at hfee
      apply (div_le_iff₀ hl).mpr
      linarith only [hu, hfee, fee (sub_nonneg.mpr hδ1)]
  · rintro Q ⟨hQ, he⟩
    let d i j := if E i j then Q i j else 0
    let m := ∑ i ∈ I, ∑ j ∈ J, d i j
    let c := δ / m
    let f i j := c * d i j
    have hδm : δ ≤ m := he
    have hm := hδ.trans hδm
    have hc : 0 ≤ c := div_nonneg hδ hm
    have hc1 : c ≤ 1 := by
      rcases hm.eq_or_lt with h | h
      · simp [c, ← h]
      · exact (div_le_iff₀ h).mpr (by simpa using hδm)
    have hcm : c * m = δ := by
      rcases hm.eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact le_antisymm hδ (hδm.trans_eq h.symm)
      · exact div_mul_cancel₀ _ h.ne'
    have hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j ∧ d i j ≤ Q i j := by
      intro i hi j hj
      unfold d
      split <;> simp [(hQ.1 i hi j hj).1]
    have hf : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j :=
      fun i hi j hj => mul_nonneg hc (hd i hi j hj).1
    have hdom : ∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j :=
      fun i hi j hj => (mul_le_of_le_one_left (hd i hi j hj).1 hc1).trans (hd i hi j hj).2
    refine ⟨f, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, hdom, ?_⟩
    · intro i hi j hj
      refine ⟨hf i hi j hj, fun h => ?_⟩
      exact le_antisymm ((hdom i hi j hj).trans_eq ((hQ.1 i hi j hj).2 h)) (hf i hi j hj)
    · intro i hi
      exact (sum_le_sum (hdom i hi)).trans_eq (hQ.2.1 i hi)
    · intro j hj
      exact (sum_le_sum (fun i hi => hdom i hi j hj)).trans_eq (hQ.2.2 j hj)
    · intro i hi j hj h
      simp [f, d, h]
    · simp only [f, ← mul_sum]
      exact hcm
    · have hmono : B f ≤ B Q := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun n _ => ?_
        exact max_le_max (sub_le_sub_right (hdom i hi j hj) _) le_rfl
      have hzero : ∀ i ∈ I, ∀ j ∈ J, P i j = 0 → Q i j = 0 := by
        intro i hi j hj hz
        apply (hQ.1 i hi j hj).2
        intro h
        have hh := hcap i hi j hj h
        norm_num [hz] at hh
      have hlow : B Q * Real.log 2 ≤ K Q + 1 / Real.exp 1 := by
        have hh := sum_le_sum (s := I) fun i hi => sum_le_sum (s := J) fun j hj =>
          lower N (hQ.1 i hi j hj).1 (hP0 i hi j hj) (hzero i hi j hj)
        simp only [← sum_mul, sum_add_distrib, ← sum_div] at hh
        rw [hP1] at hh
        exact hh
      rw [div_mul_eq_div_div, ← add_div]
      exact hmono.trans ((le_div_iff₀ hl).mpr hlow)
