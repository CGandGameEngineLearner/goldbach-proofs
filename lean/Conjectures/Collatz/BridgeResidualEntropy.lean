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

theorem Conjectures.Collatz.BridgeResidualEntropy : (by
  classical
  exact (∀ (I J : Finset ℕ) (p q : ℕ → ℝ) (r s : ℕ → ℕ), (∀ i ∈ I, 0 < p i) → (∀ j ∈ J, 0 < q j) → (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 → let g : ℕ → ℝ := fun t => ∑ i ∈ I, if r i = t then p i else 0; (∀ t : ℕ, g t = ∑ j ∈ J, if s j = t then q j else 0) → let P : ℕ → ℕ → ℝ := fun i j => if r i = s j then p i * q j / g (r i) else 0; let K : (ℕ → ℕ → ℝ) → ℝ := fun G => ∑ i ∈ I, ∑ j ∈ J, G i j * Real.log (G i j / P i j); let F : (ℕ → ℕ → ℝ) → Prop := fun f => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j ∧ (r i ≠ s j → f i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, f i j) ≤ p i) ∧ (∀ j ∈ J, (∑ i ∈ I, f i j) ≤ q j); let C : (ℕ → ℕ → ℝ) → Prop := fun Q => (∀ i ∈ I, ∀ j ∈ J, 0 ≤ Q i j ∧ (r i ≠ s j → Q i j = 0)) ∧ (∀ i ∈ I, (∑ j ∈ J, Q i j) = p i) ∧ (∀ j ∈ J, (∑ i ∈ I, Q i j) = q j); ∀ f : ℕ → ℕ → ℝ, F f → let w : ℝ := 1 - ∑ i ∈ I, ∑ j ∈ J, f i j; ∃ Q : ℕ → ℕ → ℝ, C Q ∧ (∀ i ∈ I, ∀ j ∈ J, f i j ≤ Q i j) ∧ K Q ≤ K f + w * (1 / 4 - Real.log w))) := by
  classical
  intro I J p q r s hp hq hp1 hq1 g hg P K F C f hf w
  exact BridgeEntropy.complete (r := r) (s := s) hp hq hp1 hq1 hg f hf

