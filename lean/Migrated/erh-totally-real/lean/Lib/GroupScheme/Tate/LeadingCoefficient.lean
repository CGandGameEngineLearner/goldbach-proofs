import Lib.GroupScheme.Tate.CarryWeightMinimum
import Mathlib

/-!
# The leading non-linear coefficient of `[π]` is a unit

Source: `h1-full-proof-audit.md`, §3, lines 103–110: "Thus the minimum nonlinear weight is
`rho_s + d_s/e`, attained only by `X_(prev(s),0)^(p^g_s)`, where `g_s` is the distance from the
previous occupied row. Comparing the kernel ideal with Raynaud's equations proves that this
monomial's coefficient is a unit."

The route taken here replaces the comparison of ideals by an evaluation. The coordinate series of
`[π]` in the row `j` vanishes at a non-zero `π`-torsion point whose coordinates have the known
radii. Two of its terms have the same, largest norm and all other terms are strictly smaller; in
an ultrametric field this forces the two leading terms to have equal norm.

* `norm_sum_lt`, `norm_eq_of_hasSum_zero`, `norm_coeff_eq_one` (Part 1): the dominant-pair lemma
  for a family with sum zero in an ultrametric normed group, and its product form.
* `Coord`, `coord`, `toFamily`, `sum_toFamily`: the coordinates `(s, i)`, `s < h`, `i < d s`, as
  a sigma type, and the bridge to the exponent families of `Tate.CarryWeightMinimum`.
* `norm_prod_eq_rpow_neg_coordWeight`: the norm of a monomial at the point is `p ^ (-weight)`.
* `lt_coordWeight_of_ne`: a non-linear monomial of the character of `j` other than
  `X_(prev(j),0) ^ (p ^ g)` has weight strictly above `ρ j + d j / e`.
* `norm_coef_pow_prev_eq_one` (Part 2): the coefficient of `X_(prev(j),0) ^ (p ^ g)` has norm one.
-/

open Finset

open Tate.CarryWeightMinimum

namespace Tate.LeadingCoefficient

/-! ### Part 1: the dominant-pair lemma -/

section Ultrametric

variable {M : Type*} [SeminormedAddCommGroup M] [IsUltrametricDist M]

/-- In an ultrametric normed group, a finite sum of terms of norm below `ρ > 0` has norm below
`ρ`. -/
theorem norm_sum_lt {ι : Type*} (s : Finset ι) (t : ι → M) {ρ : ℝ} (hρ : 0 < ρ)
    (hlt : ∀ a ∈ s, ‖t a‖ < ρ) : ‖∑ a ∈ s, t a‖ < ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hρ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hlt a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hlt b (Finset.mem_insert_of_mem hb)))

/-- **The dominant-pair lemma.** Let `t` be a family in an ultrametric normed group with sum
zero. If the term `t a₀` has norm `ρ > 0` and every term other than `t a₀` and `t a₁` has norm
below `ρ`, then `t a₁` has norm `ρ`. (Used for audit §3, lines 108–109.) -/
theorem norm_eq_of_hasSum_zero {ι : Type*} {t : ι → M} (hsum : HasSum t 0) {a₀ a₁ : ι}
    (hne : a₀ ≠ a₁) {ρ : ℝ} (hρ : 0 < ρ) (h₀ : ‖t a₀‖ = ρ)
    (hlt : ∀ a, a ≠ a₀ → a ≠ a₁ → ‖t a‖ < ρ) : ‖t a₁‖ = ρ := by
  classical
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp hsum) ρ hρ
  have hT : ‖∑ a ∈ s₀ ∪ {a₀, a₁}, t a‖ < ρ := by
    have h1 := hs₀ (s₀ ∪ {a₀, a₁}) Finset.subset_union_left
    rwa [dist_zero_right] at h1
  have ha₀ : a₀ ∈ s₀ ∪ {a₀, a₁} := by simp
  have ha₁ : a₁ ∈ (s₀ ∪ {a₀, a₁}).erase a₀ := by simp [hne.symm]
  have hR : ‖∑ a ∈ ((s₀ ∪ {a₀, a₁}).erase a₀).erase a₁, t a‖ < ρ :=
    norm_sum_lt _ t hρ fun a ha ↦ by
      have h1 := Finset.mem_erase.mp ha
      have h2 := Finset.mem_erase.mp h1.2
      exact hlt a h2.1 h1.1
  have hTR : ‖∑ a ∈ s₀ ∪ {a₀, a₁}, t a +
      -∑ a ∈ ((s₀ ∪ {a₀, a₁}).erase a₀).erase a₁, t a‖ < ρ :=
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hT (by rwa [norm_neg]))
  have hdecomp : t a₁ = (∑ a ∈ s₀ ∪ {a₀, a₁}, t a +
      -∑ a ∈ ((s₀ ∪ {a₀, a₁}).erase a₀).erase a₁, t a) + -t a₀ := by
    have h1 := Finset.add_sum_erase (s₀ ∪ {a₀, a₁}) t ha₀
    have h2 := Finset.add_sum_erase ((s₀ ∪ {a₀, a₁}).erase a₀) t ha₁
    rw [← h1, ← h2]
    abel
  have hne' : ‖∑ a ∈ s₀ ∪ {a₀, a₁}, t a +
      -∑ a ∈ ((s₀ ∪ {a₀, a₁}).erase a₀).erase a₁, t a‖ ≠ ‖-t a₀‖ := by
    rw [norm_neg, h₀]
    exact hTR.ne
  rw [hdecomp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne', norm_neg, h₀,
    max_eq_right hTR.le]

/-- **The dominant-pair lemma, product form.** Let `t` be a family in an ultrametric normed field
with sum zero, with `t a₀ = c₀ * m₀` and `t a₁ = c₁ * m₁`, where `‖c₀ * m₀‖ = ‖m₁‖ ≠ 0` and every
other term has norm below `‖m₁‖`. Then `‖c₁‖ = 1`. -/
theorem norm_coeff_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    {t : ι → K} (hsum : HasSum t 0) {a₀ a₁ : ι} (hne : a₀ ≠ a₁) {c₀ m₀ c₁ m₁ : K}
    (ht₀ : t a₀ = c₀ * m₀) (ht₁ : t a₁ = c₁ * m₁) (hnorm : ‖c₀ * m₀‖ = ‖m₁‖) (hm : ‖m₁‖ ≠ 0)
    (hlt : ∀ a, a ≠ a₀ → a ≠ a₁ → ‖t a‖ < ‖m₁‖) : ‖c₁‖ = 1 := by
  have hpos : 0 < ‖m₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm)
  have h1 := norm_eq_of_hasSum_zero hsum hne hpos (by rw [ht₀, hnorm]) hlt
  rw [ht₁, norm_mul] at h1
  have h2 : (‖c₁‖ - 1) * ‖m₁‖ = 0 := by
    rw [sub_mul, h1]
    ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hm

end Ultrametric

/-! ### The coordinates and the bridge to exponent families -/

section Coordinates

variable {p h : ℕ} {d : ℕ → ℕ}

/-- The coordinates `X_(s,i)`, `s < h`, `i < d s`, of audit §3, line 103. -/
abbrev Coord (h : ℕ) (d : ℕ → ℕ) : Type := Σ s : Fin h, Fin (d s)

/-- The coordinate `(s, 0)` of an occupied row `s < h`. -/
def coord (d : ℕ → ℕ) {s : ℕ} (hs : s < h) (hd : 0 < d s) : Coord h d := ⟨⟨s, hs⟩, ⟨0, hd⟩⟩

/-- A coordinate with first index `s` and second index `0` is `coord d hs hd`. -/
theorem eq_coord {s : ℕ} (hs : s < h) (hd : 0 < d s) (x : Coord h d) (h1 : (x.1 : ℕ) = s)
    (h2 : (x.2 : ℕ) = 0) : x = coord d hs hd := by
  obtain ⟨⟨s', hs'⟩, ⟨i, hi⟩⟩ := x
  change s' = s at h1
  change i = 0 at h2
  subst h1
  subst h2
  rfl

/-- The exponent family `ℕ → ℕ → ℕ`, in the form used by `Tate.CarryWeightMinimum.coordWeight`,
of an exponent vector on the coordinates; it is zero outside `s < h`, `i < d s`. -/
def toFamily (d : ℕ → ℕ) (a : Coord h d →₀ ℕ) (s i : ℕ) : ℕ :=
  if hs : s < h then if hi : i < d s then a ⟨⟨s, hs⟩, ⟨i, hi⟩⟩ else 0 else 0

/-- The exponent family at the indices of a coordinate is the exponent of that coordinate. -/
theorem toFamily_apply (a : Coord h d →₀ ℕ) (x : Coord h d) :
    toFamily d a (x.1 : ℕ) (x.2 : ℕ) = a x := by
  obtain ⟨⟨s, hs⟩, ⟨i, hi⟩⟩ := x
  have hi' : i < d s := hi
  change toFamily d a s i = _
  unfold toFamily
  rw [dite_eq_left hs, dite_eq_left hi']

/-- A double sum over `s < h`, `i < d s` of a function of the exponent family is the sum over the
coordinates. -/
theorem sum_toFamily {N : Type*} [AddCommMonoid N] (a : Coord h d →₀ ℕ) (G : ℕ → ℕ → ℕ → N) :
    ∑ s ∈ range h, ∑ i ∈ range (d s), G s i (toFamily d a s i) =
      ∑ x : Coord h d, G (x.1 : ℕ) (x.2 : ℕ) (a x) := by
  rw [Fintype.sum_sigma, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.mp hs
  rw [dite_eq_left hs', Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [dite_eq_left hi']
  unfold toFamily
  rw [dite_eq_left hs', dite_eq_left hi']

/-- The weight of the exponent family as a sum over the coordinates. -/
theorem coordWeight_toFamily (r : ℕ → ℚ) (c : ℚ) (a : Coord h d →₀ ℕ) :
    coordWeight h d r c (toFamily d a) =
      ∑ x : Coord h d, (a x : ℚ) * (r (x.1 : ℕ) + ((x.2 : ℕ) : ℚ) * c) := by
  unfold coordWeight
  exact sum_toFamily a fun s i n ↦ (n : ℚ) * (r s + (i : ℚ) * c)

/-- The number of factors of the exponent family is the sum of the exponents. -/
theorem sum_rowSum_toFamily (a : Coord h d →₀ ℕ) :
    ∑ s ∈ range h, rowSum d (toFamily d a) s = ∑ x : Coord h d, a x := by
  unfold rowSum
  exact sum_toFamily a fun _ _ n ↦ n

/-- The character of the exponent family as a sum over the coordinates. -/
theorem character_toFamily (p : ℕ) (a : Coord h d →₀ ℕ) :
    ∑ s ∈ range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s =
      ∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ) := by
  unfold rowSum
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  exact sum_toFamily a fun s _ n ↦ (n : ℤ) * (p : ℤ) ^ s

/-- An exponent vector with at most one factor is zero or a single coordinate. -/
theorem eq_single_of_sum_le_one {ι : Type*} [Fintype ι] (a : ι →₀ ℕ) (hN : ∑ x, a x ≤ 1)
    (ha : a ≠ 0) : ∃ x, a = Finsupp.single x 1 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra hne
    simp only [not_exists, ne_eq, not_not] at hne
    exact ha (Finsupp.ext hne)
  have hsplit := Finset.add_sum_erase Finset.univ (fun y ↦ a y) (Finset.mem_univ x)
  have hx1 : a x = 1 := by omega
  have hrest : ∑ y ∈ Finset.univ.erase x, a y = 0 := by omega
  refine ⟨x, Finsupp.ext fun y ↦ ?_⟩
  by_cases hy : y = x
  · rw [hy, Finsupp.single_eq_same, hx1]
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hy)]
    exact Finset.sum_eq_zero_iff.mp hrest y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)

/-- Two indices below `h` with `p ^ s ≡ p ^ j` modulo `p ^ h - 1` are equal: the only linear
monomials of the character of `j` are the coordinates of the row `j`. -/
theorem eq_of_dvd_pow_sub_pow (hp : 2 ≤ p) {s j : ℕ} (hs : s < h) (hj : j < h)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ s - (p : ℤ) ^ j) : s = j := by
  have hbound : ∀ k, k < h → (1 : ℤ) ≤ (p : ℤ) ^ k ∧ (p : ℤ) ^ k ≤ (p : ℤ) ^ (h - 1) := by
    intro k hk
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ k ≤ p ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hlt : (p : ℤ) ^ (h - 1) < (p : ℤ) ^ h := by
    have h1 : p ^ (h - 1) < p ^ h := Nat.pow_lt_pow_right (by omega) (by omega)
    exact_mod_cast h1
  have hs' := hbound s hs
  have hj' := hbound j hj
  have habs : |(p : ℤ) ^ s - (p : ℤ) ^ j| < (p : ℤ) ^ h - 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have h1 : p ^ s = p ^ j := by
    have h2 : (p : ℤ) ^ s = (p : ℤ) ^ j := by linarith
    exact_mod_cast h2
  exact Nat.pow_right_injective hp h1

/-- The distance `g` to the previous occupied row of `j` is determined: if the rows `g` and `g'`
steps before `j` are occupied and the rows strictly between each of them and `j` are unoccupied,
then `g' ≤ g`. -/
theorem prev_le {j : ℕ} (hj : j < h) {g g' : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h) (hgh' : g' ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun' : ∀ k, 0 < k → k < g' → d (((j + h - g' % h) % h + k) % h) = 0) : g' ≤ g := by
  by_contra hlt
  have hh : 0 < h := by omega
  have h1 := hun' (g' - g) (by omega) (by omega)
  have hmod : ((j + h - g' % h) % h + (g' - g)) % h = (j + h - g % h) % h := by
    have h2 : ((j + h - g' % h) % h + (g' - g) + g) % h = ((j + h - g % h) % h + g) % h := by
      have h3 : (j + h - g' % h) % h + (g' - g) + g = (j + h - g' % h) % h + g' := by omega
      rw [h3, prev_add_mod hj hgh', prev_add_mod hj hgh]
    have h4 : (j + h - g' % h) % h + (g' - g) ≡ (j + h - g % h) % h [MOD h] :=
      Nat.ModEq.add_right_cancel' g h2
    have h5 : (j + h - g % h) % h % h = (j + h - g % h) % h := Nat.mod_mod _ _
    rw [← h5]
    exact h4
  rw [hmod] at h1
  omega

end Coordinates

/-! ### Part 2: the terms of the series at the point -/

section Weights

variable {p h : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- A monomial involving a coordinate `(s, i)` with `i > 0` vanishes at a point whose coordinates
with `i > 0` vanish (on the kernel of `[π]` the coordinates `X_(s,i) = [π^i]^* X_(s,0)`, `i > 0`,
vanish; audit §3, line 103). -/
theorem prod_eq_zero_of_pos (ξ : ℕ → ℕ → K) (hξ0 : ∀ s i, 0 < i → ξ s i = 0)
    (a : Coord h d →₀ ℕ) {x : Coord h d} (hx : x ∈ a.support) (hx2 : (x.2 : ℕ) ≠ 0) :
    (a.prod fun y n ↦ ξ (y.1 : ℕ) (y.2 : ℕ) ^ n) = 0 := by
  unfold Finsupp.prod
  refine Finset.prod_eq_zero hx ?_
  change ξ (x.1 : ℕ) (x.2 : ℕ) ^ a x = 0
  rw [hξ0 _ _ (Nat.pos_of_ne_zero hx2)]
  exact zero_pow (Finsupp.mem_support_iff.mp hx)

/-- **The norm of a monomial at the point.** If the coordinate `(s, 0)` of the point has norm
`p ^ (-r s)` for every occupied row `s < h`, then a monomial in the coordinates `(s, 0)` only has
norm `p ^ (-weight)` (audit §3, line 104: "Assign weight `rho_s + i/e`"). -/
theorem norm_prod_eq_rpow_neg_coordWeight (hp : 2 ≤ p) (r : ℕ → ℚ) (c : ℚ) (ξ : ℕ → ℕ → K)
    (hξ : ∀ s < h, 0 < d s → ‖ξ s 0‖ = (p : ℝ) ^ (-(r s : ℝ))) (a : Coord h d →₀ ℕ)
    (hsupp : ∀ x ∈ a.support, (x.2 : ℕ) = 0) :
    ‖a.prod fun x n ↦ ξ (x.1 : ℕ) (x.2 : ℕ) ^ n‖ =
      (p : ℝ) ^ (-((coordWeight h d r c (toFamily d a) : ℚ) : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hw : coordWeight h d r c (toFamily d a) = ∑ x ∈ a.support, (a x : ℚ) * r (x.1 : ℕ) := by
    rw [coordWeight_toFamily]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have h1 : a x = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hx).2
      rw [h1]
      simp
    · rw [hsupp x hx]
      simp
  rw [hw]
  unfold Finsupp.prod
  rw [norm_prod]
  push_cast
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp0]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [norm_pow, hsupp x hx, hξ (x.1 : ℕ) x.1.isLt (Fin.pos x.2), ← Real.rpow_natCast,
    ← Real.rpow_mul hp0.le]
  congr 1
  ring

/-- **Strict inequality for the non-minimal monomials.** Audit §3, lines 107–109. Let `j` be an
occupied row, `g` the distance to its previous occupied row `i₀ = (j + h - g % h) % h`. A
monomial with at least two factors and the character of `j`, other than `p ^ g` copies of the
coordinate `(i₀, 0)`, has weight strictly above `ρ j + d j / e`. -/
theorem lt_coordWeight_of_ne (hp : 2 ≤ p) (hh : 0 < h) {ram : ℕ} (hram : 0 < ram) {j : ℕ}
    (hj : j < h) (hdj : 0 < d j) {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun : ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0)
    (a : Coord h d →₀ ℕ) (h2 : 2 ≤ ∑ s ∈ range h, rowSum d (toFamily d a) s)
    (hdvd : ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j)
    (hne : a ≠ Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) :
    New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j <
      coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ))
        (toFamily d a) := by
  classical
  refine lt_of_le_of_ne (radius_add_le_coordWeight hp hh d ram hj _ h2 hdvd) fun heq ↦ hne ?_
  obtain ⟨g', hg1', hgh', hd0', hun', hpow, hz⟩ :=
    (radius_coordWeight_eq_iff hp hh d hram hj hdj _ h2 hdvd).mp heq.symm
  have hgg : g' = g :=
    le_antisymm (prev_le hj hg1 hgh hgh' hd0 hun') (prev_le hj hg1' hgh' hgh hd0' hun)
  subst hgg
  refine Finsupp.ext fun x ↦ ?_
  by_cases hx : (x.1 : ℕ) = (j + h - g' % h) % h ∧ (x.2 : ℕ) = 0
  · have hxc := eq_coord (Nat.mod_lt _ hh) hd0 x hx.1 hx.2
    rw [hxc, Finsupp.single_eq_same, ← hpow]
    exact (toFamily_apply a (coord d (Nat.mod_lt _ hh) hd0)).symm
  · have hxne : coord d (Nat.mod_lt _ hh) hd0 ≠ x := by
      intro hc
      apply hx
      rw [← hc]
      exact ⟨rfl, rfl⟩
    rw [Finsupp.single_apply, ite_eq_right hxne, ← toFamily_apply a x]
    refine hz _ x.1.isLt _ x.2.isLt ?_
    by_contra hcon
    push Not at hcon
    exact hx hcon

/-- **The leading non-linear coefficient is a unit.** Audit §3, lines 107–110. Let `K` be an
ultrametric normed field, `p ≥ 2`, `h ≥ 1`, row lengths `d`, ramification index `ram ≥ 1`, radii
`ρ = radius p h (d / ram)`, and `j < h` an occupied row whose previous occupied row
`i₀ = (j + h - g % h) % h` lies `g` steps before it. Let `ξ` be a point with `‖ξ s 0‖ = p ^ (-ρ s)`
on the occupied rows and `ξ s i = 0` for `i > 0`, and let `coef` be a family of coefficients of
norm at most one, supported on monomials of the character of `j`, without constant term, whose
linear coefficient at `(j, 0)` has norm `p ^ (-d j / ram)`, and whose series vanishes at `ξ`.
Then the coefficient of `X_(i₀,0) ^ (p ^ g)` has norm one. -/
theorem norm_coef_pow_prev_eq_one [IsUltrametricDist K] (hp : 2 ≤ p) (hh : 0 < h) {ram : ℕ}
    (hram : 0 < ram) {j : ℕ} (hj : j < h) (hdj : 0 < d j) {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun : ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0)
    (ξ : ℕ → ℕ → K)
    (hξ : ∀ s < h, 0 < d s →
      ‖ξ s 0‖ = (p : ℝ) ^ (-(New.CarryWeight.radius p h (rowCost d ram) s : ℝ)))
    (hξ0 : ∀ s i, 0 < i → ξ s i = 0)
    (coef : (Coord h d →₀ ℕ) → K) (hint : ∀ a, ‖coef a‖ ≤ 1)
    (hchar : ∀ a, coef a ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j)
    (hconst : coef 0 = 0)
    (hlin : ‖coef (Finsupp.single (coord d hj hdj) 1)‖ = (p : ℝ) ^ (-(rowCost d ram j : ℝ)))
    (hsum : HasSum (fun a : Coord h d →₀ ℕ ↦
      coef a * a.prod fun x n ↦ ξ (x.1 : ℕ) (x.2 : ℕ) ^ n) 0) :
    ‖coef (Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g))‖ = 1 := by
  classical
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpg : 2 ≤ p ^ g := by
    have h1 : p ^ 1 ≤ p ^ g := Nat.pow_le_pow_right (by omega) hg1
    rw [pow_one] at h1
    omega
  have hi₀ : (j + h - g % h) % h < h := Nat.mod_lt _ hh
  -- the two leading terms
  have ht₀ : (fun a : Coord h d →₀ ℕ ↦ coef a * a.prod fun x n ↦ ξ (x.1 : ℕ) (x.2 : ℕ) ^ n)
      (Finsupp.single (coord d hj hdj) 1) =
      coef (Finsupp.single (coord d hj hdj) 1) * ξ j 0 := by
    change _ * _ = _
    rw [Finsupp.prod_single_index
      (h := fun (x : Coord h d) (n : ℕ) ↦ ξ (x.1 : ℕ) (x.2 : ℕ) ^ n) (pow_zero _), pow_one]
    rfl
  have ht₁ : (fun a : Coord h d →₀ ℕ ↦ coef a * a.prod fun x n ↦ ξ (x.1 : ℕ) (x.2 : ℕ) ^ n)
      (Finsupp.single (coord d hi₀ hd0) (p ^ g)) =
      coef (Finsupp.single (coord d hi₀ hd0) (p ^ g)) * ξ ((j + h - g % h) % h) 0 ^ p ^ g := by
    change _ * _ = _
    rw [Finsupp.prod_single_index
      (h := fun (x : Coord h d) (n : ℕ) ↦ ξ (x.1 : ℕ) (x.2 : ℕ) ^ n) (pow_zero _)]
    rfl
  have hq := pow_mul_prev hh (New.CarryWeight.radius p h (rowCost d ram)) (rowCost d ram)
    (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i) hj hg1 hgh
    (fun k hk0 hkg ↦ (rowCost_eq_zero_iff d hram _).mpr (hun k hk0 hkg))
  have hm₁ : ‖ξ ((j + h - g % h) % h) 0 ^ p ^ g‖ = (p : ℝ) ^
      (-((New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j : ℚ) : ℝ)) := by
    rw [norm_pow, hξ _ hi₀ hd0, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← hq]
    congr 1
    push_cast
    ring
  have hnorm : ‖coef (Finsupp.single (coord d hj hdj) 1) * ξ j 0‖ =
      ‖ξ ((j + h - g % h) % h) 0 ^ p ^ g‖ := by
    rw [hm₁, norm_mul, hlin, hξ j hj hdj, ← Real.rpow_add hp0]
    congr 1
    push_cast
    ring
  have hne : Finsupp.single (coord d hj hdj) 1 ≠ Finsupp.single (coord d hi₀ hd0) (p ^ g) := by
    intro heq
    have h1 := DFunLike.congr_fun heq (coord d hj hdj)
    rw [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    split_ifs at h1
    omega
  have hρ : (0 : ℝ) < (p : ℝ) ^
      (-((New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j : ℚ) : ℝ)) :=
    Real.rpow_pos_of_pos hp0 _
  refine norm_coeff_eq_one hsum hne ht₀ ht₁ hnorm (by rw [hm₁]; exact hρ.ne') fun a ha₀ ha₁ ↦ ?_
  rw [hm₁]
  by_cases hc : coef a = 0
  · rw [hc, zero_mul, norm_zero]
    exact hρ
  by_cases hsupp : ∀ x ∈ a.support, (x.2 : ℕ) = 0
  swap
  · push Not at hsupp
    obtain ⟨x, hx, hx2⟩ := hsupp
    rw [prod_eq_zero_of_pos ξ hξ0 a hx hx2, mul_zero, norm_zero]
    exact hρ
  have hdvd := hchar a hc
  have h2 : 2 ≤ ∑ s ∈ range h, rowSum d (toFamily d a) s := by
    by_contra hlt
    rw [sum_rowSum_toFamily] at hlt
    have ha0 : a ≠ 0 := fun h0 ↦ hc (by rw [h0, hconst])
    obtain ⟨x, hx⟩ := eq_single_of_sum_le_one a (by omega) ha0
    have hx2 : (x.2 : ℕ) = 0 := by
      refine hsupp x (Finsupp.mem_support_iff.mpr ?_)
      rw [hx, Finsupp.single_eq_same]
      exact one_ne_zero
    have hchr : ∑ y : Coord h d, (a y : ℤ) * (p : ℤ) ^ (y.1 : ℕ) = (p : ℤ) ^ (x.1 : ℕ) := by
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by
        rw [hx, Finsupp.single_apply, ite_eq_right (Ne.symm hy)]; simp)
        (fun hnot ↦ absurd (Finset.mem_univ x) hnot), hx, Finsupp.single_eq_same]
      simp
    rw [character_toFamily, hchr] at hdvd
    have hxj := eq_of_dvd_pow_sub_pow hp x.1.isLt hj hdvd
    exact ha₀ (by rw [hx, eq_coord hj hdj x hxj hx2])
  have hW := lt_coordWeight_of_ne hp hh hram hj hdj hg1 hgh hd0 hun a h2 hdvd ha₁
  rw [norm_mul, norm_prod_eq_rpow_neg_coordWeight hp _ (1 / (ram : ℚ)) ξ hξ a hsupp]
  calc ‖coef a‖ * (p : ℝ) ^ (-((coordWeight h d (New.CarryWeight.radius p h (rowCost d ram))
        (1 / (ram : ℚ)) (toFamily d a) : ℚ) : ℝ))
      ≤ 1 * (p : ℝ) ^ (-((coordWeight h d (New.CarryWeight.radius p h (rowCost d ram))
        (1 / (ram : ℚ)) (toFamily d a) : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hint a) (Real.rpow_nonneg hp0.le _)
    _ < _ := by
        rw [one_mul]
        exact (Real.rpow_lt_rpow_left_iff hp1).mpr (neg_lt_neg (by exact_mod_cast hW))

end Weights

end Tate.LeadingCoefficient
