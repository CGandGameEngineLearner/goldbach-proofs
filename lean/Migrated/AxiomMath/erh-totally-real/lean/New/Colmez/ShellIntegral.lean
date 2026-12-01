import New.Colmez.PiecewiseConstIntegral
import New.Colmez.SchwartzSpace
import New.Colmez.HaarModNorm
import New.Colmez.WeilIndex
import New.Colmez.GaussIntegral
import Lib.Adelic.Adeles.IdeleModulus

/-!
# Integrals of radial functions on a non-archimedean local field

For a finite place `w` with residue cardinality `q`: the balls `|b| ≤ q^k` have volume `q^k`
(`volume_real_normBall`), the shells `|b| = q^k` volume `q^k - q^(k-1)`
(`volume_real_normShell`), and

`integral_radial`: if `f = 1` on `O_w` and `f(b) = z^k` for `|b| = q^k`, `k ≥ 1`, with
`|z| q < 1`, then `f` is integrable and `∫ f = (1 - z) / (1 - q z)`.

With `z = χ(ϖ) q^{-(s+m)}` this is the local intertwining integral
`L(s + m - 1, χ) / L(s + m, χ)` of Yuan–Zhang §7.1 (YZZ Proposition 6.1).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Set

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The ball `|b| ≤ q^k`. -/
def normBall (k : ℤ) : Set (LocField w) := {b | ‖b‖ ≤ (w.q : ℝ) ^ k}

/-- The shell `|b| = q^k`. -/
def normShell (k : ℤ) : Set (LocField w) := {b | ‖b‖ = (w.q : ℝ) ^ k}

lemma one_lt_q_real : (1 : ℝ) < (w.q : ℝ) := by exact_mod_cast w.one_lt_q

lemma q_real_pos : (0 : ℝ) < (w.q : ℝ) := zero_lt_one.trans (one_lt_q_real K w)

lemma norm_uniformizer : ‖((uniformizer w : (LocField w)ˣ) : LocField w)‖ = (w.q : ℝ)⁻¹ := by
  rw [norm_locField_eq_q_zpow (uniformizer w).ne_zero, v_uniformizer, WithZero.log_exp,
    zpow_neg_one]

lemma norm_uniformizer_zpow (k : ℤ) :
    ‖(((uniformizer w ^ k : (LocField w)ˣ)) : LocField w)‖ = ((w.q : ℝ) ^ k)⁻¹ := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_uniformizer, inv_zpow]

lemma normBall_eq_lattice (k : ℤ) : normBall K w k = lattice K w (uniformizer w ^ (-k)) := by
  ext b
  rw [mem_lattice, mem_LocInt_iff_norm_le_one K, norm_mul, ← zpow_neg, neg_neg,
    norm_uniformizer_zpow, inv_mul_le_iff₀ (zpow_pos (q_real_pos K w) k), mul_one]
  rfl

lemma measurableSet_normBall (k : ℤ) : MeasurableSet (normBall K w k) := by
  rw [normBall_eq_lattice]
  exact measurableSet_latticeCoset K w 0 _

lemma volume_normBall_ne_top (k : ℤ) : volume (normBall K w k) ≠ ⊤ := by
  rw [normBall_eq_lattice]
  exact (volume_latticeCoset_lt_top K w 0 _).ne

lemma volume_real_normBall (k : ℤ) : volume.real (normBall K w k) = (w.q : ℝ) ^ k := by
  rw [normBall_eq_lattice]
  have h := integral_lattice_one K w (uniformizer w ^ (-k))
  rw [setIntegral_const, Complex.real_smul, mul_one] at h
  rw [Complex.ofReal_injective h, haarMod_eq_norm, norm_uniformizer_zpow, zpow_neg, inv_inv]

lemma normShell_eq_diff (k : ℤ) : normShell K w k = normBall K w k \ normBall K w (k - 1) := by
  ext b
  simp only [normShell, normBall, mem_ofPred_eq, mem_sdiff, not_le]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, zpow_lt_zpow_right₀ (one_lt_q_real K w) (by omega)⟩
  · rintro ⟨h1, h2⟩
    have hb : b ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at h2
      exact absurd h2 (not_lt.2 (zpow_pos (q_real_pos K w) _).le)
    rw [norm_locField_eq_q_zpow hb] at h1 h2 ⊢
    rw [zpow_le_zpow_iff_right₀ (one_lt_q_real K w)] at h1
    rw [zpow_lt_zpow_iff_right₀ (one_lt_q_real K w)] at h2
    congr 1
    omega

lemma measurableSet_normShell (k : ℤ) : MeasurableSet (normShell K w k) := by
  rw [normShell_eq_diff]
  exact (measurableSet_normBall K w k).diff (measurableSet_normBall K w (k - 1))

lemma normShell_subset_normBall (k : ℤ) : normShell K w k ⊆ normBall K w k := fun _ hb ↦
  le_of_eq hb

lemma volume_normShell_ne_top (k : ℤ) : volume (normShell K w k) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_normBall_ne_top K w k)
    (measure_mono (normShell_subset_normBall K w k))

lemma volume_real_normShell (k : ℤ) :
    volume.real (normShell K w k) = (w.q : ℝ) ^ k - (w.q : ℝ) ^ (k - 1) := by
  have hsub : normBall K w (k - 1) ⊆ normBall K w k := fun b hb ↦
    le_trans hb (zpow_le_zpow_right₀ (one_lt_q_real K w).le (by omega))
  have hU : normBall K w k = normBall K w (k - 1) ∪ normShell K w k := by
    rw [normShell_eq_diff, union_sdiff_cancel hsub]
  have hd : Disjoint (normBall K w (k - 1)) (normShell K w k) := by
    rw [normShell_eq_diff]
    exact disjoint_sdiff_right
  have h := measureReal_union (μ := (volume : Measure (LocField w))) hd
    (measurableSet_normShell K w k) (volume_normBall_ne_top K w (k - 1))
    (volume_normShell_ne_top K w k)
  rw [← hU, volume_real_normBall, volume_real_normBall] at h
  linarith

/-- The pieces of the radial partition: `O_w`, then the shells `|b| = q^(k+1)`. -/
def radialPiece : ℕ → Set (LocField w)
  | 0 => normBall K w 0
  | k + 1 => normShell K w ((k : ℤ) + 1)

lemma mem_LocInt_iff_mem_normBall_zero {b : LocField w} : b ∈ LocInt w ↔ b ∈ normBall K w 0 := by
  rw [mem_LocInt_iff_norm_le_one K]
  simp [normBall]

/-- **The integral of a radial function**: if `f = 1` on `O_w` and `f b = z^(k+1)` on the shell
`|b| = q^(k+1)`, with `|z| q < 1`, then `f` is integrable and `∫ f = (1 - z) / (1 - q z)`. -/
theorem integral_radial (z : ℂ) (hz : ‖z‖ * (w.q : ℝ) < 1) (f : LocField w → ℂ)
    (hf0 : ∀ b ∈ LocInt w, f b = 1)
    (hf : ∀ (k : ℕ) (b : LocField w), ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) → f b = z ^ (k + 1)) :
    Integrable f ∧ ∫ b, f b = (1 - z) / (1 - (w.q : ℂ) * z) := by
  have hq1 := one_lt_q_real K w
  have hq0 := q_real_pos K w
  let a : ℕ → ℂ := fun n ↦ Nat.casesOn n 1 fun k ↦ z ^ (k + 1)
  have hm : ∀ n, MeasurableSet (radialPiece K w n) := by
    rintro (_ | k)
    · exact measurableSet_normBall K w 0
    · exact measurableSet_normShell K w _
  have hfin : ∀ n, volume (radialPiece K w n) ≠ ⊤ := by
    rintro (_ | k)
    · exact volume_normBall_ne_top K w 0
    · exact volume_normShell_ne_top K w _
  have hd : Pairwise (Function.onFun Disjoint (radialPiece K w)) := by
    have key : ∀ (i k : ℕ) (b : LocField w), b ∈ radialPiece K w i →
        b ∈ radialPiece K w (k + 1) → i = k + 1 := by
      rintro (_ | i) k b hi hk
      · exfalso
        have h1 : ‖b‖ ≤ 1 := by simpa [radialPiece, normBall] using hi
        have h2 : ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) := hk
        rw [h2] at h1
        exact absurd h1 (not_le.2 ((one_lt_zpow_iff_right₀ hq1).2 (by omega)))
      · have h1 : ‖b‖ = (w.q : ℝ) ^ ((i : ℤ) + 1) := hi
        have h2 : ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) := hk
        rw [h1] at h2
        have := zpow_right_injective₀ hq0 hq1.ne' h2
        omega
    intro i j hij
    refine Set.disjoint_left.2 fun b hi hj ↦ hij ?_
    rcases j with _ | j
    · rcases i with _ | i
      · rfl
      · exact (key 0 i b hj hi).symm
    · exact key i j b hi hj
  have hU : ⋃ n, radialPiece K w n = univ := by
    refine eq_univ_of_forall fun b ↦ mem_iUnion.2 ?_
    by_cases hb : ‖b‖ ≤ 1
    · exact ⟨0, by simpa [radialPiece, normBall] using hb⟩
    · have hb0 : b ≠ 0 := fun h0 ↦ hb (by rw [h0, norm_zero]; exact zero_le_one)
      have hn := norm_locField_eq_q_zpow hb0
      have hpos : 0 < (Valued.v b).log := by
        rw [← one_lt_zpow_iff_right₀ hq1, ← hn]
        exact not_le.1 hb
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (Valued.v b).log = (k : ℤ) + 1 :=
        ⟨((Valued.v b).log - 1).toNat, by omega⟩
      exact ⟨k + 1, by rw [hk] at hn; exact hn⟩
  have hfa : ∀ n, ∀ b ∈ radialPiece K w n, f b = a n := by
    rintro (_ | k) b hb
    · exact hf0 b ((mem_LocInt_iff_mem_normBall_zero K w).2 hb)
    · exact hf k b hb
  have hvol : ∀ k : ℕ, volume.real (radialPiece K w (k + 1)) =
      (w.q : ℝ) ^ k * ((w.q : ℝ) - 1) := by
    intro k
    change volume.real (normShell K w ((k : ℤ) + 1)) = _
    rw [volume_real_normShell, add_sub_cancel_right, zpow_natCast, zpow_add₀ hq0.ne', zpow_one,
      zpow_natCast]
    ring
  have hvol0 : volume.real (radialPiece K w 0) = 1 := by
    change volume.real (normBall K w 0) = 1
    rw [volume_real_normBall, zpow_zero]
  have hsum : Summable fun n ↦ ‖a n‖ * volume.real (radialPiece K w n) := by
    rw [← summable_nat_add_iff 1]
    have h1 : (fun k : ℕ ↦ ‖a (k + 1)‖ * volume.real (radialPiece K w (k + 1))) =
        fun k : ℕ ↦ (‖z‖ * (w.q : ℝ)) ^ k * (‖z‖ * ((w.q : ℝ) - 1)) := by
      funext k
      rw [hvol k]
      change ‖z ^ (k + 1)‖ * _ = _
      rw [norm_pow]
      ring
    rw [h1]
    exact (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) hq0.le) hz).mul_right _
  obtain ⟨hint, hsumf⟩ := hasSum_integral_of_const_on_partition (μ := volume)
    (radialPiece K w) hm hd hU hfin f a hfa hsum
  refine ⟨hint, ?_⟩
  have hqz : ‖(w.q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast, mul_comm]
    exact hz
  have hne : 1 - (w.q : ℂ) * z ≠ 0 := fun h0 ↦ by
    have h1 : (w.q : ℂ) * z = 1 := (sub_eq_zero.1 h0).symm
    rw [h1, norm_one] at hqz
    exact lt_irrefl _ hqz
  have hgeo := (hasSum_geometric_of_norm_lt_one hqz).mul_right (z * ((w.q : ℂ) - 1))
  have hshift : HasSum (fun k : ℕ ↦ a (k + 1) * (volume.real (radialPiece K w (k + 1)) : ℂ))
      ((1 - (w.q : ℂ) * z)⁻¹ * (z * ((w.q : ℂ) - 1))) := by
    convert hgeo using 2 with k
    rw [hvol k]
    change z ^ (k + 1) * _ = _
    push_cast
    ring
  have htot := (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ a n * (volume.real (radialPiece K w n) : ℂ)) 1).1 hshift
  have huniq := hsumf.unique htot
  rw [huniq, Finset.sum_range_one, hvol0]
  change (1 - (w.q : ℂ) * z)⁻¹ * (z * ((w.q : ℂ) - 1)) + 1 * ((1 : ℝ) : ℂ) = _
  rw [Complex.ofReal_one]
  field_simp
  ring

/-- The integral of the additive character `ψ_w(a b)` over the ball `|b| ≤ q^k`, at a place not
dividing the different: `q^k` if `|a| ≤ q^(-k)`, and `0` otherwise. -/
theorem integral_normBall_addChar (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) (a : LocField w)
    (k : ℤ) :
    ∫ b in normBall K w k, localAddCharC K w (a * b) =
      if ‖a‖ ≤ ((w.q : ℝ) ^ k)⁻¹ then (((w.q : ℝ) ^ k : ℝ) : ℂ) else 0 := by
  classical
  have hq0 := q_real_pos K w
  have hc : ‖(((uniformizer w ^ (-k) : (LocField w)ˣ)) : LocField w)‖ = (w.q : ℝ) ^ k := by
    rw [norm_uniformizer_zpow, zpow_neg, inv_inv]
  have hiff : (∀ y ∈ LocInt w, localAddChar K w
      (a * ((uniformizer w ^ (-k) : (LocField w)ˣ) : LocField w) * y) = 1) ↔
      ‖a‖ ≤ ((w.q : ℝ) ^ k)⁻¹ := by
    rw [isDualGen_one K w hw, inv_one, Units.val_one, one_mul, mem_LocInt_iff_norm_le_one K,
      norm_mul, hc, ← one_div, le_div_iff₀ (zpow_pos hq0 k)]
  rw [normBall_eq_lattice, integral_lattice_localAddCharC, haarMod_eq_norm, hc]
  simp only [hiff]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

/-- **The integral of a radial function against an additive character** (the unramified local
Whittaker integral): if `f = 1` on `O_w`, `f b = z^(k+1)` on the shell `|b| = q^(k+1)`,
`|z| q < 1`, and `|a| = q^(-N)` with `N ≥ 0`, then
`∫ f(b) ψ_w(a b) db = (1 - z) ∑_{k ≤ N} (q z)^k`. -/
theorem integral_radial_addChar (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) (z : ℂ)
    (hz : ‖z‖ * (w.q : ℝ) < 1) (f : LocField w → ℂ) (hf0 : ∀ b ∈ LocInt w, f b = 1)
    (hf : ∀ (k : ℕ) (b : LocField w), ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) → f b = z ^ (k + 1))
    (a : LocField w) (N : ℕ) (ha : ‖a‖ = ((w.q : ℝ) ^ N)⁻¹) :
    ∫ b, f b * localAddCharC K w (a * b) =
      (1 - z) * ∑ k ∈ Finset.range (N + 1), ((w.q : ℂ) * z) ^ k := by
  classical
  have hq1 := one_lt_q_real K w
  have hq0 := q_real_pos K w
  let c : ℕ → ℂ := fun n ↦ Nat.casesOn n 1 fun k ↦ z ^ (k + 1)
  let g : LocField w → ℂ := fun b ↦ localAddCharC K w (a * b)
  have hgc : Continuous g := (continuous_localAddCharC K w).comp (continuous_const.mul continuous_id)
  -- the pieces (as in `integral_radial`)
  have hm : ∀ n, MeasurableSet (radialPiece K w n) := by
    rintro (_ | k)
    · exact measurableSet_normBall K w 0
    · exact measurableSet_normShell K w _
  have hfin : ∀ n, volume (radialPiece K w n) ≠ ⊤ := by
    rintro (_ | k)
    · exact volume_normBall_ne_top K w 0
    · exact volume_normShell_ne_top K w _
  have hd : Pairwise (Function.onFun Disjoint (radialPiece K w)) := by
    have key : ∀ (i k : ℕ) (b : LocField w), b ∈ radialPiece K w i →
        b ∈ radialPiece K w (k + 1) → i = k + 1 := by
      rintro (_ | i) k b hi hk
      · exfalso
        have h1 : ‖b‖ ≤ 1 := by simpa [radialPiece, normBall] using hi
        have h2 : ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) := hk
        rw [h2] at h1
        exact absurd h1 (not_le.2 ((one_lt_zpow_iff_right₀ hq1).2 (by omega)))
      · have h1 : ‖b‖ = (w.q : ℝ) ^ ((i : ℤ) + 1) := hi
        have h2 : ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) := hk
        rw [h1] at h2
        have := zpow_right_injective₀ hq0 hq1.ne' h2
        omega
    intro i j hij
    refine Set.disjoint_left.2 fun b hi hj ↦ hij ?_
    rcases j with _ | j
    · rcases i with _ | i
      · rfl
      · exact (key 0 i b hj hi).symm
    · exact key i j b hi hj
  have hU : ⋃ n, radialPiece K w n = univ := by
    refine eq_univ_of_forall fun b ↦ mem_iUnion.2 ?_
    by_cases hb : ‖b‖ ≤ 1
    · exact ⟨0, by simpa [radialPiece, normBall] using hb⟩
    · have hb0 : b ≠ 0 := fun h0 ↦ hb (by rw [h0, norm_zero]; exact zero_le_one)
      have hn := norm_locField_eq_q_zpow hb0
      have hpos : 0 < (Valued.v b).log := by
        rw [← one_lt_zpow_iff_right₀ hq1, ← hn]
        exact not_le.1 hb
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (Valued.v b).log = (k : ℤ) + 1 :=
        ⟨((Valued.v b).log - 1).toNat, by omega⟩
      exact ⟨k + 1, by rw [hk] at hn; exact hn⟩
  have hfc : ∀ n, ∀ b ∈ radialPiece K w n, f b * g b = c n * g b := by
    rintro (_ | k) b hb
    · rw [hf0 b ((mem_LocInt_iff_mem_normBall_zero K w).2 hb)]
      rfl
    · rw [hf k b hb]
  have hvol : ∀ k : ℕ, volume.real (radialPiece K w (k + 1)) =
      (w.q : ℝ) ^ k * ((w.q : ℝ) - 1) := by
    intro k
    change volume.real (normShell K w ((k : ℤ) + 1)) = _
    rw [volume_real_normShell, add_sub_cancel_right, zpow_natCast, zpow_add₀ hq0.ne', zpow_one,
      zpow_natCast]
    ring
  have hsum : Summable fun n ↦ ‖c n‖ * volume.real (radialPiece K w n) := by
    rw [← summable_nat_add_iff 1]
    have h1 : (fun k : ℕ ↦ ‖c (k + 1)‖ * volume.real (radialPiece K w (k + 1))) =
        fun k : ℕ ↦ (‖z‖ * (w.q : ℝ)) ^ k * (‖z‖ * ((w.q : ℝ) - 1)) := by
      funext k
      rw [hvol k]
      change ‖z ^ (k + 1)‖ * _ = _
      rw [norm_pow]
      ring
    rw [h1]
    exact (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) hq0.le) hz).mul_right _
  obtain ⟨-, hsumf⟩ := hasSum_integral_of_mul_on_partition (μ := volume)
    (radialPiece K w) hm hd hU hfin (fun b ↦ f b * g b) g c hgc.aestronglyMeasurable
    (fun b ↦ (norm_localAddCharC K w _).le) hfc hsum
  -- the integrals of the character over the balls and the shells
  let B : ℕ → ℂ := fun j ↦ if j ≤ N then ((w.q : ℂ)) ^ j else 0
  have hB : ∀ j : ℕ, ∫ b in normBall K w (j : ℤ), g b = B j := by
    intro j
    change ∫ b in normBall K w (j : ℤ), localAddCharC K w (a * b) = _
    rw [integral_normBall_addChar K w hw, ha, zpow_natCast]
    have hiff : ((w.q : ℝ) ^ N)⁻¹ ≤ ((w.q : ℝ) ^ j)⁻¹ ↔ j ≤ N := by
      rw [inv_le_inv₀ (pow_pos hq0 N) (pow_pos hq0 j)]
      exact pow_le_pow_iff_right₀ hq1
    change _ = if j ≤ N then ((w.q : ℂ)) ^ j else 0
    simp only [hiff]
    split_ifs
    · push_cast
      rfl
    · rfl
  have hI0 : ∫ b in radialPiece K w 0, g b = 1 := by
    have h := hB 0
    change ∫ b in normBall K w 0, g b = 1
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h
    rw [h]
    change (if 0 ≤ N then ((w.q : ℂ)) ^ 0 else 0) = 1
    simp
  have hIs : ∀ k : ℕ, ∫ b in radialPiece K w (k + 1), g b = B (k + 1) - B k := by
    intro k
    change ∫ b in normShell K w ((k : ℤ) + 1), g b = _
    have hsub : normBall K w ((k : ℤ) + 1 - 1) ⊆ normBall K w ((k : ℤ) + 1) := fun b hb ↦
      le_trans hb (zpow_le_zpow_right₀ hq1.le (by omega))
    have hint : IntegrableOn g (normBall K w ((k : ℤ) + 1)) :=
      Measure.integrableOn_of_bounded (volume_normBall_ne_top K w _) hgc.aestronglyMeasurable
        (M := 1) (ae_of_all _ fun b ↦ (norm_localAddCharC K w _).le)
    rw [normShell_eq_diff, setIntegral_sdiff₀ (measurableSet_normBall K w _).nullMeasurableSet
      hint hsub, add_sub_cancel_right]
    have h1 := hB (k + 1)
    rw [show (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 from by push_cast; ring] at h1
    rw [h1, hB k]
  -- the series is a finite sum
  have hzero : ∀ n ∉ Finset.range (N + 2), c n * ∫ b in radialPiece K w n, g b = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hIs k]
    change _ * ((if k + 1 ≤ N then ((w.q : ℂ)) ^ (k + 1) else 0) -
      (if k ≤ N then ((w.q : ℂ)) ^ k else 0)) = 0
    have h1 : ¬ k + 1 ≤ N := by omega
    have h2 : ¬ k ≤ N := by omega
    simp only [h1, h2, ↓reduceIte, sub_zero, mul_zero]
  have hfinsum : HasSum (fun n ↦ c n * ∫ b in radialPiece K w n, g b)
      (∑ n ∈ Finset.range (N + 2), c n * ∫ b in radialPiece K w n, g b) :=
    hasSum_sum_of_ne_finset_zero hzero
  rw [hsumf.unique hfinsum, Finset.sum_range_succ', hI0, Finset.sum_range_succ]
  have hmain : ∀ k ∈ Finset.range N, c (k + 1) * ∫ b in radialPiece K w (k + 1), g b =
      z ^ (k + 1) * ((w.q : ℂ) ^ (k + 1) - (w.q : ℂ) ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hIs k]
    change _ * ((if k + 1 ≤ N then ((w.q : ℂ)) ^ (k + 1) else 0) -
      (if k ≤ N then ((w.q : ℂ)) ^ k else 0)) = _
    have h1 : k + 1 ≤ N := by omega
    have h2 : k ≤ N := by omega
    simp only [h1, h2, ↓reduceIte]
    rfl
  rw [Finset.sum_congr rfl hmain, hIs N]
  change _ + z ^ (N + 1) * ((if N + 1 ≤ N then ((w.q : ℂ)) ^ (N + 1) else 0) -
    (if N ≤ N then ((w.q : ℂ)) ^ N else 0)) + 1 * 1 = _
  have hN1 : ¬ N + 1 ≤ N := by omega
  simp only [hN1, le_refl, ↓reduceIte]
  -- the algebraic identity
  have halg : ∀ M : ℕ, ∑ k ∈ Finset.range M, z ^ (k + 1) * ((w.q : ℂ) ^ (k + 1) - (w.q : ℂ) ^ k) +
      z ^ (M + 1) * (0 - (w.q : ℂ) ^ M) + 1 * 1 =
      (1 - z) * ∑ k ∈ Finset.range (M + 1), ((w.q : ℂ) * z) ^ k := by
    intro M
    induction M with
    | zero =>
      simp
      ring
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1), mul_add, ← ih]
      ring
  exact halg N

/-- **The radial Whittaker integral vanishes for `a ∉ O_w`** (at a place not dividing the
different): a radial function is invariant under translation by `O_w`, and `ψ_w(a ·)` is a
non-trivial character of `O_w`. No convergence is needed. -/
theorem integral_radial_addChar_eq_zero (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) (z : ℂ)
    (f : LocField w → ℂ) (hf0 : ∀ b ∈ LocInt w, f b = 1)
    (hf : ∀ (k : ℕ) (b : LocField w), ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1) → f b = z ^ (k + 1))
    (a : LocField w) (ha : a ∉ LocInt w) :
    ∫ b, f b * localAddCharC K w (a * b) = 0 := by
  have hq1 := one_lt_q_real K w
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ LocInt w, localAddChar K w (a * y) ≠ 1 := by
    by_contra hcon
    have hall : ∀ y ∈ LocInt w, localAddChar K w (a * y) = 1 := fun y hy ↦ by
      by_contra hne
      exact hcon ⟨y, hy, hne⟩
    have h1 := (isDualGen_one K w hw a).1 hall
    rw [inv_one, Units.val_one, one_mul] at h1
    exact ha h1
  have hinv : ∀ b, f (b + y) = f b := by
    intro b
    by_cases hb : b ∈ LocInt w
    · rw [hf0 b hb, hf0 (b + y) (add_mem hb hy)]
    · have hlt : Valued.v y < Valued.v b := lt_of_le_of_lt hy (not_le.1 hb)
      have hv : Valued.v (b + y) = Valued.v b := Valuation.map_add_eq_of_lt_left _ hlt
      have hb0 : b ≠ 0 := fun h0 ↦ hb (h0 ▸ zero_mem _)
      have hby0 : b + y ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hv
        exact hb0 ((map_eq_zero _).1 hv.symm)
      have hn := norm_locField_eq_q_zpow hb0
      have hn' := norm_locField_eq_q_zpow hby0
      rw [hv] at hn'
      have hpos : 0 < (Valued.v b).log := by
        rw [← one_lt_zpow_iff_right₀ hq1, ← hn]
        exact not_le.1 fun hle ↦ hb ((mem_LocInt_iff_norm_le_one K).2 hle)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (Valued.v b).log = (k : ℤ) + 1 :=
        ⟨((Valued.v b).log - 1).toNat, by omega⟩
      rw [hk] at hn hn'
      rw [hf k b hn, hf k (b + y) hn']
  have h1 : ∫ b, f b * localAddCharC K w (a * b) =
      ∫ b, f (b + y) * localAddCharC K w (a * (b + y)) :=
    (integral_add_right_eq_self (fun b ↦ f b * localAddCharC K w (a * b)) y).symm
  have h2 : ∀ b, f (b + y) * localAddCharC K w (a * (b + y)) =
      localAddCharC K w (a * y) * (f b * localAddCharC K w (a * b)) := by
    intro b
    rw [hinv, mul_add, AddChar.map_add_eq_mul]
    ring
  rw [funext h2, integral_const_mul] at h1
  have hne' : localAddCharC K w (a * y) ≠ 1 := fun h ↦ hne (by
    rw [localAddCharC_apply] at h
    exact Circle.ext (h.trans Circle.coe_one.symm))
  have h3 : (1 - localAddCharC K w (a * y)) * ∫ b, f b * localAddCharC K w (a * b) = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd (sub_eq_zero.1 h4).symm hne'
  · exact h4

end ERH.Colmez
