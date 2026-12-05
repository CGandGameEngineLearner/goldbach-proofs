import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import Conjectures.Goldbach.FrontierType2B2B4

open Classical Finset

namespace Conjectures.Goldbach.Type2PerturbedGridMass_aux

noncomputable section

def nearInteger (x t : ℝ) : Prop := ∃ a : ℤ, |x - (a : ℝ)| ≤ t

def dyadicMass (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ range (M + 1), if nearInteger x ((2 : ℝ) ^ m)⁻¹ then (2 : ℝ) ^ m else 0

/-- The grid comprises \(g\) copies of a reduced grid with \(s\) points. A shift
can move the offset arbitrarily, and each sample can have its own small drift. -/
theorem nearCount {g s k : ℕ} (hs : 0 < s) (hc : k.Coprime s)
    (x : ℕ → ℝ) (offset radius drift : ℝ) (hr : 0 ≤ radius) (hd : 0 ≤ drift)
    (hx : ∀ j < g * s, |x j - ((k : ℝ) * (j : ℝ) / s + offset)| ≤ drift) :
    (((range (g * s)).filter (fun j => nearInteger (x j) radius)).card : ℝ) ≤
       (g : ℝ) * (2 * (s : ℝ) * (radius + drift) + 1) := by
  let hits := (range (g * s)).filter (fun j => nearInteger (x j) radius)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have witness (j : ℕ) (hj : j ∈ hits) : ∃ a : ℤ, |x j - (a : ℝ)| ≤ radius :=
    (mem_filter.mp hj).2
  let a (j : ℕ) : ℤ := if hj : j ∈ hits then (witness j hj).choose else 0
  let v (j : ℕ) : ℤ := (k : ℤ) * j - (s : ℤ) * a j
  let l : ℝ := -(s : ℝ) * offset - (s : ℝ) * (radius + drift)
  let r : ℝ := -(s : ℝ) * offset + (s : ℝ) * (radius + drift)
  have hLoc (j : ℕ) (hj : j ∈ hits) : v j ∈ Icc ⌈l⌉ ⌊r⌋ := by
    have h1 : |x j - (a j : ℝ)| ≤ radius := by
      simpa only [a, dite_eq_left hj] using (witness j hj).choose_spec
    have h2 := hx j (mem_range.mp (mem_filter.mp hj).1)
    have h3 : |(k : ℝ) * (j : ℝ) / s + offset - (a j : ℝ)| ≤ radius + drift := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hscale : (s : ℝ) * ((k : ℝ) * (j : ℝ) / s + offset - (a j : ℝ)) =
        (v j : ℝ) + (s : ℝ) * offset := by
      unfold v
      push_cast
      field_simp
      ring
    obtain ⟨h3l, h3r⟩ := abs_le.mp h3
    have hl := mul_le_mul_of_nonneg_left h3l hsR.le
    have hr' := mul_le_mul_of_nonneg_left h3r hsR.le
    rw [hscale] at hl hr'
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    exact ⟨by unfold l; linarith, by unfold r; linarith⟩
  let code (j : ℕ) := (j / s, v j)
  have hImg (j : ℕ) (hj : j ∈ hits) : code j ∈ range g ×ˢ Icc ⌈l⌉ ⌊r⌋ := by
    have hjR := mem_range.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (by simpa [mul_comm] using hjR)),
      hLoc j hj⟩
  have hinj : Set.InjOn code (↑hits : Set ℕ) := by
    intro j hj j' hj' he
    have hquot : j / s = j' / s := congrArg Prod.fst he
    have hv : v j = v j' := congrArg Prod.snd he
    have hdvd : (s : ℤ) ∣ (k : ℤ) * ((j : ℤ) - (j' : ℤ)) := by
      refine ⟨a j - a j', ?_⟩
      dsimp only [v] at hv
      linarith only [hv, mul_sub (k : ℤ) (j : ℤ) (j' : ℤ),
        mul_sub (s : ℤ) (a j) (a j')]
    have hg : Int.gcd (s : ℤ) (k : ℤ) = 1 := by simpa using hc.symm
    have hdvd' := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hg
    have hjLo : (j / s) * s ≤ j := Nat.div_mul_le_self j s
    have hj'Lo : (j' / s) * s ≤ j' := Nat.div_mul_le_self j' s
    have hjHi : j < (j / s) * s + s := by
      have ha := Nat.div_add_mod j s
      have hb := Nat.mod_lt j hs
      rw [mul_comm s] at ha
      omega
    have hj'Hi : j' < (j' / s) * s + s := by
      have ha := Nat.div_add_mod j' s
      have hb := Nat.mod_lt j' hs
      rw [mul_comm s] at ha
      omega
    rw [← hquot] at hj'Lo hj'Hi
    by_contra hne
    have heZ : (j : ℤ) - (j' : ℤ) ≠ 0 := by omega
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd' heZ
    rw [Int.natAbs_natCast] at hle
    have hlt : |(j : ℤ) - (j' : ℤ)| < (s : ℤ) := by
      rw [abs_lt]
      exact ⟨by omega, by omega⟩
    omega
  have hcard := card_le_card_of_injOn code hImg hinj
  rw [card_product, card_range] at hcard
  have hBound : ((Icc ⌈l⌉ ⌊r⌋).card : ℝ) ≤ 2 * (s : ℝ) * (radius + drift) + 1 := by
    by_cases he : ⌈l⌉ ≤ ⌊r⌋ + 1
    · have hcZ : (((Icc ⌈l⌉ ⌊r⌋).card : ℕ) : ℤ) = ⌊r⌋ + 1 - ⌈l⌉ :=
        Int.card_Icc_of_le _ _ he
      have hcR : ((Icc ⌈l⌉ ⌊r⌋).card : ℝ) = (⌊r⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by exact_mod_cast hcZ
      rw [hcR]
      linarith only [Int.floor_le r, Int.le_ceil l,
        show r - l = 2 * (s : ℝ) * (radius + drift) by unfold r l; ring]
    · rw [Finset.Icc_eq_empty (by omega), card_empty, Nat.cast_zero]
      positivity
  calc
    _ ≤ (g : ℝ) * ((Icc ⌈l⌉ ⌊r⌋).card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg _)

theorem dyadicMass_nonneg (M : ℕ) (x : ℝ) : 0 ≤ dyadicMass M x := by
  unfold dyadicMass
  apply sum_nonneg
  intro m _
  split_ifs <;> positivity

/-- Geometric truncation of the reciprocal distance to an integer, including
the removable zero-distance case. -/
def clippedInv (L t : ℝ) : ℝ := if t = 0 then L else min L t⁻¹

theorem clippedInv_le_dyadicMass (M : ℕ) (x : ℝ) (a : ℤ)
    (ha : |x - (a : ℝ)| ≤ 1) {L : ℝ} (hL : L ≤ (2 : ℝ) ^ M) :
    clippedInv L |x - (a : ℝ)| ≤ 2 * dyadicMass M x := by
  let t : ℝ := |x - (a : ℝ)|
  let good := (range (M + 1)).filter (fun m => t ≤ ((2 : ℝ) ^ m)⁻¹)
  have hzero : 0 ∈ good := by simp [good, t, ha]
  let m := good.max' ⟨0, hzero⟩
  have hm : m ∈ good := max'_mem good _
  obtain ⟨hmr, hmt⟩ := mem_filter.mp hm
  have hmLe : m ≤ M := Nat.le_of_lt_succ (mem_range.mp hmr)
  have hterm : (2 : ℝ) ^ m ≤ dyadicMass M x := by
    unfold dyadicMass
    have h := single_le_sum (fun j (_ : j ∈ range (M + 1)) =>
      show (0 : ℝ) ≤ if nearInteger x ((2 : ℝ) ^ j)⁻¹ then (2 : ℝ) ^ j else 0 by
        split_ifs <;> positivity) hmr
    simpa only [ite_eq_left (show nearInteger x ((2 : ℝ) ^ m)⁻¹ from ⟨a, hmt⟩)] using h
  have ht : clippedInv L t ≤ 2 * (2 : ℝ) ^ m := by
    rcases hmLe.eq_or_lt with he | hlt
    · have hclip : clippedInv L t ≤ L := by
        unfold clippedInv
        split_ifs
        · rfl
        · exact min_le_left _ _
      rw [he]
      exact hclip.trans (hL.trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M]))
    · have hn : ¬ m + 1 ∈ good := by
        intro h
        have h' : m + 1 ≤ m := le_max' good (m + 1) h
        omega
      have hfail : ((2 : ℝ) ^ (m + 1))⁻¹ < t := by
        by_contra h
        exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega), not_lt.mp h⟩)
      have hp : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have hpos : 0 < t := (inv_pos.mpr hp).trans hfail
      have hi := inv_le_inv₀ hpos (inv_pos.mpr hp) |>.mpr hfail.le
      rw [inv_inv, pow_succ, mul_comm ((2 : ℝ) ^ m)] at hi
      have hclip : clippedInv L t ≤ t⁻¹ := by
        simp [clippedInv, hpos.ne']
      exact hclip.trans hi
  exact ht.trans (mul_le_mul_of_nonneg_left hterm (by norm_num))

end

end Conjectures.Goldbach.Type2PerturbedGridMass_aux

namespace Conjectures.Goldbach

open Type2PerturbedGridMass_aux

/-- A bound for the mass of the dyadic reciprocal majorant on a perturbed grid. -/
theorem Type2PerturbedGridMass {g s k : ℕ} (hs : 0 < s) (hc : k.Coprime s)
    (x : ℕ → ℝ) (offset : ℝ) (M : ℕ)
    (hx : ∀ j < g * s,
      |x j - ((k : ℝ) * (j : ℝ) / s + offset)| ≤ ((g : ℝ) * s)⁻¹) :
    (∑ j ∈ range (g * s), dyadicMass M (x j)) ≤
      2 * ((g : ℝ) * s) * ((M : ℝ) + 1) + 3 * (g : ℝ) * (2 : ℝ) ^ (M + 1) := by
  by_cases h0 : g = 0
  · simp [h0]
  have hg : 0 < g := Nat.pos_of_ne_zero h0
  have hgs : (0 : ℝ) < (g : ℝ) * s := by positivity
  have hCount (m : ℕ) :
      (((range (g * s)).filter (fun j => nearInteger (x j) ((2 : ℝ) ^ m)⁻¹)).card : ℝ) ≤
        2 * ((g : ℝ) * s) * ((2 : ℝ) ^ m)⁻¹ + 3 * (g : ℝ) := by
    refine (nearCount hs hc x offset _ _ (by positivity) (by positivity) hx).trans ?_
    have hOne : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hEq : (g : ℝ) * (2 * (s : ℝ) * (((2 : ℝ) ^ m)⁻¹ + ((g : ℝ) * s)⁻¹) + 1) =
        2 * ((g : ℝ) * s) * ((2 : ℝ) ^ m)⁻¹ + 2 + g := by
      field_simp
    rw [hEq]
    linarith
  unfold dyadicMass
  rw [sum_comm]
  calc
    _ = ∑ m ∈ range (M + 1), ((range (g * s)).filter
        (fun j => nearInteger (x j) ((2 : ℝ) ^ m)⁻¹)).card * (2 : ℝ) ^ m := by
      apply sum_congr rfl
      intro m _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ range (M + 1), (2 * ((g : ℝ) * s) + 3 * (g : ℝ) * (2 : ℝ) ^ m) := by
      apply sum_le_sum
      intro m _
      have hp : (0 : ℝ) < 2 ^ m := by positivity
      refine (mul_le_mul_of_nonneg_right (hCount m) hp.le).trans_eq ?_
      rw [add_mul, mul_assoc (2 * ((g : ℝ) * s)), inv_mul_cancel₀ hp.ne', mul_one]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      have hGeom := geom_sum_mul (2 : ℝ) (M + 1)
      norm_num at hGeom
      have hMul := mul_le_mul_of_nonneg_left (show (∑ i ∈ range (M + 1), (2 : ℝ) ^ i) ≤
        (2 : ℝ) ^ (M + 1) by linarith only [hGeom]) (show 0 ≤ 3 * (g : ℝ) by positivity)
      push_cast
      linarith only [hMul, mul_comm ((M : ℝ) + 1) (2 * ((g : ℝ) * s))]

end Conjectures.Goldbach

namespace Conjectures.Goldbach.Type2PerturbedGridMass_aux

open DyadicMixedB4Geometric

/-- The dyadic majorant controls any truncated geometric progression whose
upper endpoint is at most the dyadic cap. The lower endpoint may vary. -/
theorem wave_le_dyadicMass {M l r : ℕ} (hr : (r : ℝ) ≤ (2 : ℝ) ^ M) (x : ℝ) :
    ‖wave 1 l r x‖ ≤ 2 * dyadicMass M x := by
  let a := round x
  let t := |x - (a : ℝ)|
  have ht : t ≤ 1 / 2 := abs_sub_round x
  have hnon : 0 ≤ t := abs_nonneg _
  have hcap := wave_cap 1 l r x
  refine (show ‖wave 1 l r x‖ ≤ clippedInv (r : ℝ) t from ?_).trans
    (clippedInv_le_dyadicMass M x a (ht.trans (by norm_num)) hr)
  by_cases hz : t = 0
  · simpa [clippedInv, hz] using hcap
  · have htpos : 0 < t := lt_of_le_of_ne hnon (fun he => hz he.symm)
    have hsin : t ≤ |Real.sin (Real.pi * x)| := by
      have hshift : Real.pi * (x - (a : ℝ)) = Real.pi * x - (a : ℝ) * Real.pi := by ring
      have hsame : |Real.sin (Real.pi * (x - (a : ℝ)))| = |Real.sin (Real.pi * x)| := by
        rw [hshift, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have hhalf : |Real.pi * (x - (a : ℝ))| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        calc
          _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
          _ = _ := by ring
      have hsin := Real.mul_abs_le_abs_sin hhalf
      rw [hsame, abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
      linarith only [hsin, hnon]
    have hspos : 0 < |Real.sin (Real.pi * x)| := htpos.trans_le hsin
    have hs : Real.sin (Real.pi * ((1 : ℕ) * x)) ≠ 0 := by simpa using (abs_pos.mp hspos)
    have hwave : ‖wave 1 l r x‖ ≤ 1 / |Real.sin (Real.pi * x)| := by
      simpa only [Nat.cast_one, one_mul] using wave_sin 1 l r x hs
    rw [clippedInv, ite_eq_right hz, le_min_iff]
    exact ⟨hcap, hwave.trans (by
      simpa only [one_div] using (div_le_div_of_nonneg_left zero_le_one htpos hsin))⟩

/-- The upper and lower progression endpoints can depend on the sampled
integer. This accommodates neighbouring sharp frequency cutoffs. -/
theorem waveBlockMass {g s k : ℕ} (hs : 0 < s) (hc : k.Coprime s)
    (x : ℕ → ℝ) (offset : ℝ) (M : ℕ) (lower upper : ℕ → ℕ)
    (hupper : ∀ j < g * s, (upper j : ℝ) ≤ (2 : ℝ) ^ M)
    (hx : ∀ j < g * s,
      |x j - ((k : ℝ) * (j : ℝ) / s + offset)| ≤ ((g : ℝ) * s)⁻¹) :
    (∑ j ∈ range (g * s), ‖wave 1 (lower j) (upper j) (x j)‖) ≤
      2 * (2 * ((g : ℝ) * s) * ((M : ℝ) + 1) + 3 * (g : ℝ) * (2 : ℝ) ^ (M + 1)) := by
  calc
    _ ≤ ∑ j ∈ range (g * s), 2 * dyadicMass M (x j) :=
      sum_le_sum (fun j hj => wave_le_dyadicMass (hupper j (mem_range.mp hj)) (x j))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Type2PerturbedGridMass hs hc x offset M hx) (by norm_num)

/-- A product estimate on any subset of a rectangle. This isolates the step
after covering the pairs by complete blocks. -/
theorem rectangleProductMass (I J : Finset ℕ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ I ×ˢ J) (f g : ℕ → ℂ) :
    (∑ ij ∈ S, ‖f ij.1 * g ij.2‖) ≤
      (∑ i ∈ I, ‖f i‖) * (∑ j ∈ J, ‖g j‖) := by
  calc
    _ ≤ ∑ ij ∈ I ×ˢ J, ‖f ij.1 * g ij.2‖ :=
      sum_le_sum_of_subset_of_nonneg hS (by intro ij _ _; positivity)
    _ = _ := by
      simp only [sum_product, norm_mul, ← mul_sum, ← sum_mul]


/-- On a block of one denominator length, the drift from the rational grid
depends on the block length and the width, regardless of the block origin. -/
theorem arcBlockDrift {g s k d b p₀ : ℕ} {β w : ℝ}
    (hg : 0 < g) (hs : 0 < s) (hreduce : d * b = g * k)
    (hβ : |β| ≤ w / ((g : ℝ) * s)) (hwidth : (d : ℝ) * w ≤ ((g : ℝ) * s)⁻¹)
    {j : ℕ} (hj : j < g * s) :
    |(d : ℝ) * ((p₀ : ℝ) + j) * ((b : ℝ) / ((g : ℝ) * s) + β) -
      ((k : ℝ) * (j : ℝ) / s + (d : ℝ) * p₀ * ((b : ℝ) / ((g : ℝ) * s) + β))| ≤
      ((g : ℝ) * s)⁻¹ := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hq : (0 : ℝ) < (g : ℝ) * s := mul_pos hgR hsR
  have hreduceR : (d : ℝ) * b = (g : ℝ) * k := by exact_mod_cast hreduce
  have hjR : (j : ℝ) ≤ (g : ℝ) * s := by exact_mod_cast hj.le
  have hslope : (d : ℝ) * ((b : ℝ) / ((g : ℝ) * s)) = (k : ℝ) / s := by
    rw [← mul_div_assoc, hreduceR]
    field_simp
  have heq :
      (d : ℝ) * ((p₀ : ℝ) + j) * ((b : ℝ) / ((g : ℝ) * s) + β) -
        ((k : ℝ) * (j : ℝ) / s + (d : ℝ) * p₀ * ((b : ℝ) / ((g : ℝ) * s) + β)) =
        (d : ℝ) * (j : ℝ) * β := by
    rw [show (k : ℝ) * (j : ℝ) / s = (k : ℝ) / s * j by ring, ← hslope]
    ring
  have hjβ : (j : ℝ) * |β| ≤ w := by
    have hscaled := (le_div_iff₀ hq).mp hβ
    exact (mul_le_mul_of_nonneg_right hjR (abs_nonneg β)).trans (by
      simpa only [mul_comm |β| ((g : ℝ) * s)] using hscaled)
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (Nat.cast_nonneg j),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left hjβ (Nat.cast_nonneg d)).trans hwidth

/-- The product bound for two truncated waves on a pair of complete blocks.
The support may impose an arbitrary joint restriction on the two samples. -/
theorem waveRectangleMass {g₁ s₁ k₁ g₂ s₂ k₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hc₁ : k₁.Coprime s₁) (hc₂ : k₂.Coprime s₂)
    (x y : ℕ → ℝ) (v w : ℝ) (M N : ℕ)
    (lo hi lo' hi' : ℕ → ℕ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ range (g₁ * s₁) ×ˢ range (g₂ * s₂))
    (hhi : ∀ j < g₁ * s₁, (hi j : ℝ) ≤ (2 : ℝ) ^ M)
    (hhi' : ∀ j < g₂ * s₂, (hi' j : ℝ) ≤ (2 : ℝ) ^ N)
    (hx : ∀ j < g₁ * s₁, |x j - ((k₁ : ℝ) * (j : ℝ) / s₁ + v)| ≤ ((g₁ : ℝ) * s₁)⁻¹)
    (hy : ∀ j < g₂ * s₂, |y j - ((k₂ : ℝ) * (j : ℝ) / s₂ + w)| ≤ ((g₂ : ℝ) * s₂)⁻¹) :
    (∑ ij ∈ S, ‖wave 1 (lo ij.1) (hi ij.1) (x ij.1) *
                  wave 1 (lo' ij.2) (hi' ij.2) (y ij.2)‖) ≤
      (2 * (2 * ((g₁ : ℝ) * s₁) * ((M : ℝ) + 1) + 3 * (g₁ : ℝ) * 2 ^ (M + 1))) *
      (2 * (2 * ((g₂ : ℝ) * s₂) * ((N : ℝ) + 1) + 3 * (g₂ : ℝ) * 2 ^ (N + 1))) := by
  exact (rectangleProductMass _ _ _ hS
    (fun i => wave 1 (lo i) (hi i) (x i)) (fun j => wave 1 (lo' j) (hi' j) (y j))).trans
    (mul_le_mul (waveBlockMass hs₁ hc₁ x v M lo hi hhi hx)
      (waveBlockMass hs₂ hc₂ y w N lo' hi' hhi' hy)
      (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity))

end Conjectures.Goldbach.Type2PerturbedGridMass_aux
