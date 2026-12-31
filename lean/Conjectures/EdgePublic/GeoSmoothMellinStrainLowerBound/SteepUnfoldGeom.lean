import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace

/-!
  Discrete radial-sweep unfolding on good Delaunay balls (LB5).
  Uses GeoCD.VertexStar.net.star and good_vertex_deg_six with an elementary
  gnomonic radial-sweep invariant (zero Jordan-curve or homotopy machinery).
  Follows EDGE-Public D1/paper.md section LB5.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real
open scoped BigOperators Classical Matrix
open GeoCD.VertexStar (D)

/-- Multiplication by the sixth root `ζ` on triangular lattice coordinates `ℤ × ℤ`. -/
def mulZ (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, u.1 + u.2)

lemma latL_mulZ (u : ℤ × ℤ) : latL (mulZ u) = ζ * latL u := by
  have hζ2 : ζ ^ 2 = ζ - 1 := GeoCD.ζ_sq
  have hl : ∀ p : ℤ × ℤ, latL p = (p.1 : ℂ) + (p.2 : ℂ) * ζ := fun p => by
    apply Complex.ext
    · simp [latL, GeoCD.ζ, b, Complex.add_re, Complex.mul_re]
    · simp [latL, GeoCD.ζ, b, Complex.add_im, Complex.mul_im]
  rw [hl, hl, mulZ]
  push_cast
  linear_combination -(u.2 : ℂ) * hζ2

lemma mulZ_add (u v : ℤ × ℤ) : mulZ (u + v) = mulZ u + mulZ v := by
  ext <;> simp [mulZ] <;> ring

lemma mulZ_sub (u v : ℤ × ℤ) : mulZ (u - v) = mulZ u - mulZ v := by
  ext <;> simp [mulZ] <;> ring

lemma mulZ_neg (u : ℤ × ℤ) : mulZ (-u) = -mulZ u := by
  apply Prod.ext
  · simp [mulZ]
  · simp [mulZ]; ring

lemma mulZ_zero : mulZ (0, 0) = (0, 0) := by
  simp [mulZ]

lemma mulZ_six (u : ℤ × ℤ) : (mulZ^[6]) u = u := by
  ext <;> simp [Function.iterate_succ_apply, mulZ]

lemma mulZ_three (u : ℤ × ℤ) : (mulZ^[3]) u = -u := by
  ext <;> simp [Function.iterate_succ_apply, mulZ]

/-- Hexagonal graph norm on `ℤ × ℤ`. -/
def hexNorm (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

lemma hexNorm_zero_iff {p : ℤ × ℤ} : hexNorm p = 0 ↔ p = (0, 0) := by
  unfold hexNorm
  constructor
  · intro h
    have h1 : p.1.natAbs = 0 := Nat.eq_zero_of_le_zero (h ▸ le_max_left _ _)
    have h2 : p.2.natAbs = 0 := Nat.eq_zero_of_le_zero (h ▸ le_trans (le_max_left _ _) (le_max_right _ _))
    exact Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2)
  · rintro rfl; decide

lemma hexNorm_neg (p : ℤ × ℤ) : hexNorm (-p) = hexNorm p := by
  unfold hexNorm
  have : (-p.1 + -p.2).natAbs = (p.1 + p.2).natAbs := by
    rw [show -p.1 + -p.2 = -(p.1 + p.2) by ring, Int.natAbs_neg]
  simp [this]

lemma hexNorm_mulZ (p : ℤ × ℤ) : hexNorm (mulZ p) = hexNorm p := by
  unfold hexNorm mulZ
  have h1 : (-p.2).natAbs = p.2.natAbs := Int.natAbs_neg _
  have h2 : (-p.2 + (p.1 + p.2)).natAbs = p.1.natAbs := by
    rw [show -p.2 + (p.1 + p.2) = p.1 by ring]
  simp only [h1, h2]
  omega

lemma hexNorm_add_le (p q : ℤ × ℤ) : hexNorm (p + q) ≤ hexNorm p + hexNorm q := by
  unfold hexNorm
  have h1 : (p.1 + q.1).natAbs ≤ p.1.natAbs + q.1.natAbs := Int.natAbs_add_le _ _
  have h2 : (p.2 + q.2).natAbs ≤ p.2.natAbs + q.2.natAbs := Int.natAbs_add_le _ _
  have h3 : (p.1 + q.1 + (p.2 + q.2)).natAbs ≤ (p.1 + p.2).natAbs + (q.1 + q.2).natAbs := by
    rw [show p.1 + q.1 + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2) by ring]
    exact Int.natAbs_add_le _ _
  change max (p.1 + q.1).natAbs (max (p.2 + q.2).natAbs (p.1 + q.1 + (p.2 + q.2)).natAbs) ≤ _
  omega

lemma hexNorm_sub_le (p q : ℤ × ℤ) : hexNorm (p - q) ≤ hexNorm p + hexNorm q := by
  rw [sub_eq_add_neg]; exact (hexNorm_add_le p (-q)).trans (by rw [hexNorm_neg])

lemma hexNorm_iterate_mulZ (k : ℕ) (p : ℤ × ℤ) : hexNorm ((mulZ^[k]) p) = hexNorm p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hexNorm_mulZ, ih]

/-- The 6 unit lattice directions. -/
def U6 : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

lemma mem_U6_iff_hexNorm_one {p : ℤ × ℤ} : p ∈ U6 ↔ hexNorm p = 1 := by
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    simp only [U6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro h
    unfold hexNorm at h
    have ha : -1 ≤ a ∧ a ≤ 1 := by omega
    have hb : -1 ≤ b ∧ b ≤ 1 := by omega
    have hs : -1 ≤ a + b ∧ a + b ≤ 1 := by omega
    simp only [U6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

lemma mulZ_mem_U6 {u : ℤ × ℤ} (hu : u ∈ U6) : mulZ u ∈ U6 := by
  rw [mem_U6_iff_hexNorm_one] at hu ⊢; rw [hexNorm_mulZ]; exact hu

lemma neg_mem_U6 {u : ℤ × ℤ} (hu : u ∈ U6) : -u ∈ U6 := by
  rw [mem_U6_iff_hexNorm_one] at hu ⊢; rw [hexNorm_neg]; exact hu

lemma mulZ_sub_self (u : ℤ × ℤ) : mulZ u - u = (mulZ^[2]) u := by
  apply Prod.ext
  · simp [Function.iterate_succ_apply, mulZ]; ring
  · simp [Function.iterate_succ_apply, mulZ]

lemma mulZ_sub_mem_U6 {u : ℤ × ℤ} (hu : u ∈ U6) : mulZ u - u ∈ U6 := by
  rw [mulZ_sub_self, mem_U6_iff_hexNorm_one, hexNorm_iterate_mulZ]
  exact mem_U6_iff_hexNorm_one.mp hu

/-- Metric equivalence between `‖latL p‖` and `hexNorm p`. -/
lemma latL_norm_bounds (p : ℤ × ℤ) :
    (Real.sqrt 3 / 2) * (hexNorm p : ℝ) ≤ ‖latL p‖ ∧ ‖latL p‖ ≤ (hexNorm p : ℝ) := by
  have hsq : ‖latL p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq (latL p)
    rw [Complex.normSq_apply] at h1
    rw [← h1]
    simp only [latL, b, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hs3]
  have habs1 : (p.1.natAbs : ℝ) = |(p.1 : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have habs2 : (p.2.natAbs : ℝ) = |(p.2 : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have habs3 : ((p.1 + p.2).natAbs : ℝ) = |(p.1 : ℝ) + (p.2 : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, Int.cast_add]
  have hlo : (3 / 4 : ℝ) * (hexNorm p : ℝ) ^ 2 ≤ ‖latL p‖ ^ 2 := by
    have h1 : (3 / 4 : ℝ) * (p.1 : ℝ) ^ 2 ≤ ‖latL p‖ ^ 2 := by
      rw [hsq]; nlinarith only [sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
    have h2 : (3 / 4 : ℝ) * (p.2 : ℝ) ^ 2 ≤ ‖latL p‖ ^ 2 := by
      rw [hsq]; nlinarith only [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ) / 2)]
    have h3 : (3 / 4 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) ^ 2 ≤ ‖latL p‖ ^ 2 := by
      rw [hsq]; nlinarith only [sq_nonneg ((p.1 : ℝ) - (p.2 : ℝ))]
    have hm : (hexNorm p : ℝ) = max (p.1.natAbs : ℝ) (max (p.2.natAbs : ℝ) ((p.1 + p.2).natAbs : ℝ)) := by
      unfold hexNorm; push_cast; rfl
    rw [hm, habs1, habs2, habs3]
    rcases max_choice |(p.1 : ℝ)| (max |(p.2 : ℝ)| |(p.1 : ℝ) + (p.2 : ℝ)|) with he | he
    · rw [he, sq_abs]; exact h1
    · rw [he]
      rcases max_choice |(p.2 : ℝ)| |(p.1 : ℝ) + (p.2 : ℝ)| with he2 | he2
      · rw [he2, sq_abs]; exact h2
      · rw [he2, sq_abs]; exact h3
  have hhi : ‖latL p‖ ^ 2 ≤ (hexNorm p : ℝ) ^ 2 := by
    have h1 : (p.1 : ℝ) ^ 2 ≤ (hexNorm p : ℝ) ^ 2 := by
      have : (p.1.natAbs : ℝ) ≤ (hexNorm p : ℝ) := by exact_mod_cast le_max_left _ _
      rw [habs1] at this; rw [← sq_abs (p.1 : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : (p.2 : ℝ) ^ 2 ≤ (hexNorm p : ℝ) ^ 2 := by
      have : (p.2.natAbs : ℝ) ≤ (hexNorm p : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
      rw [habs2] at this; rw [← sq_abs (p.2 : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h3 : ((p.1 : ℝ) + (p.2 : ℝ)) ^ 2 ≤ (hexNorm p : ℝ) ^ 2 := by
      have : ((p.1 + p.2).natAbs : ℝ) ≤ (hexNorm p : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
      rw [habs3] at this; rw [← sq_abs ((p.1 : ℝ) + (p.2 : ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [hsq]
    by_cases hprod : (p.1 : ℝ) * (p.2 : ℝ) ≤ 0
    · by_cases hle : (p.1 : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 2
      · nlinarith only [h2, hprod, hle]
      · nlinarith only [h1, hprod, hle]
    · push Not at hprod
      nlinarith only [h3, hprod]
  constructor
  · have hnn : 0 ≤ (Real.sqrt 3 / 2) * (hexNorm p : ℝ) := by positivity
    have hsq' : ((Real.sqrt 3 / 2) * (hexNorm p : ℝ)) ^ 2 = (3 / 4 : ℝ) * (hexNorm p : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith only [hlo, hsq', hnn, norm_nonneg (latL p)]
  · nlinarith only [hhi, norm_nonneg (latL p), Nat.cast_nonneg (α := ℝ) (hexNorm p)]

lemma latL_injective : Function.Injective latL := by
  intro p q h
  have h0 : latL (p - q) = 0 := by
    rw [show latL (p - q) = latL p - latL q by
      apply Complex.ext <;> simp [latL, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im] <;> ring]
    rw [h, sub_self]
  have hb := (latL_norm_bounds (p - q)).1
  rw [h0, norm_zero] at hb
  have hhn : hexNorm (p - q) = 0 := by
    have : (hexNorm (p - q) : ℝ) = 0 := by
      nlinarith only [hb, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), Nat.cast_nonneg (α := ℝ) (hexNorm (p - q))]
    exact_mod_cast this
  exact sub_eq_zero.mp (hexNorm_zero_iff.mp hhn)

lemma mulZ_eq_of_unit {u v : ℤ × ℤ} (hu : u ∈ U6) (hv : v ∈ U6) :
    ∃ k : ℕ, k < 6 ∧ v = (mulZ^[k]) u := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  simp only [U6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hu hv
  have hmem : ∀ w : ℤ × ℤ, w ∈ ({(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)} : Finset (ℤ × ℤ)) →
      ∃ k : ℕ, k < 6 ∧ w = (mulZ^[k]) (1, 0) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, by simp [mulZ]⟩
    · exact ⟨2, by decide, by simp [Function.iterate_succ_apply, mulZ]⟩
    · exact ⟨3, by decide, by simp [Function.iterate_succ_apply, mulZ]⟩
    · exact ⟨4, by decide, by simp [Function.iterate_succ_apply, mulZ]⟩
    · exact ⟨5, by decide, by simp [Function.iterate_succ_apply, mulZ]⟩
  obtain ⟨k1, hk1, he1⟩ := hmem (a, b) (by simpa only [U6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hu)
  obtain ⟨k2, hk2, he2⟩ := hmem (c, d) (by simpa only [U6, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hv)
  refine ⟨(k2 + 6 - k1) % 6, Nat.mod_lt _ (by decide), ?_⟩
  have hiter : ∀ m : ℕ, (mulZ^[m + 6]) (1, 0) = (mulZ^[m]) (1, 0) := fun m => by
    rw [Function.iterate_add_apply, mulZ_six]
  have hmod : ∀ m : ℕ, (mulZ^[m % 6]) (1, 0) = (mulZ^[m]) (1, 0) := fun m => by
    have : m = m % 6 + 6 * (m / 6) := by omega
    conv_rhs => rw [this]
    generalize m / 6 = q
    induction q with
    | zero => simp
    | succ q ih => rw [show 6 * (q + 1) = 6 * q + 6 by ring, ← add_assoc, hiter, ih]
  rw [he1, he2, ← Function.iterate_add_apply]
  have hsum : (k2 + 6 - k1) % 6 + k1 = k2 + 6 * (((k2 + 6 - k1) % 6 + k1) / 6) := by omega
  have hmod_it : ∀ m : ℕ, (mulZ^[m % 6]) (1, 0) = (mulZ^[m]) (1, 0) := fun m => by
    have hd : m = m % 6 + 6 * (m / 6) := by omega
    conv_rhs => rw [hd]
    generalize m / 6 = q
    induction q with
    | zero => simp
    | succ q ih => rw [show 6 * (q + 1) = 6 * q + 6 by ring, ← add_assoc, hiter, ih]
  rw [← hmod_it ((k2 + 6 - k1) % 6 + k1), show ((k2 + 6 - k1) % 6 + k1) % 6 = k2 % 6 by omega, hmod_it k2]

/-- Step-down lemma: every nonzero lattice point has a neighbor of strictly smaller `hexNorm`. -/
lemma hexNorm_exists_pred {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    ∃ u ∈ U6, hexNorm (p - u) + 1 = hexNorm p := by
  rcases p with ⟨a, b⟩
  have hne : a ≠ 0 ∨ b ≠ 0 := by by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
  have hge1 : 1 ≤ hexNorm (a, b) := by
    have : hexNorm (a, b) ≠ 0 := fun h => hp (hexNorm_zero_iff.mp h)
    omega
  by_cases ha : 0 < a
  · by_cases hb : 0 ≤ b
    · refine ⟨(1, 0), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
    · by_cases hab : 0 ≤ a + b
      · refine ⟨(1, -1), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
      · refine ⟨(0, -1), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
  · push Not at ha
    by_cases hb : 0 < b
    · by_cases hab : 0 < a + b
      · refine ⟨(0, 1), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
      · refine ⟨(-1, 1), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
    · push Not at hb
      by_cases ha0 : a < 0
      · refine ⟨(-1, 0), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
      · refine ⟨(0, -1), by simp [U6], ?_⟩; simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega

/-- Two predecessors of `p` with strictly smaller `hexNorm` are adjacent unit steps. -/
lemma hexNorm_two_preds_adj {p u1 u2 : ℤ × ℤ}
    (hu1 : u1 ∈ U6) (hu2 : u2 ∈ U6) (hne : u1 ≠ u2)
    (h1 : hexNorm (p - u1) + 1 = hexNorm p)
    (h2 : hexNorm (p - u2) + 1 = hexNorm p) :
    (p - u2) - (p - u1) ∈ U6 := by
  have hdiff : (p - u2) - (p - u1) = u1 - u2 := by ext <;> simp
  rw [hdiff]
  have hcond : ∀ u ∈ U6, hexNorm (p - u) + 1 = hexNorm p →
      (u.1 = 0 → p.1.natAbs < hexNorm p) ∧
      (u.2 = 0 → p.2.natAbs < hexNorm p) ∧
      (u.1 + u.2 = 0 → (p.1 + p.2).natAbs < hexNorm p) ∧
      (u.1 = 1 → p.1.natAbs = hexNorm p → 0 < p.1) ∧
      (u.1 = -1 → p.1.natAbs = hexNorm p → p.1 < 0) ∧
      (u.2 = 1 → p.2.natAbs = hexNorm p → 0 < p.2) ∧
      (u.2 = -1 → p.2.natAbs = hexNorm p → p.2 < 0) ∧
      (u.1 + u.2 = 1 → (p.1 + p.2).natAbs = hexNorm p → 0 < p.1 + p.2) ∧
      (u.1 + u.2 = -1 → (p.1 + p.2).natAbs = hexNorm p → p.1 + p.2 < 0) := by
    intro u _ hpu
    have hlt1 : (p.1 - u.1).natAbs < hexNorm p := by
      have : (p.1 - u.1).natAbs ≤ hexNorm (p - u) := le_max_left _ _
      omega
    have hlt2 : (p.2 - u.2).natAbs < hexNorm p := by
      have : (p.2 - u.2).natAbs ≤ hexNorm (p - u) := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hlt3 : (p.1 + p.2 - (u.1 + u.2)).natAbs < hexNorm p := by
      have : ((p - u).1 + (p - u).2).natAbs ≤ hexNorm (p - u) := le_trans (le_max_right _ _) (le_max_right _ _)
      rw [show (p - u).1 + (p - u).2 = p.1 + p.2 - (u.1 + u.2) by simp; ring] at this
      omega
    exact ⟨fun h => by rw [h, sub_zero] at hlt1; exact hlt1,
      fun h => by rw [h, sub_zero] at hlt2; exact hlt2,
      fun h => by rw [h, sub_zero] at hlt3; exact hlt3,
      fun h he => by rw [h] at hlt1; omega,
      fun h he => by rw [h] at hlt1; omega,
      fun h he => by rw [h] at hlt2; omega,
      fun h he => by rw [h] at hlt2; omega,
      fun h he => by rw [h] at hlt3; omega,
      fun h he => by rw [h] at hlt3; omega⟩
  have hmax : p.1.natAbs = hexNorm p ∨ p.2.natAbs = hexNorm p ∨ (p.1 + p.2).natAbs = hexNorm p := by
    unfold hexNorm; omega
  have c1 := hcond u1 hu1 h1
  have c2 := hcond u2 hu2 h2
  simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
  rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hu2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide |
    (exfalso
     norm_num at c1 c2
     rcases hmax with hm | hm | hm
     · omega
     · omega
     · omega)

/-! ### 2D vector helpers on `ℂ` -/

def cr2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def dt2 (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

lemma cr2_anticomm (u v : ℂ) : cr2 u v = -cr2 v u := by unfold cr2; ring
lemma cr2_self (u : ℂ) : cr2 u u = 0 := by unfold cr2; ring
lemma dt2_comm (u v : ℂ) : dt2 u v = dt2 v u := by unfold dt2; ring
lemma dt2_self (u : ℂ) : dt2 u u = ‖u‖ ^ 2 := by
  unfold dt2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
lemma cr2_smul_left (t : ℝ) (u v : ℂ) : cr2 ((t : ℂ) * u) v = t * cr2 u v := by
  unfold cr2; simp [Complex.mul_re, Complex.mul_im]; ring
lemma cr2_smul_right (t : ℝ) (u v : ℂ) : cr2 u ((t : ℂ) * v) = t * cr2 u v := by
  unfold cr2; simp [Complex.mul_re, Complex.mul_im]; ring
lemma cr2_add_left (u1 u2 v : ℂ) : cr2 (u1 + u2) v = cr2 u1 v + cr2 u2 v := by
  unfold cr2; simp [Complex.add_re, Complex.add_im]; ring
lemma cr2_add_right (u v1 v2 : ℂ) : cr2 u (v1 + v2) = cr2 u v1 + cr2 u v2 := by
  unfold cr2; simp [Complex.add_re, Complex.add_im]; ring
lemma dt2_add_right (u v1 v2 : ℂ) : dt2 u (v1 + v2) = dt2 u v1 + dt2 u v2 := by
  unfold dt2; simp [Complex.add_re, Complex.add_im]; ring
lemma dt2_smul_right (t : ℝ) (u v : ℂ) : dt2 u ((t : ℂ) * v) = t * dt2 u v := by
  unfold dt2; simp [Complex.mul_re, Complex.mul_im]; ring

lemma cr2_cramer (a b c : ℂ) :
    (cr2 a c : ℂ) * b = (cr2 a b : ℂ) * c + (cr2 b c : ℂ) * a := by
  apply Complex.ext <;> simp [cr2, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

lemma cr2_mul_norm_sq (a b c : ℂ) :
    ‖b‖ ^ 2 * cr2 a c = cr2 a b * dt2 b c + cr2 b c * dt2 a b := by
  rw [← dt2_self b]; unfold cr2 dt2; ring

lemma lagrange_2d (a b : ℂ) :
    cr2 a b ^ 2 + dt2 a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← dt2_self a, ← dt2_self b]; unfold cr2 dt2; ring

lemma norm_sub_sq_2d (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * dt2 a b := by
  rw [← dt2_self (a - b), ← dt2_self a, ← dt2_self b]
  unfold dt2; simp [Complex.sub_re, Complex.sub_im]; ring

lemma norm_add_sq_2d (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * dt2 a b := by
  rw [← dt2_self (a + b), ← dt2_self a, ← dt2_self b]
  unfold dt2; simp [Complex.add_re, Complex.add_im]; ring

/-- 6-sector cone covering lemma in `ℂ`. -/
lemma six_sector_cover (d : ZMod 6 → ℂ)
    (hadj : ∀ t : ZMod 6, 0 < cr2 (d t) (d (t + 1)))
    (hskip : ∀ t : ZMod 6, 0 < cr2 (d t) (d (t + 2)))
    (v : ℂ) :
    ∃ t : ZMod 6, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ v = (α : ℂ) * d t + (β : ℂ) * d (t + 1) := by
  by_cases hv : v = 0
  · exact ⟨0, 0, 0, le_rfl, le_rfl, by simp [hv]⟩
  have hzero : (cr2 (d 2) (d 4) : ℂ) * d 0 + (cr2 (d 4) (d 0) : ℂ) * d 2 + (cr2 (d 0) (d 2) : ℂ) * d 4 = 0 := by
    have hc := cr2_cramer (d 0) (d 2) (d 4)
    have h40 : cr2 (d 4) (d 0) = -cr2 (d 0) (d 4) := cr2_anticomm _ _
    rw [h40]; push_cast; linear_combination -hc
  have hc0 : 0 < cr2 (d 0) (d 2) := hskip 0
  have hc2 : 0 < cr2 (d 2) (d 4) := hskip 2
  have hc4 : 0 < cr2 (d 4) (d 0) := hskip 4
  have hsum_v : cr2 (d 2) (d 4) * cr2 (d 0) v + cr2 (d 4) (d 0) * cr2 (d 2) v + cr2 (d 0) (d 2) * cr2 (d 4) v = 0 := by
    have h := congrArg (fun w => cr2 w v) hzero
    simp only [cr2_add_left, cr2_smul_left] at h
    simpa [cr2] using h
  have hex_ge : ∃ t : ZMod 6, 0 ≤ cr2 (d t) v := by
    by_contra hall; push Not at hall
    have := hall 0; have := hall 2; have := hall 4
    nlinarith only [hsum_v, hc0, hc2, hc4, hall 0, hall 2, hall 4]
  have hex_le : ∃ t : ZMod 6, cr2 (d t) v ≤ 0 := by
    by_contra hall; push Not at hall
    nlinarith only [hsum_v, hc0, hc2, hc4, hall 0, hall 2, hall 4]
  have hex_flip : ∃ t : ZMod 6, 0 ≤ cr2 (d t) v ∧ cr2 (d (t + 1)) v ≤ 0 := by
    obtain ⟨t0, ht0⟩ := hex_ge
    by_contra hno; push Not at hno
    have hall : ∀ k : ℕ, 0 ≤ cr2 (d (t0 + k)) v := fun k => by
      induction k with
      | zero => simpa using ht0
      | succ k ih =>
        have hpos : 0 < cr2 (d (t0 + k + 1)) v := hno (t0 + k) ih
        simpa [add_assoc] using hpos.le
    obtain ⟨t1, ht1⟩ := hex_le
    let k : ℕ := (t1 - t0).val
    have heq : t0 + (k : ZMod 6) = t1 := by simp [k]
    have hge := hall k; rw [heq] at hge
    have heq0 : cr2 (d t1) v = 0 := le_antisymm ht1 hge
    have hpos : 0 < cr2 (d (t1 + 1)) v := hno t1 hge
    have heq_all : ∃ s : ZMod 6, 0 < cr2 (d s) v ∧ cr2 (d (s + 1)) v ≤ 0 := by
      by_contra hno2; push Not at hno2
      have hpos_all : ∀ m : ℕ, 0 < cr2 (d (t1 + 1 + m)) v := fun m => by
        induction m with
        | zero => simpa using hpos
        | succ m ih =>
          have := hno2 (t1 + 1 + m) ih
          simpa [add_assoc] using this
      have := hpos_all 5
      rw [show t1 + 1 + ((5 : ℕ) : ZMod 6) = t1 by rw [add_assoc]; change t1 + (6 : ZMod 6) = t1; rw [show (6 : ZMod 6) = 0 by decide, add_zero]] at this
      linarith only [this, heq0]
    obtain ⟨s, hs1, hs2⟩ := heq_all
    exact (hno s hs1.le).not_ge hs2
  obtain ⟨t, ht1, ht2⟩ := hex_flip
  have hdt := hadj t
  have hcr := cr2_cramer (d t) v (d (t + 1))
  refine ⟨t, -cr2 (d (t + 1)) v / cr2 (d t) (d (t + 1)), cr2 (d t) v / cr2 (d t) (d (t + 1)),
    div_nonneg (by linarith only [ht2]) hdt.le, div_nonneg ht1 hdt.le, ?_⟩
  have hne : (cr2 (d t) (d (t + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.ne'
  apply mul_left_cancel₀ hne
  have h1 : cr2 v (d (t + 1)) = -cr2 (d (t + 1)) v := cr2_anticomm _ _
  rw [hcr, h1]; push_cast
  field_simp [hne]; ring

/-! ### Orthonormal tangent frame & gnomonic projection -/

lemma exists_orth_frame (a : X) (ha : sphere a) :
    ∃ e1 e2 : X, sphere e1 ∧ sphere e2 ∧ dot e1 e2 = 0 ∧ dot e1 a = 0 ∧ dot e2 a = 0 ∧ D e1 e2 a = 1 := by
  let w : X := if |a 0| < 4 / 5 then ![1, 0, 0] else ![0, 1, 0]
  let u : X := w - dot w a • a
  have hu_pos : 0 < dot u u := by
    have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      simpa [sphere, dot, Fin.sum_univ_three, sq] using ha
    have hdu : dot u u = dot w w - (dot w a) ^ 2 := by
      simp only [u, dot, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha_sq ⊢
      linear_combination (w 0 * a 0 + w 1 * a 1 + w 2 * a 2) ^ 2 * ha_sq
    rw [hdu]
    by_cases h0 : |a 0| < 4 / 5
    · have hw : w = ![1, 0, 0] := ite_eq_left h0
      rw [hw]; simp only [dot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have : a 0 ^ 2 < 16 / 25 := by rw [← sq_abs]; nlinarith only [h0, abs_nonneg (a 0)]
      linarith only [this]
    · push Not at h0
      have hw : w = ![0, 1, 0] := ite_eq_right (not_lt.mpr h0)
      rw [hw]; simp only [dot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have : 16 / 25 ≤ a 0 ^ 2 := by rw [← sq_abs]; nlinarith only [h0, abs_nonneg (a 0)]
      nlinarith only [this, ha_sq, sq_nonneg (a 2)]
  let r : ℝ := Real.sqrt (dot u u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr_sq : r ^ 2 = dot u u := Real.sq_sqrt hu_pos.le
  let e1 : X := r⁻¹ • u
  let e2 : X := a ⨯₃ e1
  have he1_sph : sphere e1 := by
    simp only [sphere, e1, dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at hr_sq ⊢
    field_simp [hr_pos.ne']
    simpa [dot, Fin.sum_univ_three, sq] using hr_sq.symm
  have he1_a : dot e1 a = 0 := by
    have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      simpa [sphere, dot, Fin.sum_univ_three, sq] using ha
    simp only [e1, u, dot, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination -r⁻¹ * (w 0 * a 0 + w 1 * a 1 + w 2 * a 2) * ha_sq
  have he2_a : dot e2 a = 0 := by
    simp [e2, dot, cross_apply, Fin.sum_univ_three]; ring
  have he1_e2 : dot e1 e2 = 0 := by
    simp [e2, dot, cross_apply, Fin.sum_univ_three]; ring
  have hlag : dot e2 e2 = dot a a * dot e1 e1 - (dot a e1) ^ 2 := by
    change (a ⨯₃ e1) ⬝ᵥ (a ⨯₃ e1) = _
    rw [cross_dot_cross a e1 a e1, dotProduct_comm e1 a]; change _ = (a ⬝ᵥ a) * (e1 ⬝ᵥ e1) - (a ⬝ᵥ e1) ^ 2; ring
  have he2_sph : sphere e2 := by
    unfold sphere; rw [hlag, show dot a a = 1 from ha, show dot e1 e1 = 1 from he1_sph,
      show dot a e1 = 0 by rw [show dot a e1 = dot e1 a by simp only [dot, Fin.sum_univ_three]; ring]; exact he1_a]
    ring
  have hD : D e1 e2 a = 1 := by
    have h1 : D e1 e2 a = dot e2 e2 := by
      have hcyc : D e1 e2 a = D a e1 e2 := by rw [← GeoCD.VertexStar.cyclic, ← GeoCD.VertexStar.cyclic]
      rw [hcyc]; rfl
    rw [h1, he2_sph]
  exact ⟨e1, e2, he1_sph, he2_sph, he1_e2, he1_a, he2_a, hD⟩

lemma parseval_frame {a e1 e2 u : X}
    (ha : sphere a) (he1 : sphere e1) (he2 : sphere e2)
    (h12 : dot e1 e2 = 0) (h1a : dot e1 a = 0) (h2a : dot e2 a = 0) :
    dot u e1 ^ 2 + dot u e2 ^ 2 + dot u a ^ 2 = dot u u := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![e1, e2, a]
  have hMMt : M * Mᵀ = 1 := by
    simp only [sphere, dot, Fin.sum_univ_three] at ha he1 he2 h12 h1a h2a
    ext p q
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply]
    fin_cases p <;> fin_cases q <;>
      (simp only [M]; norm_num) <;>
      first | exact he1 | exact he2 | exact ha
            | (linear_combination h12) | (linear_combination h1a) | (linear_combination h2a)
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMt
  have hMv : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hMtM, Matrix.one_mulVec]
  simp only [M, Matrix.mulVec, dotProduct, dot, Fin.sum_univ_three, sq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hMv ⊢
  linarith only [hMv]

lemma gnom_dist_bounds {a e1 e2 u v : X} {H0 : ℝ}
    (ha : sphere a) (he1 : sphere e1) (he2 : sphere e2)
    (h12 : dot e1 e2 = 0) (h1a : dot e1 a = 0) (h2a : dot e2 a = 0)
    (hH : 0 < H0) (hu : sphere u) (hv : sphere v)
    (hdu : H0 * chord a u ≤ H0 / 30) (hdv : H0 * chord a v ≤ H0 / 30) :
    let G : X → ℂ := fun y => ⟨H0 * (dot y e1 / dot y a), H0 * (dot y e2 / dot y a)⟩
    0 < dot u a ∧ 0 < dot v a ∧
    0.995 * (H0 * chord u v) ≤ ‖G u - G v‖ ∧ ‖G u - G v‖ ≤ 1.005 * (H0 * chord u v) := by
  have hchu : chord a u ≤ 1 / 30 := by nlinarith only [hdu, hH]
  have hchv : chord a v ≤ 1 / 30 := by nlinarith only [hdv, hH]
  have hcu : 1 - 1 / 1800 ≤ dot u a := by
    have hsq := chord_sq_sphere ha hu
    have h1 : chord a u ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := pow_le_pow_left₀ (chord_nonneg _ _) hchu 2
    have hc : dot a u = dot u a := by simp only [dot, Fin.sum_univ_three]; ring
    linarith only [hsq, h1, hc]
  have hcv : 1 - 1 / 1800 ≤ dot v a := by
    have hsq := chord_sq_sphere ha hv
    have h1 : chord a v ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := pow_le_pow_left₀ (chord_nonneg _ _) hchv 2
    have hc : dot a v = dot v a := by simp only [dot, Fin.sum_univ_three]; ring
    linarith only [hsq, h1, hc]
  have hpu : 0 < dot u a := by linarith only [hcu]
  have hpv : 0 < dot v a := by linarith only [hcv]
  have hcu1 : dot u a ≤ 1 := by
    have hsq := chord_sq_sphere ha hu
    have hc : dot a u = dot u a := by simp only [dot, Fin.sum_univ_three]; ring
    nlinarith only [hsq, hc, sq_nonneg (chord a u)]
  have hcv1 : dot v a ≤ 1 := by
    have hsq := chord_sq_sphere ha hv
    have hc : dot a v = dot v a := by simp only [dot, Fin.sum_univ_three]; ring
    nlinarith only [hsq, hc, sq_nonneg (chord a v)]
  refine ⟨hpu, hpv, ?_⟩
  let u1 : ℂ := ⟨dot u e1, dot u e2⟩
  let v1 : ℂ := ⟨dot v e1, dot v e2⟩
  have hpu_norm : ‖u1‖ ≤ 1 / 30 := by
    have hp := parseval_frame ha he1 he2 h12 h1a h2a (u := u)
    rw [show dot u u = 1 from hu] at hp
    have hns : ‖u1‖ ^ 2 = dot u e1 ^ 2 + dot u e2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u1]; ring
    have hsq : 1 - dot u a ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
      have h1 := chord_sq_sphere ha hu
      have hc : dot a u = dot u a := by simp only [dot, Fin.sum_univ_three]; ring
      nlinarith only [h1, hc, hchu, chord_nonneg a u, hcu1, hpu]
    nlinarith only [hp, hns, hsq, norm_nonneg u1]
  have hpv_norm : ‖v1‖ ≤ 1 / 30 := by
    have hp := parseval_frame ha he1 he2 h12 h1a h2a (u := v)
    rw [show dot v v = 1 from hv] at hp
    have hns : ‖v1‖ ^ 2 = dot v e1 ^ 2 + dot v e2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [v1]; ring
    have hsq : 1 - dot v a ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
      have h1 := chord_sq_sphere ha hv
      have hc : dot a v = dot v a := by simp only [dot, Fin.sum_univ_three]; ring
      nlinarith only [h1, hc, hchv, chord_nonneg a v, hcv1, hpv]
    nlinarith only [hp, hns, hsq, norm_nonneg v1]
  have hdiff_parseval : ‖u1 - v1‖ ^ 2 + (dot u a - dot v a) ^ 2 = chord u v ^ 2 := by
    have hp := parseval_frame ha he1 he2 h12 h1a h2a (u := u - v)
    have hd1 : dot (u - v) e1 = dot u e1 - dot v e1 := by simp [dot, Fin.sum_univ_three]; ring
    have hd2 : dot (u - v) e2 = dot u e2 - dot v e2 := by simp [dot, Fin.sum_univ_three]; ring
    have hda : dot (u - v) a = dot u a - dot v a := by simp [dot, Fin.sum_univ_three]; ring
    have hch : dot (u - v) (u - v) = chord u v ^ 2 := by
      rw [chord_sq]; simp only [dot, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    have hns : ‖u1 - v1‖ ^ 2 = (dot u e1 - dot v e1) ^ 2 + (dot u e2 - dot v e2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [u1, v1]; ring
    rw [hd1, hd2, hda, hch] at hp; linarith only [hp, hns]
  have hda_bd : |dot u a - dot v a| ≤ (1 / 25 : ℝ) * ‖u1 - v1‖ := by
    have hpu_sq := parseval_frame ha he1 he2 h12 h1a h2a (u := u)
    have hpv_sq := parseval_frame ha he1 he2 h12 h1a h2a (u := v)
    rw [show dot u u = 1 from hu] at hpu_sq
    rw [show dot v v = 1 from hv] at hpv_sq
    have hnu : ‖u1‖ ^ 2 = dot u e1 ^ 2 + dot u e2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u1]; ring
    have hnv : ‖v1‖ ^ 2 = dot v e1 ^ 2 + dot v e2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [v1]; ring
    have hdiff_sq : (dot v a - dot u a) * (dot v a + dot u a) = (‖u1‖ - ‖v1‖) * (‖u1‖ + ‖v1‖) := by
      nlinarith only [hpu_sq, hpv_sq, hnu, hnv]
    have h1 : |dot u a - dot v a| * (dot v a + dot u a) = |‖u1‖ - ‖v1‖| * (‖u1‖ + ‖v1‖) := by
      have := congrArg abs hdiff_sq
      have hpos_d : 0 < dot v a + dot u a := by linarith only [hpu, hpv]
      have hnn_n : 0 ≤ ‖u1‖ + ‖v1‖ := by positivity
      rw [abs_mul, abs_mul, abs_of_pos hpos_d, abs_of_nonneg hnn_n, abs_sub_comm (dot v a) (dot u a)] at this
      exact this
    have h2 : |‖u1‖ - ‖v1‖| ≤ ‖u1 - v1‖ := abs_norm_sub_norm_le u1 v1
    have h3 : ‖u1‖ + ‖v1‖ ≤ 1 / 15 := by linarith only [hpu_norm, hpv_norm]
    have h4 : 19 / 10 ≤ dot v a + dot u a := by linarith only [hcu, hcv]
    have h5 : |dot u a - dot v a| * (19 / 10) ≤ ‖u1 - v1‖ * (1 / 15) := by
      calc |dot u a - dot v a| * (19 / 10)
          ≤ |dot u a - dot v a| * (dot v a + dot u a) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = |‖u1‖ - ‖v1‖| * (‖u1‖ + ‖v1‖) := h1
        _ ≤ ‖u1 - v1‖ * (1 / 15) := mul_le_mul h2 h3 (by positivity) (norm_nonneg _)
    linarith only [h5, norm_nonneg (u1 - v1)]
  have huv_lo : 0.999 * chord u v ≤ ‖u1 - v1‖ := by
    have hsq : (dot u a - dot v a) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 * ‖u1 - v1‖ ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hda_bd 2).trans_eq (by ring)
    nlinarith only [hdiff_parseval, hsq, chord_nonneg u v, norm_nonneg (u1 - v1)]
  have huv_hi : ‖u1 - v1‖ ≤ chord u v := by
    nlinarith only [hdiff_parseval, sq_nonneg (dot u a - dot v a), chord_nonneg u v, norm_nonneg (u1 - v1)]
  have hG_eq : (⟨H0 * (dot u e1 / dot u a), H0 * (dot u e2 / dot u a)⟩ : ℂ) -
      ⟨H0 * (dot v e1 / dot v a), H0 * (dot v e2 / dot v a)⟩ =
      (H0 : ℂ) * (((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) := by
    apply Complex.ext <;>
      (simp only [u1, v1, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
       field_simp [hpu.ne', hpv.ne']; ring)
  have herr_norm : ‖(((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) - (u1 - v1)‖ ≤
      0.004 * ‖u1 - v1‖ := by
    have hrew : (((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) - (u1 - v1) =
        (((dot u a)⁻¹ - 1 : ℝ) • (u1 - v1)) + (((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) := by
      simp [sub_smul]; abel
    rw [hrew]
    have ht1 : ‖((dot u a)⁻¹ - 1 : ℝ) • (u1 - v1)‖ ≤ 0.001 * ‖u1 - v1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        have : 1 ≤ (dot u a)⁻¹ := one_le_inv₀ hpu |>.mpr hcu1; linarith only [this])]
      have hinv : (dot u a)⁻¹ - 1 ≤ 0.001 := by
        rw [show (dot u a)⁻¹ - 1 = (1 - dot u a) / dot u a by field_simp [hpu.ne'], div_le_iff₀ hpu]
        linarith only [hcu]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    have ht2 : ‖((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1‖ ≤ 0.003 * ‖u1 - v1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hpu hpv), abs_sub_comm]
      have hden : 0.99 ≤ dot u a * dot v a := by nlinarith only [hcu, hcv]
      have hfrac : |dot u a - dot v a| / (dot u a * dot v a) ≤ 0.05 * ‖u1 - v1‖ := by
        rw [div_le_iff₀ (mul_pos hpu hpv)]; nlinarith only [hda_bd, hden, norm_nonneg (u1 - v1)]
      calc |dot u a - dot v a| / (dot u a * dot v a) * ‖v1‖
          ≤ (0.05 * ‖u1 - v1‖) * (1 / 30) := mul_le_mul hfrac hpv_norm (norm_nonneg _) (by positivity)
        _ ≤ 0.003 * ‖u1 - v1‖ := by nlinarith only [norm_nonneg (u1 - v1)]
    exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
  have hmid_lo : 0.995 * chord u v ≤
      ‖((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1‖ := by
    have htri := norm_sub_norm_le (u1 - v1)
      (-((((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) - (u1 - v1)))
    rw [norm_neg, show (u1 - v1) - -((((dot u a)⁻¹ : ℝ) • (u1 - v1) +
        ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) - (u1 - v1)) =
        (((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) by abel] at htri
    linarith only [htri, herr_norm, huv_lo, huv_hi]
  have hmid_hi :
      ‖((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1‖ ≤
      1.005 * chord u v := by
    have htri := norm_add_le (u1 - v1)
      ((((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) - (u1 - v1))
    rw [show (u1 - v1) + ((((dot u a)⁻¹ : ℝ) • (u1 - v1) +
        ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) - (u1 - v1)) =
        (((dot u a)⁻¹ : ℝ) • (u1 - v1) + ((dot v a - dot u a) / (dot u a * dot v a) : ℝ) • v1) by abel] at htri
    linarith only [htri, herr_norm, huv_hi, chord_nonneg u v]
  dsimp only
  rw [hG_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH.le]
  constructor
  · calc 0.995 * (H0 * chord u v) = H0 * (0.995 * chord u v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmid_lo hH.le
  · calc _ ≤ H0 * (1.005 * chord u v) := mul_le_mul_of_nonneg_left hmid_hi hH.le
      _ = 1.005 * (H0 * chord u v) := by ring

lemma gnom_det_eq {a e1 e2 u v w : X} {H0 : ℝ}
    (hH : 0 < H0) (hD : D e1 e2 a = 1) (hu : 0 < dot u a) (hv : 0 < dot v a) (hw : 0 < dot w a) :
    let G : X → ℂ := fun y => ⟨H0 * (dot y e1 / dot y a), H0 * (dot y e2 / dot y a)⟩
    D u v w = (dot u a * dot v a * dot w a / H0 ^ 2) * cr2 (G v - G u) (G w - G u) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![e1, e2, a]
  have hdetM : M.det = 1 := by
    have : M.det = D e1 e2 a := by
      rw [Matrix.det_fin_three]
      simp only [M, D, dotProduct, cross_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [this, hD]
  have hdet_eq : ∀ p q r : X,
      D p q r = Matrix.det ![M *ᵥ p, M *ᵥ q, M *ᵥ r] := fun p q r => by
    let P : Matrix (Fin 3) (Fin 3) ℝ := ![p, q, r]
    have hPM : (P * Mᵀ).det = P.det * M.det := by rw [Matrix.det_mul, Matrix.det_transpose]
    rw [hdetM, mul_one] at hPM
    have hP : P.det = D p q r := by
      rw [Matrix.det_fin_three]
      simp only [P, D, dotProduct, cross_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hrows : P * Mᵀ = ![M *ᵥ p, M *ᵥ q, M *ᵥ r] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         simp [P, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
    rw [hrows] at hPM; linarith only [hPM, hP]
  rw [hdet_eq]
  have hval : Matrix.det ![M *ᵥ u, M *ᵥ v, M *ᵥ w] =
      dot u a * dot v a * dot w a *
        ((dot v e1 / dot v a - dot u e1 / dot u a) * (dot w e2 / dot w a - dot u e2 / dot u a) -
         (dot v e2 / dot v a - dot u e2 / dot u a) * (dot w e1 / dot w a - dot u e1 / dot u a)) := by
    have heq_m : ∀ y : X, (M *ᵥ y) 0 = dot y e1 ∧ (M *ᵥ y) 1 = dot y e2 ∧ (M *ᵥ y) 2 = dot y a := fun y =>
      ⟨by simp [M, Matrix.mulVec, dotProduct, dot, Fin.sum_univ_three]; ring,
       by simp [M, Matrix.mulVec, dotProduct, dot, Fin.sum_univ_three]; ring,
       by simp [M, Matrix.mulVec, dotProduct, dot, Fin.sum_univ_three]; ring⟩
    let Q : Matrix (Fin 3) (Fin 3) ℝ := ![M *ᵥ u, M *ᵥ v, M *ᵥ w]
    change Q.det = _
    rw [Matrix.det_fin_three]
    change (M *ᵥ u) 0 * (M *ᵥ v) 1 * (M *ᵥ w) 2 - (M *ᵥ u) 0 * (M *ᵥ v) 2 * (M *ᵥ w) 1 -
        (M *ᵥ u) 1 * (M *ᵥ v) 0 * (M *ᵥ w) 2 + (M *ᵥ u) 1 * (M *ᵥ v) 2 * (M *ᵥ w) 0 +
        (M *ᵥ u) 2 * (M *ᵥ v) 0 * (M *ᵥ w) 1 - (M *ᵥ u) 2 * (M *ᵥ v) 1 * (M *ᵥ w) 0 = _
    rw [(heq_m u).1, (heq_m u).2.1, (heq_m u).2.2,
      (heq_m v).1, (heq_m v).2.1, (heq_m v).2.2,
      (heq_m w).1, (heq_m w).2.1, (heq_m w).2.2]
    field_simp [hu.ne', hv.ne', hw.ne']; ring
  dsimp only
  rw [hval]
  unfold cr2; simp [Complex.sub_re, Complex.sub_im]; field_simp [hH.ne']

lemma gnom_det_eq_pos {a e1 e2 u v w : X} {H0 : ℝ}
    (hH : 0 < H0) (hD : D e1 e2 a = 1) (hu : 0 < dot u a) (hv : 0 < dot v a) (hw : 0 < dot w a) :
    let G : X → ℂ := fun y => ⟨H0 * (dot y e1 / dot y a), H0 * (dot y e2 / dot y a)⟩
    0 < D u v w ↔ 0 < cr2 (G v - G u) (G w - G u) := by
  dsimp only
  rw [gnom_det_eq (H0 := H0) hH hD hu hv hw]
  exact mul_pos_iff_of_pos_left (div_pos (mul_pos (mul_pos hu hv) hw) (sq_pos_of_pos hH))

/-- Good triangle angle bounds in gnomonic coordinates. -/
lemma gnom_tri_bounds {p q : ℂ}
    (hp1 : 0.98 ≤ ‖p‖) (hp2 : ‖p‖ ≤ 1.02)
    (hq1 : 0.98 ≤ ‖q‖) (hq2 : ‖q‖ ≤ 1.02)
    (hr1 : 0.98 ≤ ‖p - q‖) (hr2 : ‖p - q‖ ≤ 1.02)
    (hpos : 0 < cr2 p q) :
    0.42 < dt2 p q ∧ dt2 p q < 0.60 ∧ 0.76 < cr2 p q ∧ cr2 p q < 1.05 := by
  have hns := norm_sub_sq_2d p q
  have hps : (0.98 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 ≤ (1.02 : ℝ) ^ 2 :=
    ⟨pow_le_pow_left₀ (by norm_num) hp1 2, pow_le_pow_left₀ (norm_nonneg _) hp2 2⟩
  have hqs : (0.98 : ℝ) ^ 2 ≤ ‖q‖ ^ 2 ∧ ‖q‖ ^ 2 ≤ (1.02 : ℝ) ^ 2 :=
    ⟨pow_le_pow_left₀ (by norm_num) hq1 2, pow_le_pow_left₀ (norm_nonneg _) hq2 2⟩
  have hrs : (0.98 : ℝ) ^ 2 ≤ ‖p - q‖ ^ 2 ∧ ‖p - q‖ ^ 2 ≤ (1.02 : ℝ) ^ 2 :=
    ⟨pow_le_pow_left₀ (by norm_num) hr1 2, pow_le_pow_left₀ (norm_nonneg _) hr2 2⟩
  have hdt_lo : 0.44 < dt2 p q := by linarith only [hns, hps.1, hqs.1, hrs.2]
  have hdt_hi : dt2 p q < 0.57 := by linarith only [hns, hps.2, hqs.2, hrs.1]
  have hlag := lagrange_2d p q
  have hcr_lo : 0.76 < cr2 p q := by
    have : 0.76 ^ 2 < cr2 p q ^ 2 := by nlinarith only [hlag, hps.1, hqs.1, hdt_hi, hdt_lo]
    nlinarith only [this, hpos]
  have hcr_hi : cr2 p q < 1.05 := by
    have : cr2 p q ^ 2 < 1.05 ^ 2 := by nlinarith only [hlag, hps.2, hqs.2, sq_nonneg (dt2 p q)]
    nlinarith only [this, hpos]
  exact ⟨by linarith only [hdt_lo], by linarith only [hdt_hi], hcr_lo, hcr_hi⟩

end GeoSmoothMellin
