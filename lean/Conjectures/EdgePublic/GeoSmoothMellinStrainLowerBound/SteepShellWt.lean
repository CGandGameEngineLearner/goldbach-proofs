import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldGeom

/-!
  Lattice shell decomposition, tail bound, exact unit-triangle segment weights,
  piecewise-linear Cauchy-Schwarz (LB14), and cyclic-3-orientation trace identity.
  Follows EDGE-Public D1/paper.md section LB5.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real
open scoped BigOperators Classical Matrix

/-! ### Lattice shells & tail bound -/

def quadZ (p : ℤ × ℤ) : ℕ := (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat

lemma quadZ_cast (p : ℤ × ℤ) : (quadZ p : ℤ) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  unfold quadZ
  have hnn : 0 ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
    nlinarith only [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  exact Int.toNat_of_nonneg hnn

lemma latL_norm_sq_eq_quadZ (p : ℤ × ℤ) : ‖latL p‖ ^ 2 = (quadZ p : ℝ) := by
  rw [latL_norm_sq]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (quadZ_cast p)
  push_cast at h
  linarith only [h]

lemma quadZ_zero_iff (p : ℤ × ℤ) : quadZ p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    have hz : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0 := by rw [← quadZ_cast p, h]; rfl
    have h1 : p.1 = 0 := by nlinarith only [hz, sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith only [hz, h1]
    exact Prod.ext h1 h2
  · rintro rfl; decide

lemma quadZ_mulZ (p : ℤ × ℤ) : quadZ (mulZ p) = quadZ p := by
  have h : (quadZ (mulZ p) : ℤ) = (quadZ p : ℤ) := by
    rw [quadZ_cast, quadZ_cast]; unfold mulZ; ring
  exact_mod_cast h

lemma quadZ_neg (p : ℤ × ℤ) : quadZ (-p) = quadZ p := by
  have h : (quadZ (-p) : ℤ) = (quadZ p : ℤ) := by
    rw [quadZ_cast, quadZ_cast]; simp
  exact_mod_cast h

lemma quadZ_eq_one_iff (p : ℤ × ℤ) : quadZ p = 1 ↔ p ∈ U6 := by
  constructor
  · intro h
    have hz : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 := by rw [← quadZ_cast p, h]; rfl
    have h1 : p.1.natAbs ≤ 1 := by
      have : p.1 ^ 2 ≤ 1 := by nlinarith only [hz, sq_nonneg (p.1 + 2 * p.2)]
      nlinarith only [this, sq_abs p.1, Int.natCast_natAbs p.1]
    have h2 : p.2.natAbs ≤ 1 := by
      have : p.2 ^ 2 ≤ 1 := by nlinarith only [hz, sq_nonneg (2 * p.1 + p.2)]
      nlinarith only [this, sq_abs p.2, Int.natCast_natAbs p.2]
    rcases p with ⟨a, c⟩
    have ha : -1 ≤ a ∧ a ≤ 1 := by dsimp at h1; omega
    have hc : -1 ≤ c ∧ c ≤ 1 := by dsimp at h2; omega
    dsimp only at hz
    have hcases_a : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hcases_c : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    have hne_pair : ∀ a' c' : ℤ, a' ^ 2 + a' * c' + c' ^ 2 = 1 →
        (a', c') = (1, 0) ∨ (a', c') = (0, 1) ∨ (a', c') = (-1, 1) ∨
        (a', c') = (-1, 0) ∨ (a', c') = (0, -1) ∨ (a', c') = (1, -1) →
        (a', c') ∈ U6 := fun _ _ _ hm => by simp only [U6, Finset.mem_insert, Finset.mem_singleton]; exact hm
    rcases hcases_a with rfl | rfl | rfl <;> rcases hcases_c with rfl | rfl | rfl
    · norm_num at hz
    · exact hne_pair _ _ hz (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact hne_pair _ _ hz (Or.inr (Or.inr (Or.inl rfl)))
    · exact hne_pair _ _ hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · norm_num at hz
    · exact hne_pair _ _ hz (Or.inr (Or.inl rfl))
    · exact hne_pair _ _ hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact hne_pair _ _ hz (Or.inl rfl)
    · norm_num at hz
  · intro hp
    simp only [U6, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma quadZ_ne_two (p : ℤ × ℤ) : quadZ p ≠ 2 := by
  intro h
  have hz : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 2 := by rw [← quadZ_cast p, h]; rfl
  have h1 : 3 * p.1 ^ 2 ≤ 8 := by nlinarith only [hz, sq_nonneg (p.1 + 2 * p.2)]
  have h2 : 3 * p.2 ^ 2 ≤ 8 := by nlinarith only [hz, sq_nonneg (2 * p.1 + p.2)]
  rcases p with ⟨a, c⟩; dsimp only at h1 h2 hz
  have h1b : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith only [h1], by nlinarith only [h1]⟩
  have h2b : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith only [h2], by nlinarith only [h2]⟩
  have hca : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hcc : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases hca with rfl | rfl | rfl <;> rcases hcc with rfl | rfl | rfl <;> norm_num at hz

lemma three_hexNorm_sq_le (p : ℤ × ℤ) : 3 * hexNorm p ^ 2 ≤ 4 * quadZ p := by
  have hz : (quadZ p : ℤ) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := quadZ_cast p
  have ha : 3 * p.1 ^ 2 ≤ 4 * (quadZ p : ℤ) := by nlinarith only [hz, sq_nonneg (p.1 + 2 * p.2)]
  have hb : 3 * p.2 ^ 2 ≤ 4 * (quadZ p : ℤ) := by nlinarith only [hz, sq_nonneg (2 * p.1 + p.2)]
  have hc : 3 * (p.1 + p.2) ^ 2 ≤ 4 * (quadZ p : ℤ) := by nlinarith only [hz, sq_nonneg (p.1 - p.2)]
  have hmax : hexNorm p = max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs) := by unfold hexNorm; omega
  have hsq_cast : ∀ t : ℤ, (t.natAbs : ℤ) ^ 2 = t ^ 2 := fun t => by
    rw [Int.natCast_natAbs, sq_abs]
  have hle : 3 * (hexNorm p : ℤ) ^ 2 ≤ 4 * (quadZ p : ℤ) := by
    rw [hmax]
    rcases le_total p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total p.2.natAbs (p.1 + p.2).natAbs with h2 | h2
      · rw [max_eq_right h2, hsq_cast]; exact hc
      · rw [max_eq_left h2, hsq_cast]; exact hb
    · rw [max_eq_left h1, hsq_cast]; exact ha
  exact_mod_cast hle

lemma hexNorm_le_quadZ (p : ℤ × ℤ) : hexNorm p ≤ quadZ p := by
  have h := three_hexNorm_sq_le p
  by_cases h0 : hexNorm p ≤ 1
  · by_cases hp : p = (0, 0)
    · subst hp; decide
    · have : 0 < quadZ p := Nat.pos_of_ne_zero (fun hz => hp ((quadZ_zero_iff p).mp hz))
      omega
  · nlinarith only [h, h0]

lemma hexNorm_le_two_sqrt_quadZ (p : ℤ × ℤ) : (hexNorm p : ℝ) ≤ 2 * Real.sqrt (quadZ p : ℝ) := by
  have h : (3 : ℝ) * (hexNorm p : ℝ) ^ 2 ≤ 4 * (quadZ p : ℝ) := by
    exact_mod_cast three_hexNorm_sq_le p
  have hs : (2 * Real.sqrt (quadZ p : ℝ)) ^ 2 = 4 * (quadZ p : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
  nlinarith only [h, hs, Real.sqrt_nonneg (quadZ p : ℝ), Nat.cast_nonneg (α := ℝ) (hexNorm p)]

def hexBall (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun p => hexNorm p ≤ M)

lemma mem_hexBall_iff {M : ℕ} {p : ℤ × ℤ} : p ∈ hexBall M ↔ hexNorm p ≤ M := by
  simp only [hexBall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have h1 : p.1.natAbs ≤ M := le_trans (by unfold hexNorm; omega) h
    have h2 : p.2.natAbs ≤ M := le_trans (by unfold hexNorm; omega) h
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩

lemma hexBall_card_le (M : ℕ) : (hexBall M).card ≤ (2 * M + 1) ^ 2 := by
  calc (hexBall M).card
      ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
        Finset.card_filter_le _ _
    _ = (Finset.Icc (-(M : ℤ)) (M : ℤ)).card * (Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
        Finset.card_product _ _
    _ = (2 * M + 1) ^ 2 := by
        have hc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
          rw [Int.card_Icc]; omega
        rw [hc, sq]

def shellSet (s : ℕ) : Finset (ℤ × ℤ) := (hexBall s).filter (fun p => quadZ p = s)

lemma mem_shellSet_iff {s : ℕ} {p : ℤ × ℤ} : p ∈ shellSet s ↔ quadZ p = s := by
  simp only [shellSet, Finset.mem_filter, mem_hexBall_iff]
  constructor
  · exact And.right
  · intro h; exact ⟨h ▸ hexNorm_le_quadZ p, h⟩

lemma shellSet_card_le (s : ℕ) : (shellSet s).card ≤ (4 * s + 1) ^ 2 := by
  calc (shellSet s).card ≤ (hexBall s).card := Finset.card_filter_le _ _
    _ ≤ (2 * s + 1) ^ 2 := hexBall_card_le s
    _ ≤ (4 * s + 1) ^ 2 := by nlinarith only

lemma shellSet_card_tight {s : ℕ} (hs : 1 ≤ s) : (shellSet s).card ≤ 100 * s := by
  let R : ℕ := 2 * Nat.sqrt s + 2
  have hsub : shellSet s ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    intro p hp
    have hq : quadZ p = s := mem_shellSet_iff.mp hp
    have hh := three_hexNorm_sq_le p; rw [hq] at hh
    have hns : (Nat.sqrt s + 1) ^ 2 > s := by
      have := Nat.lt_succ_sqrt s; rw [sq]; exact this
    have hle : hexNorm p ≤ R := by
      have : hexNorm p ^ 2 ≤ R ^ 2 := by dsimp [R]; nlinarith only [hh, hns]
      nlinarith only [this]
    have h1 : p.1.natAbs ≤ R := le_trans (by unfold hexNorm; omega) hle
    have h2 : p.2.natAbs ≤ R := le_trans (by unfold hexNorm; omega) hle
    simp only [Finset.mem_product, Finset.mem_Icc]; omega
  have hR_card : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]; omega
  have hsq_le : Nat.sqrt s ^ 2 ≤ s := by rw [sq]; exact Nat.sqrt_le s
  calc (shellSet s).card
      ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_le_card hsub
    _ = (2 * R + 1) ^ 2 := by rw [Finset.card_product, hR_card, sq]
    _ = (4 * Nat.sqrt s + 5) ^ 2 := by dsimp [R]; ring
    _ ≤ 100 * s := by nlinarith only [hsq_le, hs]

lemma theta_split_le {v : ℝ} (hv : 0 < v) {Smax : ℕ} (hS2 : 2 ≤ Smax) :
    Theta v = 1 + 6 * Real.exp (-v) +
      (∑ s ∈ Finset.Icc 3 Smax, ((shellSet s).card : ℝ) * Real.exp (-v * (s : ℝ))) +
      (∑' p : ℤ × ℤ, if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0) := by
  let F : Finset (ℤ × ℤ) := (hexBall Smax).filter (fun p => quadZ p ≤ Smax)
  have hF_iff : ∀ p : ℤ × ℤ, p ∈ F ↔ quadZ p ≤ Smax := fun p => by
    simp only [F, Finset.mem_filter, mem_hexBall_iff]
    exact ⟨And.right, fun h => ⟨le_trans (hexNorm_le_quadZ p) h, h⟩⟩
  have hsum_F := (summable_latL hv).sum_add_tsum_compl (s := F)
  have hcompl : (∑' p : ↑(F : Set (ℤ × ℤ))ᶜ, Real.exp (-v * ‖latL p.1‖ ^ 2)) =
      ∑' p : ℤ × ℤ, if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0 := by
    rw [tsum_subtype (F : Set (ℤ × ℤ))ᶜ (fun p : ℤ × ℤ => Real.exp (-v * ‖latL p‖ ^ 2))]
    congr 1; ext p
    simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, hF_iff, not_le]
  have hF_eq : ∑ p ∈ F, Real.exp (-v * ‖latL p‖ ^ 2) =
      1 + 6 * Real.exp (-v) +
      ∑ s ∈ Finset.Icc 3 Smax, ((shellSet s).card : ℝ) * Real.exp (-v * (s : ℝ)) := by
    have hsplit : ∑ p ∈ F, Real.exp (-v * ‖latL p‖ ^ 2) =
        ∑ s ∈ Finset.range (Smax + 1), ∑ p ∈ F.filter (fun p => quadZ p = s), Real.exp (-v * ‖latL p‖ ^ 2) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext p; simp [hF_iff]
      · intro s1 _ s2 _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hterm : ∀ s ∈ Finset.range (Smax + 1),
        ∑ p ∈ F.filter (fun p => quadZ p = s), Real.exp (-v * ‖latL p‖ ^ 2) =
        ((shellSet s).card : ℝ) * Real.exp (-v * (s : ℝ)) := fun s hs => by
      have hsle : s ≤ Smax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hf_eq : F.filter (fun p => quadZ p = s) = shellSet s := by
        ext p; simp only [Finset.mem_filter, hF_iff, mem_shellSet_iff]
        exact ⟨And.right, fun h => ⟨h ▸ hsle, h⟩⟩
      rw [hf_eq]
      calc ∑ p ∈ shellSet s, Real.exp (-v * ‖latL p‖ ^ 2)
          = ∑ p ∈ shellSet s, Real.exp (-v * (s : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [latL_norm_sq_eq_quadZ, mem_shellSet_iff.mp hp]
        _ = ((shellSet s).card : ℝ) * Real.exp (-v * (s : ℝ)) := by simp
    rw [hsplit, Finset.sum_congr rfl hterm]
    have hpart : Finset.range (Smax + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 Smax := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 Smax) := by
      refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hs0 : shellSet 0 = {(0, 0)} := by ext p; simp [mem_shellSet_iff, quadZ_zero_iff]
    have hs1 : shellSet 1 = U6 := by ext p; simp [mem_shellSet_iff, quadZ_eq_one_iff]
    have hs2 : shellSet 2 = ∅ := by ext p; simp [mem_shellSet_iff, quadZ_ne_two]
    have hU6 : U6.card = 6 := by decide
    simp [hs0, hs1, hs2, hU6]
  dsimp only [Theta]
  rw [← hsum_F, hF_eq, hcompl]

lemma theta_tail_le {n Smax : ℕ} {v : ℝ} (hv : 1 ≤ v) (hS : 100 ≤ Smax)
    (hn_tail : (n : ℝ) * (2500 * Real.exp (-(Smax : ℝ) / 2)) ≤ 1) :
    (n : ℝ) * (∑' p : ℤ × ℤ, if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0) ≤
      Real.exp (-v) := by
  have hv_pos : 0 < v := by linarith only [hv]
  have hsum_tail : (∑' p : ℤ × ℤ, if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0) ≤
      Real.exp (-v) * (2500 * Real.exp (-(Smax : ℝ) / 2)) := by
    have h1d : (∑' a : ℤ, Real.exp (-(a : ℝ) ^ 2 / 4)) ≤ 10 := by
      have hgeom_eq : ∀ k : ℕ, Real.exp (-(k : ℝ) / 4) = Real.exp (-(1 / 4 : ℝ)) ^ k := fun k => by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hsub : Summable (fun k : ℕ => Real.exp (-(k : ℝ) / 4)) := by
        simp_rw [hgeom_eq]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      have hgeom : (∑' k : ℕ, Real.exp (-(k : ℝ) / 4)) = (1 - Real.exp (-(1 / 4 : ℝ)))⁻¹ := by
        simp_rw [hgeom_eq]
        exact tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      have he_le : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
        have h := Real.add_one_le_exp (1 / 4 : ℝ)
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith only [h]
      have hnat_sq_le : ∀ k : ℕ, Real.exp (-(k : ℝ) ^ 2 / 4) ≤ Real.exp (-(k : ℝ) / 4) := fun k => by
        apply Real.exp_le_exp.mpr
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only : k ≤ k ^ 2)
        linarith only [hk]
      have hnat_sum : Summable (fun k : ℕ => Real.exp (-(k : ℝ) ^ 2 / 4)) :=
        hsub.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hnat_sq_le
      have hnat_le : (∑' k : ℕ, Real.exp (-(k : ℝ) ^ 2 / 4)) ≤ 5 :=
        (hnat_sum.tsum_le_tsum hnat_sq_le hsub).trans (by
          rw [hgeom, inv_le_iff_one_le_mul₀ (by linarith only [he_le])]; linarith only [he_le])
      have hneg_sum : Summable (fun k : ℕ => Real.exp (-(((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2) / 4)) := by
        refine hnat_sum.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.mpr ?_
        push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) k]
      have hsplit_z : (∑' a : ℤ, Real.exp (-(a : ℝ) ^ 2 / 4)) =
          (∑' k : ℕ, Real.exp (-(k : ℝ) ^ 2 / 4)) +
          ∑' k : ℕ, Real.exp (-(((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2) / 4) := by
        have h := tsum_of_nat_of_neg_add_one (f := fun a : ℤ => Real.exp (-(a : ℝ) ^ 2 / 4))
          hnat_sum (by simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast] using hneg_sum)
        rw [h]; congr 1
      rw [hsplit_z]
      have hneg_le : (∑' k : ℕ, Real.exp (-(((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2) / 4)) ≤
          ∑' k : ℕ, Real.exp (-(k : ℝ) ^ 2 / 4) :=
        hneg_sum.tsum_le_tsum (fun k => Real.exp_le_exp.mpr (by
          push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) k])) hnat_sum
      linarith only [hnat_le, hneg_le]
    have hsum_z : Summable (fun a : ℤ => Real.exp (-(a : ℝ) ^ 2 / 4)) := by
      have h := summable_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 1 / 4)
      convert h using 1; ext a; congr 1; ring
    have h2d : (∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4)) ≤ 100 := by
      have hnorm : Summable (fun a : ℤ => ‖Real.exp (-(a : ℝ) ^ 2 / 4)‖) := by
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hsum_z
      have heq : (∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4)) =
          (∑' a : ℤ, Real.exp (-(a : ℝ) ^ 2 / 4)) * (∑' b : ℤ, Real.exp (-(b : ℝ) ^ 2 / 4)) := by
        have hmul := (tsum_mul_tsum_of_summable_norm hnorm hnorm).symm
        convert hmul using 1
        congr 1; ext p
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have hz_nn : (0 : ℝ) ≤ ∑' a : ℤ, Real.exp (-(a : ℝ) ^ 2 / 4) :=
        tsum_nonneg (g := fun a : ℤ => Real.exp (-(a : ℝ) ^ 2 / 4)) fun _ => (Real.exp_pos _).le
      nlinarith only [h1d, hz_nn]
    have hpw : ∀ p : ℤ × ℤ, (if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0) ≤
        Real.exp (-v) * (Real.exp 1 * Real.exp (-(Smax : ℝ) / 2)) *
          Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4) := fun p => by
      by_cases hp : Smax < quadZ p
      · rw [ite_eq_left hp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hq_gt : (Smax : ℝ) ≤ ‖latL p‖ ^ 2 := by
          rw [latL_norm_sq_eq_quadZ]; exact_mod_cast hp.le
        have hq_ge1 : (1 : ℝ) ≤ ‖latL p‖ ^ 2 := by
          have : (100 : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast hS
          linarith only [hq_gt, this]
        have hq_half : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2 ≤ ‖latL p‖ ^ 2 := by
          rw [latL_norm_sq]; exact quad_pos_ge_half_sum (p.1 : ℝ) (p.2 : ℝ)
        nlinarith only [hv, hq_gt, hq_ge1, hq_half]
      · rw [ite_eq_right hp]; positivity
    have hsum_2d : Summable (fun p : ℤ × ℤ => Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4)) := by
      have h := summable_exp_neg_mul_pair (by norm_num : (0 : ℝ) < 1 / 4)
      convert h using 1; ext p; congr 1; ring
    have hsum_lhs : Summable (fun p : ℤ × ℤ => if Smax < quadZ p then Real.exp (-v * ‖latL p‖ ^ 2) else 0) :=
      (summable_latL hv_pos).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
    calc _ ≤ ∑' p : ℤ × ℤ, Real.exp (-v) * (Real.exp 1 * Real.exp (-(Smax : ℝ) / 2)) *
              Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4) :=
            hsum_lhs.tsum_le_tsum hpw (hsum_2d.mul_left _)
      _ = Real.exp (-v) * (Real.exp 1 * Real.exp (-(Smax : ℝ) / 2)) *
            ∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4) := tsum_mul_left
      _ ≤ Real.exp (-v) * (2500 * Real.exp (-(Smax : ℝ) / 2)) := by
          have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have h1 : Real.exp (-v) * (Real.exp 1 * Real.exp (-(Smax : ℝ) / 2)) *
              ∑' p : ℤ × ℤ, Real.exp (-((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 4) ≤
              Real.exp (-v) * (3 * Real.exp (-(Smax : ℝ) / 2)) * 100 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le) (Real.exp_pos _).le)
              h2d (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
          have h2 : Real.exp (-v) * (3 * Real.exp (-(Smax : ℝ) / 2)) * 100 ≤
              Real.exp (-v) * (2500 * Real.exp (-(Smax : ℝ) / 2)) := by
            have hp : 0 ≤ Real.exp (-v) * Real.exp (-(Smax : ℝ) / 2) := by positivity
            linarith only [hp]
          exact h1.trans h2
  have := mul_le_mul_of_nonneg_left hsum_tail (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [this, hn_tail, Real.exp_pos (-v)]

/-! ### Exact quadratic distortion & cyclic 3-orientation identity -/

def quadC {n : ℕ} (x : Fin n → X) (i j k : Fin n) (w : ℤ × ℤ) : ℝ :=
  (w.1 : ℝ) ^ 2 * (edgeLen x i j ^ 2 - 1) +
    (w.1 : ℝ) * (w.2 : ℝ) * (edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2 - 1) +
    (w.2 : ℝ) ^ 2 * (edgeLen x i k ^ 2 - 1)

lemma quadC_neg {n : ℕ} (x : Fin n → X) (i j k : Fin n) (w : ℤ × ℤ) :
    quadC x i j k (-w) = quadC x i j k w := by
  unfold quadC; simp

lemma quadC_eq_dot_sub {n : ℕ} (x : Fin n → X) (i j k : Fin n) (w : ℤ × ℤ) :
    let v : X := ((w.1 : ℝ) * H n) • (x j - x i) + ((w.2 : ℝ) * H n) • (x k - x i)
    v ⬝ᵥ v = (quadZ w : ℝ) + quadC x i j k w := by
  intro v
  set u := x j - x i; set z := x k - x i
  have h12 : edgeLen x i j ^ 2 = H n ^ 2 * (u ⬝ᵥ u) := by
    rw [edgeLen, mul_pow, chord_sq, show x i - x j = -u by simp [u], neg_dotProduct, dotProduct_neg, neg_neg]
  have h13 : edgeLen x i k ^ 2 = H n ^ 2 * (z ⬝ᵥ z) := by
    rw [edgeLen, mul_pow, chord_sq, show x i - x k = -z by simp [z], neg_dotProduct, dotProduct_neg, neg_neg]
  have h23 : edgeLen x j k ^ 2 = H n ^ 2 * ((u - z) ⬝ᵥ (u - z)) := by
    rw [edgeLen, mul_pow, chord_sq, show x j - x k = u - z by dsimp [u, z]; abel]
  have hdiff : (u - z) ⬝ᵥ (u - z) = u ⬝ᵥ u - 2 * (u ⬝ᵥ z) + z ⬝ᵥ z := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm z u]; ring
  have hv : v ⬝ᵥ v = (w.1 : ℝ) ^ 2 * (H n ^ 2 * (u ⬝ᵥ u)) +
      2 * (w.1 : ℝ) * (w.2 : ℝ) * (H n ^ 2 * (u ⬝ᵥ z)) +
      (w.2 : ℝ) ^ 2 * (H n ^ 2 * (z ⬝ᵥ z)) := by
    change (((w.1 : ℝ) * H n) • u + ((w.2 : ℝ) * H n) • z) ⬝ᵥ
      (((w.1 : ℝ) * H n) • u + ((w.2 : ℝ) * H n) • z) = _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm z u]
    ring
  have hq : (quadZ w : ℝ) = (w.1 : ℝ) ^ 2 + (w.1 : ℝ) * (w.2 : ℝ) + (w.2 : ℝ) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) (quadZ_cast w); push_cast at this; linarith only [this]
  rw [hv, hq]; unfold quadC; rw [h12, h13, h23, hdiff]; ring

lemma quadC_cyclic_sum {n : ℕ} (x : Fin n → X) (i j k : Fin n) (w : ℤ × ℤ) :
    quadC x i j k w + quadC x j k i (mulZ (mulZ w)) + quadC x k i j (mulZ (mulZ (mulZ (mulZ w)))) =
      (3 / 2 : ℝ) * (quadZ w : ℝ) * triTrace x i j k := by
  have htr : triTrace x i j k =
      (2 / 3 : ℝ) * ((edgeLen x i j ^ 2 - 1) + (edgeLen x j k ^ 2 - 1) + (edgeLen x k i ^ 2 - 1)) := by
    unfold triTrace; ring
  have hq : (quadZ w : ℝ) = (w.1 : ℝ) ^ 2 + (w.1 : ℝ) * (w.2 : ℝ) + (w.2 : ℝ) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) (quadZ_cast w); push_cast at this; linarith only [this]
  rw [htr, hq]; unfold quadC mulZ
  rw [edgeLen_symm x i k, edgeLen_symm x j i, edgeLen_symm x k j]
  push_cast; ring

lemma quadC_abs_le {n : ℕ} (x : Fin n → X) (i j k : Fin n) (w : ℤ × ℤ) {M : ℝ}
    (h12 : |edgeLen x i j ^ 2 - 1| ≤ M) (h13 : |edgeLen x i k ^ 2 - 1| ≤ M)
    (h23 : |edgeLen x j k ^ 2 - 1| ≤ M) :
    |quadC x i j k w| ≤ 6 * (quadZ w : ℝ) * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) h12
  have hq : (quadZ w : ℝ) = (w.1 : ℝ) ^ 2 + (w.1 : ℝ) * (w.2 : ℝ) + (w.2 : ℝ) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ℝ)) (quadZ_cast w); push_cast at this; linarith only [this]
  have h1' : (w.1 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * (quadZ w : ℝ) := by nlinarith only [hq, sq_nonneg ((w.1 : ℝ) + 2 * (w.2 : ℝ))]
  have h2' : (w.2 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * (quadZ w : ℝ) := by nlinarith only [hq, sq_nonneg (2 * (w.1 : ℝ) + (w.2 : ℝ))]
  have h12' : |(w.1 : ℝ) * (w.2 : ℝ)| ≤ (quadZ w : ℝ) := by
    have : |(w.1 : ℝ) * (w.2 : ℝ)| ≤ ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith only [sq_nonneg ((w.1 : ℝ) - (w.2 : ℝ)), sq_nonneg ((w.1 : ℝ) + (w.2 : ℝ))]
    linarith only [this, hq, quad_pos_ge_half_sum (w.1 : ℝ) (w.2 : ℝ)]
  have hm : |edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2 - 1| ≤ 3 * M := by
    rw [show edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2 - 1 =
      (edgeLen x i j ^ 2 - 1) + (edgeLen x i k ^ 2 - 1) - (edgeLen x j k ^ 2 - 1) by ring]
    exact (abs_sub _ _).trans (by linarith only [abs_add_le (edgeLen x i j ^ 2 - 1) (edgeLen x i k ^ 2 - 1), h12, h13, h23])
  unfold quadC
  have t1' : |(w.1 : ℝ) ^ 2 * (edgeLen x i j ^ 2 - 1)| ≤ (4 / 3 : ℝ) * (quadZ w : ℝ) * M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul h1' h12 (abs_nonneg _) (by positivity)
  have t2 : |(w.1 : ℝ) * (w.2 : ℝ) * (edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2 - 1)| ≤ (quadZ w : ℝ) * (3 * M) := by
    rw [abs_mul]; exact mul_le_mul h12' hm (abs_nonneg _) (by positivity)
  have t3' : |(w.2 : ℝ) ^ 2 * (edgeLen x i k ^ 2 - 1)| ≤ (4 / 3 : ℝ) * (quadZ w : ℝ) * M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul h2' h13 (abs_nonneg _) (by positivity)
  have hqm_nn : 0 ≤ (quadZ w : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
  linarith only [abs_add_le ((w.1 : ℝ) ^ 2 * (edgeLen x i j ^ 2 - 1) +
        (w.1 : ℝ) * (w.2 : ℝ) * (edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2 - 1))
        ((w.2 : ℝ) ^ 2 * (edgeLen x i k ^ 2 - 1)),
      abs_add_le ((w.1 : ℝ) ^ 2 * (edgeLen x i j ^ 2 - 1))
        ((w.1 : ℝ) * (w.2 : ℝ) * (edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2 - 1)),
      t1', t2, t3', hqm_nn]

/-! ### Exact piecewise-linear unit-triangle segment decomposition & LB14 -/

/-- The 3 ordered vertices (positively oriented) of unit lattice triangle `T = (a, b, up)`. -/
def triVerts (t : ℤ × ℤ × Bool) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  if t.2.2 then ((t.1, t.2.1), (t.1 + 1, t.2.1), (t.1, t.2.1 + 1))
  else ((t.1 + 1, t.2.1 + 1), (t.1, t.2.1 + 1), (t.1 + 1, t.2.1))

def inOpenTri (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : Prop :=
  if t.2.2 then (t.1 : ℝ) < m.1 ∧ (t.2.1 : ℝ) < m.2 ∧ m.1 + m.2 < (t.1 + t.2.1 + 1 : ℤ)
  else m.1 < (t.1 + 1 : ℤ) ∧ m.2 < (t.2.1 + 1 : ℤ) ∧ ((t.1 + t.2.1 + 1 : ℤ) : ℝ) < m.1 + m.2

def inClosedTri (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : Prop :=
  if t.2.2 then (t.1 : ℝ) ≤ m.1 ∧ (t.2.1 : ℝ) ≤ m.2 ∧ m.1 + m.2 ≤ (t.1 + t.2.1 + 1 : ℤ)
  else m.1 ≤ (t.1 + 1 : ℤ) ∧ m.2 ≤ (t.2.1 + 1 : ℤ) ∧ ((t.1 + t.2.1 + 1 : ℤ) : ℝ) ≤ m.1 + m.2

/-- Midpoint triangle weight: `1` if strictly inside, `1/2` if on an edge, `0` outside. -/
def midTriWt (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : ℝ :=
  if inOpenTri t m then 1 else if inClosedTri t m then (1 / 2 : ℝ) else 0

lemma midTriWt_nonneg (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : 0 ≤ midTriWt t m := by
  unfold midTriWt; split_ifs <;> norm_num

lemma midTriWt_le_one (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : midTriWt t m ≤ 1 := by
  unfold midTriWt; split_ifs <;> norm_num

/-- Barycentric coordinates of `m ∈ ℝ × ℝ` with respect to `triVerts t`. -/
def triBary (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : ℝ × ℝ :=
  if t.2.2 then (m.1 - (t.1 : ℝ), m.2 - (t.2.1 : ℝ))
  else ((t.1 + 1 : ℤ) - m.1, (t.2.1 + 1 : ℤ) - m.2)

lemma triBary_reconstruct (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) :
    let v := triVerts t; let lam := triBary t m
    (1 - lam.1 - lam.2) * (v.1.1 : ℝ) + lam.1 * (v.2.1.1 : ℝ) + lam.2 * (v.2.2.1 : ℝ) = m.1 ∧
    (1 - lam.1 - lam.2) * (v.1.2 : ℝ) + lam.1 * (v.2.1.2 : ℝ) + lam.2 * (v.2.2.2 : ℝ) = m.2 := by
  rcases t with ⟨a, c, up⟩; cases up <;> simp [triVerts, triBary] <;> constructor <;> ring

lemma triBary_mem_simplex {t : ℤ × ℤ × Bool} {m : ℝ × ℝ} (h : inClosedTri t m) :
    0 ≤ (triBary t m).1 ∧ 0 ≤ (triBary t m).2 ∧ (triBary t m).1 + (triBary t m).2 ≤ 1 := by
  rcases t with ⟨a, c, up⟩; cases up <;> simp [inClosedTri, triBary] at h ⊢ <;>
    exact ⟨by linarith only [h.1], by linarith only [h.2.1], by linarith only [h.2.2]⟩

/-- Action of `mulZ` on a unit lattice triangle `(a, b, up)`. -/
def mulZTri (t : ℤ × ℤ × Bool) : ℤ × ℤ × Bool :=
  if t.2.2 then (-t.2.1 - 1, t.1 + t.2.1, false)
  else (-t.2.1 - 1, t.1 + t.2.1 + 1, true)

/-- Action of `mulZ` on `ℝ × ℝ` in lattice coordinates. -/
def mulZR (m : ℝ × ℝ) : ℝ × ℝ := (-m.2, m.1 + m.2)

lemma mulZTri_verts (t : ℤ × ℤ × Bool) :
    let v := triVerts t; let w := triVerts (mulZTri t)
    w.1 = mulZ v.2.1 ∧ w.2.1 = mulZ v.2.2 ∧ w.2.2 = mulZ v.1 := by
  rcases t with ⟨a, c, up⟩; cases up <;>
    (simp [triVerts, mulZTri, mulZ]; exact ⟨by omega, by omega, by omega⟩)

lemma quadC_cycle_mulZ {n : ℕ} (x : Fin n → X) (i j k : Fin n) (w : ℤ × ℤ) :
    quadC x j k i (mulZ w) = quadC x i j k w := by
  unfold quadC mulZ
  rw [edgeLen_symm x j i, edgeLen_symm x k i]
  push_cast; ring

def triQuadC {n : ℕ} (x : Fin n → X) (φ : ℤ × ℤ → Fin n) (t : ℤ × ℤ × Bool) (w : ℤ × ℤ) : ℝ :=
  quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w

lemma triQuadC_mulZ {n : ℕ} (x : Fin n → X) (φ1 φ2 : ℤ × ℤ → Fin n)
    (t : ℤ × ℤ × Bool) (w : ℤ × ℤ)
    (h1 : φ2 (mulZ (triVerts t).1) = φ1 (triVerts t).1)
    (h2 : φ2 (mulZ (triVerts t).2.1) = φ1 (triVerts t).2.1)
    (h3 : φ2 (mulZ (triVerts t).2.2) = φ1 (triVerts t).2.2) :
    triQuadC x φ2 (mulZTri t) (mulZ w) = triQuadC x φ1 t w := by
  have hv := mulZTri_verts t
  unfold triQuadC
  rw [hv.1, hv.2.1, hv.2.2, h1, h2, h3]
  exact quadC_cycle_mulZ x _ _ _ w

lemma mulZTri_inOpen (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) :
    inOpenTri (mulZTri t) (mulZR m) ↔ inOpenTri t m := by
  rcases t with ⟨a, c, up⟩; cases up <;>
    (simp only [inOpenTri, mulZTri, mulZR, Bool.false_eq_true, ite_true, ite_false]; push_cast
     constructor <;> intro ⟨h1, h2, h3⟩ <;>
       exact ⟨by linarith only [h1, h2, h3], by linarith only [h1, h2, h3], by linarith only [h1, h2, h3]⟩)

lemma mulZTri_inClosed (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) :
    inClosedTri (mulZTri t) (mulZR m) ↔ inClosedTri t m := by
  rcases t with ⟨a, c, up⟩; cases up <;>
    (simp only [inClosedTri, mulZTri, mulZR, Bool.false_eq_true, ite_true, ite_false]; push_cast
     constructor <;> intro ⟨h1, h2, h3⟩ <;>
       exact ⟨by linarith only [h1, h2, h3], by linarith only [h1, h2, h3], by linarith only [h1, h2, h3]⟩)

lemma midTriWt_mulZ (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) :
    midTriWt (mulZTri t) (mulZR m) = midTriWt t m := by
  simp only [midTriWt, mulZTri_inOpen, mulZTri_inClosed]

/-- Translation of a unit lattice triangle by `p : ℤ × ℤ`. -/
def shiftTri (p : ℤ × ℤ) (t : ℤ × ℤ × Bool) : ℤ × ℤ × Bool := (t.1 + p.1, t.2.1 + p.2, t.2.2)

lemma shiftTri_verts (p : ℤ × ℤ) (t : ℤ × ℤ × Bool) :
    let v := triVerts t; let w := triVerts (shiftTri p t)
    w.1 = v.1 + p ∧ w.2.1 = v.2.1 + p ∧ w.2.2 = v.2.2 + p := by
  rcases t with ⟨a, c, up⟩; cases up
  · simp only [triVerts, shiftTri, Bool.false_eq_true, ite_false]
    exact ⟨Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega),
           Prod.ext rfl (by simp only [Prod.snd_add]; omega),
           Prod.ext (by simp only [Prod.fst_add]; omega) rfl⟩
  · simp only [triVerts, shiftTri, ite_true]
    exact ⟨Prod.ext rfl rfl,
           Prod.ext (by simp only [Prod.fst_add]; omega) rfl,
           Prod.ext rfl (by simp only [Prod.snd_add]; omega)⟩

lemma midTriWt_shift (p : ℤ × ℤ) (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) :
    midTriWt (shiftTri p t) (m.1 + p.1, m.2 + p.2) = midTriWt t m := by
  rcases t with ⟨a, c, up⟩
  have ho : inOpenTri (shiftTri p (a, c, up)) (m.1 + p.1, m.2 + p.2) ↔ inOpenTri (a, c, up) m := by
    cases up <;>
      (simp only [inOpenTri, shiftTri, Bool.false_eq_true, ite_true, ite_false]; push_cast
       constructor <;> intro ⟨h1, h2, h3⟩ <;>
         exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩)
  have hc : inClosedTri (shiftTri p (a, c, up)) (m.1 + p.1, m.2 + p.2) ↔ inClosedTri (a, c, up) m := by
    cases up <;>
      (simp only [inClosedTri, shiftTri, Bool.false_eq_true, ite_true, ite_false]; push_cast
       constructor <;> intro ⟨h1, h2, h3⟩ <;>
         exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩)
  simp only [midTriWt, ho, hc]

/-- Finite candidate box of unit triangles containing a point `m`. -/
def triBox (M : ℕ) : Finset (ℤ × ℤ × Bool) :=
  (Finset.Icc (-(M : ℤ) - 2) ((M : ℤ) + 2) ×ˢ
    (Finset.Icc (-(M : ℤ) - 2) ((M : ℤ) + 2) ×ˢ ({true, false} : Finset Bool)))

/-- Active triangles containing a point `m` (includes corner triangles for grid vertices). -/
def midActive (m : ℝ × ℝ) : Finset (ℤ × ℤ × Bool) :=
  let a := ⌊m.1⌋; let c := ⌊m.2⌋
  {(a, c, true), (a, c, false), (a - 1, c, false), (a, c - 1, false),
   (a - 1, c, true), (a, c - 1, true), (a - 1, c - 1, false)}

lemma inClosedTri_mem_midActive {t : ℤ × ℤ × Bool} {m : ℝ × ℝ} (h : inClosedTri t m) :
    t ∈ midActive m := by
  rcases t with ⟨a, c, up⟩
  have hfl1 : (⌊m.1⌋ : ℝ) ≤ m.1 ∧ m.1 < (⌊m.1⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hfl2 : (⌊m.2⌋ : ℝ) ≤ m.2 ∧ m.2 < (⌊m.2⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  cases up
  · simp only [inClosedTri, Bool.false_eq_true, ite_false] at h; push_cast at h
    have ha1 : ⌊m.1⌋ - 1 ≤ a := by
      have : ((⌊m.1⌋ - 1 : ℤ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith only [h.1, hfl1.1]
      exact Int.cast_le.mp this
    have ha2 : a < ⌊m.1⌋ + 1 := by
      have : (a : ℝ) < ((⌊m.1⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith only [h.2.1, h.2.2, hfl1.2, hfl2.1]
      exact Int.cast_lt.mp this
    have hc1 : ⌊m.2⌋ - 1 ≤ c := by
      have : ((⌊m.2⌋ - 1 : ℤ) : ℝ) ≤ (c : ℝ) := by push_cast; linarith only [h.2.1, hfl2.1]
      exact Int.cast_le.mp this
    have hc2 : c < ⌊m.2⌋ + 1 := by
      have : (c : ℝ) < ((⌊m.2⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith only [h.1, h.2.2, hfl1.1, hfl2.2]
      exact Int.cast_lt.mp this
    have hcases : (a = ⌊m.1⌋ ∧ c = ⌊m.2⌋) ∨ (a = ⌊m.1⌋ - 1 ∧ c = ⌊m.2⌋) ∨
        (a = ⌊m.1⌋ ∧ c = ⌊m.2⌋ - 1) ∨ (a = ⌊m.1⌋ - 1 ∧ c = ⌊m.2⌋ - 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [midActive]
  · simp only [inClosedTri, ite_true] at h; push_cast at h
    have ha1 : ⌊m.1⌋ - 1 ≤ a := by
      have : ((⌊m.1⌋ - 1 : ℤ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith only [h.2.1, h.2.2, hfl1.1]
      exact Int.cast_le.mp this
    have ha2 : a < ⌊m.1⌋ + 1 := by
      have : (a : ℝ) < ((⌊m.1⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith only [h.1, hfl1.2]
      exact Int.cast_lt.mp this
    have hc1 : ⌊m.2⌋ - 1 ≤ c := by
      have : ((⌊m.2⌋ - 1 : ℤ) : ℝ) ≤ (c : ℝ) := by push_cast; linarith only [h.1, h.2.2, hfl2.1]
      exact Int.cast_le.mp this
    have hc2 : c < ⌊m.2⌋ + 1 := by
      have : (c : ℝ) < ((⌊m.2⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith only [h.2.1, hfl2.2]
      exact Int.cast_lt.mp this
    have hnot_both : ¬ (a = ⌊m.1⌋ - 1 ∧ c = ⌊m.2⌋ - 1) := by
      rintro ⟨rfl, rfl⟩; push_cast at h; linarith only [h.2.2, hfl1.1, hfl2.1]
    have hcases : (a = ⌊m.1⌋ ∧ c = ⌊m.2⌋) ∨ (a = ⌊m.1⌋ - 1 ∧ c = ⌊m.2⌋) ∨
        (a = ⌊m.1⌋ ∧ c = ⌊m.2⌋ - 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [midActive]

lemma midTriWt_sum_eq_one {m : ℝ × ℝ}
    (hnot2 : ¬ (∃ i : ℤ, m.1 = i) ∧ ¬ (∃ j : ℤ, m.2 = j) ∨
             (∃ i : ℤ, m.1 = i) ∧ ¬ (∃ j : ℤ, m.2 = j) ∨
             ¬ (∃ i : ℤ, m.1 = i) ∧ (∃ j : ℤ, m.2 = j))
    (hnot_all : ¬ ((∃ i : ℤ, m.1 = i) ∧ (∃ j : ℤ, m.2 = j)) ∧
                ¬ ((∃ i : ℤ, m.1 = i) ∧ (∃ k : ℤ, m.1 + m.2 = k)) ∧
                ¬ ((∃ j : ℤ, m.2 = j) ∧ (∃ k : ℤ, m.1 + m.2 = k)))
    (S : Finset (ℤ × ℤ × Bool)) (hS : ∀ t, 0 < midTriWt t m → t ∈ S) :
    ∑ t ∈ S, midTriWt t m = 1 := by
  have _ := hnot2
  have hsub : ∑ t ∈ S, midTriWt t m = ∑ t ∈ midActive m, midTriWt t m := by
    have h1 : ∑ t ∈ S, midTriWt t m = ∑ t ∈ S ∪ midActive m, midTriWt t m :=
      Finset.sum_subset Finset.subset_union_left fun t _ hnt => by
        by_contra hnz
        exact hnt (hS t (lt_of_le_of_ne (midTriWt_nonneg t m) (Ne.symm hnz)))
    have h2 : ∑ t ∈ midActive m, midTriWt t m = ∑ t ∈ S ∪ midActive m, midTriWt t m :=
      Finset.sum_subset Finset.subset_union_right fun t _ hnt => by
        have hnc : ¬ inClosedTri t m := fun hc => hnt (inClosedTri_mem_midActive hc)
        have hno : ¬ inOpenTri t m := fun ho => hnc (by
          rcases t with ⟨a, c, up⟩; cases up <;> simp [inOpenTri, inClosedTri] at ho ⊢ <;>
            exact ⟨ho.1.le, ho.2.1.le, ho.2.2.le⟩)
        simp [midTriWt, hno, hnc]
    exact h1.trans h2.symm
  rw [hsub]
  set a := ⌊m.1⌋; set c := ⌊m.2⌋
  have hfl1 : (a : ℝ) ≤ m.1 ∧ m.1 < (a : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hfl2 : (c : ℝ) ≤ m.2 ∧ m.2 < (c : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hcard7 : ∀ (f : ℤ × ℤ × Bool → ℝ),
      ∑ t ∈ ({(a, c, true), (a, c, false), (a - 1, c, false), (a, c - 1, false),
              (a - 1, c, true), (a, c - 1, true), (a - 1, c - 1, false)} : Finset (ℤ × ℤ × Bool)), f t =
      f (a, c, true) + f (a, c, false) + f (a - 1, c, false) + f (a, c - 1, false) +
      f (a - 1, c, true) + f (a, c - 1, true) + f (a - 1, c - 1, false) := fun f => by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have h7_zero : ¬ (m.1 = a ∧ m.2 = c) → midTriWt (a - 1, c - 1, false) m = 0 := fun hne => by
    simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false]; push_cast
    have hnc : ¬ (m.1 ≤ (a : ℝ) - 1 + 1 ∧ m.2 ≤ (c : ℝ) - 1 + 1 ∧ (a : ℝ) - 1 + ((c : ℝ) - 1) + 1 ≤ m.1 + m.2) :=
      fun hc => hne ⟨le_antisymm (by linarith only [hc.1]) hfl1.1, le_antisymm (by linarith only [hc.2.1]) hfl2.1⟩
    rw [ite_eq_right (fun ho => hnc ⟨ho.1.le, ho.2.1.le, ho.2.2.le⟩), ite_eq_right hnc]
  rw [midActive, hcard7]
  by_cases hi : m.1 = a
  · have hnj : m.2 ≠ c := fun hj => hnot_all.1 ⟨⟨a, hi⟩, ⟨c, hj⟩⟩
    have hlt2 : (c : ℝ) < m.2 := lt_of_le_of_ne hfl2.1 hnj.symm
    have h7 : midTriWt (a - 1, c - 1, false) m = 0 := h7_zero (fun ⟨_, h⟩ => hnj h)
    have h1 : midTriWt (a, c, true) m = 1 / 2 := by
      simp only [midTriWt, inOpenTri, inClosedTri, ite_true, hi]; push_cast
      rw [ite_eq_right (by intro h; linarith only [h.1]),
        ite_eq_left ⟨le_rfl, hlt2.le, by linarith only [hfl2.2]⟩]
    have h2 : midTriWt (a, c, false) m = 0 := by
      simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false, hi]; push_cast
      rw [ite_eq_right (by intro h; linarith only [h.2.2, hfl2.2]),
        ite_eq_right (by intro h; linarith only [h.2.2, hfl2.2])]
    have h3 : midTriWt (a - 1, c, false) m = 1 / 2 := by
      simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false, hi]; push_cast
      rw [ite_eq_right (by intro h; linarith only [h.1]),
        ite_eq_left ⟨by linarith only, hfl2.2.le, by linarith only [hlt2]⟩]
    have h4 : midTriWt (a, c - 1, false) m = 0 := by
      simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false, hi]; push_cast
      rw [ite_eq_right (by intro h; linarith only [h.2.1, hlt2]),
        ite_eq_right (by intro h; linarith only [h.2.1, hlt2])]
    have h5 : midTriWt (a - 1, c, true) m = 0 := by
      simp only [midTriWt, inOpenTri, inClosedTri, ite_true, hi]; push_cast
      rw [ite_eq_right (by intro h; linarith only [h.2.2, hlt2]),
        ite_eq_right (by intro h; linarith only [h.2.2, hlt2])]
    have h6 : midTriWt (a, c - 1, true) m = 0 := by
      simp only [midTriWt, inOpenTri, inClosedTri, ite_true, hi]; push_cast
      rw [ite_eq_right (by intro h; linarith only [h.2.2, hlt2]),
        ite_eq_right (by intro h; linarith only [h.2.2, hlt2])]
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  · have hlt1 : (a : ℝ) < m.1 := lt_of_le_of_ne hfl1.1 (Ne.symm hi)
    have h7 : midTriWt (a - 1, c - 1, false) m = 0 := h7_zero (fun ⟨h, _⟩ => hi h)
    by_cases hj : m.2 = c
    · have h1 : midTriWt (a, c, true) m = 1 / 2 := by
        simp only [midTriWt, inOpenTri, inClosedTri, ite_true, hj]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.1]),
          ite_eq_left ⟨hlt1.le, le_rfl, by linarith only [hfl1.2]⟩]
      have h2 : midTriWt (a, c, false) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false, hj]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.2, hfl1.2]),
          ite_eq_right (by intro h; linarith only [h.2.2, hfl1.2])]
      have h3 : midTriWt (a - 1, c, false) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false, hj]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.1, hlt1]),
          ite_eq_right (by intro h; linarith only [h.1, hlt1])]
      have h4 : midTriWt (a, c - 1, false) m = 1 / 2 := by
        simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false, hj]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.1]),
          ite_eq_left ⟨hfl1.2.le, by linarith only, by linarith only [hlt1]⟩]
      have h5 : midTriWt (a - 1, c, true) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, ite_true, hj]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.2, hlt1]),
          ite_eq_right (by intro h; linarith only [h.2.2, hlt1])]
      have h6 : midTriWt (a, c - 1, true) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, ite_true, hj]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.2, hlt1]),
          ite_eq_right (by intro h; linarith only [h.2.2, hlt1])]
      linarith only [h1, h2, h3, h4, h5, h6, h7]
    · have hlt2 : (c : ℝ) < m.2 := lt_of_le_of_ne hfl2.1 (Ne.symm hj)
      have h3 : midTriWt (a - 1, c, false) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.1, hlt1]),
          ite_eq_right (by intro h; linarith only [h.1, hlt1])]
      have h4 : midTriWt (a, c - 1, false) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.1, hlt2]),
          ite_eq_right (by intro h; linarith only [h.2.1, hlt2])]
      have h5 : midTriWt (a - 1, c, true) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, ite_true]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.2, hlt1, hlt2]),
          ite_eq_right (by intro h; linarith only [h.2.2, hlt1, hlt2])]
      have h6 : midTriWt (a, c - 1, true) m = 0 := by
        simp only [midTriWt, inOpenTri, inClosedTri, ite_true]; push_cast
        rw [ite_eq_right (by intro h; linarith only [h.2.2, hlt1, hlt2]),
          ite_eq_right (by intro h; linarith only [h.2.2, hlt1, hlt2])]
      rcases lt_trichotomy (m.1 + m.2) ((a : ℝ) + (c : ℝ) + 1) with hl | he | hg
      · have h1 : midTriWt (a, c, true) m = 1 := by
          simp only [midTriWt, inOpenTri, ite_true]; push_cast; rw [ite_eq_left ⟨hlt1, hlt2, hl⟩]
        have h2 : midTriWt (a, c, false) m = 0 := by
          simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false]; push_cast
          rw [ite_eq_right (by intro h; linarith only [h.2.2, hl]), ite_eq_right (by intro h; linarith only [h.2.2, hl])]
        linarith only [h1, h2, h3, h4, h5, h6, h7]
      · have h1 : midTriWt (a, c, true) m = 1 / 2 := by
          simp only [midTriWt, inOpenTri, inClosedTri, ite_true]; push_cast
          rw [ite_eq_right (by intro h; linarith only [h.2.2, he]), ite_eq_left ⟨hlt1.le, hlt2.le, he.le⟩]
        have h2 : midTriWt (a, c, false) m = 1 / 2 := by
          simp only [midTriWt, inOpenTri, inClosedTri, Bool.false_eq_true, ite_false]; push_cast
          rw [ite_eq_right (by intro h; linarith only [h.2.2, he]), ite_eq_left ⟨hfl1.2.le, hfl2.2.le, he.symm.le⟩]
        linarith only [h1, h2, h3, h4, h5, h6, h7]
      · have h1 : midTriWt (a, c, true) m = 0 := by
          simp only [midTriWt, inOpenTri, inClosedTri, ite_true]; push_cast
          rw [ite_eq_right (by intro h; linarith only [h.2.2, hg]), ite_eq_right (by intro h; linarith only [h.2.2, hg])]
        have h2 : midTriWt (a, c, false) m = 1 := by
          simp only [midTriWt, inOpenTri, Bool.false_eq_true, ite_false]; push_cast
          rw [ite_eq_left ⟨hfl1.2, hfl2.2, hg⟩]
        linarith only [h1, h2, h3, h4, h5, h6, h7]

/-- Finite rational grid-line crossings of the segment `t ↦ t * w` in `[0, 1]`. -/
def brkSet (w : ℤ × ℤ) : Finset ℝ :=
  ({0, 1} : Finset ℝ) ∪
  (if w.1 ≠ 0 then (Finset.Icc (-w.1.natAbs : ℤ) w.1.natAbs).image (fun k : ℤ => (k : ℝ) / (w.1 : ℝ)) else ∅) ∪
  (if w.2 ≠ 0 then (Finset.Icc (-w.2.natAbs : ℤ) w.2.natAbs).image (fun k : ℤ => (k : ℝ) / (w.2 : ℝ)) else ∅) ∪
  (if w.1 + w.2 ≠ 0 then (Finset.Icc (-(w.1 + w.2).natAbs : ℤ) (w.1 + w.2).natAbs).image (fun k : ℤ => (k : ℝ) / ((w.1 + w.2 : ℤ) : ℝ)) else ∅) |>.filter
    (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)

lemma mem_brkSet_zero (w : ℤ × ℤ) : (0 : ℝ) ∈ brkSet w := by simp [brkSet]
lemma mem_brkSet_one (w : ℤ × ℤ) : (1 : ℝ) ∈ brkSet w := by simp [brkSet]

lemma brkSet_mem_Icc {w : ℤ × ℤ} {t : ℝ} (ht : t ∈ brkSet w) : 0 ≤ t ∧ t ≤ 1 :=
  (Finset.mem_filter.mp ht).2

lemma brkSet_contains_int {w : ℤ × ℤ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (w.1 ≠ 0 → (∃ k : ℤ, t * (w.1 : ℝ) = k) → t ∈ brkSet w) ∧
    (w.2 ≠ 0 → (∃ k : ℤ, t * (w.2 : ℝ) = k) → t ∈ brkSet w) ∧
    (w.1 + w.2 ≠ 0 → (∃ k : ℤ, t * ((w.1 + w.2 : ℤ) : ℝ) = k) → t ∈ brkSet w) := by
  have hmem : ∀ (a : ℤ) (ha : a ≠ 0) (k : ℤ), t * (a : ℝ) = k →
      t ∈ (Finset.Icc (-a.natAbs : ℤ) a.natAbs).image (fun j : ℤ => (j : ℝ) / (a : ℝ)) := fun a ha k hk => by
    have har : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hkab : |(k : ℝ)| ≤ (a.natAbs : ℝ) := by
      have h1 : |(k : ℝ)| = t * |(a : ℝ)| := by rw [← hk, abs_mul, abs_of_nonneg ht0]
      have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      nlinarith only [h1, h2, ht1, abs_nonneg (a : ℝ)]
    have hki : -(a.natAbs : ℤ) ≤ k ∧ k ≤ (a.natAbs : ℤ) := by
      have h1 := abs_le.mp hkab
      constructor
      · have h : ((-(a.natAbs : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]; exact h1.1
        exact Int.cast_le.mp h
      · have h : (k : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := by rw [Int.cast_natCast]; exact h1.2
        exact Int.cast_le.mp h
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr hki, ?_⟩
    rw [div_eq_iff har]; exact hk.symm
  refine ⟨fun h1 ⟨k, hk⟩ => ?_, fun h2 ⟨k, hk⟩ => ?_, fun h3 ⟨k, hk⟩ => ?_⟩
  · simp only [brkSet, Finset.mem_filter, Finset.mem_union, ite_eq_left h1]
    exact ⟨Or.inl (Or.inl (Or.inr (hmem w.1 h1 k hk))), ht0, ht1⟩
  · simp only [brkSet, Finset.mem_filter, Finset.mem_union, ite_eq_left h2]
    exact ⟨Or.inl (Or.inr (hmem w.2 h2 k hk)), ht0, ht1⟩
  · simp only [brkSet, Finset.mem_filter, Finset.mem_union, ite_eq_left h3]
    exact ⟨Or.inr (hmem (w.1 + w.2) h3 k hk), ht0, ht1⟩

lemma brkSet_mulZ (w : ℤ × ℤ) : brkSet (mulZ w) = brkSet w := by
  ext t
  have hneg : ∀ (a : ℤ),
      (if -a ≠ 0 then (Finset.Icc (-((-a).natAbs : ℤ)) (-a).natAbs).image (fun k : ℤ => (k : ℝ) / ((-a : ℤ) : ℝ)) else ∅) =
      (if a ≠ 0 then (Finset.Icc (-(a.natAbs : ℤ)) a.natAbs).image (fun k : ℤ => (k : ℝ) / (a : ℝ)) else ∅) := fun a => by
    by_cases ha : a = 0
    · subst ha; simp
    · simp only [neg_ne_zero.mpr ha, ha, ne_eq, not_false_eq_true, ite_true, Int.natAbs_neg]
      ext r; simp only [Finset.mem_image, Finset.mem_Icc, Int.cast_neg]
      constructor <;> rintro ⟨k, hk, rfl⟩
      · exact ⟨-k, ⟨by omega, by omega⟩, by push_cast; ring⟩
      · exact ⟨-k, ⟨by omega, by omega⟩, by push_cast; ring⟩
  have hsum : (mulZ w).1 = -w.2 ∧ (mulZ w).2 = w.1 + w.2 := by
    unfold mulZ; exact ⟨rfl, rfl⟩
  simp only [brkSet, Finset.mem_filter, Finset.mem_union, hsum.1, hsum.2,
    show -w.2 + (w.1 + w.2) = w.1 by ring, hneg]
  tauto

lemma brkSet_neg (w : ℤ × ℤ) : brkSet (-w) = brkSet w := by
  have h : -w = mulZ (mulZ (mulZ w)) := by ext <;> simp [mulZ]
  rw [h, brkSet_mulZ, brkSet_mulZ, brkSet_mulZ]

/-- Sorted list of breakpoints `0 = t_0 < t_1 < ... < t_m = 1` for `w`. -/
def brkList (w : ℤ × ℤ) : List ℝ := (brkSet w).sort (· ≤ ·)

lemma brkList_mulZ (w : ℤ × ℤ) : brkList (mulZ w) = brkList w := by
  unfold brkList; rw [brkSet_mulZ]

lemma brkList_neg (w : ℤ × ℤ) : brkList (-w) = brkList w := by
  unfold brkList; rw [brkSet_neg]

lemma brkList_sorted (w : ℤ × ℤ) : (brkList w).Pairwise (· < ·) := by
  have hs := Finset.pairwise_sort (brkSet w) (· ≤ ·)
  have hnd := Finset.sort_nodup (brkSet w) (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hs i j hi hj hij)
      (fun heq => by
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        have hval : i = j := congrArg Fin.val this
        omega)

lemma brkList_len_ge_two (w : ℤ × ℤ) : 2 ≤ (brkList w).length := by
  have hsub : ({0, 1} : Finset ℝ) ⊆ brkSet w := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> [exact mem_brkSet_zero w; exact mem_brkSet_one w]
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_insert_of_notMem (by norm_num : (0 : ℝ) ∉ ({1} : Finset ℝ)),
    Finset.card_singleton] at hc
  rw [brkList, Finset.length_sort]; exact hc

lemma brkList_first_last (w : ℤ × ℤ) :
    ∀ (h : 2 ≤ (brkList w).length),
      (brkList w)[0]'(by omega) = 0 ∧ (brkList w)[(brkList w).length - 1]'(by omega) = 1 := by
  intro h
  have hmem : ∀ r, r ∈ brkList w ↔ r ∈ brkSet w := fun r => Finset.mem_sort (· ≤ ·)
  have hpw := brkList_sorted w
  constructor
  · have hge : 0 ≤ (brkList w)[0]'(by omega) := (brkSet_mem_Icc ((hmem _).mp (List.getElem_mem (by omega)))).1
    obtain ⟨j, hj, hj0⟩ := List.mem_iff_getElem.mp ((hmem 0).mpr (mem_brkSet_zero w))
    by_cases h0 : j = 0
    · subst h0; exact hj0
    · have hlt := List.pairwise_iff_getElem.mp hpw 0 j (by omega) hj (Nat.pos_of_ne_zero h0)
      linarith only [hlt, hj0, hge]
  · have hle : (brkList w)[(brkList w).length - 1]'(by omega) ≤ 1 :=
      (brkSet_mem_Icc ((hmem _).mp (List.getElem_mem (by omega)))).2
    obtain ⟨j, hj, hj1⟩ := List.mem_iff_getElem.mp ((hmem 1).mpr (mem_brkSet_one w))
    by_cases hlast : j = (brkList w).length - 1
    · subst hlast; exact hj1
    · have hlt := List.pairwise_iff_getElem.mp hpw j ((brkList w).length - 1) hj (by omega) (by omega)
      linarith only [hlt, hj1, hle]

/-- Exact segment weight assigned to unit lattice triangle `t` by the straight segment `[0, w]`. -/
def segWt (w : ℤ × ℤ) (t : ℤ × ℤ × Bool) : ℝ :=
  let L := brkList w
  ∑ r : Fin (L.length - 1),
    let t0 := L[r.val]'(by omega)
    let t1 := L[r.val + 1]'(by omega)
    let tm := (t0 + t1) / 2
    (t1 - t0) * midTriWt t (tm * (w.1 : ℝ), tm * (w.2 : ℝ))

lemma segWt_nonneg (w : ℤ × ℤ) (t : ℤ × ℤ × Bool) : 0 ≤ segWt w t :=
  Finset.sum_nonneg fun r _ => mul_nonneg (sub_nonneg.mpr
    (List.pairwise_iff_getElem.mp (brkList_sorted w) r.val (r.val + 1) (by omega) (by omega) (by omega)).le)
    (midTriWt_nonneg _ _)

lemma segWt_mulZ (w : ℤ × ℤ) (t : ℤ × ℤ × Bool) :
    segWt (mulZ w) (mulZTri t) = segWt w t := by
  unfold segWt
  have hlen : (brkList (mulZ w)).length = (brkList w).length := congrArg List.length (brkList_mulZ w)
  refine Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun r _ => ?_
  have heq_get : ∀ i (h1 : i < (brkList (mulZ w)).length) (h2 : i < (brkList w).length),
      (brkList (mulZ w))[i]'h1 = (brkList w)[i]'h2 := fun i h1 h2 => by
    simp only [brkList_mulZ]
  dsimp only
  rw [heq_get r.val _ (by omega), heq_get (r.val + 1) _ (by omega)]
  have hpt : (((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2 * ((mulZ w).1 : ℝ),
      ((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2 * ((mulZ w).2 : ℝ)) =
      mulZR (((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2 * (w.1 : ℝ),
        ((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2 * (w.2 : ℝ)) := by
    simp only [mulZ, mulZR]; push_cast; ext <;> ring
  rw [hpt, midTriWt_mulZ]

private lemma inOpen_imp_inClosed {t : ℤ × ℤ × Bool} {m : ℝ × ℝ} (ho : inOpenTri t m) : inClosedTri t m := by
  rcases t with ⟨a, c, up⟩; cases up <;> simp only [inOpenTri, inClosedTri, Bool.false_eq_true, ite_true, ite_false] at ho ⊢ <;>
    exact ⟨ho.1.le, ho.2.1.le, ho.2.2.le⟩

lemma segWt_support {w : ℤ × ℤ} {t : ℤ × ℤ × Bool} (hpos : 0 < segWt w t) :
    hexNorm (triVerts t).1 ≤ hexNorm w + 1 ∧
    hexNorm (triVerts t).2.1 ≤ hexNorm w + 1 ∧
    hexNorm (triVerts t).2.2 ≤ hexNorm w + 1 := by
  have hex : ∃ r : Fin ((brkList w).length - 1),
      inClosedTri t ((((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2) * (w.1 : ℝ),
        (((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2) * (w.2 : ℝ)) := by
    by_contra hall; push Not at hall
    have hz : segWt w t = 0 := Finset.sum_eq_zero fun r _ => by
      dsimp only
      have hnc := hall r
      have hno : ¬ inOpenTri t _ := fun ho => hnc (inOpen_imp_inClosed ho)
      simp [midTriWt, hno, hnc]
    linarith only [hpos, hz]
  obtain ⟨r, hcl⟩ := hex
  set t0 := (brkList w)[r.val]'(by omega) with ht0_def
  set t1 := (brkList w)[r.val + 1]'(by omega) with ht1_def
  set tm := (t0 + t1) / 2 with htm_def
  have hb0 := brkSet_mem_Icc ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega) : t0 ∈ brkList w))
  have hb1 := brkSet_mem_Icc ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega) : t1 ∈ brkList w))
  have htm : 0 ≤ tm ∧ tm ≤ 1 := ⟨by rw [htm_def]; linarith only [hb0.1, hb1.1], by rw [htm_def]; linarith only [hb0.2, hb1.2]⟩
  have hcast_abs : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have hmx : |tm * (w.1 : ℝ)| ≤ (hexNorm w : ℝ) := by
    rw [abs_mul, abs_of_nonneg htm.1]
    have h1 : |(w.1 : ℝ)| ≤ (hexNorm w : ℝ) := by
      rw [← hcast_abs]; exact_mod_cast (by unfold hexNorm; omega : w.1.natAbs ≤ hexNorm w)
    nlinarith only [htm.2, h1, abs_nonneg (w.1 : ℝ)]
  have hmy : |tm * (w.2 : ℝ)| ≤ (hexNorm w : ℝ) := by
    rw [abs_mul, abs_of_nonneg htm.1]
    have h1 : |(w.2 : ℝ)| ≤ (hexNorm w : ℝ) := by
      rw [← hcast_abs]; exact_mod_cast (by unfold hexNorm; omega : w.2.natAbs ≤ hexNorm w)
    nlinarith only [htm.2, h1, abs_nonneg (w.2 : ℝ)]
  have hmxy : |tm * (w.1 : ℝ) + tm * (w.2 : ℝ)| ≤ (hexNorm w : ℝ) := by
    rw [show tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = tm * ((w.1 + w.2 : ℤ) : ℝ) by push_cast; ring,
      abs_mul, abs_of_nonneg htm.1]
    have h1 : |((w.1 + w.2 : ℤ) : ℝ)| ≤ (hexNorm w : ℝ) := by
      rw [← hcast_abs]; exact_mod_cast (by unfold hexNorm; omega : (w.1 + w.2).natAbs ≤ hexNorm w)
    nlinarith only [htm.2, h1, abs_nonneg ((w.1 + w.2 : ℤ) : ℝ)]
  have hbd_v : ∀ v : ℤ × ℤ, |(v.1 : ℝ) - tm * (w.1 : ℝ)| ≤ 1 → |(v.2 : ℝ) - tm * (w.2 : ℝ)| ≤ 1 →
      |((v.1 + v.2 : ℤ) : ℝ) - (tm * (w.1 : ℝ) + tm * (w.2 : ℝ))| ≤ 1 →
      hexNorm v ≤ hexNorm w + 1 := fun v h1 h2 h3 => by
    have hv1 : (v.1.natAbs : ℝ) ≤ (hexNorm w : ℝ) + 1 := by
      rw [hcast_abs]; exact abs_le.mpr ⟨by linarith only [(abs_le.mp hmx).1, (abs_le.mp h1).1],
        by linarith only [(abs_le.mp hmx).2, (abs_le.mp h1).2]⟩
    have hv2 : (v.2.natAbs : ℝ) ≤ (hexNorm w : ℝ) + 1 := by
      rw [hcast_abs]; exact abs_le.mpr ⟨by linarith only [(abs_le.mp hmy).1, (abs_le.mp h2).1],
        by linarith only [(abs_le.mp hmy).2, (abs_le.mp h2).2]⟩
    have hv3 : ((v.1 + v.2).natAbs : ℝ) ≤ (hexNorm w : ℝ) + 1 := by
      rw [hcast_abs]; exact abs_le.mpr ⟨by linarith only [(abs_le.mp hmxy).1, (abs_le.mp h3).1],
        by linarith only [(abs_le.mp hmxy).2, (abs_le.mp h3).2]⟩
    have i1 : v.1.natAbs ≤ hexNorm w + 1 := by exact_mod_cast hv1
    have i2 : v.2.natAbs ≤ hexNorm w + 1 := by exact_mod_cast hv2
    have i3 : (v.1 + v.2).natAbs ≤ hexNorm w + 1 := by exact_mod_cast hv3
    have hmax : hexNorm v = max v.1.natAbs (max v.2.natAbs (v.1 + v.2).natAbs) := by unfold hexNorm; omega
    rw [hmax]; omega
  rcases t with ⟨a, c, up⟩; cases up <;> simp only [inClosedTri, triVerts, Bool.false_eq_true, ite_true, ite_false] at hcl ⊢
  · refine ⟨hbd_v _ ?_ ?_ ?_, hbd_v _ ?_ ?_ ?_, hbd_v _ ?_ ?_ ?_⟩ <;>
      (push_cast at hcl ⊢; exact abs_le.mpr ⟨by linarith only [hcl.1, hcl.2.1, hcl.2.2], by linarith only [hcl.1, hcl.2.1, hcl.2.2]⟩)
  · refine ⟨hbd_v _ ?_ ?_ ?_, hbd_v _ ?_ ?_ ?_, hbd_v _ ?_ ?_ ?_⟩ <;>
      (push_cast at hcl ⊢; exact abs_le.mpr ⟨by linarith only [hcl.1, hcl.2.1, hcl.2.2], by linarith only [hcl.1, hcl.2.1, hcl.2.2]⟩)

lemma seg_mid_nonint {w : ℤ × ℤ} (hw : w ≠ (0, 0)) (r : Fin ((brkList w).length - 1)) :
    let t0 := (brkList w)[r.val]'(by omega)
    let t1 := (brkList w)[r.val + 1]'(by omega)
    let tm := (t0 + t1) / 2
    ¬ ((∃ i : ℤ, tm * (w.1 : ℝ) = i) ∧ (∃ j : ℤ, tm * (w.2 : ℝ) = j)) ∧
    ¬ ((∃ i : ℤ, tm * (w.1 : ℝ) = i) ∧ (∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k)) ∧
    ¬ ((∃ j : ℤ, tm * (w.2 : ℝ) = j) ∧ (∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k)) := by
  intro t0 t1 tm
  have hlt : t0 < t1 := List.pairwise_iff_getElem.mp (brkList_sorted w) r.val (r.val + 1) (by omega) (by omega) (by omega)
  have htm_gt : t0 < tm := by dsimp [tm]; linarith only [hlt]
  have htm_lt : tm < t1 := by dsimp [tm]; linarith only [hlt]
  have hb0 := brkSet_mem_Icc ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega) : t0 ∈ brkList w))
  have hb1 := brkSet_mem_Icc ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega) : t1 ∈ brkList w))
  have hnot_in : tm ∉ brkSet w := fun hmem => by
    obtain ⟨j, hj, hjtm⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    change (brkList w)[j]'hj = tm at hjtm
    rcases le_or_gt j r.val with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hltj
      · have : t0 = tm := hjtm; linarith only [htm_gt, this]
      · have hlt' := List.pairwise_iff_getElem.mp (brkList_sorted w) j r.val hj (by omega) hltj
        rw [hjtm] at hlt'; linarith only [hlt', htm_gt]
    · have hge : r.val + 1 ≤ j := by omega
      rcases eq_or_lt_of_le hge with he | hltj
      · subst he; have : t1 = tm := hjtm; linarith only [htm_lt, this]
      · have hlt' := List.pairwise_iff_getElem.mp (brkList_sorted w) (r.val + 1) j (by omega) hj hltj
        rw [hjtm] at hlt'; linarith only [hlt', htm_lt]
  have hbc := brkSet_contains_int (w := w) (t := tm) (by linarith only [hb0.1, htm_gt]) (by linarith only [hb1.2, htm_lt])
  have h1 : w.1 ≠ 0 → ¬ ∃ i : ℤ, tm * (w.1 : ℝ) = i := fun h ex => hnot_in (hbc.1 h ex)
  have h2 : w.2 ≠ 0 → ¬ ∃ j : ℤ, tm * (w.2 : ℝ) = j := fun h ex => hnot_in (hbc.2.1 h ex)
  have h3 : w.1 + w.2 ≠ 0 → ¬ ∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k := fun h ⟨k, hk⟩ =>
    hnot_in (hbc.2.2 h ⟨k, by push_cast; linarith only [hk]⟩)
  refine ⟨fun ⟨hi, hj⟩ => ?_, fun ⟨hi, hk⟩ => ?_, fun ⟨hj, hk⟩ => ?_⟩
  · by_cases hw1 : w.1 = 0
    · by_cases hw2 : w.2 = 0
      · exact hw (Prod.ext hw1 hw2)
      · exact h2 hw2 hj
    · exact h1 hw1 hi
  · by_cases hw1 : w.1 = 0
    · have hw2 : w.1 + w.2 ≠ 0 := fun h0 => hw (Prod.ext hw1 (by omega))
      exact h3 hw2 hk
    · exact h1 hw1 hi
  · by_cases hw2 : w.2 = 0
    · have hw1 : w.1 + w.2 ≠ 0 := fun h0 => hw (Prod.ext (by omega) hw2)
      exact h3 hw1 hk
    · exact h2 hw2 hj

lemma segWt_sum_eq_one {w : ℤ × ℤ} (hw : w ≠ (0, 0)) (S : Finset (ℤ × ℤ × Bool))
    (hS : ∀ t, 0 < segWt w t → t ∈ S) :
    ∑ t ∈ S, segWt w t = 1 := by
  unfold segWt
  rw [Finset.sum_comm]
  have hstep : ∀ r : Fin ((brkList w).length - 1),
      ∑ t ∈ S, ((brkList w)[r.val + 1]'(by omega) - (brkList w)[r.val]'(by omega)) *
        midTriWt t ((((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2) * (w.1 : ℝ),
                    (((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2) * (w.2 : ℝ)) =
      (brkList w)[r.val + 1]'(by omega) - (brkList w)[r.val]'(by omega) := fun r => by
    rw [← Finset.mul_sum]
    set t0 := (brkList w)[r.val]'(by omega)
    set t1 := (brkList w)[r.val + 1]'(by omega)
    set tm := (t0 + t1) / 2
    have hdt : 0 < t1 - t0 := sub_pos.mpr
      (List.pairwise_iff_getElem.mp (brkList_sorted w) r.val (r.val + 1) (by omega) (by omega) (by omega))
    have hsub : ∀ t, 0 < midTriWt t (tm * (w.1 : ℝ), tm * (w.2 : ℝ)) → t ∈ S := fun t hmw => by
      refine hS t (lt_of_lt_of_le (mul_pos hdt hmw) ?_)
      exact Finset.single_le_sum (fun r' _ => mul_nonneg (sub_nonneg.mpr
        (List.pairwise_iff_getElem.mp (brkList_sorted w) r'.val (r'.val + 1) (by omega) (by omega) (by omega)).le)
        (midTriWt_nonneg _ _)) (Finset.mem_univ r)
    have hnm := seg_mid_nonint hw r
    have h1 := midTriWt_sum_eq_one (by tauto) hnm S hsub
    rw [h1, mul_one]
  rw [Finset.sum_congr rfl fun r _ => hstep r]
  have htel : ∀ (L : List ℝ) (h : 2 ≤ L.length),
      ∑ r : Fin (L.length - 1), (L[r.val + 1]'(by omega) - L[r.val]'(by omega)) =
      L[L.length - 1] - L[0] := by
    intro L h
    have hsum : ∀ k : ℕ, (hk : k ≤ L.length - 1) →
        ∑ r ∈ Finset.range k, (if hr : r < L.length - 1 then L[r + 1]'(by omega) - L[r]'(by omega) else 0) =
        L[k]'(by omega) - L[0] := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega), dite_eq_left (by omega : k < L.length - 1)]; ring
    calc ∑ r : Fin (L.length - 1), (L[r.val + 1]'(by omega) - L[r.val]'(by omega))
        = ∑ r ∈ Finset.range (L.length - 1), (if hr : r < L.length - 1 then L[r + 1]'(by omega) - L[r]'(by omega) else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => by rw [dite_eq_left r.isLt]
      _ = L[L.length - 1] - L[0] := hsum (L.length - 1) le_rfl
  have hfl := brkList_first_last w (brkList_len_ge_two w)
  rw [htel (brkList w) (brkList_len_ge_two w), hfl.1, hfl.2, sub_zero]

private lemma evalT_eq_evalP {n : ℕ} {x : Fin n → X} (φ : ℤ × ℤ → Fin n)
    (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) (hcl : inClosedTri t m) :
    let v := triVerts t; let lam := triBary t m
    (((1 - lam.1 - lam.2) * H n) • x (φ v.1) + (lam.1 * H n) • x (φ v.2.1) + (lam.2 * H n) • x (φ v.2.2)) =
    let a := ⌊m.1⌋; let c := ⌊m.2⌋
    let u := m.1 - (a : ℝ); let v' := m.2 - (c : ℝ)
    if u + v' ≤ 1 then
      ((1 - u - v') * H n) • x (φ (a, c)) + (u * H n) • x (φ (a + 1, c)) + (v' * H n) • x (φ (a, c + 1))
    else
      ((u + v' - 1) * H n) • x (φ (a + 1, c + 1)) + ((1 - u) * H n) • x (φ (a, c + 1)) + ((1 - v') * H n) • x (φ (a + 1, c)) := by
  set a := ⌊m.1⌋; set c := ⌊m.2⌋
  have hfl1 : (a : ℝ) ≤ m.1 ∧ m.1 < (a : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hfl2 : (c : ℝ) ≤ m.2 ∧ m.2 < (c : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hm := inClosedTri_mem_midActive hcl
  simp only [midActive, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [inClosedTri, ite_true] at hcl; push_cast at hcl
    simp only [triVerts, triBary, ite_true]
    rw [ite_eq_left (by linarith only [hcl.2.2] : m.1 - a + (m.2 - c) ≤ 1)]
  · simp only [inClosedTri, Bool.false_eq_true, ite_false] at hcl; push_cast at hcl
    simp only [triVerts, triBary, Bool.false_eq_true, ite_false]
    by_cases huv : m.1 - a + (m.2 - c) ≤ 1
    · have he : m.1 - a + (m.2 - c) = 1 := le_antisymm huv (by linarith only [hcl.2.2])
      rw [ite_eq_left huv]
      have h0 : 1 - (m.1 - a) - (m.2 - c) = 0 := by linarith only [he]
      have h0' : 1 - ((a : ℝ) + 1 - m.1) - ((c : ℝ) + 1 - m.2) = 0 := by linarith only [he]
      have h1 : m.1 - a = (c : ℝ) + 1 - m.2 := by linarith only [he]
      have h2 : m.2 - c = (a : ℝ) + 1 - m.1 := by linarith only [he]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast
      rw [h0, h0', h1, h2]; ring
    · rw [ite_eq_right huv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [inClosedTri, Bool.false_eq_true, ite_false] at hcl; push_cast at hcl
    have hx : m.1 = a := le_antisymm (by linarith only [hcl.1]) hfl1.1
    rw [ite_eq_left (by linarith only [hx, hfl2.2] : m.1 - a + (m.2 - c) ≤ 1)]
    have ha' : a - 1 + 1 = a := by omega
    simp only [triVerts, triBary, hx, Int.floor_intCast, ha']
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [inClosedTri, Bool.false_eq_true, ite_false] at hcl; push_cast at hcl
    have hy : m.2 = c := le_antisymm (by linarith only [hcl.2.1]) hfl2.1
    rw [ite_eq_left (by linarith only [hy, hfl1.2] : m.1 - a + (m.2 - c) ≤ 1)]
    have hc' : c - 1 + 1 = c := by omega
    simp only [triVerts, triBary, hy, Int.floor_intCast, hc']
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [inClosedTri, ite_true] at hcl; push_cast at hcl
    have hx : m.1 = a := le_antisymm (by linarith only [hcl.2.1, hcl.2.2, hfl2.1]) hfl1.1
    have hy : m.2 = c := le_antisymm (by linarith only [hcl.1, hcl.2.2, hfl1.1]) hfl2.1
    rw [ite_eq_left (by linarith only [hx, hy] : m.1 - a + (m.2 - c) ≤ 1)]
    have ha' : a - 1 + 1 = a := by omega
    simp only [triVerts, triBary, hx, hy, Int.floor_intCast, ha']
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [inClosedTri, ite_true] at hcl; push_cast at hcl
    have hx : m.1 = a := le_antisymm (by linarith only [hcl.2.1, hcl.2.2, hfl2.1]) hfl1.1
    have hy : m.2 = c := le_antisymm (by linarith only [hcl.1, hcl.2.2, hfl1.1]) hfl2.1
    rw [ite_eq_left (by linarith only [hx, hy] : m.1 - a + (m.2 - c) ≤ 1)]
    have hc' : c - 1 + 1 = c := by omega
    simp only [triVerts, triBary, hx, hy, Int.floor_intCast, hc']
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [inClosedTri, Bool.false_eq_true, ite_false] at hcl; push_cast at hcl
    have hx : m.1 = a := le_antisymm (by linarith only [hcl.1]) hfl1.1
    have hy : m.2 = c := le_antisymm (by linarith only [hcl.2.1]) hfl2.1
    rw [ite_eq_left (by linarith only [hx, hy] : m.1 - a + (m.2 - c) ≤ 1)]
    have ha' : a - 1 + 1 = a := by omega
    have hc' : c - 1 + 1 = c := by omega
    simp only [triVerts, triBary, hx, hy, Int.floor_intCast, ha', hc']
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

private lemma brk_interval_closed {w : ℤ × ℤ} (r : Fin ((brkList w).length - 1))
    {t : ℤ × ℤ × Bool}
    (hcl : inClosedTri t ((((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2) * (w.1 : ℝ),
                          (((brkList w)[r.val]'(by omega) + (brkList w)[r.val + 1]'(by omega)) / 2) * (w.2 : ℝ))) :
    inClosedTri t ((brkList w)[r.val]'(by omega) * (w.1 : ℝ), (brkList w)[r.val]'(by omega) * (w.2 : ℝ)) ∧
    inClosedTri t ((brkList w)[r.val + 1]'(by omega) * (w.1 : ℝ), (brkList w)[r.val + 1]'(by omega) * (w.2 : ℝ)) := by
  set t0 := (brkList w)[r.val]'(by omega)
  set t1 := (brkList w)[r.val + 1]'(by omega)
  set tm := (t0 + t1) / 2
  have hlt_t : t0 < t1 := List.pairwise_iff_getElem.mp (brkList_sorted w) r.val (r.val + 1) (by omega) (by omega) (by omega)
  have hlin : ∀ (a : ℤ), (a = w.1 ∨ a = w.2 ∨ a = w.1 + w.2) → ∀ (k : ℤ),
      (tm * (a : ℝ) ≤ (k : ℝ) → t0 * (a : ℝ) ≤ (k : ℝ) ∧ t1 * (a : ℝ) ≤ (k : ℝ)) ∧
      ((k : ℝ) ≤ tm * (a : ℝ) → (k : ℝ) ≤ t0 * (a : ℝ) ∧ (k : ℝ) ≤ t1 * (a : ℝ)) := by
    intro a ha k
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hno : ∀ s : ℝ, t0 < s → s < t1 → s * (a : ℝ) ≠ (k : ℝ) := fun s hs0 hs1 heq => by
        have hb0 := brkSet_mem_Icc ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega) : t0 ∈ brkList w))
        have hb1 := brkSet_mem_Icc ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega) : t1 ∈ brkList w))
        have hbc := brkSet_contains_int (w := w) (t := s) (by linarith only [hb0.1, hs0]) (by linarith only [hb1.2, hs1])
        have hmem : s ∈ brkSet w := by
          rcases ha with rfl | rfl | rfl
          · exact hbc.1 ha0 ⟨k, heq⟩
          · exact hbc.2.1 ha0 ⟨k, heq⟩
          · exact hbc.2.2 ha0 ⟨k, heq⟩
        obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hmem)
        change (brkList w)[j]'hj = s at hjs
        rcases le_or_gt j r.val with hle | hgt
        · rcases eq_or_lt_of_le hle with rfl | hltj
          · have : t0 = s := hjs; linarith only [hs0, this]
          · have hlt' := List.pairwise_iff_getElem.mp (brkList_sorted w) j r.val hj (by omega) hltj
            change (brkList w)[j]'hj < t0 at hlt'; linarith only [hlt', hjs, hs0]
        · have hge : r.val + 1 ≤ j := by omega
          rcases eq_or_lt_of_le hge with he | hltj
          · subst he; have : t1 = s := hjs; linarith only [hs1, this]
          · have hlt' := List.pairwise_iff_getElem.mp (brkList_sorted w) (r.val + 1) j (by omega) hj hltj
            change t1 < (brkList w)[j]'hj at hlt'; linarith only [hlt', hjs, hs1]
      by_cases hap : 0 < a
      · have har : (0 : ℝ) < a := by exact_mod_cast hap
        have htm0 : t0 * (a : ℝ) < tm * (a : ℝ) := by dsimp [tm]; nlinarith only [hlt_t, har]
        have htm1 : tm * (a : ℝ) < t1 * (a : ℝ) := by dsimp [tm]; nlinarith only [hlt_t, har]
        constructor
        · intro h; refine ⟨by linarith only [h, htm0], ?_⟩
          by_contra hgt; push Not at hgt
          have hs : (k : ℝ) / a ∈ Set.Ioo t0 t1 := by
            rw [Set.mem_Ioo, lt_div_iff₀ har, div_lt_iff₀ har]; exact ⟨by linarith only [h, htm0], hgt⟩
          exact hno ((k : ℝ) / a) hs.1 hs.2 (div_mul_cancel₀ _ har.ne')
        · intro h; refine ⟨?_, by linarith only [h, htm1]⟩
          by_contra hlt'; push Not at hlt'
          have hs : (k : ℝ) / a ∈ Set.Ioo t0 t1 := by
            rw [Set.mem_Ioo, lt_div_iff₀ har, div_lt_iff₀ har]; exact ⟨hlt', by linarith only [h, htm1]⟩
          exact hno ((k : ℝ) / a) hs.1 hs.2 (div_mul_cancel₀ _ har.ne')
      · have har : (a : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hap) ha0
        have htm0 : tm * (a : ℝ) < t0 * (a : ℝ) := by dsimp [tm]; nlinarith only [hlt_t, har]
        have htm1 : t1 * (a : ℝ) < tm * (a : ℝ) := by dsimp [tm]; nlinarith only [hlt_t, har]
        constructor
        · intro h; refine ⟨?_, by linarith only [h, htm1]⟩
          by_contra hgt; push Not at hgt
          have hs : (k : ℝ) / a ∈ Set.Ioo t0 t1 := by
            rw [Set.mem_Ioo, lt_div_iff_of_neg har, div_lt_iff_of_neg har]; exact ⟨hgt, by linarith only [h, htm1]⟩
          exact hno ((k : ℝ) / a) hs.1 hs.2 (div_mul_cancel₀ _ har.ne)
        · intro h; refine ⟨by linarith only [h, htm0], ?_⟩
          by_contra hlt'; push Not at hlt'
          have hs : (k : ℝ) / a ∈ Set.Ioo t0 t1 := by
            rw [Set.mem_Ioo, lt_div_iff_of_neg har, div_lt_iff_of_neg har]; exact ⟨by linarith only [h, htm0], hlt'⟩
          exact hno ((k : ℝ) / a) hs.1 hs.2 (div_mul_cancel₀ _ har.ne)
  rcases t with ⟨a, c, up⟩; cases up
  · simp only [inClosedTri, Bool.false_eq_true, ite_false] at hcl ⊢; push_cast at hcl ⊢
    have h1 := (hlin w.1 (Or.inl rfl) (a + 1)).1 (by rw [Int.cast_add, Int.cast_one]; exact hcl.1)
    have h2 := (hlin w.2 (Or.inr (Or.inl rfl)) (c + 1)).1 (by rw [Int.cast_add, Int.cast_one]; exact hcl.2.1)
    have h3 := (hlin (w.1 + w.2) (Or.inr (Or.inr rfl)) (a + c + 1)).2 (by push_cast; linarith only [hcl.2.2])
    push_cast at h1 h2 h3
    exact ⟨⟨h1.1, h2.1, by linarith only [h3.1]⟩, ⟨h1.2, h2.2, by linarith only [h3.2]⟩⟩
  · simp only [inClosedTri, ite_true] at hcl ⊢; push_cast at hcl ⊢
    have h1 := (hlin w.1 (Or.inl rfl) a).2 hcl.1
    have h2 := (hlin w.2 (Or.inr (Or.inl rfl)) c).2 hcl.2.1
    have h3 := (hlin (w.1 + w.2) (Or.inr (Or.inr rfl)) (a + c + 1)).1 (by push_cast; linarith only [hcl.2.2])
    push_cast at h1 h2 h3
    exact ⟨⟨h1.1, h2.1, by linarith only [h3.1]⟩, ⟨h1.2, h2.2, by linarith only [h3.2]⟩⟩

private def segEvalT {n : ℕ} (x : Fin n → X) (φ : ℤ × ℤ → Fin n)
    (t : ℤ × ℤ × Bool) (m : ℝ × ℝ) : X :=
  let v := triVerts t; let lam := triBary t m
  ((1 - lam.1 - lam.2) * H n) • x (φ v.1) + (lam.1 * H n) • x (φ v.2.1) + (lam.2 * H n) • x (φ v.2.2)

private def segΓ {n : ℕ} (x : Fin n → X) (φ : ℤ × ℤ → Fin n) (w : ℤ × ℤ) (s : ℝ) : X :=
  let m : ℝ × ℝ := (s * (w.1 : ℝ), s * (w.2 : ℝ))
  if h : ∃ t ∈ midActive m, inClosedTri t m then segEvalT x φ (Classical.choose h) m else 0

private lemma segΓ_eq {n : ℕ} (x : Fin n → X) (φ : ℤ × ℤ → Fin n) (w : ℤ × ℤ)
    (s : ℝ) (t : ℤ × ℤ × Bool) (ht : inClosedTri t (s * (w.1 : ℝ), s * (w.2 : ℝ))) :
    segΓ x φ w s = segEvalT x φ t (s * (w.1 : ℝ), s * (w.2 : ℝ)) := by
  have hex : ∃ t' ∈ midActive (s * (w.1 : ℝ), s * (w.2 : ℝ)), inClosedTri t' (s * (w.1 : ℝ), s * (w.2 : ℝ)) :=
    ⟨t, inClosedTri_mem_midActive ht, ht⟩
  unfold segΓ; rw [dite_eq_left hex]
  exact (evalT_eq_evalP φ _ _ (Classical.choose_spec hex).2).trans (evalT_eq_evalP φ t _ ht).symm

private lemma segΓ_step_vec {n : ℕ} (x : Fin n → X) (φ : ℤ × ℤ → Fin n) (w : ℤ × ℤ)
    {t0 t1 : ℝ} {t : ℤ × ℤ × Bool}
    (h0 : inClosedTri t (t0 * (w.1 : ℝ), t0 * (w.2 : ℝ)))
    (h1 : inClosedTri t (t1 * (w.1 : ℝ), t1 * (w.2 : ℝ))) :
    let sw : ℝ := if t.2.2 then 1 else -1
    segΓ x φ w t1 - segΓ x φ w t0 =
      ((t1 - t0) * sw) •
        (((w.1 : ℝ) * H n) • (x (φ (triVerts t).2.1) - x (φ (triVerts t).1)) +
         ((w.2 : ℝ) * H n) • (x (φ (triVerts t).2.2) - x (φ (triVerts t).1))) := by
  intro sw
  rw [segΓ_eq x φ w t1 t h1, segΓ_eq x φ w t0 t h0]
  rcases t with ⟨a, c, up⟩; cases up <;>
    (ext i; simp only [sw, segEvalT, triVerts, triBary, Bool.false_eq_true, ite_true, ite_false,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

private lemma seg_telescope_vec {α : Type*} [AddCommGroup α] (f : ℝ → α) (L : List ℝ)
    (hL2 : 2 ≤ L.length) (hfl : L[0]'(by omega) = 0 ∧ L[L.length - 1]'(by omega) = 1) :
    f 1 - f 0 = ∑ r : Fin (L.length - 1),
      (f (L[r.val + 1]'(by have := r.isLt; omega)) - f (L[r.val]'(by have := r.isLt; omega))) := by
  rw [← hfl.1, ← hfl.2]
  let dF : ℕ → α := fun r =>
    if hr : r < L.length - 1 then f (L[r + 1]'(by omega)) - f (L[r]'(by omega)) else 0
  have hsum : ∀ k : ℕ, (hk : k ≤ L.length - 1) →
      ∑ r ∈ Finset.range k, dF r = f (L[k]'(by omega)) - f (L[0]'(by omega)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [dF, show k < L.length - 1 by omega, dite_true]; abel
  have hfin : ∑ r : Fin (L.length - 1),
      (f (L[r.val + 1]'(by have := r.isLt; omega)) - f (L[r.val]'(by have := r.isLt; omega))) =
      ∑ r ∈ Finset.range (L.length - 1), dF r := by
    rw [← Fin.sum_univ_eq_sum_range dF (L.length - 1)]
    exact Finset.sum_congr rfl fun r _ => by simp only [dF, r.isLt, dite_true]
  rw [hfin, hsum (L.length - 1) le_rfl]

private lemma seg_step_sq {n : ℕ} {x : Fin n → X} {w : ℤ × ℤ}
    (φ : ℤ × ℤ → Fin n) (S : Finset (ℤ × ℤ × Bool)) {t0 t1 : ℝ} (hdt : 0 < t1 - t0)
    (hclose : ∀ t : ℤ × ℤ × Bool, inClosedTri t (((t0 + t1) / 2) * (w.1 : ℝ), ((t0 + t1) / 2) * (w.2 : ℝ)) →
      inClosedTri t (t0 * (w.1 : ℝ), t0 * (w.2 : ℝ)) ∧ inClosedTri t (t1 * (w.1 : ℝ), t1 * (w.2 : ℝ)))
    (hnonint :
      let tm := (t0 + t1) / 2
      ¬ ((∃ i : ℤ, tm * (w.1 : ℝ) = i) ∧ (∃ j : ℤ, tm * (w.2 : ℝ) = j)) ∧
      ¬ ((∃ i : ℤ, tm * (w.1 : ℝ) = i) ∧ (∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k)) ∧
      ¬ ((∃ j : ℤ, tm * (w.2 : ℝ) = j) ∧ (∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k)))
    (hSwt : ∀ t : ℤ × ℤ × Bool, 0 < midTriWt t (((t0 + t1) / 2) * (w.1 : ℝ), ((t0 + t1) / 2) * (w.2 : ℝ)) → t ∈ S) :
    (segΓ x φ w t1 - segΓ x φ w t0) ⬝ᵥ (segΓ x φ w t1 - segΓ x φ w t0) / (t1 - t0) =
      ∑ t ∈ S, (t1 - t0) * midTriWt t (((t0 + t1) / 2) * (w.1 : ℝ), ((t0 + t1) / 2) * (w.2 : ℝ)) *
        ((quadZ w : ℝ) + quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w) := by
  set dt : ℝ := t1 - t0
  set midPt : ℝ × ℝ := (((t0 + t1) / 2) * (w.1 : ℝ), ((t0 + t1) / 2) * (w.2 : ℝ))
  have hterm : ∀ t ∈ S,
      dt * midTriWt t midPt *
        ((quadZ w : ℝ) + quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w) =
      midTriWt t midPt *
        ((segΓ x φ w t1 - segΓ x φ w t0) ⬝ᵥ (segΓ x φ w t1 - segΓ x φ w t0) / dt) := by
    intro t _
    by_cases hcl : inClosedTri t midPt
    · have hend := hclose t hcl
      have hsw2 : ((if t.2.2 then (1 : ℝ) else -1) : ℝ) ^ 2 = 1 := by cases t.2.2 <;> norm_num
      rw [segΓ_step_vec x φ w hend.1 hend.2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        quadC_eq_dot_sub x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w]
      set sw : ℝ := if t.2.2 then 1 else -1
      set qv : ℝ := (quadZ w : ℝ) + quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w
      have hdot_eq : (dt * sw) * ((dt * sw) * qv) = dt ^ 2 * qv := by
        calc (dt * sw) * ((dt * sw) * qv) = dt ^ 2 * sw ^ 2 * qv := by ring
          _ = dt ^ 2 * qv := by rw [hsw2, mul_one]
      have hdiv : dt ^ 2 * qv / dt = dt * qv := by rw [sq, mul_assoc, mul_div_cancel_left₀ _ hdt.ne']
      change dt * midTriWt t midPt * qv = midTriWt t midPt * ((dt * sw) * ((dt * sw) * qv) / dt)
      rw [hdot_eq, hdiv]; ring
    · have hno : ¬ inOpenTri t midPt := fun ho => hcl (inOpen_imp_inClosed ho)
      simp [midTriWt, hno, hcl]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have h1 : ∑ t ∈ S, midTriWt t midPt = 1 :=
    midTriWt_sum_eq_one
      (by
        by_cases h1 : ∃ i : ℤ, midPt.1 = i <;> by_cases h2 : ∃ j : ℤ, midPt.2 = j
        · exact absurd ⟨h1, h2⟩ hnonint.1
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, h2⟩)
      hnonint S hSwt
  rw [h1, one_mul]

private lemma seg_cs_vec {m : ℕ} (v : Fin m → X) (dt : Fin m → ℝ)
    (hdt : ∀ r, 0 < dt r) (hsum : ∑ r, dt r = 1) :
    (∑ r, v r) ⬝ᵥ (∑ r, v r) ≤ ∑ r, (v r ⬝ᵥ v r) / dt r := by
  have hcoord : ∀ l : Fin 3, (∑ r, v r l) ^ 2 ≤ ∑ r, v r l ^ 2 / dt r := fun l => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun r => Real.sqrt (dt r)) (fun r => v r l / Real.sqrt (dt r))
    have h1 : ∀ r, Real.sqrt (dt r) * (v r l / Real.sqrt (dt r)) = v r l := fun r => by
      field_simp [(Real.sqrt_pos.mpr (hdt r)).ne']
    have h2 : ∀ r, Real.sqrt (dt r) ^ 2 = dt r := fun r => Real.sq_sqrt (hdt r).le
    have h3 : ∀ r, (v r l / Real.sqrt (dt r)) ^ 2 = v r l ^ 2 / dt r := fun r => by rw [div_pow, h2 r]
    simp_rw [h1, h2, h3] at h; rwa [hsum, one_mul] at h
  calc (∑ r, v r) ⬝ᵥ (∑ r, v r)
      = ∑ l : Fin 3, (∑ r, v r l) ^ 2 := by
          unfold dotProduct; refine Finset.sum_congr rfl fun l _ => ?_
          rw [sq]; simp [Finset.sum_apply]
    _ ≤ ∑ l : Fin 3, ∑ r, v r l ^ 2 / dt r := Finset.sum_le_sum fun l _ => hcoord l
    _ = ∑ r, (v r ⬝ᵥ v r) / dt r := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_div]; congr 1; simp [dotProduct, sq]

private lemma seg_chord_sq_le_aux {n : ℕ} {x : Fin n → X} {w : ℤ × ℤ}
    (φ : ℤ × ℤ → Fin n) (S : Finset (ℤ × ℤ × Bool)) (L : List ℝ)
    (hL2 : 2 ≤ L.length)
    (hfl : L[0]'(by omega) = 0 ∧ L[L.length - 1]'(by omega) = 1)
    (hL_sorted : L.Pairwise (· < ·))
    (hL_close : ∀ (r : Fin (L.length - 1)) (t : ℤ × ℤ × Bool),
      inClosedTri t (((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.1 : ℝ),
                     ((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.2 : ℝ)) →
      inClosedTri t (L[r.val]'(by have := r.isLt; omega) * (w.1 : ℝ), L[r.val]'(by have := r.isLt; omega) * (w.2 : ℝ)) ∧
      inClosedTri t (L[r.val + 1]'(by have := r.isLt; omega) * (w.1 : ℝ), L[r.val + 1]'(by have := r.isLt; omega) * (w.2 : ℝ)))
    (hL_nonint : ∀ r : Fin (L.length - 1),
      let tm := (L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2
      ¬ ((∃ i : ℤ, tm * (w.1 : ℝ) = i) ∧ (∃ j : ℤ, tm * (w.2 : ℝ) = j)) ∧
      ¬ ((∃ i : ℤ, tm * (w.1 : ℝ) = i) ∧ (∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k)) ∧
      ¬ ((∃ j : ℤ, tm * (w.2 : ℝ) = j) ∧ (∃ k : ℤ, tm * (w.1 : ℝ) + tm * (w.2 : ℝ) = k)))
    (hS_wt : ∀ (r : Fin (L.length - 1)) (t : ℤ × ℤ × Bool),
      0 < midTriWt t (((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.1 : ℝ),
                      ((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.2 : ℝ)) →
      t ∈ S)
    (hwt_eq : ∀ t ∈ S,
      (∑ r : Fin (L.length - 1),
        (L[r.val + 1]'(by have := r.isLt; omega) - L[r.val]'(by have := r.isLt; omega)) *
          midTriWt t (((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.1 : ℝ),
                      ((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.2 : ℝ))) =
      segWt w t)
    (hsum1 : ∑ t ∈ S, segWt w t = 1) :
    (H n * chord (x (φ (0, 0))) (x (φ w))) ^ 2 ≤
      (quadZ w : ℝ) + ∑ t ∈ S, segWt w t *
        quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w := by
  have hΓ_0 : segΓ x φ w 0 = H n • x (φ (0, 0)) := by
    rw [segΓ_eq x φ w 0 (0, 0, true) (by simp [inClosedTri])]; simp [segEvalT, triVerts, triBary]
  have hΓ_1 : segΓ x φ w 1 = H n • x (φ w) := by
    rw [segΓ_eq x φ w 1 (w.1, w.2, true) (by simp [inClosedTri])]; simp [segEvalT, triVerts, triBary]
  let dv : Fin (L.length - 1) → X := fun r =>
    segΓ x φ w (L[r.val + 1]'(by have := r.isLt; omega)) - segΓ x φ w (L[r.val]'(by have := r.isLt; omega))
  let dt : Fin (L.length - 1) → ℝ := fun r =>
    L[r.val + 1]'(by have := r.isLt; omega) - L[r.val]'(by have := r.isLt; omega)
  have hdt_pos : ∀ r, 0 < dt r := fun r => sub_pos.mpr
    (List.pairwise_iff_getElem.mp hL_sorted r.val (r.val + 1)
      (by have := r.isLt; omega) (by have := r.isLt; omega) (by omega))
  have htel : H n • x (φ w) - H n • x (φ (0, 0)) = ∑ r, dv r := by
    rw [← hΓ_1, ← hΓ_0]; exact seg_telescope_vec (segΓ x φ w) L hL2 hfl
  have hdt_sum : ∑ r, dt r = 1 := by
    have := seg_telescope_vec id L hL2 hfl; simpa [dt] using this.symm
  have hlhs : (H n * chord (x (φ (0, 0))) (x (φ w))) ^ 2 = (∑ r, dv r) ⬝ᵥ (∑ r, dv r) := by
    rw [← htel, mul_pow, chord_sq]; unfold dotProduct; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  calc (H n * chord (x (φ (0, 0))) (x (φ w))) ^ 2
      = (∑ r, dv r) ⬝ᵥ (∑ r, dv r) := hlhs
    _ ≤ ∑ r, (dv r ⬝ᵥ dv r) / dt r := seg_cs_vec dv dt hdt_pos hdt_sum
    _ = ∑ r, ∑ t ∈ S, dt r *
          midTriWt t (((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.1 : ℝ),
                      ((L[r.val]'(by have := r.isLt; omega) + L[r.val + 1]'(by have := r.isLt; omega)) / 2) * (w.2 : ℝ)) *
          ((quadZ w : ℝ) + quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w) :=
        Finset.sum_congr rfl fun r _ => seg_step_sq φ S (hdt_pos r) (hL_close r) (hL_nonint r) (hS_wt r)
    _ = ∑ t ∈ S, segWt w t *
          ((quadZ w : ℝ) + quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [← Finset.sum_mul, hwt_eq t ht]
    _ = (quadZ w : ℝ) + ∑ t ∈ S, segWt w t *
          quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]

/-- Exact piecewise-linear Cauchy-Schwarz bound (LB14) along a segment `[0, w]`. -/
lemma seg_chord_sq_le {n : ℕ} {x : Fin n → X} {w : ℤ × ℤ} (hw : w ≠ (0, 0))
    (φ : ℤ × ℤ → Fin n) (S : Finset (ℤ × ℤ × Bool))
    (hS : ∀ t, 0 < segWt w t → t ∈ S) :
    (H n * chord (x (φ (0, 0))) (x (φ w))) ^ 2 ≤
      (quadZ w : ℝ) + ∑ t ∈ S, segWt w t *
        quadC x (φ (triVerts t).1) (φ (triVerts t).2.1) (φ (triVerts t).2.2) w :=
  seg_chord_sq_le_aux φ S (brkList w) (brkList_len_ge_two w)
    (brkList_first_last w (brkList_len_ge_two w)) (brkList_sorted w)
    (fun r _ hcl => brk_interval_closed r hcl)
    (fun r => seg_mid_nonint hw r)
    (fun r t hmw => hS t (by
      have hdt : 0 < (brkList w)[r.val + 1]'(by have := r.isLt; omega) - (brkList w)[r.val]'(by have := r.isLt; omega) :=
        sub_pos.mpr (List.pairwise_iff_getElem.mp (brkList_sorted w) r.val (r.val + 1)
          (by have := r.isLt; omega) (by have := r.isLt; omega) (by omega))
      exact lt_of_lt_of_le (mul_pos hdt hmw) (Finset.single_le_sum
        (fun r' _ => mul_nonneg (sub_nonneg.mpr (List.pairwise_iff_getElem.mp (brkList_sorted w) r'.val (r'.val + 1)
          (by have := r'.isLt; omega) (by have := r'.isLt; omega) (by omega)).le) (midTriWt_nonneg _ _))
        (Finset.mem_univ r))))
    (fun _ _ => rfl)
    (segWt_sum_eq_one hw S hS)

end GeoSmoothMellin
