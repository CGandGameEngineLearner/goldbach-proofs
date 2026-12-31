import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder

open scoped BigOperators Classical
open MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw

noncomputable section

/-- Orbit arc of length `n` starting at `x` under permutation `σ`. -/
def arcP (d l : ℕ) (σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) (n : ℕ) :
    Finset (TorusModel.X d l) :=
  (Finset.range n).image (fun k => Nat.iterate (σ : TorusModel.X d l → TorusModel.X d l) k x)

/-- Potential-contact deviation for a single permutation `σ` and pair of sets `A, B`. -/
def devC_val (d l : ℕ) (η lam rho : ℝ) (A B : Finset (TorusModel.X d l)) : ℝ :=
  |(∑ u : TorusModel.E d l,
      if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0) /
      ((d : ℝ) * (TorusModel.V d l : ℝ)) -
    lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
    rho * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)|

/-- Uniform-over-all-arcs potential-contact deviation for a single permutation `σ`. -/
def arcDevC (d l : ℕ) (η lam rho : ℝ) (σ : Equiv.Perm (TorusModel.X d l)) : ℝ :=
  sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
    n ≤ TorusModel.len d l σ x ∧ k ≤ TorusModel.len d l σ y ∧
    v = devC_val d l η lam rho (arcP d l σ x n) (arcP d l σ y k)}

/-- Prefix product of a finite edge word `e : Fin n → E d l` matching `run` in the statement. -/
def runL (d l n : ℕ) (e : Fin n → TorusModel.E d l) (j : ℕ) : Equiv.Perm (TorusModel.X d l) :=
  ((List.range j).map (fun r => if h : r < n then TorusModel.step d l (e ⟨r, h⟩) else 1)).reverse.prod

/-- Total product of a finite edge word `e : Fin n → E d l`. -/
def endpL (d l n : ℕ) (e : Fin n → TorusModel.E d l) : Equiv.Perm (TorusModel.X d l) :=
  runL d l n e n

/-- Existing-bridge deviation for a finite edge word `e : Fin n → E d l` and sets `A, B`. -/
def devH_val (d l : ℕ) (β η lam mix : ℝ) (n : ℕ) (e : Fin n → TorusModel.E d l)
    (A B : Finset (TorusModel.X d l)) : ℝ :=
  |(∑ j : Fin n,
      if (runL d l n e j.val)⁻¹ (e j).1 ∈ A ∧
          (runL d l n e j.val)⁻¹ (TorusModel.step d l (e j) (e j).1) ∈ B
      then (1 : ℝ) else 0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) -
    lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
    2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)|

/-- Uniform-over-all-arcs existing-bridge deviation for a finite edge word `e : Fin n → E d l`. -/
def arcDevH (d l : ℕ) (β η lam mix : ℝ) (n : ℕ) (e : Fin n → TorusModel.E d l) : ℝ :=
  sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ m k : ℕ,
    m ≤ TorusModel.len d l (endpL d l n e) x ∧ k ≤ TorusModel.len d l (endpL d l n e) y ∧
    v = devH_val d l β η lam mix n e (arcP d l (endpL d l n e) x m) (arcP d l (endpL d l n e) y k)}

section FiniteSupHelpers

lemma len_le_V (d l : ℕ) (σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) :
    TorusModel.len d l σ x ≤ TorusModel.V d l := by
  unfold TorusModel.len
  set L := (List.range (TorusModel.V d l + 1)).filter
    (fun j => decide (0 < j ∧ Nat.iterate (σ : TorusModel.X d l → TorusModel.X d l) j x = x))
  cases hL : L with
  | nil => simp
  | cons a tl =>
    simp only [List.headD_cons]
    have hmem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    have h1 := List.mem_range.mp (List.mem_filter.mp hmem).1
    omega

/-- Rewrite a cycle-arc `sSup` as a finite `Finset.sup'` over a fixed index finset. -/
lemma sSup_arc_eq_finset_sup' (d l : ℕ) (σ : Equiv.Perm (TorusModel.X d l))
    (F : Finset (TorusModel.X d l) → Finset (TorusModel.X d l) → ℝ)
    (hF_nn : ∀ A B, 0 ≤ F A B) :
    let idx : Finset ((TorusModel.X d l × TorusModel.X d l) × (Fin (TorusModel.V d l + 1) × Fin (TorusModel.V d l + 1))) :=
      Finset.univ
    let g : ((TorusModel.X d l × TorusModel.X d l) × (Fin (TorusModel.V d l + 1) × Fin (TorusModel.V d l + 1))) → ℝ :=
      fun p => if p.2.1.val ≤ TorusModel.len d l σ p.1.1 ∧ p.2.2.val ≤ TorusModel.len d l σ p.1.2
        then F (arcP d l σ p.1.1 p.2.1.val) (arcP d l σ p.1.2 p.2.2.val) else 0
    have hne : idx.Nonempty := ⟨((0, 0), (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)), Finset.mem_univ _⟩
    sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
      n ≤ TorusModel.len d l σ x ∧ k ≤ TorusModel.len d l σ y ∧
      v = F (arcP d l σ x n) (arcP d l σ y k)} = idx.sup' hne g := by
  intro idx g hne
  set S : Set ℝ := {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
    n ≤ TorusModel.len d l σ x ∧ k ≤ TorusModel.len d l σ y ∧
    v = F (arcP d l σ x n) (arcP d l σ y k)}
  have hSne : S.Nonempty := ⟨F (arcP d l σ 0 0) (arcP d l σ 0 0), 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨idx.sup' hne g, ?_⟩
    rintro v ⟨x, y, n, k, hn, hk, rfl⟩
    have hnV : n < TorusModel.V d l + 1 := Nat.lt_succ_of_le (hn.trans (len_le_V d l σ x))
    have hkV : k < TorusModel.V d l + 1 := Nat.lt_succ_of_le (hk.trans (len_le_V d l σ y))
    have hmem : ((x, y), (⟨n, hnV⟩, ⟨k, hkV⟩)) ∈ idx := Finset.mem_univ _
    have hle := Finset.le_sup' g hmem
    simpa only [g, hn, hk, and_self, ↓reduceIte] using hle
  apply le_antisymm
  · refine csSup_le hSne ?_
    rintro v ⟨x, y, n, k, hn, hk, rfl⟩
    have hnV : n < TorusModel.V d l + 1 := Nat.lt_succ_of_le (hn.trans (len_le_V d l σ x))
    have hkV : k < TorusModel.V d l + 1 := Nat.lt_succ_of_le (hk.trans (len_le_V d l σ y))
    have hle := Finset.le_sup' g (Finset.mem_univ ((x, y), (⟨n, hnV⟩, ⟨k, hkV⟩)))
    simpa only [g, hn, hk, and_self, ↓reduceIte] using hle
  · refine Finset.sup'_le hne g fun p _ => ?_
    dsimp only [g]
    split_ifs with h
    · exact le_csSup hSbdd ⟨p.1.1, p.1.2, p.2.1.val, p.2.2.val, h.1, h.2, rfl⟩
    · exact (hF_nn (arcP d l σ 0 0) (arcP d l σ 0 0)).trans
        (le_csSup hSbdd ⟨0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, rfl⟩)

lemma arcDevC_nonneg (d l : ℕ) (η lam rho : ℝ) (σ : Equiv.Perm (TorusModel.X d l)) :
    0 ≤ arcDevC d l η lam rho σ := by
  rw [arcDevC, sSup_arc_eq_finset_sup' d l σ (devC_val d l η lam rho) (fun _ _ => abs_nonneg _)]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((0, 0), (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩))))
  simp [devC_val]

lemma arcDevC_le (d l : ℕ) (hd : 0 < d) (η lam rho : ℝ) (σ : Equiv.Perm (TorusModel.X d l)) :
    arcDevC d l η lam rho σ ≤ 1 + |lam / η ^ 2| + |rho / η| := by
  rw [arcDevC, sSup_arc_eq_finset_sup' d l σ (devC_val d l η lam rho) (fun _ _ => abs_nonneg _)]
  refine Finset.sup'_le _ _ fun p _ => ?_
  split_ifs with h
  · unfold devC_val
    set A := arcP d l σ p.1.1 p.2.1.val
    set B := arcP d l σ p.1.2 p.2.2.val
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
    have h1 : |(∑ u : TorusModel.E d l, if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0) /
        ((d : ℝ) * (TorusModel.V d l : ℝ))| ≤ 1 := by
      have hnn : 0 ≤ ∑ u : TorusModel.E d l, if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [abs_of_nonneg (div_nonneg hnn (mul_pos hd_pos hV_pos).le), div_le_one (mul_pos hd_pos hV_pos)]
      calc ∑ u : TorusModel.E d l, (if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0)
          ≤ ∑ _u : TorusModel.E d l, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (d : ℝ) * (TorusModel.V d l : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            TorusModel.E, TorusModel.X, TorusModel.V, Fintype.card_prod, Fintype.card_pi,
            ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
          ring
    have hA : (A.card : ℝ) ≤ (TorusModel.V d l : ℝ) := by
      have := Finset.card_le_univ A
      have hcard : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
        simp [TorusModel.X, TorusModel.V, ZMod.card]
      exact_mod_cast this.trans_eq hcard
    have hB : (B.card : ℝ) ≤ (TorusModel.V d l : ℝ) := by
      have := Finset.card_le_univ B
      have hcard : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
        simp [TorusModel.X, TorusModel.V, ZMod.card]
      exact_mod_cast this.trans_eq hcard
    have hAB : ((A ∩ B).card : ℝ) ≤ (TorusModel.V d l : ℝ) := by
      exact le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hA
    have h2 : |lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤ |lam / η ^ 2| := by
      have hnn : 0 ≤ ((A.card : ℝ) * (B.card : ℝ)) / (TorusModel.V d l : ℝ) ^ 2 := by positivity
      rw [show lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
          (lam / η ^ 2) * (((A.card : ℝ) * (B.card : ℝ)) / (TorusModel.V d l : ℝ) ^ 2) by ring,
        abs_mul, abs_of_nonneg hnn]
      have hfrac : (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hV_pos)]; nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card]
      exact mul_le_of_le_one_right (abs_nonneg _) hfrac
    have h3 : |rho * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| ≤ |rho / η| := by
      have hnn : 0 ≤ ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) := by positivity
      rw [show rho * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η) =
          (rho / η) * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ)) by ring,
        abs_mul, abs_of_nonneg hnn]
      have hfrac : ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := (div_le_one hV_pos).mpr hAB
      exact mul_le_of_le_one_right (abs_nonneg _) hfrac
    have htri := abs_sub_le ((∑ u : TorusModel.E d l, if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0) /
        ((d : ℝ) * (TorusModel.V d l : ℝ)) - lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
      0 (rho * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η))
    have htri2 := abs_sub_le ((∑ u : TorusModel.E d l, if u.1 ∈ A ∧ TorusModel.step d l u u.1 ∈ B then (1 : ℝ) else 0) /
        ((d : ℝ) * (TorusModel.V d l : ℝ)))
      0 (lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
    rw [sub_zero, zero_sub, abs_neg] at htri htri2
    linarith
  · positivity

lemma arcDevH_nonneg (d l : ℕ) (β η lam mix : ℝ) (n : ℕ) (e : Fin n → TorusModel.E d l) :
    0 ≤ arcDevH d l β η lam mix n e := by
  rw [arcDevH, sSup_arc_eq_finset_sup' d l (endpL d l n e) (devH_val d l β η lam mix n e) (fun _ _ => abs_nonneg _)]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((0, 0), (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩))))
  simp [devH_val]

lemma arcDevH_le (d l : ℕ) (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (η lam mix : ℝ)
    (n : ℕ) (e : Fin n → TorusModel.E d l) :
    arcDevH d l β η lam mix n e ≤
      (n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) + |lam / η ^ 2| + 2 * |mix / η| := by
  rw [arcDevH, sSup_arc_eq_finset_sup' d l (endpL d l n e) (devH_val d l β η lam mix n e) (fun _ _ => abs_nonneg _)]
  refine Finset.sup'_le _ _ fun p _ => ?_
  split_ifs with h
  · unfold devH_val
    set A := arcP d l (endpL d l n e) p.1.1 p.2.1.val
    set B := arcP d l (endpL d l n e) p.1.2 p.2.2.val
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
    have hD_pos : 0 < β * (d : ℝ) * (TorusModel.V d l : ℝ) := by positivity
    have h1 : |(∑ j : Fin n,
        if (runL d l n e j.val)⁻¹ (e j).1 ∈ A ∧
            (runL d l n e j.val)⁻¹ (TorusModel.step d l (e j) (e j).1) ∈ B
        then (1 : ℝ) else 0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))| ≤
        (n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
      have hnn : 0 ≤ ∑ j : Fin n,
          if (runL d l n e j.val)⁻¹ (e j).1 ∈ A ∧
              (runL d l n e j.val)⁻¹ (TorusModel.step d l (e j) (e j).1) ∈ B
          then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [abs_of_nonneg (div_nonneg hnn hD_pos.le)]
      refine div_le_div_of_nonneg_right ?_ hD_pos.le
      calc _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    have hA : (A.card : ℝ) ≤ (TorusModel.V d l : ℝ) := by
      have hcard : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
        simp [TorusModel.X, TorusModel.V, ZMod.card]
      exact_mod_cast (Finset.card_le_univ A).trans_eq hcard
    have hB : (B.card : ℝ) ≤ (TorusModel.V d l : ℝ) := by
      have hcard : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
        simp [TorusModel.X, TorusModel.V, ZMod.card]
      exact_mod_cast (Finset.card_le_univ B).trans_eq hcard
    have hAB : ((A ∩ B).card : ℝ) ≤ (TorusModel.V d l : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hA
    have h2 : |lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤ |lam / η ^ 2| := by
      have hnn : 0 ≤ ((A.card : ℝ) * (B.card : ℝ)) / (TorusModel.V d l : ℝ) ^ 2 := by positivity
      rw [show lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
          (lam / η ^ 2) * (((A.card : ℝ) * (B.card : ℝ)) / (TorusModel.V d l : ℝ) ^ 2) by ring,
        abs_mul, abs_of_nonneg hnn]
      have hfrac : (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hV_pos)]; nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card]
      exact mul_le_of_le_one_right (abs_nonneg _) hfrac
    have h3 : |2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| ≤ 2 * |mix / η| := by
      have hnn : 0 ≤ ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) := by positivity
      rw [show 2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η) =
          (2 * (mix / η)) * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ)) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnn]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hV_pos).mpr hAB)
    have htri := abs_sub_le ((∑ j : Fin n,
          if (runL d l n e j.val)⁻¹ (e j).1 ∈ A ∧
              (runL d l n e j.val)⁻¹ (TorusModel.step d l (e j) (e j).1) ∈ B
          then (1 : ℝ) else 0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) -
        lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
      0 (2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η))
    have htri2 := abs_sub_le ((∑ j : Fin n,
          if (runL d l n e j.val)⁻¹ (e j).1 ∈ A ∧
              (runL d l n e j.val)⁻¹ (TorusModel.step d l (e j) (e j).1) ∈ B
          then (1 : ℝ) else 0) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)))
      0 (lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
    rw [sub_zero, zero_sub, abs_neg] at htri htri2
    linarith
  · have hD_pos : 0 < β * (d : ℝ) * (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
    positivity

end FiniteSupHelpers

section ConjugationAndArcs

lemma conj_iterate (α : Type*) (g σ : Equiv.Perm α) (k : ℕ) (x : α) :
    Nat.iterate (g * σ * g⁻¹ : α → α) k (g x) = g (Nat.iterate (σ : α → α) k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [Equiv.Perm.mul_apply]

lemma len_conj (d l : ℕ) (g σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) :
    TorusModel.len d l (g * σ * g⁻¹) (g x) = TorusModel.len d l σ x := by
  unfold TorusModel.len
  congr 1
  refine List.filter_congr fun j _ => ?_
  rw [conj_iterate]
  simp [g.injective.eq_iff]

lemma arcP_conj (d l : ℕ) (g σ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l) (n : ℕ) :
    arcP d l (g * σ * g⁻¹) (g x) n = (arcP d l σ x n).image g := by
  unfold arcP
  ext z
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Nat.iterate (σ : TorusModel.X d l → TorusModel.X d l) k x, ⟨k, hk, rfl⟩, (conj_iterate _ g σ k x).symm⟩
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, conj_iterate _ g σ k x⟩

lemma devC_val_image (d l : ℕ) (η lam rho : ℝ) (g : Equiv.Perm (TorusModel.X d l))
    (A B : Finset (TorusModel.X d l)) :
    |(∑ u : TorusModel.E d l,
        if g⁻¹ u.1 ∈ A ∧ g⁻¹ (TorusModel.step d l u u.1) ∈ B then (1 : ℝ) else 0) /
        ((d : ℝ) * (TorusModel.V d l : ℝ)) -
      lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
      rho * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| =
    devC_val d l η lam rho (A.image g) (B.image g) := by
  unfold devC_val
  have h1 : ∀ u : TorusModel.E d l,
      (g⁻¹ u.1 ∈ A ∧ g⁻¹ (TorusModel.step d l u u.1) ∈ B) ↔
      (u.1 ∈ A.image g ∧ TorusModel.step d l u u.1 ∈ B.image g) := fun u => by
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨Finset.mem_image.mpr ⟨g⁻¹ u.1, hA, by simp⟩, Finset.mem_image.mpr ⟨g⁻¹ _, hB, by simp⟩⟩
    · rintro ⟨hA, hB⟩
      rcases Finset.mem_image.mp hA with ⟨a, ha, hae⟩
      rcases Finset.mem_image.mp hB with ⟨b, hb, hbe⟩
      exact ⟨by rw [← hae]; simpa using ha, by rw [← hbe]; simpa using hb⟩
  have hsum : (∑ u : TorusModel.E d l,
        if g⁻¹ u.1 ∈ A ∧ g⁻¹ (TorusModel.step d l u u.1) ∈ B then (1 : ℝ) else 0) =
      (∑ u : TorusModel.E d l,
        if u.1 ∈ A.image g ∧ TorusModel.step d l u u.1 ∈ B.image g then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun u _ => by simp only [h1 u]
  have hA : (A.image g).card = A.card := Finset.card_image_of_injective A g.injective
  have hB : (B.image g).card = B.card := Finset.card_image_of_injective B g.injective
  have hAB : (A.image g ∩ B.image g).card = (A ∩ B).card := by
    rw [← Finset.image_inter _ _ g.injective, Finset.card_image_of_injective _ g.injective]
  rw [hsum, hA, hB, hAB]

lemma devC_val_le_arcDevC_conj (d l : ℕ) (η lam rho : ℝ)
    (g σ : Equiv.Perm (TorusModel.X d l)) (x y : TorusModel.X d l) (n k : ℕ)
    (hn : n ≤ TorusModel.len d l σ x) (hk : k ≤ TorusModel.len d l σ y) :
    |(∑ u : TorusModel.E d l,
        if g⁻¹ u.1 ∈ arcP d l σ x n ∧ g⁻¹ (TorusModel.step d l u u.1) ∈ arcP d l σ y k then (1 : ℝ) else 0) /
        ((d : ℝ) * (TorusModel.V d l : ℝ)) -
      lam / η ^ 2 * ((arcP d l σ x n).card : ℝ) * ((arcP d l σ y k).card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
      rho * ((((arcP d l σ x n ∩ arcP d l σ y k).card : ℝ) / (TorusModel.V d l : ℝ)) / η)| ≤
    arcDevC d l η lam rho (g * σ * g⁻¹) := by
  rw [devC_val_image, ← arcP_conj, ← arcP_conj]
  rw [arcDevC, sSup_arc_eq_finset_sup' d l (g * σ * g⁻¹) (devC_val d l η lam rho) (fun _ _ => abs_nonneg _)]
  have hn' : n ≤ TorusModel.len d l (g * σ * g⁻¹) (g x) := by rw [len_conj]; exact hn
  have hk' : k ≤ TorusModel.len d l (g * σ * g⁻¹) (g y) := by rw [len_conj]; exact hk
  have hnV : n < TorusModel.V d l + 1 := Nat.lt_succ_of_le (hn'.trans (len_le_V d l _ _))
  have hkV : k < TorusModel.V d l + 1 := Nat.lt_succ_of_le (hk'.trans (len_le_V d l _ _))
  have hle := Finset.le_sup'
    (fun p : (TorusModel.X d l × TorusModel.X d l) × (Fin (TorusModel.V d l + 1) × Fin (TorusModel.V d l + 1)) =>
      if p.2.1.val ≤ TorusModel.len d l (g * σ * g⁻¹) p.1.1 ∧ p.2.2.val ≤ TorusModel.len d l (g * σ * g⁻¹) p.1.2
      then devC_val d l η lam rho (arcP d l (g * σ * g⁻¹) p.1.1 p.2.1.val) (arcP d l (g * σ * g⁻¹) p.1.2 p.2.2.val) else 0)
    (Finset.mem_univ ((g x, g y), (⟨n, hnV⟩, ⟨k, hkV⟩)))
  simpa only [hn', hk', and_self, ↓reduceIte] using hle

end ConjugationAndArcs

section MainReduction

/-- Exact integral formula for any nonnegative polynomially-bounded word functional under `(W0, ρ)`. -/
theorem integral_word_eq_seqAvg {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (Φ : (n : ℕ) → (Fin n → TorusModel.E d l) → ℝ)
    (hΦ_nn : ∀ n f, 0 ≤ Φ n f)
    {C_bnd : ℝ} (hC_nn : 0 ≤ C_bnd) (hΦ_le : ∀ n f, Φ n f ≤ C_bnd * (1 + (n : ℝ) ^ 2)) :
    let F : W0 → ℝ := fun w => Φ (N w) (fun j => e w j.val)
    Integrable F ρ ∧ ∫ w, F w ∂ρ = PoissonInsertion.seqAvg d l β Φ := by
  intro F
  let cyl : (p : Σ n : ℕ, Fin n → TorusModel.E d l) → Set W0 :=
    fun p => {w | N w = p.1 ∧ ∀ j : Fin p.1, e w j.val = p.2 j}
  have hcyl_meas : ∀ p, MeasurableSet (cyl p) := fun p =>
    (poisson_word_law hd hβ ρ N e t hOrd hMeas hPoiss p.1 p.2).1
  have hcyl_prob : ∀ p, (ρ (cyl p)).toReal =
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * β ^ p.1 / (p.1.factorial : ℝ) := fun p =>
    (poisson_word_law hd hβ ρ N e t hOrd hMeas hPoiss p.1 p.2).2
  have hcyl_disj : Pairwise fun p q : Σ n : ℕ, Fin n → TorusModel.E d l => Disjoint (cyl p) (cyl q) := by
    intro p q hpq
    rw [Set.disjoint_left]; intro w hp hq
    apply hpq
    rcases p with ⟨n₁, f₁⟩; rcases q with ⟨n₂, f₂⟩
    have hn : n₁ = n₂ := hp.1.symm.trans hq.1
    subst hn
    exact Sigma.ext rfl (heq_of_eq (funext fun j => (hp.2 j).symm.trans (hq.2 j)))
  have hcyl_univ : (⋃ p : Σ n : ℕ, Fin n → TorusModel.E d l, cyl p) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨N w, fun j => e w j.val⟩, rfl, fun _ => rfl⟩
  -- Measurability of `F`: preimage of any set is a countable union of `cyl p`!
  have hF_meas : Measurable F := by
    intro s _
    have hpre : F ⁻¹' s = ⋃ p : Σ n : ℕ, Fin n → TorusModel.E d l, if Φ p.1 p.2 ∈ s then cyl p else ∅ := by
      ext w; simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hw
        refine ⟨⟨N w, fun j => e w j.val⟩, ?_⟩
        rw [ite_eq_left hw]; exact ⟨rfl, fun _ => rfl⟩
      · rintro ⟨p, hp⟩
        by_cases hmem : Φ p.1 p.2 ∈ s
        · rw [ite_eq_left hmem] at hp
          rcases p with ⟨n, f⟩
          rcases hp with ⟨hN, hf⟩
          have hFeq : F w = Φ n f := by
            dsimp only [F]; cases hN; congr 1; funext j; exact hf j
          rwa [hFeq]
        · rw [ite_eq_right hmem] at hp; exact False.elim hp
    rw [hpre]
    exact MeasurableSet.iUnion fun p => by split_ifs; exact hcyl_meas p; exact MeasurableSet.empty
  -- Summability of the Poisson series `∑' n, β^n / n! * ∑ f, Φ n f`:
  have hcardE : (Fintype.card (TorusModel.E d l) : ℝ) = (d : ℝ) * (TorusModel.V d l : ℝ) := by
    simp only [TorusModel.E, TorusModel.X, TorusModel.V, Fintype.card_prod, Fintype.card_pi,
      ZMod.card, Finset.prod_const, Finset.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    ring
  have hSumm_dom : Summable (fun n : ℕ =>
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (β ^ n / (n.factorial : ℝ)) *
        (((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * (C_bnd * (1 + (n : ℝ) ^ 2)))) := by
    let Λ : ℝ := (d : ℝ) * (TorusModel.V d l : ℝ) * β
    have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
    have hlin_all : ∀ k : ℕ, 2 * (k : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ k := fun k => by
      induction k with
      | zero => norm_num
      | succ k ihk =>
        rw [pow_succ]; push_cast
        have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        linarith
    have hpow2 : ∀ n : ℕ, (1 + (n : ℝ) ^ 2) ≤ 3 * (2 : ℝ) ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ (2 : ℝ) m]; push_cast
        have hlin := hlin_all m
        have hexp : 1 + ((m : ℝ) + 1) ^ 2 = (1 + (m : ℝ) ^ 2) + (2 * (m : ℝ) + 1) := by ring
        linarith
    have hmaj : Summable (fun n : ℕ =>
        Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (3 * C_bnd) * ((2 * Λ) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (2 * Λ)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hmaj
    have h1 : β ^ n / (n.factorial : ℝ) * (((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * (C_bnd * (1 + (n : ℝ) ^ 2))) =
        (Λ ^ n / (n.factorial : ℝ)) * (C_bnd * (1 + (n : ℝ) ^ 2)) := by
      dsimp only [Λ]; rw [mul_pow]; ring
    have h2 : (2 * Λ) ^ n / (n.factorial : ℝ) = (2 : ℝ) ^ n * (Λ ^ n / (n.factorial : ℝ)) := by
      rw [mul_pow]; ring
    rw [mul_assoc, h1, h2]
    have hle : C_bnd * (1 + (n : ℝ) ^ 2) ≤ (3 * C_bnd) * (2 : ℝ) ^ n := by
      have := hpow2 n; nlinarith
    have hfac_nn : 0 ≤ Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (Λ ^ n / (n.factorial : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hle hfac_nn]
  -- Compute the `lintegral` via countable disjoint partition `cyl p`:
  have hF_nn : ∀ w, 0 ≤ F w := fun w => hΦ_nn (N w) (fun j => e w j.val)
  have hlint : ∫⁻ w, ENNReal.ofReal (F w) ∂ρ =
      ∑' p : Σ n : ℕ, Fin n → TorusModel.E d l, ENNReal.ofReal (Φ p.1 p.2) * ρ (cyl p) := by
    rw [← setLIntegral_univ, ← hcyl_univ, lintegral_iUnion hcyl_meas hcyl_disj]
    refine tsum_congr fun p => ?_
    have hconst : ∀ w ∈ cyl p, ENNReal.ofReal (F w) = ENNReal.ofReal (Φ p.1 p.2) := fun w hw => by
      rcases p with ⟨n, f⟩; rcases hw with ⟨hN, hf⟩
      congr 1; dsimp only [F]; cases hN; congr 1; funext j; exact hf j
    rw [setLIntegral_congr_fun (hcyl_meas p) hconst, setLIntegral_const]
  -- Bound the `tsum` over `p` by grouping by `n = p.1`:
  have hterm_eq : ∀ p : Σ n : ℕ, Fin n → TorusModel.E d l,
      ENNReal.ofReal (Φ p.1 p.2) * ρ (cyl p) =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
        (β ^ p.1 / (p.1.factorial : ℝ)) * Φ p.1 p.2) := fun p => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (cyl p)), hcyl_prob p,
      ← ENNReal.ofReal_mul (hΦ_nn p.1 p.2)]
    congr 1; ring
  have hsum_n_le : ∀ n : ℕ,
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (β ^ n / (n.factorial : ℝ)) *
        ∑ f : Fin n → TorusModel.E d l, Φ n f ≤
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (β ^ n / (n.factorial : ℝ)) *
        (((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * (C_bnd * (1 + (n : ℝ) ^ 2))) := fun n => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ f : Fin n → TorusModel.E d l, Φ n f
        ≤ ∑ _f : Fin n → TorusModel.E d l, (C_bnd * (1 + (n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun f _ => hΦ_le n f
      _ = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * (C_bnd * (1 + (n : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
            Nat.cast_pow, hcardE]
  have hSumm_n : Summable (fun n : ℕ =>
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (β ^ n / (n.factorial : ℝ)) *
        ∑ f : Fin n → TorusModel.E d l, Φ n f) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => hΦ_nn n f))
      hsum_n_le hSumm_dom
  have hlint_eq : ∫⁻ w, ENNReal.ofReal (F w) ∂ρ =
      ENNReal.ofReal (PoissonInsertion.seqAvg d l β Φ) := by
    rw [hlint]
    simp_rw [hterm_eq]
    rw [tsum_sigma']
    have hinner : ∀ n : ℕ,
        (∑' f : Fin n → TorusModel.E d l,
          ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
            (β ^ n / (n.factorial : ℝ)) * Φ n f)) =
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (β ^ n / (n.factorial : ℝ)) * ∑ f : Fin n → TorusModel.E d l, Φ n f) := fun n => by
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun f _ => mul_nonneg (by positivity) (hΦ_nn n f)),
        ← Finset.mul_sum]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => hΦ_nn n f)) hSumm_n]
    congr 1
    unfold PoissonInsertion.seqAvg
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by ring
  have hF_int : Integrable F ρ := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF_nn) hF_meas.aestronglyMeasurable,
    hlint_eq, ENNReal.toReal_ofReal]
  unfold PoissonInsertion.seqAvg
  exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => hΦ_nn n f))

/-- Conjugated endpoint `σ_s w = run(N_left s w) * endp w * (run(N_left s w))⁻¹` has exact law `TorusModel.avg d l β`. -/
theorem integral_conj_endp_eq_avg {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    {s : ℝ} (hs0 : 0 < s) (hsβ : s < β)
    (F : Equiv.Perm (TorusModel.X d l) → ℝ) (hF_nn : ∀ σ, 0 ≤ F σ) :
    let run := fun w n => ((List.range n).map (fun j => TorusModel.step d l (e w j))).reverse.prod
    let nL := fun w => ((Finset.range (N w)).filter (fun k => t w k ≤ s)).card
    let σs := fun w => run w (nL w) * run w (N w) * (run w (nL w))⁻¹
    Integrable (fun w => F (σs w)) ρ ∧ ∫ w, F (σs w) ∂ρ = TorusModel.avg d l β F := by
  intro run nL σs
  -- Partition `W0` by `p : Σ n₁ n₂, (Fin n₁ → E) × (Fin n₂ → E)` via `poisson_two_interval_law`:
  let idxT := Σ (n₁ : ℕ), Σ (n₂ : ℕ), (Fin n₁ → TorusModel.E d l) × (Fin n₂ → TorusModel.E d l)
  let cyl : idxT → Set W0 := fun p =>
    {w | N w = p.1 + p.2.1 ∧
      (∀ j : Fin p.1, t w j.val ≤ s ∧ e w j.val = p.2.2.1 j) ∧
      (∀ j : Fin p.2.1, s < t w (p.1 + j.val) ∧ e w (p.1 + j.val) = p.2.2.2 j)}
  have hcyl_meas : ∀ p, MeasurableSet (cyl p) := fun p =>
    (poisson_two_interval_law hd hβ ρ N e t hOrd hMeas hPoiss hs0 hsβ p.1 p.2.1 p.2.2.1 p.2.2.2).1
  have hcyl_prob : ∀ p, (ρ (cyl p)).toReal =
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
        (s ^ p.1 / (p.1.factorial : ℝ)) * ((β - s) ^ p.2.1 / (p.2.1.factorial : ℝ)) := fun p =>
    (poisson_two_interval_law hd hβ ρ N e t hOrd hMeas hPoiss hs0 hsβ p.1 p.2.1 p.2.2.1 p.2.2.2).2
  have hcyl_disj : Pairwise fun p q : idxT => Disjoint (cyl p) (cyl q) := by
    intro p q hpq
    rw [Set.disjoint_left]; intro w hp hq
    apply hpq
    rcases p with ⟨n₁, n₂, f₁, f₂⟩; rcases q with ⟨m₁, m₂, g₁, g₂⟩
    have hN1 : N w = n₁ + n₂ := hp.1
    have hN2 : N w = m₁ + m₂ := hq.1
    have hn1 : n₁ = m₁ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn2_pos : 0 < n₂ := by omega
        have ha := (hp.2.2 ⟨0, hn2_pos⟩).1; simp only [add_zero] at ha
        have hb := (hq.2.1 ⟨n₁, hlt⟩).1; linarith
      · have hm2_pos : 0 < m₂ := by omega
        have ha := (hq.2.2 ⟨0, hm2_pos⟩).1; simp only [add_zero] at ha
        have hb := (hp.2.1 ⟨m₁, hgt⟩).1; linarith
    subst hn1
    have hn2 : n₂ = m₂ := by omega
    subst hn2
    have hf1 : f₁ = g₁ := funext fun j => (hp.2.1 j).2.symm.trans (hq.2.1 j).2
    have hf2 : f₂ = g₂ := funext fun j => (hp.2.2 j).2.symm.trans (hq.2.2 j).2
    subst hf1; subst hf2; rfl
  have hcyl_univ : (⋃ p : idxT, cyl p) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let m := nL w
    have hm_le : m ≤ N w := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N w))
    refine ⟨⟨m, N w - m, (fun j => e w j.val, fun j => e w (m + j.val))⟩, by dsimp only; omega, fun j => ?_, fun j => ?_⟩
    · refine ⟨?_, rfl⟩
      have hjlt : j.val < m := j.isLt
      by_contra hgt
      have hsub : (Finset.range (N w)).filter (fun k => t w k ≤ s) ⊆ Finset.range j.val := fun k hk => by
        rcases Finset.mem_filter.mp hk with ⟨hkN, hkt⟩
        refine Finset.mem_range.mpr ?_
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
        · linarith
        · have := (hOrd w k (Finset.mem_range.mp hkN)).2.2 j.val hlt; linarith
      have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range j.val)
      dsimp only [m, nL] at hjlt; omega
    · refine ⟨?_, rfl⟩
      have hjlt : j.val < N w - m := j.isLt
      by_contra hle
      have hsub : Finset.range (m + j.val + 1) ⊆ (Finset.range (N w)).filter (fun k => t w k ≤ s) := fun k hk => by
        have hklt := Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hklt) with rfl | hlt
        · exact not_lt.mp hle
        · exact le_trans ((hOrd w (m + j.val) (by omega)).2.2 k hlt).le (not_lt.mp hle)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc; dsimp only [m, nL] at hc; omega
  -- On `cyl ⟨n₁, n₂, f₁, f₂⟩`, `σs w` is the exact permutation `endpL n₁ f₁ * endpL n₂ f₂`:
  have hσs_val : ∀ (p : idxT) (w : W0), w ∈ cyl p →
      σs w = endpL d l p.1 p.2.2.1 * endpL d l p.2.1 p.2.2.2 := by
    intro p w hw
    rcases p with ⟨n₁, n₂, f₁, f₂⟩
    rcases hw with ⟨hN, h1, h2⟩
    have hnL : nL w = n₁ := by
      have hfilt : (Finset.range (N w)).filter (fun k => t w k ≤ s) = Finset.range n₁ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkN, hkt⟩
          by_contra hge
          have hN' : N w = n₁ + n₂ := hN
          have hlt2 : k - n₁ < n₂ := by omega
          have hgt := (h2 ⟨k - n₁, hlt2⟩).1
          rw [show n₁ + (k - n₁) = k by omega] at hgt; linarith
        · intro hk1
          have hN' : N w = n₁ + n₂ := hN
          exact ⟨by omega, (h1 ⟨k, hk1⟩).1⟩
      dsimp only [nL]; rw [hfilt, Finset.card_range]
    have hrun1 : run w n₁ = endpL d l n₁ f₁ := by
      dsimp only [run, endpL, runL]
      congr 2; refine List.map_congr_left fun r hr => ?_
      have hr1 := List.mem_range.mp hr
      rw [dite_eq_left hr1, (h1 ⟨r, hr1⟩).2]
    have hrun_tot : run w (n₁ + n₂) = endpL d l n₂ f₂ * endpL d l n₁ f₁ := by
      dsimp only [run]
      rw [List.range_add, List.map_append, List.reverse_append, List.prod_append]
      have h2_eq : (((List.range n₂).map (n₁ + ·)).map (fun j => TorusModel.step d l (e w j))).reverse.prod =
          endpL d l n₂ f₂ := by
        dsimp only [endpL, runL]
        rw [List.map_map]
        congr 2; refine List.map_congr_left fun r hr => ?_
        have hr2 := List.mem_range.mp hr
        simp only [Function.comp_apply, dite_eq_left hr2, (h2 ⟨r, hr2⟩).2]
      rw [h2_eq, ← hrun1]
    dsimp only [σs]; rw [hnL, hN, hrun1, hrun_tot]
    group
  -- Measurability & integrability of `fun w => F (σs w)`:
  have hF_meas : Measurable (fun w => F (σs w)) := by
    intro S _
    have hpre : (fun w => F (σs w)) ⁻¹' S =
        ⋃ p : idxT, if F (endpL d l p.1 p.2.2.1 * endpL d l p.2.1 p.2.2.2) ∈ S then cyl p else ∅ := by
      ext w; simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hw
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcyl_univ.symm ▸ Set.mem_univ w)
        refine ⟨p, ?_⟩
        rw [← hσs_val p w hp, ite_eq_left hw]; exact hp
      · rintro ⟨p, hp⟩
        by_cases hm : F (endpL d l p.1 p.2.2.1 * endpL d l p.2.1 p.2.2.2) ∈ S
        · rw [ite_eq_left hm] at hp; rwa [hσs_val p w hp]
        · rw [ite_eq_right hm] at hp; exact False.elim hp
    rw [hpre]
    exact MeasurableSet.iUnion fun p => by split_ifs; exact hcyl_meas p; exact MeasurableSet.empty
  -- `F` is bounded since `Equiv.Perm (X d l)` is finite:
  let B : ℝ := Finset.univ.sup' ⟨1, Finset.mem_univ _⟩ F
  have hF_le : ∀ σ, F σ ≤ B := fun σ => Finset.le_sup' F (Finset.mem_univ σ)
  have hF_int : Integrable (fun w => F (σs w)) ρ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hF_nn _)]; exact hF_le _)
  refine ⟨hF_int, ?_⟩
  -- Key algebraic identity: for fixed `n₁, n₂`, `∑ f₁ f₂, F (endpL n₁ f₁ * endpL n₂ f₂) = ∑ g : Fin (n₁+n₂) → E, F (net (n₁+n₂) g)`!
  have hsum_prod : ∀ n₁ n₂ : ℕ,
      (∑ f₁ : Fin n₁ → TorusModel.E d l, ∑ f₂ : Fin n₂ → TorusModel.E d l,
        F (endpL d l n₁ f₁ * endpL d l n₂ f₂)) =
      ∑ g : Fin (n₁ + n₂) → TorusModel.E d l, F (TorusModel.net d l (n₁ + n₂) g) := by
    intro n₁ n₂
    have hendp_rev : ∀ (m : ℕ) (f : Fin m → TorusModel.E d l),
        endpL d l m f = TorusModel.net d l m (fun i => f i.rev) := fun m f => by
      unfold endpL runL TorusModel.net
      have h1 : (List.range m).map (fun r => if h : r < m then TorusModel.step d l (f ⟨r, h⟩) else 1) =
          (List.finRange m).map (fun i => TorusModel.step d l (f i)) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_map, List.length_range] at hi1
          simp [hi1, List.getElem_finRange]
      rw [h1, ← List.map_reverse]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_finRange] at hi2
        simp only [List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
        congr 1; congr 1; apply Fin.ext; simp [Fin.rev]; omega
    simp_rw [hendp_rev]
    let eConcat : ((Fin n₁ → TorusModel.E d l) × (Fin n₂ → TorusModel.E d l)) ≃
        (Fin (n₁ + n₂) → TorusModel.E d l) :=
      { toFun := fun p i => if h : i.val < n₁ then p.1 (Fin.rev ⟨i.val, h⟩) else p.2 (Fin.rev ⟨i.val - n₁, by omega⟩)
        invFun := fun g => (fun j => g ⟨j.rev.val, by omega⟩, fun j => g ⟨n₁ + j.rev.val, by omega⟩)
        left_inv := fun ⟨f₁, f₂⟩ => by
          refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · have hlt : j.rev.val < n₁ := j.rev.isLt
            dsimp only; rw [dite_eq_left hlt]
            have heq : (⟨j.rev.val, hlt⟩ : Fin n₁) = j.rev := Fin.eta _ _
            rw [heq, Fin.rev_rev]
          · have hnot : ¬ (n₁ + j.rev.val < n₁) := by omega
            dsimp only; rw [dite_eq_right hnot]
            have heq : (⟨n₁ + j.rev.val - n₁, by omega⟩ : Fin n₂) = j.rev := Fin.ext (by dsimp only; omega)
            rw [heq, Fin.rev_rev]
        right_inv := fun g => funext fun i => by
          dsimp only
          by_cases h : i.val < n₁
          · rw [dite_eq_left h]
            congr 1; apply Fin.ext; simp [Fin.rev_rev]
          · rw [dite_eq_right h]
            congr 1; apply Fin.ext; simp only [Fin.rev_rev]; omega }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eConcat _ _ fun ⟨f₁, f₂⟩ => ?_
    congr 1
    unfold TorusModel.net
    rw [← List.prod_append]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi2
      by_cases hi : i < n₁
      · rw [List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_map, List.getElem_finRange, eConcat, Equiv.coe_fn_mk, Fin.val_cast]
        rw [dite_eq_left hi]; rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_finRange, eConcat, Equiv.coe_fn_mk,
          List.length_map, List.length_finRange, Fin.val_cast]
        rw [dite_eq_right hi]; rfl
  -- Evaluate `∫ w, F (σs w) ∂ρ` via `lintegral`:
  have hlint : ∫⁻ w, ENNReal.ofReal (F (σs w)) ∂ρ =
      ENNReal.ofReal (TorusModel.avg d l β F) := by
    rw [← setLIntegral_univ, ← hcyl_univ, lintegral_iUnion hcyl_meas hcyl_disj]
    have hconst : ∀ p : idxT, ∫⁻ w in cyl p, ENNReal.ofReal (F (σs w)) ∂ρ =
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (s ^ p.1 / (p.1.factorial : ℝ)) * ((β - s) ^ p.2.1 / (p.2.1.factorial : ℝ)) *
          F (endpL d l p.1 p.2.2.1 * endpL d l p.2.1 p.2.2.2)) := fun p => by
      have hcf : ∀ w ∈ cyl p, ENNReal.ofReal (F (σs w)) =
          ENNReal.ofReal (F (endpL d l p.1 p.2.2.1 * endpL d l p.2.1 p.2.2.2)) := fun w hw => by
        rw [hσs_val p w hw]
      rw [setLIntegral_congr_fun (hcyl_meas p) hcf, setLIntegral_const,
        ← ENNReal.ofReal_toReal (measure_ne_top ρ (cyl p)), hcyl_prob p, ← ENNReal.ofReal_mul (hF_nn _)]
      congr 1; ring
    simp_rw [hconst]
    rw [tsum_sigma']
    have hinner1 : ∀ n₁ : ℕ,
        (∑' q : Σ n₂ : ℕ, (Fin n₁ → TorusModel.E d l) × (Fin n₂ → TorusModel.E d l),
          ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
            (s ^ n₁ / (n₁.factorial : ℝ)) * ((β - s) ^ q.1 / (q.1.factorial : ℝ)) *
            F (endpL d l n₁ q.2.1 * endpL d l q.1 q.2.2))) =
        ∑' n₂ : ℕ, ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (s ^ n₁ / (n₁.factorial : ℝ)) * ((β - s) ^ n₂ / (n₂.factorial : ℝ)) *
          ∑ g : Fin (n₁ + n₂) → TorusModel.E d l, F (TorusModel.net d l (n₁ + n₂) g)) := fun n₁ => by
      rw [tsum_sigma']
      refine tsum_congr fun n₂ => ?_
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (by positivity) (hF_nn _)),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [hsum_prod n₁ n₂]
    simp_rw [hinner1]
    -- Re-index `∑' n₁, ∑' n₂` by total `n = n₁ + n₂`:
    let aTerm (n₁ n₂ : ℕ) : ENNReal :=
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
        (s ^ n₁ / (n₁.factorial : ℝ)) * ((β - s) ^ n₂ / (n₂.factorial : ℝ)) *
        ∑ g : Fin (n₁ + n₂) → TorusModel.E d l, F (TorusModel.net d l (n₁ + n₂) g))
    have hdiag : (∑' n₁ : ℕ, ∑' n₂ : ℕ, aTerm n₁ n₂) =
        ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1), aTerm m (n - m) := by
      rw [← tsum_prod' (f := fun q : ℕ × ℕ => aTerm q.1 q.2)]
      let eAntidiag : (Σ n : ℕ, Fin (n + 1)) ≃ (ℕ × ℕ) :=
        { toFun := fun p => (p.2.val, p.1 - p.2.val)
          invFun := fun q => ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
          left_inv := fun ⟨n, m⟩ => by
            have hsum : m.val + (n - m.val) = n := by have := m.isLt; omega
            refine Sigma.ext hsum ((Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl)
          right_inv := fun ⟨a, b⟩ => by ext <;> simp }
      rw [← Equiv.tsum_eq eAntidiag (fun q : ℕ × ℕ => aTerm q.1 q.2), tsum_sigma']
      refine tsum_congr fun n => ?_
      dsimp only [eAntidiag, Equiv.coe_fn_mk]
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun m => aTerm m (n - m))]
    change (∑' n₁ : ℕ, ∑' n₂ : ℕ, aTerm n₁ n₂) = _
    rw [hdiag]
    have hrow : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), aTerm m (n - m)) =
        ENNReal.ofReal (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (β ^ n / (n.factorial : ℝ) * ∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g))) := fun n => by
      dsimp only [aTerm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF_nn _))]
      congr 1
      have hterm : ∀ m ∈ Finset.range (n + 1),
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
            (s ^ m / (m.factorial : ℝ)) * ((β - s) ^ (n - m) / ((n - m).factorial : ℝ)) *
            (∑ g : Fin (m + (n - m)) → TorusModel.E d l, F (TorusModel.net d l (m + (n - m)) g)) =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) / (n.factorial : ℝ) *
            (∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g)) *
            ((n.choose m : ℝ) * s ^ m * (β - s) ^ (n - m)) := fun m hm => by
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsum_eq : (∑ g : Fin (m + (n - m)) → TorusModel.E d l, F (TorusModel.net d l (m + (n - m)) g)) =
            ∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g) := by
          have hgen : ∀ k : ℕ, k = n → (∑ g : Fin k → TorusModel.E d l, F (TorusModel.net d l k g)) =
              ∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g) := fun k hk => by subst hk; rfl
          exact hgen (m + (n - m)) (Nat.add_sub_of_le hmn)
        rw [hsum_eq]
        have hch : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) = (n.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
        have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1, h2, h3]
        rw [← hch]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbin : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * s ^ m * (β - s) ^ (n - m) = β ^ n := by
        have hb := add_pow s (β - s) n
        rw [add_sub_cancel] at hb
        rw [hb]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hbin]; ring
    simp_rw [hrow]
    have hSumm_avg : Summable (fun n : ℕ =>
        Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (β ^ n / (n.factorial : ℝ) * ∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g))) := by
      have hcardE : (Fintype.card (TorusModel.E d l) : ℝ) = (d : ℝ) * (TorusModel.V d l : ℝ) := by
        simp only [TorusModel.E, TorusModel.X, TorusModel.V, Fintype.card_prod, Fintype.card_pi,
          ZMod.card, Finset.prod_const, Finset.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]; ring
      have hB_nn : 0 ≤ max B 0 := le_max_right _ _
      have hmaj : Summable (fun n : ℕ =>
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * max B 0 *
            (((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ n / (n.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial _).mul_left _
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF_nn _))) (fun n => ?_) hmaj
      have hsum_le : ∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g) ≤
          ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * max B 0 := by
        calc _ ≤ ∑ _g : Fin n → TorusModel.E d l, max B 0 :=
              Finset.sum_le_sum fun g _ => (hF_le _).trans (le_max_left _ _)
          _ = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * max B 0 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
                Nat.cast_pow, hcardE]
      calc Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
            (β ^ n / (n.factorial : ℝ) * ∑ g : Fin n → TorusModel.E d l, F (TorusModel.net d l n g))
          ≤ Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
            (β ^ n / (n.factorial : ℝ) * (((d : ℝ) * (TorusModel.V d l : ℝ)) ^ n * max B 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
        _ = Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * max B 0 *
            (((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF_nn _))) hSumm_avg]
    congr 1; unfold TorusModel.avg; rw [tsum_mul_left]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => hF_nn _) hF_meas.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal]
  unfold TorusModel.avg
  exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF_nn _))

/-- Pointwise Riemann-slice comparison for a piecewise-constant convex combination on `(0, β]`. -/
private lemma riemann_convex_le_slices {β B : ℝ} (hβ : 0 < β) (hB : 0 ≤ B)
    (N : ℕ) (t : ℕ → ℝ) (hOrd : ∀ k, k < N → 0 < t k ∧ t k ≤ β ∧ ∀ j, j < k → t j < t k)
    (f : ℕ → ℝ) (hf_nn : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ B)
    {M : ℕ} (hM : 0 < M) :
    let Δ : ℕ → ℝ := fun j => (if j = N then β else t j) - (if j = 0 then 0 else t (j - 1))
    let s : Fin M → ℝ := fun m => ((2 * m.val + 1 : ℕ) : ℝ) * β / (2 * (M : ℝ))
    let nL : Fin M → ℕ := fun m => ((Finset.range N).filter (fun k => t k ≤ s m)).card
    ∑ j ∈ Finset.range (N + 1), (Δ j / β) * f j ≤
      (1 / (M : ℝ)) * ∑ m : Fin M, f (nL m) + B * (N : ℝ) / (M : ℝ) := by
  intro Δ s nL
  let u : ℕ → ℝ := fun j => if j = 0 then 0 else if j ≤ N then t (j - 1) else β
  have hu_eq : ∀ j ∈ Finset.range (N + 1), Δ j = u (j + 1) - u j := fun j hj => by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [Δ, u]
    by_cases h0 : j = 0 <;> by_cases hN : j = N
    · rw [h0] at hN ⊢; rw [← hN]; simp
    · rw [h0] at hN ⊢; have h1 : 1 ≤ N := by omega
      simp [hN, h1]
    · rw [hN] at h0 ⊢; have h1 : ¬ (N + 1 ≤ N) := by omega
      simp [h0, h1]
    · have h1 : j + 1 ≤ N := by omega
      simp [h0, hN, h1, hjN]
  have hu_mono : ∀ j ≤ N, u j ≤ u (j + 1) := fun j hj => by
    dsimp only [u]
    by_cases h0 : j = 0
    · rw [h0]; by_cases hN : 1 ≤ N
      · simp only [↓reduceIte, hN, Nat.sub_self]; exact (hOrd 0 (by omega)).1.le
      · simp only [↓reduceIte, hN]; exact hβ.le
    · by_cases hN : j + 1 ≤ N
      · simp only [h0, ↓reduceIte, hj, Nat.add_eq_zero_iff, one_ne_zero, and_false, hN, Nat.add_sub_cancel]
        exact ((hOrd j (by omega)).2.2 (j - 1) (by omega)).le
      · have hjEq : j = N := by omega
        rw [hjEq] at h0 hN ⊢
        simp only [h0, ↓reduceIte, le_refl, Nat.add_eq_zero_iff, one_ne_zero, and_false, hN]
        exact (hOrd (N - 1) (by omega)).2.1
  let a : ℕ → ℝ := fun m => (m : ℝ) * β / (M : ℝ)
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Overlap length of `[u j, u (j+1)]` with `[a m, a (m+1)]`:
  let c (m : Fin M) (j : ℕ) : ℝ := max 0 (min (u (j + 1)) (a (m.val + 1)) - max (u j) (a m.val))
  have hc_nn : ∀ m j, 0 ≤ c m j := fun _ _ => le_max_left _ _
  -- Telescoping sum over `m : Fin M`: `∑ m, c m j = u (j + 1) - u j`:
  have hsum_m : ∀ j ∈ Finset.range (N + 1), ∑ m : Fin M, c m j = u (j + 1) - u j := fun j hj => by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle_u : u j ≤ u (j + 1) := hu_mono j hjN
    have hu0 : 0 ≤ u j := by
      dsimp only [u]; by_cases h0 : j = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, hjN]; exact (hOrd (j - 1) (by omega)).1.le
    have huβ : u (j + 1) ≤ β := by
      dsimp only [u]; by_cases h1 : j + 1 ≤ N
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1, Nat.add_sub_cancel]
        exact (hOrd j (by omega)).2.1
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1]; exact le_rfl
    have hclamp : ∀ m : Fin M,
        c m j = min (u (j + 1)) (max (u j) (a (m.val + 1))) - min (u (j + 1)) (max (u j) (a m.val)) := fun m => by
      have ha_le : a m.val ≤ a (m.val + 1) := by
        dsimp only [a]; apply div_le_div_of_nonneg_right _ hMp.le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m.val) hβ.le
      dsimp only [c]
      rcases le_total (u (j + 1)) (a m.val) with h1 | h1
      · rw [min_eq_left (h1.trans ha_le), max_eq_right (hle_u.trans h1),
            max_eq_right (hle_u.trans (h1.trans ha_le)), min_eq_left (h1.trans ha_le), min_eq_left h1, sub_self, max_eq_left (by linarith)]
      · rcases le_total (a (m.val + 1)) (u j) with h2 | h2
        · rw [min_eq_right (h2.trans hle_u), max_eq_left (ha_le.trans h2), max_eq_left (by linarith),
              max_eq_left h2, min_eq_right hle_u, sub_self]
        · have hmax1 : max (u j) (a (m.val + 1)) = a (m.val + 1) := max_eq_right h2
          have hmin2 : min (u (j + 1)) (max (u j) (a m.val)) = max (u j) (a m.val) :=
            min_eq_right (max_le hle_u h1)
          rw [hmax1, hmin2, max_eq_right]
          exact sub_nonneg.mpr (le_min (max_le hle_u h1) (max_le h2 ha_le))
    simp_rw [hclamp]
    rw [Fin.sum_univ_eq_sum_range (fun m => min (u (j + 1)) (max (u j) (a (m + 1))) - min (u (j + 1)) (max (u j) (a m))),
      Finset.sum_range_sub (fun m => min (u (j + 1)) (max (u j) (a m)))]
    have ha0 : a 0 = 0 := by simp [a]
    have haM : a M = β := by dsimp only [a]; exact mul_div_cancel_left₀ β hMp.ne'
    rw [ha0, haM, max_eq_left hu0, min_eq_right hle_u, max_eq_right (hle_u.trans huβ), min_eq_left huβ]
  -- Telescoping sum over `j ≤ N`: `∑ j, c m j = β / M`:
  have hsum_j : ∀ m : Fin M, ∑ j ∈ Finset.range (N + 1), c m j = β / (M : ℝ) := fun m => by
    have ha_le : a m.val ≤ a (m.val + 1) := by
      dsimp only [a]; apply div_le_div_of_nonneg_right _ hMp.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m.val) hβ.le
    have ha0 : 0 ≤ a m.val := by dsimp only [a]; positivity
    have haβ : a (m.val + 1) ≤ β := by
      dsimp only [a]; rw [div_le_iff₀ hMp]
      have : ((m.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
      nlinarith
    have hclamp : ∀ j ∈ Finset.range (N + 1),
        c m j = min (a (m.val + 1)) (max (a m.val) (u (j + 1))) - min (a (m.val + 1)) (max (a m.val) (u j)) := fun j hj => by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hle_u : u j ≤ u (j + 1) := hu_mono j hjN
      dsimp only [c]
      rcases le_total (a (m.val + 1)) (u j) with h1 | h1
      · rw [min_eq_right (h1.trans hle_u), max_eq_left (ha_le.trans h1), max_eq_left (by linarith),
            max_eq_right (ha_le.trans (h1.trans hle_u)), min_eq_left (h1.trans hle_u),
            max_eq_right (ha_le.trans h1), min_eq_left h1, sub_self]
      · rcases le_total (u (j + 1)) (a m.val) with h2 | h2
        · rw [min_eq_left (h2.trans ha_le), max_eq_right (hle_u.trans h2), max_eq_left (by linarith),
              max_eq_left h2, max_eq_left (hle_u.trans h2), sub_self]
        · have hmax1 : max (a m.val) (u (j + 1)) = u (j + 1) := max_eq_right h2
          have hmin2 : min (a (m.val + 1)) (max (a m.val) (u j)) = max (a m.val) (u j) :=
            min_eq_right (max_le ha_le h1)
          rw [hmax1, hmin2, max_comm (a m.val) (u j), min_comm (a (m.val + 1)) (u (j + 1)), max_eq_right]
          exact sub_nonneg.mpr (le_min (max_le hle_u h2) (max_le h1 ha_le))
    rw [Finset.sum_congr rfl hclamp, Finset.sum_range_sub (fun j => min (a (m.val + 1)) (max (a m.val) (u j)))]
    have hu0 : u 0 = 0 := by simp [u]
    have huN1 : u (N + 1) = β := by simp [u]
    rw [hu0, huN1, max_eq_left ha0, min_eq_right ha_le, max_eq_right (ha_le.trans haβ), min_eq_left haβ]
    dsimp only [a]; push_cast; ring
  -- Rewrite LHS as `∑ m : Fin M, ∑ j ≤ N, (c m j / β) * f j`:
  have hrewrite : ∑ j ∈ Finset.range (N + 1), (Δ j / β) * f j =
      ∑ m : Fin M, ∑ j ∈ Finset.range (N + 1), (c m j / β) * f j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, hsum_m j hj, hu_eq j hj]
  rw [hrewrite]
  -- Classify slices `m : Fin M` into quiet (no bell in `(a m, a (m+1)]`) vs noisy (≥ 1 bell):
  let noisy : Finset (Fin M) := Finset.univ.filter (fun m => ∃ k < N, a m.val < t k ∧ t k ≤ a (m.val + 1))
  have hnoisy_card : noisy.card ≤ N := by
    have hmap : ∀ m ∈ noisy, ∃ k ∈ Finset.range N, a m.val < t k ∧ t k ≤ a (m.val + 1) := fun m hm => by
      rcases (Finset.mem_filter.mp hm).2 with ⟨k, hkN, h1, h2⟩
      exact ⟨k, Finset.mem_range.mpr hkN, h1, h2⟩
    let φ : Fin M → ℕ := fun m => if h : m ∈ noisy then Classical.choose (hmap m h) else 0
    have hφ_mem : ∀ m ∈ noisy, φ m ∈ Finset.range N := fun m hm => by
      dsimp only [φ]; rw [dite_eq_left hm]; exact (Classical.choose_spec (hmap m hm)).1
    have hφ_inj : Set.InjOn φ noisy := fun m₁ hm₁ m₂ hm₂ heq => by
      have h1 := (Classical.choose_spec (hmap m₁ hm₁)).2
      have h2 := (Classical.choose_spec (hmap m₂ hm₂)).2
      have hφ1 : φ m₁ = Classical.choose (hmap m₁ hm₁) := dite_eq_left hm₁
      have hφ2 : φ m₂ = Classical.choose (hmap m₂ hm₂) := dite_eq_left hm₂
      rw [← hφ1] at h1; rw [← hφ2, ← heq] at h2
      by_contra hne
      exact Set.disjoint_left.mp (subSlice_disjoint 0 β hβ hM hne)
        (by simpa [subSlice, a] using h1) (by simpa [subSlice, a] using h2)
    calc noisy.card = (noisy.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ (Finset.range N).card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
      _ = N := Finset.card_range N
  -- Bound each slice `m : Fin M`:
  have hslice : ∀ m : Fin M,
      ∑ j ∈ Finset.range (N + 1), (c m j / β) * f j ≤
        (1 / (M : ℝ)) * f (nL m) + (if m ∈ noisy then B / (M : ℝ) else 0) := fun m => by
    by_cases hm : m ∈ noisy
    · rw [ite_eq_left hm]
      have h1 : ∑ j ∈ Finset.range (N + 1), (c m j / β) * f j ≤ B / (M : ℝ) := by
        calc _ ≤ ∑ j ∈ Finset.range (N + 1), (c m j / β) * B :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf_le j) (div_nonneg (hc_nn m j) hβ.le)
          _ = (∑ j ∈ Finset.range (N + 1), c m j) / β * B := by rw [← Finset.sum_mul, ← Finset.sum_div]
          _ = (β / (M : ℝ)) / β * B := by rw [hsum_j m]
          _ = B / (M : ℝ) := by field_simp [hβ.ne', hMp.ne']
      have h2 : 0 ≤ (1 / (M : ℝ)) * f (nL m) := mul_nonneg (by positivity) (hf_nn _)
      linarith
    · rw [ite_eq_right hm, add_zero]
      -- Quiet slice: NO bell in `(a m, a (m + 1)]`, so `c m j = 0` for all `j ≠ nL m`!
      have hquiet : ∀ k < N, t k ≤ a m.val ∨ a (m.val + 1) < t k := fun k hkN => by
        by_contra h
        push Not at h
        exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, k, hkN, h.1, h.2⟩)
      have hs_in : a m.val < s m ∧ s m < a (m.val + 1) := by
        dsimp only [a, s]; constructor
        · rw [div_lt_div_iff₀ hMp (by positivity)]
          push_cast; nlinarith
        · rw [div_lt_div_iff₀ (by positivity) hMp]
          push_cast; nlinarith
      -- Therefore `t k ≤ s m ↔ t k ≤ a m.val`, and `nL m ≤ N`:
      have hnL_le : nL m ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
      have hfilt_eq : (Finset.range N).filter (fun k => t k ≤ s m) = Finset.range (nL m) := by
        have hdown : ∀ k₁ k₂, k₁ < k₂ → k₂ < N → t k₂ ≤ s m → t k₁ ≤ s m := fun k₁ k₂ hlt hk2 h2 =>
          le_trans ((hOrd k₂ hk2).2.2 k₁ hlt).le h2
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkN, hkt⟩
          have hsub : Finset.range (k + 1) ⊆ (Finset.range N).filter (fun r => t r ≤ s m) := fun r hr => by
            have hrlt := Finset.mem_range.mp hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrlt) with rfl | hlt
            · exact hkt
            · exact hdown r k hlt hkN hkt
          have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; dsimp only [nL]; omega
        · intro hkm
          refine ⟨by omega, ?_⟩
          by_contra hgt
          have hsub : (Finset.range N).filter (fun r => t r ≤ s m) ⊆ Finset.range k := fun r hr => by
            rcases Finset.mem_filter.mp hr with ⟨hrN, hrt⟩
            refine Finset.mem_range.mpr ?_
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
            · exact hgt hrt
            · exact hgt (hdown k r hlt (Finset.mem_range.mp hrN) hrt)
          have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
          dsimp only [nL] at hkm; omega
      have hu_lo : u (nL m) ≤ a m.val := by
        dsimp only [u]; by_cases h0 : nL m = 0
        · simp only [h0, ↓reduceIte]; dsimp only [a]; positivity
        · simp only [h0, ↓reduceIte, hnL_le]
          have hmem : nL m - 1 ∈ Finset.range (nL m) := Finset.mem_range.mpr (by omega)
          rw [← hfilt_eq] at hmem
          have hle := (Finset.mem_filter.mp hmem).2
          rcases hquiet (nL m - 1) (by omega) with hq | hq
          · exact hq
          · linarith
      have hu_hi : a (m.val + 1) ≤ u (nL m + 1) := by
        dsimp only [u]; by_cases h1 : nL m + 1 ≤ N
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1, Nat.add_sub_cancel]
          have hnot : nL m ∉ (Finset.range N).filter (fun k => t k ≤ s m) := by
            rw [hfilt_eq]; exact Finset.notMem_range_self
          have hgt : s m < t (nL m) := lt_of_not_ge fun hle => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
          rcases hquiet (nL m) (by omega) with hq | hq
          · linarith
          · exact hq.le
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1]
          dsimp only [a]; rw [div_le_iff₀ hMp]
          have : ((m.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
          nlinarith
      have hc_zero : ∀ j ∈ Finset.range (N + 1), j ≠ nL m → c m j = 0 := fun j hj hne => by
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hmono_iter : ∀ p q, p ≤ q → q ≤ N + 1 → u p ≤ u q := fun p q hpq hqN => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
          induction k with
          | zero => simp
          | succ k ih => exact (ih (by omega) (by omega)).trans (hu_mono (p + k) (by omega))
        dsimp only [c]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : u (j + 1) ≤ u (nL m) := hmono_iter (j + 1) (nL m) hlt (by omega)
          have h2 : min (u (j + 1)) (a (m.val + 1)) ≤ a m.val := (min_le_left _ _).trans (h1.trans hu_lo)
          have h3 : a m.val ≤ max (u j) (a m.val) := le_max_right _ _
          exact max_eq_left (by linarith)
        · have h1 : u (nL m + 1) ≤ u j := hmono_iter (nL m + 1) j hgt (by omega)
          have h2 : a (m.val + 1) ≤ max (u j) (a m.val) := (hu_hi.trans h1).trans (le_max_left _ _)
          have h3 : min (u (j + 1)) (a (m.val + 1)) ≤ a (m.val + 1) := min_le_right _ _
          exact max_eq_left (by linarith)
      have hc_val : c m (nL m) = β / (M : ℝ) := by
        have h1 := hsum_j m
        rw [Finset.sum_eq_single (nL m) (fun j hj hne => hc_zero j hj hne)
          (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnL_le)) hnot)] at h1
        exact h1
      rw [Finset.sum_eq_single (nL m) (fun j hj hne => by rw [hc_zero j hj hne, zero_div, zero_mul])
        (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnL_le)) hnot), hc_val]
      have : β / (M : ℝ) / β * f (nL m) = (1 / (M : ℝ)) * f (nL m) := by field_simp [hβ.ne', hMp.ne']
      rw [this]
  calc ∑ m : Fin M, ∑ j ∈ Finset.range (N + 1), (c m j / β) * f j
      ≤ ∑ m : Fin M, ((1 / (M : ℝ)) * f (nL m) + (if m ∈ noisy then B / (M : ℝ) else 0)) :=
        Finset.sum_le_sum fun m _ => hslice m
    _ = (1 / (M : ℝ)) * ∑ m : Fin M, f (nL m) + (noisy.card : ℝ) * (B / (M : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (M : ℝ)) * ∑ m : Fin M, f (nL m) + B * (N : ℝ) / (M : ℝ) := by
        have hle : (noisy.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnoisy_card
        have hmul : (noisy.card : ℝ) * (B / (M : ℝ)) ≤ (N : ℝ) * (B / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        linarith [show (N : ℝ) * (B / (M : ℝ)) = B * (N : ℝ) / (M : ℝ) by ring]

/-- Helper: measurability of the arc-supremum deviation squared on `(W0, ρ)`. -/
private lemma measurable_dev_sup_sq {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (η lam rho mix : ℝ)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ)) :
    let run := fun w n => ((List.range n).map (fun j => TorusModel.step d l (e w j))).reverse.prod
    let endp := fun w => run w (N w)
    let arc := fun w (x : TorusModel.X d l) (n : ℕ) =>
      (Finset.range n).image (fun k => Nat.iterate (endp w : TorusModel.X d l → TorusModel.X d l) k x)
    let test := fun w (A B : Finset (TorusModel.X d l)) (j : ℕ) (u : TorusModel.E d l) =>
      let R := (run w j)⁻¹
      if R u.1 ∈ A ∧ R (TorusModel.step d l u u.1) ∈ B then (1 : ℝ) else 0
    let dev := fun w (A B : Finset (TorusModel.X d l)) =>
      let D := β * (d : ℝ) * (TorusModel.V d l : ℝ)
      let Δ := fun j : ℕ => (if j = N w then β else t w j) - (if j = 0 then 0 else t w (j - 1))
      let C := (∑ j ∈ Finset.range (N w + 1), Δ j * ∑ u, test w A B j u) / D
      let H := (∑ j ∈ Finset.range (N w), test w A B j (e w j)) / D
      let base := lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
      let diag := ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η
      |C - base - rho * diag| + |H - base - 2 * mix * diag|
    Measurable (fun w => (sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
      n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
      v = dev w (arc w x n) (arc w y k)}) ^ 2) := by
  intro run endp arc test dev
  let S_dev (w : W0) : ℝ :=
    sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
      n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
      v = dev w (arc w x n) (arc w y k)}
  have hN_meas : Measurable N := by
    have hEq : N = fun w => ∑ u : TorusModel.E d l, ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 β)).card := by
      funext w
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (TorusModel.E d l)) : Set (TorusModel.E d l))
          (fun u => (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 β)) :=
        fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
          hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1)
      have hbi : (Finset.univ.biUnion fun u : TorusModel.E d l =>
          (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 β)).card =
          ∑ u : TorusModel.E d l, ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 β)).card :=
        Finset.card_biUnion hdisj
      rw [← hbi]
      have hEqS : (Finset.univ.biUnion fun u : TorusModel.E d l =>
          (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 β)) = Finset.range (N w) := by
        ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, hk, _, _⟩ => hk, fun hk => ⟨e w k, hk, rfl, (hOrd w k hk).1, (hOrd w k hk).2.1⟩⟩
      rw [hEqS, Finset.card_range]
    rw [hEq]
    exact Finset.measurable_sum _ fun u _ => by convert hMeas u (Set.Ioc 0 β) measurableSet_Ioc
  have ht_meas : ∀ j : ℕ, Measurable (fun w => if j < N w then t w j else 0) := fun j => by
    refine measurable_of_Iic fun r => ?_
    have hset : (fun w => if j < N w then t w j else 0) ⁻¹' Set.Iic r =
        ({w | j < N w} ∩ {w | j + 1 ≤ ∑ u : TorusModel.E d l,
          ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 r)).card}) ∪
        ({w | ¬ (j < N w)} ∩ if (0 : ℝ) ≤ r then Set.univ else ∅) := by
      ext w; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hj : j < N w
      · simp only [hj, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (TorusModel.E d l)) : Set (TorusModel.E d l))
            (fun u => (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 r)) :=
          fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
            hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1)
        have hcard : (∑ u : TorusModel.E d l,
            ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 r)).card) =
            ((Finset.range (N w)).filter (fun k => t w k ≤ r)).card := by
          have hbi : (Finset.univ.biUnion fun u : TorusModel.E d l =>
              (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 r)).card =
              ∑ u : TorusModel.E d l, ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 r)).card :=
            Finset.card_biUnion hdisj
          rw [← hbi]
          congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Set.mem_Ioc, Finset.mem_range]
          exact ⟨fun ⟨_, hk, _, _, htr⟩ => ⟨hk, htr⟩, fun ⟨hk, htr⟩ => ⟨e w k, hk, rfl, (hOrd w k hk).1, htr⟩⟩
        rw [hcard]
        constructor
        · intro htr
          have hsub : Finset.range (j + 1) ⊆ (Finset.range (N w)).filter (fun k => t w k ≤ r) := fun k hk => by
            have hklt := Finset.mem_range.mp hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hklt) with rfl | hlt
            · exact htr
            · exact le_trans ((hOrd w j hj).2.2 k hlt).le htr
          exact (Finset.card_range (j + 1)).symm.trans_le (Finset.card_le_card hsub)
        · intro hge
          by_contra hgt
          have hsub : (Finset.range (N w)).filter (fun k => t w k ≤ r) ⊆ Finset.range j := fun k hk => by
            rcases Finset.mem_filter.mp hk with ⟨hkN, hkt⟩
            refine Finset.mem_range.mpr ?_
            by_contra hkge
            rcases eq_or_lt_of_le (not_lt.mp hkge) with rfl | hlt
            · exact hgt hkt
            · exact hgt (le_trans ((hOrd w k (Finset.mem_range.mp hkN)).2.2 j hlt).le hkt)
          have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
          omega
      · simp only [hj, ↓reduceIte, not_false_eq_true, false_and, false_or, true_and]
        split_ifs with h0 <;> simp [h0]
    rw [hset]
    refine MeasurableSet.union (MeasurableSet.inter (hN_meas (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | j < n})) ?_)
      (MeasurableSet.inter (hN_meas (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | ¬ j < n})) (by split_ifs <;> simp))
    have hm : Measurable (fun w => ∑ u : TorusModel.E d l,
        ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ Set.Ioc 0 r)).card) :=
      Finset.measurable_sum _ fun u _ => by convert hMeas u (Set.Ioc 0 r) measurableSet_Ioc
    exact hm (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | j + 1 ≤ n})
  have hmeas_sup' : ∀ {α : Type} (s : Finset α) (hs : s.Nonempty) (F : α → W0 → ℝ),
      (∀ a ∈ s, Measurable (F a)) → Measurable (fun w => s.sup' hs (fun a => F a w)) := by
    intro α s hs F hF
    induction s using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · have heq : (fun w => (insert a s).sup' hs (fun x => F x w)) =
            fun w => F a w ⊔ s.sup' hs' (fun x => F x w) := funext fun w => Finset.sup'_insert (H := hs') _
        rw [heq]
        exact (hF a (Finset.mem_insert_self a s)).max (ih hs' fun x hx => hF x (Finset.mem_insert_of_mem hx))
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst hsempty
        have heq : (fun w => (insert a (∅ : Finset α)).sup' hs (fun x => F x w)) = F a :=
          funext fun w => Finset.sup'_singleton (f := fun x => F x w)
        rw [heq]; exact hF a (Finset.mem_singleton_self a)
  have hS_m : Measurable S_dev := by
    let cyl : (p : Σ n : ℕ, Fin n → TorusModel.E d l) → Set W0 :=
      fun p => {w | N w = p.1 ∧ ∀ j : Fin p.1, e w j.val = p.2 j}
    have hcyl_m : ∀ p, MeasurableSet (cyl p) := fun p =>
      (poisson_word_law hd hβ ρ N e t hOrd hMeas hPoiss p.1 p.2).1
    have hcyl_u : (⋃ p : Σ n : ℕ, Fin n → TorusModel.E d l, cyl p) = Set.univ := by
      ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨⟨N w, fun j => e w j.val⟩, rfl, fun _ => rfl⟩
    intro s hs
    rw [show S_dev ⁻¹' s = ⋃ p : Σ n : ℕ, Fin n → TorusModel.E d l, (cyl p ∩ S_dev ⁻¹' s) by
      rw [← Set.iUnion_inter, hcyl_u, Set.univ_inter]]
    refine MeasurableSet.iUnion fun ⟨n, f⟩ => ?_
    let g_cyl (w : W0) : ℝ :=
      (Finset.univ : Finset ((TorusModel.X d l × TorusModel.X d l) × (Fin (TorusModel.V d l + 1) × Fin (TorusModel.V d l + 1)))).sup'
        ⟨((0, 0), (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)), Finset.mem_univ _⟩
        (fun q =>
          if q.2.1.val ≤ TorusModel.len d l (endpL d l n f) q.1.1 ∧
              q.2.2.val ≤ TorusModel.len d l (endpL d l n f) q.1.2 then
            let A := arcP d l (endpL d l n f) q.1.1 q.2.1.val
            let B := arcP d l (endpL d l n f) q.1.2 q.2.2.val
            let D := β * (d : ℝ) * (TorusModel.V d l : ℝ)
            let t' : ℕ → ℝ := fun k => if k < n then (if k < N w then t w k else 0) else 0
            let Δ' : ℕ → ℝ := fun j => (if j = n then β else t' j) - (if j = 0 then 0 else t' (j - 1))
            let C' := (∑ j ∈ Finset.range (n + 1), Δ' j *
              ∑ u : TorusModel.E d l, if (runL d l n f j)⁻¹ u.1 ∈ A ∧ (runL d l n f j)⁻¹ (TorusModel.step d l u u.1) ∈ B then (1 : ℝ) else 0) / D
            let H' := (∑ j : Fin n,
              if (runL d l n f j.val)⁻¹ (f j).1 ∈ A ∧ (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) ∈ B then (1 : ℝ) else 0) / D
            let base := lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
            let diag := ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η
            |C' - base - rho * diag| + |H' - base - 2 * mix * diag|
          else 0)
    have hg_meas : Measurable g_cyl := by
      refine hmeas_sup' _ _ _ fun q _ => ?_
      by_cases hq : q.2.1.val ≤ TorusModel.len d l (endpL d l n f) q.1.1 ∧
          q.2.2.val ≤ TorusModel.len d l (endpL d l n f) q.1.2
      · simp only [hq, and_self, ↓reduceIte]
        refine Measurable.add (Measurable.abs (Measurable.sub (Measurable.sub (Measurable.div_const ?_ _) measurable_const) measurable_const)) measurable_const
        have ht1_m : ∀ j : ℕ, Measurable (fun w => if j = n then β else if j < n then if j < N w then t w j else 0 else 0) := fun j => by
          by_cases h1 : j = n
          · have : (fun w => if j = n then β else if j < n then if j < N w then t w j else 0 else 0) = fun _ => β :=
              funext fun _ => by simp [h1]
            rw [this]; exact measurable_const
          · by_cases h2 : j < n
            · have : (fun w => if j = n then β else if j < n then if j < N w then t w j else 0 else 0) =
                  fun w => if j < N w then t w j else 0 := funext fun _ => by simp [h1, h2]
              rw [this]; exact ht_meas j
            · have : (fun w => if j = n then β else if j < n then if j < N w then t w j else 0 else 0) =
                  fun _ => 0 := funext fun _ => by simp [h1, h2]
              rw [this]; exact measurable_const
        have ht2_m : ∀ j : ℕ, Measurable (fun w => if j = 0 then 0 else if j - 1 < n then if j - 1 < N w then t w (j - 1) else 0 else 0) := fun j => by
          by_cases h1 : j = 0
          · have : (fun w => if j = 0 then 0 else if j - 1 < n then if j - 1 < N w then t w (j - 1) else 0 else 0) =
                fun _ => 0 := funext fun _ => by simp [h1]
            rw [this]; exact measurable_const
          · by_cases h2 : j - 1 < n
            · have : (fun w => if j = 0 then 0 else if j - 1 < n then if j - 1 < N w then t w (j - 1) else 0 else 0) =
                  fun w => if j - 1 < N w then t w (j - 1) else 0 := funext fun _ => by simp [h1, h2]
              rw [this]; exact ht_meas (j - 1)
            · have : (fun w => if j = 0 then 0 else if j - 1 < n then if j - 1 < N w then t w (j - 1) else 0 else 0) =
                  fun _ => 0 := funext fun _ => by simp [h1, h2]
              rw [this]; exact measurable_const
        have hsum_m : Measurable (fun w => ∑ j ∈ Finset.range (n + 1),
            ((if j = n then β else if j < n then if j < N w then t w j else 0 else 0) -
              (if j = 0 then 0 else if j - 1 < n then if j - 1 < N w then t w (j - 1) else 0 else 0)) *
              ∑ u : TorusModel.E d l,
                if (runL d l n f j)⁻¹ u.1 ∈ arcP d l (endpL d l n f) q.1.1 q.2.1.val ∧
                    (runL d l n f j)⁻¹ (TorusModel.step d l u u.1) ∈ arcP d l (endpL d l n f) q.1.2 q.2.2.val
                then (1 : ℝ) else 0) :=
          Finset.measurable_sum _ fun j _ => Measurable.mul_const ((ht1_m j).sub (ht2_m j)) _
        exact hsum_m
      · simp only [hq, ↓reduceIte]; exact measurable_const
    have hg_eq : ∀ w ∈ cyl ⟨n, f⟩, S_dev w = g_cyl w := fun w hw => by
      rcases hw with ⟨hN, hf⟩
      have hendp : endp w = endpL d l n f := by
        dsimp only [endp, run, endpL, runL]; rw [hN]
        congr 2; refine List.map_congr_left fun r hr => ?_
        have hrn := List.mem_range.mp hr
        rw [dite_eq_left hrn, hf ⟨r, hrn⟩]
      have hrun : ∀ j ≤ n, run w j = runL d l n f j := fun j hjn => by
        dsimp only [run, runL]
        congr 2; refine List.map_congr_left fun r hr => ?_
        have hrn : r < n := lt_of_lt_of_le (List.mem_range.mp hr) hjn
        rw [dite_eq_left hrn, hf ⟨r, hrn⟩]
      have hS_rw : S_dev w = sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
          n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
          v = dev w (arcP d l (endp w) x n) (arcP d l (endp w) y k)} := rfl
      rw [hS_rw, sSup_arc_eq_finset_sup' d l (endp w) (dev w) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
      dsimp only [g_cyl]
      refine Finset.sup'_congr _ rfl fun q _ => ?_
      rw [hendp]
      split_ifs with hq
      · dsimp only [dev, test, arc]
        rw [hN]
        have hCeq : (∑ j ∈ Finset.range (n + 1),
            ((if j = n then β else t w j) - (if j = 0 then 0 else t w (j - 1))) *
              ∑ u : TorusModel.E d l,
                if (run w j)⁻¹ u.1 ∈ arcP d l (endpL d l n f) q.1.1 q.2.1.val ∧
                    (run w j)⁻¹ (TorusModel.step d l u u.1) ∈ arcP d l (endpL d l n f) q.1.2 q.2.2.val
                then (1 : ℝ) else 0) =
          (∑ j ∈ Finset.range (n + 1),
            ((if j = n then β else if j < n then (if j < N w then t w j else 0) else 0) -
              (if j = 0 then 0 else if j - 1 < n then (if j - 1 < N w then t w (j - 1) else 0) else 0)) *
              ∑ u : TorusModel.E d l,
                if (runL d l n f j)⁻¹ u.1 ∈ arcP d l (endpL d l n f) q.1.1 q.2.1.val ∧
                    (runL d l n f j)⁻¹ (TorusModel.step d l u u.1) ∈ arcP d l (endpL d l n f) q.1.2 q.2.2.val
                then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hrun j hjn]
          congr 1; congr 1
          · by_cases h1 : j = n
            · simp [h1]
            · have h2 : j < n := by omega
              simp [h1, h2, hN]
          · by_cases h1 : j = 0
            · simp [h1]
            · have h2 : j - 1 < n := by omega
              simp [h1, h2, hN]
        have hHeq : (∑ j ∈ Finset.range n,
            if (run w j)⁻¹ (e w j).1 ∈ arcP d l (endpL d l n f) q.1.1 q.2.1.val ∧
                (run w j)⁻¹ (TorusModel.step d l (e w j) (e w j).1) ∈ arcP d l (endpL d l n f) q.1.2 q.2.2.val
            then (1 : ℝ) else 0) =
          (∑ j : Fin n,
            if (runL d l n f j.val)⁻¹ (f j).1 ∈ arcP d l (endpL d l n f) q.1.1 q.2.1.val ∧
                (runL d l n f j.val)⁻¹ (TorusModel.step d l (f j) (f j).1) ∈ arcP d l (endpL d l n f) q.1.2 q.2.2.val
            then (1 : ℝ) else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hrun j.val j.isLt.le, hf j]
        dsimp only [arcP] at hCeq hHeq ⊢
        rw [hCeq, hHeq, hN]
      · rfl
    have heq_set : cyl ⟨n, f⟩ ∩ S_dev ⁻¹' s = cyl ⟨n, f⟩ ∩ g_cyl ⁻¹' s := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hw, hs'⟩ => ⟨hw, hg_eq w hw ▸ hs'⟩, fun ⟨hw, hs'⟩ => ⟨hw, (hg_eq w hw).symm ▸ hs'⟩⟩
    rw [heq_set]
    exact (hcyl_m ⟨n, f⟩).inter (hg_meas hs)
  exact hS_m.pow_const 2

/-- Master reduction theorem of Module 1: bounds the continuous-time mean-square supremum over all
    arc pairs in the exact problem statement by `2 * avg(arcDevC^2) + 2 * seqAvg(arcDevH^2)`. -/
theorem integral_dev_sup_sq_le {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (η lam rho mix : ℝ)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ)) :
    let run := fun w n => ((List.range n).map (fun j => TorusModel.step d l (e w j))).reverse.prod
    let endp := fun w => run w (N w)
    let arc := fun w (x : TorusModel.X d l) (n : ℕ) =>
      (Finset.range n).image (fun k => Nat.iterate (endp w : TorusModel.X d l → TorusModel.X d l) k x)
    let test := fun w (A B : Finset (TorusModel.X d l)) (j : ℕ) (u : TorusModel.E d l) =>
      let R := (run w j)⁻¹
      if R u.1 ∈ A ∧ R (TorusModel.step d l u u.1) ∈ B then (1 : ℝ) else 0
    let dev := fun w (A B : Finset (TorusModel.X d l)) =>
      let D := β * (d : ℝ) * (TorusModel.V d l : ℝ)
      let Δ := fun j : ℕ => (if j = N w then β else t w j) - (if j = 0 then 0 else t w (j - 1))
      let C := (∑ j ∈ Finset.range (N w + 1), Δ j * ∑ u, test w A B j u) / D
      let H := (∑ j ∈ Finset.range (N w), test w A B j (e w j)) / D
      let base := lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
      let diag := ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η
      |C - base - rho * diag| + |H - base - 2 * mix * diag|
    ∫ w, (sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
      n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
      v = dev w (arc w x n) (arc w y k)}) ^ 2 ∂ρ ≤
    2 * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) +
    2 * PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2) := by
  intro run endp arc test dev
  let B_C : ℝ := 1 + |lam / η ^ 2| + |rho / η|
  have hBC_nn : 0 ≤ B_C := by dsimp only [B_C]; positivity
  -- Pointwise domination for every `w` and `M ≥ 1`:
  let sPt (M : ℕ) (m : Fin M) : ℝ := ((2 * m.val + 1 : ℕ) : ℝ) * β / (2 * (M : ℝ))
  let nLM (M : ℕ) (m : Fin M) (w : W0) : ℕ := ((Finset.range (N w)).filter (fun k => t w k ≤ sPt M m)).card
  let σsM (M : ℕ) (m : Fin M) (w : W0) : Equiv.Perm (TorusModel.X d l) :=
    run w (nLM M m w) * endp w * (run w (nLM M m w))⁻¹
  let S_dev (w : W0) : ℝ :=
    sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
      n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
      v = dev w (arc w x n) (arc w y k)}
  let H_word (w : W0) : ℝ := arcDevH d l β η lam mix (N w) (fun j => e w j.val)
  have hpt_le : ∀ {M : ℕ} (hM : 0 < M) (w : W0),
      (S_dev w) ^ 2 ≤
        2 * ((1 / (M : ℝ)) * ∑ m : Fin M, (arcDevC d l η lam rho (σsM M m w)) ^ 2 +
             B_C ^ 2 * (N w : ℝ) / (M : ℝ)) +
        2 * (H_word w) ^ 2 := by
    intro M hM w
    let Δ : ℕ → ℝ := fun j => (if j = N w then β else t w j) - (if j = 0 then 0 else t w (j - 1))
    let σj : ℕ → Equiv.Perm (TorusModel.X d l) := fun j => run w j * endp w * (run w j)⁻¹
    have hΔ_nn : ∀ j ∈ Finset.range (N w + 1), 0 ≤ Δ j := fun j hj => by
      have hjN : j ≤ N w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [Δ]; split_ifs with h1 h2 h2
      · linarith
      · exact sub_nonneg.mpr (hOrd w (j - 1) (by omega)).2.1
      · exact sub_nonneg.mpr (hOrd w j (by omega)).1.le
      · exact sub_nonneg.mpr ((hOrd w j (by omega)).2.2 (j - 1) (by omega)).le
    have hΔ_sum : ∑ j ∈ Finset.range (N w + 1), Δ j = β := by
      let u : ℕ → ℝ := fun j => if j = 0 then 0 else if j ≤ N w then t w (j - 1) else β
      have heq : ∀ j ∈ Finset.range (N w + 1), Δ j = u (j + 1) - u j := fun j hj => by
        have hjN : j ≤ N w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [Δ, u]
        by_cases h0 : j = 0 <;> by_cases hN : j = N w
        · rw [h0] at hN ⊢; rw [← hN]; simp
        · rw [h0] at hN ⊢; have h1 : 1 ≤ N w := by omega
          simp [hN, h1]
        · rw [hN] at h0 ⊢; have h1 : ¬ (N w + 1 ≤ N w) := by omega
          simp [h0, h1]
        · have h1 : j + 1 ≤ N w := by omega
          simp [h0, hN, h1, hjN]
      rw [Finset.sum_congr rfl heq, Finset.sum_range_sub u]
      have hu0 : u 0 = 0 := by simp [u]
      have huN : u (N w + 1) = β := by simp [u]
      rw [huN, hu0, sub_zero]
    -- Bound `S_dev w ≤ (∑ j, (Δ j / β) * arcDevC (σj j)) + H_word w`:
    have hS_le : S_dev w ≤ (∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j)) + H_word w := by
      have hS_rw : S_dev w = sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
          n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
          v = dev w (arcP d l (endp w) x n) (arcP d l (endp w) y k)} := rfl
      rw [hS_rw, sSup_arc_eq_finset_sup' d l (endp w) (dev w) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine Finset.sup'_le _ _ fun p _ => ?_
      split_ifs with hp
      · dsimp only [dev]
        set A := arcP d l (endp w) p.1.1 p.2.1.val
        set B := arcP d l (endp w) p.1.2 p.2.2.val
        have hC_pt :
            |(∑ j ∈ Finset.range (N w + 1), Δ j * ∑ u, test w A B j u) /
                (β * (d : ℝ) * (TorusModel.V d l : ℝ)) -
              lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
              rho * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| ≤
            ∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j) := by
          let base := lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
          let diag := ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η
          have hdecomp :
              (∑ j ∈ Finset.range (N w + 1), Δ j * ∑ u, test w A B j u) /
                (β * (d : ℝ) * (TorusModel.V d l : ℝ)) - base - rho * diag =
              ∑ j ∈ Finset.range (N w + 1), (Δ j / β) *
                ((∑ u, test w A B j u) / ((d : ℝ) * (TorusModel.V d l : ℝ)) - base - rho * diag) := by
            have h1 : ∑ j ∈ Finset.range (N w + 1), (Δ j / β) * (base + rho * diag) = base + rho * diag := by
              rw [← Finset.sum_mul, ← Finset.sum_div, hΔ_sum, div_self hβ.ne', one_mul]
            have h2 : ∑ j ∈ Finset.range (N w + 1), (Δ j / β) *
                ((∑ u, test w A B j u) / ((d : ℝ) * (TorusModel.V d l : ℝ))) =
                (∑ j ∈ Finset.range (N w + 1), Δ j * ∑ u, test w A B j u) /
                (β * (d : ℝ) * (TorusModel.V d l : ℝ)) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
            have h3 : ∀ j, (Δ j / β) * ((∑ u, test w A B j u) / ((d : ℝ) * (TorusModel.V d l : ℝ)) - base - rho * diag) =
                (Δ j / β) * ((∑ u, test w A B j u) / ((d : ℝ) * (TorusModel.V d l : ℝ))) -
                (Δ j / β) * (base + rho * diag) := fun _ => by ring
            simp_rw [h3, Finset.sum_sub_distrib, h1, h2]; ring
          rw [hdecomp]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_of_nonneg (div_nonneg (hΔ_nn j hj) hβ.le)]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hΔ_nn j hj) hβ.le)
          exact devC_val_le_arcDevC_conj d l η lam rho (run w j) (endp w) p.1.1 p.1.2 p.2.1.val p.2.2.val hp.1 hp.2
        have hH_pt :
            |(∑ j ∈ Finset.range (N w), test w A B j (e w j)) /
                (β * (d : ℝ) * (TorusModel.V d l : ℝ)) -
              lam / η ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
              2 * mix * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η)| ≤ H_word w := by
          have hendp_eq : endp w = endpL d l (N w) (fun j => e w j.val) := by
            dsimp only [endp, run, endpL, runL]
            congr 2; refine List.map_congr_left fun r hr => ?_
            rw [dite_eq_left (List.mem_range.mp hr)]
          have hrun_eq : ∀ j : Fin (N w), run w j.val = runL d l (N w) (fun r => e w r.val) j.val := fun j => by
            dsimp only [run, runL]
            congr 2; refine List.map_congr_left fun r hr => ?_
            have hrN : r < N w := lt_trans (List.mem_range.mp hr) j.isLt
            rw [dite_eq_left hrN]
          have hsum_eq : ∑ j ∈ Finset.range (N w), test w A B j (e w j) =
              ∑ j : Fin (N w),
                if (runL d l (N w) (fun r => e w r.val) j.val)⁻¹ (e w j.val).1 ∈ A ∧
                    (runL d l (N w) (fun r => e w r.val) j.val)⁻¹ (TorusModel.step d l (e w j.val) (e w j.val).1) ∈ B
                then (1 : ℝ) else 0 := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => test w A B j (e w j))]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [test]; rw [hrun_eq j]
          rw [hsum_eq]
          dsimp only [H_word, arcDevH]
          rw [sSup_arc_eq_finset_sup' d l (endpL d l (N w) (fun j => e w j.val)) (devH_val d l β η lam mix (N w) (fun j => e w j.val)) (fun _ _ => abs_nonneg _)]
          have hle := Finset.le_sup'
            (fun q : (TorusModel.X d l × TorusModel.X d l) × (Fin (TorusModel.V d l + 1) × Fin (TorusModel.V d l + 1)) =>
              if q.2.1.val ≤ TorusModel.len d l (endpL d l (N w) (fun j => e w j.val)) q.1.1 ∧
                  q.2.2.val ≤ TorusModel.len d l (endpL d l (N w) (fun j => e w j.val)) q.1.2
              then devH_val d l β η lam mix (N w) (fun j => e w j.val)
                (arcP d l (endpL d l (N w) (fun j => e w j.val)) q.1.1 q.2.1.val)
                (arcP d l (endpL d l (N w) (fun j => e w j.val)) q.1.2 q.2.2.val) else 0)
            (Finset.mem_univ p)
          have hp' : p.2.1.val ≤ TorusModel.len d l (endpL d l (N w) (fun j => e w j.val)) p.1.1 ∧
              p.2.2.val ≤ TorusModel.len d l (endpL d l (N w) (fun j => e w j.val)) p.1.2 := by
            rwa [← hendp_eq]
          simpa only [← hendp_eq, hp, and_self, ↓reduceIte, devH_val, A, B] using hle
        exact add_le_add hC_pt hH_pt
      · exact add_nonneg (Finset.sum_nonneg fun j hj => mul_nonneg (div_nonneg (hΔ_nn j hj) hβ.le) (arcDevC_nonneg _ _ _ _ _ _))
          (arcDevH_nonneg _ _ _ _ _ _ _ _)
    have hS_nn : 0 ≤ S_dev w := by
      have hS_rw : S_dev w = sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
          n ≤ TorusModel.len d l (endp w) x ∧ k ≤ TorusModel.len d l (endp w) y ∧
          v = dev w (arcP d l (endp w) x n) (arcP d l (endp w) y k)} := rfl
      rw [hS_rw, sSup_arc_eq_finset_sup' d l (endp w) (dev w) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((0, 0), (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩))))
      simp only [Nat.zero_le, and_self, ↓reduceIte]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    -- Square `hS_le` and apply Cauchy-Schwarz on the convex combination `∑ (Δ j / β) = 1`:
    have hcs_conv : (∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j)) ^ 2 ≤
        ∑ j ∈ Finset.range (N w + 1), (Δ j / β) * (arcDevC d l η lam rho (σj j)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N w + 1))
        (fun j => Real.sqrt (Δ j / β)) (fun j => Real.sqrt (Δ j / β) * arcDevC d l η lam rho (σj j))
      have hl : ∑ j ∈ Finset.range (N w + 1),
          Real.sqrt (Δ j / β) * (Real.sqrt (Δ j / β) * arcDevC d l η lam rho (σj j)) =
          ∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [← mul_assoc, Real.mul_self_sqrt (div_nonneg (hΔ_nn j hj) hβ.le)]
      have hr1 : ∑ j ∈ Finset.range (N w + 1), Real.sqrt (Δ j / β) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun j hj => Real.sq_sqrt (div_nonneg (hΔ_nn j hj) hβ.le),
          ← Finset.sum_div, hΔ_sum, div_self hβ.ne']
      have hr2 : ∑ j ∈ Finset.range (N w + 1), (Real.sqrt (Δ j / β) * arcDevC d l η lam rho (σj j)) ^ 2 =
          ∑ j ∈ Finset.range (N w + 1), (Δ j / β) * (arcDevC d l η lam rho (σj j)) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by
          rw [mul_pow, Real.sq_sqrt (div_nonneg (hΔ_nn j hj) hβ.le)]
      rw [hl, hr1, hr2, one_mul] at hcs
      exact hcs
    have hriem := riemann_convex_le_slices hβ (sq_nonneg B_C) (N w) (t w) (hOrd w)
      (fun j => (arcDevC d l η lam rho (σj j)) ^ 2) (fun _ => sq_nonneg _)
      (fun j => by
        have h1 := arcDevC_nonneg d l η lam rho (σj j)
        have h2 := arcDevC_le d l hd η lam rho (σj j)
        nlinarith) hM
    have hsq2 : (S_dev w) ^ 2 ≤
        2 * (∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j)) ^ 2 +
        2 * (H_word w) ^ 2 := by
      have h1 : (S_dev w) ^ 2 ≤ ((∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j)) + H_word w) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg ((∑ j ∈ Finset.range (N w + 1), (Δ j / β) * arcDevC d l η lam rho (σj j)) - H_word w)]
    linarith
  have hS_meas : Measurable (fun w => (S_dev w) ^ 2) :=
    measurable_dev_sup_sq hd hβ η lam rho mix ρ N e t hOrd hMeas hPoiss
  -- Integrate `hpt_le` for each `M ≥ 1` and let `M → ∞`:
  have hH_int_eq := integral_word_eq_seqAvg hd hβ ρ N e t hOrd hMeas hPoiss
    (fun n f => (arcDevH d l β η lam mix n f) ^ 2) (fun _ _ => sq_nonneg _)
    (C_bnd := 2 * ((1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 + (|lam / η ^ 2| + 2 * |mix / η|) ^ 2))
    (by positivity) (fun n f => by
      have h1 := arcDevH_nonneg d l β η lam mix n f
      have h2 := arcDevH_le d l hd hβ η lam mix n f
      have hD : 0 < β * (d : ℝ) * (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
      have h3 : ((n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) + (|lam / η ^ 2| + 2 * |mix / η|)) ^ 2 ≤
          2 * ((n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 + 2 * (|lam / η ^ 2| + 2 * |mix / η|) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)) - (|lam / η ^ 2| + 2 * |mix / η|))]
      have h4 : ((n : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 =
          (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 * (n : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg (1 / (β * (d : ℝ) * (TorusModel.V d l : ℝ))), sq_nonneg (|lam / η ^ 2| + 2 * |mix / η|), sq_nonneg (n : ℝ)])
  have hN_int_eq := integral_word_eq_seqAvg hd hβ ρ N e t hOrd hMeas hPoiss
    (fun n _ => (n : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (C_bnd := 1) (by norm_num) (fun n _ => by nlinarith [sq_nonneg ((n : ℝ) - 1)])
  have hbound_M : ∀ {M : ℕ} (hM : 0 < M),
      ∫ w, (S_dev w) ^ 2 ∂ρ ≤
        2 * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) +
        2 * PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2) +
        (2 * B_C ^ 2 * PoissonInsertion.seqAvg d l β (fun n _ => (n : ℝ))) / (M : ℝ) := by
    intro M hM
    have hs_bounds : ∀ m : Fin M, 0 < sPt M m ∧ sPt M m < β := fun m => by
      have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      dsimp only [sPt]; constructor
      · positivity
      · rw [div_lt_iff₀ (by positivity)]
        have : ((2 * m.val + 1 : ℕ) : ℝ) < 2 * (M : ℝ) := by
          have := m.isLt; exact_mod_cast (by omega : 2 * m.val + 1 < 2 * M)
        nlinarith
    have hconj : ∀ m : Fin M,
        Integrable (fun w => (arcDevC d l η lam rho (σsM M m w)) ^ 2) ρ ∧
        ∫ w, (arcDevC d l η lam rho (σsM M m w)) ^ 2 ∂ρ =
          TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) := fun m =>
      integral_conj_endp_eq_avg hd hβ ρ N e t hOrd hMeas hPoiss (hs_bounds m).1 (hs_bounds m).2
        (fun σ => (arcDevC d l η lam rho σ) ^ 2) (fun _ => sq_nonneg _)
    have hsum_int_eval : ∀ s : Finset (Fin M),
        Integrable (fun w => ∑ m ∈ s, (arcDevC d l η lam rho (σsM M m w)) ^ 2) ρ ∧
        ∫ w, (∑ m ∈ s, (arcDevC d l η lam rho (σsM M m w)) ^ 2) ∂ρ =
          ∑ m ∈ s, ∫ w, (arcDevC d l η lam rho (σsM M m w)) ^ 2 ∂ρ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have heq : (fun w => ∑ m ∈ insert a s, (arcDevC d l η lam rho (σsM M m w)) ^ 2) =
            fun w => (arcDevC d l η lam rho (σsM M a w)) ^ 2 + ∑ m ∈ s, (arcDevC d l η lam rho (σsM M m w)) ^ 2 :=
          funext fun w => Finset.sum_insert ha
        refine ⟨by rw [heq]; exact (hconj a).1.add ih.1, ?_⟩
        rw [heq, integral_add (hconj a).1 ih.1, ih.2, Finset.sum_insert ha]
    have hsum_int : Integrable (fun w => ∑ m : Fin M, (arcDevC d l η lam rho (σsM M m w)) ^ 2) ρ :=
      (hsum_int_eval Finset.univ).1
    have hBN_eq : (fun w => B_C ^ 2 * (N w : ℝ) / (M : ℝ)) = fun w => (B_C ^ 2 / (M : ℝ)) * (N w : ℝ) :=
      funext fun w => mul_div_right_comm (B_C ^ 2) (N w : ℝ) (M : ℝ)
    have hBN_int : Integrable (fun w => B_C ^ 2 * (N w : ℝ) / (M : ℝ)) ρ := by
      rw [hBN_eq]; exact hN_int_eq.1.const_mul (B_C ^ 2 / (M : ℝ))
    have h1_int : Integrable (fun w => (1 / (M : ℝ)) * ∑ m : Fin M, (arcDevC d l η lam rho (σsM M m w)) ^ 2) ρ :=
      hsum_int.const_mul (1 / (M : ℝ))
    have h12_int : Integrable (fun w => (1 / (M : ℝ)) * ∑ m : Fin M, (arcDevC d l η lam rho (σsM M m w)) ^ 2 +
        B_C ^ 2 * (N w : ℝ) / (M : ℝ)) ρ := h1_int.add hBN_int
    have hH2_int : Integrable (fun w => 2 * (H_word w) ^ 2) ρ := hH_int_eq.1.const_mul 2
    have hrhs_int : Integrable (fun w =>
        2 * ((1 / (M : ℝ)) * ∑ m : Fin M, (arcDevC d l η lam rho (σsM M m w)) ^ 2 +
             B_C ^ 2 * (N w : ℝ) / (M : ℝ)) +
        2 * (H_word w) ^ 2) ρ := (h12_int.const_mul 2).add hH2_int
    have hS_int : Integrable (fun w => (S_dev w) ^ 2) ρ :=
      Integrable.mono' hrhs_int hS_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le hM w)
    have hle := integral_mono hS_int hrhs_int (hpt_le hM)
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hNint : ∫ w, B_C ^ 2 * (N w : ℝ) / (M : ℝ) ∂ρ =
        (B_C ^ 2 / (M : ℝ)) * PoissonInsertion.seqAvg d l β (fun n _ => (n : ℝ)) := by
      rw [hBN_eq, integral_const_mul, hN_int_eq.2]
    have hrhs_eval :
        ∫ w, (2 * ((1 / (M : ℝ)) * ∑ m : Fin M, (arcDevC d l η lam rho (σsM M m w)) ^ 2 +
                   B_C ^ 2 * (N w : ℝ) / (M : ℝ)) +
              2 * (H_word w) ^ 2) ∂ρ =
        2 * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) +
        2 * PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2) +
        (2 * B_C ^ 2 * PoissonInsertion.seqAvg d l β (fun n _ => (n : ℝ))) / (M : ℝ) := by
      rw [integral_add (h12_int.const_mul 2) hH2_int, integral_const_mul, integral_const_mul,
        integral_add h1_int hBN_int, integral_const_mul,
        (hsum_int_eval Finset.univ).2]
      simp_rw [(hconj _).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (1 / (M : ℝ)) * ((M : ℝ) * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2)) =
          TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) by field_simp [hMp.ne']]
      rw [hNint, hH_int_eq.2]; ring
    linarith [hle, hrhs_eval]
  -- Pass to `M → ∞`:
  change ∫ w, (S_dev w) ^ 2 ∂ρ ≤ _
  have htend : Filter.Tendsto (fun M : ℕ =>
      2 * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) +
      2 * PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2) +
      (2 * B_C ^ 2 * PoissonInsertion.seqAvg d l β (fun n _ => (n : ℝ))) / (M : ℝ))
      Filter.atTop (nhds (2 * TorusModel.avg d l β (fun σ => (arcDevC d l η lam rho σ) ^ 2) +
        2 * PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2))) := by
    have h0 : Filter.Tendsto (fun M : ℕ => (2 * B_C ^ 2 * PoissonInsertion.seqAvg d l β (fun n _ => (n : ℝ))) / (M : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine ge_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact hbound_M hM

end MainReduction

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw

