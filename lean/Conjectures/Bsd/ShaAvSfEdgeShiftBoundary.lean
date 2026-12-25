import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1
/- SPDX-License-Identifier: Apache-2.0
The cube operations are adapted from OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaAV/SF/Edge/Shift.lean.
See also the credits in ShaFiniteness.Edge.Shift.
The boundary argument below works directly with the exported ultrafilter. -/
noncomputable section
open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvSfRestV1.EdgeChi

private def Ubd := Ultrafilter.of (atTop : Filter (Finset ℕ))

private def freq (P : TapeBits → Prop) (B : Finset ℕ) :=
  frac (fun x : B → Bool => P (truncBits x))

set_option maxHeartbeats 1200000 in
private lemma prob_tend (P : TapeBits → Prop) :
    Tendsto (freq P) Ubd.toFilter (𝓝 (prob P)) := by
  classical
  change Tendsto _ _ (𝓝 (limUnder Ubd.toFilter (freq P)))
  apply tendsto_nhds_limUnder
  have h : Set.Icc (0 : ℝ) 1 ∈ Ubd.map (freq P) := by
    change {B | freq P B ∈ Set.Icc (0 : ℝ) 1} ∈ Ubd.toFilter
    apply Eventually.of_forall
    intro B
    simp only [freq, frac, Nat.card_eq_fintype_card]
    exact ⟨by positivity, (div_le_one (by positivity)).2
      (by exact_mod_cast Fintype.card_subtype_le _)⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨x, hx⟩

set_option maxHeartbeats 1200000 in
private lemma freq_eq (P : TapeBits → Prop) (B : Finset ℕ) [DecidablePred P] :
    freq P B = (∑ x : B → Bool, if P (truncBits x) then (1:ℝ) else 0) /
      Fintype.card (B → Bool) := by
  classical
  rw [freq, frac, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_boole]

set_option maxHeartbeats 1200000 in
private lemma prob_bal {α : Type} [Fintype α] {r : TapeBits → α} (hr : Balanced r)
    (P : α → Prop) [DecidablePred P] :
    prob (fun w => P (r w)) =
    (∑ a : α, if P a then (1:ℝ) else 0) / Fintype.card α := by
  classical
  have ht := tendsto_finsetSum Finset.univ (fun a _ =>
    (prob_tend (fun w => r w = a)).const_mul (if P a then (1 : ℝ) else 0))
  have he (B : Finset ℕ) :
      (∑ a : α, (if P a then (1:ℝ) else 0) * freq (fun w => r w = a) B)
        = freq (fun w => P (r w)) B := by
    simp only [freq_eq, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite]
  have hh := tendsto_nhds_unique (ht.congr' (Eventually.of_forall he))
    (prob_tend (fun w => P (r w)))
  rw [← hh]
  simp only [hr.prob_eq, Nat.card_eq_fintype_card, ← Finset.sum_mul, div_eq_mul_inv]

set_option maxHeartbeats 1200000 in
private lemma prob_union {ι : Type} [Fintype ι] (P : ι → TapeBits → Prop) :
    prob (fun w => ∃ i, P i w) ≤ ∑ i, prob (P i) := by
  classical
  refine le_of_tendsto_of_tendsto' (prob_tend _) (tendsto_finsetSum _ (fun i _ =>
    prob_tend (P i))) fun B => ?_
  simp only [freq_eq, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (by simp [hi]) (Finset.single_le_sum
      (f := fun j => if P j (truncBits x) then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) (Finset.mem_univ i))
  · exact Finset.sum_nonneg fun j _ => by split <;> norm_num

set_option maxHeartbeats 1200000 in
private lemma freq_coord {n w r : ℕ} (hr : r < w) {Γ : Type} [Fintype Γ] [Nonempty Γ]
    {g : TapeBits → (Fin n → Fin w) × Γ} (hg : Balanced g) (k : Fin n) :
    prob (fun x => ((g x).1 k : ℕ) < r) = (r:ℝ) / w := by
  classical
  letI : NeZero w := ⟨by omega⟩
  let Y := ({j : Fin n // j ≠ k} → Fin w) × Γ
  let e : ((Fin n → Fin w) × Γ) ≃ (Fin w × Y) :=
    ((Equiv.funSplitAt k (Fin w)).prodCongr (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _)
  let b : Fin w := ⟨r, hr⟩
  have hfilter : Finset.univ.filter (· < b) = Finset.Iio b := by ext; simp
  have hc : (∑ t : Fin w, if t < b then (1:ℝ) else 0) = r := by
    rw [Finset.sum_boole, hfilter, Fin.card_Iio]
  have hsum : (∑ x : (Fin n → Fin w) × Γ, if x.1 k < b then (1:ℝ) else 0) =
      (r : ℝ) * Fintype.card Y := by
    rw [← hc, Finset.sum_mul]
    refine (Equiv.sum_comp e (fun y => if y.1 < b then (1:ℝ) else 0)).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i < b <;> simp [hi]
  change prob (fun x => (g x).1 k < b) = _
  rw [prob_bal hg (fun x => x.1 k < b), hsum, Fintype.card_congr e,
    Fintype.card_prod (α := Fin w) (β := Y), Fintype.card_fin, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

set_option maxHeartbeats 1200000 in
theorem Conjectures.Bsd.ShaAvSfEdgeShiftBoundary : (Conjectures.Bsd.ShaAvSfRestV1.EdgeChi.SfEdgeShiftBoundary) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u i j hij
    refine ⟨fun k => ?_, sub_ne_zero.mpr (fun eq => hij ?_)⟩
    · change |(i k:ℤ) - j k| ≤ 1
      rw [abs_le]
      omega
    · funext k
      apply Fin.ext
      exact_mod_cast show (i k:ℤ) = (j k:ℤ) from congrFun eq k
  · intro u hr q i e x z b hx
    rw [tagV, tagV]
    refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg (fun c : ℤ => c • q k) ?_
    have h : stepVec hr i b k ≤ x k := by
      change (b:ℕ) * (i k:ℕ) ≤ (x k:ℕ)
      exact (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega)).trans
        (by rw [mul_one]; exact b.isLt.le.trans (hx k))
    rw [Pi.sub_apply, Fin.sub_val_of_le h, Nat.cast_sub h, Pi.sub_apply]
    simp only [stepVec, dir, Nat.cast_mul]
    ring
  · intro u hr i
    letI : NeZero u.W := ⟨(Nat.zero_lt_of_lt hr).ne'⟩
    exact ⟨{ toFun := fun w => ((w.1.1 - stepVec hr i w.2, w.1.2), w.2)
             invFun := fun w => ((w.1.1 + stepVec hr i w.2, w.1.2), w.2)
             left_inv := by intro w; simp
             right_inv := by intro w; simp }, fun w => rfl⟩
  · intro u hr p hp
    refine (prob_union (fun k w => ((p.m w).1 k : ℕ) < u.r)).trans ?_
    have hh (k : Fin u.d) : prob (fun w => ((p.m w).1 k : ℕ) < u.r) =
        (u.r : ℝ) / u.W := freq_coord hr hp k
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
end
