import New.Congruences.BrumerStark.HilbertHeckeLevelImage
import Lib.Adelic.TraceFormula.LineStabiliser

/-! # The marked double coset and its actual representatives

The projective second column of the reduction of k labels the coset of k diag(π,1).
The finite slopes give the affine translates. The infinite slope occurs precisely
off the level and gives the complementary diagonal translate.
-/

noncomputable section
open New NumberField Matrix DoubleCoset
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] (N : Ideal (𝓞 F)) (w : FinPlace F)
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "J" => hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)
local notation "D" => hilbertHeckeDiagonal w
local notation "upper" => GeneralLinearGroup.upperRightHom

private def columnSlope (A : GL (Fin 2) (ResField w)) : Option (ResField w) :=
  if A 1 1 = 0 then none else some (A 0 1 / A 1 1)

private def slope (k : J) := columnSlope w (hilbertLevelReduction N w k)

private def liftSlope : Option (ResField w) → G
  | none => hilbertHeckeSwap w
  | some r => upper (hilbertResidueLift w r).val

private def occurs (i : Option (ResField w)) := i.isSome = true ∨ ¬w.asIdeal ∣ N

private theorem slope_occurs (k : J) : occurs N w (slope N w k) := by
  by_cases h : w.asIdeal ∣ N
  · exact Or.inl (by simp [slope, columnSlope, hilbert_level_bottom_right N w h k])
  · exact Or.inr h

private theorem lift_mem {i : Option (ResField w)} (hi : occurs N w i) : liftSlope w i ∈ J := by
  cases i with
  | none => exact hilbertHeckeSwap_mem N w (hi.resolve_left (by simp))
  | some r => exact hilbert_upper_mem_level N _ (hilbertResidueLift w r).prop

private theorem red_upper (r : ResField w) :
    hilbertLevelReduction N w ⟨upper (hilbertResidueLift w r).val, hilbert_upper_mem_level N _ (hilbertResidueLift w r).prop⟩ =
      upper r := by
  apply Units.ext
  ext1 i j
  fin_cases i <;> fin_cases j
  · exact map_one (reduceAt w)
  · exact hilbertResidueLift_spec w r
  · exact map_zero (reduceAt w)
  · exact map_one (reduceAt w)

private theorem slope_lift {i : Option (ResField w)} (hi : occurs N w i) :
    slope N w ⟨liftSlope w i, lift_mem N w hi⟩ = i := by
  cases i with
  | none =>
    let j : J := ⟨liftSlope w none, lift_mem N w hi⟩
    have hj : (hilbertLevelReduction N w j).val = !![0,1;1,0] :=
      hilbertHeckeSwap_reduction N w (hi.resolve_left (by simp))
    change (if (hilbertLevelReduction N w j).val 1 1 = 0 then none else some _) = none
    rw [hj]
    simp
  | some r =>
    let j : J := ⟨liftSlope w (some r), lift_mem N w hi⟩
    have hj : hilbertLevelReduction N w j = upper r := red_upper N w r
    change columnSlope w (hilbertLevelReduction N w j) = some r
    rw [hj]
    simp [columnSlope]

private theorem slope_iff_coset {i : Option (ResField w)} (hi : occurs N w i) (k : J) :
    (liftSlope w i * D)⁻¹ * (k.val * D) ∈ J ↔ slope N w k = i := by
  let j : J := ⟨liftSlope w i, lift_mem N w hi⟩
  have h := hilbert_level_conjugate_iff N w (j⁻¹ * k)
  change D⁻¹ * (j.val⁻¹ * k.val) * D ∈ J ↔ _ at h
  rw [show (liftSlope w i * D)⁻¹ * (k.val * D) = D⁻¹ * (j.val⁻¹ * k.val) * D by dsimp [j]; group, h]
  rw [map_mul, map_inv]
  let A := hilbertLevelReduction N w k
  cases i with
  | none =>
    have hJ : j⁻¹ = j := Subtype.ext rfl
    rw [← map_inv, hJ]
    have hswap := hilbertHeckeSwap_reduction N w (hi.resolve_left (by simp))
    change ((hilbertLevelReduction N w j).val * A.val) 0 1 = 0 ↔ _
    simp only [show (hilbertLevelReduction N w j).val = _ from hswap, Matrix.mul_apply, Fin.sum_univ_two]
    change _ ↔ (if A 1 1 = 0 then none else some (A 0 1 / A 1 1)) = none
    by_cases hd : A 1 1 = 0 <;> simp [hd]
  | some r =>
    have hju : hilbertLevelReduction N w j = upper r := red_upper N w r
    rw [hju, ← AddChar.map_neg_eq_inv]
    change ((upper (-r)).val * A.val) 0 1 = 0 ↔ _
    have hex : ((upper (-r)).val * A.val) 0 1 = A 0 1 - r * A 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    rw [hex]
    change _ ↔ (if A 1 1 = 0 then none else some (A 0 1 / A 1 1)) = some r
    by_cases hd : A 1 1 = 0
    · have hb : A 0 1 ≠ 0 := fun h0 ↦ A.det_ne_zero (by simp [det_fin_two, hd, h0])
      simp [hd, hb]
    · simp only [hd, ite_false, Option.some.injEq]
      exact sub_eq_zero.trans (div_eq_iff hd).symm

/-- In every representation, the double coset at the actual marked level acts on
a fixed vector by the q affine translates and, off the level, one diagonal translate. -/
theorem hilbert_heckeCoset_eq_sum {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W)
    (v : W) (hv : v ∈ levelSpace ρ J) [Fintype (ResField w)] :
    heckeCoset ρ J D v =
      (if w.asIdeal ∣ N then 0 else ρ (diagGL ![1,hilbertPrimeIdele w]) v) +
        ∑ r : ResField w, ρ (hilbertHeckeTranslate w (hilbertResidueLift w r).val) v := by
  let S := Finset.univ.filter (occurs N w)
  have hs (i : Option (ResField w)) : i ∈ S ↔ occurs N w i := by simp [S]
  have hcos := heckeCoset_eq_sum (t := D) hv (s := S) (r := fun i ↦ liftSlope w i * D)
  rw [hcos ?_ ?_ ?_]
  · rw [Finset.sum_filter, Fintype.sum_option]
    have ha (r : ResField w) : occurs N w (some r) := Or.inl rfl
    have hn : occurs N w none ↔ ¬w.asIdeal ∣ N := by simp [occurs]
    simp only [ha, ite_true, liftSlope, hn]
    change (if ¬ w.asIdeal ∣ N then ρ (hilbertHeckeSwap w * D) v else 0) + _ = _
    by_cases h : w.asIdeal ∣ N
    · simp [h, hilbertHeckeTranslate, hilbertHeckeDiagonal]
    · simp only [h, not_false_eq_true, ite_true, ite_false]
      rw [hilbertHeckeSwap_diagonal, map_mul, mul_apply_eq_comp,
        apply_of_mem_levelSpace hv (hilbertHeckeSwap_mem N w h)]
      rfl
  · intro i hi
    exact mem_doubleCoset.mpr ⟨_, lift_mem N w ((hs i).mp hi), 1, one_mem _, by simp⟩
  · intro i hi j hj h
    let k : J := ⟨liftSlope w j, lift_mem N w ((hs j).mp hj)⟩
    exact ((slope_iff_coset N w ((hs i).mp hi) k).mp h).symm.trans (slope_lift N w ((hs j).mp hj))
  · intro k hk
    let j : J := ⟨k,hk⟩
    exact ⟨slope N w j,(hs _).mpr (slope_occurs N w j), (slope_iff_coset N w (slope_occurs N w j) j).mpr rfl⟩

end ERH.DKRibet
