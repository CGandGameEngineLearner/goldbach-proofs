import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G00AdelicBox

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Approximation/Compound.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Set Real Matrix Module exteriorPower NumberField

variable {F ι : Type} [Field F] [LinearOrder ι] {p : ℕ}

namespace Set.powersetCard

noncomputable abbrev members (I : powersetCard ι p) : Fin p → ι := ofFinEmbEquiv.symm I

theorem sum_members (I : powersetCard ι p) (f : ι → ℝ) :
    ∑ a, f (members I a) = ∑ i ∈ I.val, f i := by
  rw [← Finset.map_orderEmbOfFin_univ I.val I.prop, Finset.sum_map]
  rfl

def face (S : Fin (p + 1) ↪o ι) (a : Fin (p + 1)) : powersetCard ι p :=
  ofFinEmbEquiv (a.succAboveOrderEmb.trans S)

variable [Fintype ι]

theorem exists_face_eq (J : powersetCard ι p) (lt : p < (Fintype.card ι)) : ∃ S a, face S a = J := by

  obtain ⟨l, -, notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card (J.prop.trans_lt lt)
  let S : Fin (p + 1) ↪o ι := (insert l J.val).orderEmbOfFin (by simp [notMem])
  obtain ⟨a, ha⟩ : l ∈ range S := by simp [S]
  have mem (b) : S (a.succAbove b) ∈ J.val :=
    Finset.mem_of_mem_insert_of_ne (Finset.orderEmbOfFin_mem ..) (by simp [← ha])
  exact ⟨S, a, ofFinEmbEquiv.eq_symm_apply.1 (Finset.orderEmbOfFin_unique' J.prop mem)⟩

omit [LinearOrder ι] in

theorem card_le_two_pow : Fintype.card (powersetCard ι p) ≤ 2 ^ (Fintype.card ι) :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq Fintype.card_finset

theorem sum_sum_le {f : ι → ℝ} {c : ℝ} (le : ∑ i, f i ≤ c) (hc : 0 ≤ c) :
    ∑ I : powersetCard ι p, ∑ i ∈ I.val, f i ≤ Fintype.card (powersetCard ι p) * c := by

  let sets := (Finset.univ : Finset ι).powersetCard p
  have card_eq : sets.card = Fintype.card (powersetCard ι p) :=
    (Fintype.card_of_subtype sets (by simp [sets])).symm
  let C := sets.card - ((Fintype.card ι) - 1).choose p
  have C_le : C ≤ Fintype.card (powersetCard ι p) := card_eq ▸ Nat.sub_le ..
  have avoid (i) : {s ∈ sets | i ∉ s} = (Finset.univ.erase i).powersetCard p := by grind
  have count (i) : {s ∈ sets | i ∈ s}.card = C := by
    simp [C, ← sets.card_filter_add_card_filter_not (i ∈ ·), avoid]
  calc _ = ∑ s ∈ sets, ∑ i ∈ s, f i := (sets.sum_subtype (by simp [sets]) (∑ i ∈ ·, f i)).symm
    _ = ∑ i, ∑ s ∈ sets with i ∈ s, f i := Finset.sum_comm' (by simp)
    _ = C * ∑ i, f i := by simp [count, Finset.mul_sum]
    _ ≤ _ := by grw [le, C_le]

theorem sum_add_le_sum {t : ι → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) {I K : powersetCard ι p}
    (low : ∀ i ∈ K, t i ≤ μ) (high : ∀ i ∉ K, μ + γ ≤ t i) (ne : I ≠ K) :
    ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i := by

  obtain ⟨b, mem, notMem⟩ := (exists_mem_notMem_iff_ne I K).1 ne
  let term (i) := (if i ∈ I.val then t i - μ else 0) - if i ∈ K.val then t i - μ else 0
  have le_sub := calc γ ≤ term b := by grind [mem_coe_iff]
    _ ≤ ∑ i, term i := Finset.single_le_sum (by grind [mem_coe_iff]) (Finset.mem_univ b)
    _ = ∑ i ∈ I.val, t i - ∑ i ∈ K.val, t i := by simp [term, card_eq]
  linarith

theorem exists_gap (t : ι → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    ∃ (p : ℕ) (K : powersetCard ι p), (∀ i ∈ K, t i ≤ s + (Fintype.card ι) * γ) ∧ (∀ i ∉ K, s + γ ≤ t i) ∧
      ∀ I ≠ K, ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i := by

  obtain ⟨k, hk, gap⟩ : ∃ k ≤ (Fintype.card ι), ∀ i, t i ≤ s + (k + 1 : ℕ) * γ → t i ≤ s + k * γ :=
    ((Nat.mono_cast.mul_const hγ).const_add s).exists_gap t
  let K := ofCard (s := {i | t i ≤ s + k * γ}) rfl
  have mem_iff {i} : i ∈ K ↔ t i ≤ s + k * γ := Finset.mem_filter_univ i
  have high (i) (hi : i ∉ K) : s + k * γ + γ ≤ t i := by grind
  refine ⟨_, K, fun i hi ↦ ?_, fun i hi ↦ ?_, fun I ↦ sum_add_le_sum hγ (fun _ ↦ mem_iff.1) high⟩
  · grw [mem_iff.1 hi, hk]
  · linarith [high i hi, mul_nonneg k.cast_nonneg hγ]

end Set.powersetCard

open Set.powersetCard

namespace Matrix

variable {R : Type} [CommRing R] {A Y : Matrix ι ι F}

variable (p) in

noncomputable def compound (A : Matrix ι ι R) : Matrix (powersetCard ι p) (powersetCard ι p) R :=
  of fun I J ↦ (A.submatrix (members I) (members J)).det

theorem map_compound (f : R →+* F) (A : Matrix ι ι R) :
    (A.compound p).map f = (A.map f).compound p :=
  ext fun _ _ ↦ f.map_det _

theorem sum_compound_face_mul (S : Fin (p + 1) ↪o ι) {K : powersetCard ι p} {k : ι} (mem : k ∈ K) :
    ∑ a, (-1) ^ a.val * Y.compound p (face S a) K * Y (S a) k = 0 := by

  obtain ⟨b, hb⟩ : k ∈ range (members K) := (mem_range_ofFinEmbEquiv_symm_iff_mem K k).2 mem
  calc _ = (Y.submatrix S (Fin.cons k (members K))).det := by
        rw [det_succ_column_zero]
        simp [compound, face, members, mul_right_comm _ (det _)]
    _ = 0 := det_zero_of_column_eq b.succ_ne_zero (by simp [hb])

variable [Fintype ι]

theorem compound_eq_toMatrix : A.compound p =
    (exteriorPower.map p A.toLin').toMatrix (((Pi.basisFun F ι)).exteriorPower p) (((Pi.basisFun F ι)).exteriorPower p) := by

  ext I J
  calc _ = (of fun a b ↦ A (members I b) (members J a)).det := (det_transpose _).symm
    _ = _ := by simp [LinearMap.toMatrix_apply, basis_repr_apply, ιMulti_family]

theorem compound_mul : (A * Y).compound p = A.compound p * Y.compound p := by
  simp [compound_eq_toMatrix, map_comp, LinearMap.toMatrix_comp _ (((Pi.basisFun F ι)).exteriorPower p)]

theorem det_compound_ne_zero (hA : A.det ≠ 0) : (A.compound p).det ≠ 0 :=
  det_ne_zero_of_right_inverse <| calc A.compound p * A⁻¹.compound p
    _ = compound p 1 := by rw [← compound_mul, A.mul_nonsing_inv hA.isUnit]
    _ = 1 := by simp [compound_eq_toMatrix, -coe_basis]

variable [NumberField F]

theorem absLogHeight_compound_le {η : ℝ} (one_le : 1 ≤ η) (le : ∀ i, absLogHeight (A i) ≤ η)
    (I : powersetCard ι p) : absLogHeight (A.compound p I) ≤ ((Fintype.card ι) + 1) ^ 2 * η :=
  have hp : p ≤ (Fintype.card ι) := nonempty_iff.1 ⟨I⟩
  calc _ ≤ p * (η + log p) := by
        simpa using! absLogHeight_det_le fun a ↦
          (absLogHeight_le_of_range_subset (by simp)).trans (le (members I a))
    _ ≤ p * (η + p * 1) := by grw [log_le_self p.cast_nonneg, mul_one]
    _ ≤ (Fintype.card ι) * (η + (Fintype.card ι) * η) := by gcongr
    _ ≤ _ := by nlinarith [((Fintype.card ι)).cast_nonneg (α := ℝ)]

theorem exists_dotProduct_col_eq_zero (hY : Y.det ≠ 0) (K : powersetCard ι p) (lt : p < (Fintype.card ι)) :
    ∃ z ≠ 0, (∀ k ∈ K, z ⬝ᵥ Y.col k = 0) ∧
      absLogHeight z ≤ absLogHeight ((Y.compound p).col K) := by

  obtain ⟨J, ne⟩ : ∃ J, Y.compound p J K ≠ 0 :=
    not_forall.1 (mt (det_eq_zero_of_column_eq_zero K) (det_compound_ne_zero hY))
  obtain ⟨S, a₀, rfl⟩ := exists_face_eq J lt
  let minor (a : Fin (p + 1)) := (-1) ^ a.val * Y.compound p (face S a) K
  let z : ι → F := ∑ a, Pi.single (S a) (minor a)
  have z_eq (a) : z (S a) = minor a := by simp [z, Pi.single_apply]
  refine ⟨z, Function.ne_iff.2 ⟨S a₀, by simpa [z_eq, minor]⟩, fun k mem ↦ ?orthogonal, ?height⟩
  case orthogonal => simpa [z, sum_dotProduct] using sum_compound_face_mul S mem
  case height =>

    suffices absLogHeight (fun i ↦ z i ^ 2) ≤ absLogHeight fun I ↦ Y.compound p I K ^ 2 by
      simpa [absLogHeight_pow] using! this
    refine absLogHeight_le_of_range_subset fun i ↦ ?_
    by_cases! mem : ∃ a, i = S a
    · obtain ⟨a, rfl⟩ := mem
      exact .inr ⟨face S a, by simp [z_eq, minor, mul_pow, pow_right_comm _ _ 2]⟩
    · exact .inl (by simp [z, mem])

end Matrix

namespace Subspace.AdelicBox

variable {φ : Type} [NumberField F] [Fintype ι] {Λ : ℝ} (B : AdelicBox F ι φ Λ)

include B in

theorem le_sq_mul : Λ ≤ ((Fintype.card ι) + 1) ^ 2 * Λ :=
  le_mul_of_one_le_left B.bound_nonneg (one_le_pow₀ (by simp))

variable (p) in

noncomputable def compound : AdelicBox F (powersetCard ι p) φ (((Fintype.card ι) + 1) ^ 2 * Λ) where
  A c := (B.A c).compound p
  chart := B.chart
  side w I := ∑ i ∈ I.val, B.side w i
  det_ne c := by
    rw [map_compound]
    exact det_compound_ne_zero (B.det_ne c)
  A_mem c I J := ⟨trivial, And.right <| isIntegral_and_house_le_iff.2 fun w ↦

    (congrArg w.abs (RingHom.map_det ..)).trans_le <|
      B.abs_det_submatrix_le (by simpa using nonempty_iff.1 ⟨I⟩) w c ..⟩
  side_nonneg w _ := Finset.sum_nonneg fun i _ ↦ B.side_nonneg w i
  field_le := B.field_le.trans B.le_sq_mul
  primes_le :=
    have ⟨T, finite, count_le, outside⟩ := B.primes_le
    ⟨T, finite, count_le.trans B.le_sq_mul, by simp +contextual [outside, funext_iff]⟩

theorem frame_compound (c : φ) : (B.compound p).frame c = (B.frame c).compound p :=
  map_compound ..

theorem logSize_compound : logSize (B.compound p).side =
    ∑ I : powersetCard ι p, ∑ i ∈ I.val, placeAverage (B.side · i) :=
  by
    have h := B.hasFiniteSupport_side
    exact Finset.sum_congr rfl fun _ _ ↦ placeAverage_sum ..

variable {B} in

theorem IsShort.compound {Y : Matrix ι ι F} {t : ι → ℝ} (short : B.IsShort t Y) :
    (B.compound p).IsShort (fun K ↦ ∑ i ∈ K.val, t i + log p.factorial) (Y.compound p) := by

  intro K w I
  let A := B.frame (B.chart w)
  calc _ = w.abs ((A.compound p * Y.compound p) I K) := by
        rw [← frame_compound]
        rfl
    _ ≤ exp (∑ i, B.side w (members I i) + ∑ a, w.arch * t (members K a) +
          w.arch * log p.factorial) := by
        rw [← compound_mul]
        simpa using! w.abs.det_le_exp fun i a ↦ short (members K a) w (members I i)
    _ = exp (∑ i ∈ I.val, B.side w i + w.arch * (∑ a ∈ K.val, t a + log p.factorial)) := by
        simp [← sum_members, Finset.mul_sum, mul_add, add_assoc]

end Subspace.AdelicBox
