import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Geometry
import Conjectures.TriangleLogSaving.Gw06

namespace GW5
open Finset
open scoped Classical

private lemma crossShift : GW.sh (shift X b) 5242880 = shift X a := by
  unfold GW.sh shift
  simp only [image_image, Function.comp_def, Nat.add_assoc, show b + 5242880 = a by rfl]

private lemma crossNonempty : (shift X b).Nonempty :=
  ⟨8000049 + b, mem_image_of_mem (fun x => x + b) Xlo⟩

private lemma crossSplit (P Y Z : Finset ℕ) (h : Disjoint Y Z) (d : ℤ) :
    GW.C P (Y ∪ Z) d = GW.C P Y d + GW.C P Z d := by
  unfold GW.C
  rw [product_union, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (disjoint_product.mpr (Or.inr h)))]

private lemma crossFormula (d : ℤ) :
    GW.C (shift X b) K d =
      GW.C X X (d + b) + GW.C X X (-(d + b) + c) := by
  change GW.C (GW.sh X b) (X ∪ GW.sh X c) d = _
  rw [GW.cshift, crossSplit X X (GW.sh X c) XdisC, GW.swap X (GW.sh X c), GW.cshift]

private lemma crossK (d : ℤ) :
    GW.C (shift X b) K d = GW.C (shift X b) K (5242880 - d) := by
  have e₁ : -(d + (b : ℤ)) + c = 5242880 - d + b := by
    unfold b c
    omega
  have e₂ : -(5242880 - d + (b : ℤ)) + c = d + b := by
    unfold b c
    omega
  rw [crossFormula, crossFormula, e₁, e₂, Nat.add_comm]

private lemma crossEquiv {Z : Finset ℕ} (hne : Z.Nonempty)
    (ha : Disjoint Z (shift X a)) (hb : Disjoint Z (shift X b)) :
    (∀ d : ℕ, 0 < d → R (Z ∪ shift X a) d = R (Z ∪ shift X b) d) ↔
      ∀ d : ℤ, GW.C (shift X b) Z d = GW.C (shift X b) Z (5242880 - d) := by
  have ha' : Disjoint (GW.sh (shift X b) 5242880) Z := by
    rw [crossShift]
    exact ha.symm
  have h := (Conjectures.TriangleLogSaving.Gw06 (shift X b) Z 5242880
    (by decide) crossNonempty hne hb.symm ha').1
  change (∀ d : ℕ, 0 < d →
    R (GW.sh (shift X b) 5242880 ∪ Z) d = R (shift X b ∪ Z) d) ↔
    (∀ d : ℤ, GW.C (shift X b) Z d = GW.C (shift X b) Z (5242880 - d)) at h
  rw [crossShift, union_comm (shift X a) Z, union_comm (shift X b) Z] at h
  exact h

theorem same : ∀ d : ℕ, 0 < d → R S d = R T d := by
  have hK : K.Nonempty := ⟨8000049, mem_union.mpr (Or.inl Xlo)⟩
  exact (crossEquiv hK KdisA KdisB).mpr crossK

private lemma crossUpper {t z : ℕ} (ht : t ≤ c) (hz : z ∈ shift X t) : z ≤ n := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have h := (mem_Icc.mp (Xbounds hx)).2
  unfold c at ht
  unfold n
  omega

private lemma crossZero {W : Finset ℕ} (hsub : W ⊆ U) {t d : ℕ}
    (ht : t ≤ c) (hd : n < d) : R ((K ∪ shift X t) ∪ W) d = 0 := by
  have upper (z : ℕ) (hz : z ∈ (K ∪ shift X t) ∪ W) : z ≤ n := by
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · rcases mem_union.mp hz with hz | hz
        · exact (mem_Icc.mp (Xbounds hz)).2.trans (by decide : 10722819 ≤ n)
        · exact crossUpper (le_refl c) hz
      · exact crossUpper ht hz
    · exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hsub hz)).1).1).2
  unfold R
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := upper (z + d) (mem_filter.mp hz).2
  omega

set_option maxHeartbeats 600000 in
theorem cross {W : Finset ℕ} (hsub : W ⊆ U) (hne : W.Nonempty)
    (hd : Disjoint W (S ∪ T))
    (he : ∀ d ∈ Finset.Icc 1 n, R (S ∪ W) d = R (T ∪ W) d) :
    (∀ x ∈ X, ∀ w ∈ W, ∃ y ∈ X, ∃ v ∈ W, w + v = x + y + c) ∧
      W.min' hne + W.max' hne = 23999068 := by
  have hS : Disjoint W (K ∪ shift X a) := (disjoint_union_right.mp hd).1
  have hT : Disjoint W (K ∪ shift X b) := (disjoint_union_right.mp hd).2
  obtain ⟨hK, ha⟩ := disjoint_union_right.mp hS
  have hb := (disjoint_union_right.mp hT).2
  have hne' : (K ∪ W).Nonempty := hne.mono subset_union_right
  have ha' : Disjoint (K ∪ W) (shift X a) := disjoint_union_left.mpr ⟨KdisA, ha⟩
  have hb' : Disjoint (K ∪ W) (shift X b) := disjoint_union_left.mpr ⟨KdisB, hb⟩
  have both : ∀ d : ℤ, GW.C (shift X b) (K ∪ W) d =
      GW.C (shift X b) (K ∪ W) (5242880 - d) := by
    apply (crossEquiv hne' ha' hb').mp
    intro d hd'
    rw [union_right_comm K W (shift X a), union_right_comm K W (shift X b)]
    by_cases h : d ≤ n
    · exact he d (mem_Icc.mpr ⟨hd', h⟩)
    · exact (crossZero hsub (by decide : a ≤ c) (lt_of_not_ge h)).trans
        (crossZero hsub (by decide : b ≤ c) (lt_of_not_ge h)).symm
  have symW (d : ℤ) :
      GW.C (shift X b) W d = GW.C (shift X b) W (5242880 - d) := by
    have h := both d
    rw [crossSplit _ _ _ hK.symm, crossSplit _ _ _ hK.symm, crossK d] at h
    exact Nat.add_left_cancel h
  have has : Disjoint (GW.sh (shift X b) 5242880) W := by
    rw [crossShift]
    exact ha.symm
  have h6 := Conjectures.TriangleLogSaving.Gw06 (shift X b) W 5242880
    (by decide) crossNonempty hne hb.symm has
  obtain ⟨pairs, ends⟩ := h6.2 (h6.1.mpr symW)
  constructor
  · intro x hx w hw
    have hp : x + b ∈ shift X b := mem_image_of_mem (fun z => z + b) hx
    obtain ⟨q, hq, v, hv, e⟩ := pairs _ hp _ hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    refine ⟨y, hy, v, hv, ?_⟩
    change w + v = (x+b)+(y+b)+5242880 at e
    rw [e]
    unfold b c
    ring
  · have hlo : 8000049 + b ∈ shift X b := mem_image_of_mem (fun z => z + b) Xlo
    have hhi : 10722819 + b ∈ shift X b := mem_image_of_mem (fun z => z + b) Xhi
    have hp : shift X b ⊆ Icc (8000049 + b) (10722819 + b) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      obtain ⟨hl, hu⟩ := mem_Icc.mp (Xbounds hx)
      exact mem_Icc.mpr ⟨Nat.add_le_add_right hl b, Nat.add_le_add_right hu b⟩
    have hw : W ⊆ Icc (W.min' hne) (W.max' hne) := by
      intro w hw
      exact mem_Icc.mpr ⟨W.min'_le w hw, W.le_max' w hw⟩
    exact ends _ _ _ _ hlo hhi hp (W.min'_mem hne) (W.max'_mem hne) hw

end GW5
