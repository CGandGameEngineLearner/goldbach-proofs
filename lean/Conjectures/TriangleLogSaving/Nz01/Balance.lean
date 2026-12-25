import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Based on NF01 by rainbowxxx, CGandGameEngineLearner/goldbach-proofs.
Modified for NZ01. The even exponent construction balances every residue. -/

noncomputable section
namespace Nz01Proof
open Finset Filter MeasureTheory Set
open scoped Classical

lemma triple_mod {n M a : ℕ} {P U V : Finset ℕ}
    (hPU : Disjoint P U) (hPV : Disjoint P V) (hUV : Disjoint U V)
    (hp : ∀ q ∈ P, Nat.Prime (n - q))
    (hu : ∀ q ∈ U, ¬ Nat.Prime (n - q))
    (hv : ∀ q ∈ V, ¬ Nat.Prime (n - q)) :
    let W := (P ∪ U ∪ V).filter (fun q => q % M = a)
    W.card = (P.filter (fun q => q % M = a)).card +
      (U.filter (fun q => q % M = a)).card + (V.filter (fun q => q % M = a)).card ∧
    (W.filter (fun q => ¬ Nat.Prime (n - q))).card =
      (U.filter (fun q => q % M = a)).card + (V.filter (fun q => q % M = a)).card := by
  intro W
  let f := fun q : ℕ => q % M = a
  have hsum : W = P.filter f ∪ U.filter f ∪ V.filter f := by
    simp only [W, Finset.filter_union, f]
  have hpu' : Disjoint (P.filter f) (U.filter f) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPU
  have hpv' : Disjoint (P.filter f) (V.filter f) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPV
  have huv' : Disjoint (U.filter f) (V.filter f) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hUV
  have hj : Disjoint (P.filter f ∪ U.filter f) (V.filter f) :=
    Finset.disjoint_union_left.mpr ⟨hpv', huv'⟩
  constructor
  · rw [hsum, Finset.card_union_of_disjoint hj, Finset.card_union_of_disjoint hpu']
  · have hw : W.filter (fun q => ¬ Nat.Prime (n - q)) = U.filter f ∪ V.filter f := by
      rw [hsum]
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨((⟨hq, _⟩ | hq) | hq), hn⟩
        · exact (hn (hp q hq)).elim
        · exact Or.inl hq
        · exact Or.inr hq
      · rintro (hq | hq)
        · exact ⟨Or.inl (Or.inr hq), hu q hq.1⟩
        · exact ⟨Or.inr hq, hv q hq.1⟩
    rw [hw, Finset.card_union_of_disjoint huv']

lemma cell_add {M a : ℕ} (P Q I : Finset ℕ) :
    (((P ∪ Q) ∩ I).filter (fun q => q % M = a)).card ≤
    ((P ∩ I).filter (fun q => q % M = a)).card +
    ((Q ∩ I).filter (fun q => q % M = a)).card := by
  rw [Finset.union_inter_distrib_right, Finset.filter_union]
  exact Finset.card_union_le _ _

lemma cell_six {M a T : ℕ} {P U V Q R S I : Finset ℕ}
    (hp : ((P ∩ I).filter (fun q => q % M = a)).card ≤ T / 6)
    (hu : ((U ∩ I).filter (fun q => q % M = a)).card ≤ T / 6)
    (hv : ((V ∩ I).filter (fun q => q % M = a)).card ≤ T / 6)
    (hq : ((Q ∩ I).filter (fun q => q % M = a)).card ≤ T / 6)
    (hr : ((R ∩ I).filter (fun q => q % M = a)).card ≤ T / 6)
    (hs : ((S ∩ I).filter (fun q => q % M = a)).card ≤ T / 6) :
    (((P ∪ U ∪ V ∪ (Q ∪ R ∪ S)) ∩ I).filter (fun q => q % M = a)).card ≤ T := by
  have h := cell_add (M := M) (a := a)
  have h1 := h P U I
  have h2 := h (P ∪ U) V I
  have h3 := h Q R I
  have h4 := h (Q ∪ R) S I
  have h5 := h (P ∪ U ∪ V) (Q ∪ R ∪ S) I
  omega

end Nz01Proof
