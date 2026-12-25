import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

/- SPDX-License-Identifier: Apache-2.0
The round and split equivalences are adapted from OpenAI/math,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaAV/SF/Assembly/Rounds.lean.
Here the encoding is arbitrary. The marginal laws are proved directly
from the finite-coordinate fractions in the public interface. -/
noncomputable section
open Conjectures.Bsd.ShaAvSfRestV1.TermAsm
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Filter Topology

namespace RoundMarginal

private abbrev U : Ultrafilter (Finset ℕ) := Ultrafilter.of atTop

private def avg (P : TapeBits → Prop) (B : Finset ℕ) : ℝ :=
  frac (fun x : B → Bool => P (truncBits x))

private lemma conv (P : TapeBits → Prop) :
    Tendsto (avg P) U.toFilter (𝓝 (prob P)) := by
  have mem (B : Finset ℕ) : avg P B ∈ Set.Icc (0 : ℝ) 1 := by
    let T := {x : B → Bool // P (truncBits x)}
    change (Nat.card T : ℝ) / Nat.card (B → Bool) ∈ Set.Icc (0 : ℝ) 1
    have h := Nat.card_le_card_of_injective (Subtype.val : T → (B → Bool)) Subtype.val_injective
    constructor
    · positivity
    · apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast h
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (U.map (avg P)) (show Set.Icc (0 : ℝ) 1 ∈ _ from
      Eventually.of_forall (f := U.toFilter) mem)
  exact tendsto_nhds_limUnder ⟨z,hz⟩

private lemma count {δ : Type} [Fintype δ] (P : δ → Prop) [DecidablePred P] :
    frac P = (∑ i, if P i then (1 : ℝ) else 0) / Nat.card δ := by
  unfold frac
  rw [Nat.card_eq_fintype_card (α := {i // P i}), Fintype.card_subtype, ← Finset.sum_filter]
  simp

variable {α β : Type*}

private lemma marginal (r : TapeBits → α × β) [Fintype β] (a : α) :
    prob (fun w => (r w).1 = a) = ∑ b, prob (fun w => r w = (a,b)) := by
  classical
  have t := tendsto_finsetSum (Finset.univ : Finset β)
    (fun b _ => conv (fun w => r w = (a,b)))
  refine tendsto_nhds_unique_of_eventuallyEq (conv _) t (.of_forall fun B => ?_)
  simp only [avg, count, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (r (truncBits i)).1 = a
  · simp [Prod.ext_iff, h]
  · simp [Prod.ext_iff, h]

private lemma changeLabels {r : TapeBits → α} (h : Balanced r) (f : α ≃ β) :
    Balanced (f ∘ r) where
  isLocal := by
    obtain ⟨B,hB⟩ := h.isLocal
    exact ⟨B, fun _ _ hw => congrArg f (hB hw)⟩
  finite := by
    letI := h.finite
    exact Finite.of_surjective f f.surjective
  prob_eq b := by
    simpa only [Function.comp_apply, f.apply_eq_iff_eq_symm_apply, Nat.card_congr f]
      using h.prob_eq (f.symm b)

private lemma first {r : TapeBits → α × β} (h : Balanced r) :
    Balanced (Prod.fst ∘ r) := by
  classical
  letI := h.finite
  obtain ⟨a,b⟩ := r (fun _ => false)
  letI : Finite α := Finite.of_surjective (@Prod.fst α β) (fun x => ⟨(x,b), rfl⟩)
  letI : Finite β := Finite.of_surjective (@Prod.snd α β) (fun x => ⟨(a,x), rfl⟩)
  letI : Nonempty β := ⟨b⟩
  letI := Fintype.ofFinite β
  refine ⟨?_, inferInstance, fun i => ?_⟩
  · obtain ⟨B,hB⟩ := h.isLocal
    exact ⟨B, fun _ _ hw => congrArg Prod.fst (hB hw)⟩
  · simp only [Function.comp_apply, marginal r, h.prob_eq, Nat.card_prod, Nat.cast_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    have hb : (Nat.card β : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := β)).ne'
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private def splitRound (u : ParamV) (k : ℕ) {n : ℕ} (j : Fin n) :
    Pref u n k j.succ ≃ Pref u n k j.castSucc × pΓ u :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Fin.snocEquiv (fun _ : Fin (j.val+1) => pΓ u)).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm

theorem proveRounds : SfAssemblyRounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u n k enc
    refine ⟨(Equiv.arrowProdEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) ((Equiv.curry ..).trans
        (Equiv.piCongrRight fun _ => enc))), ?_, ?_⟩
    · intro m; rfl
    · intro m a; rfl
  · exact fun u _ k j => ⟨splitRound u k j⟩
  · intro u n k j
    let e := splitRound u k j
    let f : ((Pref u n k j.castSucc × pΓ u) × pΓ u) ≃
        ((Pref u n k j.castSucc × pΓ u) × pΓ u) :=
      { toFun := fun ((p,b),y) => ((p,y-b),y)
        invFun := fun ((p,z),y) => ((p,y-z),y)
        left_inv := by simp [Function.LeftInverse]
        right_inv := by simp [Function.RightInverse, Function.LeftInverse] }
    refine ⟨(Equiv.prodCongr e (Equiv.refl _)).trans f, fun p b y => ⟨e.symm (p,b), ?_⟩⟩
    change f (e (e.symm (p,b)), y) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · exact fun r f h => changeLabels h f
  · exact fun r h => ⟨first h, first (changeLabels h (Equiv.prodComm ..))⟩

end RoundMarginal
end

theorem Conjectures.Bsd.ShaAvSfAssemblyRounds :
    (Conjectures.Bsd.ShaAvSfRestV1.TermAsm.SfAssemblyRounds) :=
  RoundMarginal.proveRounds
