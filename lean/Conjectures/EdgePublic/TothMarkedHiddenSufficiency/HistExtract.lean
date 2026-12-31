import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.HistPairedSwaps

/-
Adapted from WindowCouplingPrep.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: Keep the arc indices in the effective-edge witness. Restrict the
common good event to either of two independent continuations and prove
their segment permutations have disjoint supports.
-/
namespace History726

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
noncomputable section


lemma good_restrict {d l r k R a_h h h' : ℕ}
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    (ι : Fin h' → Fin h) (hi : Function.Injective ι) :
    PairSep d l R h' (e ∘ ι) ∧ GoodH d l r k R a_h h' z t (e ∘ ι) n w := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hgood
  exact ⟨fun i j hij => hsep _ _ (hi.ne hij), fun i => h₁ (ι i), fun i => h₂ (ι i),
    fun i j hij => h₃ _ _ (hi.ne hij), fun i => h₄ (ι i), fun i j hij => h₅ _ _ (hi.ne hij)⟩

def owned {d l k h : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (e : Fin h → E d l) (x : Fin k) : Prop :=
  ∃ i, (e i).1 ∈ inArc σ T hT x ∨ edgeEnd2 (e i) ∈ inArc σ T hT x

lemma owned_disjoint {d l r k R a_h i j : ℕ}
    {z : X d l} {t : BoxInj d l r k} {e : Fin (i+j) → E d l} {n : ℕ} {w : Fin n → E d l}
    (hgood : GoodH d l r k R a_h (i+j) z t e n w) {u v : Fin k}
    (hu : owned (net d l n w) (shiftedCut t z) (shiftedCut_injective t z)
      (e ∘ Fin.castAdd j) u)
    (hv : owned (net d l n w) (shiftedCut t z) (shiftedCut_injective t z)
      (e ∘ Fin.natAdd i) v) : u ≠ v := by
  intro heq
  subst v
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have hne : Fin.castAdd j a ≠ Fin.natAdd i b := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at he
    omega
  exact hgood.2.2.2.2 _ _ hne u ⟨ha,hb⟩

lemma count_split {d l R a_h i j : ℕ} (e : Fin (i+j) → E d l) {n : ℕ} (w : Fin n → E d l) :
    ballEffCount d l R a_h (i+j) e n w =
      ballEffCount d l R a_h i (e ∘ Fin.castAdd j) n w +
      ballEffCount d l R a_h j (e ∘ Fin.natAdd i) n w := by
  classical
  let f : E d l → Prop := fun x => isEffBallList d l a_h x (subseqIn (edgeBall d l R x.1) n w)
  have hf := cardCat f (e ∘ Fin.castAdd j) (e ∘ Fin.natAdd i)
  rw [show Fin.append (e ∘ Fin.castAdd j) (e ∘ Fin.natAdd i) = e from
    Fin.append_castAdd_natAdd (f := e)] at hf
  exact hf

lemma extract_owned {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let m := ballEffCount d l R a_h h e n w
    ∃ (a b : Fin m → Fin k),
      Function.Injective a ∧ Function.Injective b ∧ (∀ s₁ s₂, a s₁ ≠ b s₂) ∧
      (∀ s, owned σ T hT e (a s) ∧ owned σ T hT e (b s)) ∧
      ∀ (τ : Equiv.Perm (Fin k)) (q : ℕ),
        let σ' := σ * liftPerm T hT τ
        let π' := segPerm σ T hT * τ
        let ρ_seg := ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
        |ranks d l (σ' * net d l h e) q - η * ranksK k (π' * ρ_seg) q| ≤
          (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) +
          maxUncut σ T +
          (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
            (fun x => |(∑ y ∈ orbitOf (π' * ρ_seg) x, segWeight σ T hT y) -
              (lenK k (π' * ρ_seg) x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
          (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
          |cutMass σ T hT - η| := by
  classical
  intro σ T hT m
  obtain ⟨hmatch, hno_cut, hno_orb, heff_arcs, heff_disj⟩ := hgood
  have hdisj := pairSep_imp_disj_ends hR hsep
  let P (i : Fin h) : Bool := decide (isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w))
  let effL : List (Fin h) := (List.finRange h).filter (fun i => P i)
  have hP_false : ∀ i : Fin h, P i = false → ¬ isEffEdge d l a_h σ (e i) := by
    intro i hpf heff
    have hball : isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w) := (hmatch i).mp heff
    simp [P, hball] at hpf
  have heffL_nd : effL.Nodup := (List.nodup_finRange h).filter _
  have heffL_len : effL.length = m := by
    dsimp only [effL, m, ballEffCount]
    have hto : effL.toFinset = Finset.univ.filter (fun i : Fin h =>
        isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)) := by
      ext i; simp [effL, P]
    rw [← List.toFinset_card_of_nodup heffL_nd, hto]
  -- Index elements of `effL` by `Fin m`:
  let idx (s : Fin m) : Fin h := effL.get (s.cast heffL_len.symm)
  have hidx_inj : Function.Injective idx := fun s₁ s₂ heq => by
    have hget := (List.nodup_iff_injective_get.mp heffL_nd) heq
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  have hidx_eff : ∀ s : Fin m, isEffEdge d l a_h σ (e (idx s)) := fun s => by
    have hmem : idx s ∈ effL := List.get_mem effL (s.cast heffL_len.symm)
    have hPtrue : P (idx s) = true := (List.mem_filter.mp hmem).2
    exact (hmatch (idx s)).mpr (of_decide_eq_true hPtrue)
  -- Choose `a s, b s : Fin k` containing the two endpoints of `e (idx s)`:
  let a (s : Fin m) : Fin k := Classical.choose (heff_arcs (idx s) (hidx_eff s)).1
  let b (s : Fin m) : Fin k := Classical.choose (heff_arcs (idx s) (hidx_eff s)).2.1
  have hu_mem : ∀ s : Fin m, (e (idx s)).1 ∈ inArc σ T hT (a s) :=
    fun s => Classical.choose_spec (heff_arcs (idx s) (hidx_eff s)).1
  have hv_mem : ∀ s : Fin m, edgeEnd2 (e (idx s)) ∈ inArc σ T hT (b s) :=
    fun s => Classical.choose_spec (heff_arcs (idx s) (hidx_eff s)).2.1
  have ha_inj : Function.Injective a := fun s₁ s₂ heq => by
    by_contra hne
    exact heff_disj (idx s₁) (idx s₂) (fun h => hne (hidx_inj h)) (a s₁)
      ⟨Or.inl (hu_mem s₁), Or.inl (heq ▸ hu_mem s₂)⟩
  have hb_inj : Function.Injective b := fun s₁ s₂ heq => by
    by_contra hne
    exact heff_disj (idx s₁) (idx s₂) (fun h => hne (hidx_inj h)) (b s₁)
      ⟨Or.inr (hv_mem s₁), Or.inr (heq ▸ hv_mem s₂)⟩
  have hab_disj : ∀ s₁ s₂ : Fin m, a s₁ ≠ b s₂ := fun s₁ s₂ heq => by
    by_cases hs : s₁ = s₂
    · subst hs
      exact (heff_arcs (idx s₁) (hidx_eff s₁)).2.2 (a s₁) ⟨hu_mem s₁, heq ▸ hv_mem s₁⟩
    · exact heff_disj (idx s₁) (idx s₂) (fun h => hs (hidx_inj h)) (a s₁)
        ⟨Or.inl (hu_mem s₁), Or.inr (heq ▸ hv_mem s₂)⟩
  have hsum_w : (∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))) ≤
      ∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) := by
    calc ∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))
        ≤ ∑ s : Fin m, (segWeightAt σ T hT (e (idx s)).1 + segWeightAt σ T hT (edgeEnd2 (e (idx s)))) :=
          Finset.sum_le_sum fun s _ => add_le_add (segWeight_le_segWeightAt σ T hT (hu_mem s)) (segWeight_le_segWeightAt σ T hT (hv_mem s))
      _ = ∑ i ∈ Finset.univ.image idx,
            (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) := by
          rw [Finset.sum_image (fun s₁ _ s₂ _ h => hidx_inj h)]
      _ ≤ ∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => add_nonneg (segWeightAt_nonneg σ T hT _) (segWeightAt_nonneg σ T hT _)
  -- Show `(effL.map step).prod = ((finRange m).map (fun s => swap (u s) (v s))).prod`:
  have hprod_eq : (effL.map (fun i => step d l (e i))).prod =
      ((List.finRange m).map (fun s => Equiv.swap (e (idx s)).1 (edgeEnd2 (e (idx s))))).prod := by
    have hlist_eq : effL = (List.finRange m).map idx := by
      apply List.ext_get (by simp [heffL_len])
      intro p hp1 hp2
      simp [idx]
    conv_lhs => rw [hlist_eq]
    rw [List.map_map]
    congr 1
  refine ⟨a, b, ha_inj, hb_inj, hab_disj,
    fun s => ⟨⟨idx s, Or.inl (hu_mem s)⟩, ⟨idx s, Or.inr (hv_mem s)⟩⟩, ?_⟩
  intro τ q σ' π' ρ_seg
  have h1 := ranks_mul_net_sub_eff_le σ T hT τ e hdisj hno_cut hno_orb P hP_false q
  have h2 := ranks_disjoint_swaps_sub_ranksK_le hk1 σ T hT τ a b
    (fun s => (e (idx s)).1) (fun s => edgeEnd2 (e (idx s)))
    ha_inj hb_inj hab_disj hu_mem hv_mem hη q
  rw [hprod_eq] at h1
  have htri := abs_sub_le (ranks d l (σ' * net d l h e) q)
    (ranks d l (σ' * ((List.finRange m).map (fun s => Equiv.swap (e (idx s)).1 (edgeEnd2 (e (idx s))))).prod) q)
    (η * ranksK k (π' * ρ_seg) q)
  linarith

end
end History726
