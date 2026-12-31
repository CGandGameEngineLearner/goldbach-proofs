import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingLayers

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Merged one-step transition for the remaining network using `ω` on `occAt ∪ remBlockedAtLayer`
and an independent copy `ω'` on free edges. -/
def remMergedStep (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (s : Fin (numLayers d N)) (u : Tor d L) : Tor d L :=
  let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
  if u ∈ B ∨ mate (layerM hd s) u ∈ B then layerPerm hL hd ω s u
  else layerPerm hL hd ω' s u

set_option maxHeartbeats 700000 in
/-- Merged walk along schedule `lay`. -/
def remMergedWalk (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (lay : ℕ → Fin (numLayers d N))
    (u : Tor d L) : ℕ → Tor d L
  | 0 => u
  | k + 1 => γ.remMergedStep P ω ω' (lay k) (γ.remMergedWalk P ω ω' lay u k)

set_option maxHeartbeats 700000 in
/-- Deterministic walk determined by a jump-index subset `J_set : Finset ℕ`. -/
def detWalkSeq (hd : 0 < d) (lay : ℕ → Fin (numLayers d N)) (J_set : Finset ℕ) (u : Tor d L) : ℕ → Tor d L
  | 0 => u
  | k + 1 =>
    let cur := detWalkSeq hd lay J_set u k
    if k ∈ J_set then mate (layerM hd (lay k)) cur else cur

set_option maxHeartbeats 700000 in
lemma rhoT_detWalkSeq_le_card (hd : 0 < d) (lay : ℕ → Fin (numLayers d N)) (J_set : Finset ℕ)
    (u : Tor d L) (k : ℕ) :
    rhoT (detWalkSeq hd lay J_set u k) u ≤ ((J_set ∩ Finset.range k).card : ℝ) := by
  induction k with
  | zero => simp [detWalkSeq, rhoT_self]
  | succ k ih =>
    rw [Finset.range_add_one, detWalkSeq]
    by_cases hk : k ∈ J_set
    · have hnot : k ∉ J_set ∩ Finset.range k := by simp
      have hcard : (insert k (J_set ∩ Finset.range k)).card = (J_set ∩ Finset.range k).card + 1 :=
        Finset.card_insert_of_notMem hnot
      have htri := rhoT_tri (mate (layerM hd (lay k)) (detWalkSeq hd lay J_set u k))
        (detWalkSeq hd lay J_set u k) u
      have h1 := rhoT_mate_le_one (layerM hd (lay k)) (detWalkSeq hd lay J_set u k)
      simp only [hk, ite_true, Finset.inter_insert_of_mem hk, hcard, Nat.cast_add, Nat.cast_one]; linarith
    · simp only [hk, ite_false, Finset.inter_insert_of_notMem hk]; exact ih

set_option maxHeartbeats 700000 in
lemma remMergedWalk_eq_detWalkSeq (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (lay : ℕ → Fin (numLayers d N))
    (u : Tor d L) (K : ℕ) :
    let J_act : Finset ℕ := (Finset.range K).filter (fun k =>
      γ.remMergedWalk P ω ω' lay u (k + 1) ≠ γ.remMergedWalk P ω ω' lay u k)
    ∀ k ≤ K, γ.remMergedWalk P ω ω' lay u k = detWalkSeq hd lay J_act u k := by
  intro J_act k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    unfold detWalkSeq; dsimp only
    rw [← hprev]
    have hstep_cases : γ.remMergedWalk P ω ω' lay u (k + 1) = γ.remMergedWalk P ω ω' lay u k ∨
        γ.remMergedWalk P ω ω' lay u (k + 1) = mate (layerM hd (lay k)) (γ.remMergedWalk P ω ω' lay u k) := by
      simp only [remMergedWalk, remMergedStep, layerPerm, Equiv.coe_fn_mk]; split_ifs <;> simp
    by_cases hne : γ.remMergedWalk P ω ω' lay u (k + 1) ≠ γ.remMergedWalk P ω ω' lay u k
    · have hmem : k ∈ J_act := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      simp only [hmem, ite_true]
      exact hstep_cases.resolve_left hne
    · push Not at hne
      have hnot : k ∉ J_act := fun h => (Finset.mem_filter.mp h).2 hne
      simp only [hnot, ite_false]; exact hne

set_option maxHeartbeats 700000 in
private lemma remExp_bit (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (i : SwIdx d L N hd) (hi : i ∈ γ.freeSw)
    (g : SwCfg d L N hd → ℝ)
    (hg : ∀ a b : SwCfg d L N hd, (∀ j, j ≠ i → a j = b j) → g a = g b)
    (r : Bool → ℝ) :
    γ.remExp β q (fun a => g a * r (a i)) =
    ((1-swProb β q i)*r false + swProb β q i*r true) * γ.remExp β q g := by
  let k : γ.freeSw := ⟨i,hi⟩
  let p := fun j : γ.freeSw => swProb β q j.1
  let w := fun (a : γ.freeSw → Bool) j => if a j then p j else 1 - p j
  let c := (1-p k)*r false + p k*r true
  let flip := fun (a : γ.freeSw → Bool) j => if j = k then !(a j) else a j
  have hinv : Function.Involutive flip := by
    intro a; funext j; by_cases hj : j = k <;> simp [flip,hj]
  let f := fun a : γ.freeSw → Bool => (∏ j, w a j) * (g (γ.extendFree a) * r (a k)) -
    c * ((∏ j, w a j) * g (γ.extendFree a))
  have hflip : ∀ a, f (flip a) = -f a := by
    intro a
    have hg' : g (γ.extendFree (flip a)) = g (γ.extendFree a) := by
      apply hg; intro j hji
      by_cases hj : j ∈ γ.freeSw
      · have hne : (⟨j,hj⟩ : γ.freeSw) ≠ k := fun h => hji (congrArg Subtype.val h)
        simp [extendFree,hj,flip,hne]
      · simp [extendFree,hj]
    have hrest : (∏ j ∈ Finset.univ.erase k, w (flip a) j) = ∏ j ∈ Finset.univ.erase k, w a j := by
      apply Finset.prod_congr rfl; intro j hj
      simp only [w,flip,if_neg (Finset.mem_erase.mp hj).1]
    unfold f
    rw [hg', ← Finset.mul_prod_erase _ (w (flip a)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (w a) (Finset.mem_univ k), hrest]
    have hfk : flip a k = !(a k) := by simp [flip]
    cases ha : a k <;> simp only [w, c, hfk, ha, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true] <;> ring
  have he := Equiv.sum_comp hinv.toPerm f
  change (∑ a, f (flip a)) = ∑ a, f a at he
  simp_rw [hflip, Finset.sum_neg_distrib] at he
  have hz : ∑ a, f a = 0 := by linarith only [he]
  rw [γ.remExp_free,γ.remExp_free,Finset.mul_sum]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro a _
  have ht : γ.extendFree a i = a k := by simp [extendFree,hi,k]
  rw [ht]

set_option maxHeartbeats 700000 in
private lemma remLayer_expect (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (v w : Tor d L)
    (g : SwCfg d L N hd → ℝ)
    (hg : ∀ a b : SwCfg d L N hd, (∀ i, i ≠ Sum.inl (edgeSwOf hL hd s w) → a i = b i) → g a = g b) :
    γ.remLayerMat β P ω s v w * γ.remExp β q g =
      γ.remExp β q (fun a => g a * if γ.remMergedStep P ω a s w = v then 1 else 0) := by
  let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
  by_cases hB : w ∈ B ∨ mate (layerM hd s) w ∈ B
  · dsimp only [B] at hB
    unfold remLayerMat remMergedStep
    by_cases h : v = layerPerm hL hd ω s w
    · simp only [hB, ite_true, h, mul_one, one_mul]
    · simp only [hB, ite_true, h, Ne.symm h, ite_false, zero_mul, mul_zero]
      simp [remExp]
  · let e := edgeSwOf hL hd s w
    have hi : (Sum.inl e : SwIdx d L N hd) ∈ γ.freeSw := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hin | hin
      · obtain ⟨e',he,he'⟩ := Finset.mem_image.mp hin
        obtain ⟨⟨a,t⟩,_,ha⟩ := Finset.mem_image.mp he
        have heq : γ.fixedEdgeOf a t = e := ha.trans (Sum.inl.inj he')
        have ht : t = s := layer_eq_of_edgeSw_eq heq
        subst t
        rcases edgeSw_eq_cases heq with h1 | h1
        · exact hB (Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h1.symm⟩)))
        · exact hB (Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h1.symm⟩)))
      · obtain ⟨_,_,hc⟩ := Finset.mem_image.mp hin; cases hc
    let r := fun b : Bool => if (if b then mate (layerM hd s) w else w) = v then (1 : ℝ) else 0
    have hr : γ.remLayerMat β P ω s v w =
        (1 - swProb β q (Sum.inl e))*r false + swProb β q (Sum.inl e)*r true := by
      unfold remLayerMat
      rw [if_neg hB]
      by_cases hv : v = w
      · subst v; simp [hB,r,swProb,mate_ne hL]
      · by_cases hv' : v = mate (layerM hd s) w
        · simp only [hB, ite_false, hv, hv', r, swProb, Bool.false_eq_true, ite_true, Ne.symm hv]
          simp [Ne.symm hv, mate_ne hL, Ne.symm (mate_ne hL _ _)]
        · simp [hB,r,hv,hv',Ne.symm hv,Ne.symm hv',swProb]
    rw [hr, ← γ.remExp_bit _ hi g hg r]
    congr 1; funext a
    unfold remMergedStep
    rw [if_neg hB]; rfl

set_option maxHeartbeats 700000 in
/-- Average over fresh `ω'` of `1_{staysInBox ∧ end = v}` equals `remSegBoxSeq v u` when `lay` is
injective on `Fin K` (so fresh switches at distinct steps `0 ≤ k < K` are independent). -/
lemma remSegBoxSeq_eq_remExp_merged (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) {K : ℕ}
    (hlay_inj : ∀ a < K, ∀ b < K, lay a = lay b → a = b) (u v : Tor d L) (hu : u ∈ boxT x₀ A) :
    γ.remSegBoxSeq β P ω x₀ A lay K v u =
      γ.remExp β q (fun ω' =>
        if (∀ k ≤ K, γ.remMergedWalk P ω ω' lay u k ∈ boxT x₀ A) ∧
          γ.remMergedWalk P ω ω' lay u K = v then (1 : ℝ) else 0) := by
  -- Induction on `K`: at step `K + 1`, the free edge at layer `lay K` is independent of steps `< K`!
  induction K generalizing v with
  | zero =>
    by_cases h : u = v
    · subst v; simp [remSegBoxSeq,remExp,remMergedWalk,hu,γ.sum_remMass_eq_one]
    · simp [remSegBoxSeq,remExp,remMergedWalk,hu,h,Ne.symm h,Matrix.one_apply]
  | succ K ih =>
    let X := fun a : SwCfg d L N hd => γ.remMergedWalk P ω a lay u
    let g := fun w (a : SwCfg d L N hd) =>
      if (∀ k ≤ K, X a k ∈ boxT x₀ A) ∧ X a K = w then (1 : ℝ) else 0
    have hk : ∀ w, γ.remSegBoxSeq β P ω x₀ A lay K w u = γ.remExp β q (g w) :=
      ih (fun a ha b hb => hlay_inj a (by omega) b (by omega))
    have hg (w : Tor d L) (a b : SwCfg d L N hd)
        (he : ∀ i, i ≠ Sum.inl (edgeSwOf hL hd (lay K) w) → a i = b i) : g w a = g w b := by
      have hh : ∀ k ≤ K, X a k = X b k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro h
          change γ.remMergedStep P ω a (lay k) (X a k) = γ.remMergedStep P ω b (lay k) (X b k)
          rw [ihk (by omega)]
          have he' := he (Sum.inl (edgeSwOf hL hd (lay k) (X b k))) (fun hc => by
            have heq := layer_eq_of_edgeSw_eq (Sum.inl.inj hc)
            have := hlay_inj k (by omega) K (by omega) heq
            omega)
          simp only [remMergedStep, layerPerm, Equiv.coe_fn_mk, he']
      have hall : (∀ k ≤ K, X a k ∈ boxT x₀ A) ↔ ∀ k ≤ K, X b k ∈ boxT x₀ A := by
        exact forall_congr' fun k => forall_congr' fun hk => by rw [hh k hk]
      simp only [g,hall,hh K le_rfl]
    let f := fun w a => if v ∈ boxT x₀ A ∧ w ∈ boxT x₀ A then
        g w a * (if γ.remMergedStep P ω a (lay K) w = v then (1:ℝ) else 0)
      else 0
    have hstep : ∀ w, γ.remLayerBox β P ω x₀ A (lay K) v w *
        γ.remSegBoxSeq β P ω x₀ A lay K w u = γ.remExp β q (f w) := by
      intro w; rw [hk]
      by_cases hb : v ∈ boxT x₀ A ∧ w ∈ boxT x₀ A
      · simp only [remLayerBox, f, hb.1, hb.2, and_self, ite_true]
        exact γ.remLayer_expect P ω (lay K) v w _ (hg w)
      · simp [remLayerBox, f, hb,remExp]
    rw [remSegBoxSeq, Matrix.mul_apply]
    simp_rw [hstep]
    unfold remExp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (X a K)]
    · have hh : ((∀ k ≤ K+1, X a k ∈ boxT x₀ A) ∧ X a (K+1) = v) ↔
          ((v ∈ boxT x₀ A ∧ X a K ∈ boxT x₀ A) ∧ (∀ k ≤ K, X a k ∈ boxT x₀ A) ∧
            γ.remMergedStep P ω a (lay K) (X a K) = v) := by
        constructor
        · rintro ⟨hh, ht⟩
          exact ⟨⟨ht ▸ hh _ le_rfl, hh _ (by omega)⟩,fun k h => hh k (by omega),ht⟩
        · rintro ⟨⟨hv,_⟩,hh,ht⟩
          refine ⟨fun k h => ?_,ht⟩
          rcases Nat.eq_or_lt_of_le h with rfl | hl
          · exact (show X a (K+1) = v from ht).symm ▸ hv
          · exact hh k (by omega)
      change f (X a K) a = if (∀ k ≤ K+1, X a k ∈ boxT x₀ A) ∧ X a (K+1) = v then 1 else 0
      simp only [f,g,hh, eq_self, and_true]
      split_ifs <;> simp_all only [and_true, true_and, false_and, and_false, mul_one, one_mul, mul_zero, zero_mul,
        not_true_eq_false] <;> grind
    · intro w _ hw; simp [f,g, Ne.symm hw]
    · simp

end GoodTraj
end
end TothOCW
