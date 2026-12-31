import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GridTransfer
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.PathCylinderAlgebra

namespace TothOCW

noncomputable section
open MeasureTheory
open scoped Classical

def gridFrac (j : ℕ) (q : ℚ) : ℚ :=
  min (j : ℚ) (max 0 q) - (⌊min (j : ℝ) (max 0 (q : ℝ))⌋₊ : ℚ)

lemma grid_denominator (j : ℕ) (S : Finset ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ {N : ℕ}, 0 < N → m ∣ N → ∀ q ∈ S,
      let t := min (j : ℝ) (max 0 (q : ℝ))
      ∃ r : ℕ, r ≤ N ∧ (t - (⌊t⌋₊ : ℝ)) * (N : ℝ) = r ∧ (⌊t⌋₊ = j → r = 0) := by
  let m := ∏ q ∈ S, (gridFrac j q).den
  refine ⟨m, Finset.prod_pos fun q _ => (gridFrac j q).den_pos, ?_⟩
  intro N hN hm q hq t
  let f := gridFrac j q
  have hf : (f : ℝ) = t - (⌊t⌋₊ : ℝ) := by simp [f,gridFrac,t]
  have ht : 0 ≤ t := le_min (Nat.cast_nonneg _) (le_max_left _ _)
  have hlo : 0 ≤ (f : ℝ) := by rw [hf]; exact sub_nonneg.mpr (Nat.floor_le ht)
  have hhi : (f : ℝ) < 1 := by rw [hf]; linarith [Nat.lt_floor_add_one t]
  have hden : f.den ∣ N := dvd_trans (Finset.dvd_prod_of_mem (fun q => (gridFrac j q).den) hq) hm
  obtain ⟨k,hk⟩ := hden
  let r := f.num.natAbs * k
  have hden0 : 0 < (f.den : ℝ) := Nat.cast_pos.mpr f.den_pos
  have he : (f : ℝ) * N = r := by
    have hn : 0 ≤ (f.num : ℝ) := by
      rw [Rat.cast_def] at hlo
      simpa using (le_div_iff₀ hden0).mp hlo
    rw [hk,Rat.cast_def]
    unfold r
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hn]
    field_simp
  refine ⟨r, Nat.cast_le (α := ℝ) |>.mp ?_, hf ▸ he, ?_⟩
  · rw [← he]
    exact mul_le_of_le_one_left (by positivity) hhi.le
  · intro h
    have ha : t ≤ (j : ℝ) := min_le_left _ _
    have hb := Nat.floor_le ht
    rw [h] at hb
    rw [hf,h,le_antisymm ha hb,sub_self,zero_mul] at he
    exact Nat.cast_eq_zero.mp he.symm

variable {d L N j H M K n R : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {β : ℝ} {Ω Ξ : Type} {x y : Fin d → ℤ} {Nproc : GridDir d → ℝ → Ξ → ℕ}
  {perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)}

def gridOrbit (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ) (x : Fin d → ℤ)
    (ω : Ω) (k : ℕ) := ((perm β ω : (Fin d → ℤ) → Fin d → ℤ)^[k]) x

def gridHitSet (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ)
    (x y : Fin d → ℤ) (B : Set (PathSpace d)) (j H : ℕ) : Set Ω :=
  {ω | (∀ k : ℕ, 0 < k → k ≤ H → gridOrbit perm β x ω k ≠ x) ∧
    (0 < j ∧ gridOrbit perm β x ω j = y ∧
      ∀ k : ℕ, 0 < k → k < j → gridOrbit perm β x ω k ∉ ({x,y} : Finset (Fin d → ℤ))) ∧
    recXFn perm β x j ω ∈ B}

structure GridAgrees (hL : Even L) (hd : 0 < d) (N R H : ℕ)
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ) (x : Fin d → ℤ)
    (ω : Ω) (z : EdgeCfg d L N hd) : Prop where
  inside : ∀ k ≤ H, gridOrbit perm β x ω k ∈ cubeZ 0 R
  whole : ∀ k ≤ H, redT (L := L) (gridOrbit perm β x ω k) =
    ((edgeTorusPerm hL hd z : Tor d L → Tor d L)^[k]) (redT x)
  part : ∀ k < H, ∀ r : ℕ, ∀ hr : r ≤ N,
    let v := perm ((r : ℝ) * (β / (N : ℝ))) ω (gridOrbit perm β x ω k)
    v ∈ cubeZ 0 R ∧ redT (L := L) v =
      segPerm hL hd (mkSwCfg z (fun _ => false)) 0 (2*d*r)
        (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left (2*d) hr)
        (redT (L := L) (gridOrbit perm β x ω k))

lemma grid_hit_of_late {ω : Ω} {z : EdgeCfg d L N hd} {ξ : Ξ}
    (γ : GoodTraj d L N j hL hd hN (redT x) (redT y) M K)
    (hlate : γ.lateGridEvent H z)
    (ha : GridAgrees hL hd N R (H+j+1) perm β x ω z)
    (hR : 2*R < L) (hx : rhoZ x 0 + K ≤ (R : ℝ))
    (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ)) (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0)
    (hb : 0 < β) (hg : GoodRW Nproc x y β n (M+2) K j ξ)
    (hy : gridWalk Nproc x ξ ((j : ℝ) * β) = y)
    (he : ∀ a : Fin j, ∀ r : ℕ, ∀ hr : r ≤ N,
      γ.pos a ⟨2*d*r, Nat.lt_succ_of_le (Nat.mul_le_mul_left (2*d) hr)⟩ =
        redT (gridWalk Nproc x ξ (gridTime β N a.val r)))
    {S : Finset ℚ} (hS : ∀ q ∈ S,
      let t := min (j : ℝ) (max 0 (q : ℝ))
      ∃ r : ℕ, r ≤ N ∧ (t - (⌊t⌋₊ : ℝ)) * (N : ℝ) = r ∧ (⌊t⌋₊ = j → r = 0))
    {P : ℕ → (S → Fin d → ℤ) → Prop}
    (hP : P j (fun q => (recYFn Nproc β x j ξ).2 q.val)) :
    ω ∈ gridHitSet perm β x y {p | P p.1 (fun q => p.2 q.val)} j H := by
  have hinside {t : ℝ} (ht : t ≤ (j : ℝ)*β) : gridWalk Nproc x ξ t ∈ cubeZ 0 R := by
    have hr : rhoZ (gridWalk Nproc x ξ t) x ≤ (K : ℝ) :=
      (rhoZ_le_of_grid_walk hmon h0 ht x).trans (Nat.cast_le.mpr hg.2.2.1)
    apply mem_cubeZ_iff_rhoZ_le.mpr
    linarith only [hr,hx,rhoZ_tri (gridWalk Nproc x ξ t) x 0]
  have hym : y ∈ cubeZ 0 R := hy ▸ hinside le_rfl
  obtain ⟨hj,ht⟩ := γ.realized_grid_first hlate.1
  have hy' : gridOrbit perm β x ω j = y :=
    redT_inj_on_cubeZ hR (ha.inside _ (by omega)) hym ((ha.whole _ (by omega)).trans hj)
  refine ⟨?_,⟨γ.hj1,hy',?_⟩,?_⟩
  · intro k hk hkH hkx
    have hk' := (ha.whole k (by omega)).symm.trans (congrArg (redT (L := L)) hkx)
    exact hlate.2.not_ge (((cycleLen_spec _ _).2.2.2 k hk hk').trans hkH)
  · intro k hk hkj hmem
    apply ht k hk hkj
    rw [← ha.whole _ (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    exact hmem.imp (congrArg _) (congrArg _)
  · change P j (fun q => (recXFn perm β x j ω).2 q.val)
    suffices eq : (fun q : S => (recXFn perm β x j ω).2 q.val) =
        (fun q : S => (recYFn Nproc β x j ξ).2 q.val) by rwa [eq]
    funext q
    let t := min (j : ℝ) (max 0 (q.val : ℝ))
    let k := ⌊t⌋₊
    have ht0 : 0 ≤ t := le_min (by positivity) (le_max_left _ _)
    have htj : t ≤ (j : ℝ) := min_le_left _ _
    have hk : k ≤ j := Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le ht0).trans htj)
    obtain ⟨r,hr,heq,hr0⟩ := hS q.val q.property
    have hτ : (t - (k : ℝ))*β = (r : ℝ)*(β / N) := by
      change (t - (k : ℝ)) * (N : ℝ) = r at heq
      rw [← heq, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    have htime : t*β = gridTime β N k r := by
      unfold gridTime
      rw [← hτ]
      ring
    change perm ((t - (k : ℝ))*β) ω (gridOrbit perm β x ω k) = gridWalk Nproc x ξ (t*β)
    rw [hτ]
    have hp := ha.part k (by omega) r hr
    apply redT_inj_on_cubeZ hR hp.1 (hinside (mul_le_mul_of_nonneg_right htj hb.le))
    rw [hp.2, htime, ha.whole _ (by omega)]
    rcases hk.eq_or_lt with heq' | hlt
    · have hzero := hr0 heq'
      subst r
      rw [heq', hj]
      simp [gridTime, hy, segPerm]
    · rw [γ.realized_grid_start hlate.1 ⟨k,hlt⟩ r hr, he] <;> exact hr


def gridFullHit (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ)
    (x y : Fin d → ℤ) (B : Set (PathSpace d)) (j : ℕ) : Set Ω :=
  ⋂ H, gridHitSet perm β x y B j H

variable [MeasurableSpace Ω]

lemma gridHit_meas (hπm : ∀ t z, Measurable (fun ω => perm t ω z)) {B : Set (PathSpace d)}
    (hB : MeasurableSet B) (β : ℝ) (x y : Fin d → ℤ) (j H : ℕ) :
    MeasurableSet (gridHitSet perm β x y B j H) := by
  let E := fun k => (fun ω => gridOrbit perm β x ω k)
  have hm (k) : Measurable (E k) := measurable_orbit_iter perm hπm β x k
  have h : gridHitSet perm β x y B j H =
      (⋂ k ∈ Finset.Ioc 0 H, (E k ⁻¹' {x})ᶜ) ∩
      (({_ω : Ω | 0 < j} ∩ ((E j ⁻¹' {y}) ∩
        (⋂ k ∈ Finset.Ioo 0 j, (E k ⁻¹' (({x,y} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))ᶜ))) ∩
        (recXFn perm β x j ⁻¹' B)) := by
    ext ω
    simp [gridHitSet, E]
  rw [h]
  have hmj : MeasurableSet {_ω : Ω | 0 < j} := by by_cases hj : 0 < j <;> simp [hj]
  exact (MeasurableSet.biInter (Finset.Ioc 0 H).countable_toSet fun k _ =>
    (hm k (MeasurableSet.singleton x)).compl).inter
      ((hmj.inter ((hm j (MeasurableSet.singleton y)).inter
        (MeasurableSet.biInter (Finset.Ioo 0 j).countable_toSet fun k _ =>
          (hm k MeasurableSet.of_discrete).compl))).inter (measurable_recXFn perm hπm β x j hB))

lemma gridHit_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hπm : ∀ t z, Measurable (fun ω => perm t ω z)) {B : Set (PathSpace d)} (hB : MeasurableSet B)
    {c : ℝ} (hc : ∀ H, c ≤ μ.real (gridHitSet perm β x y B j H)) :
    c ≤ μ.real (gridFullHit perm β x y B j) := by
  have ha : Antitone (gridHitSet perm β x y B j) := by
    intro i k hik ω h
    exact ⟨fun l hl hli => h.1 l hl (hli.trans hik), h.2⟩
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun H =>
    (gridHit_meas hπm hB β x y j H).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h) hc

lemma gridFullHit_sum_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hπm : ∀ t z, Measurable (fun ω => perm t ω z)) {B : Set (PathSpace d)} (hB : MeasurableSet B)
    (β : ℝ) (x y : Fin d → ℤ) (flag : Bool) (I : Finset ℕ) :
    ∑ i ∈ I, μ.real (gridFullHit perm β x y B (i+1)) ≤ (realMeasure μ perm β x y flag B).toReal := by
  have hdj : Set.PairwiseDisjoint (I : Set ℕ) (fun i => gridFullHit perm β x y B (i+1)) := by
    intro i _ k _ hne
    rw [Function.onFun,Set.disjoint_left]
    intro ω hi hk
    have hi' := Set.mem_iInter.mp hi 0
    have hk' := Set.mem_iInter.mp hk 0
    rcases lt_or_gt_of_ne hne with h | h
    · have hn := hk'.2.1.2.2 (i+1) (by omega) (by omega)
      rw [hi'.2.1.2.1] at hn
      simp at hn
    · have hn := hi'.2.1.2.2 (k+1) (by omega) (by omega)
      rw [hk'.2.1.2.1] at hn
      simp at hn
  rw [realMeasure_apply μ perm hπm β x y flag hB,
    ← measureReal_biUnion_finset hdj (fun i _ => MeasurableSet.iInter fun _ =>
      gridHit_meas hπm hB _ _ _ _ _)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hω
  have h := Set.mem_iInter.mp hi
  exact ⟨fun _ k hk => (h k).1 k hk le_rfl, i+1, (h 0).2⟩

end
end TothOCW
