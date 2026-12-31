import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCycle
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GridTrajectory

namespace TothOCW

noncomputable section

open Finset MeasureTheory
open scoped Classical Function

variable {d L N j M K : ℕ} [NeZero L] {hd : 0 < d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

lemma grid_measure_disc (μ : Measure Ω) [IsProbabilityMeasure μ]
    (disc : Ω → EdgeCfg d L N hd) (hdisc : ∀ ωe : EdgeCfg d L N hd,
      MeasurableSet {ω | disc ω = ωe} ∧ (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe)
    (E : EdgeCfg d L N hd → Prop) :
    MeasurableSet {ω | E (disc ω)} ∧
    μ.real {ω | E (disc ω)} = ∑ z, if E z then edgeMass β z else 0 := by
  let S := fun z => {ω | disc ω = z ∧ E z}
  have heq : {ω | E (disc ω)} = ⋃ z, S z := by ext; simp [S]
  have hm (z) : MeasurableSet (S z) := by
    by_cases h : E z
    · simpa [S,h] using (hdisc z).1
    · simp [S,h]
  have hdis : Pairwise (Disjoint on S) := by
    intro i l hne
    exact Set.disjoint_left.mpr fun _ hi hl => hne (hi.1.symm.trans hl.1)
  rw [heq, measureReal_iUnion_fintype hdis hm]
  refine ⟨MeasurableSet.iUnion hm, Finset.sum_congr rfl ?_⟩
  intro z _
  by_cases h : E z
  · simpa [S,h,measureReal_def] using (hdisc z).2
  · simp [S,h]

namespace GoodTraj

def lateGridEvent (γ : GoodTraj d L N j hL hd hN x y M K) (H : ℕ)
    (z : EdgeCfg d L N hd) : Prop :=
  γ.realizes (mkSwCfg z (fun _ => false)) ∧ H < cycleLen (edgeTorusPerm hL hd z) x

lemma lateGrid_mass (γ : GoodTraj d L N j hL hd hN x y M K) (H : ℕ)
    (hβ : 0 < β) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hshort : 1/2 ≤ (1-q)^H) (η : ℝ)
    (hη : γ.remReturnRateStep2 β q ≤ η) :
    (1-2*η) * γ.ordWeight β ≤
      ∑ z, if γ.lateGridEvent H z then edgeMass β z else 0 := by
  let E := fun ω : SwCfg d L N hd => H < cycleLen (torusPerm hL hd ω) x
  have hE : ∀ ω₁ ω₂ : SwCfg d L N hd, (∀ e, ω₁ (Sum.inl e) = ω₂ (Sum.inl e)) → (E ω₁ ↔ E ω₂) := by
    intro ω₁ ω₂ he
    let z := fun e => ω₁ (Sum.inl e)
    have h1 : mkSwCfg z (fun u => ω₁ (Sum.inr u)) = ω₁ := by funext i; cases i <;> rfl
    have h2 : mkSwCfg z (fun u => ω₂ (Sum.inr u)) = ω₂ := by
      funext i
      cases i with
      | inl e => exact he e
      | inr u => rfl
    have hh := torusPerm_mkSwCfg hL hd z (fun u => ω₁ (Sum.inr u)) (fun u => ω₂ (Sum.inr u))
    rw [h1,h2] at hh
    unfold E
    rw [hh]
  have hsum : (∑ z, if γ.lateGridEvent H z then edgeMass β z else 0) =
      γ.ordWeight β * γ.remProb β q E := by
    rw [← γ.cfgProb_realizes_and_edgeEvent β q E hE, γ.cfgProb_realizes_edge_sum β q E hE]
    apply Finset.sum_congr rfl
    intro z _
    have hi : γ.lateGridEvent H z ↔ γ.realizes (mkSwCfg z (fun _ => true)) ∧
        E (mkSwCfg z (fun _ => true)) :=
      and_congr Iff.rfl (hE (mkSwCfg z (fun _ => false)) _ (fun _ => rfl))
    exact ite_eq_ite_of_iff hi (fun _ => rfl) (fun _ => rfl)
  rw [hsum, mul_comm (1-2*η)]
  apply mul_le_mul_of_nonneg_left _ (γ.ordWeight_nonneg hβ)
  let w := fun ω => cycleLen (remPeriodPerm hL hd hN (Equiv.swap x y) ω) y
  have hret : γ.remExp β q (fun ω => (1-q) ^ w ω) ≤ η := by
    rw [← γ.remReturnRateStep2_eq_cycle_exp] 
    exact hη
  have hsum' : 1 ≤ γ.remProb β q E + 2 * γ.remExp β q (fun ω => (1-q) ^ w ω) := by
    conv_lhs => rw [← γ.sum_remMass_eq_one β q]
    rw [remProb, remExp, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have hnn := γ.remMass_nonneg hβ hq hq1 ω
    have hpow := pow_nonneg (sub_nonneg.mpr hq1) (w ω)
    split
    · exact le_add_of_nonneg_right (by positivity)
    next h =>
      rw [zero_add]
      by_cases hc : γ.isRemCfg ω
      · have hw : w ω ≤ H := by
          have hl : cycleLen (torusPerm hL hd ω) x = j + w ω :=
            (γ.remPeriodPerm_cycle_eq hc.1).2.2
          exact (Nat.le_add_left _ _).trans (hl ▸ le_of_not_gt h)
        have hm := hshort.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith) hw)
        linarith only [mul_le_mul_of_nonneg_left hm hnn]
      · simp [remMass,hc]
  linarith only [hsum',hret]

lemma realized_grid_start (γ : GoodTraj d L N j hL hd hN x y M K)
    {z : EdgeCfg d L N hd} (hz : γ.realizes (mkSwCfg z (fun _ => false)))
    (a : Fin j) (r : ℕ) (hr : r ≤ N) :
    segPerm hL hd (mkSwCfg z (fun _ => false)) 0 (2*d*r)
      (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left (2*d) hr)
      (((edgeTorusPerm hL hd z : Tor d L → Tor d L)^[a.val]) x) =
      γ.pos a ⟨2*d*r, Nat.lt_succ_of_le (Nat.mul_le_mul_left (2*d) hr)⟩ := by
  unfold edgeTorusPerm
  rw [(γ.realizes_torusPerm_iterate hz).1 a.val a.isLt]
  exact γ.realizes_segPerm hz a _ (Nat.mul_le_mul_left (2*d) hr)

lemma realized_grid_first (γ : GoodTraj d L N j hL hd hN x y M K)
    {z : EdgeCfg d L N hd} (hz : γ.realizes (mkSwCfg z (fun _ => false))) :
    ((edgeTorusPerm hL hd z : Tor d L → Tor d L)^[j]) x = y ∧
    ∀ k : ℕ, 0 < k → k < j → ((edgeTorusPerm hL hd z : Tor d L → Tor d L)^[k]) x ∉
      ({x,y} : Finset (Tor d L)) := by
  obtain ⟨ha,hj⟩ := γ.realizes_torusPerm_iterate hz
  refine ⟨hj, ?_⟩
  intro k hk hkj
  unfold edgeTorusPerm
  rw [ha k hkj]
  simp only [mem_insert, mem_singleton, not_or]
  exact γ.hint ⟨k,hkj⟩ hk

end GoodTraj


/-- Transfer through finitely many count records. The set being covered may be
an arbitrary subset of the union of the records. -/
lemma grid_disjoint_transfer {α : Type} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (S : Set Ξ) (R : Set Ω)
    (f : Ξ → α) (hf : (f '' S).Finite) {b : ℝ} (hb : 0 ≤ b)
    (T : S → Set Ω)
    (ht : ∀ u : S, MeasurableSet (T u) ∧ T u ⊆ R ∧ b * ν.real {ξ | f ξ = f u} ≤ μ.real (T u))
    (hdj : ∀ u v : S, ∀ ω ∈ T u, ω ∈ T v → f u = f v) : b * ν.real S ≤ μ.real R := by
  let I := ↥(f '' S)
  letI : Fintype I := hf.fintype
  have hw (i : I) : ∃ u : S, f u = i.val := by
    obtain ⟨ξ,hξ,h⟩ := i.2
    exact ⟨⟨ξ,hξ⟩,h⟩
  choose u hu using hw
  let C := fun i : I => {ξ | f ξ = f (u i)}
  have hcover : S ⊆ ⋃ i, C i := by
    intro ξ hξ
    let i : I := ⟨f ξ,ξ,hξ,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,(hu i).symm⟩
  have hd : Pairwise (Disjoint on (fun i => T (u i))) := by
    intro i k hne
    refine Set.disjoint_left.mpr fun ω hi hk => hne (Subtype.ext ?_)
    exact (hu i).symm.trans ((hdj _ _ ω hi hk).trans (hu k))
  calc b * ν.real S ≤ b * (∑ i, ν.real (C i)) :=
          mul_le_mul_of_nonneg_left ((measureReal_mono hcover).trans (measureReal_iUnion_fintype_le C)) hb
    _ ≤ ∑ i, μ.real (T (u i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (ht _).2.2
    _ = μ.real (⋃ i, T (u i)) := (measureReal_iUnion_fintype hd (fun _ => (ht _).1)).symm
    _ ≤ μ.real R := measureReal_mono (Set.iUnion_subset fun _ => (ht _).2.1)

lemma grid_counts_finite (Nproc : GridDir d → ℝ → Ξ → ℕ) (β : ℝ) (S : Set Ξ)
    (hs : ∀ ξ ∈ S, GridSimple Nproc β N j ξ) :
    ((gridCounts (N := N) (j := j) Nproc β) '' S).Finite := by
  let cast := fun v : Fin j × Fin N → GridDir d → Fin 2 => fun i δ => (v i δ).val
  refine (Set.finite_range cast).subset ?_
  rintro _ ⟨ξ,hξ,rfl⟩
  have h (i : Fin j × Fin N) (δ : GridDir d) : gridCounts Nproc β ξ i δ < 2 :=
    Nat.lt_succ_of_le ((Finset.single_le_sum (f := gridCounts Nproc β ξ i)
      (fun _ _ => Nat.zero_le _) (mem_univ δ)).trans (hs ξ hξ i))
  exact ⟨fun i δ => ⟨_, h i δ⟩,rfl⟩

lemma grid_counts_eq_of_realized {x y : Fin d → ℤ}
    {Nproc : GridDir d → ℝ → Ξ → ℕ} (hmon : ∀ δ ξ, Monotone (fun t => Nproc δ t ξ))
    (h0 : ∀ δ ξ, Nproc δ 0 ξ = 0) (hb : 1 ≤ β) (hKL : 4*K < L)
    {n : ℕ} {ξ ξ' : Ξ} (hg : GoodRW Nproc x y β n (M+2) K j ξ)
    (hg' : GoodRW Nproc x y β n (M+2) K j ξ')
    (hc : GridSimple Nproc β N j ξ) (hc' : GridSimple Nproc β N j ξ')
    {γ γ' : GoodTraj d L N j hL hd hN (redT x) (redT y) M K}
    (he : ∀ a : Fin j, ∀ r : ℕ, ∀ hr : r ≤ N,
        γ.pos a ⟨2*d*r, Nat.lt_succ_of_le (Nat.mul_le_mul_left (2*d) hr)⟩ =
          redT (gridWalk Nproc x ξ (gridTime β N a.val r)))
    (he' : ∀ a : Fin j, ∀ r : ℕ, ∀ hr : r ≤ N,
        γ'.pos a ⟨2*d*r, Nat.lt_succ_of_le (Nat.mul_le_mul_left (2*d) hr)⟩ =
          redT (gridWalk Nproc x ξ' (gridTime β N a.val r)))
    {z : EdgeCfg d L N hd} (hz : γ.realizes (mkSwCfg z (fun _ => false)))
    (hz' : γ'.realizes (mkSwCfg z (fun _ => false))) :
    gridCounts (N := N) (j := j) Nproc β ξ = gridCounts Nproc β ξ' := by
  have hb0 : 0 < β := by linarith
  have hm (a : Fin j) (k : ℕ) (h : k ≤ N) :
      gridWalk Nproc x ξ (gridTime β N a.val k) = gridWalk Nproc x ξ' (gridTime β N a.val k) := by
    have h1 := grid_walk_bound hmon h0 hb0 hN hg a h
    have h2 := grid_walk_bound hmon h0 hb0 hN hg' a h
    have hR : 4*(K : ℝ) < (L : ℝ) := by exact_mod_cast hKL
    have h1' := lt_of_le_of_lt h1 (show (K : ℝ) < (L : ℝ) / 2 by linarith)
    have h2' := lt_of_le_of_lt h2 (show (K : ℝ) < (L : ℝ) / 2 by linarith)
    rw [← liftT_redT h1', ← liftT_redT h2', ← he a k h, ← he' a k h,
      ← γ.realized_grid_start hz, ← γ'.realized_grid_start hz'] <;> exact h
  funext i
  refine jumpsOfCnt_unique (hc i) (hc' i) ?_
  let a := i.1
  let r := i.2
  have h1 (w : Ξ) : incOfCnt (gridCounts Nproc β w i) =
      gridWalk Nproc x w (gridTime β N a.val (r.val+1)) -
        gridWalk Nproc x w (gridTime β N a.val r.val) :=
    (rw_sub_eq_rwInc Nproc hmon x (gridTime_step hb0 hN _ _).2.le w).symm
  rw [h1,h1,hm a _ r.isLt,hm a _ r.isLt.le]

end
end TothOCW
