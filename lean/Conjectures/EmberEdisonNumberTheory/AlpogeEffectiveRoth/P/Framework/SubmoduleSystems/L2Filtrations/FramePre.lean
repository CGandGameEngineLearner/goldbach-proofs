module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.CoeffCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.DisjointUnion

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

theorem degIdentity_13 {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : L2Filtration L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedDegree deg z = ∫ a, univFilter_25 (fun D => deg (F D)) f a := by
  have e : univFilter_25 (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [univFilter_25, step, top]
  have int := integrableUnivFilter (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact ioiEqIntegral int

section TendstoFinsetSumCondition
variable {x y : L2Filtration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def framePre (x y : L2Filtration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem stepLeFramePre {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ framePre x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem framePreIdentity_13 (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    framePre x y β γ (D ∪ E) = framePre x y β γ D ⊔ framePre x y β γ E := Finset.sup_union

theorem framePreIdentity_10 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    framePre x y β γ (D ∩ E) = framePre x y β γ D ⊓ framePre x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((supIdentity_5 (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => stepLeFramePre (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem framePreEqTop_2 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) : framePre x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using stepLeFramePre (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem stepEqFramePre_4 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (a : ℝ) :
    x.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (stepLeFramePre (p := (i, 0)) (by simpa using hi))

theorem stepEqFramePre_2 (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (a : ℝ) :
    y.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (stepLeFramePre (p := (0, j)) (by simpa using hj))

theorem stepEqFramePre_3 (fin : (range x.step).Finite) (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (c : ℝ) :
    (convolution x y).step c = framePre x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [stepIdentity_44 fin, hx.stepEqUniv]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ stepLeFramePre (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem framePreMemS {S : Sublattice L} (hx : CoeffCondition x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : framePre x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.numberFieldEqOne
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end TendstoFinsetSumCondition

theorem degBoundInProof_2 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (convolution x y) := by
  obtain ⟨n, β, hβ⟩ := strictMonoEqUniv hx
  obtain ⟨m, γ, hγ⟩ := strictMonoEqUniv hy
  have bot : deg (framePre x y β γ ∅) = 0 := h0
  rw [degIdentity_13 bot (framePreEqTop_2 hβ hγ) (stepEqFramePre_4 hβ hγ), degIdentity_13 bot (framePreEqTop_2 hβ hγ) (stepEqFramePre_2 hβ hγ),
    degIdentity_13 bot (framePreEqTop_2 hβ hγ) (stepEqFramePre_3 hx hβ hγ)]
  refine univFilterBound bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [framePreIdentity_13, framePreIdentity_10 hβ hγ hD hE]
    exact sup _ (framePreMemS hβ hxS hyS D) _ (framePreMemS hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
