module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.DetGtFromBlocks2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.InlInrIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}
  (φ : GNonnegMonoGNonnegData (MoveCarrier E))

open Classical in
private def inlInr_83 (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    MoveCarrier E → MoveCarrier_2 ρ' κ' I j → MoveCarrier_2 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

set_option maxHeartbeats 800000 in
omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem inlInrEqInlLab {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : UniformDyadicSample I j) (m : κ')
    (x : MoveCarrier E → MoveCarrier_2 ρ' κ' I j) :
    ∏ v, inlInr_83 p q v (x v) (inlLab s I E j r i ω v, if v ∈ algebraMapIdentity E then m else m₀) =
      ∑ r', if x = inlLab s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : inlInr_83 p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.lab ⊥), m) =
      if x (.inl false) = (.inl m, ω.lab ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [inlLab, algebraMapIdentity, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = inlLab s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    have hsum :
        (∑ a, if inlLab s' I E j r' m ω = inlLab s' I E j a m ω
          then p a r * q i m else 0) = p r' r * q i m := by
      rw [sum_eq_single r', if_pos rfl]
      · intro a _ ha
        apply if_neg
        intro he
        exact ha (TypeCardLeCardOfSurjOnTheory.injectiveGtInlLab he).1.symm
      · simp
    rw [hsum]
    simp [Fintype.prod_sum_type, inlLab, algebraMapIdentity, inlInr_83, hq i m h0]
  · have hsum : (∑ a, if x = inlLab s' I E j a m ω then p a r * q i m else 0) = 0 := by
      apply sum_eq_zero
      intro a _
      exact if_neg fun he => hx ⟨a, he⟩
    rw [hsum]
    by_contra hNeInProof
    have h := fun v => prod_ne_zero_iff.1 hNeInProof v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.lab ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', inlLab, inlInr_83] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [inlLab, algebraMapIdentity, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [inlLab, algebraMapIdentity, inlInr_83, hq i m h0] using h (.inr a)

theorem logBound_144 {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hvImpl : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ s' I j ≤ sSupInl φ s I j + φ.g (algebraMapIdentity E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := pderivEqAeval_3 (E := E) hs' hj
  rw [← inlEqLog φ inlMembership_2 m₀ hs hj, sSupInl, ← inlEqSSup]
  refine mulSumMulIteLe (N := injInjectiveGt inlMembership_2 m₀ (cMFieldPropertiesInlLab s I E j)) (N' := cMFieldPropertiesInlLab s' I E j) φ _ (inlInr_83 p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (pderivEqAeval_3 hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (inlInrEqInlLab p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [cMFieldPropertiesInlLab]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [hvImpl, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [cMFieldPropertiesInlLab, injInjectiveGt, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (ioiLogUniv · I j) h3).le

private theorem univIdentity_22 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem moveIdentity_24 {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (x : PartitionPath BinaryIndex) :
    ioiLogUniv (x.move g) I j = ioiLogUniv x I j := by
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  simp only [ioiLogUniv, logUniv_2, PartitionPath.move, univIdentity_22 e (he _)]

theorem moveIdentity_21 (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ ((s.mapLabels (PartitionPath.move g)).directSum s') I j = sSupInl φ (s.directSum s') I j := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  have hNeInProof : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => pderivEqAeval_3 h hj
  rw [sSupInl, sSupInl, sSupEqInl φ s s' hj hNeInProof, sSupEqInl φ (s.mapLabels _) s' hj hNeInProof]
  simp only [FilteredColumnSystem.mapLabels, moveIdentity_24 hg]
  refine (RealDepData.matrixDepIdentity _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section scaleAndShiftColumn
variable [DecidableEq κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem inlIdentity_77 (z : MoveCarrier E → MoveCarrier_2 ρ κ I j) :
    tendstoGtElimDistinct (s.scaleAndShiftColumn i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * tendstoGtElimDistinct s I E j z := by
  simp only [tendstoGtElimDistinct, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = inlLab s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [FilteredColumnSystem.scaleAndShiftColumn, inlLab, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem inlInrIdentity_7 (n : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    moveCarrier (s.scaleAndShiftColumn i a c) I E j n τ = (a : ℚ) ^ inlInr_17 τ i • moveCarrier s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, logLeFinrank (fun a : MoveCarrier_2 ρ κ I j => a.1) (z v) = τ v
  · rw [moveCarrier, moveCarrier, iteEqLeftEq _ _ hz, iteEqLeftEq _ _ hz, inlInr_17, ← hz]
    simp only [tensorPower, inlIdentity_77, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, logLeFinrank]
    congr
  · rw [moveCarrier, moveCarrier, valueEqZero_70 _ _ hz, valueEqZero_70 _ _ hz, mul_zero]

private theorem inlInlInr_2 (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 (s.scaleAndShiftColumn i a c) I E j) τ =
      gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 s I E j) τ + c * inlInr_17 τ i := by
  have h (i' : κ) : (s.scaleAndShiftColumn i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [FilteredColumnSystem.scaleAndShiftColumn, hi]
  have hx : (s.scaleAndShiftColumn i a c).x = s.x := rfl
  simp [gNonneg, Fintype.sum_sum_type, inlInProof_20, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem haCastNeZeroEq (ha : a ≠ 0)
    (h : ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.scaleAndShiftColumn i a 1).v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ (s.scaleAndShiftColumn i a 1) I j = sSupInl φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hNeInProof (n τ) : moveCarrier (s.scaleAndShiftColumn i a 1) I E j n τ ≠ 0 ↔ moveCarrier s I E j n τ ≠ 0 := by
    rw [inlInrIdentity_7, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have hvalImpl (n τ) (hτ : moveCarrier s I E j n τ ≠ 0) :
      φ.val (moveCarrier (s.scaleAndShiftColumn i a 1) I E j n τ) + gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 (s.scaleAndShiftColumn i a 1) I E j) τ =
        φ.val (moveCarrier s I E j n τ) + gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 s I E j) τ := by
    rw [inlInrIdentity_7, inlInlInr_2, powEqSub φ ha' h hτ]
    ring
  rw [sSupInl, sSupInl, inlIdentity_17, inlIdentity_17]
  exact le_antisymm
    (sSupLeB φ _ _ _ _ (valueNeZero_129 hs' hj) fun n τ hτ =>
      ⟨(hNeInProof n τ).1 hτ, (hvalImpl n τ ((hNeInProof n τ).1 hτ)).le⟩)
    (sSupLeB φ _ _ _ _ (valueNeZero_129 hs hj) fun n τ hτ => ⟨(hNeInProof n τ).2 hτ, (hvalImpl n τ hτ).ge⟩)

end scaleAndShiftColumn
end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
