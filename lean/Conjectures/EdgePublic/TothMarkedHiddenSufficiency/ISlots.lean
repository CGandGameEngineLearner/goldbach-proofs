import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsLaw

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

variable {d l : ℕ} {W : Type} [MeasurableSpace W]
  {ρ : Measure W} [IsProbabilityMeasure ρ] {β : ℝ}

private lemma bitFields {I : Type} [Fintype I] (C : W → I → ℕ) (p : I → ℝ)
    (hm : ∀ i, Measurable (fun w => C w i))
    (hp : ∀ S : Finset I, ρ.real {w | ∀ i ∈ S, C w i = 0} = ∏ i ∈ S, p i)
    (b : I → Bool) :
    ρ.real {w | (fun i => decide (1 ≤ C w i)) = b} =
      ∏ i, if b i then 1 - p i else p i := by
  let Z (S T : Finset I) := {w | (∀ i ∈ S, C w i = 0) ∧ ∀ i ∈ T, 1 ≤ C w i}
  have h (T S : Finset I) (hs : Disjoint T S) :
      ρ.real (Z S T) = (∏ i ∈ T, (1 - p i)) * ∏ i ∈ S, p i := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa [Z] using hp S
    | @insert j T hj ih =>
      obtain ⟨hj',ht⟩ := disjoint_insert_left.mp hs
      let A := {w | C w j = 0}
      have hA : MeasurableSet A := measurableSet_eq_fun (hm _) measurable_const
      have hd : Z S T \ A = Z S (insert j T) := by
        ext w
        simp only [Z,A,Set.mem_sdiff,Set.mem_ofPred_eq,forall_mem_insert]
        exact ⟨fun h => ⟨h.1.1,Nat.one_le_iff_ne_zero.mpr h.2,h.1.2⟩,
          fun h => ⟨⟨h.1,h.2.2⟩,Nat.one_le_iff_ne_zero.mp h.2.1⟩⟩
      have he : Z S T ∩ A = Z (insert j S) T := by
        ext w
        simp only [Z,A,Set.mem_inter_iff,Set.mem_ofPred_eq,forall_mem_insert]
        tauto
      have eq := measureReal_sdiff_add_inter (μ := ρ) (s := Z S T) hA
      rw [hd,he,ih _ ht,ih _ (disjoint_insert_right.mpr ⟨hj,ht⟩),prod_insert hj'] at eq
      rw [prod_insert hj]
      linear_combination eq
  let T := univ.filter fun i => b i = true
  let S := univ.filter fun i => ¬ b i = true
  have he : {w | (fun i => decide (1 ≤ C w i)) = b} = Z S T := by
    ext w
    simp only [Z,T,S,Set.mem_ofPred_eq,funext_iff,mem_filter,mem_univ,true_and]
    constructor
    · intro hw
      rw [show b = _ from (funext hw).symm]
      simp
    · rintro ⟨h1,h2⟩ i
      cases hi : b i
      · simp [h1 i (by simp [hi])]
      · exact decide_eq_true (h2 i hi)
  rw [he, prod_ite]
  exact h T S (Finset.disjoint_left.mpr fun i hi hi' => (mem_filter.mp hi').2 (mem_filter.mp hi).2)

open TothCapstone Usha409

lemma bitLaw (hd : 0 < d) (hβ : 0 < β) {L : W → Bells d l}
    (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (K : ℕ) (b : Fin (nS d (l+3) K) → Bool) :
    ρ.real {w | gridBits hd K (fun u i => cnt (L w) u (slot β K i)) = b} =
      edgeMass d (l+3) K (1 - Real.exp (-β / (K : ℝ))) b := by
  let u := edgeAt d (l+3) K hd
  let A (i : Fin (nS d (l+3) K)) := slot β K (position (d:=d) (l:=l) K i)
  let C (w : W) (i : Fin (nS d (l+3) K)) := cnt (L w) (u i) (A i)
  let p (_ : Fin (nS d (l+3) K)) := Real.exp (-β / (K:ℝ))
  have hA (i) : MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β := by
    have h := slot_bounds hβ (position (d:=d) (l:=l) K i)
    exact ⟨measurableSet_Ioc,Set.Ioc_subset_Ioc h.1 h.2.2⟩
  have hdj (i j) (hne : i ≠ j) (he : u i = u j) : Disjoint (A i) (A j) := by
    have hmod : i.val % nE d (l+3) = j.val % nE d (l+3) :=
      congrArg Fin.val ((torEdgeEquiv d (l+3)).injective he)
    have hpos : position (d:=d) (l:=l) K i ≠ position K j := by
      intro h
      have heq : i.val / nE d (l+3) = j.val / nE d (l+3) := congrArg Fin.val h
      apply hne; apply Fin.ext
      have hi := Nat.div_add_mod i.val (nE d (l+3))
      have hj := Nat.div_add_mod j.val (nE d (l+3))
      rw [heq,hmod] at hi
      omega
    exact Set.disjoint_left.mpr fun _ hx hy => (slot_order hβ _ _ hpos).elim
      (fun h => hy.1.not_ge (hx.2.trans h)) (fun h => hx.1.not_ge (hy.2.trans h))
  have hp (S : Finset (Fin (nS d (l+3) K))) :
      ρ.real {w | ∀ i ∈ S, C w i = 0} = ∏ i ∈ S, p i := by
    have h := clockAtom hl (fun i : S => u i) (fun i : S => A i) (fun _ => 0)
      (fun i => hA i) (fun i j hij => hdj i j (fun he => hij (Subtype.ext he)))
    have eq (i) : poisMass (A i) 0 = p i := by
      have h := slot_bounds hβ (position (d:=d) (l:=l) K i)
      simp only [A,slot,poisMass,Real.volume_real_Ioc_of_le h.2.1.le,p,pow_zero,
        Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
      congr 1
      push_cast
      ring
    simp_rw [eq] at h
    rw [← prod_attach S p]
    simpa only [C,Subtype.forall,Finset.attach_eq_univ] using h
  refine (bitFields C p (fun i => hm _ _ (hA i).1) hp b).trans ?_
  unfold edgeMass
  exact prod_congr rfl fun i _ => by cases b i <;> simp [p]

end
end Hide801
