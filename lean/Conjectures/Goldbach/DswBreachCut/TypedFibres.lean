import Conjectures.Goldbach.DswBreachCut.TypedParts

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


lemma powerset_map {A B : Type} (s : Multiset A) (f : A → B) :
    (s.map f).powerset = s.powerset.map (Multiset.map f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.powerset_cons,Multiset.powerset_cons,
      Multiset.map_add,ih,Multiset.map_map,Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun _ _ => (Multiset.map_cons ..).symm)

def choices (α β : Multiset ℕ) := (α+β).powerset.count α

lemma choices_pos (α β : Multiset ℕ) : 1 ≤ choices α β := by
  apply Multiset.one_le_count_iff_mem.mpr
  rw [Multiset.mem_powerset]
  exact Multiset.le_add_right _ _

def selected (P : F[X]) (α : Multiset ℕ) :=
  ((normalizedFactors P).powerset.filter fun s => α = s.map natDegree).toFinset

omit [Fintype F] in
lemma mem_selected {s : Multiset F[X]} :
    s ∈ selected P α ↔ s ≤ normalizedFactors P ∧ α = s.map natDegree := by
  rw [selected,Multiset.mem_toFinset,Multiset.mem_filter,Multiset.mem_powerset]

lemma selected_card (hp : P ∈ part Q (α+β)) : (selected P α).card = choices α β := by
  obtain ⟨hm,hs,he,_⟩ := mem_part.mp hp
  have hn := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  unfold selected choices
  rw [Multiset.toFinset_card_of_nodup
    ((Multiset.nodup_powerset.mpr hn).filter _),← he,shape,powerset_map,Multiset.count_map]

def split (Q : F[X]) (α β : Multiset ℕ) :=
  (part Q α ×ˢ part Q β).filter fun i => Disjoint (factorSet i.1) (factorSet i.2)

lemma merge {i : F[X] × F[X]} (hi : i ∈ split Q α β) :
    i.1*i.2 ∈ part Q (α+β) :=
  part_product (mem_product.mp (mem_filter.mp hi).1).1
    (mem_product.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2

lemma recover {s : Multiset F[X]} (hp : P ∈ part Q (α+β)) (hs : s ∈ selected P α) :
    ∃ i ∈ split Q α β, i.1*i.2 = P ∧ normalizedFactors i.1 = s := by
  obtain ⟨hs,he⟩ := mem_selected.mp hs
  let t := normalizedFactors P - s
  have hab : s+t = normalizedFactors P := by rw [add_comm];exact Multiset.sub_add_cancel hs
  have ht : t ≤ normalizedFactors P := by rw [← hab];exact Multiset.le_add_left _ _
  obtain ⟨ha,hn⟩ := sub_part hp hs
  obtain ⟨hb,hn'⟩ := sub_part hp ht
  have hu := mem_part.mp hp
  have hβ : t.map natDegree = β := by
    have h := hu.2.2.1
    rw [shape,← hab,Multiset.map_add,← he] at h
    exact add_left_cancel h
  rw [← he] at ha
  rw [hβ] at hb
  refine ⟨(s.prod,t.prod),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩,
    (Multiset.prod_add s t).symm.trans ((congrArg Multiset.prod hab).trans (nf_monic hu.1)),hn⟩
  have hnd := (squarefree_iff_nodup_normalizedFactors hu.1.ne_zero).mp hu.2.1
  rw [← hab,Multiset.nodup_add] at hnd
  rw [Finset.disjoint_left]
  intro x hx hy
  change x ∈ (normalizedFactors s.prod).toFinset at hx
  change x ∈ (normalizedFactors t.prod).toFinset at hy
  rw [hn,Multiset.mem_toFinset] at hx
  rw [hn',Multiset.mem_toFinset] at hy
  exact Multiset.disjoint_left.mp hnd.2.2 hx hy

lemma split_card (hp : P ∈ part Q (α+β)) :
    ((split Q α β).filter fun i => i.1*i.2=P).card = choices α β := by
  rw [← selected_card hp]
  refine card_bij (fun i _ => normalizedFactors i.1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hi).1
    obtain ⟨hm,_,hα,_⟩ := mem_part.mp ha
    rw [mem_selected,← he,normalizedFactors_mul hm.ne_zero (mem_part.mp hb).1.ne_zero]
    exact ⟨Multiset.le_add_right _ _,hα.symm⟩
  · intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have ha := (mem_part.mp (mem_product.mp (mem_filter.mp hi).1).1).1
    have hb := (mem_part.mp (mem_product.mp (mem_filter.mp hj).1).1).1
    have h₁ := (nf_monic ha).symm.trans ((congrArg Multiset.prod he).trans (nf_monic hb))
    rw [← h₁] at hj'
    exact Prod.ext h₁ (mul_left_cancel₀ ha.ne_zero (hi'.trans hj'.symm))
  intro s hs
  obtain ⟨i,hi,he,hf⟩ := recover hp hs
  exact ⟨i,mem_filter.mpr ⟨hi,he⟩,hf⟩

lemma uniform (Q : F[X]) (α β : Multiset ℕ) (f : F[X] → ℂ) :
    (∑ i ∈ split Q α β, f (i.1*i.2)) =
      (choices α β : ℂ) * ∑ P ∈ part Q (α+β), f P := by
  rw [← sum_fiberwise_of_maps_to (g := fun i => i.1*i.2)
    (fun i (hi : i ∈ split Q α β) => merge hi) (fun i => f (i.1*i.2)),mul_sum]
  refine sum_congr rfl fun P hp => ?_
  rw [← split_card hp,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2

end DswBreach.Types
