import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Chain

/- Use two signals that interchange weights 1 and 2 on the two sides.
Each child with a different parent containing a marked point sees one point of each side. -/
noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {p q i a b c A B : ℕ}

open scoped Classical in
def light (F : Design) (q A B : ℕ) : Signal := fun x =>
  if F.active q A B x then 1 else 0

lemma light_side {U : PtSet} (sub : U ⊆ D) (inside : F.r A ⊆ U) :
    raw U (F.light q A B) = raw D (F.light q A B) := by
  classical
  apply sum_subset sub
  intro x _ n
  exact ite_eq_right (show ¬ F.active q A B x from fun h => n (inside h.1))

lemma light_off (hA : A ∈ F.kids q) (hi : i ∈ F.kids q) (ne : i ≠ A) :
    raw (F.r i) (F.light q A B) = 0 := by
  apply sum_eq_zero
  intro x hx
  exact ite_eq_right (show ¬ F.active q A B x from fun h => ne (F.uniq hi hA hx h.1))

lemma light_pair (hA : A ∈ F.kids q) (hB : B ∈ F.kids q) (ne : A ≠ B)
    (ab : a ≠ b) (ha : F.active q A B a) (hb : F.active q B A b) :
    raw {a,b} (F.light q A B) = 1 := by
  classical
  have nb : ¬ F.active q A B b := fun m => hotNo hb hB hA ne.symm m.1
  rw [raw,sum_insert (by simp [ab] : a ∉ ({b} : PtSet)),sum_singleton]
  simp [light,ha,nb]

lemma equal_child (lo : F.Lower) (g : F.Rules)
    (hA : A ∈ F.kids q) (hB : B ∈ F.kids q) (hq : q ∈ P) (ne : A ≠ B)
    (hp : p ∈ P) (pq : p ≠ q) (hi : i ∈ F.kids p) :
    raw (F.r i) (F.light q A B) = raw (F.r i) (F.light q B A) := by
  classical
  by_cases hx : ∃ x ∈ F.r i, F.active q A B x
  · obtain ⟨x,xi,ha⟩ := hx
    obtain ⟨y,xy,e,hb⟩ := hotChild lo g hA hB hq ne ha hp pq hi xi
    rw [e,light_pair hA hB ne xy ha hb,pair_comm,light_pair hB hA ne.symm xy.symm hb ha]
  push Not at hx
  apply sum_congr rfl
  intro x xi
  have h : ¬ F.active q B A x := by
    intro hb
    obtain ⟨y,_,e,ha⟩ := hotChild lo g hB hA hq ne.symm hb hp pq hi xi
    exact hx y (by simp [e]) ha
  simp [light,hx x xi,h]

lemma light_union (lo : F.Lower) (g : F.Rules)
    (hA : A ∈ F.kids q) (hB : B ∈ F.kids q) (hq : q ∈ P) (ne : A ≠ B)
    (hp : p ∈ P) (pq : p ≠ q) :
    raw (F.r p) (F.light q A B) = ∑ i ∈ F.kids p, raw (F.r i) (F.light q A B) := by
  unfold raw
  rw [← sum_biUnion (F.disjointKids p)]
  symm
  apply sum_subset (F.unionSub p)
  intro x xp nx
  have h : ¬ F.active q A B x := by
    intro ha
    obtain ⟨i,hi,b,_,e,_⟩ := hotRow lo g hA hB hq ne ha hp pq xp
    exact nx (mem_biUnion.mpr ⟨i,hi,by simp [e]⟩)
  simp [light,h]

lemma light_total (hA : A ∈ F.kids q) (hq : q ∈ P) :
    ∑ p ∈ P.erase q, raw (F.r p) (F.light q A B) = 2 * raw D (F.light q A B) := by
  let d := F.light q A B
  have h : 3 * raw D d = ∑ p ∈ P, raw (F.r p) d := calc
    _ = ∑ x ∈ D, ∑ p ∈ P, if x ∈ F.r p then d x else 0 := by
      unfold raw
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, sum_const, F.hd x hx]
      simp [nsmul_eq_mul]
    _ = ∑ p ∈ P, ∑ x ∈ D, if x ∈ F.r p then d x else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter, show D.filter (fun x => x ∈ F.r p) = F.r p from by
        ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => F.sub p (pi hp) h)]
      rfl
  have same : raw (F.r q) d = raw D d := light_side (F.sub q (pi hq)) (F.childSub hA)
  rw [← add_sum_erase _ _ hq,same] at h
  change (∑ p ∈ P.erase q, raw (F.r p) d) = 2 * raw D d
  linarith

lemma equal_light (lo : F.Lower) (g : F.Rules)
    (hA : A ∈ F.kids q) (hB : B ∈ F.kids q) (hq : q ∈ P) (ne : A ≠ B) :
    raw D (F.light q A B) = raw D (F.light q B A) ∧
    ∀ i ∈ I, i ≠ A → i ≠ B → raw (F.r i) (F.light q A B) = raw (F.r i) (F.light q B A) := by
  have par (p) (hp : p ∈ P) (pq : p ≠ q) :
      raw (F.r p) (F.light q A B) = raw (F.r p) (F.light q B A) := by
    rw [light_union lo g hA hB hq ne hp pq,light_union lo g hB hA hq ne.symm hp pq]
    exact sum_congr rfl fun _ hi => equal_child lo g hA hB hq ne hp pq hi
  have tot : raw D (F.light q A B) = raw D (F.light q B A) := by
    have ex : 2 * raw D (F.light q A B) = 2 * raw D (F.light q B A) := by
      rw [← light_total hA hq,← light_total hB hq]
      exact sum_congr rfl fun p hp => par p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    linarith
  refine ⟨tot,?_⟩
  intro i hi na nb
  rcases parts hi with hp|hc
  · by_cases e : i = q
    · subst i
      rw [light_side (F.sub q (pi hp)) (F.childSub hA),light_side (F.sub q (pi hp)) (F.childSub hB),tot]
    exact par i hp e
  have km := F.ck hc
  by_cases e : F.host i = q
  · rw [e] at km
    rw [light_off hA km na,light_off hB km nb]
  exact equal_child lo g hA hB hq ne (F.pc hc) e km

end KCSix.Design
end
