import Conjectures.EdgePublic.FerroTwoRootClustering.Pairing

noncomputable section
namespace FTOD.Two
open Finset Equiv Axis Filter Press Root
open scoped Classical Topology

variable {r l : ℕ} {β : ℝ}

def broken (r l : ℕ) (x : Z) :=
  univ.filter fun y : X r => (coord (y + md r x) : X l) ≠ coord y + md l x

def slow (x : Z) : Prop := ∃ C : ℕ, ∀ r l, (broken r l x).card ≤ C * (r+3)^2

private lemma md_plus (l : ℕ) (x y : Z) : md l (x+y) = md l x + md l y := by
  funext j; simp [md,FSM.md]

private lemma slow_add {x y : Z} (hx : slow x) (hy : slow y) : slow (x+y) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  refine ⟨C+D,fun r l => ?_⟩
  have h : broken r l (x+y) ⊆ broken r l x ∪
      (broken r l y).image (fun z => z - md r x) := by
    intro z hz
    rw [mem_union]
    by_cases hi : z ∈ broken r l x
    · exact .inl hi
    have h : (coord (z+md r x) : X l) = coord z + md l x := by simpa [broken] using hi
    right
    refine mem_image.mpr ⟨z+md r x,mem_filter.mpr ⟨mem_univ _,?_⟩,add_sub_cancel_right _ _⟩
    intro hj
    apply (mem_filter.mp hz).2
    rw [md_plus,md_plus,←add_assoc,hj,h,add_assoc]
  rw [add_mul]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hC _ _) (card_image_le.trans (hD _ _))))

private lemma slow_neg {x : Z} (hx : slow x) : slow (-x) := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C,fun r l => ?_⟩
  have hm (i : ℕ) : md i (-x) = -md i x := by funext j; simp [md,FSM.md]
  have h : broken r l (-x) ⊆ (broken r l x).image (fun y => y + md r x) := by
    intro z hz
    refine mem_image.mpr ⟨z-md r x,mem_filter.mpr ⟨mem_univ _,?_⟩,sub_add_cancel _ _⟩
    intro he
    rw [sub_add_cancel] at he
    apply (mem_filter.mp hz).2
    rw [hm,hm,←sub_eq_add_neg,←sub_eq_add_neg]
    exact eq_sub_of_add_eq he.symm
  exact (card_le_card h).trans (card_image_le.trans (hC _ _))

private theorem step_slow (i : Fin 3) : slow (Pi.single i 1) := by
  have hs (n : ℕ) (z : X n) : z + md n (Pi.single i 1) = FSM.tip (z,i) := by
    funext j
    by_cases h : j=i
    · subst j; simp [md,FSM.md,FSM.tip]
    · simp [md,FSM.md,FSM.tip,h]
  refine ⟨3,fun r l => ?_⟩
  refine le_trans ?_ (upperEdges_card r)
  refine card_le_card_of_injOn (fun x => (x,i)) ?_ (fun x _ y _ e => congrArg Prod.fst e)
  intro z hz
  by_contra hn
  apply (mem_filter.mp hz).2
  rw [hs,hs,tip_coord l _ _ hn]

lemma slow_all (x : Z) : slow x := by
  have hz : slow 0 := by
    refine ⟨0,fun r l => ?_⟩
    have he (n : ℕ) : md n 0 = 0 := by funext i;simp [md,FSM.md]
    simp [broken,he]
  have hf (i : Fin 3) : slow (Pi.single i (x i)) := by
    have hi (n : ℕ) : slow (Pi.single i (n:ℤ)) := by
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        rw [Nat.cast_succ,Pi.single_add]
        exact slow_add ih (step_slow i)
    rcases Int.eq_nat_or_neg (x i) with ⟨n,hn|hn⟩
    · rw [hn];exact hi _
    · rw [hn,Pi.single_neg]; exact slow_neg (hi _)
  have hall (s : Finset (Fin 3)) : slow (∑ i ∈ s, Pi.single i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact slow_add (hf _) ih
  simpa only [univ_sum_single] using hall univ

lemma broken_shift {J : Type} [Fintype J] {e : Pairs r J} {x : Z}
    (hj : Joins x r e) (hb : 0 < β) :
    |(∑ j : J, thermal l β
        (Patch.trans (coord (e (j,false))) (coord (e (j,true))))) -
      (V r:ℝ)/2 * bond l β 0 (md l x)| ≤ 2 * (broken r l x).card := by
  let f (j : J) := e (j,false)
  have hsize : (V r:ℝ)/2 = Fintype.card J := by rw [←pair_card e];ring
  rw [hsize,← nsmul_eq_mul,←card_univ,← sum_const,← sum_sub_distrib]
  let D := univ.filter (fun j => f j ∈ broken r l x)
  have hd : D.card ≤ (broken r l x).card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => congrArg Prod.fst (e.injective h))
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (sum_le_sum (g:=fun j : J => if j ∈ D then (2:ℝ) else 0) fun j _ => ?_) ?_
  · rw [thermal_mean,hj j]
    split
    · refine (abs_sub _ _).trans ?_
      have h1 (i k : X l) := (mean_abs hb (Patch.trans i k) 0).trans (Patch.trans_norm i k)
      unfold bond
      exact (add_le_add (h1 _ _) (h1 _ _)).trans (by norm_num)
    · rename_i hn
      have he : (coord (f j+md r x) : X l) = coord (f j)+md l x := by
        simpa [D,broken] using hn
      rw [show e (j,false) = f j from rfl,he,mean_step,sub_self,abs_zero]
  · rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)

end FTOD.Two
