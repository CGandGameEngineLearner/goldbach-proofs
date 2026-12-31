import Conjectures.TriangleLogSaving.Gq10.Board

-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Values and Revenue, using the GR05 arena.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open Crown

private lemma shiftCount {n : ℕ} {E : Finset ℕ} {Z : Finset ℤ} (d : ℤ) :
    (∑ x ∈ E, if (n:ℤ)-x-d ∈ Z then (1:ℝ) else 0) =
      ((Z.filter fun y => y+d ∈ mirror n E).card:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun (x : ℕ) _ => (n:ℤ)-x-d)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,x,(mem_filter.mp hx).1,by omega⟩
  · intro x _ y _ e
    omega
  intro y hy
  obtain ⟨hz,x,hx,he⟩ := mem_filter.mp hy
  have hf : (n:ℤ)-x-d = y := by omega
  exact ⟨x,mem_filter.mpr ⟨hx,hf.symm ▸ hz⟩,hf⟩

private lemma extraCard (v : V) (t : Picks) : (insert (t 0:ℤ) (auxSet v t)).card ≤ 9 := by
  unfold auxSet
  have step {a : ℤ} {B : Finset ℤ} {k : ℕ} (h : B.card ≤ k) : (insert a B).card ≤ k+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ h)
  iterate 8 apply step
  simp

theorem revenue {n N m : ℕ} {v : V} {U : USet} {t : Picks} {E : Finset ℕ}
    (h : Dry N m v U t)
    (hh : ∀ i, ∀ x ∈ U i, ∀ d ∈ arms v, ((x:ℤ)+d ∈ mirror n (E ∩ Bset n) ↔ d = D v i)) :
    let Z := board v U t
    let g := panel n v Z
    4*m ≤ Z.card ∧
    ∀ i, (m:ℝ) ≤ ∑ x ∈ E ∩ Bset n, g i x ∧ (∑ x ∈ E ∩ Bset n, g i x) ≤ (m:ℝ)+18 := by
  intro Z g
  let A := insert (t 0:ℤ) (auxSet v t)
  have eq : Z = mainSet U ∪ A := by ext; simp [Z,board,core,A]
  have hm : mainSet U ⊆ Z := eq.symm ▸ subset_union_left
  have hi : Function.Injective (fun x : ℕ => (x:ℤ)) := Nat.cast_injective
  have dz : D v 0 = 0 := rfl
  have ds := h.ds
  have pos (i : Fin 4) : 0 ≤ D v i := by fin_cases i <;> norm_num <;> omega
  have inj : Function.Injective (D v) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num at e ⊢ <;> omega
  constructor
  · refine le_trans ?_ (card_le_card hm)
    unfold mainSet
    rw [card_image_of_injective _ hi,card_biUnion (fun i _ j _ hij => h.apart i j hij)]
    simp [h.size]
  intro i
  let hit (d : ℤ) := Z.filter fun y => y+d ∈ mirror n (E ∩ Bset n)
  let P := (U i).image fun x : ℕ => (x:ℤ)
  have pc : P.card = m := (card_image_of_injective _ hi).trans (h.size i)
  have pp : D v i ∈ arms v := mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have sub : P ⊆ hit (D v i) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨hm (mem_image.mpr ⟨x,mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,rfl⟩),
      (hh i x hx _ pp).mpr rfl⟩
  have src (d : ℤ) (hd : d ∈ arms v) (y : ℤ) (hy : y ∈ hit d) (hn : y ∉ A) :
      ∃ j, ∃ x ∈ U j, (x:ℤ) = y ∧ d = D v j := by
    obtain ⟨hz,he⟩ := mem_filter.mp hy
    rw [eq] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp hz).resolve_right hn)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact ⟨j,x,hj,rfl,(hh j x hj d hd).mp he⟩
  have ub : hit (D v i) ⊆ P ∪ A := by
    intro y hy
    by_cases hn : y ∈ A
    · exact mem_union_right _ hn
    obtain ⟨j,x,hx,e,he⟩ := src _ pp y hy hn
    obtain rfl := inj he
    exact mem_union_left _ (mem_image.mpr ⟨x,hx,e⟩)
  have lo : (m:ℝ) ≤ (hit (D v i)).card := by
    exact_mod_cast pc.ge.trans (card_le_card sub)
  have up : ((hit (D v i)).card:ℝ) ≤ m + 9 := by
    exact_mod_cast (card_le_card ub).trans ((card_union_le _ _).trans
      (Nat.add_le_add pc.le (extraCard v t)))
  by_cases h0 : i = 0
  · subst i
    simp only [g,panel,mark,↓reduceIte]
    have he := shiftCount (n:=n) (E:=E ∩ Bset n) (Z:=Z) (D v 0)
    simp only [dz,sub_zero,add_zero] at he
    rw [he]
    simp only [hit,dz,add_zero] at lo up
    exact ⟨lo,by linarith⟩
  have neg : hit (-D v i) ⊆ A := by
    intro y hy
    by_contra hn
    obtain ⟨j,_,_,_,he⟩ := src _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)) y hy hn
    have := inj.ne h0
    have := pos i
    have := pos j
    omega
  have nu : ((hit (-D v i)).card:ℝ) ≤ 9 := by
    exact_mod_cast (card_le_card neg).trans (extraCard v t)
  have he := shiftCount (n:=n) (E:=E ∩ Bset n) (Z:=Z) (-D v i)
  simp only [sub_neg_eq_add] at he
  simp only [g,panel,mark,h0,↓reduceIte,col,sum_add_distrib]
  rw [shiftCount,he]
  unfold hit at lo up nu
  constructor
  · exact lo.trans (le_add_of_nonneg_right (by positivity))
  · linarith

end DenseQ
