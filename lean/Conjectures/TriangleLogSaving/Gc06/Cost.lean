import Conjectures.TriangleLogSaving.Gc06.Scene
import Conjectures.TriangleLogSaving.Gc06.Sparse

open Finset
open scoped Classical
noncomputable section
namespace TileC

def tilt (s : ℤ) (i : Fin 4) : ℤ := if i = 3 then s else 0
def tableSum {k : ℕ} (v : V k) (i : Fin 4) (X : Finset ℕ) :=
  ∀ f : ℤ → ℝ, (∑ x ∈ X, f (x:ℤ)) =
    ∑ d ∈ shape k i, ((∑ y ∈ v.L, f ((v.n:ℤ) - tilt v.S i - y + enc v.s d)) -
      ∑ y ∈ v.R, f ((v.n:ℤ) - tilt v.S i - y + enc v.s d))

variable {k : ℕ}

private def moveCost (a : ℤ) (g : ℤ →₀ ℝ) :=
  Finsupp.equivMapDomain (Equiv.addRight a) g

private lemma moveVal (a : ℤ) (g : ℤ →₀ ℝ) (z : ℤ) :
    moveCost a g z = g (z-a) := by
  simp [moveCost, sub_eq_add_neg]

private lemma moveSize (a : ℤ) (g : ℤ →₀ ℝ) :
    (moveCost a g).support.card = g.support.card := by
  simp [moveCost, Finsupp.equivMapDomain]

private lemma moveEval (a : ℤ) (g : ℤ →₀ ℝ) (f : ℤ → ℝ) :
    Finsupp.linearCombination ℝ f (moveCost a g) =
    ∑ x ∈ g.support, g x * f (x+a) := by
  rw [Finsupp.linearCombination_apply, moveCost, Finsupp.sum_equivMapDomain]
  rfl

private def delay (v : V k) (i : Fin 4) (d : Ix k → ℤ) := enc v.s d - tilt v.S i

private def residual (v : V k) (g : Fin 4 → (ℤ →₀ ℝ)) : ℤ →₀ ℝ :=
  ∑ i, ∑ d ∈ shape k i, moveCost (delay v i d) (g i)

private lemma tableConv (v : V k) (S : Fin 4 → Finset ℕ) (h : ∀ i, tableSum v i (S i))
    (g : Fin 4 → (ℤ →₀ ℝ)) (z : ℤ) :
    (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) =
    (∑ y ∈ v.L, residual v g (z-v.n+y)) - ∑ y ∈ v.R, residual v g (z-v.n+y) := by
  simp only [residual, Finsupp.finsetSum_apply, moveVal]
  rw [sum_comm (s := v.L), sum_comm (s := v.R), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := v.L), sum_comm (s := v.R), ← sum_sub_distrib]
  refine (h i (fun x => g i (z-x))).trans ?_
  refine sum_congr rfl fun d _ => ?_
  unfold delay
  congr 1 <;> refine sum_congr rfl fun y _ => ?_ <;> congr 1 <;> omega

private lemma cancelCost (L R : Finset ℤ) (hn : L.Nonempty) (hd : Disjoint L R)
    (r : ℤ →₀ ℝ) (h : ∀ z : ℤ, (∑ y ∈ L, r (z+y)) = ∑ y ∈ R, r (z+y)) : r = 0 := by
  by_contra hr
  obtain ⟨x,hx,hm⟩ := exists_max_image r.support id
    (nonempty_iff_ne_empty.mpr (mt Finsupp.support_eq_empty.mp hr))
  obtain ⟨a,ha,hl⟩ := exists_min_image (L ∪ R) id (hn.mono subset_union_left)
  have vanish (y) (hy : y ∈ L ∪ R) (ne : y ≠ a) : r (x-a+y) = 0 := by
    by_contra hz
    have h1 : x-a+y ≤ x := hm _ (Finsupp.mem_support_iff.mpr hz)
    have h2 : a ≤ y := hl _ hy
    omega
  have H := h (x-a)
  apply Finsupp.mem_support_iff.mp hx
  rcases mem_union.mp ha with ha | ha
  · rw [sum_eq_single_of_mem a ha (fun y hy => vanish y (mem_union_left _ hy)),
        sum_eq_zero (fun y hy => vanish y (mem_union_right _ hy)
          (by rintro rfl; exact disjoint_left.mp hd ha hy)), sub_add_cancel] at H
    exact H
  · rw [sum_eq_single_of_mem a ha (fun y hy => vanish y (mem_union_right _ hy)),
        sum_eq_zero (fun y hy => vanish y (mem_union_left _ hy)
          (by rintro rfl; exact disjoint_left.mp hd hy ha)), sub_add_cancel] at H
    exact H.symm

private lemma costLower (v : V k) (hs : UnitS v.s) (g : Fin 4 → (ℤ →₀ ℝ))
    (hne : ∃ i, g i ≠ 0) (hr : residual v g = 0) :
    3*2^k ≤ ∑ i, (g i).support.card := by
  let u := fun i => moveCost (-tilt v.S i) (g i)
  have sz (i) : (u i).support.card = (g i).support.card := moveSize _ _
  have ne : ∃ i, u i ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    refine ⟨i,fun hz => hi (Finsupp.support_eq_empty.mp (card_eq_zero.mp ?_))⟩
    rw [← sz, hz]
    simp
  simp_rw [← sz]
  apply sparse v.s hs u ne
  intro f
  have H := congrArg (Finsupp.linearCombination ℝ f) hr
  rw [map_zero] at H
  unfold residual at H
  simp only [map_sum] at H
  refine Eq.trans ?_ H
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have eq : moveCost (delay v i d) (g i) = moveCost (enc v.s d) (u i) := by
    ext z
    simp only [u, moveVal, delay]
    congr 1
    omega
  rw [eq, moveEval]

private def stamp (v : V k) (i : Fin 4) : ℤ →₀ ℝ :=
  ∑ d ∈ shape k i, Finsupp.single (delay v i d) 1

private lemma stampSize (v : V k) (i : Fin 4) : (stamp v i).support.card ≤ (shape k i).card := by
  refine le_trans (card_le_card (t := (shape k i).image (delay v i)) ?_) card_image_le
  intro z hz
  by_contra he
  apply Finsupp.mem_support_iff.mp hz
  rw [stamp, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun d hd => Finsupp.single_eq_of_ne
    (fun e => he (mem_image.mpr ⟨d,hd,e.symm⟩))

private lemma stampNe (v : V k) (i : Fin 4) : stamp v i ≠ 0 := by
  have hn : (shape k i).Nonempty :=
    ⟨_,mem_image_of_mem _ (mem_univ (fun _ : Option (Fin k) => true))⟩
  intro hz
  have H := congrArg (Finsupp.linearCombination ℝ (fun _ : ℤ => (1 : ℝ))) hz
  simp [stamp,map_sum,Finsupp.linearCombination_single] at H
  exact hn.ne_empty H

private lemma stampPair (v : V k) (z : ℤ) (i j : Fin 4) :
    (∑ d ∈ shape k i, stamp v j (z-delay v i d)) =
      ∑ e ∈ shape k j, stamp v i (z-delay v j e) := by
  simp only [stamp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  split_ifs <;> first | rfl | omega

private lemma stampThird (v : V k) : (stamp v 3).support.card ≤ 2^k := by
  let a := fun (ε : Fin k → Bool) => digit (k := k) 3 (Option.elim · false ε)
  have sub : shape k 3 ⊆ univ.image a := by
    intro d hd
    obtain ⟨ε,_,rfl⟩ := mem_image.mp hd
    refine mem_image.mpr ⟨fun j => ε (some j),mem_univ _,?_⟩
    funext j
    rcases j with ⟨i,_ | j⟩ <;> simp [a,digit,axes]
    rfl
  refine (stampSize _ _).trans ((card_le_card sub).trans (card_image_le.trans ?_))
  simp

private lemma costUpper (v : V k) :
    ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ 3*2^k ∧
      residual v g = 0 := by
  let g : Fin 4 → (ℤ →₀ ℝ) := ![stamp v 3,0,0,-stamp v 0]
  refine ⟨g,⟨0,stampNe _ _⟩,?_,?_⟩
  · have h0 : (stamp v 0).support.card ≤ 2^(k+1) := by
      refine (stampSize v 0).trans (card_image_le.trans ?_)
      simp
    have h3 := stampThird v
    rw [pow_succ] at h0
    simp [g, Fin.sum_univ_four]
    omega
  · ext z
    simp only [residual, Finsupp.finsetSum_apply, moveVal]
    simpa [Fin.sum_univ_four, g, sum_neg_distrib, sub_eq_add_neg] using sub_eq_zero.mpr (stampPair v z 0 3)

theorem costLaw {k : ℕ} (v : V k) (hs : UnitS v.s) (hn : v.L.Nonempty) (hd : Disjoint v.L v.R)
    (S : Fin 4 → Finset ℕ) (h : ∀ i, tableSum v i (S i)) :
    let cost := fun (S : Fin 4 → Finset ℕ) (b : ℕ) =>
      ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
        ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0
    ∀ b : ℕ, cost S b ↔ 3*2^k ≤ b := by
  intro cost b
  constructor
  · rintro ⟨g,hg,hb,hz⟩
    refine (costLower v hs g hg ?_).trans hb
    apply cancelCost v.L v.R hn hd
    intro z
    have eq := hz (z+v.n)
    rw [tableConv v S h, add_sub_cancel_right] at eq
    exact sub_eq_zero.mp eq
  · intro hb
    obtain ⟨g,hg,hc,hr⟩ := costUpper v
    refine ⟨g,hg,hc.trans hb,fun z => ?_⟩
    rw [tableConv v S h, hr]
    simp

end TileC
