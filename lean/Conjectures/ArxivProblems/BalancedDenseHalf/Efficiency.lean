import Conjectures.ArxivProblems.BalancedDenseHalf.Clique

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small

def toll (X Y : Profile n) (e : Sym2 (Fin n)) :=
  (e.map (X+Y)).mul - (e.map X).mul - (e.map Y).mul

theorem toll_eq (G : SimpleGraph (Fin n)) (X Y : Profile n) :
    ∑ e ∈ G.edgeFinset, toll X Y e = cross G X Y := by
  simp only [toll,Finset.sum_sub_distrib]
  change cost G (X+Y) - cost G X - cost G Y = _
  rw [cost_add]
  ring

theorem toll_nn (hx : 0 ≤ X) (hy : 0 ≤ Y) (e : Sym2 (Fin n)) : 0 ≤ toll X Y e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [toll,Sym2.map_mk,Sym2.mul_mk,Pi.add_apply]
    linarith only [mul_nonneg (hx i) (hy j),mul_nonneg (hx j) (hy i)]

theorem toll_sq (X Y : Profile n) (e : Sym2 (Fin n)) :
    4*(e.map (X*Y)).mul ≤ (toll X Y e)^2 := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [toll,Sym2.map_mk,Sym2.mul_mk,Pi.add_apply,Pi.mul_apply]
    linarith only [sq_nonneg (X i*Y j-X j*Y i)]

theorem toll_bound (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    4*cost G (X*Y) ≤ cross G X Y ^2 := by
  rw [cost,Finset.mul_sum,pow_two,← toll_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => (toll_sq X Y e).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := toll X Y) (fun e _ => toll_nn hx hy e) he) (toll_nn hx hy e)

def supp (X : Profile n) := Finset.univ.filter (fun i => 0 < X i)

theorem supp_iff {i : Fin n} : i ∈ supp X ↔ 0 < X i := by simp [supp]

def active (X Y : Profile n) : Profile n := fun i => if 0 < X i then Y i else 0

theorem active_nn (X : Profile n) (hy : 0 ≤ Y) : 0 ≤ active X Y := by
  intro i
  change 0 ≤ if 0 < X i then Y i else 0
  split
  · exact hy i
  · exact le_rfl

theorem active_mass (X Y : Profile n) : mass (active X Y) = ∑ i ∈ supp X, Y i := by
  rw [supp,Finset.sum_filter]
  rfl

theorem active_same (hx : 0 ≤ X) (Y : Profile n) : X*active X Y = X*Y := by
  funext i
  rcases (show 0 ≤ X i from hx i).eq_or_lt with h|h
  · simp [← h]
  · simp [active,h]

theorem self_absent (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i : Fin n) :
    deg G X i+X i ≤ mass X := by
  have hh := Finset.single_le_sum (f := rest G X i) (s := Finset.univ)
    (fun j _ => rest_nn G hx i j) (Finset.mem_univ i)
  change rest G X i i ≤ mass (rest G X i) at hh
  rw [mass_rest,vacant] at hh
  have ht : rest G X i i = X i := by
    simp [rest,nb]
  rw [ht] at hh
  linarith

def fee (X Y : Profile n) := mass X-mass (X*Y)

theorem few (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : ∑ i ∈ supp X, Y i ≤ 1) : 4*cost G (X*Y) ≤ fee X Y^2 := by
  have ht := active_nn X hy
  have hs : cross G X (active X Y) ≤ fee X Y := by
    have hh := wt_le (f := deg G (active X Y)) (g := fun i => 1-Y i) hx (by
      intro i hi
      have hd := self_absent G ht i
      rw [active_mass,show active X Y i = Y i by simp [active,hi]] at hd
      linarith)
    rw [wt_deg,wt_diff,wt_const,one_mul] at hh
    exact hh
  have hu := toll_bound G hx ht
  rw [active_same hx] at hu
  exact hu.trans (pow_le_pow_left₀ (cross_bound G hx ht).1 hs 2)

end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {U V : Profile n} {i j : Fin n}

structure Ticket (G : SimpleGraph (Fin n)) (U : Profile n) : Prop where
  free : G.CliqueFree 4
  nn : 0 ≤ U
  ub : ∀ i, U i ≤ 1
  edge : ∀ i j, G.Adj i j → U i+U j ≤ 1
  tri : ∀ i j k, G.Adj i j → G.Adj j k → G.Adj i k → U i+U j+U k ≤ 1

theorem Ticket.clique (h : Ticket G U) (S : Finset (Fin n)) (hs : G.IsClique S) :
    ∑ i ∈ S, U i ≤ 1 := by
  have hh : S.card < 4 := by
    by_contra! hn
    obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hn
    exact h.free T ⟨hs.subset hT,hc⟩
  generalize hk : S.card = c at *
  interval_cases c
  · rw [Finset.card_eq_zero.mp hk]
    simp
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hk
    simpa using h.ub i
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hk
    rw [Finset.sum_pair hij]
    exact h.edge i j (hs (by simp) (by simp) hij)
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hk
    rw [Finset.sum_insert (by simp [hij,hik]),Finset.sum_pair hjk,← add_assoc]
    exact h.tri i j k (hs (by simp) (by simp) hij) (hs (by simp) (by simp) hjk)
      (hs (by simp) (by simp) hik)

def atom (i : Fin n) (t : ℝ) : Profile n := fun j => if j = i then t else 0

theorem mass_atom (i : Fin n) (t : ℝ) : mass (atom i t) = t := by simp [mass,atom]

theorem cross_atom (G : SimpleGraph (Fin n)) (X : Profile n) (i : Fin n) (t : ℝ) :
    cross G (atom i t) X = t * deg G X i := by
  simp [cross,atom,ite_mul]

theorem atom_mul (U : Profile n) (i : Fin n) (t : ℝ) :
    atom i t * U = atom i (t*U i) := by
  funext j
  by_cases h : j = i <;> simp [atom,h]

theorem away (G : SimpleGraph (Fin n)) {i j : Fin n} (h : ¬ G.Adj i j)
    (t : ℝ) : deg G (atom j t) i = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases he : k = j <;> simp [atom,he,h]

theorem cost_atom (G : SimpleGraph (Fin n)) (i : Fin n) (t : ℝ) :
    cost G (atom i t) = 0 := by
  have hh := cross_self G (atom i t)
  rw [cross_atom,away G (by simp)] at hh
  linarith

def move (X : Profile n) (i j : Fin n) (t : ℝ) :=
  X-atom i (X i)+atom j t

theorem move_nonneg (hx : 0 ≤ X) (i j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ move X i j t := by
  intro k
  change 0 ≤ X k-atom i (X i) k+atom j t k
  unfold atom
  have hk : 0 ≤ X k := hx k
  split_ifs <;> subst_vars <;> linarith

theorem move_lt (hi : 0 < X i) (hj : 0 < X j) (hne : i ≠ j) (t : ℝ) :
    (supp (move X i j t)).card < (supp X).card := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    by_cases h : k = j
    · exact supp_iff.mpr (h.symm ▸ hj)
    rw [supp_iff] at hk ⊢
    by_cases h' : k = i
    · rw [h']; exact hi
    · simpa [move,atom,h,h'] using hk
  intro h
  have hh := h (supp_iff.mpr hi)
  simpa [supp_iff,move,atom,hne] using hh

theorem move_fee (X U : Profile n) (i j : Fin n) (t : ℝ) :
    fee (move X i j t) U = fee X U - X i*(1-U i)+t*(1-U j) := by
  rw [fee,fee,move,add_mul,sub_mul,atom_mul,atom_mul]
  simp only [mass_add,mass_sub,mass_atom]
  ring

def valueAt (G : SimpleGraph (Fin n)) (X U : Profile n) (i : Fin n) :=
  U i * deg G (X*U) i

theorem move_cost (X U : Profile n) (hij : ¬ G.Adj i j) (t : ℝ) :
    cost G (move X i j t*U) =
      cost G (X*U) - X i * valueAt G X U i + t * valueAt G X U j := by
  rw [move,add_mul,sub_mul,atom_mul,atom_mul,cost_add,cost_sub,cost_atom,cost_atom,
    cross_sub,cross_symm G (X*U),cross_atom,cross_symm G (X*U),cross_atom,
    cross_atom,away G hij]
  unfold valueAt
  ring

end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {U V : Profile n} {i j : Fin n}

theorem Ticket.value_free (h : Ticket G U) (X : Profile n) (h0 : 1-U i = 0) :
    valueAt G X U i = 0 := by
  unfold valueAt
  suffices deg G (X*U) i = 0 by rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with he
  · have hu : U j = 0 := by linarith [h.edge i j he,show 0 ≤ U j from h.nn j]
    rw [Pi.mul_apply,hu,mul_zero]
  · rfl

theorem Ticket.improve (h : Ticket G U) (hi : 0 < X i) (hj : 0 < X j)
    (hne : i ≠ j) (hij : ¬ G.Adj i j)
    (hcase : 1-U i = 0 ∨ (0 < 1-U j ∧
         valueAt G X U i * (1-U j) ≤ valueAt G X U j * (1-U i))) (hx : 0 ≤ X) :
    ∃ Y : Profile n, 0 ≤ Y ∧ (supp Y).card < (supp X).card ∧
      fee Y U = fee X U ∧ cost G (X*U) ≤ cost G (Y*U) := by
  rcases hcase with hf|⟨hp,hv⟩
  · refine ⟨move X i j 0,move_nonneg hx i j le_rfl,move_lt hi hj hne 0,?_,?_⟩
    · rw [move_fee,hf];ring
    · rw [move_cost X U hij,h.value_free X hf];exact le_of_eq (by ring)
  let t := X i*(1-U i)/(1-U j)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hi.le (sub_nonneg.mpr (h.ub i))) hp.le
  have he : t*(1-U j) = X i*(1-U i) := div_mul_cancel₀ _ hp.ne'
  refine ⟨move X i j t,move_nonneg hx i j ht,move_lt hi hj hne t,?_,?_⟩
  · rw [move_fee,he];ring
  · rw [move_cost X U hij]
    apply le_of_mul_le_mul_right _ hp
    linarith only [congrArg (fun a => a * valueAt G X U j) he,
      mul_le_mul_of_nonneg_left hv hi.le]

theorem Ticket.bound (h : Ticket G U) (hx : 0 ≤ X) : 4*cost G (X*U) ≤ fee X U^2 := by
  generalize hm : (supp X).card = m
  induction m using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    by_cases hs : G.IsClique (supp X)
    · exact few G hx h.nn (h.clique _ hs)
    change ¬ Set.Pairwise (↑(supp X)) G.Adj at hs
    unfold Set.Pairwise at hs
    push Not at hs
    obtain ⟨i,hi,j,hj,hne,hij⟩ := hs
    have hi' := supp_iff.mp hi
    have hj' := supp_iff.mp hj
    have hr : ¬ G.Adj j i := fun e => hij e.symm
    have hc : ∃ Y : Profile n, 0 ≤ Y ∧ (supp Y).card < (supp X).card ∧
        fee Y U = fee X U ∧ cost G (X*U) ≤ cost G (Y*U) := by
      rcases (sub_nonneg.mpr (h.ub i)).eq_or_lt with hh|pi
      · exact h.improve hi' hj' hne hij (.inl hh.symm) hx
      rcases (sub_nonneg.mpr (h.ub j)).eq_or_lt with hh|pj
      · exact h.improve hj' hi' hne.symm hr (.inl hh.symm) hx
      rcases le_total (valueAt G X U i * (1-U j)) (valueAt G X U j * (1-U i)) with h1|h1
      · exact h.improve hi' hj' hne hij (.inr ⟨pj,h1⟩) hx
      · exact h.improve hj' hi' hne.symm hr (.inr ⟨pi,h1⟩) hx
    obtain ⟨Y,hy,hl,hf,hc'⟩ := hc
    have hb := ih _ (hl.trans_eq hm) hy rfl
    rw [hf] at hb
    exact (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 4)).trans hb

end Small
end

end BDH
