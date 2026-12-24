import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordQuotient
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordTensor

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### RootedWinding -/
section PortRootedWinding
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- Changing the predecessor changes the carry by two one-color terms. -/
theorem carry_change_cut (p : ℕ) [NeZero p] (v u x y : ZMod p) :
    carry p u x y = carry p v x y - carry p v u y + carry p v u x := by
  have h := carry_cocycle p v u x y
  linear_combination h

/-- Cut independence for any bilinear color array satisfying the actual
sum-of-colors relations. No invariance of the array is assumed. -/
theorem carry_pair_sum (p : ℕ) [NeZero p]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : ZMod p → ZMod p → M)
    (hrow : ∀ x, ∑ y : ZMod p, f x y = 0)
    (hcol : ∀ y, ∑ x : ZMod p, f x y = 0) (u : ZMod p) :
    (∑ x : ZMod p, ∑ y : ZMod p, carry p u x y • f x y) =
      ∑ x : ZMod p, ∑ y : ZMod p, if x.val < y.val then f x y else 0 := by
  simp_rw [carry_change_cut p (-1) u, add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ x : ZMod p, ∑ y : ZMod p, carry p (-1) u y • f x y) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hcol, smul_zero, Finset.sum_const_zero]
  have h2 : (∑ x : ZMod p, ∑ y : ZMod p, carry p (-1) u x • f x y) = 0 := by
    simp only [← Finset.smul_sum, hrow, smul_zero, Finset.sum_const_zero]
  rw [h1, h2, sub_zero, add_zero]
  simp only [carry_neg_one, ite_smul, one_smul, zero_smul]

/-- A paired word with one pair prepended. -/
def pairWordCons {K : Type*} {k : ℕ} (x y : K) (w : Fin k × Fin 2 → K) :
    Fin (k+1) × Fin 2 → K :=
  fun ij => Fin.cases (![x,y] ij.2) (fun i => w (i,ij.2)) ij.1

@[simp]
theorem pairWordCons_zero {K : Type*} {k : ℕ} (x y : K) (w : Fin k × Fin 2 → K) (j : Fin 2) :
    pairWordCons x y w (0,j) = ![x,y] j := rfl

@[simp]
theorem pairWordCons_succ {K : Type*} {k : ℕ} (x y : K) (w : Fin k × Fin 2 → K)
    (i : Fin k) (j : Fin 2) : pairWordCons x y w (i.succ,j) = w (i,j) := rfl

/-- Split the first pair from the remaining word. -/
def pairWordConsEquiv (K : Type*) (k : ℕ) :
    (K × K) × (Fin k × Fin 2 → K) ≃ (Fin (k+1) × Fin 2 → K) where
  toFun z := pairWordCons z.1.1 z.1.2 z.2
  invFun w := ((w (0,0),w (0,1)),fun ij => w (ij.1.succ,ij.2))
  left_inv z := by rcases z with ⟨⟨x,y⟩,w⟩; rfl
  right_inv w := by
    funext ij
    rcases ij with ⟨i,j⟩
    cases i using Fin.cases with
    | zero => fin_cases j <;> rfl
    | succ i => rfl

/-- Summation by the first pair of colors. -/
theorem sum_pairWordCons {K M : Type*} [Fintype K] [AddCommMonoid M]
    (k : ℕ) (f : (Fin (k+1) × Fin 2 → K) → M) :
    (∑ w, f w) = ∑ x : K, ∑ y : K, ∑ w, f (pairWordCons x y w) := by
  rw [← Equiv.sum_comp (pairWordConsEquiv K k)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- The actual ordered Alexander--Whitney product of consecutive carry
triangles; the last vertex of each triangle is the next predecessor. -/
def rootedCarryProduct (p : ℕ) : (k : ℕ) → ZMod p → (Fin k × Fin 2 → ZMod p) → ZMod p
  | 0, _, _ => 1
  | k+1, u, w => carry p u (w (0,0)) (w (0,1)) *
      rootedCarryProduct p k (w (0,1)) (fun ij => w (ij.1.succ,ij.2))

@[simp]
theorem rootedCarryProduct_cons (p k : ℕ) (u x y : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    rootedCarryProduct p (k+1) u (pairWordCons x y w) =
      carry p u x y * rootedCarryProduct p k y w := rfl

@[simp]
theorem pairWordCons_update_tail {K : Type*} {k : ℕ}
    (x y z : K) (w : Fin k × Fin 2 → K) (i : Fin k × Fin 2) :
    pairWordCons x y (Function.update w i z) =
      Function.update (pairWordCons x y w) (i.1.succ,i.2) z := by
  classical
  funext ab
  rcases ab with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => simp [Function.update_apply, Ne.symm (Fin.succ_ne_zero i.1)]
  | succ a => simp [Function.update_apply, Prod.ext_iff]

@[simp]
theorem pairWordCons_update_first {K : Type*} {k : ℕ}
    (x y z : K) (w : Fin k × Fin 2 → K) :
    Function.update (pairWordCons x y w) (0,0) z = pairWordCons z y w := by
  classical
  funext ab
  rcases ab with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => fin_cases b <;> simp [Function.update_apply]
  | succ a => simp [Function.update_apply]

@[simp]
theorem pairWordCons_update_second {K : Type*} {k : ℕ}
    (x y z : K) (w : Fin k × Fin 2 → K) :
    Function.update (pairWordCons x y w) (0,1) z = pairWordCons x z w := by
  classical
  funext ab
  rcases ab with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => fin_cases b <;> simp [Function.update_apply]
  | succ a => simp [Function.update_apply]

@[simp]
theorem pairWordCons_increasing (p k : ℕ) (x y : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    (∀ i : Fin (k+1), (pairWordCons x y w (i,0)).val < (pairWordCons x y w (i,1)).val) ↔
      x.val < y.val ∧ ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val := by
  simp [Fin.forall_fin_succ]

/-- Backwards summation of the ordered carry cup product. The conclusion
holds for every array satisfying the defining relation in each coordinate. -/
theorem rootedCarryProduct_sum (p k : ℕ) [NeZero p]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : (Fin k × Fin 2 → ZMod p) → M)
    (hrel : ∀ w i, (∑ x : ZMod p, f (Function.update w i x)) = 0) (u : ZMod p) :
    (∑ w, rootedCarryProduct p k u w • f w) =
      ∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then f w else 0 := by
  induction k generalizing u with
  | zero => simp [rootedCarryProduct]
  | succ k ih =>
    rw [sum_pairWordCons k, sum_pairWordCons k]
    simp_rw [rootedCarryProduct_cons, mul_smul, ← Finset.smul_sum]
    have htail (x y : ZMod p) :
        (∑ w, rootedCarryProduct p k y w • f (pairWordCons x y w)) =
          ∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
            f (pairWordCons x y w) else 0 := by
      apply ih (fun w => f (pairWordCons x y w))
      intro w i
      simpa only [pairWordCons_update_tail] using hrel (pairWordCons x y w) (i.1.succ,i.2)
    simp_rw [htail]
    let g : ZMod p → ZMod p → M := fun x y =>
      ∑ w : Fin k × Fin 2 → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then f (pairWordCons x y w) else 0
    have hrow (x : ZMod p) : ∑ y : ZMod p, g x y = 0 := by
      dsimp [g]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro w hw
      by_cases h : ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
      · simp only [ite_eq_left h]
        simpa only [pairWordCons_update_second] using hrel (pairWordCons x 0 w) (0,1)
      · simp only [h, ite_false, Finset.sum_const_zero]
    have hcol (y : ZMod p) : ∑ x : ZMod p, g x y = 0 := by
      dsimp [g]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro w hw
      by_cases h : ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
      · simp only [ite_eq_left h]
        simpa only [pairWordCons_update_first] using hrel (pairWordCons 0 y w) (0,0)
      · simp only [h, ite_false, Finset.sum_const_zero]
    change (∑ x, ∑ y, carry p u x y • g x y) = _
    rw [carry_pair_sum p g hrow hcol u]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    dsimp [g]
    simp only [pairWordCons_increasing, ite_and]
    by_cases h : x.val < y.val
    · simp only [ite_eq_left h]
    · simp only [h, ite_false, Finset.sum_const_zero]

/-- The rooted winding cup power is exactly the evaluator's reference tensor. -/
theorem rootedCarryProduct_wordTensor (p k : ℕ) [Fact p.Prime] (u : ZMod p) :
    (∑ w : Fin k × Fin 2 → ZMod p, rootedCarryProduct p k u w •
      wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
    ∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0 := by
  letI : AddCommGroup (ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p)) :=
    Module.addCommMonoidToAddCommGroup (ZMod p)
  exact rootedCarryProduct_sum p k _
    (wordTensor_sum_update (ZMod p) (Fin k × Fin 2) (ZMod p)) u

end AsymptoticSierksma
end
end PortRootedWinding

/-! ### CarryCup -/
section PortCarryCup
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual consecutive-triangle coefficient of the ordered carry cup power. -/
def carryCupCoefficient (p k : ℕ) (c : Fin (2*k+1) → ZMod p) : ZMod p :=
  ∏ i : Fin k, carry p
    (c ⟨2*i.val, by omega⟩)
    (c ⟨2*i.val+1, by omega⟩)
    (c ⟨2*i.val+2, by omega⟩)

/-- Nonroot colors grouped into their consecutive pairs. -/
def pairOfColors {K : Type*} (k : ℕ) (c : Fin (2*k+1) → K) : Fin k × Fin 2 → K :=
  fun ij => c ⟨2*ij.1.val+ij.2.val+1, by have := ij.1.isLt; have := ij.2.isLt; omega⟩

/-- Delete the first two colors, retaining their shared endpoint as the next root. -/
def colorsDropTwo {K : Type*} {k : ℕ} (c : Fin (2*(k+1)+1) → K) : Fin (2*k+1) → K :=
  fun i => c ⟨i.val+2, by omega⟩

theorem carryCupCoefficient_succ (p k : ℕ) (c : Fin (2*(k+1)+1) → ZMod p) :
    carryCupCoefficient p (k+1) c =
      carry p (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) *
      carryCupCoefficient p k (colorsDropTwo c) := by
  unfold carryCupCoefficient
  rw [Fin.prod_univ_succ]
  congr 1

/-- The independently written consecutive-triangle product agrees with the
recursive ordered cup coefficient used in the backwards color summation. -/
theorem carryCupCoefficient_eq_rooted (p k : ℕ) (c : Fin (2*k+1) → ZMod p) :
    carryCupCoefficient p k c = rootedCarryProduct p k (c 0) (pairOfColors k c) := by
  induction k with
  | zero => simp [carryCupCoefficient, rootedCarryProduct]
  | succ k ih =>
    rw [carryCupCoefficient_succ, rootedCarryProduct]
    change carry p (c ⟨0,_⟩) (c ⟨1,_⟩) (c ⟨2,_⟩) * _ =
      carry p (c ⟨0,_⟩) (c ⟨1,_⟩) (c ⟨2,_⟩) * _
    congr 1
    rw [ih]
    congr 1
    funext ij
    dsimp [pairOfColors, colorsDropTwo]
    congr 1
    apply Fin.ext
    simp
    omega

/-- Consecutive pairing of the nonroot ordered positions. -/
def pairedPositionEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

@[simp]
theorem pairedPositionEquiv_val (k : ℕ) (i : Fin k × Fin 2) :
    (pairedPositionEquiv k i).val = 2*i.1.val+i.2.val := by
  simp [pairedPositionEquiv, finProdFinEquiv, Nat.add_comm]

/-- An ordered nonroot word obtained from its paired presentation. -/
def pairedWordToFin {K : Type*} (k : ℕ) (w : Fin k × Fin 2 → K) : Fin (2*k) → K :=
  fun j => w ((pairedPositionEquiv k).symm j)

@[simp]
theorem pairOfColors_cons_pairedWord {K : Type*} (k : ℕ) (u : K) (w : Fin k × Fin 2 → K) :
    pairOfColors k (Fin.cons u (pairedWordToFin k w)) = w := by
  funext ij
  dsimp only [pairOfColors]
  have he : (⟨2*ij.1.val+ij.2.val+1,by have := ij.1.isLt; have := ij.2.isLt; omega⟩ : Fin (2*k+1)) =
      (pairedPositionEquiv k ij).succ := by
    apply Fin.ext
    simp
  rw [he, Fin.cons_succ]
  simp [pairedWordToFin]

/-- The actual ordered consecutive-triangle coefficient at a rooted word. -/
theorem carryCupCoefficient_rootedWord (p k : ℕ) (u : ZMod p)
    (w : Fin k × Fin 2 → ZMod p) :
    carryCupCoefficient p k (Fin.cons u (pairedWordToFin k w)) =
      rootedCarryProduct p k u w := by
  rw [carryCupCoefficient_eq_rooted, Fin.cons_zero, pairOfColors_cons_pairedWord]

/-- The root of the explicitly ordered carry cup coefficient is the exact
increasing-pair reference used by the certified evaluator. -/
theorem carryCupCoefficient_wordTensor_sum (p k : ℕ) [Fact p.Prime] (u : ZMod p) :
    (∑ w : Fin k × Fin 2 → ZMod p,
      carryCupCoefficient p k (Fin.cons u (pairedWordToFin k w)) •
        wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
    ∑ w : Fin k × Fin 2 → ZMod p,
      if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then
        wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0 := by
  simp_rw [carryCupCoefficient_rootedWord]
  exact rootedCarryProduct_wordTensor p k u

end AsymptoticSierksma
end
end PortCarryCup

/-! ### CarryNormalized -/
section PortCarryNormalized
noncomputable section
namespace AsymptoticSierksma

/-- The ordered carry cup cochain is normalized: repeating either endpoint
of an adjacent edge makes the corresponding carry factor vanish. -/
theorem carryCupCoefficient_eq_zero_of_adjacent_eq (p k : ℕ)
    (c : Fin (2*k+1) → ZMod p) (j : Fin (2*k))
    (h : c j.castSucc=c j.succ) : carryCupCoefficient p k c=0 := by
  unfold carryCupCoefficient
  let i : Fin k := ⟨j.val/2,by omega⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  dsimp [i]
  rcases Nat.mod_two_eq_zero_or_one j.val with heven | hodd
  · have e0 : (⟨2*(j.val/2),by omega⟩ : Fin (2*k+1))=j.castSucc := by
      apply Fin.ext
      simp only [Fin.val_castSucc]
      omega
    have e1 : (⟨2*(j.val/2)+1,by omega⟩ : Fin (2*k+1))=j.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [e0,e1,h]
    exact carry_repeat_left p _ _
  · have e1 : (⟨2*(j.val/2)+1,by omega⟩ : Fin (2*k+1))=j.castSucc := by
      apply Fin.ext
      simp only [Fin.val_castSucc]
      omega
    have e2 : (⟨2*(j.val/2)+2,by omega⟩ : Fin (2*k+1))=j.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [e1,e2,h]
    exact carry_repeat_right p _ _

end AsymptoticSierksma
end
end PortCarryNormalized

/-! ### TargetCarryVanishing -/
section PortTargetCarryVanishing
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A nested list of n+1 nonempty finite sets of size at most n must repeat
at adjacent positions. This includes weakly monotone images of strict chains. -/
theorem monotone_finset_chain_adjacent_eq {A : Type*} (n : ℕ)
    (s : Fin (n+1) → Finset A) (hs : Monotone s)
    (hne : ∀ i, (s i).Nonempty) (hcard : ∀ i, (s i).card ≤ n) :
    ∃ j : Fin n, s j.castSucc = s j.succ := by
  classical
  by_contra h
  have hneq : ∀ j : Fin n, s j.castSucc ≠ s j.succ := by simpa using h
  have hstrict : StrictMono (fun i => (s i).card) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs (by exact Nat.le_of_lt j.castSucc_lt_succ), hneq j⟩)
  let f : Fin (n+1) → Fin n := fun i => ⟨(s i).card-1, by
    have hp := (hne i).card_pos
    have hb := hcard i
    omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val hij
    have hi := (hne i).card_pos
    have hj := (hne j).card_pos
    apply hstrict.injective
    change (s i).card-1=(s j).card-1 at he
    change (s i).card=(s j).card
    omega
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hh
  omega

/-- Every actual face in the join of p-color simplex boundaries has at
most card(B)*(p−1) vertices: one distinct vertex is missing from each block. -/
theorem prime_target_face_card_le (p : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (s : PrimeTargetFace p B) : s.val.card ≤ Fintype.card B * (p-1) := by
  classical
  let missing : B → ZMod p := fun b => Classical.choose (s.property.2 b)
  have hm (b : B) : (b,missing b) ∉ s.val := Classical.choose_spec (s.property.2 b)
  let g : Finset (B × ZMod p) := Finset.univ.image (fun b => (b,missing b))
  have hg : g.card=Fintype.card B := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro b c he
      exact congrArg Prod.fst he
  have hd : Disjoint s.val g := by
    apply Finset.disjoint_left.mpr
    intro bc hb hg'
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hg'
    exact hm b hb
  have hc := Finset.card_le_univ (s.val ∪ g)
  rw [Finset.card_union_of_disjoint hd,hg,Fintype.card_prod,ZMod.card] at hc
  have hp : p=(p-1)+1 := by have := NeZero.pos p; omega
  have hm := congrArg (Fintype.card B * ·) hp
  simp only [Nat.mul_add,Nat.mul_one] at hm
  rw [hm] at hc
  omega

/-- The actual counted target dimension forces adjacent equal image faces. -/
theorem prime_target_chain_adjacent_eq (p : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (s : Fin (Fintype.card B*(p-1)+1) → PrimeTargetFace p B)
    (hs : Monotone (fun i => (s i).val)) :
    ∃ j : Fin (Fintype.card B*(p-1)), s j.castSucc = s j.succ := by
  obtain ⟨j,hj⟩ := monotone_finset_chain_adjacent_eq (Fintype.card B*(p-1))
    (fun i => (s i).val) hs (fun i => (s i).property.1)
    (fun i => prime_target_face_card_le p B (s i))
  exact ⟨j,Subtype.ext hj⟩

/-- On a nested target-face list in top source degree, every label carry
cup coefficient vanishes, with the target dimension proved by finite counting. -/
theorem prime_target_chain_carry_eq_zero (p k : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (hdim : 2*k=Fintype.card B*(p-1))
    (label : PrimeTargetFace p B → ZMod p)
    (s : Fin (2*k+1) → PrimeTargetFace p B)
    (hs : Monotone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (s i)) = 0 := by
  obtain ⟨j,hj⟩ := monotone_finset_chain_adjacent_eq (2*k)
    (fun i => (s i).val) hs (fun i => (s i).property.1)
    (fun i => by rw [hdim]; exact prime_target_face_card_le p B (s i))
  apply carryCupCoefficient_eq_zero_of_adjacent_eq p k _ j
  exact congrArg label (Subtype.ext hj)

/-- For d+1 actual target blocks the bound is exactly (d+1)*(p−1). -/
theorem prime_target_blocks_carry_eq_zero (p d k : ℕ) [NeZero p]
    (hdim : 2*k=(d+1)*(p-1))
    (label : PrimeTargetFace p (Fin (d+1)) → ZMod p)
    (s : Fin (2*k+1) → PrimeTargetFace p (Fin (d+1)))
    (hs : Monotone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (s i)) = 0 := by
  exact prime_target_chain_carry_eq_zero p k (Fin (d+1)) (by simpa using hdim) label s hs

/-- In odd characteristic the source degree is determined entirely by the
actual numbers of blocks and colors; no target-dimension premise is needed. -/
theorem prime_target_carry_eq_zero (p : ℕ) [Fact p.Prime] (hp : 2<p)
    (B : Type*) [Fintype B] (label : PrimeTargetFace p B → ZMod p)
    (s : Fin (2*(Fintype.card B*((p-1)/2))+1) → PrimeTargetFace p B)
    (hs : Monotone (fun i => (s i).val)) :
    carryCupCoefficient p (Fintype.card B*((p-1)/2)) (fun i => label (s i)) = 0 := by
  have hodd : p % 2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p-1=2*((p-1)/2) := by omega
  apply prime_target_chain_carry_eq_zero p _ B _ label s hs
  calc
    2*(Fintype.card B*((p-1)/2)) = Fintype.card B*(2*((p-1)/2)) := by ring
    _ = Fintype.card B*(p-1) := by rw [← ha]

end AsymptoticSierksma
end
end PortTargetCarryVanishing

/-! ### TargetCarryAntitone -/
section PortTargetCarryAntitone
noncomputable section
namespace AsymptoticSierksma

theorem antitone_finset_chain_adjacent_eq {A : Type*} (n : ℕ)
    (s : Fin (n+1) → Finset A) (hs : Antitone s)
    (hne : ∀ i, (s i).Nonempty) (hcard : ∀ i, (s i).card ≤ n) :
    ∃ j : Fin n, s j.castSucc = s j.succ := by
  obtain ⟨j,hj⟩ := monotone_finset_chain_adjacent_eq n (fun i => s i.rev)
    (fun i k hik => hs (Fin.rev_le_rev.mpr hik)) (fun i => hne i.rev) (fun i => hcard i.rev)
  exact ⟨j.rev,by simpa only [Fin.rev_castSucc,Fin.rev_succ] using hj.symm⟩

/-- The actual cone-initial segment subdivision lists run in decreasing face order;
the same counted dimension therefore forces their carry cup coefficient to zero. -/
theorem prime_target_antitone_chain_carry_eq_zero (p k : ℕ) [NeZero p] (B : Type*) [Fintype B]
    (hdim : 2*k=Fintype.card B*(p-1)) (label : PrimeTargetFace p B → ZMod p)
    (s : Fin (2*k+1) → PrimeTargetFace p B) (hs : Antitone (fun i => (s i).val)) :
    carryCupCoefficient p k (fun i => label (s i)) = 0 := by
  obtain ⟨j,hj⟩ := antitone_finset_chain_adjacent_eq (2*k) (fun i => (s i).val) hs
    (fun i => (s i).property.1) (fun i => by rw [hdim]; exact prime_target_face_card_le p B (s i))
  apply carryCupCoefficient_eq_zero_of_adjacent_eq p k _ j
  exact congrArg label (Subtype.ext hj)

end AsymptoticSierksma
end
end PortTargetCarryAntitone

/-! ### WordNorm -/
section PortWordNorm
/-! Simultaneous color translation descends to the word quotient, and
vanishing of the norm on word generators implies vanishing on every vector. -/


noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable (F I J : Type*) [CommRing F] [DecidableEq I]
    [Fintype J] [AddCommGroup J]

/-- Translation preserves the defining relation in each color coordinate. -/
theorem shifted_wordClass_sum_update (t : J) (w : I → J) (i : I) :
    (∑ x : J, wordClass F I J (fun j => Function.update w i x j + t)) = 0 := by
  have hu (x : J) : (fun j => Function.update w i x j + t) =
      Function.update (fun j => w j + t) i (x+t) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hu]
  calc
    _ = ∑ x : J, wordClass F I J (Function.update (fun j => w j+t) i x) :=
      Equiv.sum_comp (Equiv.addRight t) (fun x => wordClass F I J
        (Function.update (fun j => w j+t) i x))
    _ = 0 := wordClass_sum_update (fun j => w j+t) i

/-- Simultaneous translation on the actual quotient, defined by its universal
property rather than assumed to preserve the relations. -/
def wordTranslationQuotient (t : J) :
    WordQuotient F I J →ₗ[F] WordQuotient F I J :=
  wordQuotientLift (fun w => wordClass F I J (fun i => w i+t))
    (shifted_wordClass_sum_update F I J t)

@[simp]
theorem wordTranslationQuotient_wordClass (t : J) (w : I → J) :
    wordTranslationQuotient F I J t (wordClass F I J w) =
      wordClass F I J (fun i => w i+t) := by
  exact wordQuotientLift_wordClass _ _ w

@[simp]
theorem wordTranslationQuotient_zero :
    wordTranslationQuotient F I J 0 = LinearMap.id := by
  apply wordQuotient_ext
  intro w
  simp

/-- These maps form the actual additive color-translation action. -/
theorem wordTranslationQuotient_add (s t : J) :
    wordTranslationQuotient F I J (s+t) =
      (wordTranslationQuotient F I J s).comp (wordTranslationQuotient F I J t) := by
  apply wordQuotient_ext
  intro w
  simp only [LinearMap.comp_apply, wordTranslationQuotient_wordClass]
  congr 1
  funext i
  abel

/-- Every translation is invertible on the quotient. -/
def wordTranslationEquiv (t : J) : WordQuotient F I J ≃ₗ[F] WordQuotient F I J where
  toFun := wordTranslationQuotient F I J t
  invFun := wordTranslationQuotient F I J (-t)
  left_inv := by
    intro z
    have h := LinearMap.congr_fun (wordTranslationQuotient_add F I J (-t) t) z
    simpa only [neg_add_cancel, wordTranslationQuotient_zero, LinearMap.id_apply,
      LinearMap.comp_apply] using h.symm
  right_inv := by
    intro z
    have h := LinearMap.congr_fun (wordTranslationQuotient_add F I J t (-t)) z
    simpa only [add_neg_cancel, wordTranslationQuotient_zero, LinearMap.id_apply,
      LinearMap.comp_apply] using h.symm
  map_add' := (wordTranslationQuotient F I J t).map_add
  map_smul' := (wordTranslationQuotient F I J t).map_smul

/-- The cyclic/group norm as a linear operator on the whole quotient. -/
def wordQuotientNorm : WordQuotient F I J →ₗ[F] WordQuotient F I J :=
  ∑ t : J, wordTranslationQuotient F I J t

@[simp]
theorem wordQuotientNorm_apply (z : WordQuotient F I J) :
    wordQuotientNorm F I J z = ∑ t : J, wordTranslationQuotient F I J t z := by
  simp [wordQuotientNorm]

@[simp]
theorem wordQuotientNorm_wordClass (w : I → J) :
    wordQuotientNorm F I J (wordClass F I J w) =
      ∑ t : J, wordClass F I J (fun i => w i+t) := by
  simp

variable {F I J}
variable {N : Type*} [AddCommGroup N] [Module F N]

/-- Checking word norms suffices to annihilate the norm of every quotient
vector, by linearity and the proved quotient universal property. -/
theorem wordQuotient_norm_zero_of_word_norm
    (E : WordQuotient F I J →ₗ[F] N)
    (hE : ∀ w : I → J, E (∑ t : J, wordClass F I J (fun i => w i+t)) = 0) :
    ∀ z : WordQuotient F I J,
      E (∑ t : J, wordTranslationQuotient F I J t z) = 0 := by
  have h : E.comp (wordQuotientNorm F I J) = 0 := by
    apply wordQuotient_ext
    intro w
    simpa only [LinearMap.comp_apply, wordQuotientNorm_wordClass, LinearMap.zero_apply]
      using hE w
  intro z
  simpa only [LinearMap.comp_apply, wordQuotientNorm_apply, LinearMap.zero_apply]
    using LinearMap.congr_fun h z

end AsymptoticSierksma
end
end PortWordNorm

/-! ### TensorTranslation -/
section PortTensorTranslation
noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma
section
variable (F J : Type*) [Field F] [Fintype J] [AddCommGroup J]

/-- Translation on the one-factor color quotient, induced by translating
its color generators. -/
def colorTranslation (t : J) : ColorQuotient F J →ₗ[F] ColorQuotient F J := by
  classical
  let f := Finsupp.linearCombination F (fun x : J => colorClass F J (x+t))
  apply (Submodule.span F {allColors F J}).liftQ f
  apply Submodule.span_le.mpr
  rintro _ rfl
  change f (allColors F J) = 0
  change Finsupp.linearCombination F (fun x : J => colorClass F J (x+t)) (allColors F J) = 0
  simp only [allColors, map_sum, Finsupp.linearCombination_single, one_smul]
  calc
    (∑ x, colorClass F J (x+t)) = ∑ x, colorClass F J x := by
      simpa using Equiv.sum_comp (Equiv.addRight t) (fun x => colorClass F J x)
    _ = 0 := colorClass_sum F J

@[simp]
theorem colorTranslation_colorClass (t x : J) :
    colorTranslation F J t (colorClass F J x) = colorClass F J (x+t) := by
  simp [colorTranslation, colorClass]

omit [AddCommGroup J] in
/-- The one-factor quotient is generated by its color classes. -/
theorem colorQuotient_ext {N : Type*} [AddCommGroup N] [Module F N]
    {L K : ColorQuotient F J →ₗ[F] N}
    (h : ∀ x, L (colorClass F J x) = K (colorClass F J x)) : L = K := by
  have hf : L.comp (Submodule.span F {allColors F J}).mkQ =
      K.comp (Submodule.span F {allColors F J}).mkQ := by
    apply Finsupp.lhom_ext
    intro x c
    have hs : Finsupp.single x c = c • Finsupp.single x (1 : F) := by simp
    rw [hs]
    simpa only [map_smul, LinearMap.comp_apply, colorClass] using congrArg (c • ·) (h x)
  apply LinearMap.ext
  intro z
  obtain ⟨f,rfl⟩ := (Submodule.span F {allColors F J}).mkQ_surjective z
  exact LinearMap.congr_fun hf f

@[simp]
theorem colorTranslation_zero : colorTranslation F J 0 = LinearMap.id := by
  apply colorQuotient_ext
  intro x
  simp

/-- These maps form the additive color action. -/
theorem colorTranslation_add (s t : J) :
    colorTranslation F J (s+t) = (colorTranslation F J s).comp (colorTranslation F J t) := by
  apply colorQuotient_ext
  intro x
  simp [add_comm, add_left_comm]

variable (I : Type*)

/-- The actual diagonal color-translation action on the tensor product. -/
def colorTensorTranslation (t : J) : ColorTensor F I J →ₗ[F] ColorTensor F I J :=
  PiTensorProduct.map (fun _ : I => colorTranslation F J t)

@[simp]
theorem colorTensorTranslation_wordTensor (t : J) (w : I → J) :
    colorTensorTranslation F J I t (wordTensor F I J w) =
      wordTensor F I J (fun i => w i+t) := by
  simp [colorTensorTranslation, wordTensor]

@[simp]
theorem colorTensorTranslation_zero : colorTensorTranslation F J I 0 = LinearMap.id := by
  simp [colorTensorTranslation]

theorem colorTensorTranslation_add (s t : J) :
    colorTensorTranslation F J I (s+t) =
      (colorTensorTranslation F J I s).comp (colorTensorTranslation F J I t) := by
  simp only [colorTensorTranslation, colorTranslation_add, PiTensorProduct.map_comp]

variable [Fintype I] [DecidableEq I]

/-- The presentation equivalence carries the quotient action to the
literal tensor product of the one-factor color translations. -/
theorem wordQuotientTensorEquiv_translation (t : J) :
    (colorTensorTranslation F J I t).comp (wordQuotientTensorEquiv F I J).toLinearMap =
      (wordQuotientTensorEquiv F I J).toLinearMap.comp (wordTranslationQuotient F I J t) := by
  let : AddCommGroup (ColorTensor F I J) := Module.addCommMonoidToAddCommGroup F
  apply wordQuotient_ext
  intro w
  simp

@[simp]
theorem wordQuotientTensorEquiv_symm_translation (t : J) (z : ColorTensor F I J) :
    (wordQuotientTensorEquiv F I J).symm (colorTensorTranslation F J I t z) =
      wordTranslationQuotient F I J t ((wordQuotientTensorEquiv F I J).symm z) := by
  have h := LinearMap.congr_fun (wordQuotientTensorEquiv_translation F J I t)
    ((wordQuotientTensorEquiv F I J).symm z)
  have h' := congrArg (wordQuotientTensorEquiv F I J).symm h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using h'

end
end AsymptoticSierksma
end
end PortTensorTranslation

/-! ### OrderedJoin -/
section PortOrderedJoin
/-! Ordered faces of a join of color sets, its simultaneous translation
quotient cochains, and the actual alternating face differential. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A q-face has q+1 increasing positions and one color at each position. -/
structure OrderedJoinFace (N q : ℕ) (H : Type*) where
  positions : Fin (q+1) ↪o Fin (N+1)
  colors : Fin (q+1) → H

theorem OrderedJoinFace.ext {N q : ℕ} {H : Type*} {f g : OrderedJoinFace N q H}
    (hp : f.positions = g.positions) (hc : f.colors = g.colors) : f = g := by
  cases f
  cases g
  congr

namespace OrderedJoinFace
variable {N q : ℕ} {H : Type*}

/-- Deleting the indexed vertex, with the inherited increasing order. -/
def delete (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) : OrderedJoinFace N q H where
  positions := i.succAboveOrderEmb.trans σ.positions
  colors := fun j => σ.colors (i.succAbove j)

/-- The top face with its usual position order. -/
def top (w : Fin (N+1) → H) : OrderedJoinFace N N H :=
  ⟨(OrderIso.refl _).toOrderEmbedding, w⟩

variable [AddCommGroup H]

/-- Simultaneous translation preserves positions and all face orientations. -/
def translate (σ : OrderedJoinFace N q H) (t : H) : OrderedJoinFace N q H :=
  ⟨σ.positions, fun j => σ.colors j+t⟩

@[simp]
theorem translate_colors (σ : OrderedJoinFace N q H) (t : H) (j : Fin (q+1)) :
    (σ.translate t).colors j = σ.colors j+t := rfl

@[simp]
theorem translate_zero (σ : OrderedJoinFace N q H) : σ.translate 0 = σ := by
  cases σ; simp [translate]

@[simp]
theorem translate_add (σ : OrderedJoinFace N q H) (s t : H) :
    (σ.translate s).translate t = σ.translate (s+t) := by
  refine OrderedJoinFace.ext rfl (funext fun j => ?_)
  exact add_assoc _ _ _

@[simp]
theorem delete_translate (σ : OrderedJoinFace N (q+1) H) (i : Fin (q+2)) (t : H) :
    (σ.translate t).delete i = (σ.delete i).translate t := rfl

@[simp]
theorem translate_top (w : Fin (N+1) → H) (t : H) :
    (top w).translate t = top (fun j => w j+t) := rfl

/-- The translation action on every nonempty ordered face is free. -/
theorem translate_eq_self_iff (σ : OrderedJoinFace N q H) (t : H) :
    σ.translate t = σ ↔ t = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun τ => τ.colors 0) h
    change σ.colors 0+t=σ.colors 0 at hc
    exact add_left_cancel (hc.trans (add_zero _).symm)
  · rintro rfl
    exact translate_zero σ

end OrderedJoinFace

variable (F H : Type*) [Field F] [AddCommGroup H]

/-- Cochains of the ordered orbit-cell quotient: precisely those functions
on ordered faces which are invariant under simultaneous color translation. -/
def orderedJoinCochains (N q : ℕ) : Submodule F (OrderedJoinFace N q H → F) := by
  refine ⟨⟨⟨{u | ∀ σ t, u (σ.translate t) = u σ}, ?_⟩, ?_⟩, ?_⟩
  · intro u v hu hv σ t
    change u (σ.translate t) + v (σ.translate t) = u σ + v σ
    rw [hu σ t, hv σ t]
  · simp
  · intro c u hu σ t
    change c • u (σ.translate t) = c • u σ
    rw [hu σ t]

abbrev OrderedJoinCochain (N q : ℕ) := ↥(orderedJoinCochains F H N q)

instance (N q : ℕ) : CoeFun (OrderedJoinCochain F H N q) (fun _ => OrderedJoinFace N q H → F) :=
  ⟨fun u => u.val⟩

/-- The genuine signed deletion formula on all ordered faces. -/
def joinCoboundaryRaw {N q : ℕ} (u : OrderedJoinFace N q H → F)
    (σ : OrderedJoinFace N (q+1) H) : F :=
  ∑ i : Fin (q+2), (-1 : F)^i.val * u (σ.delete i)

/-- The alternating differential descends to the orbit-cell quotient. -/
def joinCoboundary (N q : ℕ) :
    OrderedJoinCochain F H N q →ₗ[F] OrderedJoinCochain F H N (q+1) where
  toFun u := ⟨joinCoboundaryRaw F H u, by
    intro σ t
    apply Finset.sum_congr rfl
    intro i hi
    rw [OrderedJoinFace.delete_translate, u.property]
    ⟩
  map_add' u v := by
    apply Subtype.ext
    funext σ
    simp [joinCoboundaryRaw, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    apply Subtype.ext
    funext σ
    simp [joinCoboundaryRaw, Finset.mul_sum, mul_left_comm]

@[simp]
theorem joinCoboundary_apply (N q : ℕ) (u : OrderedJoinCochain F H N q)
    (σ : OrderedJoinFace N (q+1) H) :
    joinCoboundary F H N q u σ = ∑ i : Fin (q+2), (-1 : F)^i.val* u (σ.delete i) := rfl

end AsymptoticSierksma
end
end PortOrderedJoin

/-! ### CarryNaturality -/
section PortCarryNaturality
/-!
# Integral vertex corrections for the carry cocycle

Changing an equivariant choice of vertex labels changes the carry cochain
by an explicitly constructed coboundary. The correction is the integer
least-lift difference divided by p, with divisibility proved below.
-/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The integral edge-lift difference after correcting the vertex lifts. -/
def carryCorrectionNumerator (p : ℕ) (a₀ a₁ b₀ b₁ : ZMod p) : ℤ :=
  ((b₀-b₁).val : ℤ) - ((a₀-a₁).val : ℤ) +
    ((a₀-b₀).val : ℤ) - ((a₁-b₁).val : ℤ)

/-- Divide the corrected lift difference by the modulus. -/
def carryCorrectionInt (p : ℕ) (a₀ a₁ b₀ b₁ : ZMod p) : ℤ :=
  carryCorrectionNumerator p a₀ a₁ b₀ b₁ / (p : ℤ)

/-- The correction is the difference of two actual integral carries. -/
theorem carryCorrectionInt_eq (p : ℕ) [NeZero p] (a₀ a₁ b₀ b₁ : ZMod p) :
    carryCorrectionInt p a₀ a₁ b₀ b₁ =
      carryInt p a₀ b₀ b₁ - carryInt p a₀ a₁ b₁ := by
  have hn : carryCorrectionNumerator p a₀ a₁ b₀ b₁ =
      (p : ℤ) * (carryInt p a₀ b₀ b₁ - carryInt p a₀ a₁ b₁) := by
    rw [mul_sub, modulus_mul_carryInt, modulus_mul_carryInt]
    unfold carryCorrectionNumerator carryNumerator
    ring
  rw [carryCorrectionInt, hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]

/-- Exact divisibility: the numerator is p times the specified integer cochain. -/
theorem modulus_mul_carryCorrectionInt (p : ℕ) [NeZero p] (a₀ a₁ b₀ b₁ : ZMod p) :
    (p : ℤ) * carryCorrectionInt p a₀ a₁ b₀ b₁ = carryCorrectionNumerator p a₀ a₁ b₀ b₁ := by
  rw [carryCorrectionInt_eq, mul_sub, modulus_mul_carryInt, modulus_mul_carryInt]
  unfold carryNumerator carryCorrectionNumerator
  ring

/-- The actual integer boundary of the correction is the carry difference. -/
theorem carryCorrectionInt_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    carryCorrectionInt p a₁ a₂ b₁ b₂ - carryCorrectionInt p a₀ a₂ b₀ b₂ +
      carryCorrectionInt p a₀ a₁ b₀ b₁ =
        carryInt p b₀ b₁ b₂ - carryInt p a₀ a₁ a₂ := by
  have hh : (p : ℤ) *
      (carryCorrectionInt p a₁ a₂ b₁ b₂ - carryCorrectionInt p a₀ a₂ b₀ b₂ +
        carryCorrectionInt p a₀ a₁ b₀ b₁ -
        (carryInt p b₀ b₁ b₂ - carryInt p a₀ a₁ a₂)) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_carryCorrectionInt, modulus_mul_carryInt,
      carryCorrectionNumerator, carryNumerator]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

/-- The explicit finite-field primitive for a change of labels. -/
def carryCorrection (p : ℕ) (a₀ a₁ b₀ b₁ : ZMod p) : ZMod p :=
  carryCorrectionInt p a₀ a₁ b₀ b₁

theorem carryCorrection_eq (p : ℕ) [NeZero p] (a₀ a₁ b₀ b₁ : ZMod p) :
    carryCorrection p a₀ a₁ b₀ b₁ = carry p a₀ b₀ b₁ - carry p a₀ a₁ b₁ := by
  simp only [carryCorrection, carryCorrectionInt_eq, Int.cast_sub, carry]

theorem carryCorrection_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    carryCorrection p a₁ a₂ b₁ b₂ - carryCorrection p a₀ a₂ b₀ b₂ +
      carryCorrection p a₀ a₁ b₀ b₁ = carry p b₀ b₁ b₂ - carry p a₀ a₁ a₂ := by
  have h := congrArg (fun n : ℤ => (n : ZMod p))
    (carryCorrectionInt_coboundary p a₀ a₁ a₂ b₀ b₁ b₂)
  simpa only [Int.cast_sub, Int.cast_add, carryCorrection, carry] using h

@[simp]
theorem carryCorrection_translate (p : ℕ) (a₀ a₁ b₀ b₁ t : ZMod p) :
    carryCorrection p (a₀+t) (a₁+t) (b₀+t) (b₁+t) = carryCorrection p a₀ a₁ b₀ b₁ := by
  simp only [carryCorrection, carryCorrectionInt, carryCorrectionNumerator, add_sub_add_right_eq_sub]

/-- Label correction by a constant on each vertex orbit, evaluated on actual faces. -/
def carryShiftCochain (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    OrderedJoinCochain (ZMod p) (ZMod p) N 2 :=
  ⟨fun σ => carry p (σ.colors 0+h (σ.positions 0))
    (σ.colors 1+h (σ.positions 1)) (σ.colors 2+h (σ.positions 2)), by
      intro σ t
      change carry p ((σ.colors 0+t)+h (σ.positions 0))
        ((σ.colors 1+t)+h (σ.positions 1)) ((σ.colors 2+t)+h (σ.positions 2)) = _
      simp only [add_right_comm _ t, carry_translate]⟩

/-- The primitive is invariant because the old and new labels translate together. -/
def carryShiftPrimitive (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    OrderedJoinCochain (ZMod p) (ZMod p) N 1 :=
  ⟨fun σ => carryCorrection p (σ.colors 0) (σ.colors 1)
      (σ.colors 0+h (σ.positions 0)) (σ.colors 1+h (σ.positions 1)), by
      intro σ t
      change carryCorrection p (σ.colors 0+t) (σ.colors 1+t)
        ((σ.colors 0+t)+h (σ.positions 0)) ((σ.colors 1+t)+h (σ.positions 1)) = _
      simp only [add_right_comm _ t, carryCorrection_translate]⟩

/-- Vertex correction is an actual coboundary in the ordered orbit cochain complex. -/
theorem carryShift_sub_eq_coboundary (p N : ℕ) [Fact p.Prime]
    (h : Fin (N+1) → ZMod p) :
    carryShiftCochain p N h - carryShiftCochain p N 0 =
      joinCoboundary (ZMod p) (ZMod p) N 1 (carryShiftPrimitive p N h) := by
  apply Subtype.ext
  funext σ
  change carry p (σ.colors 0+h (σ.positions 0))
      (σ.colors 1+h (σ.positions 1)) (σ.colors 2+h (σ.positions 2)) -
      carry p (σ.colors 0+0) (σ.colors 1+0) (σ.colors 2+0) = _
  simp only [add_zero]
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ, carryShiftPrimitive, OrderedJoinFace.delete]
  have hh := carryCorrection_coboundary p (σ.colors 0) (σ.colors 1) (σ.colors 2)
    (σ.colors 0+h (σ.positions 0)) (σ.colors 1+h (σ.positions 1)) (σ.colors 2+h (σ.positions 2))
  linear_combination -hh

section EquivariantLabels
variable (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]
    (χ : H →+ ZMod p)

/-- A choice of character labels on vertices, equivariant through χ. -/
def EquivariantVertexLabel :=
  {a : Fin (N+1) → H → ZMod p // ∀ i x t, a i (x+t) = a i x + χ t}

/-- The actual least-lift carry cochain associated to equivariant vertex labels. -/
def vertexCarryCochain (a : EquivariantVertexLabel p N H χ) :
    OrderedJoinCochain (ZMod p) H N 2 :=
  ⟨fun σ => carry p (a.val (σ.positions 0) (σ.colors 0))
    (a.val (σ.positions 1) (σ.colors 1)) (a.val (σ.positions 2) (σ.colors 2)), by
      intro σ t
      change carry p (a.val (σ.positions 0) (σ.colors 0+t))
        (a.val (σ.positions 1) (σ.colors 1+t)) (a.val (σ.positions 2) (σ.colors 2+t)) = _
      simp only [a.property, carry_translate]⟩

/-- The integral label-change correction, reduced modulo p, on actual edges. -/
def vertexCarryPrimitive (a b : EquivariantVertexLabel p N H χ) :
    OrderedJoinCochain (ZMod p) H N 1 :=
  ⟨fun σ => carryCorrection p
      (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
      (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1)), by
      intro σ t
      change carryCorrection p
        (a.val (σ.positions 0) (σ.colors 0+t)) (a.val (σ.positions 1) (σ.colors 1+t))
        (b.val (σ.positions 0) (σ.colors 0+t)) (b.val (σ.positions 1) (σ.colors 1+t)) = _
      simp only [a.property, b.property, carryCorrection_translate]⟩

/-- Two equivariant choices of labels through the same character yield
carry cochains differing by this explicit genuine coboundary. -/
theorem vertexCarry_sub_eq_coboundary (a b : EquivariantVertexLabel p N H χ) :
    vertexCarryCochain p N H χ b - vertexCarryCochain p N H χ a =
      joinCoboundary (ZMod p) H N 1 (vertexCarryPrimitive p N H χ a b) := by
  apply Subtype.ext
  funext σ
  change carry p (b.val (σ.positions 0) (σ.colors 0))
      (b.val (σ.positions 1) (σ.colors 1)) (b.val (σ.positions 2) (σ.colors 2)) -
    carry p (a.val (σ.positions 0) (σ.colors 0))
      (a.val (σ.positions 1) (σ.colors 1)) (a.val (σ.positions 2) (σ.colors 2)) = _
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ, vertexCarryPrimitive, OrderedJoinFace.delete]
  have hh := carryCorrection_coboundary p
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2))
    (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1))
    (b.val (σ.positions 2) (σ.colors 2))
  linear_combination -hh

end EquivariantLabels
end AsymptoticSierksma
end
end PortCarryNaturality

/-! ### CarryLinearity -/
section PortCarryLinearity
/-! Explicit integral edge corrections prove additivity and scalar linearity
of character carry classes in the actual ordered cochain complex. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The error between the least lift of a sum and the sum of the least lifts. -/
def liftAddCorrectionNumerator (p : ℕ) (a b : ZMod p) : ℤ :=
  ((a+b).val : ℤ) - (a.val : ℤ) - (b.val : ℤ)

def liftAddCorrectionInt (p : ℕ) (a b : ZMod p) : ℤ :=
  liftAddCorrectionNumerator p a b / (p : ℤ)

theorem modulus_mul_liftAddCorrectionInt (p : ℕ) [NeZero p] (a b : ZMod p) :
    (p : ℤ) * liftAddCorrectionInt p a b = liftAddCorrectionNumerator p a b := by
  have hd : (p : ℤ) ∣ liftAddCorrectionNumerator p a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [liftAddCorrectionNumerator, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel hd)

def liftScaleCorrectionNumerator (p : ℕ) (c a : ZMod p) : ℤ :=
  ((c*a).val : ℤ) - (c.val : ℤ) * (a.val : ℤ)

def liftScaleCorrectionInt (p : ℕ) (c a : ZMod p) : ℤ :=
  liftScaleCorrectionNumerator p c a / (p : ℤ)

theorem modulus_mul_liftScaleCorrectionInt (p : ℕ) [NeZero p] (c a : ZMod p) :
    (p : ℤ) * liftScaleCorrectionInt p c a = liftScaleCorrectionNumerator p c a := by
  have hd : (p : ℤ) ∣ liftScaleCorrectionNumerator p c a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [liftScaleCorrectionNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel hd)

/-- Integral additivity error is the boundary of the explicit edge correction. -/
theorem carryInt_add_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    liftAddCorrectionInt p (a₁-a₂) (b₁-b₂) -
      liftAddCorrectionInt p (a₀-a₂) (b₀-b₂) +
      liftAddCorrectionInt p (a₀-a₁) (b₀-b₁) =
    carryInt p (a₀+b₀) (a₁+b₁) (a₂+b₂) -
      carryInt p a₀ a₁ a₂ - carryInt p b₀ b₁ b₂ := by
  have hh : (p : ℤ) *
      (liftAddCorrectionInt p (a₁-a₂) (b₁-b₂) -
        liftAddCorrectionInt p (a₀-a₂) (b₀-b₂) +
        liftAddCorrectionInt p (a₀-a₁) (b₀-b₁) -
        (carryInt p (a₀+b₀) (a₁+b₁) (a₂+b₂) -
          carryInt p a₀ a₁ a₂ - carryInt p b₀ b₁ b₂)) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_liftAddCorrectionInt, modulus_mul_carryInt,
      liftAddCorrectionNumerator, carryNumerator, add_sub_add_comm]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

/-- Integral scalar error is the boundary of the explicit edge correction. -/
theorem carryInt_scale_coboundary (p : ℕ) [NeZero p]
    (c a₀ a₁ a₂ : ZMod p) :
    liftScaleCorrectionInt p c (a₁-a₂) - liftScaleCorrectionInt p c (a₀-a₂) +
      liftScaleCorrectionInt p c (a₀-a₁) =
    carryInt p (c*a₀) (c*a₁) (c*a₂) - (c.val : ℤ) * carryInt p a₀ a₁ a₂ := by
  have hh : (p : ℤ) *
      (liftScaleCorrectionInt p c (a₁-a₂) - liftScaleCorrectionInt p c (a₀-a₂) +
        liftScaleCorrectionInt p c (a₀-a₁) -
        (carryInt p (c*a₀) (c*a₁) (c*a₂) - (c.val : ℤ) * carryInt p a₀ a₁ a₂)) = 0 := by
    simp only [mul_sub, mul_add, modulus_mul_liftScaleCorrectionInt, mul_left_comm (p:ℤ) (c.val:ℤ),
      modulus_mul_carryInt, liftScaleCorrectionNumerator, carryNumerator]
    simp only [← mul_sub]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne p))

def liftAddCorrection (p : ℕ) (a b : ZMod p) : ZMod p := liftAddCorrectionInt p a b

def liftScaleCorrection (p : ℕ) (c a : ZMod p) : ZMod p := liftScaleCorrectionInt p c a

theorem carry_add_coboundary (p : ℕ) [NeZero p]
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p) :
    liftAddCorrection p (a₁-a₂) (b₁-b₂) - liftAddCorrection p (a₀-a₂) (b₀-b₂) +
      liftAddCorrection p (a₀-a₁) (b₀-b₁) =
    carry p (a₀+b₀) (a₁+b₁) (a₂+b₂) - carry p a₀ a₁ a₂ - carry p b₀ b₁ b₂ := by
  have hh := congrArg (fun n : ℤ => (n : ZMod p)) (carryInt_add_coboundary p a₀ a₁ a₂ b₀ b₁ b₂)
  simpa only [Int.cast_sub, Int.cast_add, liftAddCorrection, carry] using hh

theorem carry_scale_coboundary (p : ℕ) [NeZero p] (c a₀ a₁ a₂ : ZMod p) :
    liftScaleCorrection p c (a₁-a₂) - liftScaleCorrection p c (a₀-a₂) +
      liftScaleCorrection p c (a₀-a₁) =
    carry p (c*a₀) (c*a₁) (c*a₂) - c * carry p a₀ a₁ a₂ := by
  have hh := congrArg (fun n : ℤ => (n : ZMod p)) (carryInt_scale_coboundary p c a₀ a₁ a₂)
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    liftScaleCorrection, carry] using hh

section LabelLinearity
variable (p N : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H]

/-- Sum of two actual equivariant label choices. -/
def addVertexLabel (χ ψ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (b : EquivariantVertexLabel p N H ψ) :
    EquivariantVertexLabel p N H (χ+ψ) :=
  ⟨fun i x => a.val i x+b.val i x, by
    intro i x t
    simp only [a.property,b.property,AddMonoidHom.add_apply]
    ring⟩

/-- Scalar multiplication of an actual equivariant label choice. -/
def scaleVertexLabel (χ : H →+ ZMod p) (c : ZMod p)
    (a : EquivariantVertexLabel p N H χ) : EquivariantVertexLabel p N H (c • χ) :=
  ⟨fun i x => c*a.val i x, by
    intro i x t
    simp only [a.property, mul_add, AddMonoidHom.smul_apply, smul_eq_mul]⟩

/-- The primitive of character additivity is defined by integer least lifts. -/
def vertexCarryAddPrimitive (χ ψ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (b : EquivariantVertexLabel p N H ψ) :
    OrderedJoinCochain (ZMod p) H N 1 :=
  ⟨fun σ => liftAddCorrection p
      (a.val (σ.positions 0) (σ.colors 0)-a.val (σ.positions 1) (σ.colors 1))
      (b.val (σ.positions 0) (σ.colors 0)-b.val (σ.positions 1) (σ.colors 1)), by
      intro σ t
      change liftAddCorrection p
        (a.val (σ.positions 0) (σ.colors 0+t)-a.val (σ.positions 1) (σ.colors 1+t))
        (b.val (σ.positions 0) (σ.colors 0+t)-b.val (σ.positions 1) (σ.colors 1+t)) = _
      simp only [a.property,b.property,add_sub_add_right_eq_sub]⟩

/-- Additivity of character carry cocycles, as an explicit actual coboundary. -/
theorem vertexCarry_add_sub_eq_coboundary (χ ψ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (b : EquivariantVertexLabel p N H ψ) :
    vertexCarryCochain p N H (χ+ψ) (addVertexLabel p N H χ ψ a b) -
      (vertexCarryCochain p N H χ a + vertexCarryCochain p N H ψ b) =
    joinCoboundary (ZMod p) H N 1 (vertexCarryAddPrimitive p N H χ ψ a b) := by
  apply Subtype.ext
  funext σ
  change carry p
      (a.val (σ.positions 0) (σ.colors 0)+b.val (σ.positions 0) (σ.colors 0))
      (a.val (σ.positions 1) (σ.colors 1)+b.val (σ.positions 1) (σ.colors 1))
      (a.val (σ.positions 2) (σ.colors 2)+b.val (σ.positions 2) (σ.colors 2)) -
    (carry p (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
      (a.val (σ.positions 2) (σ.colors 2)) +
    carry p (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1))
      (b.val (σ.positions 2) (σ.colors 2))) = _
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ,vertexCarryAddPrimitive,OrderedJoinFace.delete]
  have hh := carry_add_coboundary p
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2))
    (b.val (σ.positions 0) (σ.colors 0)) (b.val (σ.positions 1) (σ.colors 1))
    (b.val (σ.positions 2) (σ.colors 2))
  linear_combination -hh

/-- The primitive of scalar linearity is defined by integer least lifts. -/
def vertexCarryScalePrimitive (χ : H →+ ZMod p) (c : ZMod p)
    (a : EquivariantVertexLabel p N H χ) : OrderedJoinCochain (ZMod p) H N 1 :=
  ⟨fun σ => liftScaleCorrection p c
      (a.val (σ.positions 0) (σ.colors 0)-a.val (σ.positions 1) (σ.colors 1)), by
      intro σ t
      change liftScaleCorrection p c
        (a.val (σ.positions 0) (σ.colors 0+t)-a.val (σ.positions 1) (σ.colors 1+t)) = _
      simp only [a.property,add_sub_add_right_eq_sub]⟩

/-- Scalar linearity of character carry cocycles, with the actual field scalar. -/
theorem vertexCarry_scale_sub_eq_coboundary (χ : H →+ ZMod p) (c : ZMod p)
    (a : EquivariantVertexLabel p N H χ) :
    vertexCarryCochain p N H (c • χ) (scaleVertexLabel p N H χ c a) -
      c • vertexCarryCochain p N H χ a =
    joinCoboundary (ZMod p) H N 1 (vertexCarryScalePrimitive p N H χ c a) := by
  apply Subtype.ext
  funext σ
  change carry p (c*a.val (σ.positions 0) (σ.colors 0))
      (c*a.val (σ.positions 1) (σ.colors 1)) (c*a.val (σ.positions 2) (σ.colors 2)) -
    c * carry p (a.val (σ.positions 0) (σ.colors 0))
      (a.val (σ.positions 1) (σ.colors 1)) (a.val (σ.positions 2) (σ.colors 2)) = _
  rw [joinCoboundary_apply]
  simp [Fin.sum_univ_succ,vertexCarryScalePrimitive,OrderedJoinFace.delete]
  have hh := carry_scale_coboundary p c
    (a.val (σ.positions 0) (σ.colors 0)) (a.val (σ.positions 1) (σ.colors 1))
    (a.val (σ.positions 2) (σ.colors 2))
  linear_combination -hh

end LabelLinearity
end AsymptoticSierksma
end
end PortCarryLinearity

/-! ### OrderedJoinComplex -/
section PortOrderedJoinComplex
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

lemma succAbove_delete_comm {q : ℕ} (i : Fin (q+2)) (j : Fin (q+3))
    (h : j.val ≤ i.val) (k : Fin (q+1)) :
    j.succAbove (i.succAbove k) =
      i.succ.succAbove ((j.castLT (lt_of_le_of_lt h i.isLt)).succAbove k) := by
  apply Fin.ext
  simp only [Fin.succAbove]
  split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLT, Fin.lt_def, not_true_eq_false]
    <;> omega

/-- Deleting two vertices in the two possible orders gives the same
increasingly ordered face. -/
theorem OrderedJoinFace.delete_delete {N q : ℕ} {H : Type*}
    (σ : OrderedJoinFace N (q+2) H) (i : Fin (q+2)) (j : Fin (q+3))
    (h : j.val ≤ i.val) :
    (σ.delete j).delete i =
      (σ.delete i.succ).delete (j.castLT (lt_of_le_of_lt h i.isLt)) := by
  apply OrderedJoinFace.ext
  · apply DFunLike.ext
    intro k
    exact congrArg σ.positions (succAbove_delete_comm i j h k)
  · funext k
    exact congrArg σ.colors (succAbove_delete_comm i j h k)

/-- The genuine alternating deletion differential squares to zero. -/
theorem joinCoboundaryRaw_squared {F H : Type*} [Field F] [AddCommGroup H]
    {N q : ℕ} (u : OrderedJoinFace N q H → F) (σ : OrderedJoinFace N (q+2) H) :
    joinCoboundaryRaw F H (joinCoboundaryRaw F H u) σ = 0 := by
  classical
  simp only [joinCoboundaryRaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_product']
  let P := Fin (q+2) × Fin (q+3)
  let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congrArg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congrArg Fin.castSucc (congrArg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    dsimp
    have hij' : j.val ≤ i.val := (Finset.mem_filter.mp hij).2
    rw [OrderedJoinFace.delete_delete σ i j hij']
    simp only [φ, Fin.val_castLT, Fin.val_succ, pow_succ]
    ring

/-- The orbit-cell cochain differential is an actual cochain complex. -/
theorem joinCoboundary_squared (F H : Type*) [Field F] [AddCommGroup H] (N q : ℕ) :
    (joinCoboundary F H N (q+1)).comp (joinCoboundary F H N q) = 0 := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext σ
  exact joinCoboundaryRaw_squared u σ

end AsymptoticSierksma
end
end PortOrderedJoinComplex
