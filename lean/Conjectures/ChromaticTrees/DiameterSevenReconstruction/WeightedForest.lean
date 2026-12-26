import Mathlib.Algebra.CharZero.Infinite
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.Matching

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateRows
/-!
# Rows at the second pruning

A centre has one zero root per surviving child and one reciprocal
root per terminal neighbour. A child has no zero root. The sum of all
the rows consists of the complete terminal list and the prescribed
number of zeros.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def centralRow (s : Side) : Row :=
  Multiset.replicate (children s).card 0 + direct s

def rows (s : Side) : Multiset Row :=
  centralRow s ::ₘ (children s).map row

lemma centre_card (s : Side) : (centralRow s).card = (active s).card := by
  have h := congrArg Multiset.card (split_active s)
  rw [Multiset.card_add] at h
  rw [centralRow,Multiset.card_add,Multiset.card_replicate,direct,Multiset.card_map,add_comm,h]

lemma direct_pos (s : Side) {p : ℕ} (hp : p ∈ direct s) : 0 < p := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨ha,hr⟩ := Multiset.mem_filter.mp hb
  have h := Multiset.card_pos.mpr (Multiset.mem_filter.mp ha).2
  rwa [←total_size,hr,Multiset.card_zero,add_zero] at h

lemma rows_pos {s : Side} (hs : Alive s) : ∀ c ∈ rows s, 0 < c.card := by
  intro c hc
  rw [rows,Multiset.mem_cons] at hc
  rcases hc with rfl|hc
  · rw [centre_card]; exact centre_positive hs
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2

lemma all_rows_pos {s t : Side} (hs : Alive s) (ht : Alive t) :
    ∀ c ∈ rows s + rows t, 0 < c.card :=
  fun c hc => (Multiset.mem_add.mp hc).elim (rows_pos hs c) (rows_pos ht c)

lemma tip_rows (s : Side) : ((children s).map row).sum = tips s := by
  rw [tips_eq,childData,Multiset.map_map]
  rfl

lemma row_sum_eq (s : Side) :
    (rows s).sum = Multiset.replicate (children s).card 0 + terminals s := by
  rw [rows,Multiset.sum_cons,tip_rows,centralRow,terminals,add_assoc]

lemma combined_rows (s t : Side) :
    (rows s + rows t).sum =
      Multiset.replicate (allChildren s t).card 0 + (terminals s + terminals t) := by
  rw [Multiset.sum_add,row_sum_eq,row_sum_eq,allChildren,childData,childData,
    Multiset.card_add,Multiset.card_map,Multiset.card_map,Multiset.replicate_add]
  ac_rfl

theorem equal_row_sum {s t u w : Side} (h : Match s t u w) :
    (rows s + rows t).sum = (rows u + rows w).sum := by
  rw [combined_rows,combined_rows,h.count,h.tips]

end D7.State
end

-- Original module D7.StateBinary
/-!
# Two-state specialization on the two pruned layers

At g = 0 the first two states close under transfer. We keep the
terminal factors explicit both for children and for centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z : K)

def terminalProd (x z : K) (c : Row) : K := (c.map fun j => 1+x*z^j).prod

def limbTerm (w : K) (b : Limb) : K :=
  terminalProd x z (row b) + w * y^(row b).card * z^Trunk.label b * terminalProd v z (row b)

def halfTerm (w : K) (s : Side) : K :=
  terminalProd w z (direct s) * ((children s).map (limbTerm x v y z w)).prod

lemma binary_tip (a : Star) :
    message x v y z 0 1 a 0 = (if a=0 then 1 else 1 + x*z^a.card) ∧
    message x v y z 0 1 a 1 = (if a=0 then z else y * (1+v*z^a.card)) := by
  let w : Vector3 K := fun i => (a.map fun _ => tip z i).prod
  have he : message x v y z 0 1 a = if a.card=0 then tip z else transfer x v y 0 w := rfl
  rw [he]
  by_cases ha : a=0
  · subst a
    simp [tip]
  simp [ha,transfer,w,tip,Multiset.map_const']
  ring

def lower (b : Limb) (i : Fin 3) : K := (b.map fun a : Trunk.Star => message x v y z 0 1 a i).prod
def upper (s : Side) (i : Fin 3) : K := (s.map fun b : Limb => message x v y z 0 2 b i).prod

lemma low_side (b : Limb) :
    lower x v y z b 0 = terminalProd x z (row b) ∧
    lower x v y z b 1 =
      y^(row b).card * z^Trunk.label b * terminalProd v z (row b) := by
  induction b using Multiset.induction_on with
  | empty => simp [lower,terminalProd,row,Trunk.label]
  | cons a b ih =>
    have e (i : Fin 3) : lower x v y z (a ::ₘ b) i =
        message x v y z 0 1 a i * lower x v y z b i := by
      simp [lower]
    rw [e,e,(binary_tip x v y z a).1,(binary_tip x v y z a).2,ih.1,ih.2]
    by_cases ha : a=0
    · subst a
      simp [row,Trunk.label,pow_succ]
      ring
    simp [row,Trunk.label,ha,Ne.symm ha,terminalProd,pow_succ]
    ring

lemma binary_limb {b : Limb} (hb : b ≠ 0) :
    message x v y z 0 2 b 0 = limbTerm x v y z x b ∧
    message x v y z 0 2 b 1 = y * limbTerm x v y z v b := by
  have he : message x v y z 0 2 b =
      if b.card=0 then tip z else transfer x v y 0 (lower x v y z b) := rfl
  rw [he,ite_eq_right (mt Multiset.card_eq_zero.mp hb)]
  simp [transfer,(low_side x v y z b).1,(low_side x v y z b).2,limbTerm]
  constructor <;> ring

lemma halfTerm_zero (w : K) (s : Side) :
    halfTerm x v y z w (0 ::ₘ s) = halfTerm x v y z w s := by
  simp [halfTerm,direct,active,children,nil_row]

lemma halfTerm_branch (w : K) (s : Side) {b : Limb} (hb : b ≠ 0) :
    halfTerm x v y z w (b ::ₘ s) = limbTerm x v y z w b * halfTerm x v y z w s := by
  by_cases hr : row b=0
  · simp [halfTerm,direct,active,children,hb,hr,limbTerm,terminalProd,mul_assoc]
  simp [halfTerm,direct,active,children,hb,hr,mul_left_comm]

lemma binary_half (s : Side) :
    upper x v y z s 0 = halfTerm x v y z x s ∧
    upper x v y z s 1 =
      y^(active s).card * z^Trunk.leaves s * halfTerm x v y z v s := by
  induction s using Multiset.induction_on with
  | empty => simp [upper,halfTerm,terminalProd,direct,active,Trunk.leaves,children]
  | cons b s ih =>
    have e (i : Fin 3) : upper x v y z (b ::ₘ s) i =
        message x v y z 0 2 b i * upper x v y z s i := by
      simp [upper]
    rw [e,e,ih.1,ih.2]
    by_cases h : b=0
    · subst b
      have h0 : message x v y z 0 2 (0 : Limb) = tip z := rfl
      simp [h0,tip,halfTerm_zero,active,Trunk.leaves,pow_succ]
      ring
    rw [(binary_limb x v y z h).1,(binary_limb x v y z h).2,
      halfTerm_branch x v y z x s h,halfTerm_branch x v y z v s h]
    simp [active,Trunk.leaves,h,Ne.symm h,pow_succ]
    ring

def twoJoin (x v y a b c d : K) : K :=
  y * (a * (c+x*d) + x*b * (c+v*d))

theorem binary_core (s t : Side) :
    scaledCore (n:=2) x v y z 0 s t = twoJoin x v y
      (halfTerm x v y z x s) (y^(active s).card * z^Trunk.leaves s * halfTerm x v y z v s)
      (halfTerm x v y z x t) (y^(active t).card * z^Trunk.leaves t * halfTerm x v y z v t) := by
  change joined x v y 0 (upper x v y z s) (upper x v y z t) = _
  simp [joined,Fin.sum_univ_three,vertex,transfer,twoJoin,
    (binary_half x v y z s).1,(binary_half x v y z s).2,
    (binary_half x v y z t).1,(binary_half x v y z t).2]
  ring

end D7.State
end

-- Original module D7.StateTerminal
/-!
# One factor of the deformation parameter for each terminal

At x = aT-1, v = bT-1, z = 1+T and y = r(1+T), the terminal
factor for a label j is exactly T times a polynomial whose constant
term is a-j or b-j. No power series or asymptotics are needed.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def pulse (a : ℚ) : ℚ[X] := C a * X - 1
def stretch (r : ℚ) : ℚ[X] := C r * (1+X)

def shortened (a : ℚ) : ℕ → ℚ[X]
  | 0 => C a
  | j+1 => shortened a j * (1+X) - 1

lemma shorten (a : ℚ) (j : ℕ) :
    1 + pulse a * (1+X)^j = X * shortened a j := by
  induction j with
  | zero => simp [shortened,pulse]
  | succ j ih =>
    rw [pow_succ,shortened]
    linear_combination (1+X)*ih

lemma shortened_zero (a : ℚ) (j : ℕ) : eval 0 (shortened a j) = a - j := by
  induction j with
  | zero => simp [shortened]
  | succ j ih =>
    simp [shortened,eval_mul,ih]
    ring

def shrunk (a : ℚ) (c : Row) := (c.map (shortened a)).prod
def residue (a : ℚ) (c : Row) := (c.map fun i : ℕ => a - (i:ℚ)).prod

lemma shrink (a : ℚ) (c : Row) :
    terminalProd (pulse a) (1+X) c = X^c.card * shrunk a c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,shrunk]
  | cons j c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,shorten,ih,
      Multiset.card_cons,pow_succ,shrunk,shrunk,Multiset.map_cons,Multiset.prod_cons]
    ring

lemma shrunk_zero (a : ℚ) (c : Row) : eval 0 (shrunk a c) = residue a c := by
  simp [shrunk,residue,eval_multiset_prod,Multiset.map_map,shortened_zero]

def reducedLimb (a b r w : ℚ) (l : Limb) : ℚ[X] :=
  shrunk a (row l) + pulse w * stretch r ^ (row l).card *
    (1+X)^Trunk.label l * shrunk b (row l)

def reducedHalf (a b r w : ℚ) (s : Side) : ℚ[X] :=
  shrunk w (direct s) * ((children s).map (reducedLimb a b r w)).prod

def leadRow (a b r : ℚ) (c : Row) : ℚ := residue a c - r^c.card * residue b c

lemma limb_shrink (a b r w : ℚ) (l : Limb) :
    limbTerm (pulse a) (pulse b) (stretch r) (1+X) (pulse w) l =
      X^(row l).card * reducedLimb a b r w l := by
  rw [limbTerm,shrink,shrink,reducedLimb]
  ring

lemma reducedLimb_zero (a b r w : ℚ) (l : Limb) :
    eval 0 (reducedLimb a b r w l) = leadRow a b r (row l) := by
  simp [reducedLimb,pulse,stretch,eval_mul,eval_pow,shrunk_zero,leadRow]
  ring

lemma row_sizes (s : Side) :
    ((children s).map fun l => (row l).card).sum = (tips s).card := by
  rw [←tip_rows]
  generalize children s = c
  induction c using Multiset.induction_on with
  | empty => simp
  | cons l c ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,
      Multiset.sum_cons,Multiset.card_add]

lemma half_shrink (a b r w : ℚ) (s : Side) :
    halfTerm (pulse a) (pulse b) (stretch r) (1+X) (pulse w) s =
      X^(terminals s).card * reducedHalf a b r w s := by
  rw [halfTerm,shrink,reducedHalf]
  have h := funext (limb_shrink a b r w)
  rw [h,Multiset.prod_map_mul,product_powers,row_sizes,terminals,Multiset.card_add,pow_add]
  ring

lemma reducedHalf_zero (a b r w : ℚ) (s : Side) :
    eval 0 (reducedHalf a b r w s) =
      residue w (direct s) * ((children s).map fun l => leadRow a b r (row l)).prod := by
  simp [reducedHalf,eval_mul,shrunk_zero,eval_multiset_prod,Multiset.map_map,reducedLimb_zero]

end D7.State
end

-- Original module D7.StateRowLeading
/-!
# The product of row differences from the cut table

The number of terminal factors is known before the specialization.
After they are cancelled, setting T = 0 separates all vertices of
the twice-pruned core, including the two centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def padValue (a : ℚ) (i : ℕ) := if i=0 then 1 else a - i
def paddedResidue (a : ℚ) (c : Row) := (c.map (padValue a)).prod
def rowValue (a b r : ℚ) (c : Row) := paddedResidue a c - r^c.card * paddedResidue b c
def rowProduct (a b r : ℚ) (l : Multiset Row) := (l.map (rowValue a b r)).prod

lemma no_zero_pad (a : ℚ) {c : Row} (h : ∀ j ∈ c, 0 < j) :
    paddedResidue a c = residue a c := by
  exact congrArg Multiset.prod (Multiset.map_congr rfl
    (fun j hj => ite_eq_right (h j hj).ne'))

lemma direct_residue (a : ℚ) (s : Side) :
    paddedResidue a (centralRow s) = residue a (direct s) := by
  have e := no_zero_pad a (c:=direct s) (fun _ => direct_pos s)
  rw [centralRow,paddedResidue,Multiset.map_add,Multiset.prod_add,←paddedResidue,
      ←paddedResidue,e]
  simp [paddedResidue,padValue]

lemma rowProduct_side (a b r : ℚ) (s : Side) :
    rowProduct a b r (rows s) =
      eval 0 (reducedHalf a b r a s) -
        r^(active s).card * eval 0 (reducedHalf a b r b s) := by
  have e (l : Limb) : rowValue a b r (row l) = leadRow a b r (row l) := by
    rw [rowValue,leadRow,no_zero_pad a (row_pos l),no_zero_pad b (row_pos l)]
  rw [rowProduct,rows,Multiset.map_cons,Multiset.prod_cons,Multiset.map_map]
  simp only [Function.comp_def,e,reducedHalf_zero]
  rw [rowValue,direct_residue,direct_residue,centre_card]
  ring

def reducedTree (a b r : ℚ) (s t : Side) : ℚ[X] :=
  twoJoin (pulse a) (pulse b) (stretch r)
    (reducedHalf a b r a s)
    (stretch r ^ (active s).card * (1+X)^Trunk.leaves s * reducedHalf a b r b s)
    (reducedHalf a b r a t)
    (stretch r ^ (active t).card * (1+X)^Trunk.leaves t * reducedHalf a b r b t)

lemma tree_reduce (a b r : ℚ) (s t : Side) :
    scaledCore (n:=2) (pulse a) (pulse b) (stretch r) (1+X) 0 s t =
    X^(terminals s + terminals t).card * reducedTree a b r s t := by
  rw [binary_core,half_shrink,half_shrink,half_shrink,half_shrink,
    Multiset.card_add,pow_add,reducedTree,twoJoin,twoJoin]
  ring

lemma tree_zero (a b r : ℚ) (s t : Side) :
    eval 0 (reducedTree a b r s t) = r * rowProduct a b r (rows s + rows t) := by
  have h (u v : Multiset Row) :
      rowProduct a b r (u+v) = rowProduct a b r u * rowProduct a b r v := by
    simp [rowProduct]
  rw [h,rowProduct_side,rowProduct_side]
  simp only [reducedTree,twoJoin,eval_mul,eval_pow,pulse,stretch,eval_add,eval_sub,
    eval_X,eval_C,eval_one,mul_zero,add_zero,one_pow]
  ring

theorem rowProduct_eq {s t u w : Side} (m : Match s t u w)
    (a b r : ℚ) (hr : r ≠ 0) (ha : r*b = a) :
    rowProduct a b r (rows s + rows t) = rowProduct a b r (rows u + rows w) := by
  have he : stretch r * (1 + pulse b) + 0 = (1+X) * (1 + pulse a + 0) := by
    rw [←ha,pulse,pulse,stretch,map_mul]
    ring
  have h := m.core (pulse a) (pulse b) (stretch r) (1+X) 0 he
  rw [tree_reduce,tree_reduce,m.tips] at h
  have e := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h)
  rw [tree_zero,tree_zero] at e
  exact mul_left_cancel₀ hr e

end D7.State
end

-- Original module D7.StateMonic
/-!
# The monic row invariant of a diameter-seven tree

Use nonzero rational points a = (ZT)⁻¹ and b = T⁻¹. Clearing the
known scalar at every row gives the two-variable difference product.
Infinite-set polynomial identity then allows prime-factor matching.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def atPair (z t : ℚ) : Bi →+* ℚ := eval₂RingHom (evalRingHom z) t

lemma delta_at (z t : ℚ) (p : Uni) :
    atPair z t (delta p) = eval (z*t) p - eval t p := by
  have h : (evalRingHom z).comp C = RingHom.id ℚ := by
    ext a
    exact eval_C
  rw [delta,D7.HomRules.map_sub]
  change eval₂ (evalRingHom z) t _ - eval₂ (evalRingHom z) t _ = _
  rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,eval₂_map,eval₂_map,h,eval₂_id,eval₂_id]
  have e : evalRingHom z X = z := eval_X
  rw [e]

lemma pair_ext {p q : Bi} (h : ∀ z t : ℚ, z ≠ 0 → t ≠ 0 → atPair z t p = atPair z t q) :
    p = q := by
  ext i : 2
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
  intro z hz
  have he : p.map (evalRingHom z) = q.map (evalRingHom z) := by
    apply eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
    intro t ht
    change eval t _ = eval t _
    rw [eval_map,eval_map]
    exact h z t hz ht
  change evalRingHom z _ = evalRingHom z _
  rw [←coeff_map,←coeff_map,he]

lemma residue_reciprocal {a : ℚ} (ha : a ≠ 0) (c : Row) :
    paddedResidue a c =
      a^c.card * paddedResidue 0 c * eval a⁻¹ (RowRec.monicRow c) := by
  have factor (i : ℕ) :
      padValue a i = a * padValue 0 i * (a⁻¹ - RowRec.reciprocal i) := by
    by_cases hi : i=0
    · simp [padValue,RowRec.reciprocal,hi,ha]
    have hn : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    simp only [padValue,hi,ite_false,RowRec.reciprocal]
    field_simp
    ring
  induction c using Multiset.induction_on with
  | empty => simp [paddedResidue,RowRec.monicRow]
  | cons i c ih =>
    have e (w : ℚ) : paddedResidue w (i ::ₘ c) = padValue w i * paddedResidue w c := by
      simp [paddedResidue]
    have u : RowRec.monicRow (i ::ₘ c) = (X-C (RowRec.reciprocal i))*RowRec.monicRow c := by
      simp [RowRec.monicRow]
    rw [e,e,ih,Multiset.card_cons,pow_succ,u,eval_mul,eval_sub,eval_X,eval_C,factor]
    ring

lemma row_delta {z t : ℚ} (hz : z ≠ 0) (ht : t ≠ 0) (c : Row) :
    rowValue (z*t)⁻¹ t⁻¹ z⁻¹ c =
      ((z*t)⁻¹)^c.card * paddedResidue 0 c * atPair z t (delta (RowRec.N c)) := by
  rw [rowValue,residue_reciprocal (inv_ne_zero (mul_ne_zero hz ht)),
    residue_reciprocal (inv_ne_zero ht),RowRec.N,delta_ignore,delta_at,inv_inv,inv_inv,
    mul_inv_rev,mul_pow]
  ring

lemma product_delta {z t : ℚ} (hz : z ≠ 0) (ht : t ≠ 0) (l : Multiset Row) :
    rowProduct (z*t)⁻¹ t⁻¹ z⁻¹ l =
      ((z*t)⁻¹)^l.sum.card * paddedResidue 0 l.sum *
      atPair z t (differences (l.map RowRec.N)) := by
  induction l using Multiset.induction_on with
  | empty => simp [rowProduct,paddedResidue,differences]
  | cons c l ih =>
    have h (p q : Row) :
        paddedResidue 0 (p+q) = paddedResidue 0 p * paddedResidue 0 q := by
      simp [paddedResidue]
    rw [rowProduct,Multiset.map_cons,Multiset.prod_cons,←rowProduct,ih,
      row_delta hz ht,Multiset.sum_cons,Multiset.card_add,pow_add,h,
      Multiset.map_cons,differences,differences,Multiset.map_cons,Multiset.prod_cons,
      D7.HomRules.map_mul]
    ring

lemma scale_nonzero (c : Row) : paddedResidue 0 c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h
  by_cases e : i=0 <;> simp [padValue,e] at hi

theorem differences_eq {s t u w : Side} (m : Match s t u w) :
    differences ((rows s + rows t).map RowRec.N) =
      differences ((rows u + rows w).map RowRec.N) := by
  apply pair_ext
  intro z t' hz ht
  have h := rowProduct_eq m (z*t')⁻¹ t'⁻¹ z⁻¹ (inv_ne_zero hz) (by rw [mul_inv_rev,mul_comm])
  rw [product_delta hz ht,product_delta hz ht,equal_row_sum m] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hz ht)))
    (scale_nonzero _)) h

theorem monic_rows {s t u w : Side} (m : Match s t u w) :
    (rows s + rows t).map RowRec.N = (rows u + rows w).map RowRec.N :=
  rows_of_differences (all_rows_pos m.left m.right) (all_rows_pos m.left' m.right')
    (Associated.of_eq (differences_eq m))

end D7.State
end

-- Original module D7.StateBranch
/-!
# Recognizing centres with at least two children

On an unpadded row the linear coefficient divided by the constant
coefficient is minus the sum of all terminal labels. It cannot
vanish on a child. A centre has exactly as many zero roots as it
has children, so a vanishing linear coefficient identifies those
centres whose full rows are determined.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (monicRow N reciprocal)

lemma unpadded_linear {c : Row} (h : ∀ i ∈ c, 0 < i) :
    (monicRow c).coeff 0 ≠ 0 ∧
    (monicRow c).coeff 1 = -(c.sum : ℚ) * (monicRow c).coeff 0 := by
  induction c using Multiset.induction_on with
  | empty => simp [monicRow,coeff_one]
  | cons i c ih =>
    obtain ⟨ha,hb⟩ := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    have hi : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h i (Multiset.mem_cons_self _ _)).ne'
    have e : monicRow (i ::ₘ c) = (X-C (reciprocal i))*monicRow c := by simp [monicRow]
    have f : (monicRow (i ::ₘ c)).coeff 0 = -(i:ℚ)⁻¹ * (monicRow c).coeff 0 := by
      rw [e,coeff_zero_eq_eval_zero,eval_mul]
      simp [reciprocal,coeff_zero_eq_eval_zero]
    rw [f]
    refine ⟨mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hi)) ha,?_⟩
    rw [e,sub_mul,coeff_sub,coeff_X_mul _ 0,coeff_C_mul,hb,
      Multiset.sum_cons,Nat.cast_add,reciprocal]
    field_simp
    ring

lemma child_linear {s : Side} {b : Limb} (hb : b ∈ children s) :
    (N (row b)).coeff 1 ≠ 0 := by
  have hn := (Multiset.mem_filter.mp hb).2
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hn
  have hs := (row_pos b i hi).trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi)
  obtain ⟨a,b'⟩ := unpadded_linear (row_pos b)
  rw [N,coeff_sub,coeff_C,ite_eq_right one_ne_zero,sub_zero,b']
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hs.ne')) a

lemma centre_full {s : Side} (hs : Alive s) :
    N (centralRow s) = monicRow (centralRow s) := by
  have hm : (0:ℕ) ∈ centralRow s :=
    Multiset.mem_add.mpr (.inl (Multiset.count_pos.mp (by
      rw [Multiset.count_replicate_self]; exact Multiset.card_pos.mpr hs)))
  have h := RowRec.row_root hm
  rw [show reciprocal 0 = 0 by simp [reciprocal]] at h
  rw [N,coeff_zero_eq_eval_zero,h,map_zero,sub_zero]

lemma centre_linear {s : Side} (hs : Alive s) :
    (N (centralRow s)).coeff 1 = 0 ↔ 2 ≤ (children s).card := by
  have hp := Multiset.card_pos.mpr hs
  have h0 := (unpadded_linear (c:=direct s) (fun _ => direct_pos s)).1
  have h : monicRow (centralRow s) = X^(children s).card * monicRow (direct s) := by
    rw [centralRow,RowRec.monicRow_add]
    simp [monicRow,reciprocal]
  rw [centre_full hs,h,coeff_X_pow_mul']
  by_cases he : (children s).card=1
  · simp [he,h0]
  have he' : 2 ≤ (children s).card := by omega
  rw [ite_eq_right (by omega : ¬(children s).card ≤ 1)]
  exact iff_of_true rfl he'

def recoverCentre (p : Uni) : Row :=
  if p.coeff 1 = 0 then Function.invFun monicRow p else 0

def hint (s : Side) : Row :=
  if 2 ≤ (children s).card then centralRow s else 0

lemma recover_hint {s : Side} (hs : Alive s) : recoverCentre (N (centralRow s)) = hint s := by
  simp only [recoverCentre,centre_linear hs]
  rw [centre_full hs,
    Function.leftInverse_invFun RowRec.monicRow_injective,hint]

lemma hint_map {s : Side} (hs : Alive s) :
    ((rows s).map N).map recoverCentre =
      {hint s} + Multiset.replicate (children s).card 0 := by
  rw [rows,Multiset.map_cons,Multiset.map_cons,recover_hint hs,Multiset.singleton_add,
    Multiset.map_map,Multiset.map_map,←Multiset.map_const']
  apply congrArg (hint s ::ₘ ·)
  exact Multiset.map_congr rfl fun b hb => ite_eq_right (child_linear hb)

lemma hint_count {s : Side} (hs : Alive s) : max 1 ((hint s).count 0) = (children s).card := by
  have h : (direct s).count 0 = 0 :=
    Multiset.count_eq_zero.mpr fun hp => Nat.lt_irrefl 0 (direct_pos s hp)
  have hp := Multiset.card_pos.mpr hs
  by_cases hc : 2 ≤ (children s).card
  · rw [hint,ite_eq_left hc,centralRow,Multiset.count_add,Multiset.count_replicate_self,h,add_zero]
    omega
  rw [hint,ite_eq_right hc,Multiset.count_zero]
  omega

end D7.State
end

-- Original module D7.StateBranching
/-!
# Number of branches on each side and the known centre rows

Orient both trees simultaneously. Paired sides have the same number
of children. Whenever that number is at least two, their direct
terminal lists are identical. These conclusions do not assume the
centre labels or identify a centre by its degree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

theorem hints_eq (m : Match s t u w) :
    ({hint s,hint t} : Multiset Row) = {hint u,hint w} := by
  have h := congrArg (Multiset.map recoverCentre) (monic_rows m)
  simp only [Multiset.map_add,hint_map m.left,hint_map m.right,hint_map m.left',
    hint_map m.right'] at h
  have e (a b : Side) :
      ({hint a} + Multiset.replicate (children a).card 0) +
        ({hint b} + Multiset.replicate (children b).card 0) =
      ({hint a,hint b} : Multiset Row) + Multiset.replicate (allChildren a b).card 0 := by
    rw [allChildren,childData,childData,Multiset.card_add,Multiset.card_map,
      Multiset.card_map,Multiset.replicate_add,
      show ({hint a,hint b} : Multiset Row) = {hint a}+{hint b} from
        (Multiset.singleton_add _ _).symm]
    ac_rfl
  rw [e,e,m.count] at h
  exact add_right_cancel h

def matchedSide (s u : Side) : Prop :=
  (children s).card = (children u).card ∧
    (2 ≤ (children s).card → direct s = direct u)

lemma match_hint (hs : Alive s) (hu : Alive u) (he : hint s = hint u) : matchedSide s u := by
  have e : (children s).card = (children u).card := by
    rw [←hint_count hs,←hint_count hu,he]
  refine ⟨e,fun h => ?_⟩
  rw [hint,ite_eq_left h,hint,ite_eq_left (h.trans_eq e),centralRow,centralRow,e] at he
  exact add_left_cancel he

theorem branching_centres (m : Match s t u w) :
    matchedSide s u ∧ matchedSide t w ∨ matchedSide s w ∧ matchedSide t u := by
  have h := hints_eq m
  have hm : hint s ∈ ({hint u,hint w} : Multiset Row) := by rw [←h]; simp
  rcases (show hint s=hint u ∨ hint s=hint w by simpa using hm) with e|e
  · rw [e] at h
    have he := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    exact .inl ⟨match_hint m.left m.left' e,match_hint m.right m.right' he⟩
  rw [e,show ({hint u,hint w} : Multiset Row) = {hint w,hint u} from
    Multiset.cons_swap _ _ 0] at h
  have he := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
  exact .inr ⟨match_hint m.left m.right' e,match_hint m.right m.left' he⟩

theorem branch_counts (m : Match s t u w) :
    ({(children s).card,(children t).card} : Multiset ℕ) =
      {(children u).card,(children w).card} := by
  rcases branching_centres m with ⟨a,b⟩|⟨a,b⟩
  · rw [a.1,b.1]
  rw [a.1,b.1]
  exact Multiset.cons_swap _ _ 0

end D7.State
end

-- Original module D7.WeightedForest
/-!
# Weighted zero-forest recovery without a supplied centre weight

The cut table gives the two branching hints.  They provide exactly
the visible pair needed for the short side and four-vertex path cases.
-/
noncomputable section
namespace D7.Trunk

def branchHint (s : Side) : Multiset ℕ :=
  if 2 ≤ (children s).card then {degree s} else 0

lemma degree_eq (s : Side) : degree s=(children s).card+(direct s).card := by
  rw [degree,←State.centre_card,State.centralRow,Multiset.card_add,Multiset.card_replicate]

lemma hint_eq {s u : Side} (h : State.matchedSide s u) : branchHint s=branchHint u := by
  rw [branchHint,branchHint,degree_eq,degree_eq,←h.1]
  by_cases k : 2 ≤ (children s).card
  · rw [h.2 k]
  rw [ite_eq_right k,ite_eq_right k]

variable {s t u w : Side}

theorem Match.visible_eq (m : Match s t u w) : visible s t=visible u w := by
  change branchHint s + branchHint t = branchHint u + branchHint w
  rcases State.branching_centres m with ⟨a,b⟩|⟨a,b⟩
  · rw [hint_eq a,hint_eq b]
  rw [hint_eq a,hint_eq b,add_comm]

theorem Match.weighted (m : Match s t u w) :
    Zero.same (configuration s t) (configuration u w) :=
  m.forest m.visible_eq

lemma paired_config (h : nu s t=2) :
    configuration s t = .paired (degree s) (degree t) (widths s) (widths t) := by
  obtain ⟨a,b,c,d⟩ := (nu_two s t).mp h
  simp [configuration,a,b,twoHeads,c,d]

theorem Match.double (m : Match s t u w) (h : nu s t=2) :
    Zero.SameDouble (degree s) (degree t) (widths s) (widths t)
      (degree u) (degree w) (widths u) (widths w) := by
  have e := m.weighted
  rw [paired_config h,paired_config (m.nu_eq.symm.trans h)] at e
  exact e

theorem Match.heads (m : Match s t u w) (h : nu s t=2) :
    centres s t=centres u w := by
  obtain ⟨hs,ht,hu,hw⟩ := m.both_bare h
  simp only [centres,centreType,hs,ht,hu,hw]
  rcases m.double h with ⟨a,b,_⟩|⟨a,b,_⟩ <;> unfold degree at a b
  · rw [a,b]
  rw [a,b,add_comm]

theorem Match.child_types (m : Match s t u w) (hc : centres s t=centres u w) :
    (allChildren s t).map childType = (allChildren u w).map childType := by
  have e := m.interior
  rw [inner,inner,hc] at e
  exact add_left_cancel e

lemma positive_types (s : Side) :
    ((childData s).map childType).filter (fun a => a.2≠0)=(positive s).map childType := by
  simp only [positive,childData,Multiset.filter_map,Multiset.map_map]
  rfl

lemma zero_widths (s : Side) : (widths s).card=(zeroRows s).card := Multiset.card_map _ _

theorem Match.positive_types (m : Match s t u w) (hc : centres s t=centres u w) :
    (positive s + positive t).map childType = (positive u + positive w).map childType := by
  have e := congrArg (Multiset.filter fun a : Kind => a.2≠0) (m.child_types hc)
  simp only [allChildren,Multiset.map_add,Multiset.filter_add,Trunk.positive_types] at e
  simpa only [Multiset.map_add] using e

theorem Match.double_types (m : Match s t u w) (h : nu s t=2) :
    (positive s + positive t).map childType = (positive u + positive w).map childType :=
  m.positive_types (m.heads h)

theorem Match.no_positive (m : Match s t u w) (h : nu s t=2)
    (e : positive s + positive t=0) : positive u + positive w=0 := by
  have a := m.double_types h
  rw [e,Multiset.map_zero] at a
  exact Multiset.map_eq_zero.mp a.symm

lemma child_profile (s : Side) :
    (childData s).card=(widths s).card+(positive s).card := by
  rw [←split_children,Multiset.card_add,Multiset.card_map,zero_widths]

lemma zero_child_count (s : Side) :
    (children s).card=(widths s).card+(positive s).card := by
  simpa only [childData,Multiset.card_map] using child_profile s

lemma direct_total (s : Side) :
    degree s=(widths s).card+(positive s).card+(direct s).card := by
  rw [degree_eq,zero_child_count]

theorem weighted_from_graph {A B : Type} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B}
    (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (p : Geometry.Presentation G 2) (q : Geometry.Presentation H 2) :
    nu p.s p.t=nu q.s q.t ∧
      Zero.same (configuration p.s p.t) (configuration q.s q.t) := by
  have m := observations hg hh hd e p q
  exact ⟨m.nu_eq,m.weighted⟩

end D7.Trunk
end
