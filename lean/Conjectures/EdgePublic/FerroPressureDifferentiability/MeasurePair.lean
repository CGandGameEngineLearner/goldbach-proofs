import Conjectures.EdgePublic.FerroPressureDifferentiability.Core

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {J : Type} [Fintype J]

def pairSwap (e : Pairs l J) (j : J) := Equiv.swap (e (j,false)) (e (j,true))
def matchingSum (e : Pairs l J) := ∑ j, FSM.T (pairSwap e j)

namespace Basis

abbrev Pair := Bool × Bool

def sgn (r : Pair) : ℝ := if r = (true,false) then -1 else 1
def coeff (r : Pair) : ℝ := if r.1 = r.2 then 1 else 1/2
def amp (r x : Pair) : ℝ :=
  if r = x then 1 else if r = x.swap then sgn r else 0

def proj (r x y : Pair) := coeff r * amp r x * amp r y

lemma abs_sgn (r : Pair) : |sgn r| ≤ 1 := by unfold sgn; split <;> simp

lemma amp_swap (r x : Pair) : amp r x.swap = sgn r * amp r x := by
  obtain ⟨_|_,_|_⟩ := r <;> obtain ⟨_|_,_|_⟩ := x <;> norm_num [sgn,amp,Prod.swap]

lemma amp_ne {r x : Pair} (hr : amp r x ≠ 0) : r = x ∨ r = x.swap := by
  by_contra! h
  exact hr (by simp only [amp,h.1,h.2,ite_false])

lemma proj_id (x y : Pair) :
    ∑ r, proj r x y = if x=y then 1 else 0 := by
  obtain ⟨_|_,_|_⟩ := x <;> obtain ⟨_|_,_|_⟩ := y <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,proj,amp,sgn,coeff,Prod.swap]

lemma proj_flip (x y : Pair) :
    ∑ r, proj r x y * sgn r = if y=x.swap then 1 else 0 := by
  have he : ∑ r, proj r x y * sgn r = ∑ r, proj r x.swap y := by
    refine sum_congr rfl fun r _ => ?_
    unfold proj
    rw [amp_swap]
    ring
  simp only [he,proj_id,eq_comm (a:=x.swap)]

def bits (e : Pairs l J) (x : Col l) (j : J) : Pair :=
  (x (e (j,false)),x (e (j,true)))

def encode (e : Pairs l J) : Col l ≃ (J → Pair) where
  toFun := bits e
  invFun r x := let q := e.symm x; if q.2 then (r q.1).2 else (r q.1).1
  left_inv u := by
    funext x
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective x
    cases b <;> simp [bits]
  right_inv r := by funext j; simp [bits]

omit [Fintype J] in
theorem bits_swap (e : Pairs l J) (x : Col l) (j : J) :
    bits e (x ∘ pairSwap e j) j = (bits e x j).swap := by
  simp [bits,pairSwap,Prod.swap]

omit [Fintype J] in
theorem bits_same (e : Pairs l J) (x : Col l) {j i : J} (hne : i ≠ j) :
    bits e (x ∘ pairSwap e j) i = bits e x i := by
  have h (a b : Bool) : e (i,a) ≠ e (j,b) := fun h => hne (congrArg Prod.fst (e.injective h))
  simp only [bits,pairSwap,Function.comp_apply,swap_apply_of_ne_of_ne (h _ _) (h _ _)]

def vec (e : Pairs l J) (r : J → Pair) (x : Col l) := ∏ j, amp (r j) (bits e x j)
def factor (r : J → Pair) := ∏ j, coeff (r j)
def W (e : Pairs l J) (r : J → Pair) (x y : Col l) := ∏ j, proj (r j) (bits e x j) (bits e y j)

theorem W_eq (e : Pairs l J) (r : J → Pair) (x y : Col l) :
    W e r x y = factor r * vec e r x * vec e r y := by
  simp only [W,proj,prod_mul_distrib,factor,vec]

theorem W_id (e : Pairs l J) (x y : Col l) :
    ∑ r, W e r x y = if x = y then 1 else 0 := by
  rw [show ∑ r, W e r x y = ∏ j, ∑ u, proj u (bits e x j) (bits e y j) from
    (Fintype.prod_sum (fun j u => proj u (bits e x j) (bits e y j))).symm]
  simp only [proj_id,prod_boole,mem_univ,forall_const,← funext_iff]
  change (if (encode e) x = (encode e) y then _ else _) = _
  simp only [(encode e).injective.eq_iff]

theorem vec_swap (e : Pairs l J) (r : J → Pair) (j : J) (x : Col l) :
    vec e r (x ∘ pairSwap e j) = sgn (r j) * vec e r x := by
  unfold vec
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i => amp (r i) (bits e x i))
    (mem_univ j),bits_swap,amp_swap,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun i hi => ?_))
  rw [bits_same _ _ (mem_erase.mp hi).1]

end Basis

end FTOD.Press
end
