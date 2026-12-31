import Mathlib
import Conjectures.ArxivProblems.SplitFibers.Jets

/-!
# Weight bounds

Use vertical weight r and horizontal weight one, keeping track of the
expense of taking derivatives, dividing and substituting sections.
-/

/-! Weighted triangular support and its first-order operations. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

/-- Weight 1 in T and r in Y. A zero coefficient imposes no condition. -/
def Fits (r w : ℕ) (G : K[X][Y]) : Prop :=
  ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + r * i ≤ w

namespace Fits

variable {r u v w i b : ℕ} {F G H : K[X][Y]}

theorem mono (h : Fits r u G) (h' : u ≤ v) : Fits r v G :=
  fun j hj => (h j hj).trans h'

theorem zero : Fits r w (0 : K[X][Y]) := by intro j; simp

theorem const {g : K[X]} (h : g.natDegree ≤ w) : Fits r w (C g) := by
  intro j hj
  cases j with
  | zero => simpa using h
  | succ j => simp at hj

theorem nat (n : ℕ) : Fits r 0 (n : K[X][Y]) := by
  rw [← map_natCast (C : K[X] →+* K[X][Y])]
  exact const (by simp)

theorem var : Fits r r (X : K[X][Y]) := by
  intro j hj
  by_cases e : j = 1
  · simp [e]
  simp [coeff_X, Ne.symm e] at hj

theorem add (g : Fits r w G) (h : Fits r w H) : Fits r w (G + H) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases e : G.coeff j = 0
  · rw [e,zero_add] at hj ⊢
    exact h j hj
  by_cases f : H.coeff j = 0
  · rw [f,add_zero]
    exact g j e
  have a := g j e
  have b := h j f
  have c := natDegree_add_le (G.coeff j) (H.coeff j)
  omega

theorem neg (h : Fits r w H) : Fits r w (-H) := by
  intro j hj
  simpa using h j (by simpa using hj)

theorem sub (g : Fits r w G) (h : Fits r w H) : Fits r w (G - H) := by
  rw [sub_eq_add_neg]
  exact g.add h.neg

theorem mul (g : Fits r u G) (h : Fits r v H) : Fits r (u+v) (G * H) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have term : ∀ t ∈ antidiagonal j, G.coeff t.1 * H.coeff t.2 ≠ 0 →
      (G.coeff t.1 * H.coeff t.2).natDegree + r*j ≤ u+v := by
    rintro ⟨i,k⟩ ht hn
    obtain ⟨l,n⟩ := mul_ne_zero_iff.mp hn
    have e : i+k=j := mem_antidiagonal.mp ht
    change (G.coeff i * H.coeff k).natDegree + r*j ≤ u+v
    rw [natDegree_mul l n,← e,Nat.mul_add,add_add_add_comm]
    exact Nat.add_le_add (g _ l) (h _ n)
  obtain ⟨t, ht, hn⟩ := exists_ne_zero_of_sum_ne_zero hj
  have hb := term t ht hn
  refine Nat.le_sub_iff_add_le (by omega) |>.mp ?_
  apply natDegree_sum_le_of_forall_le
  intro s hs
  by_cases hm : G.coeff s.1 * H.coeff s.2 = 0
  · simp [hm]
  have := term s hs hm
  omega

theorem pow (h : Fits r w H) (a : ℕ) : Fits r (w*a) (H ^ a) := by
  induction a with
  | zero => simp only [pow_zero, Nat.mul_zero]; simpa using (nat (K := K) (r := r) 1)
  | succ a ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

theorem mul_nat (h : Fits r w H) (a : ℕ) : Fits r w ((a : K[X][Y]) * H) :=
  ((nat a).mul h).mono (by omega)

theorem vertical (h : Fits r w H) (he : w ≤ b+r) : Fits r b (derivative H) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have l := h (i+1) (left_ne_zero_of_mul hi)
  have e : (i : K[X]) + 1 = C ((i : K) + 1) := by simp
  rw [e]
  have d := natDegree_mul_le (p := H.coeff (i+1)) (q := C ((i : K)+1))
  rw [natDegree_C,Nat.add_zero] at d
  rw [Nat.mul_add,Nat.mul_one] at l
  omega

theorem horizontal (h : Fits r w H) (he : w ≤ b+1) : Fits r b (dt H) := by
  intro i hi
  rw [coeff_dt] at hi ⊢
  have hh := h i (fun e => hi (by simp [e]))
  have lt := natDegree_derivative_lt (p := H.coeff i) (fun e => hi (derivative_of_natDegree_zero e))
  omega

theorem tangent (f : Fits r (r+u) F) (h : Fits r (v+1) H) (hr : 0 < r) :
    Fits r (u+v) (along F H) := by
  apply sub ((f.vertical (b := u) (by omega)).mul (h.horizontal (b := v) le_rfl))
  by_cases e : r ≤ v+1
  · exact ((f.horizontal (b := r+u-1) (by omega)).mul
      (h.vertical (b := v+1-r) (by omega))).mono (by omega)
  have hz : derivative H = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_derivative,coeff_zero]
    have := h (j+1)
    rw [Nat.mul_succ] at this
    rw [show H.coeff (j+1) = 0 by by_contra h'; specialize this h'; omega,zero_mul]
  rw [hz,mul_zero]
  exact zero

end Fits

end SplitFibers

end

/-! Division by a monic triangular polynomial preserves the weight bounds. -/

noncomputable section
namespace SplitFibers

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K]

namespace Fits

variable {r w : ℕ} {F G : K[X][Y]}

theorem divide {G : K[X][Y]} (f : Fits r (r*F.natDegree) F) (fm : F.Monic) (g : Fits r w G) :
    Fits r w (G %ₘ F) ∧ Fits r (w-r*F.natDegree) (G /ₘ F) := by
  classical
  by_cases e : F.degree ≤ G.degree ∧ G ≠ 0
  · let Z := C G.leadingCoeff * X ^ (G.natDegree-F.natDegree)
    have de := natDegree_le_natDegree e.1
    have wt : G.leadingCoeff.natDegree + r*G.natDegree ≤ w :=
      g _ (leadingCoeff_ne_zero.mpr e.2)
    have hz : Fits r (w-r*F.natDegree) Z := by
      apply ((const (r := r) (g := G.leadingCoeff) le_rfl).mul
        (var.pow (G.natDegree-F.natDegree))).mono
      have t := Nat.mul_le_mul_left r de
      rw [Nat.mul_sub]
      omega
    have hg : Fits r w (G-F*Z) := by
      apply g.sub
      apply (f.mul hz).mono
      have := Nat.mul_le_mul_left r de
      omega
    have ih := divide f fm hg
    have step :
        G %ₘ F = (G-F*Z) %ₘ F ∧ G /ₘ F = Z + (G-F*Z) /ₘ F := by
      unfold modByMonic divByMonic
      rw [dite_eq_left fm,dite_eq_left fm,dite_eq_left fm,dite_eq_left fm]
      rw [divModByMonicAux,dite_eq_left e]
      exact ⟨rfl,rfl⟩
    rw [step.1,step.2]
    exact ⟨ih.1,hz.add ih.2⟩
  have l : G.degree < F.degree := by
    by_contra! z
    exact e ⟨z,fun h => fm.ne_zero (degree_eq_bot.mp (bot_unique (by simpa [h] using z)))⟩
  rw [(modByMonic_eq_self_iff fm).mpr l,(divByMonic_eq_zero_iff fm).mpr l]
  exact ⟨g,zero⟩
termination_by G
decreasing_by exact div_wf_lemma e fm

theorem section_degree (g : Fits r w G) {z : K[X]} (hz : z.natDegree ≤ r) :
    (G.eval z).natDegree ≤ w := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow,Nat.mul_comm i]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right i hz) _).trans
    (g _ (mem_support_iff.mp hi))

theorem prod {ι : Type*} {S : Finset ι} {A : ι → K[X][Y]}
    (h : ∀ i ∈ S, Fits r w (A i)) :
    Fits r (w * S.card) (∏ i ∈ S, A i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using (nat (r := r) (K := K) 1)
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,card_insert_of_notMem ha,Nat.mul_succ,add_comm]
    exact (h a (mem_insert_self ..)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

end Fits

end SplitFibers

end
