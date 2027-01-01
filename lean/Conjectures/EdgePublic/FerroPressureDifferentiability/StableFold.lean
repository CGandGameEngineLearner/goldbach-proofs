import Conjectures.EdgePublic.FerroPressureDifferentiability.StableGate

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def pair (e : Pairs l J) (u : Col l) (j : J) (b : Bool) := u (e (j,b))

def expose (x y : J → Bool → ℂ) (j : J) (u v : Bool → Bool) :=
  wire (x j false) (y j false) (u false) (v false) *
    wire (x j true) (y j true) (u true) (v true)

def localWeight (e : Pairs l J) (K : J → (Bool → Bool) → (Bool → Bool) → ℂ)
    (D : Finset J) (x y : J → Bool → ℂ) (w : Col l × Col l) (j : J) :=
  if j ∈ D then K j (pair e w.1 j) (pair e w.2 j)
    else expose x y j (pair e w.1 j) (pair e w.2 j)

def eval (e : Pairs l J) (M : Mat (X l)) (K : J → (Bool → Bool) → (Bool → Bool) → ℂ)
    (D : Finset J) (x y : J → Bool → ℂ) :=
  ∑ w : Col l × Col l, (M w.1 w.2:ℂ) * ∏ j, localWeight e K D x y w j

def tiny (x : J → Bool → ℂ) := ∀ j b, ‖x j b‖ < 1

def vec (e : Pairs l J) (x : J → Bool → ℂ) (i : X l) :=
  x (e.symm i).1 (e.symm i).2

lemma empty_eval (e : Pairs l J) (M : Mat (X l))
    (K : J → (Bool → Bool) → (Bool → Bool) → ℂ) (x y : J → Bool → ℂ) :
    eval e M K ∅ x y = sym M (vec e x) (vec e y) := by
  rw [eval,Fintype.sum_prod_type,sym,form]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  congr 1
  rw [← e.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  simp only [Fintype.prod_bool, localWeight, notMem_empty, ↓reduceIte, expose, wire,
    pair, slot, vec, e.symm_apply_apply]
  ring

def rest (e : Pairs l J) (M : Mat (X l)) (K : J → (Bool → Bool) → (Bool → Bool) → ℂ)
    (D : Finset J) (x y : J → Bool → ℂ) (j : J) (w : Col l × Col l) :=
  (M w.1 w.2:ℂ) * ∏ i ∈ univ.erase j, localWeight e K D x y w i

def put (x : J → Bool → ℂ) (j : J) (a b : ℂ) :=
  Function.update x j (fun i : Bool => if i then b else a)

omit [Fintype J] in
lemma tiny.put2 {x : J → Bool → ℂ} (h : tiny x) (j : J) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : tiny (put x j a b) := by
  intro k i
  by_cases h' : k = j
  · subst k
    cases i <;> simp [put, ha, hb]
  rw [put, Function.update_of_ne h']
  exact h _ _

lemma free_eval (e : Pairs l J) (M : Mat (X l))
    (K : J → (Bool → Bool) → (Bool → Bool) → ℂ)
    (D : Finset J) (x y : J → Bool → ℂ) (j : J) (hj : j ∉ D) (a b c d : ℂ) :
    eval e M K D (put x j a c) (put y j b d) =
      quadVal (rest e M K D x y j)
        (fun w => pair e w.1 j false) (fun w => pair e w.2 j false)
        (fun w => pair e w.1 j true) (fun w => pair e w.2 j true) a b c d := by
  refine sum_congr rfl fun w _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ j)]
  have hp : (∏ i ∈ univ.erase j, localWeight e K D (put x j a c) (put y j b d) w i) =
      ∏ i ∈ univ.erase j, localWeight e K D x y w i := by
    refine prod_congr rfl fun i hi => ?_
    simp only [localWeight, expose, put, Function.update_of_ne (mem_erase.mp hi).1]
  rw [hp]
  simp [localWeight, hj, expose, put, rest, mul_assoc]

lemma close_eval (e : Pairs l J) (M : Mat (X l))
    (K : J → (Bool → Bool) → (Bool → Bool) → ℂ)
    (D : Finset J) (x y : J → Bool → ℂ) (j : J) :
    eval e M K (insert j D) x y =
      ∑ w : Col l × Col l, rest e M K D x y j w * K j (pair e w.1 j) (pair e w.2 j) := by
  refine sum_congr rfl fun w _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ j)]
  have hp : (∏ i ∈ univ.erase j, localWeight e K (insert j D) x y w i) =
      ∏ i ∈ univ.erase j, localWeight e K D x y w i := by
    refine prod_congr rfl fun i hi => ?_
    simp [localWeight, (mem_erase.mp hi).1]
  rw [hp, ← mul_assoc, rest]
  simp [localWeight]

omit [DecidableEq J] in
theorem product_ne (e : Pairs l J) {M : Mat (X l)} (hM : Stable M) {α m : ℝ}
    (ha : 0 < α) (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2) (ι : J → Option Bool)
    {z : ℂ} {r : J → ℂ} (hr : ∀ j, ‖r j‖ < 1) (hz : ‖z‖ ≤ 1/1000) :
    (∑ u : Col l, ∑ v : Col l, (M u v:ℂ) *
      ∏ j, normalized α m (ι j) z (r j) (pair e u j) (pair e v j)) ≠ 0 := by
  classical
  let K := fun j => normalized α m (ι j) z (r j)
  have H (D : Finset J) (x y : J → Bool → ℂ) (hx : tiny x) (hy : tiny y) :
      eval e M K D x y ≠ 0 := by
    induction D using Finset.induction_on generalizing x y with
    | empty =>
      rw [empty_eval]
      exact hM _ _ (fun _ => hx _ _) (fun _ => hy _ _)
    | @insert j D hj ih =>
      rw [close_eval]
      refine normal_ne (Ω := Col l × Col l) (f := rest e M K D x y j) (fun w => pair e w.1 j) (fun w => pair e w.2 j)
        ?_ ha ha' hm (ι j) (hr j) hz
      intro a ha b hb c hc d hd
      rw [← free_eval e M K D x y j hj a b c d]
      exact ih _ _ (hx.put2 j ha hc) (hy.put2 j hb hd)
  have h0 : tiny (fun _ : J => fun _ => 0) := fun _ _ => by simp
  simpa only [eval, Fintype.sum_prod_type, localWeight, mem_univ, ↓reduceIte, K]
    using H univ _ _ h0 h0

lemma heat_stable (l : ℕ) {β : ℝ} (hb : 0 < β) :
    Stable (exp (spinH l β)) := by
  have h := (Heat.ordinary l hb.le).forward _ good_one
  rw [mul_one] at h
  exact h.stable

end FTOD.Press.Disc
