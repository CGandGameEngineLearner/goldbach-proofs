import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseGateTile
noncomputable section
namespace FTOD.HalfPulse.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

variable {I J Ω : Type} [Fintype Ω] [Fintype I] [Fintype J]

def opened (D : Finset J) (K : J → (I → Bool) → (I → Bool) → ℂ)
    (u v : I → Bool) (j : J) (x y : J → I → ℂ) : ℂ :=
  if j ∈ D then K j u v else wires univ (x j) (y j) u v

def calcOpen (f : Ω → ℂ) (u v : Ω → J → I → Bool) (D : Finset J)
    (K : J → (I → Bool) → (I → Bool) → ℂ) (x y : J → I → ℂ) : ℂ :=
  ∑ w, f w * ∏ j, opened D K (u w j) (v w j) j x y

def omitOne (f : Ω → ℂ) (u v : Ω → J → I → Bool) (D : Finset J)
    (K : J → (I → Bool) → (I → Bool) → ℂ) (x y : J → I → ℂ) (j : J) (w : Ω) :=
  f w * ∏ i ∈ univ.erase j, opened D K (u w i) (v w i) i x y

lemma open_free (f : Ω → ℂ) (u v : Ω → J → I → Bool) (D : Finset J)
    (K : J → (I → Bool) → (I → Bool) → ℂ) (x y : J → I → ℂ)
    (j : J) (hj : j ∉ D) (a b : I → ℂ) :
    calcOpen f u v D K (Function.update x j a) (Function.update y j b) =
    ∑ w, omitOne f u v D K x y j w * wires univ a b (u w j) (v w j) := by
  refine sum_congr rfl fun w _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ j),← mul_assoc]
  have hh : (∏ i ∈ univ.erase j, opened D K (u w i) (v w i) i
      (Function.update x j a) (Function.update y j b)) =
      ∏ i ∈ univ.erase j, opened D K (u w i) (v w i) i x y :=
    prod_congr rfl fun i hi => by
      simp only [opened, Function.update_of_ne (mem_erase.mp hi).1]
  rw [hh,omitOne,opened,ite_eq_right hj,Function.update_self,Function.update_self]

lemma open_fill (f : Ω → ℂ) (u v : Ω → J → I → Bool) (D : Finset J)
    (K : J → (I → Bool) → (I → Bool) → ℂ) (x y : J → I → ℂ) (j : J) :
    calcOpen f u v (insert j D) K x y =
    ∑ w, omitOne f u v D K x y j w * K j (u w j) (v w j) := by
  refine sum_congr rfl fun w _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ j),← mul_assoc]
  have hh : (∏ i ∈ univ.erase j, opened (insert j D) K (u w i) (v w i) i x y) =
      ∏ i ∈ univ.erase j, opened D K (u w i) (v w i) i x y :=
    prod_congr rfl fun i hi => by simp [opened,(mem_erase.mp hi).1]
  rw [hh,omitOne,opened,ite_eq_left (mem_insert_self _ _)]

theorem fold_ne (f : Ω → ℂ) (u v : Ω → J → I → Bool)
    (K : J → (I → Bool) → (I → Bool) → ℂ)
    (hinit : ∀ x y : J → I → ℂ, (∀ j, Lee.Small (x j)) → (∀ j, Lee.Small (y j)) →
      (∑ w, f w * ∏ j, wires univ (x j) (y j) (u w j) (v w j)) ≠ 0)
    (hK : ∀ j g, Free univ g (fun w => u w j) (fun w => v w j) →
      (∑ w, g w * K j (u w j) (v w j)) ≠ 0) :
    (∑ w, f w * ∏ j, K j (u w j) (v w j)) ≠ 0 := by
  have main (D : Finset J) (x y : J → I → ℂ) (hx : ∀ j, Lee.Small (x j))
      (hy : ∀ j, Lee.Small (y j)) : calcOpen f u v D K x y ≠ 0 := by
    induction D using Finset.induction_on generalizing x y with
    | empty => simpa only [calcOpen,opened,notMem_empty,↓reduceIte] using hinit x y hx hy
    | @insert j D hj ih =>
      rw [open_fill]
      apply hK
      intro a b ha hb
      rw [← open_free f u v D K x y j hj]
      have upd (x : J → I → ℂ) (hx : ∀ j, Lee.Small (x j))
          (a : I → ℂ) (ha : Lee.Small a) (k : J) : Lee.Small (Function.update x j a k) := by
        by_cases h : k = j
        · subst k; rwa [Function.update_self]
        rw [Function.update_of_ne h]
        exact hx _
      exact ih _ _ (upd x hx a ha) (upd y hy b hb)
  have h0 : ∀ j : J, Lee.Small ((0 : J → I → ℂ) j) := fun _ _ => by simp
  simpa only [calcOpen,opened,mem_univ,↓reduceIte] using main univ 0 0 h0 h0

lemma k_none (s b : ℂ) (u v : I → Bool) :
    kernel none s b u v =
    if u=v then Q s u + b * (up univ u:ℂ) else 0 := by
  by_cases h : u=v <;> simp [kernel,diag,localOp,h]

end FTOD.HalfPulse.Gate
