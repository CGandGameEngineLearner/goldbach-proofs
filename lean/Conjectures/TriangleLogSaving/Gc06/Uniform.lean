import Conjectures.TriangleLogSaving.Gc06.Frame

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset
open scoped Classical
noncomputable section
namespace TileC

variable {l N : ℕ}

private lemma coordPlus (f : Gate l → ℤ) (x y : Fin (dim l) → ZMod N) :
    coord f (x + y) = coord f x + coord f y := by
  simp [coord, mul_add, sum_add_distrib]

private def pin (i : Gate l) (a : ZMod N) (t : Fin (dim l)) :=
  if t = index l i then a else 0

private lemma coordPin (f : Gate l → ℤ) (i : Gate l) (a : ZMod N) :
    coord f (pin i a) = (f i : ZMod N) * a := by
  simp [coord, pin, mul_ite]

private theorem ontoCoord (hl : 1 ≤ l) (x z d : ZMod N) :
    ∃ y : Fin (dim l) → ZMod N, coord dx y = x ∧ coord dz y = z ∧ coord dd y = d := by
  let i : Gate l := .inr (false, ⟨0, by simp [window]⟩)
  let j : Gate l := .inr (false, ⟨1, by simp only [window, mem_Icc]; omega⟩)
  let k : Gate l := .inl false
  let c := ((l : ZMod N)+1)*d-z
  let b := c-x
  refine ⟨pin i (d-b) + pin j b + pin k c, ?_⟩
  simp only [coordPlus, coordPin]
  simp [i, j, k, dx, dz, dd, b, c]
  ring

private theorem flatSum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (p : A → B) (add : ∀ x y, p (x+y) = p x + p y)
    (onto : Function.Surjective p) (g : B → ℝ) :
    (∑ a, g (p a)) * (Fintype.card B : ℝ) = (∑ b, g b) * (Fintype.card A : ℝ) := by
  have left (b : B) : (∑ a, g (p a+b)) = ∑ a, g (p a) := by
    obtain ⟨a, rfl⟩ := onto b
    simp_rw [← add]
    exact Equiv.sum_comp (Equiv.addRight a) (fun t => g (p t))
  have right (a : A) : (∑ b, g (p a+b)) = ∑ b, g b :=
    Equiv.sum_comp (Equiv.addLeft (p a)) g
  have h := sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))
    (f := fun a b => g (p a+b))
  simp_rw [left, right] at h
  simpa [mul_comm] using h.symm

theorem uniform (l : ℕ) (hl : 1 ≤ l) (N : ℕ) [NeZero N] (F : ZMod N → ZMod N → ZMod N → ℝ) :
    (∑ y : Fin (dim l) → ZMod N, F (coord dx y) (coord dz y) (coord dd y)) / (N:ℝ)^dim l =
    (∑ d : ZMod N, ∑ s : ZMod N, ∑ x : ZMod N, F x (s-x) d) / (N:ℝ)^3 := by
  let p (y : Fin (dim l) → ZMod N) := (coord dd y, coord dz y, coord dx y)
  let g (t : ZMod N × ZMod N × ZMod N) := F t.2.2 t.2.1 t.1
  have add : ∀ x y, p (x+y) = p x + p y := by
    intro x y
    simp [p, coordPlus, Prod.mk_add_mk]
  have onto : Function.Surjective p := by
    rintro ⟨d,z,x⟩
    obtain ⟨y,hx,hz,hd⟩ := ontoCoord hl x z d
    exact ⟨y, by simp [p, hx, hz, hd]⟩
  have h := flatSum p add onto g
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have shift (d : ZMod N) :
      (∑ s : ZMod N, ∑ x : ZMod N, F x (s-x) d) = ∑ z : ZMod N, ∑ x : ZMod N, F x z d := by
    rw [sum_comm, sum_comm (f := fun z x => F x z d)]
    exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.subRight x) (fun z => F x z d)
  simp_rw [shift]
  simpa [Fintype.sum_prod_type, Fintype.card_fun, ZMod.card, p, g, pow_succ, mul_assoc] using h

end TileC
