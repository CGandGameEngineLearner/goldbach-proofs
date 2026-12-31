import Conjectures.TriangleLogSaving.Db03.Defs

open Finset
open scoped Classical
namespace Dble

abbrev V := ℕ × Bool

def leftV (l r : ℕ → ℕ) (x : V) : V := (if x.2 then l x.1 else r x.1, true)
def rightV (l r : ℕ → ℕ) (x : V) : V := (if x.2 then r x.1 else l x.1, false)
def edges (C : Finset ℕ) := C ×ˢ (univ : Finset Bool)
noncomputable def cap (C : Finset ℕ) (l r : ℕ → ℕ) (U : Set V) : ℕ :=
  ((edges C).filter fun e => ¬ (leftV l r e ∈ U ↔ rightV l r e ∈ U)).card
noncomputable def avg (f : V → ℝ) (x : ℕ) := (f (x,true) + f (x,false))/2

theorem cap_eq (C : Finset ℕ) (l r : ℕ → ℕ) (U : Set V) :
    cap C l r U = ∑ x ∈ C,
      ((if (l x,true) ∈ U ↔ (r x,false) ∈ U then 0 else 1) +
       (if (r x,true) ∈ U ↔ (l x,false) ∈ U then 0 else 1)) := by
  unfold cap
  have eq : ∀ (T : Finset V), T.card = ∑ _x ∈ T, (1:ℕ) := fun T => by simp
  rw [eq, sum_filter, edges, sum_product]
  refine sum_congr rfl fun x _ => ?_
  simp [leftV, rightV]

theorem from_net (C : Finset ℕ) (l r : ℕ → ℕ) (k : ℕ) (f : V → ℝ)
    (hf : ∀ e ∈ edges C, f e ∈ ({-1,0,1} : Set ℝ))
    (eq : ∀ h : V → ℝ, ∑ e ∈ edges C, f e * (h (leftV l r e) - h (rightV l r e)) =
      k * (h (0,true) - h (0,false))) :
    (∀ x ∈ C, avg f x ∈ ({-1,-1/2,0,1/2,1} : Set ℝ)) ∧
    (∑ x ∈ C, avg f x) = (k:ℝ)/2 ∧ conserv C l r (avg f) := by
  have bal (h : ℕ → ℝ) :
      (∑ x ∈ C, avg f x * (h (l x) + h (r x))) = (k:ℝ)*h 0 := by
    have he := eq (fun v => if v.2 then h v.1 else -h v.1)
    rw [edges, sum_product] at he
    simp only [Fintype.sum_bool, leftV, rightV, Bool.false_eq_true, ↓reduceIte] at he
    calc
      _ = (∑ x ∈ C, (f (x,true) * (h (l x) - -h (r x)) +
          f (x,false) * (h (r x) - -h (l x))))/2 := by
            rw [sum_div]
            exact sum_congr rfl fun x _ => by unfold avg; ring
      _ = _ := by rw [he]; ring
  have e := bal (fun _ => 1)
  rw [← sum_mul] at e
  have s : (∑ x ∈ C, avg f x) = (k:ℝ)/2 := by linarith
  refine ⟨fun x hx => ?_, s, fun h => ?_⟩
  · have h1 := hf (x,true) (mem_product.mpr ⟨hx, mem_univ _⟩)
    have h2 := hf (x,false) (mem_product.mpr ⟨hx, mem_univ _⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;> norm_num [avg,h1,h2]
  · rw [bal, s]
    ring

end Dble
