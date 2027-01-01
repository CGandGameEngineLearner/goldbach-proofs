import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasurePair

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

namespace Grid

variable {l : ℕ}

abbrev Direction := Fin 3 × ZMod 2

theorem direction_card : Fintype.card Direction = 6 := by simp [Direction,ZMod.card]

def parity (hl : Even (l+3)) (i : Fin 3) (x : X l) :=
  ZMod.castHom (even_iff_two_dvd.mp hl) (ZMod 2) (x i)

abbrev Left (hl : Even (l+3)) (d : Direction) := {x : X l // parity hl d.1 x = d.2}

def unitStep (i : Fin 3) : X l := fun j => if j=i then 1 else 0

theorem parity_inc (hl : Even (l+3)) (i : Fin 3) (x : X l) :
    parity hl i (x + unitStep i) = parity hl i x + 1 := by
  simp only [parity,unitStep,Pi.add_apply,ite_true,map_add,map_one]

theorem parity_dec (hl : Even (l+3)) (i : Fin 3) (x : X l) :
    parity hl i (x - unitStep i) = parity hl i x - 1 := by
  simp only [parity,unitStep,Pi.sub_apply,ite_true,map_sub,map_one]

def put (hl : Even (l+3)) (d : Direction) (p : Left hl d × Bool) : X l :=
  if p.2 then p.1.val + unitStep d.1 else p.1.val

lemma put_bij (hl : Even (l+3)) (d : Direction) : Function.Bijective (put hl d) := by
  have hue (x : Left hl d) (b : Bool) :
      parity hl d.1 (put hl d (x,b)) = d.2 ↔ b = false := by
    cases b
    · exact iff_of_true x.property rfl
    · simp [put,parity_inc,x.property]
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ h
    have he : b = c := by
      have hu := hue x b
      rw [h,hue] at hu
      cases b <;> cases c <;> simp_all
    subst c
    have hv : x.val = y.val := by cases b <;> simpa [put] using h
    rw [Subtype.ext hv]
  · intro y
    by_cases h : parity hl d.1 y = d.2
    · exact ⟨(⟨y,h⟩,false),rfl⟩
    have h2 : ∀ a b : ZMod 2, a ≠ b → a - 1 = b := by decide
    have hz : parity hl d.1 (y-unitStep d.1) = d.2 := by rw [parity_dec];exact h2 _ _ h
    exact ⟨(⟨_,hz⟩,true),sub_add_cancel _ _⟩

def matching (hl : Even (l+3)) (d : Direction) : Pairs l (Left hl d) :=
  Equiv.ofBijective _ (put_bij hl d)

def layer (hl : Even (l+3)) (d : Direction) := matchingSum (matching hl d)

lemma layer_symm (hl : Even (l+3)) (d : Direction) :
    (layer hl d)ᵀ = layer hl d := by
  rw [layer, matchingSum,transpose_sum]
  exact sum_congr rfl fun _ _ => FSM.T_transpose (Equiv.swap_mul_self _ _)

lemma layer_total (hl : Even (l+3)) :
    ∑ d, layer hl d = ∑ i, FSM.T (tau l i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun i => FSM.T (tau l i)),sum_comm (γ:=X l)]
  refine sum_congr rfl fun i _ => ?_
  exact Fintype.sum_fiberwise (parity hl i) (fun x => FSM.T (tau l (x,i)))

lemma size (hl : Even (l+3)) (d : Direction) :
    (Fintype.card (Left hl d):ℝ) * 2 = (V l:ℝ) := by
  have he := Fintype.card_congr (matching hl d)
  rw [Fintype.card_prod,Fintype.card_bool,volume_card] at he
  exact_mod_cast he

end Grid

end FTOD.Press
end
