import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspInnerEquivalence
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv MvPolynomial
set_option maxHeartbeats 4000000
variable {n : ℕ} {B : Type} [Field B]
abbrev U (n : ℕ) (B : Type) [Field B] := G (Fin n) B
abbrev Poly (n : ℕ) (B : Type) [Field B] := MvPolynomial (Z (Fin n)) B
def Reg (q : U n B → B) := ∃ f : Poly n B, ∀ x, eval (coord x) f = q x
theorem const (a : B) : Reg (fun _ : U n B => a) := ⟨C a,fun _ => eval_C _⟩
theorem mul {q r : U n B → B} (h : Reg q) (k : Reg r) : Reg (fun x => q x*r x) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f*g,fun x => by rw [map_mul,h,k]⟩
theorem add {q r : U n B → B} (h : Reg q) (k : Reg r) : Reg (fun x => q x+r x) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f+g,fun x => by rw [map_add,h,k]⟩
theorem matMul {X Y : U n B → M (Fin n) B}
    (h : ∀ i j, Reg (fun x => X x i j)) (k : ∀ i j, Reg (fun x => Y x i j)) :
    ∀ i j, Reg (fun x => (X x * Y x) i j) := by
  intro i j
  choose f hf using fun l => (show Reg (fun x => X x i l * Y x l j) from mul (h i l) (k l j))
  exact ⟨∑ l, f l,fun x => by simp only [map_sum,Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => hf l x⟩
theorem val (i j : Fin n) : Reg (fun x : U n B => x.val i j) :=
  ⟨X (true,i,j),fun x => eval_X _⟩
theorem inv (i j : Fin n) : Reg (fun x : U n B => x.inv i j) :=
  ⟨X (false,i,j),fun x => eval_X _⟩
def Morph (t : U n B → U n B) := ∀ f : Poly n B, Reg (fun x => eval (coord (t x)) f)
theorem morph {t : U n B → U n B}
    (h : ∀ i j, Reg (fun x => (t x).val i j)) (k : ∀ i j, Reg (fun x => (t x).inv i j)) : Morph t := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact add hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply mul hp
    obtain ⟨b,i,j⟩ := i
    cases b
    · exact k i j
    · exact h i j
theorem left (a : U n B) : Morph (fun x => a*x) :=
  morph (matMul (X:=fun _ => a.val) (Y:=Units.val) (fun _ _ => const _) val)
    (matMul (X:=Units.inv) (Y:=fun _ => a.inv) inv (fun _ _ => const _))
theorem right (a : U n B) : Morph (fun x => x*a) :=
  morph (matMul (X:=Units.val) (Y:=fun _ => a.val) val (fun _ _ => const _))
    (matMul (X:=fun _ => a.inv) (Y:=Units.inv) (fun _ _ => const _) inv)
theorem inverse : Morph (fun x : U n B => x⁻¹) := morph inv val
theorem power (r : ℕ) : ∀ i j, Reg (fun x : U n B => ((x.val-1)^r) i j) := by
  induction r with
  | zero => simp only [pow_zero]; exact fun i j => const _
  | succ r ih =>
    simp only [pow_succ]
    apply matMul (X:=fun x => (x.val-1)^r) (Y:=fun x => x.val-1) ih
    intro i j
    simp only [Matrix.sub_apply,sub_eq_add_neg]
    exact add (val i j) (const _)
#print axioms power
end LiuGlobalTransfer.Parabolic.Hull
