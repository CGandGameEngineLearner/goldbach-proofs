import Mathlib

namespace Exc1198
noncomputable section
variable {k : Type} [Field k] {n m : ℕ}
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Idx (n m : ℕ) := Bool × Fin m × Fin n × Fin n
abbrev Tu (H : Subgroup (Mat k n)ˣ) (m : ℕ) := Fin m → H
abbrev Fn (H : Subgroup (Mat k n)ˣ) (m : ℕ) := Tu H m → k
variable (H : Subgroup (Mat k n)ˣ)

def coord (m : ℕ) (t : Idx n m) (x : Tu H m) : k :=
  (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : Mat k n)) t.2.2.1 t.2.2.2

def A (m : ℕ) : Subalgebra k (Fn H m) :=
  (MvPolynomial.aeval (coord H m) : MvPolynomial (Idx n m) k →ₐ[k] Fn H m).range

def τ (m : ℕ) : H →* Module.End k (Fn H m) where
  toFun h :=
    { toFun := fun f x => f (fun i => h⁻¹ * x i * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' := by intros; ext f x; simp [mul_assoc]

def HSplit (m : ℕ) : Prop :=
  ∀ (U W : Submodule k (Fn H m)), FiniteDimensional k U → U ≤ (A H m).toSubmodule →
    (∀ h : H, ∀ x ∈ U, τ H m h x ∈ U) → W ≤ U → (∀ h : H, ∀ x ∈ W, τ H m h x ∈ W) →
    ∃ Z : Submodule k (Fn H m), (∀ h : H, ∀ x ∈ Z, τ H m h x ∈ Z) ∧
      Disjoint W Z ∧ W ⊔ Z = U

end
end Exc1198
namespace Exc1198
noncomputable section
variable {k : Type} [Field k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (m : ℕ) (K : Subgroup (Mat k n)ˣ)

def trans (h : H) : Fn H m →ₐ[k] Fn H m where
  toFun := τ H m h
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

def I : Subalgebra k (Fn H m) := A H m ⊓
  ⨅ h : K.subgroupOf H, (trans H m h.val).equalizer (AlgHom.id k (Fn H m))

theorem mem_I (f : Fn H m) : f ∈ I H m K ↔
    f ∈ A H m ∧ ∀ h : K.subgroupOf H, τ H m h.val f = f := by
  rw [I,Algebra.mem_inf,Algebra.mem_iInf]
  rfl

variable {H m K}
def toA (a : I H m K) : A H m := ⟨a.val,((mem_I H m K _).mp a.property).1⟩

theorem mem_A (f : Fn H m) : f ∈ A H m ↔
    ∃ p : MvPolynomial (Idx n m) k,
      ∀ x : Tu H m, f x = MvPolynomial.eval (fun t => coord H m t x) p := by
  have e (x : Tu H m) (p : MvPolynomial (Idx n m) k) :
      MvPolynomial.aeval (coord H m) p x = MvPolynomial.eval (fun t => coord H m t x) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p t hp => simp [hp]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,fun x => e x p⟩
  rintro ⟨p,hp⟩
  exact ⟨p,funext fun x => (e x p).trans (hp x).symm⟩

end
end Exc1198
