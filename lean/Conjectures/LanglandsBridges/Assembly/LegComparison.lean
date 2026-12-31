import Mathlib
namespace V1Assembly
open scoped Classical
set_option maxHeartbeats 2000000
variable {k M V Z L : Type} [Field k] [Group M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module k Z] [AddCommGroup L] [Module k L]
  (ι : k ≃+* ℂ) (D : Subgroup M) (h : M → ℂ) (π : Representation ℂ M V)
  (E : Z →+ V) (u : Z) (A : Module.End k Z) (T S : Module.End k L)

def ordered {H : Type} [AddCommGroup H] [Module k H]
    (F : ℕ → Module.End k H) : ℕ → Module.End k H
  | 0 => 1
  | n+1 => F n * ordered F n

/-- Local correspondence inputs. The evaluation maps separate vectors, while
each coefficient fibre is transported one step at a time. -/
def LegComparison : Prop :=
  ∃ (X H C : Type) (_ : AddCommGroup H) (_ : Module k H)
    (_ : AddCommGroup C) (_ : Module k C) (_ : FiniteDimensional k C)
    (ev : X → Module.Dual k L) (ev' : X → Module.Dual ℂ V)
    (j : Z →ₗ[k] L) (R : Finset (M ⧸ D)) (shift : X → (M ⧸ D) → X)
    (n : ℕ) (cr : L →ₗ[k] H) (an : H →ₗ[k] L) (F : ℕ → Module.End k H)
    (U : (M ⧸ D) → ℕ → Module.End k C) (P : (M ⧸ D) → Module.End k C)
    (Q : ℕ → X → (M ⧸ D) → H →ₗ[k] Module.End k C),
    let r := fun a : M ⧸ D => Quotient.out a
    Function.Injective (fun y => fun x => ev x y) ∧
    Function.Injective (fun y => fun x => ev' x y) ∧
    (∀ y, j (A y) = T (j y)) ∧
    (∀ x y, ev' x (E y) = ι (ev x (j y))) ∧
    (∀ a, h (r a) ≠ 0 → a ∈ R) ∧
    (∀ x, ∀ a ∈ R, ev' x (π (r a) (E u)) = ι (ev (shift x a) (j u))) ∧
    (∀ x y, ev x (T y) = ∑ a ∈ R, ι.symm (h (r a)) * ev (shift x a) y) ∧
    (∀ y, S y = an (ordered F n (cr y))) ∧
    (∀ x, ∀ a ∈ R, ∀ y, Q 0 x a (cr y) = ev (shift x a) y • (1 : Module.End k C)) ∧
    (∀ i < n, ∀ x, ∀ a ∈ R, ∀ y, Q (i+1) x a (F i y) = U a i * Q i x a y) ∧
    (∀ x y, ev x (an y) = ∑ a ∈ R, LinearMap.trace k C (P a * Q n x a y)) ∧
    (∀ a ∈ R, ι (LinearMap.trace k C (P a * ordered (U a) n)) = h (r a))

theorem compareLeg (data : LegComparison ι D h π E u A T S) :
    T = S ∧ (∑ᶠ a : M ⧸ D, h (Quotient.out a) • π (Quotient.out a) (E u)) = E (A u) := by
  unfold LegComparison at data
  dsimp only at data
  obtain ⟨X,H,C,_,_,_,_,_,ev,ev',j,R,sh,n,cr,an,F,U,P,Q,inj,inj',jt,ej,supp,trans,hecke,
    exc,start,step,finish,tr⟩ := data
  constructor
  · apply LinearMap.ext
    intro y
    apply inj
    funext x
    change ev x (T y) = ev x (S y)
    rw [hecke,exc,finish]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have calcQ (m : ℕ) (hm : m ≤ n) :
        Q m x a (ordered F m (cr y)) = ev (sh x a) y • ordered (U a) m := by
      induction m with
      | zero => exact start x a ha y
      | succ m ih =>
        rw [ordered,mul_apply_eq_comp,step m hm x a ha,ih (by omega),ordered,mul_smul_comm]
    rw [calcQ n le_rfl,mul_smul_comm,map_smul,smul_eq_mul,← tr a ha,
      RingEquiv.symm_apply_apply,mul_comm]
  · rw [finsum_eq_sum_of_support_subset _ (s := R) (by
      intro a ha
      apply supp
      intro he
      exact ha (by simp [he]))]
    apply inj'
    funext x
    dsimp only
    rw [map_sum,ej,jt,hecke,map_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [map_smul,smul_eq_mul,trans x a ha,map_mul,RingEquiv.apply_symm_apply]
#print axioms compareLeg
end V1Assembly
