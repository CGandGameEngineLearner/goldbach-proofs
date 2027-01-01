import Absolute181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

def raise (n : ℕ) : (Y →ᵇ K) →+* (Y →ᵇ K) where
  toFun f := f ^ p ^ n
  map_one' := one_pow _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  map_mul' _ _ := mul_pow _ _ _
  map_add' f g := by
    ext y
    simp only [pow_apply,add_apply,add_pow_expChar_pow]

variable (S : Subring (Y →ᵇ K))
def rootsAt (n : ℕ) := S.comap (raise p n)

theorem roots_mono : Monotone (rootsAt p S) := by
  intro m n h f hf
  change f ^ p ^ m ∈ S at hf
  change f ^ p ^ n ∈ S
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_mul]
  exact S.pow_mem hf _

def perfectClosure := (⨆ n, rootsAt p S n).topologicalClosure

theorem descends (hc : IsClosed (S : Set (Y →ᵇ K))) (e : Y →ᵇ K)
    (he : IsIdempotentElem e) (hm : e ∈ perfectClosure p S) : e ∈ S := by
  have closed (n : ℕ) : IsClosed (rootsAt p S n : Set (Y →ᵇ K)) :=
    hc.preimage (continuous_id.pow (p^n))
  change e ∈ closure ((⨆ n, rootsAt p S n : Subring (Y →ᵇ K)) : Set (Y →ᵇ K)) at hm
  rw [Subring.coe_iSup_of_directed (roots_mono p S).directed_le] at hm
  obtain ⟨n,hn⟩ := relative_descent _ closed e hm he
  change e ^ p ^ n ∈ S at hn
  obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  rwa [h,he.pow_succ_eq] at hn
#print axioms descends
