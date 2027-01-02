import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHullGenerate
namespace LiuGlobalTransfer.Parabolic.Hull
open ICv
set_option maxHeartbeats 5000000
variable {n : ℕ} {B : Type} [Field B] (p : ℕ) [Fact p.Prime] [CharP B p]
theorem powerTest (x : U n B) (m : ℕ) :
    (x.val - 1)^(p^m) = 0 ↔ x^(p^m) = 1 := by
  have poly := sub_pow_expChar_pow (Polynomial.X : Polynomial B) 1 m (p:=p)
  have h := congrArg (Polynomial.aeval x.val) poly
  simp only [map_pow,map_sub,Polynomial.aeval_X,map_one,one_pow] at h
  rw [h,sub_eq_zero]
  have e : (x^(p^m)).val=x.val^(p^m) := map_pow (Units.coeHom _) x _
  rw [← e]
  exact ⟨fun he => Units.ext he,fun he => by rw [he];rfl⟩

theorem unipotentP (x : U n B) : (x.val-1)^n=0 ↔ ∃ m : ℕ, x^(p^m) = 1 := by
  constructor
  · intro h
    refine ⟨n,(powerTest p x n).mp ?_⟩
    have hn := Nat.lt_pow_self (n:=n) (Fact.out : p.Prime).one_lt
    rw [← Nat.add_sub_of_le hn.le,pow_add,h,zero_mul]
  rintro ⟨m,h⟩
  let t := x.val-1
  have hp : IsNilpotent t.toLin' := by
    exact ⟨p^m,by rw [← Matrix.toLin'_pow,show t^(p^m)=0 from (powerTest p x m).mpr h,map_zero]⟩
  have he := LinearMap.aeval_self_charpoly t.toLin'
  rw [hp.charpoly_eq_X_pow_finrank,map_pow,Polynomial.aeval_X] at he
  change t^n=0
  apply Matrix.toLin'.injective
  simpa only [Matrix.toLin'_pow,map_zero,Module.finrank_pi,Fintype.card_fin] using he

variable (Q : Subgroup (U n B))
include p in
theorem joinUnipotent : ∀ x ∈ join Q, (x.val-1)^n=0 := by
  intro x hx
  apply (unipotentP p x).mpr
  change x ∈ Submonoid.closure (members Q) at hx
  induction hx using Submonoid.closure_induction_left with
  | one => exact ⟨0,one_pow _⟩
  | mul_left a ha b hb ih =>
    obtain ⟨N,c,ma⟩ := ha
    obtain ⟨m,hm⟩ := ih
    have qb : b ∈ Q := le Q hb

    have aux (i : ℕ) : (a*b)^i*(b^i)⁻¹ ∈ N := by
      induction i with
      | zero => simp
      | succ i prev =>
        rw [pow_succ' (a*b),pow_succ' b,
          show a*b*(a*b)^i*(b*b^i)⁻¹ = a*(b*((a*b)^i*(b^i)⁻¹)*b⁻¹) by group]
        exact N.mul_mem ma (c.2.2.2.1 _ qb _ prev)
    have t := aux (p^m)
    rw [hm,inv_one,mul_one] at t
    obtain ⟨l,hl⟩ := (unipotentP p _).mp (c.2.2.2.2 _ t)
    exact ⟨m+l,by rw [pow_add,pow_mul];exact hl⟩

include p in
theorem largest (cl : Closed Q) :
    ∃ N, Candidate Q N ∧ ∀ H, Candidate Q H → H ≤ N := by
  refine ⟨close (join Q),⟨close_le (le Q) cl,closed _,close_irr _ (irr Q),
    close_normal (normal Q),close_unip _ (joinUnipotent p Q)⟩,?_⟩
  exact fun H h _ hx => incl (into Q h hx)
#print axioms largest
end LiuGlobalTransfer.Parabolic.Hull
