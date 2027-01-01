import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.CommBase
namespace BR
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

set_option maxHeartbeats 400000 in
theorem PN (i j a b : Fin m) (hij : i < j) (hab : a < b) (hne : (i,j) ≠ (a,b))
    (s t : R) (x y : G m R) (hx : x.val = 1 + s • P i j) (hy : y.val = 1 + t • N a b) :
    (x*y*x⁻¹*y⁻¹).val = 1 + (s*t) • (if j=b then A i a else if j=a then -A i b
      else if i=b then -A j a else if i=a then A j b else 0) := by
  by_cases hjb : j=b
  · subst b
    have h : i ≠ a := fun e => hne (Prod.ext e rfl)
    rw [if_pos rfl]
    apply commAux _ _ _ _ _ _ _ hx hy <;>
      simp [P,N,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,
        sub_eq_add_neg,add_mul,mul_add,hij.ne,hij.ne',hab.ne,hab.ne',h,Ne.symm h]
  rw [if_neg hjb]
  by_cases hja : j=a
  · subst a
    have h := (hij.trans hab).ne
    rw [if_pos rfl]
    apply commAux _ _ _ _ _ _ _ hx hy <;>
      simp [P,N,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,
        sub_eq_add_neg,add_mul,mul_add,hij.ne,hij.ne',hab.ne,hab.ne',h,Ne.symm h]
  rw [if_neg hja]
  by_cases hib : i=b
  · subst b
    have h := (hab.trans hij).ne
    rw [if_pos rfl]
    apply commAux _ _ _ _ _ _ _ hx hy <;>
      simp [P,N,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,
        sub_eq_add_neg,add_mul,mul_add,hij.ne,hij.ne',hab.ne,hab.ne',h,Ne.symm h]
  rw [if_neg hib]
  by_cases hia : i=a
  · subst a
    rw [if_pos rfl]
    apply commAux _ _ _ _ _ _ _ hx hy <;>
      simp [P,N,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,
        sub_eq_add_neg,add_mul,mul_add,hij.ne,hij.ne',hab.ne,hab.ne',hjb,Ne.symm hjb]
  rw [if_neg hia]
  apply commAux _ _ _ _ _ _ _ hx hy <;>
    simp [P,N,fromBlocks_multiply,Emul,sub_mul,mul_sub,hjb,hja,hib,hia,
      Ne.symm hjb,Ne.symm hja,Ne.symm hib,Ne.symm hia]

end BR
