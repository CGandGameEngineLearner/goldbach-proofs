import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.CommBase
namespace BR
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

set_option maxHeartbeats 400000 in
theorem PA (i j a b : Fin m) (hij : i < j) (hab : a < b) (s t : R) (x y : G m R)
    (hx : x.val = 1 + s • P i j) (hy : y.val = 1 + t • A a b) :
    (x*y*x⁻¹*y⁻¹).val = 1 + (s*t) • (if b=i then -P a j else if b=j then P a i else 0) := by
  apply commAux _ _ _ _ _ _ _ hx hy
  · split
    · subst b
      simp [P,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,hij.ne,hij.ne',
        sub_eq_add_neg,add_mul,mul_add,add_comm]
    · split
      · subst b
        simp [P,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,hij.ne,hij.ne',
          sub_eq_add_neg,add_mul,mul_add,add_comm]
      · rename_i h₁ h₂
        simp [P,A,fromBlocks_multiply,Emul,h₁,h₂,Ne.symm h₁,Ne.symm h₂,mul_sub,sub_mul]
  · split_ifs <;> simp [Pprod]
  · split
    · subst b
      simp [P,A,fromBlocks_multiply,Emul,hij.ne,hij.ne',hab.ne,hab.ne',mul_sub,sub_mul]
    · split
      · subst b
        simp [P,A,fromBlocks_multiply,Emul,hij.ne,hij.ne',hab.ne,hab.ne',mul_sub,sub_mul]
      · exact zero_mul _

set_option maxHeartbeats 400000 in
theorem NA (i j a b : Fin m) (hij : i < j) (hab : a < b) (s t : R) (x y : G m R)
    (hx : x.val = 1 + s • N i j) (hy : y.val = 1 + t • A a b) :
    (x*y*x⁻¹*y⁻¹).val = 1 + (s*t) • (if a=i then N b j else if a=j then -N b i else 0) := by
  apply commAux _ _ _ _ _ _ _ hx hy
  · split
    · subst a
      simp [N,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,hij.ne,hij.ne',
        sub_eq_add_neg,add_mul,mul_add,add_comm]
    · split
      · subst a
        simp [N,A,fromBlocks_multiply,fromBlocks_add,fromBlocks_neg,Emul,hij.ne,hij.ne',
          sub_eq_add_neg,add_mul,mul_add,add_comm]
      · rename_i h₁ h₂
        simp [N,A,fromBlocks_multiply,Emul,h₁,h₂,Ne.symm h₁,Ne.symm h₂,mul_sub,sub_mul]
  · split_ifs <;> simp [Nprod]
  · split
    · subst a
      simp [N,A,fromBlocks_multiply,Emul,hij.ne,hij.ne',hab.ne,hab.ne',mul_sub,sub_mul]
    · split
      · subst a
        simp [N,A,fromBlocks_multiply,Emul,hij.ne,hij.ne',hab.ne,hab.ne',mul_sub,sub_mul]
      · exact zero_mul _

end BR
