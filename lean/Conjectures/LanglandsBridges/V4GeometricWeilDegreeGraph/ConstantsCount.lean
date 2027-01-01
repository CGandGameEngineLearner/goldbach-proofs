import Mathlib

namespace DG

open Polynomial

theorem polySep (k L : Type) [Field k] [Finite k] [Field L] [Algebra k L]
    (b : ℕ) (hb : 0 < b) : (X ^ (Nat.card k ^ b) - X : Polynomial L).Separable := by
  classical
  letI := Fintype.ofFinite k
  have h : (Nat.card k : k) = 0 := by rw [Nat.card_eq_fintype_card]; simp
  apply galois_poly_separable (ringChar L)
  apply (CharP.cast_eq_zero_iff L (ringChar L) _).mp
  rw [Nat.cast_pow, ← map_natCast (algebraMap k L), h, map_zero, zero_pow hb.ne']

theorem count (k E : Type) [Field k] [Finite k] [Field E] [IsAlgClosed E] [Algebra k E]
    (b : ℕ) (hb : 0 < b) : Nat.card {x : E // x ^ (Nat.card k ^ b) = x} = Nat.card k ^ b := by
  classical
  let f : Polynomial k := X ^ (Nat.card k ^ b) - X
  have hq : 1 < Nat.card k ^ b := Nat.one_lt_pow hb.ne' Finite.one_lt_card
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero hq
  have hs : f.Separable := polySep k k b hb
  have he : {x : E | x ^ (Nat.card k ^ b) = x} = f.rootSet E := by
    ext x
    rw [mem_rootSet_of_ne hf]
    simp only [Set.mem_setOf_eq,f,map_sub,map_pow,aeval_X,sub_eq_zero]
  change Nat.card ↥{x : E | x ^ (Nat.card k ^ b) = x} = _
  rw [he,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
  exact natDegree_X_pow_sub_X hq

end DG
