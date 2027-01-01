import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Defs
namespace BR
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

theorem Emul (a b i j : Fin m) : E (R:=R) a b * E i j = if b=i then E a j else 0 := by
  by_cases h : b = i
  · subst i; simp [E]
  · rw [if_neg h]
    unfold E
    exact Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem Pprod (i j a b : Fin m) : P (R:=R) i j * P a b = 0 := by
  simp [P,fromBlocks_multiply]

theorem Nprod (i j a b : Fin m) : N (R:=R) i j * N a b = 0 := by
  simp [N,fromBlocks_multiply]

theorem Psq (i j : Fin m) : P (R:=R) i j * P i j = 0 := Pprod _ _ _ _
theorem Nsq (i j : Fin m) : N (R:=R) i j * N i j = 0 := Nprod _ _ _ _
theorem Asq (i j : Fin m) (hij : i < j) : A (R:=R) i j * A i j = 0 := by
  simp [A,fromBlocks_multiply,Emul,hij.ne,hij.ne']

theorem Pneg (i j : Fin m) : P (R:=R) i j = -P j i := by simp [P,fromBlocks_neg]
theorem Nneg (i j : Fin m) : N (R:=R) i j = -N j i := by simp [N,fromBlocks_neg]
theorem Pdiag (i : Fin m) : P (R:=R) i i = 0 := by simp [P]
theorem Ndiag (i : Fin m) : N (R:=R) i i = 0 := by simp [N]

theorem commAux (U V D : M m R) (s t : R) (x y : G m R)
    (hx : x.val = 1 + s • U) (hy : y.val = 1 + t • V)
    (hd : U*V-V*U = D) (hU : D * U = 0) (hV : D * V = 0) :
    (x*y*x⁻¹*y⁻¹).val = 1 + (s*t) • D := by
  have dx : D * x.val = D := by rw [hx,mul_add,mul_one,Matrix.mul_smul,hU,smul_zero,add_zero]
  have dy : D * y.val = D := by rw [hy,mul_add,mul_one,Matrix.mul_smul,hV,smul_zero,add_zero]
  have h : x.val*y.val = (1 + (s*t) • D)*y.val*x.val := by
    rw [add_mul (1 : M m R) _,one_mul,add_mul,Matrix.smul_mul,dy,Matrix.smul_mul,dx]
    rw [hx,hy,← hd,smul_sub]
    simp only [mul_add,add_mul,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm t s]
    abel
  simp only [Units.val_mul]
  rw [h,Matrix.mul_assoc _ x.val,Units.mul_inv,mul_one,Matrix.mul_assoc,Units.mul_inv,mul_one]

theorem PP (i j a b : Fin m) (hij : i < j) (hab : a < b) (s t : R) (x y : G m R)
    (hx : x.val = 1 + s • P i j) (hy : y.val = 1 + t • P a b) : (x*y*x⁻¹*y⁻¹).val = 1 := by
  simpa using commAux _ _ 0 s t x y hx hy (by simp [Pprod]) (zero_mul _) (zero_mul _)

theorem NN (i j a b : Fin m) (hij : i < j) (hab : a < b) (s t : R) (x y : G m R)
    (hx : x.val = 1 + s • N i j) (hy : y.val = 1 + t • N a b) : (x*y*x⁻¹*y⁻¹).val = 1 := by
  simpa using commAux _ _ 0 s t x y hx hy (by simp [Nprod]) (zero_mul _) (zero_mul _)

end BR
