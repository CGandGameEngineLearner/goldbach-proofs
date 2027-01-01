import ExceptionalCriterion
namespace ResearchSupport.Defs.Ramanujan.C3
open Field IsLocalRing
variable {K F : Type} [Field K] [Field F]

theorem periodic_order (x : K) (n : ℕ) (hn : 1 < n) (hx : x ^ n = x) (he : x ≠ 0) :
    x ^ (n-1) = 1 := by
  apply mul_right_cancel₀ he
  rw [← pow_succ,Nat.sub_add_cancel hn.le,hx,one_mul]

theorem periodic_mem (A : ValuationSubring K) (x : K) (n : ℕ) (hn : 1 < n) (hx : x ^ n = x) :
    x ∈ A := by
  by_contra he
  have h : x ≠ 0 := fun h => he (h.symm ▸ A.zero_mem)
  have eq : (x⁻¹)^(n-2) = x := by
    apply mul_right_cancel₀ (inv_ne_zero h)
    rw [← pow_succ,show n-2+1=n-1 by omega,inv_pow,periodic_order x n hn hx h,
      inv_one,mul_inv_cancel₀ h]
  exact he (eq ▸ A.pow_mem ((A.mem_or_inv_mem _).resolve_left he) (n-2))

theorem periodic_zero (A : ValuationSubring K) (x : A) (n : ℕ) (hn : 1 < n)
    (hx : (x.val)^n = x.val) (hr : residue A x = 0) : x.val = 0 := by
  by_contra h
  have e : x ^ (n-1) = 1 := Subtype.ext (periodic_order x.val n hn hx h)
  have u := congrArg (residue A) e
  rw [map_pow,hr,zero_pow (by omega),map_one] at u
  exact zero_ne_one u

abbrev galAct (g : absoluteGaloisGroup F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := g

theorem constant_frob {v : Ramanujan.Place F} (p : PlaceLift v)
    (q n : ℕ) [ExpChar (AlgebraicClosure F) q] (hn : 1 < q ^ n)
    (x : AlgebraicClosure F) (hx : x ^ (q^n) = x) :
    galAct (p.toGlobal p.frame.frob)⁻¹ x = x ^ Nat.card (ResidueField v.val) := by
  let a : p.A := ⟨x,periodic_mem p.A x _ hn hx⟩
  let y := p.frob⁻¹ • a
  let d := Nat.card (ResidueField v.val)
  have e : residue p.A y = residue p.A (a ^ d) := by
    rw [map_pow]
    exact p.geometric (residue p.A a)
  apply sub_eq_zero.mp
  apply periodic_zero p.A (y - a^d) (q^n) hn
  · change (galAct (p.toGlobal p.frame.frob)⁻¹ x - x^d)^(q^n) = _
    rw [sub_pow_expChar_pow,← map_pow,hx,← pow_mul,mul_comm d,pow_mul,hx]
    rfl
  · rw [map_sub,e,sub_self]
