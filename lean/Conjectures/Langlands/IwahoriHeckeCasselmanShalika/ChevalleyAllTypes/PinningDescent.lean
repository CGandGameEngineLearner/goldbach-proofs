import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.SteinbergGroup
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Units.Defs

namespace LanglandsGroups.ChevalleyAllTypes.Table

variable {I R : Type*} [CommRing R] (D : Table I)

/-- A simply laced two-step string. The two nonzero leading signs are +1.
The four list equations are local data, not conjugation assumptions. -/
theorem weyl_string (a b c : I)
    (hab : a ≠ b) (hnb : D.opp a ≠ b) (hac : a ≠ c) (hnc : D.opp a ≠ c)
    (hop : D.opp (D.opp a) = a)
    (ab : D.terms a b = [⟨c,1,1,1,by decide,by decide⟩])
    (nc : D.terms (D.opp a) c = [⟨b,1,1,1,by decide,by decide⟩])
    (nb : D.terms (D.opp a) b = []) (ac : D.terms a c = [])
    (hbc : b ≠ c) (hbc' : D.opp b ≠ c) (bc : D.terms b c = [])
    (u : Rˣ) (t : R) :
    MulAut.conj (D.w a u) (D.x b t) = D.x c ((u:R)*t) := by
  have act (i j : I) (e : i ≠ j) (e' : D.opp i ≠ j) (s r : R) :
      MulAut.conj (D.x i s) (D.x j r) = rhs D.x s r (D.terms i j) * D.x j r := by
    rw [← D.relations.chevall i j e e', comm, MulAut.conj_apply]
    group
  have move := D.relations.chevall b c hbc hbc' (-t) ((u:R)*t)
  simp only [bc,rhs,List.map_nil,List.prod_nil,comm] at move
  have commute : D.x b (-t) * D.x c ((u:R)*t) = D.x c ((u:R)*t) * D.x b (-t) := by
    rw [← mul_inv_eq_one, mul_inv_rev, ← mul_assoc]
    exact move
  have cancel : (-(↑(u⁻¹) : R)) * ((u:R) * t) = -t := by
    rw [neg_mul, ← mul_assoc, Units.inv_mul, one_mul]
  rw [w,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,act a b hab hnb,ab]
  simp only [rhs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil, Int.cast_one,
    pow_one, one_mul, mul_one]
  rw [map_mul,act _ c hnc (by rwa [hop]),act _ b hnb (by rwa [hop]),nc,nb]
  simp only [rhs,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil, Int.cast_one,
    pow_one, one_mul, mul_one,cancel]
  rw [commute,mul_assoc,← D.relations.add,neg_add_cancel,x_zero,mul_one,act a c hac hnc,ac]
  simp [rhs]

/-- Transport along a reflected root. Here n is the weight of the target,
hence minus the weight of the source. Only the sign at parameter one enters. -/
theorem torus_of_weyl (a b c : I) (n : ℤ) (e : R) (he : e * e = 1)
    (hw : ∀ (u : Rˣ) (t : R), MulAut.conj (D.w a u) (D.x c t) =
      D.x b (e * (↑(u^n) : R) * t)) (u : Rˣ) (t : R) :
    MulAut.conj (D.torus a u) (D.x b t) = D.x b ((↑(u^n) : R) * t) := by
  have h := hw 1 (e*t)
  rw [one_zpow,Units.val_one,mul_one,← mul_assoc,he,one_mul] at h
  rw [torus,map_mul,map_inv,MulAut.mul_apply,← h, MulAut.inv_apply_self, hw]
  congr 1
  calc
    _ = (e * e) * ((↑(u^n) : R) * t) := by ring
    _ = _ := by rw [he,one_mul]

/-- Generatorwise weights suffice for centrality in the universal group. -/
theorem symbol_central (a : I) (n : I → ℤ)
    (ht : ∀ (b : I) (u : Rˣ) (t : R), MulAut.conj (D.torus a u) (D.x b t) =
      D.x b ((↑(u^n b) : R) * t)) (u v : Rˣ) (g : D.St R) :
    D.symbol a u v * g = g * D.symbol a u v := by
  have h : MulAut.conj (D.torus a u * D.torus a v) = MulAut.conj (D.torus a (u*v)) := by
    have eq : (MulAut.conj (D.torus a u * D.torus a v)).toMonoidHom =
        (MulAut.conj (D.torus a (u*v))).toMonoidHom := by
      apply unique
      intro b t
      simp only [MulEquiv.coe_toMonoidHom,map_mul,MulAut.mul_apply,ht,mul_zpow,
        Units.val_mul,mul_assoc]
    exact MulEquiv.toMonoidHom_injective eq
  have trivial : MulAut.conj (D.symbol a u v) = 1 := by
    rw [symbol,map_mul,h,map_inv,mul_inv_cancel]
  have e := DFunLike.congr_fun trivial g
  change D.symbol a u v * g * (D.symbol a u v)⁻¹ = g at e
  exact mul_inv_eq_iff_eq_mul.mp e

end LanglandsGroups.ChevalleyAllTypes.Table
