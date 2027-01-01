
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.TreeCounts
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Local
open Matrix RegularElement

variable {F : Type} [Field F] {E : UnramifiedQuad F}

def Integral (E : UnramifiedQuad F) (a : F) := a = 0 ∨ 0 ≤ E.v a

/-- Extra valuation-ring laws used to identify the tree count with a
Cartan double-coset test. -/
structure IntegralModel (z : RegularElement E) : Prop where
  sum : ∀ a b, Integral E a → Integral E b → Integral E (a+b)
  neg : ∀ a, Integral E a → Integral E (-a)
  c : Integral E E.c
  d : Integral E E.d
  a : Integral E z.a

theorem Integral.mul {a b : F} (x : Integral E a) (y : Integral E b) : Integral E (a*b) := by
  by_cases ha : a = 0
  · exact Or.inl (by rw [ha,zero_mul])
  by_cases hb : b = 0
  · exact Or.inl (by rw [hb,mul_zero])
  right
  rw [E.add _ _ ha hb]
  exact add_nonneg (x.resolve_left ha) (y.resolve_left hb)

theorem uniform_integral (E : UnramifiedQuad F) (r : ℕ) :
    Integral E (↑(E.pi^r) : F) := by
  right
  simpa only [zpow_natCast] using (E.v_pow r).symm ▸ (show 0 ≤ (r:ℤ) by omega)

variable (z : RegularElement E)

def lattice (x y u v t : F) : Matrix (Fin 2) (Fin 2) F := !![x,t*u;y,t*v]

def dual (x y u v t : F) : Matrix (Fin 2) (Fin 2) F := !![v,-u;-y/t,x/t]

theorem inverse {x y u v t : F} (h : x*v-y*u = 1) (ht : t ≠ 0) :
    dual x y u v t * lattice x y u v t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dual,lattice] <;> field_simp <;> first | solve | linear_combination h | ring

theorem volume {x y u v t : F} (h : x*v-y*u = 1) :
    (lattice x y u v t).det = t := by
  simp [lattice,det_fin_two]
  linear_combination t*h

def transformed (x y u v t : F) :=
  dual x y u v t * mult E.c E.d z.a z.b * lattice x y u v t

theorem entries (x y u v t : F) (ht : t ≠ 0) :
    transformed z x y u v t =
      !![v*(z.a*x + (-(E.d*z.b))*y) + (-u)*(z.b*x + (z.a+E.c*z.b)*y),
        t*(v*(z.a*u + (-(E.d*z.b))*v) + (-u)*(z.b*u + (z.a+E.c*z.b)*v));
        z.wedge x y / t,
        (-y)*(z.a*u + (-(E.d*z.b))*v) + x*(z.b*u + (z.a+E.c*z.b)*v)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transformed,dual,lattice,mult,wedge] <;> field_simp <;> ring

def bounded (E : UnramifiedQuad F) (m : ℕ) (A : Matrix (Fin 2) (Fin 2) F) :=
  ∀ i j, Integral E ((↑(E.pi^m) : F) * A i j)

theorem bound_iff (R : IntegralModel z) (r m : ℕ) {x y u v : F}
    (h : Primitive E.v x y) (hu : Integral E u) (hv : Integral E v) :
    bounded E m (transformed z x y u v (E.pi^r : Fˣ)) ↔ r ≤ z.k + m := by
  have xy : Integral E x ∧ Integral E y := by
    rcases h with a | b
    · exact ⟨Or.inr (le_of_eq a.2.1.symm),a.2.2⟩
    · exact ⟨b.2.2,Or.inr (le_of_eq b.2.1.symm)⟩
  obtain ⟨hx,hy⟩ := xy
  have hb : Integral E z.b := Or.inr (by rw [z.conductor]; omega)
  have ht := (E.pi^r).ne_zero
  obtain ⟨hn,he⟩ := z.wedge_depth h
  have low : Integral E ((↑(E.pi^m) : F) * (z.wedge x y / (↑(E.pi^r) : F))) ↔ r ≤ z.k+m := by
    have ne := div_ne_zero hn ht
    have vr : E.v (↑(E.pi^r)) = r := by simpa only [zpow_natCast] using E.v_pow r
    have vm : E.v (↑(E.pi^m)) = m := by simpa only [zpow_natCast] using E.v_pow m
    unfold Integral
    rw [E.add _ _ (E.pi^m).ne_zero ne, E.v_div hn ht,he,vm,vr]
    simp only [mul_ne_zero (E.pi^m).ne_zero ne, false_or]
    omega
  rw [entries _ _ _ _ _ _ ht]
  constructor
  · exact fun b => low.mp (b 1 0)
  · intro e i j
    have hp := uniform_integral E m
    have ht' := uniform_integral E r
    fin_cases i <;> fin_cases j
    · exact hp.mul (R.sum _ _ (hv.mul (R.sum _ _ (R.a.mul hx) ((R.neg _ (R.d.mul hb)).mul hy)))
        ((R.neg _ hu).mul (R.sum _ _ (hb.mul hx) ((R.sum _ _ R.a (R.c.mul hb)).mul hy))))
    · exact hp.mul (ht'.mul (R.sum _ _ (hv.mul (R.sum _ _ (R.a.mul hu)
        ((R.neg _ (R.d.mul hb)).mul hv))) ((R.neg _ hu).mul
          (R.sum _ _ (hb.mul hu) ((R.sum _ _ R.a (R.c.mul hb)).mul hv)))))
    · exact low.mpr e
    · exact hp.mul (R.sum _ _ ((R.neg _ hy).mul (R.sum _ _ (R.a.mul hu)
        ((R.neg _ (R.d.mul hb)).mul hv))) (hx.mul
          (R.sum _ _ (hb.mul hu) ((R.sum _ _ R.a (R.c.mul hb)).mul hv))))

end Local

end LanglandsGroups.EndoscopyLGroup
