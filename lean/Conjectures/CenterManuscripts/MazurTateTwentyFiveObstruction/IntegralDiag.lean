import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.DiagramMap
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Newton
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Monic

namespace M25

open Polynomial PadicInt

section
variable {R S : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field S] [Algebra R S] [IsFractionRing R S]

private theorem quadratic (a b : R) (x : S)
    (h : x^2 + algebraMap R S a*x + algebraMap R S b = 0) :
    ∃ y : R, algebraMap R S y = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^2+C a*X+C b,by monicity!,?_⟩
  rw [← aeval_def]
  simpa only [map_add,map_mul,map_pow,aeval_C,aeval_X] using h

private theorem quartic (a b c d : R) (x : S)
    (h : x^4 + algebraMap R S a*x^3 + algebraMap R S b*x^2 +
      algebraMap R S c*x + algebraMap R S d = 0) :
    ∃ y : R, algebraMap R S y = x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X^4+C a*X^3+C b*X^2+C c*X+C d,by monicity!,?_⟩
  rw [← aeval_def]
  simpa only [map_add,map_mul,map_pow,aeval_C,aeval_X] using h

private theorem ordinate {c x : R} {y : S}
    (h : On (algebraMap R S c) (algebraMap R S x) y) :
    ∃ a : R, algebraMap R S a = y := by
  apply quadratic ((1-c)*x-c) (c*x^2-x^3)
  unfold On at h
  simp only [map_sub,map_one,map_mul,map_pow]
  linear_combination h

private theorem abscissa {c r : R} {u : S}
    (h : algebraMap R S r * discr (algebraMap R S c) u =
      cross (algebraMap R S c) u u) :
    ∃ a : R, algebraMap R S a = u := by
  apply quartic (-4*r) (-(c^2-c)-(c^2-6*c+1)*r) (-(2*c^2)-2*(c^2-c)*r) (c^3-c^2*r)
  unfold discr cross at h
  simp only [map_mul,map_sub,map_neg,map_pow,map_one,map_add,map_ofNat]
  linear_combination -h

private theorem direction {c x u : R} {m d : S}
    (h : Meet (algebraMap R S c) (algebraMap R S x) (algebraMap R S x)
      (algebraMap R S u) m d) :
    ∃ a : R, algebraMap R S a = m := by
  apply quadratic (1-c) (c-x-x-u)
  simp only [map_one,map_sub]
  linear_combination -h.sum

end

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev emb (p : ℕ) [Fact p.Prime] := algebraMap ℤ_[p] ℚ_[p]

theorem emb_inj : Function.Injective (emb p) := IsFractionRing.injective _ _

theorem integral_diagram {c k : ℤ_[p]} {x y u v r s m n l : ℚ_[p]}
    (hc : toZMod c ≠ 0) (hp : phi (emb p c) x = 0)
    (h : Diagram (emb p c) x y u v r s m n l)
    (hk : RootEq (emb p c) x y u v r m n (emb p k)) :
    ∃ x y u v r s m n l : ℤ_[p], Diagram c x y u v r s m n l ∧
      RootEq c x y u v r m n k ∧ phi c x = 0 := by
  obtain ⟨X,rfl⟩ := lift_phi c x hp
  have hX : phi c X = 0 := by
    apply emb_inj
    rw [map_phi, hp, map_zero]
  have hu : IsUnit X := by
    apply residue_unit
    intro h0
    have h1 := congrArg toZMod hX
    rw [map_phi,h0,phi_at_zero,map_zero] at h1
    exact pow_ne_zero _ hc h1
  obtain ⟨Y,rfl⟩ := ordinate h.on1
  obtain ⟨a,ha⟩ := hu.dvd (a := Y-c)
  have hl : l = emb p a := by
    apply mul_right_cancel₀ (show emb p X ≠ 0 from (hu.map _).ne_zero)
    have hh := congrArg (emb p) ha
    rw [map_sub,map_mul] at hh
    linear_combination hh - h.line1
  subst l
  let R := a^2+(1-c)*a+c-X
  have hr : r = emb p R := by
    unfold R
    simp only [map_sub,map_add,map_pow,map_mul,map_one]
    linear_combination h.add4.sum
  subst r
  have hs : s = emb p (a*R+c) := by rw [map_add,map_mul]; exact h.line4
  subst s
  obtain ⟨U,rfl⟩ := abscissa h.dup2
  obtain ⟨V,rfl⟩ := ordinate h.on2
  obtain ⟨M,rfl⟩ := direction h.add1
  obtain ⟨N,rfl⟩ := direction h.add2
  exact ⟨X,Y,U,V,R,a*R+c,M,N,a,Diagram.of_map (emb p) emb_inj h,
    RootEq.of_map (emb p) emb_inj hk,hX⟩

end M25
