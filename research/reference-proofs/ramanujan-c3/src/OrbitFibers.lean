import OrbitNontrivial
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

open scoped Classical
variable {Q : QuasiSplitModel F n} {D R P : GroupModel F n}

variable {E : Type} [Field E] [Algebra (RatFunc k) E] [FunctionField k E]

variable (A : OrbitChart k Q U E)

def RespectsPlaces (below : Ramanujan.Place E → Ramanujan.Place F) : Prop :=
  ∀ (i : Ramanujan.Place F) (x y : Adeles E), (∀ w, below w = i → x w = y w) →
    ∃ d : A.derived.localPoints i, A.lift x i = A.lift y i * localMap A.comm.1 i d

theorem lift_zero (i : Ramanujan.Place F) :
    ∃ d : A.derived.localPoints i, A.lift 0 i = localMap A.comm.1 i d := by
  obtain ⟨d,hd⟩ := A.add 0 0
  rw [zero_add,mul_assoc] at hd
  have he : A.lift 0 * adelicMap A.comm.1 d = 1 :=
    mul_left_cancel (hd.symm.trans (mul_one _).symm)
  have e := eq_inv_of_mul_eq_one_left he
  rw [← map_inv] at e
  exact ⟨(d⁻¹) i,congrArg (fun x : U.adelic => x i) e⟩

theorem fiber_coordinate {below : Ramanujan.Place E → Ramanujan.Place F}
    (hl : RespectsPlaces A below) (w : Ramanujan.Place E) :
    Coordinate A (below w) w (fun t => A.lift (singleLocal w t) (below w)) := by
  constructor
  · intro t i hi
    obtain ⟨d,hd⟩ := hl i (singleLocal w t) 0 (by
      intro j hj
      exact singleLocal_other w t (by rintro rfl; exact hi hj.symm))
    obtain ⟨z,hz⟩ := lift_zero A i
    exact ⟨z*d,by rw [map_mul,hd,hz]⟩
  · intro t
    exact ⟨1,by rw [map_one,mul_one]⟩
