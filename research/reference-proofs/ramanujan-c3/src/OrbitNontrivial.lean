import OrbitCharacter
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

variable {v : Ramanujan.Place F} {w : Ramanujan.Place E}

structure Coordinate (A : OrbitChart k Q U E) (v : Ramanujan.Place F)
    (w : Ramanujan.Place E) (u : LocalField w → U.localPoints v) : Prop where
  supported : ∀ t, Supported A.comm v (A.lift (singleLocal w t))
  represents : ∀ t, ∃ d : A.derived.localPoints v,
    A.lift (singleLocal w t) v = u t * localMap A.comm.1 v d

theorem read_coordinate (hr : RegularCharacter Q U ψ)
    {A : OrbitChart k Q U E} {u : LocalField w → U.localPoints v} (hu : Coordinate A v w u)
    (t : LocalField w) : component v ψ (u t) = ψ (A.lift (singleLocal w t)) := by
  obtain ⟨d,hd⟩ := hu.represents t
  rw [supported_eval hr (hu.supported t),hd,map_mul,component_inclusion,
    trivial_derived hr A.comm,mul_one]

def TestsAllOrbits (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (v : Ramanujan.Place F) (χ : U.localPoints v →* ℂˣ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E]
    (A : OrbitChart k Q U E) (w : Ramanujan.Place E) (u : LocalField w → U.localPoints v),
    Coordinate A v w u → (∀ x y, χ (u (x + y)) = χ (u x) * χ (u y)) ∧ ∃ t, χ (u t) ≠ 1

theorem test_all (hr : RegularCharacter Q U ψ) (hd : (U.diagonal k).range ≤ ψ.ker)
    (v : Ramanujan.Place F) : TestsAllOrbits k Q v (component v ψ) := by
  intro E _ _ _ A w u hu
  constructor
  · intro x y
    simp only [read_coordinate hr hu,map_add]
    exact (read_mod hr (A.add _ _)).trans (map_mul ψ _ _)
  obtain ⟨t,ht⟩ := A.every_place hr hd w
  exact ⟨t,by rwa [read_coordinate hr hu]⟩
