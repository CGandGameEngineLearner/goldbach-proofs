import SectionDefect
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

structure Coordinates (below : Ramanujan.Place E → Ramanujan.Place F) (d : ℕ) where
  base : E → Fin d → F
  read : ∀ v, Block below v →+ (Fin d → LocalField v)
  continuous : ∀ v, Continuous (read v)
  diagonal : ∀ a v, read v (fun w => embedLocal w.val a) = diagonalVector v (base a)
  integral : ∀ᶠ v in cofinite, ∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) →
    ∀ i, read v x i ∈ LocalIntegers v

variable (s : PolySection U d) (c : Coordinates below d)

variable (k) in
def polynomialBlocks : BlockMap below U where
  atV v x := s.realize v (c.read v x)
  continuous v := (s.realize_continuous v).comp (c.continuous v)
  integral := by
    filter_upwards [s.realize_integral (k := k),c.integral] with v hv hc x hx
    exact hv _ (hc x hx)

structure RadicalData (Q : QuasiSplitModel F n) (U : GroupModel F n) where
  parabolic : GroupModel F n
  proper : IsProperParabolic Q parabolic
  standard : Q.borel.geom ≤ parabolic.geom
  radical : GroupModel F n
  unipotent : IsUnipotentRadicalOf radical.geom parabolic.geom
  inside : radical.geom ≤ U.geom
  derived : GroupModel F n
  comm : AlgebraicDerived derived U

def CoversAt (A : RadicalData Q U) (v : Ramanujan.Place F) : Prop :=
  ∀ r : A.radical.localPoints v, ∃ x : Fin d → LocalField v,
    (s.groupValue v x)⁻¹ * r.val ∈ A.derived.localPoints v

def polynomialOrbit (A : RadicalData Q U) (ha : s.AdditiveMod A.derived)
    (v : Ramanujan.Place F) (hf : Finite (Fiber below v)) (hs : Function.Surjective c.base)
    (hc : CoversAt s A v) : OrbitBlocks k Q U below where
  toBlockMap := polynomialBlocks (k := k) s c
  parabolic := A.parabolic
  proper := A.proper
  standard := A.standard
  radical := A.radical
  unipotent := A.unipotent
  inside := A.inside
  derived := A.derived
  comm := A.comm
  addition := by
    intro i x y
    change ∃ z, s.realize i (c.read i (x+y)) = _
    rw [map_add]
    exact s.realize_add i ha A.comm.1 _ _
  diagonal := by
    intro a
    refine ⟨s.point (c.base a),fun i => ⟨1,?_⟩⟩
    change s.realize i (c.read i _) = _
    rw [c.diagonal,s.realize_diagonal,map_one,mul_one]
  spans := by
    refine ⟨v,hf,fun r => ?_⟩
    obtain ⟨x,hx⟩ := hc r
    let z : A.derived.localPoints v := ⟨_,hx⟩
    have eq : localMap A.comm.1 v z =
        (s.realize v x)⁻¹ * localMap A.inside v r := rfl
    refine ⟨z,?_⟩
    rw [eq,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left]
    refine map_mem_closure (f := s.realize v) (s.realize_continuous v) (dense_vector v x) ?_
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hs b
    exact ⟨fun w => embedLocal w.val a,congrArg (s.realize v) (c.diagonal a v)⟩
