import Radius182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
attribute [local instance] ring domain dvr char finite complete field algebra frac
variable (M N : LocalModel p E)

variable {K B : Type} [NormedField K] [IsAlgClosed K] [Field B] [IsAlgClosed B]
  [Algebra (ZMod p) B] [Algebra.IsAlgebraic (ZMod p) B]
  (c : B →+* E) (j : B →+* K) {t : E}

structure Interval (K : Type) [NormedField K] where
  a : K
  b : K
  pos : 0 < ‖a‖
  lt : ‖b‖ < 1
  le : ‖a‖ ≤ ‖b‖

variable (r : Interval K) {M N}

theorem degree_pos (u : M.Parameter t) : 0 < u.x.order.toNat := by
  have := u.pos
  omega

def frame (u : M.Parameter t) : Framed c j where
  k := M.k
  j := j.comp (finite_factor c M.coeffMap).choose
  a := radius r.a (degree_pos u)
  b := radius r.b (degree_pos u)
  pos := radius_pos _ _ r.pos
  lt := radius_lt _ _ r.lt
  ordered := radius_le _ r.le
  left := ⟨_,rfl⟩
  right := ⟨_,rfl⟩
  emb := M.extended
  alg := M.extended_alg
  baseMap := (finite_factor c M.coeffMap).choose
  algebraic := M.constant_alg _
  compatible := DFunLike.congr_fun (finite_factor c M.coeffMap).choose_spec
  fixed := rfl

def above (u : M.Parameter t) (v : N.Parameter t) (A : M.Extension N) :
    (frame c j r u).Above (frame c j r v) where
  φ := A.φ
  factor := RingHom.ext A.commute
  i := A.ψ
  integral := A.ψ_integral
  comm := A.compat
  pos := A.positive
  low := radius_scale r.a (degree_pos u) (degree_pos v) (A.scale u v)
  high := radius_scale r.b (degree_pos u) (degree_pos v) (A.scale u v)
#print axioms above
