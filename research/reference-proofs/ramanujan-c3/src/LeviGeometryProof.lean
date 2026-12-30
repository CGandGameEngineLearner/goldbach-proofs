import PowerSplits
import LocalTempered
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
def SemisimpleGoal : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [IsAlgClosed K] (n r : ℕ)
    (H : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)), ResearchSupport.Defs.Ramanujan.C3.GeomReductive H →
    ∀ (T : ResearchSupport.Defs.Ramanujan.C3.TorusChart r H) (x : H),
      ((⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ ↔
        ∃ (g : H) (t : ResearchSupport.Defs.Ramanujan.C3.SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩))

def FullLeviGoal : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [TopologicalSpace K] (n r : ℕ)
    (A : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)) (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi A r),
    S.G.group.geom ≤ S.L.geom ↔
      (∀ a b, ResearchSupport.Defs.Ramanujan.C3.SimpleWeight S.torus S.G.borel.geom a →
        ResearchSupport.Defs.Ramanujan.C3.CorootOf S.torus a b → ResearchSupport.Defs.Ramanujan.C3.Positive S.torus S.L.geom a))

variable {K : Type} [Field K] [TopologicalSpace K] {n r : ℕ} {A : Subgroup (MatGroup n K)}

theorem torus_power (torus : SemisimpleGoal) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (S : StandardLevi A r) (l : S.analytic.L) :
    ∃ (t : SplitPoints r (AlgebraicClosure K)) (g : S.G.group.geom),
      g * (Subgroup.inclusion (S.inParabolic.trans S.inGroup)
        (geometricPoint S.L (S.toLevi l))) ^ (p ^ n) * g⁻¹ =
        ⟨S.torus.t t,S.torus.inside ⟨t,rfl⟩⟩ := by
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_ringHom (algebraMap K (AlgebraicClosure K)).injective p
  let x := Subgroup.inclusion (S.inParabolic.trans S.inGroup) (geometricPoint S.L (S.toLevi l))
  obtain ⟨g,t,e⟩ := (torus _ _ _ _ S.G.reductive S.torus (x ^ (p ^ n))).mp
    (matrix_power_splits p x.val)
  exact ⟨t,g,e⟩

theorem power_in_levi (torus : SemisimpleGoal) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (S : StandardLevi A r) (h : S.G.group.geom ≤ S.L.geom) : PowerTorus S := by
  intro l
  obtain ⟨t,g,hg⟩ := torus_power torus p S l
  have hh := congrArg Subtype.val hg
  exact ⟨p ^ n,pow_pos hp.out.pos _,t,Subgroup.inclusion h g,
    Subtype.ext hh⟩

theorem levi_geometry_of_roots (torus : SemisimpleGoal) (roots : FullLeviGoal)
    (k : Type) [Field k] [Finite k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FunctionField k F] {m : ℕ} {G : QuasiSplitModel F n} {B : MatrixFrame F m}
    {D : BasedDual G B r} (C : PinnedAction D) {v : Ramanujan.Place F} (p : PlaceLift v) :
    LeviGeometry C p := by
  let q := ringChar k
  have : Fact q.Prime := ⟨CharP.char_is_prime k q⟩
  let j := (embedLocal v).comp ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k)))
  have : CharP (LocalField v) q := charP_of_injective_ringHom j.injective q
  intro S _ hs
  have h := (roots _ _ _ _ S).mpr hs
  exact ⟨h,power_in_levi torus q S h⟩
