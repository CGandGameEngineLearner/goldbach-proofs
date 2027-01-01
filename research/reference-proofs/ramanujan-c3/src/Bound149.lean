import Sphere149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

theorem orbit_compact {X} (hx : X ∈ tri C) (hn : X ≠ 0) :
    CompactOrbit (mixed C) X.1 := by
  obtain ⟨c,hc,h⟩ := coercive C hx hn
  let R := Real.sqrt (‖value X‖ / c)
  refine ⟨_,(isCompact_closedBall (0 : DoubleMat m) R).image continuous_fst,?_⟩
  intro g hg
  refine ⟨both g X,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have e := h (both g X) (mixed_moves C g hg X hx) (both_nonzero g hn)
  rw [both_value,mul_comm] at e
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr e)

theorem up_orbit (i : SimpleIndex D) : CompactOrbit (mixed C) (up C i).1 := by
  have h : up C i ∈ tri C := Submodule.subset_span (Or.inl ⟨_,Word.single i⟩ : up C i ∈ pieces C)
  apply orbit_compact C h
  intro e
  have a : (up C i).1 = 0 := congrArg Prod.fst e
  exact velocity_nonzero (pinned_positive (C := C) i) a

theorem dn_orbit (i : SimpleIndex D) : CompactOrbit (mixed C) (dn C i).1 := by
  have h : up C i ∈ tri C := Submodule.subset_span (Or.inl ⟨_,Word.single i⟩ : up C i ∈ pieces C)
  have k := tri_rev C h
  rw [rev_up] at k
  apply orbit_compact C k
  intro e
  have a : (dn C i).1 = 0 := congrArg Prod.fst e
  exact velocity_nonzero ((lines C).root i) a

theorem root_bounds : RootBounds C := fun i => ⟨up_orbit C i,dn_orbit C i⟩

theorem simple_velocity : SimpleVelocity C := (root_criterion C).mp (root_bounds C)

theorem general_polar {v : Ramanujan.Place F} (p : PlaceLift v) : LeviPolar C p :=
  root_polar C (root_bounds C) p

#print axioms root_bounds
#print axioms simple_velocity
#print axioms general_polar
