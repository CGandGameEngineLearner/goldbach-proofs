-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.SignComparison.Twist.Scaling.StableHullBlocks
import GaussianModel.RankTwo.SignComparison.Twist.CastelnuovoFrames
import GaussianModel.RankTwo.SignComparison.Twist.NearLegPoints
import GaussianModel.RankTwo.BaseChange.Existence
import GaussianModel.RankTwo.SignComparison.Twist.Width.CastelnuovoFrames

namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Heights Heights.Complete Heights.ExactFrameFilter

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {W W' : Sys Ω} {s : Leg} {a b Λ ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} {X T : Frame K Q.P} {Z Z' : Sys (Fun K)}

theorem exists_takes {w} (g : Q.IsGeneric w) (z : Z.Over (var S (legEmb S f s)).const (var S (legEmb S f s)).field) :
    ∃ Z', Takes S (legEmb S f s) f (.ofLegs 1 s) Z Z' := by
  have g' := g.twist (.act S (.ofLegs 1 s)); have := g.isMean
  obtain ⟨Y, y, -⟩ := g'.exists_evaluates ((over_iff_fnField ..).1 z)
  obtain ⟨N, A, B, _, b, -, rfl⟩ := id y
  obtain ⟨A', t⟩ := exists_tracks (Q := Q) (B := B) (A := A) (y := fun m => fnOver S (legEmb S f s) (S.member m)) (Symmetry.act S (.ofLegs 1 s)).member g.type b
  have y' := (Sample.evaluates_sys (Q := Q) t N).isLattice
  have r := (y'.mean_rank g).symm.trans (y.isLattice.mean_rank g')
  refine ⟨sys (Fun.const K N) A', z, (over_iff_fnField ..).2 (Sys.over_sys.2 ⟨⟨N, trivial, rfl⟩, mem_adjoin t, by simpa using z.pos.trans_eq r.symm⟩), fun {X Λ} x l => ?_⟩
  obtain ⟨M, m, -⟩ := g'.exists_isLattice (over_sysOver S _ x)
  have p := mul_pos x.pos z.pos
  have e := ((((g.isLattice_twist _ x).1 m).mul y').hull_eq g (by rw [Sys.rank_mul, r]; simpa) l).symm.trans ((m.mul y.isLattice).hull_eq g' (by simpa) l)
  rw [Sys.rank_mul, r] at e
  simpa [Surf.const_eq, x.pos.ne', z.pos.ne'] using e

variable (𝓢) in
structure Shows (W : Sys Ω) (X : Frame K Q.P) : Prop where
  valid : X.Valid
  ground : W.Over S.const ⊤
  lattice : ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), Q.IsLattice v (sysOver S f W) X.toSample₂

theorem Shows.smul (x : Shows 𝓢 W X) (t : Shows 𝓢 W' T) (d : Disjoint X.sites T.sites) : Shows 𝓢 (W * W') (X.toSpace • T) :=
  ⟨t.valid.smul x.valid.1 d, x.ground.mul t.ground, fun v m => by
    rw [sysOver_mul]; exact Space.toSample_mul x.valid.1 t.valid.1 d ▸ (x.lattice v m).mul (t.lattice v m)⟩

end

variable {E : Lin} [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Component.Surface ℋ.K ℋ.Q.toSample.P} (F : ℋ.Fits 𝓢)
include F

omit [GaussianFoundations.Complete E] [IsRich E] in
theorem isLattice_zero {M v} (h : ℋ.IsLattice 0 ((fn S j).sysMap W) M) (m : v ∈ ({𝓢.w, 𝓢.g} : Set _)) : ℋ.Q.IsLattice v (sysOver S ((ℋ.emb 0).comp j) W) M := by
  obtain ⟨_, ⟨N, A, B, b, e, rfl⟩, i⟩ := h
  have zero : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Fin.forall_fin_two, ← Prod.zero_eq_mk]
  refine ⟨_, ⟨ℋ.emb 0 N, Fun.map (ℋ.emb 0) A, B, b.hasLim, ?_, ?_, rfl⟩, i⟩
  · obtain rfl | rfl := m
    · simpa only [Sample.Values, zero, mul_one, F.w_eq] using b.points
    · simpa only [Sample.Values, zero, mul_one, F.g_eq] using b.gauss
  · exact Eq.trans (by simp) ((congrArg (Fun.map (ℋ.emb 0)).sysMap e).trans (map_sysOver (f := j) _ W))

end RankTwoForms.Same.Twist.Scale
