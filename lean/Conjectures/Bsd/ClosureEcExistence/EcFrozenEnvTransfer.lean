import Conjectures.Bsd.ClosureEcExistence.EcShrinkAdequacy

-- Full environment data transfer after shrinking the finite seed.
noncomputable section

namespace Conjectures.Bsd.SeedEc.Transfer

abbrev OldModel := OAI.NumberTheory.RankCircuits.EC.Model
abbrev OldGeo := OAI.NumberTheory.RankCircuits.EC.Geo
abbrev OldWorld := OAI.NumberTheory.RankCircuits.EC.World
abbrev OldEnv := OAI.NumberTheory.RankCircuits.EC.Env

def worldOld : World → OldWorld
  | .inf g => .inf g
  | @World.fin p e => @OAI.NumberTheory.RankCircuits.EC.World.fin p e

lemma worldOld_v (w : World) : (worldOld w).v = w.v := by
  cases w <;> rfl

def frozenModel (B : OldModel) : Model where
  T := theta B.T
  a := B.a
  b := B.b
  g2 := B.g2
  g3 := B.g3
  disc := B.disc
  auto := B.auto
  auto_x g P :=
    (x_transfer B.T (B.auto g P)).trans
      ((B.auto_x g P).trans (congrArg g (x_transfer B.T P).symm))
  auto_y g P :=
    (y_transfer B.T (B.auto g P)).trans
      ((B.auto_y g P).trans (congrArg g (y_transfer B.T P).symm))

def frozenGeo (G : OldGeo) : Geo where
  toModel := frozenModel G.toModel
  delta w P := G.delta (worldOld w) P
  logN w P := G.logN (worldOld w) P
  metric w z := by
    change w.v ((theta G.T).sigma z) =
      G.delta (worldOld w) (pr z) * Real.exp (G.logN (worldOld w) (pr z))
    rw [← worldOld_v w,sigma_abs_transfer]
    exact G.metric (worldOld w) z
  quadratic w P Q := G.quadratic (worldOld w) P Q
  Cgeo := G.Cgeo
  Cgeo_pos := G.Cgeo_pos
  coeff := G.coeff
  x_metric w P h := by
    change G.delta (worldOld w) P ^ 2 * max 1 (w.v ((theta G.T).x P)) ∈
      Set.Icc ((1:ℝ)/G.Cgeo) G.Cgeo
    rw [x_transfer,← worldOld_v w]
    exact G.x_metric (worldOld w) P h
  arch_upper g P := G.arch_upper g P
  arch_lower g P := G.arch_lower g P
  x_exact := by
    intro p g P h ht
    change G.toModel.Good p ∨ 1 < ‖g ((theta G.T).x P)‖ at ht
    rw [x_transfer] at ht
    change G.delta (@OAI.NumberTheory.RankCircuits.EC.World.fin p g) P ^ 2 *
      max 1 ‖g ((theta G.T).x P)‖ = 1
    rw [x_transfer]
    exact G.x_exact g P h ht

def frozenBase (B : OldBase) {M : ℕ} (hM : 0 < M) : Base where
  toGeo := frozenGeo B.toGeo
  r := B.r
  r_pos := B.r_pos
  seed := shrink B.seed M
  seed_torsion P hp ht := B.seed_torsion P (shrink_le B.seed M hp) ht
  seed_fixed g P hp := B.seed_fixed g P (shrink_le B.seed M hp)
  vec := B.vec
  arch_seed g P hp := B.arch_seed g P (shrink_le B.seed M hp)
  fin_seed := by
    intro p g P hp
    exact B.fin_seed g P (shrink_le B.seed M hp)
  ell := B.ell
  ell_large := B.ell_large
  ell_good := B.ell_good
  ell_seed g P hp := B.ell_seed g P (shrink_le B.seed M hp)
  rad := B.rad
  rad_ne := B.rad_ne
  ell_rad := B.ell_rad
  root := B.root
  root_sq := B.root_sq
  bad := B.bad
  ell_bad := B.ell_bad
  clean_good := B.clean_good
  clean_large := B.clean_large
  clean_rad := B.clean_rad
  C := M*B.C
  C_large := B.C_large.trans (Nat.le_mul_of_pos_left _ hM)
  C_dom := B.C_dom.trans (Nat.le_mul_of_pos_left _ hM)
  bad_le p hp := (B.bad_le p hp).trans (Nat.le_mul_of_pos_left _ hM)
  dense := shrink_dense B hM
  sep p hp g P ne ht := by
    have hC : B.C ≤ M*B.C := Nat.le_mul_of_pos_left _ hM
    have hCpos : 0 < (B.C:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 100) B.C_large)
    have hn : (B.C:ℝ) ≤ ((M*B.C:ℕ):ℝ) := by exact_mod_cast hC
    exact (one_div_le_one_div_of_le hCpos hn).trans (B.sep p hp g P ne ht)

theorem frozenAdequate {B : OldBase} {M k : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S) (hM : 0 < M)
    (ho : ∀ z : Z, pr z ∈ B.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink B.seed M → pr (bar z) = 0) :
    Adequate (frozenBase B hM) k S where
  nf := A.nf
  gal := A.gal
  unr := A.unr
  degree := shrink_degree A hM
  roots := A.roots
  root := A.root
  x P hp := by
    change (theta B.T).x P ∈ S
    rw [x_transfer]
    exact A.x P (shrink_level_le B M _ hp)
  y P hp := by
    change (theta B.T).y P ∈ S
    rw [y_transfer]
    exact A.y P (shrink_level_le B M _ hp)
  sigma z hz := sigma_mem_shrink A ho hn z hz
  phase z w hz hw := phase_mem_shrink A hn z w hz hw

def frozenEnv (E : OldEnv) {M : ℕ} (hM : 0 < M)
    (ho : ∀ z : Z, pr z ∈ E.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink E.seed M → pr (bar z) = 0) : Env where
  toBase := frozenBase E.toBase hM
  sub := E.sub
  adequate k hk := by
    have hC : E.C ≤ M*E.C := Nat.le_mul_of_pos_left _ hM
    exact frozenAdequate (E.adequate k (hC.trans hk)) hM ho hn

lemma frozen_matches {E : OldEnv} {M r : ℕ} {W : WeierstrassCurve ℤ}
    (hM : 0 < M) (ho : ∀ z : Z, pr z ∈ E.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink E.seed M → pr (bar z) = 0)
    (h : E.Matches W r) : (frozenEnv E hM ho hn).Matches W r := by
  constructor
  · exact h.rank_or
  · intro p hp
    exact h.cos p hp

theorem exists_frozenEnv {E : OldEnv} {ι : Type} [Finite ι] (gen : ι → Z)
    (hgen : AddSubgroup.closure (Set.range gen) = E.seed.comap pr)
    (ho : ∀ z : Z, pr z ∈ E.seed → pr (oldBar z) = 0) :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = E.r ∧ F.rad = E.rad ∧
      ∀ (W : WeierstrassCurve ℤ) (r : ℕ), E.Matches W r → F.Matches W r := by
  obtain ⟨M,hM,hn⟩ := shrink_bar_ok gen hgen
  exact ⟨frozenEnv E hM ho hn,rfl,rfl,rfl,rfl,fun _ _ h => frozen_matches hM ho hn h⟩

end Conjectures.Bsd.SeedEc.Transfer
