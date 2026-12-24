import Conjectures.Bsd.ClosureC05CouplingInputTheory.WallExp
import Conjectures.Bsd.ClosureC05CouplingInputTheory.Walls

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/C05/Coupling/InputProof.lean.
Assembles `Conjectures.Bsd.C06StageSig.CouplingInputTheory`.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling

open Filter
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.TowerUnified

namespace MakeInput

variable {T : Tower} [T.Bridge] {c : Color} {s : Finset ℕ}
variable {A B G : SeedC03.HMat ℕ} {D : ℕ}

structure At (s : Finset ℕ) (D : ℕ) (A : HMat ℕ) : Prop where
  std : (D ^ 2 • A).Standard True color
  support : (D ^ 2 • A).On s

theorem eventually_at (hc : ∀ i ∈ s, color i = c) (ha : (SeedC04.WallDom.rat s).Valid A) :
    ∀ᶠ D in divFilter, At s D (HMatEquiv ℕ A) := by
  filter_upwards [(rat_valid_allowed hc ha).eventually_doubled_sq] with D h
  exact ⟨h.standard, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact (rat_valid_on ha).smul _⟩

theorem sub_std {X Y : HMat ℕ} (ha : At s D X) (hb : At s D Y) :
    (D ^ 2 • (X - Y)).Standard True color := by
  rw [smul_sub]
  exact ha.std.sub hb.std

theorem pd {X : HMat ℕ} (d : 0 < D) (h : X.PosDefOn s) : (D ^ 2 • X).PosDefOn s := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact h.smul (by positivity)

theorem dim [Curve.WidthRank] (hc : ∀ i ∈ s, color i = c)
    (ha : (SeedC04.WallDom.rat s).Valid A) (hp : A.PosDefOn s) :
    ∀ᶠ D in divFilter,
      (Module.finrank KB (T.level D (HMatEquiv ℕ A)) : ℝ) =
        ((D : ℕ) : ℝ) ^ (2 * s.card) * (A.restr s).det := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc ha] with D d a
  rw [(T.levelEquiv d a.std).finrank_eq]
  refine (Curve.WidthRank.finrank T.E kbI a.std a.support (pd d (posDefOn_equiv A s hp))).trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, HMat.smul_restr, HMat.det_smul, restr_equiv, det_equiv]
  simp [Nat.card_eq_fintype_card, pow_mul]

theorem decomposition {X Y Z : HMat ℕ} (d : 0 < D)
    (ha : At s D X) (hb : At s D Y) (hg : At s D Z)
    {x u v : T.X.Fn} (hu : u ∈ (T.levelLine D Y).sects) (hv : v ∈ (T.levelLine D Z).sects)
    (h : ∃ a ∈ (T.E.width kbI color (D ^ 2 • X - D ^ 2 • Y)).sects,
      ∃ b ∈ (T.E.width kbI color (D ^ 2 • X - D ^ 2 • Z)).sects, x = u * a + v * b) :
    ∃ a ∈ T.level D (X - Y), ∃ b ∈ T.level D (X - Z),
      T.ofLevel D X x = T.ofLevel D Y u * a + T.ofLevel D Z v * b := by
  rw [← smul_sub, ← smul_sub] at h
  obtain ⟨a, h₁, b, h₂, rfl⟩ := h
  have b' := sub_std ha hb
  have g' := sub_std ha hg
  refine ⟨_, T.ofLevel_mem d b' a, _, T.ofLevel_mem d g' b, ?_⟩
  rw [← T.ofLevel_mul d hb.std b' hu h₁, ← T.ofLevel_mul d hg.std g' hv h₂]
  rw [add_sub_cancel, add_sub_cancel, map_add]

theorem rat_valid_add {X Y : SeedC03.HMat ℕ}
    (hX : (SeedC04.WallDom.rat s).Valid X) (hY : (SeedC04.WallDom.rat s).Valid Y) :
    (SeedC04.WallDom.rat s).Valid (X + Y) := by
  refine ⟨⟨?_, ?_⟩, fun i j => add_mem (hX.2 i j) (hY.2 i j)⟩
  · intro i j h
    by_cases hx : X.mat.toMatrix i j = 0
    · exact hY.1.1 (by rwa [show (X + Y).mat.toMatrix i j = X.mat.toMatrix i j + Y.mat.toMatrix i j from rfl, hx, zero_add] at h)
    · exact hX.1.1 hx
  · intro i j h
    by_cases hx : X.mat.toMatrix i j = 0
    · exact hY.1.2 (by rwa [show (X + Y).mat.toMatrix i j = X.mat.toMatrix i j + Y.mat.toMatrix i j from rfl, hx, zero_add] at h)
    · exact hX.1.2 hx

theorem cover [Kernel.WidthKernel] [T.Levels] (hc : ∀ i ∈ s, color i = c)
    (ha : (SeedC04.WallDom.rat s).Valid A) (hb : (SeedC04.WallDom.rat s).Valid B)
    (hg : (SeedC04.WallDom.rat s).Valid G) (hp : A.PosDefOn s) :
    ∀ᶠ D in divFilter,
      ∀ u ∈ T.level D (HMatEquiv ℕ B), ∀ v ∈ T.level D (HMatEquiv ℕ G), T.Bpf u v →
      ∀ h ∈ T.level D (HMatEquiv ℕ (A + B + G)),
      ∃ f ∈ T.level D (HMatEquiv ℕ (A + B)),
      ∃ g ∈ T.level D (HMatEquiv ℕ (A + G)),
        h = v * f + u * g := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc (rat_valid_add (rat_valid_add ha hb) hg),
    eventually_at hc hb, eventually_at hc hg] with D d a b g u hu v hv bp h hh
  have hp' : (D ^ 2 • HMatEquiv ℕ (A + B + G) - D ^ 2 • HMatEquiv ℕ B -
      D ^ 2 • HMatEquiv ℕ G).PosDefOn s := by
    rw [← smul_sub, ← smul_sub, hmatEquiv_add, hmatEquiv_add,
      sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
    exact pd d (posDefOn_equiv A s hp)
  have m := T.levelSection_mem D (HMatEquiv ℕ B) u
  have n := T.levelSection_mem D (HMatEquiv ℕ G) v
  have z := decomposition d a b g m n (Kernel.WidthKernel.bpf a.std b.std g.std
    a.support b.support g.support hp' m n
    ((T.levelSection_bpf hu hv).mpr bp) (T.levelSection_mem _ _ h))
  rw [T.ofLevel_levelSection hu, T.ofLevel_levelSection hv, T.ofLevel_levelSection hh,
      hmatEquiv_add, hmatEquiv_add, add_sub_cancel_right,
      show HMatEquiv ℕ A + HMatEquiv ℕ B + HMatEquiv ℕ G - HMatEquiv ℕ B =
        HMatEquiv ℕ A + HMatEquiv ℕ G by abel] at z
  obtain ⟨x, xm, y, ym, e⟩ := z
  exact ⟨y, ym, x, xm, e.trans (add_comm _ _)⟩

abbrev IntRow (c : Color) (v : QRow ℕ) :=
  v.Integral True (fun _ => c) color

open Classical in
def denom (c : Color) (v : QRow ℕ) : ℕ :=
  if IntRow c v then 1 else Classical.epsilon fun n => 0 < n ∧ IntRow c (n • v)

def row (c : Color) (v : QRow ℕ) : QRow ℕ := denom c v • v

theorem clear (hc : ∀ i ∈ s, color i = c)
    {v : SeedC03.QRow ℕ} (h : (SeedC04.WallDom.rat s).Ray v) :
    0 < denom c (QMatEquiv Unit ℕ v) ∧ IntRow c (row c (QMatEquiv Unit ℕ v)) := by
  unfold row denom
  split
  · simp [*]
  · exact Classical.epsilon_spec
      ((divFilter.eventually_pos.and (rat_ray_coeff hc h).eventually_integral).exists)

def thickness (c : Color) (p : SeedC04.Wall ℤ) : ℚ :=
  (Classical.epsilon fun r : ℚ => (r : ℝ) = p.t) /
    (denom c (QMatEquiv Unit ℕ p.v) : ℚ) ^ 2

theorem thickness_cast (c : Color) {p : SeedC04.Wall ℤ} (r : SeedC04.RatReal p.t) :
    (thickness c p : ℝ) = p.t / (denom c (QMatEquiv Unit ℕ p.v) : ℝ) ^ 2 := by
  unfold thickness
  push_cast
  rw [Classical.epsilon_spec r]

theorem thick_nonneg (c : Color) {p : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) : 0 ≤ thickness c p := by
  rw [← Rat.cast_nonneg (K := ℝ), thickness_cast c hp.scalar]
  exact div_nonneg hp.nonneg (sq_nonneg _)

theorem reweight (hc : ∀ i ∈ s, color i = c) {p : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) :
    thickness c p • (row c (QMatEquiv Unit ℕ p.v)).sq = HMatEquiv ℕ p.wt := by
  have d := (clear hc hp.ray).1
  rw [row, ← Nat.cast_smul_eq_nsmul ℝ, QMat.sq_smul, ← Rat.cast_smul_eq_qsmul ℝ,
    thickness_cast c hp.scalar, smul_smul, div_mul_cancel₀ _ (by positivity)]
  change p.t • (QMatEquiv Unit ℕ p.v).sq = HMatEquiv ℕ (p.t • p.v.sq)
  rw [hmatEquiv_smul_real, hmatEquiv_sq]

theorem thick_add (c : Color) {p q : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) (hq : (SeedC04.WallDom.rat s).Step q)
    (same : p.Same q) :
    thickness c (p + q) = thickness c p + thickness c q := by
  apply Rat.cast_injective (α := ℝ)
  have hrat : SeedC04.RatReal (p + q).t := by
    obtain ⟨rp, hrp⟩ := hp.scalar
    obtain ⟨rq, hrq⟩ := hq.scalar
    exact ⟨rp + rq, by push_cast; rw [hrp, hrq]; rfl⟩
  rw [Rat.cast_add, thickness_cast c hrat, thickness_cast c hp.scalar,
    thickness_cast c hq.scalar, show (p + q).v = p.v from rfl, ← same.1, ← add_div]
  rfl

structure Sites (T : Tower) (c : Color) where
  pt : ℤ → (c.curve T.E).Point KB
  inj : Function.Injective pt
  zero : pt 0 = 0
  neg (j) : pt (-j) = -pt j
  tors (j) : IsOfFinAddOrder (pt j)

namespace Sites

variable (S : Sites T c)

def wall (p : SeedC04.Wall ℤ) (D : ℕ) : T.X.Fn :=
  rawWall T.E c (row c (QMatEquiv Unit ℕ p.v)) (S.pt p.j) (thickness c p) D

def sigma (D : ℕ) (p : SeedC04.Wall ℤ) : T.A :=
  T.ofLevel D (HMatEquiv ℕ p.wt) (S.wall p D)

theorem step_wt_valid {p : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) : (SeedC04.WallDom.rat s).Valid p.wt := by
  have hent (i j : ℕ) : p.wt.mat.toMatrix i j = p.t • (star (p.v () i) * p.v () j) := by
    change p.t • ((p.v.adj * p.v) i j) = _
    rw [SeedC03.QMat.mul_apply]
    refine congrArg (p.t • ·) ?_
    have hfin : ∑ᶠ k : Unit, (SeedC03.QMat.adj p.v).toMatrix i k * p.v.toMatrix k j =
        (SeedC03.QMat.adj p.v).toMatrix i () * p.v.toMatrix () j :=
      finsum_eq_single _ () fun k hk => (hk (Subsingleton.elim k ())).elim
    exact hfin.trans rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h0
    rw [hent] at h0
    have h1 : p.v () i ≠ 0 := by
      intro h; apply h0; simp [h]
    exact hp.ray.1 h1
  · intro i j h0
    rw [hent] at h0
    have h1 : p.v () j ≠ 0 := by
      intro h; apply h0; simp [h]
    exact hp.ray.1 h1
  · intro i j
    obtain ⟨rt, hrt⟩ := hp.scalar
    obtain ⟨ri, hri⟩ := hp.ray.2.1 () i
    obtain ⟨rj, hrj⟩ := hp.ray.2.1 () j
    change p.wt.mat.toMatrix i j ∈ SeedC04.qRat
    rw [hent, ← hrt, ← hri, ← hrj]
    exact ⟨rt * ri * rj, by ext <;> simp <;> ring⟩

theorem mem (hc : ∀ i ∈ s, color i = c) {p : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) :
    ∀ᶠ D in divFilter, S.sigma D p ∈ T.level D (HMatEquiv ℕ p.wt) := by
  filter_upwards [divFilter.eventually_pos, eventually_at hc (step_wt_valid hp)] with D d a
  exact T.ofLevel_mem d a.std _

omit [T.Bridge] in
theorem wall_mem [CubeLaw] (hc : ∀ i ∈ s, color i = c) {p : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) :
    ∀ᶠ D in divFilter, S.wall p D ∈ (T.levelLine D (HMatEquiv ℕ p.wt)).sects := by
  rw [← reweight hc hp]
  exact rawWall_mem T.E (clear hc hp.ray).2 (S.tors p.j) (thick_nonneg c hp)

theorem sigma_zero (hc : ∀ i ∈ s, color i = c) {p : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) (h : p.t = 0) :
    ∀ᶠ D in divFilter, S.sigma D p = 1 := by
  have e : thickness c p = 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [thickness_cast c hp.scalar, h, zero_div, Rat.cast_zero]
  filter_upwards [divFilter.eventually_pos] with D d
  rw [sigma, show p.wt = 0 from by simp [SeedC04.Wall.wt, h],
    show HMatEquiv ℕ (0 : SeedC03.HMat ℕ) = 0 from rfl, wall, e, rawWall_zero]
  exact T.ofLevel_one d

theorem sigma_add [CubeLaw] (hc : ∀ i ∈ s, color i = c) {p q : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) (hq : (SeedC04.WallDom.rat s).Step q)
    (same : p.Same q) :
    ∀ᶠ D in divFilter, S.sigma D (p + q) = S.sigma D p * S.sigma D q := by
  filter_upwards [divFilter.eventually_pos,
    eventually_at hc (step_wt_valid hp), eventually_at hc (step_wt_valid hq),
    S.wall_mem hc hp, S.wall_mem hc hq,
    rawWall_add T.E (clear hc hp.ray).2 (S.tors p.j) (thick_nonneg c hp) (thick_nonneg c hq)]
    with D d a b x y add
  unfold sigma
  rw [← T.ofLevel_mul d a.std b.std x y,
    show (p + q).wt = p.wt + q.wt from by
      simp [SeedC04.Wall.wt, show (p + q).v = p.v from rfl,
        show (p + q).t = p.t + q.t from rfl, same.1, add_smul],
    hmatEquiv_add]
  apply congrArg
  unfold wall
  rw [thick_add c hp hq same, show (p + q).v = p.v from rfl, ← same.1,
    show (p + q).j = p.j from rfl, ← same.2]
  exact add

theorem sigma_alt [CubeLaw] (hc : ∀ i ∈ s, color i = c) {p q : SeedC04.Wall ℤ}
    (hp : (SeedC04.WallDom.rat s).Step p) (hq : (SeedC04.WallDom.rat s).Step q)
    (alt : p.Alt q) :
    ∀ᶠ D in divFilter, T.Bpf (S.sigma D p) (S.sigma D q) := by
  filter_upwards [divFilter.eventually_pos,
    eventually_at hc (step_wt_valid hp), eventually_at hc (step_wt_valid hq),
    S.wall_mem hc hp, S.wall_mem hc hq] with D d a b x y
  apply (T.ofLevel_bpf d a.std b.std x y).mpr
  unfold wall
  rw [← alt.1]
  exact eventually_bpf_rawWall T.E (S.inj.ne alt.2) D

def ord (c : Color) (p : SeedC04.Wall ℤ) (D : ℕ) := wallExp (thickness c p) D

theorem ord_cast {p : SeedC04.Wall ℤ} (hp : (SeedC04.WallDom.rat s).Step p)
    (hv : IntRow c (QMatEquiv Unit ℕ p.v)) :
    ∀ᶠ D in divFilter, (ord c p D : ℝ) = p.t * (D : ℝ) ^ 2 := by
  filter_upwards [eventually_wallExp_real (thick_nonneg c hp)] with D h
  rw [ord, h, thickness_cast c hp.scalar, denom, ite_eq_left hv]
  simp

omit [T.Bridge] in
theorem associated {p : SeedC04.Wall ℤ} (hv : IntRow c (QMatEquiv Unit ℕ p.v)) (D : ℕ) :
    Associated (S.wall p D)
      ((T.E.row kbI c color (QMatEquiv Unit ℕ p.v)).comap
        ((c.curve T.E).zAt (S.pt p.j).toProj) ^ ord c p D) := by
  have rr : row c (QMatEquiv Unit ℕ p.v) = QMatEquiv Unit ℕ p.v := by
    rw [row, denom, ite_eq_left hv, one_smul]
  unfold wall
  rw [rr]
  exact rawWall_assoc T.E c _ (S.pt p.j) (thickness c p) D

theorem triangle [CubeLaw] [Kernel.WidthKernel] {i j : ℕ}
    (hi : color i = c) (hj : color j = c) (hne : i ≠ j)
    (k : ℤ) (t : ℝ) (rat : SeedC04.RatReal t) (pos : 0 < t) (lt : t < 1) :
    let A : SeedC03.HMat ℕ := (4 : ℝ) • SeedC03.HMat.diagId {i, j}
    let p : SeedC04.Wall ℤ := ⟨SeedC03.QMat.unitRow i, k, t⟩
    let q : SeedC04.Wall ℤ := ⟨SeedC03.QMat.unitRow j, -k, 1 - t⟩
    let r : SeedC04.Wall ℤ := ⟨SeedC03.QMat.unitRow i + SeedC03.QMat.unitRow j, 0, 1⟩
    ∀ᶠ D in divFilter,
      ∀ h ∈ T.level D (HMatEquiv ℕ (A - r.wt)),
        ∃ f ∈ T.level D (HMatEquiv ℕ (A - p.wt)),
        ∃ g ∈ T.level D (HMatEquiv ℕ (A - q.wt)),
          S.sigma D r * h = S.sigma D p * f + S.sigma D q * g := by
  intro A p q r
  let z : Finset ℕ := {i, j}
  have hc : ∀ l ∈ z, color l = c := by simpa [z] using And.intro hi hj
  have hli : i ∈ z := by simp [z]
  have hlj : j ∈ z := by simp [z]
  have hvalidA : (SeedC04.WallDom.rat z).Valid A := by
    have hdiag (a b : ℕ) : (SeedC03.QMat.diagId z).toMatrix a b =
        if a ∈ z ∧ a = b then 1 else 0 := by
      simpa [SeedC03.QMat.diagId_apply] using (SeedC03.QMat.diagId_apply z a b)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b h0
      by_contra ha
      apply h0
      change (4 : ℝ) • (SeedC03.QMat.diagId z).toMatrix a b = 0
      rw [hdiag, if_neg (fun h : a ∈ z ∧ a = b => ha h.1), smul_zero]
    · intro a b h0
      by_contra hb
      apply h0
      change (4 : ℝ) • (SeedC03.QMat.diagId z).toMatrix a b = 0
      rw [hdiag, if_neg (fun h : a ∈ z ∧ a = b => hb (h.2 ▸ h.1)), smul_zero]
    · intro a b
      change (4 : ℝ) • (SeedC03.QMat.diagId z).toMatrix a b ∈ SeedC04.qRat
      rw [hdiag]
      by_cases heq : a ∈ z ∧ a = b
      · rw [ite_eq_left heq]
        refine ⟨4, ?_⟩
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul ℝ, nsmul_one]
        exact map_natCast (Rat.castHom _) 4
      · rw [if_neg heq]; exact ⟨0, by simp⟩
  have hunit (u : ℕ) (a : Unit) (b : ℕ) :
      (SeedC03.QMat.unitRow u).toMatrix a b = if b = u then 1 else 0 := by
    change (SeedC03.QMat.single () u 1).toMatrix a b = _
    rw [SeedC03.QMat.single_apply]
    cases a; simp
  have hray_unit {u : ℕ} (hu : u ∈ z) :
      (SeedC04.WallDom.rat z).Ray (SeedC03.QMat.unitRow u) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b h0
      rw [hunit] at h0
      by_cases heq : b = u
      · exact heq ▸ hu
      · simp [heq] at h0
    · intro a b
      change (SeedC03.QMat.unitRow u).toMatrix a b ∈ SeedC04.qRat
      rw [hunit]
      by_cases heq : b = u
      · rw [ite_eq_left heq]; exact ⟨1, by simp⟩
      · rw [ite_eq_right heq]; exact ⟨0, by simp⟩
    · intro h0
      have := congrArg (fun M => M.toMatrix () u) h0
      rw [hunit] at this
      simp at this
  have hstep_p : (SeedC04.WallDom.rat z).Step p := ⟨hray_unit hli, rat, pos.le⟩
  have hstep_q : (SeedC04.WallDom.rat z).Step q :=
    ⟨hray_unit hlj, by obtain ⟨rt, hrt⟩ := rat; exact ⟨1 - rt, by push_cast; rw [hrt]⟩,
      (sub_pos.mpr lt).le⟩
  have hstep_r : (SeedC04.WallDom.rat z).Step r := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨1, by norm_num⟩, zero_le_one⟩
    · intro a b h0
      by_contra hb
      apply h0
      change (SeedC03.QMat.unitRow i).toMatrix a b + (SeedC03.QMat.unitRow j).toMatrix a b = 0
      rw [hunit, hunit, if_neg (fun e : b = i => hb (e ▸ hli)),
        if_neg (fun e : b = j => hb (e ▸ hlj)), add_zero]
    · intro a b
      change (SeedC03.QMat.unitRow i).toMatrix a b + (SeedC03.QMat.unitRow j).toMatrix a b ∈
        SeedC04.qRat
      rw [hunit, hunit]
      by_cases h1 : b = i
      · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hne), add_zero]; exact ⟨1, by simp⟩
      · by_cases h2 : b = j
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]; exact ⟨1, by simp⟩
        · rw [ite_eq_right h1, ite_eq_right h2, add_zero]; exact ⟨0, by simp⟩
    · intro h0
      have := congrArg (fun M => M.toMatrix () i) h0
      change (SeedC03.QMat.unitRow i).toMatrix () i + (SeedC03.QMat.unitRow j).toMatrix () i = 0 at this
      rw [hunit, hunit, ite_eq_left rfl, ite_eq_right hne, add_zero] at this
      simp at this
  have ip : IntRow c (QMatEquiv Unit ℕ p.v) := by
    rw [show p.v = SeedC03.QMat.unitRow i from rfl, qmatEquiv_unitRow, ← hi]
    exact QMat.Graded.unitRow _
  have iq : IntRow c (QMatEquiv Unit ℕ q.v) := by
    rw [show q.v = SeedC03.QMat.unitRow j from rfl, qmatEquiv_unitRow, ← hj]
    exact QMat.Graded.unitRow _
  have ir : IntRow c (QMatEquiv Unit ℕ r.v) := ip.add iq
  have hres : (HMatEquiv ℕ A - HMatEquiv ℕ p.wt - HMatEquiv ℕ q.wt).PosDefOn z := by
    have hlow : HMatEquiv ℕ A - t • HMat.diagId z - (1 - t) • HMat.diagId z =
        (3 : ℝ) • HMat.diagId z := by
      rw [show HMatEquiv ℕ A = (4 : ℝ) • HMat.diagId z from by
        rw [hmatEquiv_smul_real, hmatEquiv_diagId]]
      rw [← sub_smul, ← sub_smul]
      congr 1; ring
    apply ((HMat.posDefOn_diagId z).smul (by norm_num : (0 : ℝ) < 3)).of_le
    rw [← hlow,
      show HMatEquiv ℕ p.wt = t • HMat.diagId {i} from by
        rw [show p.wt = t • (SeedC03.QMat.unitRow i).sq from rfl,
          hmatEquiv_smul_real, hmatEquiv_sq, qmatEquiv_unitRow, QMat.sq_unitRow],
      show HMatEquiv ℕ q.wt = (1 - t) • HMat.diagId {j} from by
        rw [show q.wt = (1 - t) • (SeedC03.QMat.unitRow j).sq from rfl,
          hmatEquiv_smul_real, hmatEquiv_sq, qmatEquiv_unitRow, QMat.sq_unitRow]]
    exact sub_le_sub
      (sub_le_sub le_rfl (smul_le_smul_of_nonneg_left
        (HMat.diagId_mono (Finset.singleton_subset_iff.mpr hli)) pos.le))
      (smul_le_smul_of_nonneg_left
        (HMat.diagId_mono (Finset.singleton_subset_iff.mpr hlj)) (sub_nonneg.mpr lt.le))
  filter_upwards [divFilter.eventually_pos,
    ord_cast hstep_p ip, ord_cast hstep_q iq, ord_cast hstep_r ir,
    eventually_at hc hvalidA, eventually_at hc (step_wt_valid hstep_p),
    eventually_at hc (step_wt_valid hstep_q), eventually_at hc (step_wt_valid hstep_r),
    S.wall_mem hc hstep_p, S.wall_mem hc hstep_q, S.wall_mem hc hstep_r]
    with D d oa ob oc a pw qw rw x y zv h hh
  have hsum : ord c p D + ord c q D = ord c r D := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add, oa, ob, oc, ← add_mul,
      show p.t + q.t = r.t from add_sub_cancel t 1]
  have hleft : Associated (S.wall p D)
      ((T.E.axisAt KB c color i).comap ((c.curve T.E).zAt (S.pt k).toProj) ^ ord c p D) := by
    rw [← T.E.row_unitRow_any kbI]
    exact S.associated ip D
  have hright : Associated (S.wall q D)
      ((T.E.axisAt KB c color j).comap ((c.curve T.E).zAt (S.pt (-k)).toProj) ^ ord c q D) := by
    rw [← T.E.row_unitRow_any kbI]
    exact S.associated iq D
  have hdiag : Associated (S.wall r D)
      ((T.E.axisAt KB c color i + T.E.axisAt KB c color j).comap
        ((c.curve T.E).zAt ((S.pt k).toProj + (S.pt (-k)).toProj)) ^ ord c r D) := by
    have iq' : IntRow c (QMat.unitRow j) := by rw [← hj]; exact QMat.Graded.unitRow _
    have hrv : QMatEquiv Unit ℕ r.v = QMat.unitRow i + QMat.unitRow j := by
      change QMatEquiv Unit ℕ (SeedC03.QMat.unitRow i + SeedC03.QMat.unitRow j) = _
      rw [show QMatEquiv Unit ℕ (SeedC03.QMat.unitRow i + SeedC03.QMat.unitRow j) =
        QMatEquiv Unit ℕ (SeedC03.QMat.unitRow i) + QMatEquiv Unit ℕ (SeedC03.QMat.unitRow j) from rfl,
        qmatEquiv_unitRow, qmatEquiv_unitRow]
    rw [← T.E.row_unitRow_any kbI, ← T.E.row_unitRow_any kbI, ← T.E.row_add kbI iq',
      ← Curve.Point.toProj_add, S.neg, add_neg_cancel, ← S.zero]
    have := S.associated ir D
    rwa [hrv] at this
  have hs := T.levelSection_mem D (HMatEquiv ℕ (A - r.wt)) h
  have hsub_r : HMatEquiv ℕ (A - r.wt) = HMatEquiv ℕ A - HMatEquiv ℕ r.wt := rfl
  have hsub_p : HMatEquiv ℕ (A - p.wt) = HMatEquiv ℕ A - HMatEquiv ℕ p.wt := rfl
  have hsub_q : HMatEquiv ℕ (A - q.wt) = HMatEquiv ℕ A - HMatEquiv ℕ q.wt := rfl
  rw [hsub_r] at hs
  have m := T.mul_levelLine rw.std (sub_std a rw) zv hs
  have prod := T.ofLevel_mul d rw.std (sub_std a rw) zv hs
  rw [add_sub_cancel] at m prod
  rw [← hsub_r, T.ofLevel_levelSection hh] at prod
  unfold sigma
  rw [← prod]
  have res : (D ^ 2 • HMatEquiv ℕ A - D ^ 2 • HMatEquiv ℕ p.wt -
      D ^ 2 • HMatEquiv ℕ q.wt).PosDefOn z := by
    rw [← smul_sub, ← smul_sub]
    exact pd d hres
  have np : 0 ≤ D ^ 2 • HMatEquiv ℕ p.wt :=
    nsmul_nonneg (by
      rw [show HMatEquiv ℕ p.wt = t • (QMatEquiv Unit ℕ p.v).sq from by
        rw [SeedC04.Wall.wt, hmatEquiv_smul_real, hmatEquiv_sq]]
      exact smul_nonneg pos.le (QMat.sq_nonneg _)) _
  have nq : 0 ≤ D ^ 2 • HMatEquiv ℕ q.wt :=
    nsmul_nonneg (by
      rw [show HMatEquiv ℕ q.wt = (1 - t) • (QMatEquiv Unit ℕ q.v).sq from by
        rw [SeedC04.Wall.wt, hmatEquiv_smul_real, hmatEquiv_sq]]
      exact smul_nonneg (sub_nonneg.mpr lt.le) (QMat.sq_nonneg _)) _
  have dec := decomposition d a pw qw x y
    (Kernel.WidthKernel.triangle a.std pw.std qw.std a.support pw.support qw.support res
      np nq x y m hne hli hlj hi hj hsum.le hleft hright (dvd_mul_of_dvd_left hdiag.symm.dvd _))
  simpa only [← hsub_p, ← hsub_q, ← hsub_r] using dec

theorem specs [CubeLaw] [UnaryCover] [Kernel.WidthKernel] [Curve.WidthRank] [T.Levels] :
    Conjectures.Bsd.C06StageSig.CouplingSpecs T c S.sigma where
  level_le _ _ := .of_forall fun _ => T.level_le ..
  exhaust _ _ := T.eventually_level
  mul _ _ _ := .of_forall fun _ _ hu _ hv => T.mul_level hu hv
  dim := dim
  cover hc a b g hp _ _ := cover hc a b g hp
  wall := fun hc hp => S.mem hc hp
  zero := fun hc hp h0 => S.sigma_zero hc hp h0
  add := fun hc hp hq sm => S.sigma_add hc hp hq sm
  alt := fun hc hp hq a => S.sigma_alt hc hp hq a
  triangle hi hj ne k t rat pos lt := S.triangle hi hj ne k t rat pos lt

end Sites

end MakeInput

theorem couplingInputTheory :
    Conjectures.Bsd.C06StageSig.CouplingInputTheory where
  input T _ _ _ := {
    exists_specs c := by
      letI := AG.cohigher
      letI := cubeLaw
      letI := jetDivision
      letI := Curve.thetaPositive
      letI := unaryRR
      letI := unary
      letI := unaryDivide
      letI := unaryFactor
      letI := unaryCover
      letI := unaryStableInput
      letI := unaryStable
      letI := unaryShifts
      letI := unaryCoh
      letI := RRAux.cohomology
      letI := RRAux.elliptic
      letI := RRAux.diagonalization
      letI := RRAux.widths
      letI := RRAux.provide
      letI := Curve.widthRank
      letI := Kernel.divLES
      letI := Kernel.widthKernel
      obtain ⟨pt, inj, zero, neg, tors⟩ := exists_sites (c.curve T.E) KB
      let S : MakeInput.Sites T c := ⟨pt, inj, zero, neg, tors⟩
      exact ⟨_, S.specs⟩
  }

end Conjectures.Bsd.C05Coupling
