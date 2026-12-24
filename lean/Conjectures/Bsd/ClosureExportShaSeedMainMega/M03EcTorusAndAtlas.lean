import Conjectures.Bsd.ClosureExportShaSeedMainMega.M02PlaceAndDivisor

/-!
Pure no-sugar, transparent port of OAI.NumberTheory.RankCircuits.EC.{Torus,Bichar,Theta,Atlas,Disk}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaSeedMainMega.EC

open Function UpperHalfPlane

/-! ## Universal Cover, Torus, and Torsion Grid -/

def Z := ℝ × ℝ

instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
instance : NormedSpace ℝ Z := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : NormedSpace ℚ Z := inferInstanceAs (NormedSpace ℚ (ℝ × ℝ))
instance : IsAddTorsionFree Z := inferInstanceAs (IsAddTorsionFree (ℝ × ℝ))

def Z.mk (u v : ℝ) : Z := (u, v)
def Z.u (z : Z) : ℝ := z.1
def Z.v (z : Z) : ℝ := z.2
def Z.area (x y : Z) : ℝ := Z.u x * Z.v y - Z.v x * Z.u y

def Pt := UnitAddCircle × UnitAddCircle

instance : NormedAddCommGroup Pt :=
  inferInstanceAs (NormedAddCommGroup (UnitAddCircle × UnitAddCircle))

def Pt.coord : Pt ≃+ UnitAddCircle × UnitAddCircle := AddEquiv.refl _

def pr : Z →+ Pt :=
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  Pt.coord.symm.toAddMonoidHom.comp (q.prodMap q)

lemma coord_pr (z : Z) : Pt.coord (pr z) = (↑(Z.u z), ↑(Z.v z)) := rfl

lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  rw [← Pt.coord.injective.eq_iff, coord_pr, map_zero, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨i, h⟩, ⟨j, e⟩⟩
    exact ⟨i, j, Prod.ext h.symm e.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (-(1 / 2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)

lemma pr_up (x : Pt) : pr x.up = x :=
  Pt.coord.injective (Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco)

lemma pr_surjective : Surjective pr := fun x => ⟨_, pr_up x⟩

def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker
abbrev Grid (n : ℕ) := ↥(grid n)

lemma mem_grid {n : ℕ} {x : Pt} : x ∈ grid n ↔ n • x = 0 := Iff.rfl

namespace Grid

variable {n : ℕ} [NeZero n]

def pair : ZMod n × ZMod n →+ Grid n :=
  let q : ZMod n × ZMod n →+ Pt :=
    Pt.coord.symm.toAddMonoidHom.comp (ZMod.toAddCircle.prodMap ZMod.toAddCircle)
  q.codRestrict (grid n) fun xy => by
    rw [mem_grid, ← map_nsmul, Prod.smul_mk]
    have hh (z : ZMod n) : n • z = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [hh, hh]
    exact map_zero q

lemma coord_pair (x : ZMod n × ZMod n) :
    Pt.coord (pair x) = (ZMod.toAddCircle x.1, ZMod.toAddCircle x.2) := rfl

lemma pair_intCast (i j : ℤ) :
    (pair ((i : ZMod n), (j : ZMod n)) : Pt) = pr (Z.mk (i / (n : ℝ)) (j / (n : ℝ))) := by
  apply Pt.coord.injective
  rw [coord_pair, coord_pr]
  change (ZMod.toAddCircle (i : ZMod n), ZMod.toAddCircle (j : ZMod n)) = _
  simp only [ZMod.toAddCircle_intCast]
  rfl

lemma pair_bijective : Bijective (pair (n := n)) := by
  constructor
  · intro x y h
    replace h := congrArg (fun z : Grid n => Pt.coord z) h
    simp only [coord_pair, Prod.mk.injEq, (ZMod.toAddCircle_injective n).eq_iff] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := pr_surjective x
    rw [mem_grid, ← map_nsmul, pr_eq_zero_iff] at hx
    obtain ⟨i, j, h⟩ := hx
    refine ⟨(i, j), Subtype.ext ?_⟩
    rw [pair_intCast]
    change _ = pr z
    apply congrArg pr
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have h1 : n • z.1 = (i : ℝ) := congrArg Prod.fst h
    have h2 : n • z.2 = (j : ℝ) := congrArg Prod.snd h
    rw [nsmul_eq_mul] at h1 h2
    apply Prod.ext
    · change (i : ℝ) / (n : ℝ) = z.1; rw [div_eq_iff hn, mul_comm]; exact h1.symm
    · change (j : ℝ) / (n : ℝ) = z.2; rw [div_eq_iff hn, mul_comm]; exact h2.symm

def ofPair : ZMod n × ZMod n ≃+ Grid n := AddEquiv.ofBijective pair pair_bijective

instance : Fintype (Grid n) := Fintype.ofEquiv _ ofPair.toEquiv

lemma card : Fintype.card (Grid n) = n ^ 2 := by
  rw [← Fintype.card_congr (ofPair (n := n)).toEquiv, Fintype.card_prod, ZMod.card, sq]

end Grid

/-! ## Bicharacters, Theta Data, World, Model, and Geo -/

structure Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] where
  toFun : A → A → M
  nz : ∀ x y, toFun x y ≠ 0
  left : ∀ x y z, toFun (x + y) z = toFun x z * toFun y z
  right : ∀ x y z, toFun x (y + z) = toFun x y * toFun x z

instance {A M : Type*} [AddCommGroup A] [CommGroupWithZero M] :
    CoeFun (Bichar A M) (fun _ => A → A → M) := ⟨Bichar.toFun⟩

def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have him : a * (τ : ℂ).im = 0 := by
      have := congrArg Complex.im e
      simpa [Complex.real_smul] using this
    have ha : a = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    subst ha
    have hre : b = 0 := by
      have := congrArg Complex.re e
      simpa [Complex.real_smul] using this
    exact ⟨rfl, hre⟩

def qPochhammer (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q ^ n)
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
def exQ (z : ℂ) : ℂ := Complex.exp (tatePeriod * z)

def thetaFn (t z : ℂ) : ℂ :=
  exQ (-(z / 2)) * qPochhammer (exQ t) (exQ z) * qPochhammer (exQ t) (exQ (t - z)) /
    (-tatePeriod * qPochhammer (exQ t) (exQ t) ^ 2)

def thetaLogDeriv (t z : ℂ) : ℂ := deriv (thetaFn t) z / thetaFn t z

structure Theta where
  tau : ℍ
  s : ℂ
  sne : s ≠ 0
  gauge : Bichar Pt ℂ

def Theta.coord (T : Theta) (z : Z) : ℂ := (Z.v z : ℂ) * (T.tau : ℂ) + (Z.u z : ℂ)

def Theta.x (T : Theta) (p : Pt) : ℂ :=
  (stdPair T.tau).weierstrassP (T.coord p.up) / T.s ^ 2

def Theta.y (T : Theta) (p : Pt) : ℂ :=
  (stdPair T.tau).derivWeierstrassP (T.coord p.up) / (2 * T.s ^ 3)

def Theta.zeta (T : Theta) (p : Pt) : ℂ :=
  (thetaLogDeriv T.tau (T.coord p.up) + 2 * Real.pi * Complex.I * (Z.v p.up : ℂ)) / T.s

def Theta.sigma (T : Theta) (x : Z) : ℂ :=
  T.s * thetaFn T.tau (T.coord x) *
    (Complex.exp ((Z.v x : ℂ) * T.coord x * (Real.pi * Complex.I)) * T.gauge (pr x) (pr x))

inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | @World.fin p g =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    (NormedField.toAbsoluteValue (Cp p)).comp g.toRingHom.injective

def shortCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩

def curveTrace (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point)

structure Model where
  T : Theta
  a : ℤ
  b : ℤ
  g2 : (stdPair T.tau).g₂ = -4 * (a : ℂ) * T.s ^ 4
  g3 : (stdPair T.tau).g₃ = -4 * (b : ℂ) * T.s ^ 6
  disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  auto : (ℂ ≃+* ℂ) → Pt ≃+ Pt
  auto_x : ∀ g P, T.x (auto g P) = g (T.x P)
  auto_y : ∀ g P, T.y (auto g P) = g (T.y P)

def Model.Good (E : Model) (p : Nat.Primes) : Prop :=
  5 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ 4 * E.a ^ 3 + 27 * E.b ^ 2

def Model.tr (E : Model) : Nat.Primes → ℤ := curveTrace (shortCurve E.a E.b)

open Classical in
def Model.rho (E : Model) : World → Pt → ℝ
  | .inf g, P => ‖E.auto g P‖
  | w@(.fin _), P =>
    if P = 0 then 0 else (Real.sqrt (max 1 (w.v (E.T.x P))))⁻¹

structure Geo extends Model where
  delta : World → Pt → ℝ
  logN : World → Pt → ℝ
  metric : ∀ w z, w.v (T.sigma z) = delta w (pr z) * Real.exp (logN w (pr z))
  quadratic : ∀ w P Q, logN w (P + Q) + logN w (P - Q) = 2 * (logN w P + logN w Q)
  Cgeo : ℕ
  Cgeo_pos : 0 < Cgeo
  coeff : a.natAbs + b.natAbs ≤ Cgeo
  x_metric : ∀ w P, P ≠ 0 →
    delta w P ^ 2 * max 1 (w.v (T.x P)) ∈ Set.Icc ((1 : ℝ) / Cgeo) Cgeo
  arch_upper : ∀ g P, delta (.inf g) P ≤ Cgeo * ‖auto g P‖
  arch_lower : ∀ g P, ‖auto g P‖ ≤ Cgeo * delta (.inf g) P
  x_exact : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    letI : Fact p.val.Prime := ⟨p.property⟩
    toModel.Good p ∨ 1 < ‖g (T.x P)‖ →
    delta (.fin g) P ^ 2 * max 1 ‖g (T.x P)‖ = 1

end Conjectures.Bsd.ShaSeedMainMega.EC
