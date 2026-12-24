import Conjectures.Bsd.ClosureExportErUpperMegaA.M02NsaObjScale

/-!
Transparent PlaceAPI, EC.Env / EC.Existence, SPD binary geometry, and
Assembly.Param / Assembly.Gear interfaces.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Place/API.lean:15-48
- OAI/NumberTheory/RankCircuits/EC/{Torus,Bichar,Phase,Theta,Atlas}.lean
- OAI/NumberTheory/RankCircuits/SPD/Binary.lean:15-90
- OAI/NumberTheory/RankCircuits/Assembly/{Param,Gain}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA

open Filter Classical NumberField Module UpperHalfPlane Matrix

abbrev Cp (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  PadicComplex p.val

abbrev Arch (K : Type*) [Field K] := K →+* ℂ
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs {K : Type*} [Field K] : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e =>
    letI : Fact e.1.val.Prime := ⟨e.1.property⟩
    (NormedField.toAbsoluteValue (Cp e.1)).comp e.2.injective

def psum {K : Type*} [Field K] [NumberField K] (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

def placeHt {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  psum (fun v => Real.posLog (v.abs x))

def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

def frobeniusAt {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  by
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact (-Real.log ‖(discr K : Cp p)‖) / (finrank ℚ K : ℝ)

def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∑ᶠ p : Nat.Primes, diffLog K p

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + Real.log (finrank ℚ K)) ^ 2 + rdLog K

structure Divisor (K : Type*) [Field K] [NumberField K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in Filter.cofinite, val v = 0

def Divisor.deg {K : Type*} [Field K] [NumberField K] (a : Divisor K) : ℝ :=
  psum a.val

class PlaceAPI : Prop where
  approx {K : Type} [Field K] [NumberField K] (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in Filter.cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ x ≠ 0, ∀ v : Place K, v.abs (x - b v) ≤ Real.exp (a.val v)
  unram_iff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹
  frobeniusAt_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) :
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v
  frobeniusAt_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K) :
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    diffLog K p ≤ Real.log p.val - Real.log ‖(finrank ℚ K : Cp p)‖
  rdLog_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ Real.log (finrank ℚ K) + ∑ p ∈ s, Real.log p.val
  exists_split (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

namespace EC

def Z := ℝ × ℝ
instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
instance : NormedSpace ℝ Z := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : NormedSpace ℚ Z := inferInstanceAs (NormedSpace ℚ (ℝ × ℝ))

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

def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (-(1 / 2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)

def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker
abbrev Grid (n : ℕ) := ↥(grid n)

structure Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] where
  toFun : A → A → M
  nz : ∀ x y, toFun x y ≠ 0
  left : ∀ x y z, toFun (x + y) z = toFun x z * toFun y z
  right : ∀ x y z, toFun x (y + z) = toFun x y * toFun x z

instance {A M : Type*} [AddCommGroup A] [CommGroupWithZero M] :
    FunLike (Bichar A M) A (A → M) where
  coe := Bichar.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

lemma Bichar.add_left {A M : Type*} [AddCommGroup A] [CommGroupWithZero M]
    (B : Bichar A M) (x y z : A) : B (x + y) z = B x z * B y z := B.left x y z

lemma Bichar.add_right {A M : Type*} [AddCommGroup A] [CommGroupWithZero M]
    (B : Bichar A M) (x y z : A) : B x (y + z) = B x y * B x z := B.right x y z

lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  rw [← Pt.coord.injective.eq_iff]
  change (↑(Z.u z), ↑(Z.v z)) = ((0 : UnitAddCircle), (0 : UnitAddCircle)) ↔ _
  rw [Prod.ext_iff]
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨⟨i, h⟩, ⟨j, e⟩⟩ => ⟨i, j, Prod.ext h.symm e.symm⟩,
    fun ⟨i, j, h⟩ => ⟨⟨i, (congrArg Prod.fst h).symm⟩, ⟨j, (congrArg Prod.snd h).symm⟩⟩⟩

structure Hamel where
  proj : Z →+ Z
  period : ∀ z, pr z = 0 → proj z = z
  tors : ∀ z, ∃ n : ℕ, 0 < n ∧ pr (n • proj z) = 0

lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun := fun z => Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := Prod.ext
      (show ((f (0 : ℝ) : ℚ) : ℝ) = (0 : ℝ) by simp)
      (show ((f (0 : ℝ) : ℚ) : ℝ) = (0 : ℝ) by simp)
    map_add' := fun x y => Prod.ext
      (show ((f (x.1 + y.1) : ℚ) : ℝ) = (f x.1 : ℝ) + (f y.1 : ℝ) by rw [map_add]; push_cast; rfl)
      (show ((f (x.2 + y.2) : ℚ) : ℝ) = (f x.2 : ℝ) + (f y.2 : ℝ) by rw [map_add]; push_cast; rfl)
  }
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, j, rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : f a = a := by simpa [hf] using map_zsmul f a (1 : ℝ)
    exact Prod.ext
      (show ((f (i : ℝ) : ℚ) : ℝ) = (i : ℝ) by rw [hh]; push_cast; rfl)
      (show ((f (j : ℝ) : ℚ) : ℝ) = (j : ℝ) by rw [hh]; push_cast; rfl)
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ => (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ => (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    refine Prod.ext ?_ ?_
    · change ((a.den * b.den : ℕ) • (a : ℝ)) = ((a.num * b.den : ℤ) : ℝ)
      rw [nsmul_eq_mul]; push_cast; rw [← ha]; ring
    · change ((a.den * b.den : ℕ) • (b : ℝ)) = ((a.den * b.num : ℤ) : ℝ)
      rw [nsmul_eq_mul]; push_cast; rw [← hb]; ring

def bar : Z →+ Z := hamel_exists.some.proj

def turn : AddChar ℝ ℂ where
  toFun x := Complex.exp ((x : ℂ) * (Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [add_mul, Complex.exp_add]

def phase : Bichar Z ℂ where
  toFun x y := turn (Z.area (bar x) (bar y))
  nz _ _ := Complex.exp_ne_zero _
  left x y z := by rw [← AddChar.map_add_eq_mul]; congr 1; simp only [map_add, Z.area, Z.u, Z.v]; change ((bar x).1 + (bar y).1) * (bar z).2 - ((bar x).2 + (bar y).2) * (bar z).1 = _; ring
  right x y z := by rw [← AddChar.map_add_eq_mul]; congr 1; simp only [map_add, Z.area, Z.u, Z.v]; change (bar x).1 * ((bar y).2 + (bar z).2) - (bar x).2 * ((bar y).1 + (bar z).1) = _; ring

def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
def P (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q ^ n)
def ex (z : ℂ) : ℂ := Complex.exp (tatePeriod * z)
def theta (t z : ℂ) : ℂ :=
  ex (-(z / 2)) * P (ex t) (ex z) * P (ex t) (ex (t - z)) / (-tatePeriod * P (ex t) (ex t) ^ 2)

lemma indep_real (τ : ℍ) {a b c d : ℝ} (e : a * (τ : ℂ) + b = c * (τ : ℂ) + d) :
    a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e

def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)

structure Theta where
  tau : ℍ
  s : ℂ
  sne : s ≠ 0
  gauge : Bichar Pt ℂ

namespace Theta
variable (T : Theta)

def coord : Z →ₗ[ℝ] ℂ where
  toFun z := Z.v z * (T.tau : ℂ) + Z.u z
  map_add' := fun x y => by
    change ((x.2 + y.2 : ℝ) : ℂ) * (T.tau : ℂ) + ((x.1 + y.1 : ℝ) : ℂ) =
      ((x.2 : ℝ) : ℂ) * (T.tau : ℂ) + ((x.1 : ℝ) : ℂ) + (((y.2 : ℝ) : ℂ) * (T.tau : ℂ) + ((y.1 : ℝ) : ℂ))
    push_cast; ring
  map_smul' := fun t x => by
    change ((t * x.2 : ℝ) : ℂ) * (T.tau : ℂ) + ((t * x.1 : ℝ) : ℂ) =
      t • (((x.2 : ℝ) : ℂ) * (T.tau : ℂ) + ((x.1 : ℝ) : ℂ))
    rw [Complex.real_smul]; push_cast; ring

def q : Bichar Z ℂ where
  toFun x y := Complex.exp (((Z.v x : ℂ) * T.coord y - Z.area (bar x) y) * (Real.pi * Complex.I)) *
    T.gauge (pr x) (pr y)
  nz x y := mul_ne_zero (Complex.exp_ne_zero _) (T.gauge.nz (pr x) (pr y))
  left x y z := by
    rw [map_add pr, T.gauge.add_left, mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _,
      ← Complex.exp_add]
    congr 2
    rw [map_add bar]
    change (((x.2 + y.2 : ℝ) : ℂ) * T.coord z -
        ((((bar x).1 + (bar y).1) * z.2 - ((bar x).2 + (bar y).2) * z.1 : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * Complex.I) =
      (((x.2 : ℝ) : ℂ) * T.coord z - (((bar x).1 * z.2 - (bar x).2 * z.1 : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * Complex.I) +
      (((y.2 : ℝ) : ℂ) * T.coord z - (((bar y).1 * z.2 - (bar y).2 * z.1 : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * Complex.I)
    push_cast; ring
  right x y z := by
    rw [map_add pr, T.gauge.add_right, mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _,
      ← Complex.exp_add]
    congr 2
    rw [map_add T.coord]
    change (((x.2 : ℝ) : ℂ) * (T.coord y + T.coord z) -
        (((bar x).1 * (y.2 + z.2) - (bar x).2 * (y.1 + z.1) : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * Complex.I) =
      (((x.2 : ℝ) : ℂ) * T.coord y - (((bar x).1 * y.2 - (bar x).2 * y.1 : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * Complex.I) +
      (((x.2 : ℝ) : ℂ) * T.coord z - (((bar x).1 * z.2 - (bar x).2 * z.1 : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * Complex.I)
    push_cast; ring

def sigma (x : Z) : ℂ := T.s * theta T.tau (T.coord x) * T.q x x
def x (p : Pt) : ℂ := PeriodPair.weierstrassP (stdPair T.tau) (T.coord p.up) / T.s ^ 2
def y (p : Pt) : ℂ := PeriodPair.derivWeierstrassP (stdPair T.tau) (T.coord p.up) / (2 * T.s ^ 3)

end Theta

inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin (p := p) g =>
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

def Model.tr (E : Model) : Nat.Primes → ℤ :=
  curveTrace (shortCurve E.a E.b)

def Model.θ (E : Model) (p : Nat.Primes) : ℝ :=
  Real.arccos (E.tr p / (2 * Real.sqrt p.val))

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
    toModel.Good p ∨ 1 < ‖g (T.x P)‖ →
    delta (.fin g) P ^ 2 * max 1 ‖g (T.x P)‖ = 1

structure Base extends Geo where
  r : ℕ
  r_pos : 0 < r
  seed : AddSubgroup Pt
  seed_torsion : ∀ P ∈ seed, IsOfFinAddOrder P → P = 0
  seed_fixed : ∀ g P, P ∈ seed → auto g P = P
  vec : Pt →+ EuclideanSpace ℝ (Fin r)
  arch_seed : ∀ g P, P ∈ seed → logN (.inf g) P = ‖vec P‖ ^ 2
  fin_seed : ∀ {p : Nat.Primes} (g : ℂ ≃+* Cp p) P, P ∈ seed → logN (.fin g) P = 0
  ell : Nat.Primes
  ell_large : 11 ≤ ell.val
  ell_good : toModel.Good ell
  ell_seed : ∀ (g : ℂ ≃+* Cp ell) P, P ∈ seed → delta (.fin g) P < 1
  rad : ℤ
  rad_ne : rad ≠ 0
  ell_rad : ¬ (ell.val : ℤ) ∣ rad
  root : ℂ
  root_sq : root ^ 2 = (rad : ℂ)
  bad : Finset Nat.Primes
  ell_bad : ell ∈ bad
  clean_good : ∀ p, p ∉ bad → toModel.Good p
  clean_large : ∀ p, p ∉ bad → 11 ≤ p.val
  clean_rad : ∀ p, p ∉ bad → ¬ (p.val : ℤ) ∣ rad
  C : ℕ
  C_large : 100 ≤ C
  C_dom : r + Cgeo + bad.card + rad.natAbs ≤ C
  bad_le : ∀ p ∈ bad, p.val ≤ C
  dense : ∀ v, ∃ P ∈ seed, dist (vec P) v ≤ C
  sep : ∀ p ∈ bad, ∀ (g : ℂ ≃+* Cp p) P, P ≠ 0 →
    IsOfFinAddOrder P → 1 / (C : ℝ) ≤ delta (.fin g) P

def Base.ℓ (E : Base) : ℕ := E.ell.val
def Base.level (E : Base) (n : ℕ) : AddSubgroup Pt := E.seed.comap (nsmulAddMonoidHom n)
def Base.flip (E : Base) (p : Nat.Primes) : Bool := decide (¬ IsSquare (E.rad : ZMod p.val))
def Base.angle (E : Base) (p : Nat.Primes) : ℝ :=
  if E.flip p then E.θ p + Real.pi else E.θ p
def Base.Untwisted (E : Base) : Prop := E.rad = 1

def fullLevel (E : Base) (k : ℕ) : ℕ := 32 * (E.ℓ ^ k) ^ 32

def UnramifiedAt (K : Type*) [Field K] [CharZero K] (p : Nat.Primes) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ (e : FinEmb K p) (σ : K ≃ₐ[ℚ] K),
    (∀ x, ‖e x‖ ≤ 1 → ‖e (σ x) - e x‖ < 1) → σ = 1

structure Adequate (E : Base) (k : ℕ) (S : Subfield ℂ) : Prop where
  nf : NumberField S
  gal : IsGalois ℚ S
  unr : ∀ p, p ∉ E.bad → UnramifiedAt S p
  degree : Module.finrank ℚ S ∣ E.C * E.ℓ ^ (k * E.C)
  roots : ∀ z : ℂ, z ^ ((E.ℓ ^ k) ^ (256 + E.ℓ)) = 1 → z ∈ S
  root : E.root ∈ S
  x : ∀ P ∈ E.level (fullLevel E k), E.T.x P ∈ S
  y : ∀ P ∈ E.level (fullLevel E k), E.T.y P ∈ S
  sigma : ∀ z, pr z ∈ E.level (fullLevel E k) → E.T.sigma z ∈ S
  phase : ∀ z w, pr z ∈ E.level (fullLevel E k) → pr w ∈ E.level (fullLevel E k) → phase z w ∈ S

structure Env extends Base where
  sub : ℕ → Subfield ℂ
  adequate : ∀ k, C ≤ k → Adequate toBase k (sub k)

structure Base.Matches (E : Base) (W : WeierstrassCurve ℤ) (r : ℕ) : Prop where
  rank_or : r = 0 ∨ (r = E.r ∧ E.Untwisted)
  cos : ∀ p, p ∉ E.bad →
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace W p : ℝ)

def Admissible (W : WeierstrassCurve ℤ) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.Δ ≠ 0

def Existence : Prop :=
  ∀ W : WeierstrassCurve ℤ, Admissible W → ∀ r : ℕ,
    ∀ P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point, LinearIndependent ℤ P →
    ∃ E : Env, E.Matches W r

end EC

namespace SPD

def shear (t : ℝ) : GL (Fin 2) ℝ where
  val := Matrix.of ![![1, 0], ![t, 1]]
  inv := Matrix.of ![![1, 0], ![-t, 1]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

structure Mat2 where
  logH : ℝ
  logV : ℝ
  theta : ℝ

def hv (a b θ : ℝ) : Mat2 := ⟨a, b, θ⟩
def dsq (p q : Mat2) : ℝ :=
  let u := ((q.logH + q.logV) - (p.logH + p.logV)) / 2
  let tr := Real.exp (q.logH - p.logH) + Real.exp (q.logV - p.logV) +
    Real.exp (q.logV - p.logH) * (q.theta - p.theta) ^ 2
  let r := Real.arcosh (max 1 (tr / (2 * Real.exp u)))
  2 * (u ^ 2 + r ^ 2)

def chord (p q : Mat2) (t : ℝ) : Mat2 :=
  ⟨(1 - t) * p.logH + t * q.logH, (1 - t) * p.logV + t * q.logV, (1 - t) * p.theta + t * q.theta⟩

end SPD

namespace Assembly

structure Param where
  h : ℝ
  v : ℝ
  θ : ℝ
  c : ℝ

namespace Param

def row (p : Param) : SPD.Mat2 := SPD.hv p.h p.v p.θ
def dsq (r : ℝ) (p q : Param) : ℝ := SPD.dsq p.row q.row + r / 2 * (q.c - p.c) ^ 2
def ρ (r : ℝ) (p q : Param) : ℝ := Real.sqrt (dsq r p q)
def shear (p : Param) (k : ℝ) : Param := { p with θ := p.θ + k }
def y (v : ℝ) : Param := ⟨0, v, 0, 0⟩
def x (r m v : ℝ) : Param := ⟨r / m, v, 0, 2 / m⟩
def b (r : ℝ) : ℝ := 1 + 2 / r
def step (r : ℝ) (p : Param) (t : ℝ) : Param := { p with v := p.v + t, c := p.c + 2 * t / r }

def gain (r m v k : ℝ) : ℝ :=
  let t := (x r m 0).shear k
  m / 2 * (dsq r t (y v) - dsq r t (x r m v) - dsq r (x r m v) (y v))

end Param

structure Gear (r : ℝ) where
  m : ℝ
  hm : 1 ≤ m
  v : ℝ
  g : ℝ
  hg : 0 < g
  bracket : ∀ᶠ k in nhds (0 : ℝ), g * k ^ 2 ≤ Param.gain r m v k

def Gear.charge {r : ℝ} (G : Gear r) : ℝ := G.m * r * (Real.exp (2 / G.m) - 1)

end Assembly

end Conjectures.Bsd.ErUpperMegaA
