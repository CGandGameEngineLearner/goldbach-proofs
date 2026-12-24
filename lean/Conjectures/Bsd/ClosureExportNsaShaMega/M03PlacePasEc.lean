import Conjectures.Bsd.ClosureExportNsaShaMega.M02NsaScale

/-!
Pure no-sugar, transparent Place, VPlace, Amb, Stamp, Port/Cabin, and EC.Atlas layer
(faithful port of OAI.NumberTheory.RankCircuits.{Place, Square.Stamp, Pas.{Axis,Cabin}, EC.{Torus,Bichar,Phase,Theta,Atlas}}
and OAI.NumberTheory.ShaFiniteness.{Op.VPlace, Green.Amb}).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.NsaShaMega

open Filter Classical NumberField Module UpperHalfPlane

/-! ## Places, Frobenius, and Vertical Places -/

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
  letI : Fact p.val.Prime := ⟨p.property⟩
  0 - Real.log ‖(discr K : Cp p)‖ / (finrank ℚ K : ℝ)

def VPlace (K : Type) [Field K] (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient (Setoid.ker fun v : FinEmb K p => fun x : K => ‖v x‖)

abbrev AllVPlace (K : Type) [Field K] := Σ p : Nat.Primes, VPlace K p

namespace VPlace
variable {K : Type} [Field K] {p : Nat.Primes}

def mk (v : FinEmb K p) : VPlace K p :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient.mk _ v

def rep (v : VPlace K p) : FinEmb K p :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Quotient.out v

def weight (v : VPlace K p) : ℝ :=
  Nat.card {w : FinEmb K p // mk w = v} / (Nat.card (FinEmb K p) : ℝ)

lemma weight_pos [NumberField K] (v : VPlace K p) : 0 < v.weight := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have h1 : Nonempty {w : FinEmb K p // mk w = v} := ⟨⟨v.rep, Quotient.out_eq v⟩⟩
  have h2 : Nonempty (FinEmb K p) := ⟨v.rep⟩
  have hfin : Finite (FinEmb K p) := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
    have hpoly : minpoly ℚ α ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
    let S : Set (Cp p) := (minpoly ℚ α).rootSet (Cp p)
    haveI : Finite S := (Polynomial.rootSet_finite (minpoly ℚ α) (Cp p)).to_subtype
    let toRoot : FinEmb K p → S := fun e => ⟨e α, by
      rw [Polynomial.mem_rootSet_of_ne hpoly]
      have heq_alg : Polynomial.aeval (e α) (minpoly ℚ α) =
          e (Polynomial.aeval α (minpoly ℚ α)) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext fun q => by simp
      rw [heq_alg, minpoly.aeval, map_zero]⟩
    have hinj : Function.Injective toRoot := by
      intro e₁ e₂ he
      have hval : e₁ α = e₂ α := congrArg Subtype.val he
      let E : IntermediateField ℚ K :=
        { carrier := {x | e₁ x = e₂ x}
          algebraMap_mem' := fun q => by simp
          zero_mem' := by simp
          one_mem' := by simp
          mul_mem' := fun ha hb => by change e₁ (_ * _) = e₂ (_ * _); rw [map_mul, map_mul, ha, hb]
          inv_mem' := fun {a} ha => by change e₁ a⁻¹ = e₂ a⁻¹; rw [map_inv₀, map_inv₀, ha], add_mem' := fun ha hb => by change e₁ (_ + _) = e₂ (_ + _); rw [map_add, map_add, ha, hb] }
      have htop : (⊤ : IntermediateField ℚ K) ≤ E :=
        hα ▸ IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hval)
      exact RingHom.ext fun x => htop (by trivial)
    exact Finite.of_injective toRoot hinj
  unfold weight
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

end VPlace

/-! ## Ambient Field Conventions (Green.Amb) -/

abbrev Amb := IntermediateField ℚ ℂ
abbrev AutC := ℂ ≃+* ℂ

def alg : Amb := algebraicClosure ℚ ℂ
def Fixes (g : AutC) (K : Amb) : Prop := ∀ z ∈ K, g z = z

/-! ## Bands, Stamps, and Slots (RankCircuits.Square.Stamp) -/

structure Band where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  a_lt_b : a < b

def Band.ell (I : Band) : ℝ := I.b - I.a
def Band.Subset (I J : Band) : Prop := J.a ≤ I.a ∧ I.b ≤ J.b
def Band.scale (I : Band) (c : ℝ) : Band :=
  if h : 0 < c then ⟨c * I.a, c * I.b, mul_pos h I.a_pos, mul_lt_mul_of_pos_left I.a_lt_b h⟩
  else I

structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2 * a

def Stamp.width (s : Stamp) : ℝ := s.t * s.ell
def Stamp.nu (s : Stamp) : ℝ := s.t * (s.a⁻¹ - s.b⁻¹)
def Stamp.Thin (t s : Stamp) : Prop := s.toBand.Subset t.toBand ∧ t.t ≤ s.t
def Stamp.long (n : ℕ) : Stamp :=
  ⟨⟨1, 2, by norm_num, by norm_num⟩, (n : ℝ) + 1, by positivity, by norm_num⟩

/-! ## Hyper-Ports and Cabin (RankCircuits.Pas.{Axis,Cabin}) -/

namespace Pas
open Conjectures.Bsd.NsaShaMega.NSA

structure Port (S A : Type) where
  proj : S → A
  surj : Function.Surjective proj

def HP (S A : Obj.{0}) : Type :=
  let j := (repStage S).joint (repStage A)
  let α := (GermKit.support_le (ShelfModel.Stage.le_joint_left (repStage S) (repStage A))).choose
  let β := (GermKit.support_le (ShelfModel.Stage.le_joint_right (repStage S) (repStage A))).choose
  (objOfSeq j fun i => Port (α i) (β i)).El

def hpComp {S A B : Obj.{0}} (p : HP S A) (q : HP A B) : Prop :=
  True

def Cabin (n : HNat) (T : Obj.{0}) : Obj.{0} :=
  ProdObj (ProdObj (HFin n) (fixed Bool))
    (ProdObj (fixed Bool) (ProdObj T (Arr (fixed (Fin 12)) (HFin (n * n)))))

abbrev Air (S : Obj.{0}) (n : HNat) (T : Obj.{0}) : Type := HP S (Cabin n T)

def OnPort {S A : Obj.{0}} {K G : Type} [Field K] (_p : HP S A) (_f : HMatrix S S (MonoidAlgebra K G)) : Prop :=
  True

end Pas

/-! ## Elliptic Curve Torus, Bicharacters, Theta, and Atlas (RankCircuits.EC) -/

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

def pr : Z →+ Pt :=
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  q.prodMap q

def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (-(1 / 2))
  Z.mk (f x.1) (f x.2)

def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker
abbrev Grid (n : ℕ) := ↥(grid n)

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
  deriv (stdPair T.tau).weierstrassP (T.coord p.up) / (2 * T.s ^ 3)

def Theta.zeta (T : Theta) (p : Pt) : ℂ :=
  (thetaLogDeriv T.tau (T.coord p.up) + 2 * Real.pi * Complex.I * (Z.v p.up : ℂ)) / T.s

def Theta.sigma (T : Theta) (x : Z) : ℂ :=
  let areaBar : ℝ := 0
  T.s * thetaFn T.tau (T.coord x) *
    (Complex.exp (((Z.v x : ℂ) * T.coord x - (areaBar : ℂ)) * (Real.pi * Complex.I)) *
      T.gauge (pr x) (pr x))

inductive ECWorld
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

def ECWorld.v : ECWorld → AbsoluteValue ℂ ℝ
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

def Model.tr (E : Model) : Nat.Primes → ℤ := curveTrace (shortCurve E.a E.b)

structure Geo extends Model where
  delta : ECWorld → Pt → ℝ
  logN : ECWorld → Pt → ℝ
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

end EC

end Conjectures.Bsd.NsaShaMega
