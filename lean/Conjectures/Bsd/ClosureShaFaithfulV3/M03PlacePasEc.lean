import Conjectures.Bsd.ClosureShaFaithfulV3.M02NsaScale

/-!
Pure no-sugar, transparent Place, VPlace, Amb, Stamp, Port/Cabin, and EC.Atlas layer
(faithful port of OAI.NumberTheory.RankCircuits.{Place, Square.Stamp, Pas.{Axis,Cabin}, EC.{Torus,Bichar,Phase,Theta,Atlas}}
and OAI.NumberTheory.ShaFiniteness.{Op.VPlace, Green.Amb}).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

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
open Conjectures.Bsd.ShaFaithfulV3.NSA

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

/-! ### Hamel projection, turn, and alternating phase (verbatim OAI RankCircuits/EC/Phase.lean) -/

private lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  change (QuotientAddGroup.mk z.1, QuotientAddGroup.mk z.2) = ((0 : UnitAddCircle), (0 : UnitAddCircle)) ↔ _
  rw [Prod.ext_iff]
  have h1 : (QuotientAddGroup.mk z.1 : UnitAddCircle) = 0 ↔ ∃ i : ℤ, z.1 = i := by
    simpa [zsmul_eq_mul, mul_one, eq_comm] using (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := z.1))
  have h2 : (QuotientAddGroup.mk z.2 : UnitAddCircle) = 0 ↔ ∃ j : ℤ, z.2 = j := by
    simpa [zsmul_eq_mul, mul_one, eq_comm] using (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := z.2))
  rw [h1, h2]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; exact ⟨i, j, Prod.ext hi hj⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

private lemma bichar_zero_left {A M : Type*} [AddCommGroup A] [CommGroupWithZero M]
    (B : Bichar A M) (y : A) : B 0 y = 1 := by
  have h := B.left 0 0 y
  rw [zero_add] at h
  have hnz := B.nz 0 y
  have h2 : B 0 y * 1 = B 0 y * B 0 y := by simpa using h
  exact (mul_left_cancel₀ hnz h2).symm

private lemma bichar_zero_right {A M : Type*} [AddCommGroup A] [CommGroupWithZero M]
    (B : Bichar A M) (x : A) : B x 0 = 1 := by
  have h := B.right x 0 0
  rw [zero_add] at h
  have hnz := B.nz x 0
  have h2 : B x 0 * 1 = B x 0 * B x 0 := by simpa using h
  exact (mul_left_cancel₀ hnz h2).symm

structure Hamel where
  proj : Z →+ Z
  period : ∀ z, pr z = 0 → proj z = z
  tors : ∀ z, ∃ n : ℕ, 0 < n ∧ pr (n • proj z) = 0

private lemma hamel_exists : Nonempty Hamel := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let g : Z →+ Z := {
    toFun := fun z => Z.mk (f (Z.u z)) (f (Z.v z))
    map_zero' := by
      apply Prod.ext
      · change ((f 0 : ℚ) : ℝ) = 0; simp
      · change ((f 0 : ℚ) : ℝ) = 0; simp
    map_add' := fun x y => by
      have hu : Z.u (x + y) = Z.u x + Z.u y := rfl
      have hv : Z.v (x + y) = Z.v x + Z.v y := rfl
      apply Prod.ext
      · change ((f (Z.u (x + y)) : ℚ) : ℝ) = ((f (Z.u x) : ℚ) : ℝ) + ((f (Z.u y) : ℚ) : ℝ)
        rw [hu, map_add]; push_cast; rfl
      · change ((f (Z.v (x + y)) : ℚ) : ℝ) = ((f (Z.v x) : ℚ) : ℝ) + ((f (Z.v y) : ℚ) : ℝ)
        rw [hv, map_add]; push_cast; rfl
  }
  refine ⟨⟨g, ?_, ?_⟩⟩
  · intro z hz
    obtain ⟨i, j, rfl⟩ := (pr_eq_zero_iff z).mp hz
    have hh (a : ℤ) : ((f (a : ℝ) : ℚ) : ℝ) = (a : ℝ) := by
      have hm := map_zsmul f a (1 : ℝ)
      rw [hf, zsmul_eq_mul, mul_one, zsmul_eq_mul, mul_one] at hm
      exact_mod_cast hm
    apply Prod.ext
    · exact hh i
    · exact hh j
  · intro z
    change ∃ n : ℕ, 0 < n ∧ pr (n • Z.mk (f (Z.u z)) (f (Z.v z))) = 0
    generalize f (Z.u z) = a, f (Z.v z) = b
    refine ⟨a.den * b.den, Nat.mul_pos a.den_pos b.den_pos, ?_⟩
    rw [pr_eq_zero_iff]
    refine ⟨a.num * b.den, a.den * b.num, ?_⟩
    have ha := congrArg (fun t : ℚ => (t : ℝ)) a.den_mul_eq_num
    have hb := congrArg (fun t : ℚ => (t : ℝ)) b.den_mul_eq_num
    push_cast at ha hb
    apply Prod.ext
    · change (a.den * b.den) • (a : ℝ) = ((a.num * b.den : ℤ) : ℝ)
      rw [nsmul_eq_mul]; push_cast; nlinarith [ha]
    · change (a.den * b.den) • (b : ℝ) = ((a.den * b.num : ℤ) : ℝ)
      rw [nsmul_eq_mul]; push_cast; nlinarith [hb]

def bar : Z →+ Z := hamel_exists.some.proj

def turn : AddChar ℝ ℂ where
  toFun x := Complex.exp ((x : ℂ) * (Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intro x y; simp [add_mul, Complex.exp_add]

def phase : Bichar Z ℂ where
  toFun x y := turn (Z.area (bar x) (bar y))
  nz _ _ := Complex.exp_ne_zero _
  left x y z := by
    change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]; congr 1
    have hu : Z.u (bar x + bar y) = Z.u (bar x) + Z.u (bar y) := rfl
    have hv : Z.v (bar x + bar y) = Z.v (bar x) + Z.v (bar y) := rfl
    simp only [map_add, Z.area, hu, hv]
    push_cast; ring
  right x y z := by
    change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]; congr 1
    have hu : Z.u (bar y + bar z) = Z.u (bar y) + Z.u (bar z) := rfl
    have hv : Z.v (bar y + bar z) = Z.v (bar y) + Z.v (bar z) := rfl
    simp only [map_add, Z.area, hu, hv]
    push_cast; ring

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

/-- Verbatim OAI RankCircuits/EC/Theta.lean:64: preserves - Z.area (bar x) y. -/
def Theta.q (T : Theta) : Bichar Z ℂ where
  toFun x y :=
    Complex.exp (((Z.v x : ℂ) * T.coord y - (Z.area (bar x) y : ℂ)) * (Real.pi * Complex.I)) *
      T.gauge (pr x) (pr y)
  nz _ _ := mul_ne_zero (Complex.exp_ne_zero _) (T.gauge.nz _ _)
  left x y z := by
    rw [map_add pr, T.gauge.left,
      mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _, ← Complex.exp_add]
    congr 2
    have h1 : Z.u (bar (x + y)) = Z.u (bar x) + Z.u (bar y) := by rw [map_add]; rfl
    have h2 : Z.v (bar (x + y)) = Z.v (bar x) + Z.v (bar y) := by rw [map_add]; rfl
    have hv : Z.v (x + y) = Z.v x + Z.v y := rfl
    rw [Z.area, Z.area, Z.area, h1, h2, hv]
    push_cast; ring
  right x y z := by
    rw [map_add pr, T.gauge.right,
      mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _, ← Complex.exp_add]
    congr 2
    have hu : Z.u (y + z) = Z.u y + Z.u z := rfl
    have hv : Z.v (y + z) = Z.v y + Z.v z := rfl
    simp only [Theta.coord, Z.area, hu, hv]
    push_cast; ring

def Theta.lin (T : Theta) : Bichar Z ℂ where
  toFun x y := Complex.exp (2 * Real.pi * Complex.I * (Z.v x : ℂ) * T.coord y)
  nz _ _ := Complex.exp_ne_zero _
  left x y z := by
    rw [← Complex.exp_add]; congr 1
    have hv : Z.v (x + y) = Z.v x + Z.v y := rfl
    rw [hv]; push_cast; ring
  right x y z := by
    rw [← Complex.exp_add]; congr 1
    have hu : Z.u (y + z) = Z.u y + Z.u z := rfl
    have hv : Z.v (y + z) = Z.v y + Z.v z := rfl
    simp only [Theta.coord, hu, hv]; push_cast; ring

def Theta.frame (T : Theta) : Bichar Z ℂ where
  toFun x y := T.q x y * T.q y x / T.lin x y
  nz x y := div_ne_zero (mul_ne_zero (T.q.nz x y) (T.q.nz y x)) (T.lin.nz x y)
  left x y z := by
    rw [T.q.left, T.q.right, T.lin.left]; ring
  right x y z := by
    rw [T.q.right, T.q.left, T.lin.right]; ring

/-- Verbatim OAI RankCircuits/EC/Theta.lean:97: sigma = s * theta(coord x) * q(x, x). -/
def Theta.sigma (T : Theta) (x : Z) : ℂ :=
  T.s * thetaFn T.tau (T.coord x) * T.q x x

def Theta.psi (T : Theta) (z x : Z) : ℂ :=
  T.sigma (x + z) * phase z x

def eps (x : Z) : ℂ :=
  turn (Z.u x ^ 2 + Z.u x * Z.v x + Z.v x ^ 2)

def mult (l x : Z) : ℂ :=
  eps l * phase l x

def Period (d : ℤ) (f : Z → ℂ) : Prop :=
  ∀ ⦃l⦄, pr l = 0 → ∀ x, f (l + x) = mult l x ^ d * f x

def Theta.changeAt (T : Theta) (d : ℤ) (z x y : Z) : ℂ :=
  (T.q y y * T.frame x y) ^ d * (T.frame z y * phase z y)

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

end Conjectures.Bsd.ShaFaithfulV3
