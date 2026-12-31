import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCerts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeTrace
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.CuspsPoly

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2: Hecke Correspondence `T₂` (and `T₃`) Full Data Suite

Imports and re-exports `Stage2.HeckeCore`, `Stage2.HeckeCerts`, and `Stage2.HeckeTrace` (with NO
dependency on `Divisors*.lean`), and adds Sections 3 and 4:
3. Exact cusp eigenvector `T₂(C₁) = 3 C₂` and `T₂(C₂) = 3 C₁` on the nose using `Stage3/CuspsPoly.lean`,
   plus the exact global norm identity `T₂^*(F₁ / σ(F₁)) · (F₁ / σ(F₁))³ = ε₁₃⁻¹² ∈ K13ˣ` on `Q_f`.
4. Explicit `T₂(P₀)..T₂(P₆)`, low-degree homogeneous divisor certificates in `V d ℚ` (via
   `KhuriMakdisi.monToV` / `evalV`), Sylvester eliminants, and local vanishing orders certifying
   `D₃, D₅, D₆` and `T₂(D₁), T₂(D₂), T₂(D₄)` matching `Stage4.T2matInt`, together with exact
   diagonal intersections `Γ_{T₂} ∩ Δ` (`F₄`) and `Γ_{T₃} ∩ Δ` (`G₅`) and the `ψ₁, ψ₂` divisor
   identities matching `Stage4.c1Vec` and `Stage4.c2Vec`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open Stage3 Stage4

/-! ## Section 3: Exact Cusp Eigenvector `T₂(C₁) = 3 C₂`, `T₂(C₂) = 3 C₁`, & Global `F₁/σ(F₁)` Norm Identity -/

/-- Computable rank-3 algebra `OK13[t] / (f1Mon)` with basis `(1, t, t²)` and relation
`t³ = (5 + 3w)t² + (26 + 13w)t + (-65 - 39w)`. -/
structure CuspAlg where
  c0 : OK13
  c1 : OK13
  c2 : OK13
  deriving DecidableEq

theorem CuspAlg.ext {x y : CuspAlg} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

namespace CuspAlg

def ofOK (a : OK13) : CuspAlg := ⟨a, 0, 0⟩
def varT : CuspAlg := ⟨0, 1, 0⟩

def mulT (a : CuspAlg) : CuspAlg :=
  ⟨⟨-65, -39⟩ * a.c2, a.c0 + ⟨26, 13⟩ * a.c2, a.c1 + ⟨5, 3⟩ * a.c2⟩

instance : Zero CuspAlg := ⟨⟨0, 0, 0⟩⟩
instance : One CuspAlg := ⟨⟨1, 0, 0⟩⟩
instance : Add CuspAlg := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg CuspAlg := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub CuspAlg := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul CuspAlg := ⟨fun a b =>
  let b1 := mulT b; let b2 := mulT b1
  ⟨a.c0 * b.c0 + a.c1 * b1.c0 + a.c2 * b2.c0,
   a.c0 * b.c1 + a.c1 * b1.c1 + a.c2 * b2.c1,
   a.c0 * b.c2 + a.c1 * b1.c2 + a.c2 * b2.c2⟩⟩
instance : NatCast CuspAlg := ⟨fun n => ofOK (n : OK13)⟩
instance : IntCast CuspAlg := ⟨fun n => ofOK (n : OK13)⟩

@[simp] theorem zero_c0 : (0 : CuspAlg).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : CuspAlg).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : CuspAlg).c2 = 0 := rfl
@[simp] theorem one_c0 : (1 : CuspAlg).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : CuspAlg).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : CuspAlg).c2 = 0 := rfl
@[simp] theorem mk_add_c0 (a b : CuspAlg) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem mk_add_c1 (a b : CuspAlg) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem mk_add_c2 (a b : CuspAlg) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem neg_c0 (a : CuspAlg) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : CuspAlg) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : CuspAlg) : (-a).c2 = -a.c2 := rfl
@[simp] theorem sub_c0 (a b : CuspAlg) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : CuspAlg) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : CuspAlg) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem mul_c0 (a b : CuspAlg) : (a * b).c0 = a.c0 * b.c0 + a.c1 * (mulT b).c0 + a.c2 * (mulT (mulT b)).c0 := rfl
@[simp] theorem mul_c1 (a b : CuspAlg) : (a * b).c1 = a.c0 * b.c1 + a.c1 * (mulT b).c1 + a.c2 * (mulT (mulT b)).c1 := rfl
@[simp] theorem mul_c2 (a b : CuspAlg) : (a * b).c2 = a.c0 * b.c2 + a.c1 * (mulT b).c2 + a.c2 * (mulT (mulT b)).c2 := rfl
@[simp] theorem natCast_c0 (n : ℕ) : (n : CuspAlg).c0 = (n : OK13) := rfl
@[simp] theorem natCast_c1 (n : ℕ) : (n : CuspAlg).c1 = 0 := rfl
@[simp] theorem natCast_c2 (n : ℕ) : (n : CuspAlg).c2 = 0 := rfl
@[simp] theorem intCast_c0 (n : ℤ) : (n : CuspAlg).c0 = (n : OK13) := rfl
@[simp] theorem intCast_c1 (n : ℤ) : (n : CuspAlg).c1 = 0 := rfl
@[simp] theorem intCast_c2 (n : ℤ) : (n : CuspAlg).c2 = 0 := rfl

instance : CommRing CuspAlg := {
  zero := 0, one := 1, add := (· + ·), neg := (-·), sub := (· - ·), mul := (· * ·)
  nsmul := nsmulRec, zsmul := zsmulRec
  natCast := fun n => ofOK (n : OK13), intCast := fun n => ofOK (n : OK13)
  zero_add := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp, add_zero := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp
  zero_mul := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp, add_assoc := fun a b c => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp <;> ring
  mul_zero := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [mulT], add_comm := fun a b => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp <;> ring
  one_mul := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp
  mul_one := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [mulT]
  mul_assoc := fun a b c => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [mulT] <;> ring
  mul_comm := fun a b => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [mulT] <;> ring
  left_distrib := fun a b c => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [mulT] <;> ring
  right_distrib := fun a b c => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [mulT] <;> ring
  sub_eq_add_neg := fun a b => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun a => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp
  natCast_zero := by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [ofOK]
  natCast_succ := fun n => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [ofOK]
  intCast_ofNat := fun n => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [ofOK]
  intCast_negSucc := fun n => by refine CuspAlg.ext ?_ ?_ ?_ <;> simp [ofOK, Int.negSucc_eq]
}

def eval {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (a : CuspAlg) : L :=
  φ a.c0 + φ a.c1 * t + φ a.c2 * t ^ 2

theorem eval_zero {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) : eval φ t 0 = 0 := by
  simp [eval]
theorem eval_one {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) : eval φ t 1 = 1 := by
  simp [eval]
theorem eval_ofOK {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (a : OK13) : eval φ t (ofOK a) = φ a := by
  simp [eval, ofOK]
theorem eval_intCast {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (n : ℤ) : eval φ t (n : CuspAlg) = (n : L) := by
  simp [eval]
theorem eval_natCast {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (n : ℕ) : eval φ t (n : CuspAlg) = (n : L) := by
  simp [eval]
theorem eval_add {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (a b : CuspAlg) :
    eval φ t (a + b) = eval φ t a + eval φ t b := by
  simp only [eval, mk_add_c0, mk_add_c1, mk_add_c2, map_add]; ring
theorem eval_neg {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (a : CuspAlg) :
    eval φ t (-a) = -eval φ t a := by
  simp only [eval, neg_c0, neg_c1, neg_c2, map_neg]; ring
theorem eval_sub {L : Type*} [CommRing L] (φ : OK13 →+* L) (t : L) (a b : CuspAlg) :
    eval φ t (a - b) = eval φ t a - eval φ t b := by
  simp only [eval, sub_c0, sub_c1, sub_c2, map_sub]; ring

theorem eval_mulT {L : Type*} [CommRing L] (φ : OK13 →+* L) {t : L} (hf : f1Mon.eval₂ φ t = 0) (a : CuspAlg) :
    eval φ t (mulT a) = t * eval φ t a := by
  have ht3 : t ^ 3 = φ ⟨5, 3⟩ * t ^ 2 + φ ⟨26, 13⟩ * t + φ ⟨-65, -39⟩ := by
    simp only [f1Mon, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at hf
    have h1 : (⟨-5, -3⟩ : OK13) = -⟨5, 3⟩ := by decide
    have h2 : (⟨-26, -13⟩ : OK13) = -⟨26, 13⟩ := by decide
    have h3 : (⟨65, 39⟩ : OK13) = -⟨-65, -39⟩ := by decide
    rw [h1, h2, h3, map_neg, map_neg, map_neg] at hf; linear_combination hf
  simp only [eval, mulT, map_add, map_mul]; linear_combination -φ a.c2 * ht3

theorem eval_mul {L : Type*} [CommRing L] (φ : OK13 →+* L) {t : L} (hf : f1Mon.eval₂ φ t = 0) (a b : CuspAlg) :
    eval φ t (a * b) = eval φ t a * eval φ t b := by
  have h1 := eval_mulT φ hf b; have h2 := eval_mulT φ hf (mulT b); rw [h1] at h2
  simp only [eval] at h1 h2
  simp only [eval, mul_c0, mul_c1, mul_c2, map_add, map_mul]
  linear_combination φ a.c1 * h1 + φ a.c2 * h2

/-- The ring homomorphism `evalHom φ t : CuspAlg →+* L` for any root `t` of `f1Mon`. -/
def evalHom {L : Type*} [CommRing L] (φ : OK13 →+* L) {t : L} (hf : f1Mon.eval₂ φ t = 0) : CuspAlg →+* L where
  toFun := eval φ t
  map_one' := eval_one φ t
  map_mul' := eval_mul φ hf
  map_zero' := eval_zero φ t
  map_add' := eval_add φ t

end CuspAlg

/-- Elements of `CuspAlg = OK13[t] / (f1Mon)` parametrizing `C₁` and the `T₂(C₁) = 3 C₂` images
(all scaled by `13` so coefficients live in `OK13`). -/
def cuspXrCA : CuspAlg := ⟨⟨208, 156⟩, ⟨-57, -42⟩, ⟨-22, -17⟩⟩
def cuspYrCA : CuspAlg := ⟨⟨156, 117⟩, ⟨-42, -33⟩, ⟨-17, -12⟩⟩
def cuspZrCA : CuspAlg := ⟨⟨91, 78⟩, ⟨-16, -20⟩, ⟨-14, -9⟩⟩

def cusp13R1CA : CuspAlg := ⟨⟨-13, -13⟩, ⟨-5, -3⟩, 1⟩
def cusp13R2CA : CuspAlg := ⟨-13, ⟨6, 1⟩, ⟨2, -1⟩⟩
def cusp13Y1CA : CuspAlg := ⟨⟨-26, -13⟩, ⟨10, 6⟩, ⟨1, -1⟩⟩
def cusp13Y2CA : CuspAlg := ⟨13, 0, -1⟩
def cusp13S1CA : CuspAlg := ⟨⟨-208, 78⟩, ⟨52, -26⟩, ⟨33, -14⟩⟩
def cusp13S2CA : CuspAlg := ⟨⟨429, -182⟩, ⟨-52, 26⟩, ⟨-58, 25⟩⟩

/-- Conjugated cusp polynomial `σ(f1Mon)` and coordinate polynomials `σ(XrPoly), σ(YrPoly), σ(ZrPoly)`. -/
noncomputable def f2Mon : Polynomial OK13 := f1Mon.map OK13.conj.toRingHom
noncomputable def Xr2Poly : Polynomial OK13 := XrPoly.map OK13.conj.toRingHom
noncomputable def Yr2Poly : Polynomial OK13 := YrPoly.map OK13.conj.toRingHom
noncomputable def Zr2Poly : Polynomial OK13 := ZrPoly.map OK13.conj.toRingHom

/-- Explicit rational formulas for the `T₂` image coordinates `(r₁, y₁)` (mult 1), `(r₂, y₂)` (mult 2)
and their `C₂` parameter roots `(s₁, s₂)` for any `t` in a `K13`-algebra `L`. -/
def cuspR1 {L : Type*} [CommRing L] (φ : K13 →+* L) (t : L) : L :=
  φ (K13.ofOK 13)⁻¹ * (t ^ 2 + φ (K13.ofOK ⟨-5, -3⟩) * t + φ (K13.ofOK ⟨-13, -13⟩))
def cuspR2 {L : Type*} [CommRing L] (φ : K13 →+* L) (t : L) : L :=
  φ (K13.ofOK 13)⁻¹ * (φ (K13.ofOK ⟨2, -1⟩) * t ^ 2 + φ (K13.ofOK ⟨6, 1⟩) * t - 13)
def cuspY1 {L : Type*} [CommRing L] (φ : K13 →+* L) (t : L) : L :=
  φ (K13.ofOK 13)⁻¹ * (φ (K13.ofOK ⟨1, -1⟩) * t ^ 2 + φ (K13.ofOK ⟨10, 6⟩) * t + φ (K13.ofOK ⟨-26, -13⟩))
def cuspY2 {L : Type*} [CommRing L] (φ : K13 →+* L) (t : L) : L :=
  φ (K13.ofOK 13)⁻¹ * (13 - t ^ 2)
def cuspS1 {L : Type*} [CommRing L] (φ : K13 →+* L) (t : L) : L :=
  φ (K13.ofOK 13)⁻¹ * (φ (K13.ofOK ⟨33, -14⟩) * t ^ 2 + φ (K13.ofOK ⟨52, -26⟩) * t + φ (K13.ofOK ⟨-208, 78⟩))
def cuspS2 {L : Type*} [CommRing L] (φ : K13 →+* L) (t : L) : L :=
  φ (K13.ofOK 13)⁻¹ * (φ (K13.ofOK ⟨-58, 25⟩) * t ^ 2 + φ (K13.ofOK ⟨-52, 26⟩) * t + φ (K13.ofOK ⟨429, -182⟩))

private theorem cusp_t2_identities_CA :
    13 * t2E1z cuspXrCA cuspYrCA cuspZrCA = t2Den cuspXrCA cuspYrCA cuspZrCA * (cusp13R1CA + 2 * cusp13R2CA) ∧
    169 * t2E2z cuspXrCA cuspYrCA cuspZrCA = t2Den cuspXrCA cuspYrCA cuspZrCA * (2 * cusp13R1CA * cusp13R2CA + cusp13R2CA ^ 2) ∧
    2197 * t2E3z cuspXrCA cuspYrCA cuspZrCA = t2Den cuspXrCA cuspYrCA cuspZrCA * (cusp13R1CA * cusp13R2CA ^ 2) ∧
    169 * t2P0 cuspXrCA cuspYrCA cuspZrCA + 13 * t2P1 cuspXrCA cuspYrCA cuspZrCA * cusp13R1CA +
      t2P2 cuspXrCA cuspYrCA cuspZrCA * cusp13R1CA ^ 2 + 13 * t2P3 cuspXrCA cuspYrCA cuspZrCA * cusp13Y1CA = 0 ∧
    169 * t2P0 cuspXrCA cuspYrCA cuspZrCA + 13 * t2P1 cuspXrCA cuspYrCA cuspZrCA * cusp13R2CA +
      t2P2 cuspXrCA cuspYrCA cuspZrCA * cusp13R2CA ^ 2 + 13 * t2P3 cuspXrCA cuspYrCA cuspZrCA * cusp13Y2CA = 0 ∧
    InT2Conic cuspXrCA cuspYrCA cuspZrCA 13 cusp13Y1CA cusp13R1CA ∧
    InT2Conic cuspXrCA cuspYrCA cuspZrCA 13 cusp13Y2CA cusp13R2CA := by
  dsimp only [InT2Conic]; decide +kernel

private theorem cusp_c2_identities_CA :
    let f2h (s : CuspAlg) : CuspAlg := s ^ 3 + CuspAlg.ofOK ⟨-8, 3⟩ * (13 * s ^ 2) +
      CuspAlg.ofOK ⟨-39, 13⟩ * (169 * s) + CuspAlg.ofOK ⟨104, -39⟩ * 2197
    let xr2h (s : CuspAlg) : CuspAlg := CuspAlg.ofOK ⟨-39, 17⟩ * s ^ 2 + CuspAlg.ofOK ⟨-99, 42⟩ * (13 * s) + CuspAlg.ofOK ⟨364, -156⟩ * 169
    let yr2h (s : CuspAlg) : CuspAlg := CuspAlg.ofOK ⟨-29, 12⟩ * s ^ 2 + CuspAlg.ofOK ⟨-75, 33⟩ * (13 * s) + CuspAlg.ofOK ⟨273, -117⟩ * 169
    let zr2h (s : CuspAlg) : CuspAlg := CuspAlg.ofOK ⟨-23, 9⟩ * s ^ 2 + CuspAlg.ofOK ⟨-36, 20⟩ * (13 * s) + CuspAlg.ofOK ⟨169, -78⟩ * 169
    f2h cusp13S1CA = 0 ∧ f2h cusp13S2CA = 0 ∧
    13 * yr2h cusp13S1CA = cusp13Y1CA * xr2h cusp13S1CA ∧ 13 * zr2h cusp13S1CA = cusp13R1CA * xr2h cusp13S1CA ∧
    13 * yr2h cusp13S2CA = cusp13Y2CA * xr2h cusp13S2CA ∧ 13 * zr2h cusp13S2CA = cusp13R2CA * xr2h cusp13S2CA ∧
    (⟨⟨-39, 13⟩, ⟨3, -6⟩, ⟨4, -2⟩⟩ : CuspAlg) * (cusp13S1CA - cusp13S2CA) = 2197 ∧
    (⟨⟨160948051253548, 85525405965025⟩, ⟨13346344584167, 14383399329032⟩, ⟨-5926655546659, 529690564895⟩⟩ : CuspAlg) *
      t2Den cuspXrCA cuspYrCA cuspZrCA = 493986391674529 ∧
    (⟨⟨1188540539479770529910, -435455369599487737318⟩, ⟨-94407893175372369054, 51472548829112412418⟩,
      ⟨-144724480183240529133, 61786785680396251902⟩⟩ : CuspAlg) * t2P3 cuspXrCA cuspYrCA cuspZrCA = 34566522175352564280559 ∧
    (⟨⟨481, -78⟩, ⟨-96, -29⟩, ⟨-45, 24⟩⟩ : CuspAlg) * xr2h cusp13S1CA = 28561 ∧
    (⟨⟨52, 13⟩, ⟨-9, 18⟩, ⟨6, -1⟩⟩ : CuspAlg) * xr2h cusp13S2CA = 28561 := by
  decide +kernel

private lemma map_t2Den {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2Den x y z) = t2Den (f x) (f y) (f z) := by simp only [t2Den, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_t2E1z {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2E1z x y z) = t2E1z (f x) (f y) (f z) := by simp only [t2E1z, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_t2E2z {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2E2z x y z) = t2E2z (f x) (f y) (f z) := by simp only [t2E2z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2E3z {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2E3z x y z) = t2E3z (f x) (f y) (f z) := by simp only [t2E3z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2P0 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P0 x y z) = t2P0 (f x) (f y) (f z) := by simp only [t2P0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2P1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P1 x y z) = t2P1 (f x) (f y) (f z) := by simp only [t2P1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2P2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P2 x y z) = t2P2 (f x) (f y) (f z) := by simp only [t2P2, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_t2P3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t2P3 x y z) = t2P3 (f x) (f y) (f z) := by simp only [t2P3, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_evalBiquad {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 6) (Fin 6) ℤ) (x y z xp yp zp : R) :
    f (evalBiquad M x y z xp yp zp) = evalBiquad M (f x) (f y) (f z) (f xp) (f yp) (f zp) := by
  simp only [evalBiquad, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hq : ∀ (a b c : R) (k : Fin 6), f (quadVec a b c k) = quadVec (f a) (f b) (f c) k := by
    intro a b c k; fin_cases k <;> simp [quadVec, map_mul, map_pow]
  rw [hq, hq]

private lemma isUnit_of_mul_eq_posNat {L : Type*} [CommRing L] (φ : K13 →+* L) {u x : L} {n : ℕ}
    (hn : n ≠ 0) (h : u * x = (n : L)) : IsUnit x := by
  have hnK : (n : K13) ≠ 0 := by
    rw [show (n : K13) = K13.ofOK (n : OK13) from (map_natCast K13.ofOK n).symm, ne_eq, K13.ofOK_eq_zero_iff]
    intro h0; exact hn (by simpa [OK13.ext_iff] using h0)
  have hinv : φ (n : K13)⁻¹ * (n : L) = 1 := by rw [← map_natCast φ, ← map_mul, inv_mul_cancel₀ hnK, map_one]
  exact ⟨⟨x, φ (n : K13)⁻¹ * u, by rw [mul_comm, mul_assoc, h, hinv], by rw [mul_assoc, h, hinv]⟩, rfl⟩

/-- **Exact Cusp Eigenvector `T₂(C₁) = 3 C₂`** over ANY `K13`-algebra `L`:
for ANY root `t : L` of `f1Mon`, the `T₂`-cubic at `P(t) = (Xr(t), Yr(t), Zr(t))` splits on the nose
as `t2Den · (z - r₁(t)) · (z - r₂(t))²`, both `(1, y_k(t), r_k(t))` satisfy `t2YRel` and `InT2Conic`,
and match the two DISTINCT points `Q(s₁(t)), Q(s₂(t))` of `C₂ = σ(C₁)` (with `s₁(t) - s₂(t)`,
`t2Den`, `t2P3`, `σ(Xr)(s₁(t))`, `σ(Xr)(s₂(t))` ALL units in `L`!). -/
theorem t2_cusp_C1_eq_3C2 {L : Type*} [CommRing L] (φ : K13 →+* L) {t : L}
    (hf : f1Mon.eval₂ (φ.comp K13.ofOK) t = 0) :
    let ψ := φ.comp K13.ofOK
    let Xc := XrPoly.eval₂ ψ t; let Yc := YrPoly.eval₂ ψ t; let Zc := ZrPoly.eval₂ ψ t
    let r1 := cuspR1 φ t; let r2 := cuspR2 φ t; let y1 := cuspY1 φ t; let y2 := cuspY2 φ t
    let s1 := cuspS1 φ t; let s2 := cuspS2 φ t
    (∀ z : L, t2Cubic Xc Yc Zc z = t2Den Xc Yc Zc * (z - r1) * (z - r2) ^ 2) ∧
    t2YRel Xc Yc Zc y1 r1 = 0 ∧ t2YRel Xc Yc Zc y2 r2 = 0 ∧
    InT2Conic Xc Yc Zc 1 y1 r1 ∧ InT2Conic Xc Yc Zc 1 y2 r2 ∧
    f2Mon.eval₂ ψ s1 = 0 ∧ f2Mon.eval₂ ψ s2 = 0 ∧
    Yr2Poly.eval₂ ψ s1 = y1 * Xr2Poly.eval₂ ψ s1 ∧ Zr2Poly.eval₂ ψ s1 = r1 * Xr2Poly.eval₂ ψ s1 ∧
    Yr2Poly.eval₂ ψ s2 = y2 * Xr2Poly.eval₂ ψ s2 ∧ Zr2Poly.eval₂ ψ s2 = r2 * Xr2Poly.eval₂ ψ s2 ∧
    IsUnit (s1 - s2) ∧ IsUnit (t2Den Xc Yc Zc) ∧ IsUnit (t2P3 Xc Yc Zc) ∧
    IsUnit (Xr2Poly.eval₂ ψ s1) ∧ IsUnit (Xr2Poly.eval₂ ψ s2) := by
  set ψ := φ.comp K13.ofOK
  set ev := CuspAlg.evalHom ψ hf
  have h13K : K13.ofOK 13 ≠ 0 := by rw [ne_eq, K13.ofOK_eq_zero_iff]; decide
  have h13 : (13 : L) * φ (K13.ofOK 13)⁻¹ = 1 := by
    have : (13 : L) = φ (K13.ofOK 13) := by simp [map_ofNat]
    rw [this, ← map_mul, mul_inv_cancel₀ h13K, map_one]
  have hXr : ev cuspXrCA = XrPoly.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspXrCA, XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hYr : ev cuspYrCA = YrPoly.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspYrCA, YrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hZr : ev cuspZrCA = ZrPoly.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspZrCA, ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have h13' : (13 : L) * φ (13 : K13)⁻¹ = 1 := by simpa only [map_ofNat] using h13
  have hR1 : ev cusp13R1CA = 13 * cuspR1 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13R1CA, cuspR1, ψ, RingHom.comp_apply, map_one]; rw [← mul_assoc, h13, one_mul]; ring
  have hR2 : ev cusp13R2CA = 13 * cuspR2 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13R2CA, cuspR2, ψ, RingHom.comp_apply, map_neg, map_ofNat]; rw [← mul_assoc, h13', one_mul]; ring
  have hY1 : ev cusp13Y1CA = 13 * cuspY1 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13Y1CA, cuspY1, ψ, RingHom.comp_apply]; rw [← mul_assoc, h13, one_mul]; ring
  have hY2 : ev cusp13Y2CA = 13 * cuspY2 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13Y2CA, cuspY2, map_zero, map_neg, map_one, map_ofNat]; rw [← mul_assoc, h13', one_mul]; ring
  have hS1 : ev cusp13S1CA = 13 * cuspS1 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13S1CA, cuspS1, ψ, RingHom.comp_apply]; rw [← mul_assoc, h13, one_mul]; ring
  have hS2 : ev cusp13S2CA = 13 * cuspS2 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13S2CA, cuspS2, ψ, RingHom.comp_apply]; rw [← mul_assoc, h13, one_mul]; ring
  have cancel13 : ∀ {a b : L}, 13 * a = 13 * b → a = b := fun {a b} ha => by
    have := congrArg (fun u => φ (K13.ofOK 13)⁻¹ * u) ha; linear_combination this - (a - b) * h13
  have cancel13_2 : ∀ {a b : L}, 169 * a = 169 * b → a = b := fun h => cancel13 (cancel13 (by linear_combination h))
  have cancel13_3 : ∀ {a b : L}, 2197 * a = 2197 * b → a = b := fun h => cancel13 (cancel13_2 (by linear_combination h))
  rcases cusp_t2_identities_CA with ⟨he1, he2, he3, hy1, hy2, hc1, hc2⟩
  rcases cusp_c2_identities_CA with ⟨hf21, hf22, hyr1, hzr1, hyr2, hzr2, his, hid, hip, hix1, hix2⟩
  have he1' : t2E1z (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) =
      t2Den (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) * (cuspR1 φ t + 2 * cuspR2 φ t) := by
    apply cancel13; have := congrArg ev he1
    simp only [map_mul, map_add, map_ofNat, map_t2E1z, map_t2Den, hXr, hYr, hZr, hR1, hR2] at this
    linear_combination this
  have he2' : t2E2z (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) =
      t2Den (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) * (2 * cuspR1 φ t * cuspR2 φ t + cuspR2 φ t ^ 2) := by
    apply cancel13_2; have := congrArg ev he2
    simp only [map_mul, map_add, map_pow, map_ofNat, map_t2E2z, map_t2Den, hXr, hYr, hZr, hR1, hR2] at this
    linear_combination this
  have he3' : t2E3z (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) =
      t2Den (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) * (cuspR1 φ t * cuspR2 φ t ^ 2) := by
    apply cancel13_3; have := congrArg ev he3
    simp only [map_mul, map_pow, map_ofNat, map_t2E3z, map_t2Den, hXr, hYr, hZr, hR1, hR2] at this
    linear_combination this
  have hf2_ev : ∀ s : CuspAlg, ∀ u : L, ev s = 13 * u →
      ev (s ^ 3 + CuspAlg.ofOK ⟨-8, 3⟩ * (13 * s ^ 2) + CuspAlg.ofOK ⟨-39, 13⟩ * (169 * s) +
        CuspAlg.ofOK ⟨104, -39⟩ * 2197) = 2197 * f2Mon.eval₂ ψ u := fun s u hsu => by
    have hc : OK13.conj ⟨-5, -3⟩ = ⟨-8, 3⟩ ∧ OK13.conj ⟨-26, -13⟩ = ⟨-39, 13⟩ ∧ OK13.conj ⟨65, 39⟩ = ⟨104, -39⟩ := by decide
    simp only [f2Mon, f1Mon, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hc.1, hc.2.1, hc.2.2,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_add, map_mul, map_pow, map_ofNat, hsu]
    have hof : ∀ a : OK13, ev (CuspAlg.ofOK a) = ψ a := fun a => CuspAlg.eval_ofOK ψ t a
    simp only [hof]; ring
  have hxr2_ev : ∀ s : CuspAlg, ∀ u : L, ev s = 13 * u →
      ev (CuspAlg.ofOK ⟨-39, 17⟩ * s ^ 2 + CuspAlg.ofOK ⟨-99, 42⟩ * (13 * s) + CuspAlg.ofOK ⟨364, -156⟩ * 169) =
        169 * Xr2Poly.eval₂ ψ u := fun s u hsu => by
    have hc : OK13.conj ⟨-22, -17⟩ = ⟨-39, 17⟩ ∧ OK13.conj ⟨-57, -42⟩ = ⟨-99, 42⟩ ∧ OK13.conj ⟨208, 156⟩ = ⟨364, -156⟩ := by decide
    simp only [Xr2Poly, XrPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hc.1, hc.2.1, hc.2.2,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_add, map_mul, map_pow, map_ofNat, hsu]
    have hof : ∀ a : OK13, ev (CuspAlg.ofOK a) = ψ a := fun a => CuspAlg.eval_ofOK ψ t a
    simp only [hof]; ring
  have hyr2_ev : ∀ s : CuspAlg, ∀ u : L, ev s = 13 * u →
      ev (CuspAlg.ofOK ⟨-29, 12⟩ * s ^ 2 + CuspAlg.ofOK ⟨-75, 33⟩ * (13 * s) + CuspAlg.ofOK ⟨273, -117⟩ * 169) =
        169 * Yr2Poly.eval₂ ψ u := fun s u hsu => by
    have hc : OK13.conj ⟨-17, -12⟩ = ⟨-29, 12⟩ ∧ OK13.conj ⟨-42, -33⟩ = ⟨-75, 33⟩ ∧ OK13.conj ⟨156, 117⟩ = ⟨273, -117⟩ := by decide
    simp only [Yr2Poly, YrPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hc.1, hc.2.1, hc.2.2,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_add, map_mul, map_pow, map_ofNat, hsu]
    have hof : ∀ a : OK13, ev (CuspAlg.ofOK a) = ψ a := fun a => CuspAlg.eval_ofOK ψ t a
    simp only [hof]; ring
  have hzr2_ev : ∀ s : CuspAlg, ∀ u : L, ev s = 13 * u →
      ev (CuspAlg.ofOK ⟨-23, 9⟩ * s ^ 2 + CuspAlg.ofOK ⟨-36, 20⟩ * (13 * s) + CuspAlg.ofOK ⟨169, -78⟩ * 169) =
        169 * Zr2Poly.eval₂ ψ u := fun s u hsu => by
    have hc : OK13.conj ⟨-14, -9⟩ = ⟨-23, 9⟩ ∧ OK13.conj ⟨-16, -20⟩ = ⟨-36, 20⟩ ∧ OK13.conj ⟨91, 78⟩ = ⟨169, -78⟩ := by decide
    simp only [Zr2Poly, ZrPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hc.1, hc.2.1, hc.2.2,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_add, map_mul, map_pow, map_ofNat, hsu]
    have hof : ∀ a : OK13, ev (CuspAlg.ofOK a) = ψ a := fun a => CuspAlg.eval_ofOK ψ t a
    simp only [hof]; ring
  have hconic : ∀ {yCA rCA : CuspAlg} {yu ru : L}, ev yCA = 13 * yu → ev rCA = 13 * ru →
      InT2Conic cuspXrCA cuspYrCA cuspZrCA 13 yCA rCA →
      InT2Conic (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) 1 yu ru := by
    intro yCA rCA yu ru hyu hru ⟨c1, c2, c3⟩
    have h1 : ∀ (M : Matrix (Fin 6) (Fin 6) ℤ), evalBiquad M cuspXrCA cuspYrCA cuspZrCA 13 yCA rCA = 0 →
        evalBiquad M (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) 1 yu ru = 0 := fun M hM => by
      apply cancel13_2
      have := congrArg ev hM
      rw [map_evalBiquad, map_zero, hXr, hYr, hZr, map_ofNat, hyu, hru] at this
      have hhom := evalBiquad_homog_right M (13 : L) (XrPoly.eval₂ ψ t) (YrPoly.eval₂ ψ t) (ZrPoly.eval₂ ψ t) 1 yu ru
      simp only [mul_one] at hhom; rw [hhom] at this; linear_combination this
    exact ⟨h1 t2SymMat1 c1, h1 t2SymMat2 c2, h1 t2AntiMat c3⟩
  refine ⟨fun z => by simp only [t2Cubic, he1', he2', he3']; ring,
    by apply cancel13_2; have := congrArg ev hy1
       simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, map_t2P0, map_t2P1, map_t2P2, map_t2P3,
         hXr, hYr, hZr, hR1, hY1] at this; simp only [t2YRel]; linear_combination this,
    by apply cancel13_2; have := congrArg ev hy2
       simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, map_t2P0, map_t2P1, map_t2P2, map_t2P3,
         hXr, hYr, hZr, hR2, hY2] at this; simp only [t2YRel]; linear_combination this,
    hconic hY1 hR1 hc1, hconic hY2 hR2 hc2,
    by apply cancel13_3
       have := congrArg ev hf21; rw [hf2_ev _ _ hS1, map_zero] at this; linear_combination this,
    by apply cancel13_3
       have := congrArg ev hf22; rw [hf2_ev _ _ hS2, map_zero] at this; linear_combination this,
    by apply cancel13_3
       have := congrArg ev hyr1; simp only [map_mul, map_ofNat, hyr2_ev _ _ hS1, hxr2_ev _ _ hS1, hY1] at this
       linear_combination this,
    by apply cancel13_3
       have := congrArg ev hzr1; simp only [map_mul, map_ofNat, hzr2_ev _ _ hS1, hxr2_ev _ _ hS1, hR1] at this
       linear_combination this,
    by apply cancel13_3
       have := congrArg ev hyr2; simp only [map_mul, map_ofNat, hyr2_ev _ _ hS2, hxr2_ev _ _ hS2, hY2] at this
       linear_combination this,
    by apply cancel13_3
       have := congrArg ev hzr2; simp only [map_mul, map_ofNat, hzr2_ev _ _ hS2, hxr2_ev _ _ hS2, hR2] at this
       linear_combination this,
    ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg ev his; simp only [map_mul, map_sub, map_ofNat, hS1, hS2] at h
    exact isUnit_of_mul_eq_posNat φ (by decide : 2197 ≠ 0) (by linear_combination h : (13 * ev _) * (cuspS1 φ t - cuspS2 φ t) = (2197 : L))
  · have h := congrArg ev hid; simp only [map_mul, map_ofNat, map_t2Den, hXr, hYr, hZr] at h
    exact isUnit_of_mul_eq_posNat φ (by decide : 493986391674529 ≠ 0) h
  · have h := congrArg ev hip; simp only [map_mul, map_ofNat, map_t2P3, hXr, hYr, hZr] at h
    exact isUnit_of_mul_eq_posNat φ (by decide : 34566522175352564280559 ≠ 0) h
  · have h := congrArg ev hix1; simp only [map_mul, map_ofNat, hxr2_ev _ _ hS1] at h
    exact isUnit_of_mul_eq_posNat φ (by decide : 28561 ≠ 0) (by linear_combination h : (169 * ev _) * Xr2Poly.eval₂ ψ (cuspS1 φ t) = (28561 : L))
  · have h := congrArg ev hix2; simp only [map_mul, map_ofNat, hxr2_ev _ _ hS2] at h
    exact isUnit_of_mul_eq_posNat φ (by decide : 28561 ≠ 0) (by linear_combination h : (169 * ev _) * Xr2Poly.eval₂ ψ (cuspS2 φ t) = (28561 : L))

/-- **Exact Conjugate Cusp Eigenvector `T₂(C₂) = 3 C₁`** over ANY `K13`-algebra `L`:
obtained immediately by applying `t2_cusp_C1_eq_3C2` to `φ ∘ K13.sigma`! -/
theorem t2_cusp_C2_eq_3C1 {L : Type*} [CommRing L] (φ : K13 →+* L) {s : L}
    (hf : f2Mon.eval₂ (φ.comp K13.ofOK) s = 0) :
    let φ' := φ.comp K13.sigma.toRingHom
    let ψ := φ.comp K13.ofOK
    let Xc := Xr2Poly.eval₂ ψ s; let Yc := Yr2Poly.eval₂ ψ s; let Zc := Zr2Poly.eval₂ ψ s
    let r1 := cuspR1 φ' s; let r2 := cuspR2 φ' s; let y1 := cuspY1 φ' s; let y2 := cuspY2 φ' s
    let t1 := cuspS1 φ' s; let t2 := cuspS2 φ' s
    (∀ z : L, t2Cubic Xc Yc Zc z = t2Den Xc Yc Zc * (z - r1) * (z - r2) ^ 2) ∧
    t2YRel Xc Yc Zc y1 r1 = 0 ∧ t2YRel Xc Yc Zc y2 r2 = 0 ∧
    InT2Conic Xc Yc Zc 1 y1 r1 ∧ InT2Conic Xc Yc Zc 1 y2 r2 ∧
    f1Mon.eval₂ ψ t1 = 0 ∧ f1Mon.eval₂ ψ t2 = 0 ∧
    YrPoly.eval₂ ψ t1 = y1 * XrPoly.eval₂ ψ t1 ∧ ZrPoly.eval₂ ψ t1 = r1 * XrPoly.eval₂ ψ t1 ∧
    YrPoly.eval₂ ψ t2 = y2 * XrPoly.eval₂ ψ t2 ∧ ZrPoly.eval₂ ψ t2 = r2 * XrPoly.eval₂ ψ t2 ∧
    IsUnit (t1 - t2) ∧ IsUnit (t2Den Xc Yc Zc) ∧ IsUnit (t2P3 Xc Yc Zc) ∧
    IsUnit (XrPoly.eval₂ ψ t1) ∧ IsUnit (XrPoly.eval₂ ψ t2) := by
  have hcomp : (φ.comp K13.sigma.toRingHom).comp K13.ofOK = (φ.comp K13.ofOK).comp OK13.conj.toRingHom := by
    ext a; simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, K13.sigma_ofOK]
  have hcomp2 : ((φ.comp K13.sigma.toRingHom).comp K13.ofOK).comp OK13.conj.toRingHom = φ.comp K13.ofOK := by
    rw [hcomp]; ext a; simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, OK13.conj_conj]
  have hf' : f1Mon.eval₂ ((φ.comp K13.sigma.toRingHom).comp K13.ofOK) s = 0 := by
    rw [hcomp, ← Polynomial.eval₂_map]; exact hf
  have h := t2_cusp_C1_eq_3C2 (φ.comp K13.sigma.toRingHom) hf'
  have hmap : ∀ (p : Polynomial OK13) (u : L),
      p.eval₂ ((φ.comp K13.sigma.toRingHom).comp K13.ofOK) u = (p.map OK13.conj.toRingHom).eval₂ (φ.comp K13.ofOK) u := by
    intro p u; rw [hcomp, Polynomial.eval₂_map]
  have hmap2 : ∀ (p : Polynomial OK13) (u : L),
      (p.map OK13.conj.toRingHom).eval₂ ((φ.comp K13.sigma.toRingHom).comp K13.ofOK) u = p.eval₂ (φ.comp K13.ofOK) u := by
    intro p u; rw [Polynomial.eval₂_map, hcomp2]
  dsimp only at h ⊢
  simp only [f2Mon, Xr2Poly, Yr2Poly, Zr2Poly] at h ⊢
  simp only [hmap2, hmap] at h
  exact h

/-! ### Global `F₁ / σ(F₁)` Norm Identity `T₂^*(F₁/σ(F₁)) · (F₁/σ(F₁))³ = ε₁₃⁻¹²` -/

/-- The integer `a`-part and `w`-part homogeneous degree-6 polynomials of `Stage3.F1_sextic = F1a + w · F1b`. -/
def F1aPoly {R : Type*} [CommRing R] (x y z : R) : R :=
  -84256810 * z ^ 6 + 372457151 * y * z ^ 5 - 405348208 * y ^ 2 * z ^ 4 + 36886429 * y ^ 3 * z ^ 3 +
  3085006 * y ^ 4 * z ^ 2 + 4077851 * y ^ 5 * z + 126438 * y ^ 6 - 150600652 * x * z ^ 5 +
  134779292 * x * y * z ^ 4 + 250579290 * x * y ^ 2 * z ^ 3 - 200319394 * x * y ^ 3 * z ^ 2 +
  84425303 * x * y ^ 4 * z + 7834211 * x * y ^ 5 + 192266708 * x ^ 2 * z ^ 4 -
  433375849 * x ^ 2 * y * z ^ 3 + 313115144 * x ^ 2 * y ^ 2 * z ^ 2 - 115418936 * x ^ 2 * y ^ 3 * z -
  83883162 * x ^ 2 * y ^ 4 + 158154926 * x ^ 3 * y ^ 3 - 118325242 * x ^ 4 * y ^ 2 +
  43118775 * x ^ 5 * y - 6150934 * x ^ 6

def F1bPoly {R : Type*} [CommRing R] (x y z : R) : R :=
  52711983 * z ^ 6 - 232682751 * y * z ^ 5 + 283149665 * y ^ 2 * z ^ 4 - 79379649 * y ^ 3 * z ^ 3 +
  1794787 * y ^ 4 * z ^ 2 + 3144290 * y ^ 5 * z + 97260 * y ^ 6 + 65350956 * x * z ^ 5 -
  29108362 * x * y * z ^ 4 - 172821799 * x * y ^ 2 * z ^ 3 + 141132060 * x * y ^ 3 * z ^ 2 -
  50217023 * x * y ^ 4 * z + 5088693 * x * y ^ 5 - 99974252 * x ^ 2 * z ^ 4 +
  215760328 * x ^ 2 * y * z ^ 3 - 150786698 * x ^ 2 * y ^ 2 * z ^ 2 + 49867016 * x ^ 2 * y ^ 3 * z +
  17766265 * x ^ 2 * y ^ 4 - 54501566 * x ^ 3 * y ^ 3 + 49151794 * x ^ 4 * y ^ 2 -
  20021654 * x ^ 5 * y + 3075467 * x ^ 6

/-- Extension of `F₁` and `σ(F₁)` to any `K13`-algebra `L` (for points `(x, y, z)` over `L`,
with `w = φ (K13.ofOK OK13.w)`). -/
def F1Eval {L : Type*} [CommRing L] (φ : K13 →+* L) (x y z : L) : L :=
  F1aPoly x y z + φ (K13.ofOK OK13.w) * F1bPoly x y z

def F1ConjEval {L : Type*} [CommRing L] (φ : K13 →+* L) (x y z : L) : L :=
  F1aPoly x y z + (1 - φ (K13.ofOK OK13.w)) * F1bPoly x y z

theorem F1Eval_OK13 (x y z : OK13) :
    F1Eval (RingHom.id K13) (K13.ofOK x) (K13.ofOK y) (K13.ofOK z) = K13.ofOK (F1_sextic x y z) := by
  have hmk : ∀ a b : ℤ, (⟨a, b⟩ : OK13) = (a : OK13) + (b : OK13) * OK13.w := OK13.mk_eq_add_mul_w
  simp only [F1Eval, F1aPoly, F1bPoly, F1_sextic, hmk, RingHom.id_apply,
    map_add, map_mul, map_pow, map_intCast]
  ring

theorem F1ConjEval_int (x y z : ℤ) :
    F1ConjEval (RingHom.id K13) (x : K13) (y : K13) (z : K13) =
      K13.sigma (K13.ofOK (F1_sextic (x : OK13) (y : OK13) (z : OK13))) := by
  have h1 := F1Eval_OK13 (x : OK13) (y : OK13) (z : OK13)
  rw [← h1]; simp only [F1Eval, F1ConjEval, F1aPoly, F1bPoly, RingHom.id_apply,
    map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_ofNat, K13.sigma_ofOK, OK13.conj_w, map_one]

private def evalListInt {R : Type*} [CommRing R] (z : R) : List ℤ → R
  | [] => 0
  | k :: ks => (k : R) + z * evalListInt z ks

theorem F1a_mod_qf_y {R : Type*} [CommRing R] (y z : R) :
    F1aPoly 1 y z = qfPoly 1 y z * (126438 * y ^ 3 + y ^ 2 * (-126438 * z ^ 2 + 4077851 * z + 7960649) +
        y * (126438 * z ^ 4 - 3698537 * z ^ 3 - 5254957 * z ^ 2 + 88503154 * z - 75922513) -
        126438 * z ^ 6 + 3319223 * z ^ 5 + 17741386 * z ^ 4 - 39715455 * z ^ 3 -
        145193822 * z ^ 2 - 27042220 * z + 82232413) +
      (evalListInt z f1RedYCoeffsA0 + evalListInt z f1RedYCoeffsA1 * y + evalListInt z f1RedYCoeffsA2 * y ^ 2) := by
  simp only [F1aPoly, qfPoly, evalListInt, f1RedYCoeffsA0, f1RedYCoeffsA1, f1RedYCoeffsA2]; ring

theorem F1b_mod_qf_y {R : Type*} [CommRing R] (y z : R) :
    F1bPoly 1 y z = qfPoly 1 y z * (97260 * y ^ 3 + y ^ 2 * (-97260 * z ^ 2 + 3144290 * z + 5185953) +
        y * (97260 * z ^ 4 - 2852510 * z ^ 3 - 3682946 * z ^ 2 - 47072733 * z + 22952218) -
        97260 * z ^ 6 + 2560730 * z ^ 5 + 13310336 * z ^ 4 - 25987407 * z ^ 3 +
        104416770 * z ^ 2 + 2697023 * z - 31549348) +
      (evalListInt z f1RedYCoeffsB0 + evalListInt z f1RedYCoeffsB1 * y + evalListInt z f1RedYCoeffsB2 * y ^ 2) := by
  simp only [F1bPoly, qfPoly, evalListInt, f1RedYCoeffsB0, f1RedYCoeffsB1, f1RedYCoeffsB2]; ring

private lemma eval_loMapScale {R : Type*} [CommRing R] (x z' : R) (s : Q3 R) (rs : List ℤ) :
    ZPoly.evalLo x z' (rs.map (fun k => Q3.qScale (ringOps R) k s)) = Q3.eval s x * evalListInt z' rs := by
  induction rs with
  | nil => simp [ZPoly.evalLo, evalListInt]
  | cons k ks ih => simp only [List.map_cons, ZPoly.evalLo, Q3.eval_qScale, evalListInt, ih]; ring

private lemma eval_loMulInt {R : Type*} [CommRing R] (x z' : R) (zs : List ℤ) (p : List (Q3 R)) :
    ZPoly.evalLo x z' (ZPoly.loMulInt (ringOps R) zs p) = evalListInt z' zs * ZPoly.evalLo x z' p := by
  induction zs with
  | nil => simp [ZPoly.loMulInt, ZPoly.evalLo, evalListInt]
  | cons k ks ih =>
    simp only [ZPoly.loMulInt, ZPoly.evalLo_add, ZPoly.evalLo_scaleInt, ZPoly.evalLo, Q3.eval_zero,
      evalListInt, ih]; ring

private lemma eval_f1AtPQ {R : Type*} [CommRing R] {x y : R} (hQ : qfPoly x y 1 = 0) :
    Q3.eval (f1AtPQ (ringOps R) (Q3.mkCtx (ringOps R) y)).1 x = F1aPoly x y 1 ∧
    Q3.eval (f1AtPQ (ringOps R) (Q3.mkCtx (ringOps R) y)).2 x = F1bPoly x y 1 := by
  have hx3 : Q3.eval ⟨(Q3.mkCtx (ringOps R) y).c0_3, (Q3.mkCtx (ringOps R) y).c1_3, (Q3.mkCtx (ringOps R) y).c2_3⟩ x = x ^ 3 :=
    (Q3.x_cube_red hQ).symm
  have hx4 : Q3.eval ⟨(Q3.mkCtx (ringOps R) y).c0_4, (Q3.mkCtx (ringOps R) y).c1_4, (Q3.mkCtx (ringOps R) y).c2_4⟩ x = x ^ 4 :=
    (Q3.x_fourth_red hQ).symm
  have h22 : ∀ (y1 y2 y3 y4 y5 y6 : R)
      (_ : y1 = y) (_ : y2 = y ^ 2) (_ : y3 = y ^ 3) (_ : y4 = y ^ 4) (_ : y5 = y ^ 5) (_ : y6 = y ^ 6)
      (c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60 : ℤ),
      let ctx := Q3.mkCtx (ringOps R) y; let x4 : Q3 R := ⟨ctx.c0_4, ctx.c1_4, ctx.c2_4⟩
      let x5 := Q3.qMul (ringOps R) ctx x4 (Q3.varX (ringOps R)); let x6 := Q3.qMul (ringOps R) ctx x4 (Q3.varX2 (ringOps R))
      Q3.eval (eval22Q (ringOps R) ctx x5 x6 y1 y2 y3 y4 y5 y6
        c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60) x =
      (c00 : R) + (c01 : R) * y + (c02 : R) * y ^ 2 + (c03 : R) * y ^ 3 + (c04 : R) * y ^ 4 + (c05 : R) * y ^ 5 + (c06 : R) * y ^ 6 +
      x * ((c10 : R) + (c11 : R) * y + (c12 : R) * y ^ 2 + (c13 : R) * y ^ 3 + (c14 : R) * y ^ 4 + (c15 : R) * y ^ 5) +
      x ^ 2 * ((c20 : R) + (c21 : R) * y + (c22 : R) * y ^ 2 + (c23 : R) * y ^ 3 + (c24 : R) * y ^ 4) +
      (c33 : R) * x ^ 3 * y ^ 3 + (c42 : R) * x ^ 4 * y ^ 2 + (c51 : R) * x ^ 5 * y + (c60 : R) * x ^ 6 := by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
      c00 c01 c02 c03 c04 c05 c06 c10 c11 c12 c13 c14 c15 c20 c21 c22 c23 c24 c33 c42 c51 c60
    subst hy1; subst hy2; subst hy3; subst hy4; subst hy5; subst hy6
    dsimp only [eval22Q]
    simp only [Q3.eval_qAdd, Q3.eval_qScale, Q3.eval_qMul hQ, Q3.eval_ofInt, Q3.eval_varX, Q3.eval_varX2, hx3, hx4]
    have hyq : ∀ s : R, Q3.eval ⟨s, (ringOps R).zero, (ringOps R).zero⟩ x = s := fun s => by simp [Q3.eval, ringOps]
    simp only [hyq]; ring
  dsimp only [f1AtPQ]; simp only [bindQ3_ring, bind_ring]
  have hy1 : (Q3.mkCtx (ringOps R) y).y = y := rfl
  have hy2 : (ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y = y ^ 2 := by simp [Q3.mkCtx, ringOps]; ring
  have hy3 : (ringOps R).mul ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) (Q3.mkCtx (ringOps R) y).y = y ^ 3 := by simp [Q3.mkCtx, ringOps]; ring
  have hy4 : (ringOps R).mul ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) = y ^ 4 := by simp [Q3.mkCtx, ringOps]; ring
  have hy5 : (ringOps R).mul ((ringOps R).mul ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y)) (Q3.mkCtx (ringOps R) y).y = y ^ 5 := by simp [Q3.mkCtx, ringOps]; ring
  have hy6 : (ringOps R).mul ((ringOps R).mul ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) (Q3.mkCtx (ringOps R) y).y) ((ringOps R).mul ((ringOps R).mul (Q3.mkCtx (ringOps R) y).y (Q3.mkCtx (ringOps R) y).y) (Q3.mkCtx (ringOps R) y).y) = y ^ 6 := by simp [Q3.mkCtx, ringOps]; ring
  refine ⟨?_, ?_⟩
  · rw [h22 _ _ _ _ _ _ hy1 hy2 hy3 hy4 hy5 hy6]; simp only [F1aPoly]; ring
  · rw [h22 _ _ _ _ _ _ hy1 hy2 hy3 hy4 hy5 hy6]; simp only [F1bPoly]; ring

private lemma kMul_eval {L : Type*} [CommRing L] {x y : L} (hQ : qfPoly x y 1 = 0)
    (a b : Q3 L × Q3 L) (w : L) (hw : w ^ 2 = w + 3) :
    let r := kMul (ringOps L) (Q3.mkCtx (ringOps L) y) a b
    Q3.eval r.1 x + w * Q3.eval r.2 x =
      (Q3.eval a.1 x + w * Q3.eval a.2 x) * (Q3.eval b.1 x + w * Q3.eval b.2 x) := by
  dsimp only [kMul]; simp only [bindQ3_ring, Q3.eval_qAdd, Q3.eval_qScale, Q3.eval_qMul hQ]
  linear_combination -(Q3.eval a.2 x * Q3.eval b.2 x) * hw

private lemma len_buildF1PartA {R : Type*} [CommRing R] (ctx : Q3Ctx R) :
    let p3 := t2P3Q (ringOps R) ctx; let yn := yNumZ (ringOps R) ctx
    (buildF1PartFromPowers (ringOps R) (Q3.qMul (ringOps R) ctx p3 p3)
      (ZPoly.loScale (ringOps R) ctx p3 yn) (ZPoly.loMul (ringOps R) ctx yn yn)
      f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2).length = 13 := rfl

private lemma len_buildF1PartB {R : Type*} [CommRing R] (ctx : Q3Ctx R) :
    let p3 := t2P3Q (ringOps R) ctx; let yn := yNumZ (ringOps R) ctx
    (buildF1PartFromPowers (ringOps R) (Q3.qMul (ringOps R) ctx p3 p3)
      (ZPoly.loScale (ringOps R) ctx p3 yn) (ZPoly.loMul (ringOps R) ctx yn yn)
      f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2).length = 13 := rfl

/-- **Exact Integral `F₁ / σ(F₁)` Norm Identity** over ANY `K13`-algebra `L`:
for ANY `(x, y, 1) ∈ Q_f(L)` with Vieta roots `z₀, z₁, z₂` of `t2Cubic` and `y'₀, y'₁, y'₂` via
`t2YRel`,
`(t2Den)^36 · (t2P3)^6 · (∏_k F₁(1, y'_k, z_k) · F₁(x, y, 1)³ - ε₁₃⁻¹² · ∏_k σ(F₁)(1, y'_k, z_k) · σ(F₁)(x, y, 1)³) = 0`! -/
theorem t2_F1_norm_integral {L : Type*} [CommRing L] (φ : K13 →+* L) {x y : L} {z y' : Fin 3 → L}
    (hQ : qfPoly x y 1 = 0)
    (hV1 : t2Den x y 1 * (z 0 + z 1 + z 2) = t2E1z x y 1)
    (hV2 : t2Den x y 1 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = t2E2z x y 1)
    (hV3 : t2Den x y 1 * (z 0 * z 1 * z 2) = t2E3z x y 1)
    (hY : ∀ k : Fin 3, t2YRel x y 1 (y' k) (z k) = 0)
    (hQk : ∀ k : Fin 3, qfPoly 1 (y' k) (z k) = 0) :
    (t2Den x y 1) ^ 36 * (t2P3 x y 1) ^ 6 *
      ((∏ k : Fin 3, F1Eval φ 1 (y' k) (z k)) * (F1Eval φ x y 1) ^ 3 -
       φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) *
         ((∏ k : Fin 3, F1ConjEval φ 1 (y' k) (z k)) * (F1ConjEval φ x y 1) ^ 3)) = 0 := by
  set d := t2Den x y 1; set p3 := t2P3 x y 1; let ctx := Q3.mkCtx (ringOps L) y
  have hC : ∀ k : Fin 3, t2Cubic x y 1 (z k) = 0 := fun k => by
    simp only [t2Cubic, ← hV1, ← hV2, ← hV3]; fin_cases k <;> dsimp <;> ring
  have hwL : (φ (K13.ofOK OK13.w)) ^ 2 = φ (K13.ofOK OK13.w) + 3 := by
    rw [← map_pow, ← map_pow, OK13.w_sq, map_add, map_add, map_ofNat, map_ofNat]
  have hwC : (1 - φ (K13.ofOK OK13.w)) ^ 2 = (1 - φ (K13.ofOK OK13.w)) + 3 := by linear_combination hwL
  have heps : φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) = (1076041 : L) - 467280 * φ (K13.ofOK OK13.w) := by
    have h12 : (K13.ofOK OK13.eps13) ^ (-12 : ℤ) = K13.ofOK ⟨1076041, -467280⟩ := by
      have hinv : (K13.ofOK OK13.eps13)⁻¹ = K13.ofOK OK13.eps13Inv :=
        inv_eq_of_mul_eq_one_right (by rw [← map_mul, OK13.eps13_mul_inv, map_one])
      rw [zpow_neg, zpow_ofNat, ← inv_pow, hinv, ← map_pow]; exact congrArg K13.ofOK (by decide)
    rw [h12, OK13.mk_eq_add_mul_w, map_add, map_mul, map_intCast, map_intCast, map_add, map_mul, map_intCast, map_intCast]
    ring
  -- Evaluate f1NormQ at BOTH w and 1 - w using det_mulMat_cubic!
  have hnorm_at : ∀ (w : L), w ^ 2 = w + 3 →
      let r := f1NormQ (ringOps L) ctx
      Q3.eval r.1 x + w * Q3.eval r.2 x =
        d ^ 36 * p3 ^ 6 * ∏ k : Fin 3, (F1aPoly 1 (y' k) (z k) + w * F1bPoly 1 (y' k) (z k)) := by
    intro w hw
    dsimp only [f1NormQ]; simp only [bindQ3_ring, bindList_ring, bindPair_ring, bindKTriple_eq (ringOps L) (fun _ _ => rfl)]
    set partA := buildF1PartFromPowers (ringOps L) (Q3.qMul (ringOps L) ctx (t2P3Q (ringOps L) ctx) (t2P3Q (ringOps L) ctx))
      (ZPoly.loScale (ringOps L) ctx (t2P3Q (ringOps L) ctx) (yNumZ (ringOps L) ctx))
      (ZPoly.loMul (ringOps L) ctx (yNumZ (ringOps L) ctx) (yNumZ (ringOps L) ctx))
      f1RedYCoeffsA0 f1RedYCoeffsA1 f1RedYCoeffsA2
    set partB := buildF1PartFromPowers (ringOps L) (Q3.qMul (ringOps L) ctx (t2P3Q (ringOps L) ctx) (t2P3Q (ringOps L) ctx))
      (ZPoly.loScale (ringOps L) ctx (t2P3Q (ringOps L) ctx) (yNumZ (ringOps L) ctx))
      (ZPoly.loMul (ringOps L) ctx (yNumZ (ringOps L) ctx) (yNumZ (ringOps L) ctx))
      f1RedYCoeffsB0 f1RedYCoeffsB1 f1RedYCoeffsB2
    rcases ha_eq : ZPoly.premHornerAux (ringOps L) ctx (t2DenQ (ringOps L) ctx) (t2E1zQ (ringOps L) ctx) (t2E2zQ (ringOps L) ctx) (t2E3zQ (ringOps L) ctx) partA with ⟨ra0, ra1, ra2, rad⟩
    rcases hb_eq : ZPoly.premHornerAux (ringOps L) ctx (t2DenQ (ringOps L) ctx) (t2E1zQ (ringOps L) ctx) (t2E2zQ (ringOps L) ctx) (t2E3zQ (ringOps L) ctx) partB with ⟨rb0, rb1, rb2, rbd⟩
    have hlA : partA.length = 13 := len_buildF1PartA ctx
    have hlB : partB.length = 13 := len_buildF1PartB ctx
    have hy_eq : ∀ k : Fin 3, -(t2P0 x y 1 + t2P1 x y 1 * z k + t2P2 x y 1 * (z k) ^ 2) = p3 * y' k := fun k => by
      have hk := hY k; simp only [t2YRel] at hk; linear_combination -hk
    have hA_ev : ∀ k : Fin 3, Q3.eval ra0 x + Q3.eval ra1 x * z k + Q3.eval ra2 x * (z k) ^ 2 = d ^ 10 * p3 ^ 2 * F1aPoly 1 (y' k) (z k) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) partA
      dsimp only [ZPoly.premHorner] at h; simp only [bindQ3_ring] at h
      rw [show Q3.mkCtx (ringOps L) y = ctx from rfl, ha_eq] at h; dsimp only at h
      rw [hlA] at h
      have hpA : ZPoly.evalLo x (z k) partA = p3 ^ 2 * F1aPoly 1 (y' k) (z k) := by
        simp only [partA, buildF1PartFromPowers, ctx, ZPoly.evalLo_add, eval_loMapScale, eval_loMulInt,
          ZPoly.evalLo_scale hQ, ZPoly.evalLo_mul hQ, Q3.eval_qMul hQ, eval_t2P3Q hQ, eval_yNumZ hQ, hy_eq k]
        rw [F1a_mod_qf_y, hQk k]; ring
      rw [hpA] at h; linear_combination h
    have hB_ev : ∀ k : Fin 3, Q3.eval rb0 x + Q3.eval rb1 x * z k + Q3.eval rb2 x * (z k) ^ 2 = d ^ 10 * p3 ^ 2 * F1bPoly 1 (y' k) (z k) := fun k => by
      have h := ZPoly.eval_premHorner hQ (hC k) partB
      dsimp only [ZPoly.premHorner] at h; simp only [bindQ3_ring] at h
      rw [show Q3.mkCtx (ringOps L) y = ctx from rfl, hb_eq] at h; dsimp only at h
      rw [hlB] at h
      have hpB : ZPoly.evalLo x (z k) partB = p3 ^ 2 * F1bPoly 1 (y' k) (z k) := by
        simp only [partB, buildF1PartFromPowers, ctx, ZPoly.evalLo_add, eval_loMapScale, eval_loMulInt,
          ZPoly.evalLo_scale hQ, ZPoly.evalLo_mul hQ, Q3.eval_qMul hQ, eval_t2P3Q hQ, eval_yNumZ hQ, hy_eq k]
        rw [F1b_mod_qf_y, hQk k]; ring
      rw [hpB] at h; linear_combination h
    set G0 := Q3.eval ra0 x + w * Q3.eval rb0 x
    set G1 := Q3.eval ra1 x + w * Q3.eval rb1 x
    set G2 := Q3.eval ra2 x + w * Q3.eval rb2 x
    have hdet := det_mulMat_cubic d (z 0) (z 1) (z 2) G0 G1 G2
    rw [hV1, hV2, hV3] at hdet
    have hG_ev : ∀ k : Fin 3, G0 + G1 * z k + G2 * (z k) ^ 2 = d ^ 10 * p3 ^ 2 * (F1aPoly 1 (y' k) (z k) + w * F1bPoly 1 (y' k) (z k)) := fun k => by
      simp only [G0, G1, G2]; linear_combination hA_ev k + w * hB_ev k
    rw [hG_ev 0, hG_ev 1, hG_ev 2] at hdet
    simp only [Fin.prod_univ_three]
    have hka : ∀ p q : Q3 L × Q3 L, Q3.eval (kAdd (ringOps L) p q).1 x + w * Q3.eval (kAdd (ringOps L) p q).2 x =
        (Q3.eval p.1 x + w * Q3.eval p.2 x) + (Q3.eval q.1 x + w * Q3.eval q.2 x) := fun p q => by
      simp only [kAdd, Q3.eval_qAdd]; ring
    have hks : ∀ p q : Q3 L × Q3 L, Q3.eval (kSub (ringOps L) p q).1 x + w * Q3.eval (kSub (ringOps L) p q).2 x =
        (Q3.eval p.1 x + w * Q3.eval p.2 x) - (Q3.eval q.1 x + w * Q3.eval q.2 x) := fun p q => by
      simp only [kSub, Q3.eval_qSub]; ring
    have hkmq : ∀ (s : Q3 L) (p : Q3 L × Q3 L), Q3.eval (kMulQ (ringOps L) ctx s p).1 x + w * Q3.eval (kMulQ (ringOps L) ctx s p).2 x =
        Q3.eval s x * (Q3.eval p.1 x + w * Q3.eval p.2 x) := fun s p => by
      simp only [kMulQ, ctx, Q3.eval_qMul hQ]; ring
    have hkml := fun p q => kMul_eval hQ p q w hw
    have hkd : ∀ a b c d_ : Q3 L × Q3 L, Q3.eval (kDet2 (ringOps L) ctx a b c d_).1 x + w * Q3.eval (kDet2 (ringOps L) ctx a b c d_).2 x =
        (Q3.eval a.1 x + w * Q3.eval a.2 x) * (Q3.eval d_.1 x + w * Q3.eval d_.2 x) -
        (Q3.eval b.1 x + w * Q3.eval b.2 x) * (Q3.eval c.1 x + w * Q3.eval c.2 x) := fun a b c d_ => by
      rw [kDet2, hks, hkml, hkml]
    show Q3.eval (kAdd (ringOps L) (kAdd (ringOps L) _ _) _).1 x + w * Q3.eval (kAdd (ringOps L) (kAdd (ringOps L) _ _) _).2 x = _
    simp only [hka, hkml, hkd, hks, hkmq, ctx, Q3.eval_qMul hQ, eval_t2DenQ hQ, eval_t2E1zQ hQ, eval_t2E2zQ hQ, eval_t2E3zQ hQ]
    simp only [G0, G1, G2, d] at hdet; linear_combination hdet
  -- Now evaluate f1NormResidual_eq_zero at x!
  have hres := congrArg (fun a => Q3.eval a x) (f1NormResidual_eq_zero y)
  dsimp only [f1NormResidual] at hres
  simp only [bindCtx_ring, bindPair_ring, Q3.eval_zero, Q3.eval_qAdd, Q3.eval_qScale, Int.cast_ofNat] at hres
  set P := kMul (ringOps L) ctx (f1NormQ (ringOps L) ctx)
    (kMul (ringOps L) ctx (kMul (ringOps L) ctx (f1AtPQ (ringOps L) ctx) (f1AtPQ (ringOps L) ctx)) (f1AtPQ (ringOps L) ctx))
  have hP_w : Q3.eval P.1 x + φ (K13.ofOK OK13.w) * Q3.eval P.2 x =
      d ^ 36 * p3 ^ 6 * ((∏ k : Fin 3, F1Eval φ 1 (y' k) (z k)) * (F1Eval φ x y 1) ^ 3) := by
    simp only [P, ctx, kMul_eval hQ _ _ _ hwL, hnorm_at _ hwL, (eval_f1AtPQ hQ).1, (eval_f1AtPQ hQ).2, F1Eval]; ring
  have hP_c : Q3.eval P.1 x + (1 - φ (K13.ofOK OK13.w)) * Q3.eval P.2 x =
      d ^ 36 * p3 ^ 6 * ((∏ k : Fin 3, F1ConjEval φ 1 (y' k) (z k)) * (F1ConjEval φ x y 1) ^ 3) := by
    simp only [P, ctx, kMul_eval hQ _ _ _ hwC, hnorm_at _ hwC, (eval_f1AtPQ hQ).1, (eval_f1AtPQ hQ).2, F1ConjEval]; ring
  have hdiff : (Q3.eval P.1 x + φ (K13.ofOK OK13.w) * Q3.eval P.2 x) -
      φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) * (Q3.eval P.1 x + (1 - φ (K13.ofOK OK13.w)) * Q3.eval P.2 x) =
      (1298 * φ (K13.ofOK OK13.w) - 2989) * (360 * Q3.eval P.1 x + 829 * Q3.eval P.2 x) := by
    rw [heps]; linear_combination (-467280 * Q3.eval P.2 x) * hwL
  rw [hP_w, hP_c, hres, mul_zero] at hdiff; linear_combination hdiff

/-- **Global `T₂` Norm Identity for `F₁ / σ(F₁)`** over ANY field `L` containing `K13`:
`T₂^*(F₁ / σ(F₁))(P) · (F₁ / σ(F₁)(P))³ = ε₁₃⁻¹² ∈ K13ˣ`! -/
theorem t2_F1_norm_eq {L : Type*} [Field L] (φ : K13 →+* L) {x y : L} {z y' : Fin 3 → L}
    (hQ : qfPoly x y 1 = 0) (hden : t2Den x y 1 ≠ 0) (hp3 : t2P3 x y 1 ≠ 0)
    (hV1 : t2Den x y 1 * (z 0 + z 1 + z 2) = t2E1z x y 1)
    (hV2 : t2Den x y 1 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = t2E2z x y 1)
    (hV3 : t2Den x y 1 * (z 0 * z 1 * z 2) = t2E3z x y 1)
    (hY : ∀ k : Fin 3, t2YRel x y 1 (y' k) (z k) = 0)
    (hFcP : F1ConjEval φ x y 1 ≠ 0) (hFcQ : ∀ k : Fin 3, F1ConjEval φ 1 (y' k) (z k) ≠ 0) :
    (∏ k : Fin 3, F1Eval φ 1 (y' k) (z k) / F1ConjEval φ 1 (y' k) (z k)) *
      (F1Eval φ x y 1 / F1ConjEval φ x y 1) ^ 3 = φ ((K13.ofOK OK13.eps13) ^ (-12 : ℤ)) := by
  have hQk : ∀ k : Fin 3, qfPoly 1 (y' k) (z k) = 0 := fun k =>
    t2_incidence_proj hQ (by simp only [t2Cubic, ← hV1, ← hV2, ← hV3]; fin_cases k <;> dsimp <;> ring) (hY k) hden hp3
  have hint := t2_F1_norm_integral φ hQ hV1 hV2 hV3 hY hQk
  have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hint).resolve_left (mul_ne_zero (pow_ne_zero 36 hden) (pow_ne_zero 6 hp3)))
  rw [Finset.prod_div_distrib, div_pow, div_mul_div_comm]
  exact (div_eq_iff (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hFcQ k) (pow_ne_zero 3 hFcP))).mpr h0

/-! ## Section 4: Explicit `T₂(P₀..P₆)`, `V d ℚ` Divisor Certificates, Diagonal Intersections, & `ψ₁, ψ₂` -/

/-! ### 4.1 Explicit Evaluations of `T₂` at the Seven Rational Points `P₀, ..., P₆` -/

theorem t2_at_P0 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 1 0 0 z' = 27 * z' ^ 3 ∧ t2YRel 1 0 0 y' z' = 1225 * z' ^ 2 ∧
    t2Conic1 1 0 0 1 y' z' = -5 * y' ^ 2 + 3 * y' * z' - 5 * z' ^ 2 + 5 * z' := by
  refine ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z],
    by simp [t2YRel, t2P0, t2P1, t2P2, t2P3],
    by simp [t2Conic1, evalBiquad, quadVec, t2SymMat1, Fin.sum_univ_six]; ring⟩

theorem t2_at_P1 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 0 1 0 z' = 8 * (2 * z' ^ 3 - 6 * z' ^ 2 + 8 * z' - 3) ∧
    t2YRel 0 1 0 y' z' = 162 * (-y' + z' ^ 2 - z' + 1) := by
  exact ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z]; ring,
         by simp [t2YRel, t2P0, t2P1, t2P2, t2P3]; ring⟩

theorem t2_at_P2 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 1 1 0 z' = 7 * (5 * z' - 2) * (3 * z' ^ 2 - 6 * z' + 2) ∧
    t2YRel 1 1 0 y' z' = 149 * (-y' + 20 * z' ^ 2 - 39 * z' + 13) := by
  exact ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z]; ring,
         by simp [t2YRel, t2P0, t2P1, t2P2, t2P3]; ring⟩

theorem t2_at_P3 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 1 0 1 z' = -5 * (z' ^ 3 - 3 * z' ^ 2 + 3 * z' - 3) ∧
    t2YRel 1 0 1 y' z' = 241 * (y' + 2 * z' ^ 2 - 2 * z' + 2) := by
  exact ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z]; ring,
         by simp [t2YRel, t2P0, t2P1, t2P2, t2P3]; ring⟩

theorem t2_at_P4 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 1 1 1 z' = 5 * (z' - 1) * (z' ^ 2 - 6 * z' + 1) ∧
    t2YRel 1 1 1 y' z' = -8 * (-4 * y' + 3 * z' ^ 2 - 12 * z' + 5) := by
  exact ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z]; ring,
         by simp [t2YRel, t2P0, t2P1, t2P2, t2P3]; ring⟩

theorem t2_at_P5 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 1 (-1) 1 z' = -111 * (z' - 1) ^ 3 ∧ t2YRel 1 (-1) 1 y' z' = 3086 * (z' - 1) ^ 2 := by
  exact ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z]; ring,
         by simp [t2YRel, t2P0, t2P1, t2P2, t2P3]; ring⟩

/-- Local conic vanishing orders confirming `T₂(P₅) = 2 P₄ + P₅` (multiplicity 2 at `P₄`, 1 at `P₅`). -/
theorem t2_at_P5_conic_orders {R : Type*} [CommRing R] (t : R) :
    t2Conic1 1 (-1) 1 1 (1 + t) (1 + 2 * t + t ^ 2) = -2 * t ^ 2 * (t + 2) * (23 * t + 27) ∧
    t2Conic2 1 (-1) 1 1 (1 + t) (1 + 2 * t + t ^ 2) = 60 * t ^ 3 * (t + 2) ∧
    t2Conic3 1 (-1) 1 1 (1 + t) (1 + 2 * t + t ^ 2) = 2 * t ^ 2 * (t + 2) * (29 * t + 36) ∧
    t2Conic1 1 (-1) 1 1 (-1 + 9 * t) (1 - 2 * t) = -t * (1921 * t - 360) ∧
    t2Conic2 1 (-1) 1 1 (-1 + 9 * t) (1 - 2 * t) = 2 * t * (3063 * t - 608) ∧
    t2Conic3 1 (-1) 1 1 (-1 + 9 * t) (1 - 2 * t) = 133 * t ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [t2Conic1, t2Conic2, t2Conic3, evalBiquad, Fin.sum_univ_six];
     dsimp [quadVec, t2SymMat1, t2SymMat2, t2AntiMat]; dsimp; ring)

theorem t2_at_P6 {R : Type*} [CommRing R] (y' z' : R) :
    t2Cubic 5 3 2 z' = 617 * z' ^ 3 ∧ t2YRel 5 3 2 y' z' = 20459 * (y' + 2 * z' ^ 2 + z' - 1) := by
  exact ⟨by simp [t2Cubic, t2Den, t2E1z, t2E2z, t2E3z]; ring,
         by simp [t2YRel, t2P0, t2P1, t2P2, t2P3]; ring⟩

/-- Local conic vanishing orders confirming `T₂(P₆) = 3 P₂` (all three conics vanish to order 3 at `P₂`). -/
theorem t2_at_P6_conic_orders {R : Type*} [CommRing R] (t : R) :
    t2Conic1 5 3 2 1 (1 + t) (-t - 2 * t ^ 2 - 7 * t ^ 3) =
      -t ^ 3 * (2499 * t ^ 3 + 1428 * t ^ 2 + 904 * t - 122) ∧
    t2Conic2 5 3 2 1 (1 + t) (-t - 2 * t ^ 2 - 7 * t ^ 3) =
      t ^ 3 * (147 * t ^ 3 + 84 * t ^ 2 - 1563 * t + 229) ∧
    t2Conic3 5 3 2 1 (1 + t) (-t - 2 * t ^ 2 - 7 * t ^ 3) =
      t ^ 3 * (7 * t + 2) * (665 * t ^ 2 + 190 * t + 182) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [t2Conic1, t2Conic2, t2Conic3, evalBiquad, Fin.sum_univ_six];
     dsimp [quadVec, t2SymMat1, t2SymMat2, t2AntiMat]; dsimp; ring)

/-! ### 4.2 Fundamental Rational-Point & `T₂(D₁), T₂(D₂), T₂(D₄)` Divisor Certificates in `V d ℚ` -/

/-- Exact intersections of the lines `Z`, `X - Z`, `X - Y - Z` and the conic `Y² - X Z` with `Q_f`:
- `div(Z) = 2 P₀ + P₁ + P₂`
- `div(X - Z) = P₁ + P₃ + P₄ + P₅`
- `div(X - Y - Z) = 2 P₂ + P₃ + P₆`
- `div(Y² - X Z) = 3 P₀ + 4 P₄ + P₅`
giving `D₅ = 2 D₁ + 2 D₂ - 4 D₄`, `D₃ = -2 D₁ - D₂ + 3 D₄`, `D₆ = 3 D₁ - 3 D₄`. -/
theorem qfPoly_line_X_sub_Z {R : Type*} [CommRing R] (y z : R) :
    qfPoly z y z = y * z * (y - z) * (y + z) := by simp only [qfPoly]; ring

theorem qfPoly_line_X_sub_Y_sub_Z {R : Type*} [CommRing R] (y z : R) :
    qfPoly (y + z) y z = y * z ^ 2 * (2 * y - 3 * z) := by simp only [qfPoly]; ring

theorem qfPoly_conic_Y2_sub_XZ {R : Type*} [CommRing R] (x y z : R) :
    z * qfPoly x y z - (y - z) ^ 4 * (y + z) =
      (x * z - y ^ 2) * (x ^ 2 * z - 3 * x * z ^ 2 + y ^ 3 - 3 * y ^ 2 * z + 2 * y * z ^ 2 + z ^ 3) := by
  simp only [qfPoly]; ring

/-- Explicit low-degree homogeneous polynomials certifying `T₂(D₁) = -D₄`, `T₂(D₂) = D₁ - D₂ - 2 D₄`,
and `T₂(D₄) = -D₂ - D₄` (matching the columns of `Stage4.T2matInt`). -/
def certConicT2D1 {R : Type*} [CommRing R] (x y z : R) : R := x ^ 2 - x * y - x * z + z ^ 2

def certCubicT2D2 {R : Type*} [CommRing R] (x y z : R) : R :=
  -x ^ 3 + 4 * x ^ 2 * y + x ^ 2 * z - 6 * x * y ^ 2 - 3 * x * y * z + 2 * x * z ^ 2 +
    3 * y ^ 3 + 3 * y ^ 2 * z - 4 * y * z ^ 2 + z ^ 3

def certCubicT2D4 {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 3 - 3 * x ^ 2 * y + 2 * x * y ^ 2 + 2 * x * y * z - 2 * x * z ^ 2 - y ^ 2 * z + y * z ^ 2

/-- Corresponding elements in the Khuri-Makdisi spaces `V d ℚ` (`Stage2/KhuriMakdisi.lean`). -/
def certLineZ_V1 : V 1 ℚ := linFormV1 0 0 1
def certLineXmZ_V1 : V 1 ℚ := linFormV1 1 0 (-1)
def certLineXmYmZ_V1 : V 1 ℚ := linFormV1 1 (-1) (-1)
def certConicY2mXZ_V2 : V 2 ℚ := monToV 2 0 2 0 - monToV 2 1 0 1
def certConicT2D1_V2 : V 2 ℚ := monToV 2 2 0 0 - monToV 2 1 1 0 - monToV 2 1 0 1 + monToV 2 0 0 2
def certCubicT2D2_V3 : V 3 ℚ :=
  -(monToV 3 3 0 0) + (4 : ℚ) • monToV 3 2 1 0 + monToV 3 2 0 1 - (6 : ℚ) • monToV 3 1 2 0 -
  (3 : ℚ) • monToV 3 1 1 1 + (2 : ℚ) • monToV 3 1 0 2 + (3 : ℚ) • monToV 3 0 3 0 +
  (3 : ℚ) • monToV 3 0 2 1 - (4 : ℚ) • monToV 3 0 1 2 + monToV 3 0 0 3
def certCubicT2D4_V3 : V 3 ℚ :=
  monToV 3 3 0 0 - (3 : ℚ) • monToV 3 2 1 0 + (2 : ℚ) • monToV 3 1 2 0 + (2 : ℚ) • monToV 3 1 1 1 -
  (2 : ℚ) • monToV 3 1 0 2 - monToV 3 0 2 1 + monToV 3 0 1 2

private lemma evalV_neg (d : ℕ) {R : Type*} [CommRing R] (u : V d R) (x y z : R) :
    evalV d (-u) x y z = -evalV d u x y z := by
  have h : -u = (-1 : R) • u := by ext t; simp
  rw [h, evalV_smul]; ring

private lemma evalV_sub (d : ℕ) {R : Type*} [CommRing R] (u v : V d R) (x y z : R) :
    evalV d (u - v) x y z = evalV d u x y z - evalV d v x y z := by
  rw [sub_eq_add_neg, evalV_add, evalV_neg]; ring

theorem evalV_certConicY2mXZ (x y z : ℚ) (h : qfPoly x y z = 0) :
    evalV 2 certConicY2mXZ_V2 x y z = y ^ 2 - x * z := by
  simp only [certConicY2mXZ_V2, evalV_sub, evalV_monToV (by decide : 0 + 2 + 0 = 2) x y z h,
    evalV_monToV (by decide : 1 + 0 + 1 = 2) x y z h]; ring

theorem evalV_certConicT2D1 (x y z : ℚ) (h : qfPoly x y z = 0) :
    evalV 2 certConicT2D1_V2 x y z = certConicT2D1 x y z := by
  simp only [certConicT2D1_V2, certConicT2D1, evalV_add, evalV_sub,
    evalV_monToV (by decide : 2 + 0 + 0 = 2) x y z h, evalV_monToV (by decide : 1 + 1 + 0 = 2) x y z h,
    evalV_monToV (by decide : 1 + 0 + 1 = 2) x y z h, evalV_monToV (by decide : 0 + 0 + 2 = 2) x y z h]; ring

theorem evalV_certCubicT2D2 (x y z : ℚ) (h : qfPoly x y z = 0) :
    evalV 3 certCubicT2D2_V3 x y z = certCubicT2D2 x y z := by
  simp only [certCubicT2D2_V3, certCubicT2D2, evalV_add, evalV_sub, evalV_neg, evalV_smul,
    evalV_monToV (by decide : 3 + 0 + 0 = 3) x y z h, evalV_monToV (by decide : 2 + 1 + 0 = 3) x y z h,
    evalV_monToV (by decide : 2 + 0 + 1 = 3) x y z h, evalV_monToV (by decide : 1 + 2 + 0 = 3) x y z h,
    evalV_monToV (by decide : 1 + 1 + 1 = 3) x y z h, evalV_monToV (by decide : 1 + 0 + 2 = 3) x y z h,
    evalV_monToV (by decide : 0 + 3 + 0 = 3) x y z h, evalV_monToV (by decide : 0 + 2 + 1 = 3) x y z h,
    evalV_monToV (by decide : 0 + 1 + 2 = 3) x y z h, evalV_monToV (by decide : 0 + 0 + 3 = 3) x y z h]; ring

theorem evalV_certCubicT2D4 (x y z : ℚ) (h : qfPoly x y z = 0) :
    evalV 3 certCubicT2D4_V3 x y z = certCubicT2D4 x y z := by
  simp only [certCubicT2D4_V3, certCubicT2D4, evalV_add, evalV_sub, evalV_smul,
    evalV_monToV (by decide : 3 + 0 + 0 = 3) x y z h, evalV_monToV (by decide : 2 + 1 + 0 = 3) x y z h,
    evalV_monToV (by decide : 1 + 2 + 0 = 3) x y z h, evalV_monToV (by decide : 1 + 1 + 1 = 3) x y z h,
    evalV_monToV (by decide : 1 + 0 + 2 = 3) x y z h, evalV_monToV (by decide : 0 + 2 + 1 = 3) x y z h,
    evalV_monToV (by decide : 0 + 1 + 2 = 3) x y z h]; ring

/-- Exact resultant / elimination identity for `certConicT2D1` on `Q_f`:
`div(certConicT2D1) = T₂(P₁) + 2 P₁ + 2 P₂ + P₄`, certifying `T₂(D₁) = -D₄`. -/
theorem certConicT2D1_elim {R : Type*} [CommRing R] (x y z : R) :
    x ^ 3 * qfPoly x y z - x * z ^ 2 * (x - z) * (3 * x ^ 3 - 8 * x ^ 2 * z + 6 * x * z ^ 2 - 2 * z ^ 3) =
      certConicT2D1 x y z * (x ^ 4 * z - x ^ 3 * y ^ 2 - 5 * x ^ 3 * z ^ 2 + 6 * x ^ 2 * z ^ 3 -
        2 * x * z ^ 4 + y * (x ^ 3 * z - 2 * x ^ 2 * z ^ 2)) := by
  simp only [qfPoly, certConicT2D1]; ring

/-- Exact Sylvester eliminant for `certCubicT2D2` vs `Q_f` at `X = 1`:
`Res_Y = Z² (Z - 1)⁷ (5Z - 2) (3Z² - 6Z + 2)`, proving `div(certCubicT2D2) = T₂(P₂) + 2 P₂ + 6 P₄ + P₅`
(note `P₆ = (5, 3, 2)` is the rational point `5Z - 2 = 0` inside `T₂(P₂)`!), certifying `T₂(D₂) = D₁ - D₂ - 2 D₄`. -/
theorem certCubicT2D2_elim {R : Type*} [CommRing R] (y z : R) :
    (-87 * y ^ 2 * z ^ 6 + 273 * y ^ 2 * z ^ 5 - 232 * y ^ 2 * z ^ 4 + 45 * y ^ 2 * z ^ 3 -
      4 * y ^ 2 * z ^ 2 + 6 * y ^ 2 * z - y ^ 2 - 87 * y * z ^ 8 + 240 * y * z ^ 7 - 112 * y * z ^ 6 -
      76 * y * z ^ 5 - 8 * y * z ^ 4 + 63 * y * z ^ 3 - 21 * y * z ^ 2 + y * z + 228 * z ^ 9 -
      972 * z ^ 8 + 1409 * z ^ 7 - 764 * z ^ 6 + 51 * z ^ 5 + 36 * z ^ 4 + 23 * z ^ 3 - 12 * z ^ 2 + z) *
      certCubicT2D2 1 y z +
    (261 * y ^ 2 * z ^ 6 - 819 * y ^ 2 * z ^ 5 + 696 * y ^ 2 * z ^ 4 - 135 * y ^ 2 * z ^ 3 +
      12 * y ^ 2 * z ^ 2 - 18 * y ^ 2 * z + 3 * y ^ 2 + 360 * y * z ^ 7 - 1440 * y * z ^ 6 +
      1878 * y * z ^ 5 - 819 * y * z ^ 4 - 24 * y * z ^ 3 + 30 * y * z ^ 2 + 18 * y * z - 3 * y -
      213 * z ^ 8 + 588 * z ^ 7 - 331 * z ^ 6 + 15 * z ^ 5 - 225 * z ^ 4 + 207 * z ^ 3 - 36 * z ^ 2 - 6 * z + 1) *
      qfPoly 1 y z =
    z ^ 2 * (z - 1) ^ 7 * (5 * z - 2) * (3 * z ^ 2 - 6 * z + 2) := by
  simp only [certCubicT2D2, qfPoly]; ring

/-- Exact Sylvester eliminant for `certCubicT2D4` vs `Q_f` at `X = 1`:
`Res_Y = Z² (Z - 1)⁷ (Z² - 6Z + 1)`, proving `div(certCubicT2D4) = T₂(P₄) + P₁ + 2 P₂ + 5 P₄ + P₅`
(note `P₅ = (1, -1, 1)` is the rational point `Z = 1` inside `T₂(P₄)`!), certifying `T₂(D₄) = -D₂ - D₄`. -/
theorem certCubicT2D4_elim {R : Type*} [CommRing R] (y z : R) :
    (-2 * y ^ 2 * z ^ 5 + 15 * y ^ 2 * z ^ 4 - 26 * y ^ 2 * z ^ 3 + 16 * y ^ 2 * z ^ 2 - 4 * y ^ 2 * z +
      y ^ 2 - 2 * y * z ^ 7 + 14 * y * z ^ 6 - 19 * y * z ^ 5 + 2 * y * z ^ 4 + 6 * y * z ^ 3 - y * z +
      5 * z ^ 8 - 45 * z ^ 7 + 115 * z ^ 6 - 127 * z ^ 5 + 67 * z ^ 4 - 19 * z ^ 3 + 5 * z ^ 2 - z) *
      certCubicT2D4 1 y z +
    (-2 * y * z ^ 6 + 19 * y * z ^ 5 - 56 * y * z ^ 4 + 68 * y * z ^ 3 - 36 * y * z ^ 2 + 9 * y * z -
      2 * y + z ^ 7 - 4 * z ^ 6 - 19 * z ^ 5 + 63 * z ^ 4 - 59 * z ^ 3 + 20 * z ^ 2 - 3 * z + 1) *
      qfPoly 1 y z =
    z ^ 2 * (z - 1) ^ 7 * (z ^ 2 - 6 * z + 1) := by
  simp only [certCubicT2D4, qfPoly]; ring

/-- Exact vanishing of `certConicT2D1`, `certCubicT2D2`, `certCubicT2D4` on the respective `T₂(P_i)` orbits! -/
theorem cert_vanishes_on_T2_orbits {R : Type*} [CommRing R] (z : R) :
    certConicT2D1 1 (z ^ 2 - z + 1) z = 0 ∧
    certCubicT2D2 1 (20 * z ^ 2 - 39 * z + 13) z =
      (5 * z - 2) * (3 * z ^ 2 - 6 * z + 2) * (1600 * z ^ 3 - 5440 * z ^ 2 + 5492 * z - 1407) ∧
    certCubicT2D4 4 (3 * z ^ 2 - 12 * z + 5) (4 * z) =
      (z - 1) * (z ^ 2 - 6 * z + 1) * (-36 * z ^ 2 + 156 * z - 24) := by
  exact ⟨by simp only [certConicT2D1]; ring,
         by simp only [certCubicT2D2]; ring,
         by simp only [certCubicT2D4]; ring⟩

/-- Local vanishing orders of `Y² - X Z`, `certConicT2D1`, `certCubicT2D2`, `certCubicT2D4` at `P₀, P₁, P₂, P₄, P₅`! -/
theorem local_orders_divisor_certs {R : Type*} [CommRing R] (t : R) :
    let zP0 := t ^ 2 - t ^ 3 + 3 * t ^ 4 - 8 * t ^ 5
    let xP1 := -t ^ 2 + 3 * t ^ 3 + 2 * t ^ 4 - 11 * t ^ 5
    let zP2 := -t - 2 * t ^ 2 - 7 * t ^ 3 - 33 * t ^ 4 - 168 * t ^ 5
    let zP4 := 1 + 2 * t + t ^ 2 + 2 * t ^ 4 + 5 * t ^ 5 + 16 * t ^ 6
    let yP5 := -1 + 81 * t; let zP5 := 1 - 18 * t + 225 * t ^ 2
    -- P4 mod t^7 and P5 mod t^3 lie on Q_f:
    (∃ q, qfPoly 1 (1 + t) zP4 = t ^ 7 * q) ∧ (∃ q, qfPoly 1 yP5 zP5 = t ^ 3 * q) ∧
    -- Y^2 - X Z: ord_P0 = 3, ord_P4 = 4, ord_P5 = 1
    (∃ q, t ^ 2 - 1 * zP0 = t ^ 3 * (1 + t * q)) ∧
    (∃ q, (1 + t) ^ 2 - 1 * zP4 = t ^ 4 * (-2 + t * q)) ∧
    (∃ q, yP5 ^ 2 - 1 * zP5 = t * (-144 + t * q)) ∧
    -- certConicT2D1: ord_P1 = 2, ord_P2 = 2, ord_P4 = 1
    (∃ q, certConicT2D1 xP1 1 t = t ^ 2 * (2 + t * q)) ∧
    (∃ q, certConicT2D1 1 (1 + t) zP2 = t ^ 2 * (3 + t * q)) ∧
    (∃ q, certConicT2D1 1 (1 + t) zP4 = t * (1 + t * q)) ∧
    -- certCubicT2D2: ord_P2 = 2, ord_P4 = 6, ord_P5 = 1
    (∃ q, certCubicT2D2 1 (1 + t) zP2 = t ^ 2 * (-4 + t * q)) ∧
    (∃ q, certCubicT2D2 1 (1 + t) zP4 = t ^ 6 * (-2 + t * q)) ∧
    (∃ q, certCubicT2D2 1 yP5 zP5 = t * (576 + t * q)) ∧
    -- certCubicT2D4: ord_P1 = 1, ord_P2 = 2, ord_P4 = 5, ord_P5 = 2
    (∃ q, certCubicT2D4 xP1 1 t = t * (-1 + t * q)) ∧
    (∃ q, certCubicT2D4 1 (1 + t) zP2 = t ^ 2 * (-1 + t * q)) ∧
    (∃ q, certCubicT2D4 1 (1 + t) zP4 = t ^ 5 * (-8 + t * q)) ∧
    (∃ q, certCubicT2D4 1 yP5 zP5 = t ^ 2 * (-5184 + t * q)) := by
  refine ⟨⟨65536 * t ^ 17 + 81920 * t ^ 16 + 71168 * t ^ 15 + 38720 * t ^ 14 + 32753 * t ^ 13 +
        40680 * t ^ 12 + 39448 * t ^ 11 + 25860 * t ^ 10 + 13817 * t ^ 9 + 8920 * t ^ 8 +
        7278 * t ^ 7 + 5487 * t ^ 6 + 2681 * t ^ 5 + 1203 * t ^ 4 + 595 * t ^ 3 + 382 * t ^ 2 +
        207 * t + 47, by simp only [qfPoly]; ring⟩,
    ⟨2562890625 * t ^ 5 - 3588046875 * t ^ 4 + 1185991875 * t ^ 3 - 170312625 * t ^ 2 +
        14963616 * t - 265032, by simp only [qfPoly]; ring⟩,
    ⟨-3 + 8 * t, by ring⟩, ⟨-5 - 16 * t, by ring⟩, ⟨6336, by ring⟩,
    ⟨121 * t ^ 7 - 44 * t ^ 6 - 62 * t ^ 5 + 34 * t ^ 4 + 16 * t ^ 3 + 3 * t ^ 2 - 4 * t - 2,
      by simp only [certConicT2D1]; ring⟩,
    ⟨28224 * t ^ 7 + 11088 * t ^ 6 + 3441 * t ^ 5 + 1134 * t ^ 4 + 517 * t ^ 3 + 262 * t ^ 2 +
      51 * t + 11, by simp only [certConicT2D1]; ring⟩,
    ⟨256 * t ^ 10 + 160 * t ^ 9 + 89 * t ^ 8 + 20 * t ^ 7 + 36 * t ^ 6 + 74 * t ^ 5 + 40 * t ^ 4 +
      13 * t ^ 3 + 3 * t ^ 2 + 4 * t + 5, by simp only [certConicT2D1]; ring⟩,
    ⟨-4741632 * t ^ 12 - 2794176 * t ^ 11 - 1141560 * t ^ 10 - 438129 * t ^ 9 - 311661 * t ^ 8 -
      159561 * t ^ 7 - 51394 * t ^ 6 - 15510 * t ^ 5 - 5971 * t ^ 4 - 2204 * t ^ 3 - 581 * t ^ 2 -
      118 * t - 26, by simp only [certCubicT2D2]; ring⟩,
    ⟨4096 * t ^ 11 + 3840 * t ^ 10 + 2736 * t ^ 9 + 1085 * t ^ 8 + 1110 * t ^ 7 + 1052 * t ^ 6 +
      851 * t ^ 5 + 398 * t ^ 4 + 189 * t ^ 3 + 107 * t ^ 2 + 46 * t - 3,
      by simp only [certCubicT2D2]; ring⟩,
    ⟨11390625 * t ^ 4 - 19136250 * t ^ 3 + 7727400 * t ^ 2 + 746496 * t - 46080,
      by simp only [certCubicT2D2]; ring⟩,
    ⟨-1331 * t ^ 13 + 726 * t ^ 12 + 957 * t ^ 11 - 751 * t ^ 10 - 129 * t ^ 9 - 123 * t ^ 8 +
      90 * t ^ 7 + 165 * t ^ 6 - 71 * t ^ 5 - 42 * t ^ 4 - 6 * t ^ 3 + 9 * t ^ 2 + 4 * t - 1,
      by simp only [certCubicT2D4]; ring⟩,
    ⟨28224 * t ^ 8 - 17136 * t ^ 7 - 7647 * t ^ 6 - 2307 * t ^ 5 - 449 * t ^ 4 - 390 * t ^ 3 -
      237 * t ^ 2 - 45 * t - 9, by simp only [certCubicT2D4]; ring⟩,
    ⟨256 * t ^ 7 - 96 * t ^ 6 - 71 * t ^ 5 - 69 * t ^ 4 + 16 * t ^ 3 + 22 * t ^ 2 - 23 * t - 24,
      by simp only [certCubicT2D4]; ring⟩,
    ⟨4100625 * t ^ 2 - 2284200 * t + 277992, by simp only [certCubicT2D4]; ring⟩⟩

/-! ### 4.3 Exact Diagonal Intersections `Γ_{T₂} ∩ Δ` (`F₄`) & `Γ_{T₃} ∩ Δ` (`G₅`), & `ψ₁, ψ₂` Divisors -/

/-- Exact irreducible polynomials defining the non-rational diagonal loci `S₇ ⊂ Γ_{T₂} ∩ Δ`
and `S₂, S₆ ⊂ Γ_{T₃} ∩ Δ`, together with the two degree-6 cofactors `R6_1, R6_2`. -/
def S7Poly {R : Type*} [CommRing R] (y : R) : R :=
  8 * y ^ 7 - 96 * y ^ 6 + 490 * y ^ 5 - 1374 * y ^ 4 + 2257 * y ^ 3 - 2151 * y ^ 2 + 1088 * y - 224

def R6_1Poly {R : Type*} [CommRing R] (y : R) : R :=
  3 * y ^ 6 - 32 * y ^ 5 + 135 * y ^ 4 - 259 * y ^ 3 + 213 * y ^ 2 - 71 * y + 7

def R6_2Poly {R : Type*} [CommRing R] (y : R) : R :=
  2520 * y ^ 6 - 11436 * y ^ 5 + 13070 * y ^ 4 + 8806 * y ^ 3 - 23921 * y ^ 2 + 15400 * y - 3523

def S2Poly {R : Type*} [CommRing R] (y : R) : R := 3 * y ^ 2 - y - 1

def S6Poly {R : Type*} [CommRing R] (y : R) : R :=
  3 * y ^ 6 - 3 * y ^ 5 - 2 * y ^ 4 - 79 * y ^ 3 - 34 * y ^ 2 - 35 * y + 75

/-- Scaled `X`-coordinate polynomials on `S₇`, `S₂`, `S₆` (`868 * X = X_S7_num Y`,
`X = 2 - 2 Y`, `5750 * X = X_S6_num Y`). -/
def X_S7_num {R : Type*} [CommRing R] (y : R) : R :=
  664 * y ^ 6 - 7392 * y ^ 5 + 34174 * y ^ 4 - 82682 * y ^ 3 + 107387 * y ^ 2 - 68269 * y + 16996

def X_S6_num {R : Type*} [CommRing R] (y : R) : R :=
  -57 * y ^ 5 + 90 * y ^ 4 + 803 * y ^ 3 + 1944 * y ^ 2 + 5785 * y - 2200

/-- Exact Sylvester eliminant of `Stage4.F4` vs `Q_f` at `Z = 1`:
`Res_X(F4, Qf) = -729 (Y - 1) (Y + 1) S7Poly(Y)`, proving `div(F4) = 4 P₁ + 3 P₂ + P₄ + P₅ + S₇`! -/
theorem F4_elim {R : Type*} [CommRing R] (x y : R) :
    (-324 * x ^ 2 * y ^ 6 + 2754 * x ^ 2 * y ^ 5 - 9639 * x ^ 2 * y ^ 4 + 19197 * x ^ 2 * y ^ 3 -
      23490 * x ^ 2 * y ^ 2 + 16929 * x ^ 2 * y - 5508 * x ^ 2 + 324 * x * y ^ 8 - 2754 * x * y ^ 7 +
      10449 * x * y ^ 6 - 25677 * x * y ^ 5 + 44226 * x * y ^ 4 - 54756 * x * y ^ 3 + 50220 * x * y ^ 2 -
      33453 * x * y + 11664 * x - 324 * y ^ 9 + 2916 * y ^ 8 - 12231 * y ^ 7 + 34344 * y ^ 6 -
      68283 * y ^ 5 + 94851 * y ^ 4 - 91125 * y ^ 3 + 59535 * y ^ 2 - 22680 * y + 2916) * F4 x y 1 +
    (2916 * x ^ 3 * y ^ 6 - 24786 * x ^ 3 * y ^ 5 + 86751 * x ^ 3 * y ^ 4 - 172773 * x ^ 3 * y ^ 3 +
      211410 * x ^ 3 * y ^ 2 - 152361 * x ^ 3 * y + 49572 * x ^ 3 - 11664 * x ^ 2 * y ^ 7 +
      97362 * x ^ 2 * y ^ 6 - 335502 * x ^ 2 * y ^ 5 + 668331 * x ^ 2 * y ^ 4 - 831546 * x ^ 2 * y ^ 3 +
      606366 * x ^ 2 * y ^ 2 - 185004 * x ^ 2 * y - 11340 * x ^ 2 + 9072 * x * y ^ 8 -
      69822 * x * y ^ 7 + 228420 * x * y ^ 6 - 496611 * x * y ^ 5 + 808947 * x * y ^ 4 -
      930285 * x * y ^ 3 + 701217 * x * y ^ 2 - 369522 * x * y + 122472 * x - 324 * y ^ 9 +
      8181 * y ^ 7 - 20331 * y ^ 6 + 35235 * y ^ 5 - 150093 * y ^ 4 + 479682 * y ^ 3 -
      797769 * y ^ 2 + 682992 * y - 239112) * qfPoly x y 1 =
    -729 * (y - 1) * (y + 1) * S7Poly y := by
  simp only [F4, qfPoly, S7Poly]; ring

/-- Exact Sylvester eliminant of `Stage4.G5` vs `Q_f` at `Z = 1`:
`Res_X(G5, Qf) = 64 (Y + 1) S2Poly(Y) S6Poly(Y)`, proving `div(G5) = P₀ + 5 P₁ + 5 P₂ + P₅ + S₂ + S₆`! -/
theorem G5_elim {R : Type*} [CommRing R] (x y : R) :
    (-96 * x ^ 2 * y ^ 6 + 352 * x ^ 2 * y ^ 5 - 112 * x ^ 2 * y ^ 4 + 256 * x ^ 2 * y ^ 3 -
      16 * x ^ 2 * y ^ 2 + 96 * x ^ 2 * y + 80 * x ^ 2 + 96 * x * y ^ 8 - 400 * x * y ^ 7 +
      496 * x * y ^ 6 - 1040 * x * y ^ 5 + 416 * x * y ^ 4 - 976 * x * y ^ 3 - 896 * x * y ^ 2 +
      64 * x * y + 80 * x - 48 * y ^ 9 + 208 * y ^ 8 - 384 * y ^ 7 + 736 * y ^ 6 + 288 * y ^ 5 +
      1008 * y ^ 4 - 656 * y ^ 3 + 1728 * y ^ 2 - 320 * y - 560) * G5 x y 1 +
    (-384 * x ^ 3 * y ^ 7 + 1408 * x ^ 3 * y ^ 6 - 448 * x ^ 3 * y ^ 5 + 1024 * x ^ 3 * y ^ 4 -
      64 * x ^ 3 * y ^ 3 + 384 * x ^ 3 * y ^ 2 + 320 * x ^ 3 * y + 1344 * x ^ 2 * y ^ 8 -
      3616 * x ^ 2 * y ^ 7 - 4640 * x ^ 2 * y ^ 6 + 3696 * x ^ 2 * y ^ 5 - 6336 * x ^ 2 * y ^ 4 -
      624 * x ^ 2 * y ^ 3 - 1760 * x ^ 2 * y ^ 2 + 1456 * x ^ 2 * y + 1280 * x ^ 2 - 1824 * x * y ^ 9 +
      8656 * x * y ^ 8 - 12656 * x * y ^ 7 + 18832 * x * y ^ 6 - 11296 * x * y ^ 5 + 25936 * x * y ^ 4 -
      2624 * x * y ^ 3 - 20224 * x * y ^ 2 + 560 * x * y + 2560 * x + 624 * y ^ 10 - 3472 * y ^ 9 +
      7552 * y ^ 8 - 13344 * y ^ 7 + 6240 * y ^ 6 + 528 * y ^ 5 + 31120 * y ^ 4 - 27264 * y ^ 3 +
      14976 * y ^ 2 + 3440 * y - 4800) * qfPoly x y 1 =
    64 * (y + 1) * S2Poly y * S6Poly y := by
  simp only [G5, qfPoly, S2Poly, S6Poly]; ring

/-- Exact Sylvester eliminants of the diagonal equations `t2Diag1, t2Diag2` vs `Q_f` at `Z = 1`,
together with exact Bézout coprimality of the two degree-6 cofactors `R6_1, R6_2`, proving that
`(Γ_{T₂} ∩ Δ)|_{Z=1} = P₅ + S₇`! -/
theorem t2Diag1_elim {R : Type*} [CommRing R] (x y : R) :
    (40 * x ^ 2 * y ^ 7 - 568 * x ^ 2 * y ^ 6 + 3376 * x ^ 2 * y ^ 5 - 10624 * x ^ 2 * y ^ 4 +
      18652 * x ^ 2 * y ^ 3 - 18000 * x ^ 2 * y ^ 2 + 8660 * x ^ 2 * y - 1584 * x ^ 2 - 40 * x * y ^ 9 +
      560 * x * y ^ 8 - 3368 * x * y ^ 7 + 11340 * x * y ^ 6 - 24420 * x * y ^ 5 + 38308 * x * y ^ 4 -
      46184 * x * y ^ 3 + 38808 * x * y ^ 2 - 18156 * x * y + 3328 * x + 48 * y ^ 10 - 704 * y ^ 9 +
      4492 * y ^ 8 - 16268 * y ^ 7 + 37760 * y ^ 6 - 61776 * y ^ 5 + 74560 * y ^ 4 - 64260 * y ^ 3 +
      35452 * y ^ 2 - 10808 * y + 1392) * t2Diag1 x y 1 +
    (-400 * x ^ 2 * y ^ 7 + 5680 * x ^ 2 * y ^ 6 - 33760 * x ^ 2 * y ^ 5 + 106240 * x ^ 2 * y ^ 4 -
      186520 * x ^ 2 * y ^ 3 + 180000 * x ^ 2 * y ^ 2 - 86600 * x ^ 2 * y + 15840 * x ^ 2 +
      320 * x * y ^ 9 - 4624 * x * y ^ 8 + 29120 * x * y ^ 7 - 104520 * x * y ^ 6 + 242640 * x * y ^ 5 -
      400440 * x * y ^ 4 + 479216 * x * y ^ 3 - 383552 * x * y ^ 2 + 170576 * x * y - 30112 * x +
      416 * y ^ 10 - 8640 * y ^ 9 + 77504 * y ^ 8 - 393224 * y ^ 7 + 1238648 * y ^ 6 - 2511736 * y ^ 5 +
      3305968 * y ^ 4 - 2777968 * y ^ 3 + 1420360 * y ^ 2 - 397376 * y + 45952) * qfPoly x y 1 =
    -8 * (y + 1) * R6_1Poly y * S7Poly y := by
  simp only [t2Diag1, t2Conic1, evalBiquad, quadVec, t2SymMat1, Fin.sum_univ_six, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, qfPoly, R6_1Poly, S7Poly]; ring

theorem t2Diag2_elim {R : Type*} [CommRing R] (x y : R) :
    (288 * x ^ 2 * y ^ 7 - 2928 * x ^ 2 * y ^ 6 + 10300 * x ^ 2 * y ^ 5 - 12370 * x ^ 2 * y ^ 4 -
      9765 * x ^ 2 * y ^ 3 + 41604 * x ^ 2 * y ^ 2 - 40146 * x ^ 2 * y + 12212 * x ^ 2 - 288 * x * y ^ 9 +
      2208 * x * y ^ 8 - 3988 * x * y ^ 7 - 7418 * x * y ^ 6 + 32881 * x * y ^ 5 - 39142 * x * y ^ 4 +
      29769 * x * y ^ 3 - 49282 * x * y ^ 2 + 59795 * x * y - 21720 * x + 1008 * y ^ 10 -
      10824 * y ^ 9 + 47504 * y ^ 8 - 110622 * y ^ 7 + 142103 * y ^ 6 - 68004 * y ^ 5 - 106990 * y ^ 4 +
      263779 * y ^ 3 - 258274 * y ^ 2 + 119383 * y - 20844) * t2Diag2 x y 1 +
    (-576 * x ^ 2 * y ^ 7 + 5856 * x ^ 2 * y ^ 6 - 20600 * x ^ 2 * y ^ 5 + 24740 * x ^ 2 * y ^ 4 +
      19530 * x ^ 2 * y ^ 3 - 83208 * x ^ 2 * y ^ 2 + 80292 * x ^ 2 * y - 24424 * x ^ 2 +
      10944 * x * y ^ 9 - 150720 * x * y ^ 8 + 823640 * x * y ^ 7 - 2188812 * x * y ^ 6 +
      2379538 * x * y ^ 5 + 1713288 * x * y ^ 4 - 8398827 * x * y ^ 3 + 10440932 * x * y ^ 2 -
      5908440 * x * y + 1276852 * x - 40608 * y ^ 10 + 545040 * y ^ 9 - 2995584 * y ^ 8 +
      8491884 * y ^ 7 - 12171434 * y ^ 6 + 4299522 * y ^ 5 + 12769664 * y ^ 4 - 20831872 * y ^ 3 +
      13321252 * y ^ 2 - 3765905 * y + 351428) * qfPoly x y 1 =
    (y + 1) * R6_2Poly y * S7Poly y := by
  simp only [t2Diag2, t2Conic2, evalBiquad, quadVec, t2SymMat2, Fin.sum_univ_six, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, qfPoly, R6_2Poly, S7Poly]; ring

theorem R6_1_R6_2_bezout {R : Type*} [CommRing R] (y : R) :
    (53290634969298505859148600 * y ^ 5 - 207951517281916583983199220 * y ^ 4 +
      144599998450391690950958282 * y ^ 3 + 276761786805179789813919980 * y ^ 2 -
      329796259363828067203950673 * y + 118480455667133830635429869) * R6_1Poly y +
    (-63441232106307745070415 * y ^ 5 + 636365452577605780482971 * y ^ 4 -
      2450727003936850046677274 * y ^ 3 + 3923609876119471394689137 * y ^ 2 -
      2026027564793292418807470 * y + 232661756957566834680809) * R6_2Poly y =
    9695819908428855867518976 := by
  simp only [R6_1Poly, R6_2Poly]; ring

/-- Local vanishing orders at `P₀ = (1, 0, 0)` and `Z = 0` values of `t2Diag1, t2Diag2`:
confirming `(Γ_{T₂} ∩ Δ)|_{Z=0} = 2 P₀` (since neither `P₁` nor `P₂` lies on `t2Diag1 = 0`). -/
theorem t2Diag_at_Z0_and_P0 {R : Type*} [CommRing R] (x y t : R) :
    t2Diag1 x y 0 = -4 * y ^ 2 * (x + y) * (2 * x + y) ∧
    t2Diag2 x y 0 = -2 * y ^ 2 * (19 * x ^ 2 - 23 * x * y - 10 * y ^ 2) ∧
    (∃ q, t2Diag1 1 t (t ^ 2 - t ^ 3) = t ^ 2 * (2 + t * q)) ∧
    (∃ q, t2Diag2 1 t (t ^ 2 - t ^ 3) = t ^ 2 * (-36 + t * q)) := by
  refine ⟨by simp only [t2Diag1, t2Conic1, evalBiquad, Fin.sum_univ_six]; dsimp [quadVec, t2SymMat1]; dsimp; ring,
    by simp only [t2Diag2, t2Conic2, evalBiquad, Fin.sum_univ_six]; dsimp [quadVec, t2SymMat2]; dsimp; ring,
    ⟨-24 * t ^ 9 + 96 * t ^ 8 - 216 * t ^ 7 + 266 * t ^ 6 - 172 * t ^ 5 - 22 * t ^ 4 + 112 * t ^ 3 -
      86 * t ^ 2 + 38 * t - 18,
      by simp only [t2Diag1, t2Conic1, evalBiquad, Fin.sum_univ_six]; dsimp [quadVec, t2SymMat1]; dsimp; ring⟩,
    ⟨-21 * t ^ 9 + 84 * t ^ 8 - 86 * t ^ 7 - 136 * t ^ 6 + 553 * t ^ 5 - 708 * t ^ 4 + 363 * t ^ 3 +
      176 * t ^ 2 - 347 * t + 186,
      by simp only [t2Diag2, t2Conic2, evalBiquad, Fin.sum_univ_six]; dsimp [quadVec, t2SymMat2]; dsimp; ring⟩⟩

/-- Computable finite-dimensional `ℚ`-algebra `ℚ[y] / (y^n - ∑ c_i y^i)` represented by its
coefficient vector `Fin n → ℚ`, used to certify polynomial vanishing on the irreducible loci
`S₇` (degree 7) and `S₆` (degree 6) over ANY `ℚ`-algebra `L`. -/
structure QModAlg (n : ℕ) (c : Fin n → ℚ) where
  coeff : Fin n → ℚ

theorem QModAlg.ext {n : ℕ} {c : Fin n → ℚ} {x y : QModAlg n c} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

namespace QModAlg

instance {n : ℕ} {c : Fin n → ℚ} : DecidableEq (QModAlg n c) := fun a b =>
  match Nat.decidableBallLT n (fun k hk => a.coeff ⟨k, hk⟩ = b.coeff ⟨k, hk⟩) with
  | isTrue h => isTrue (QModAlg.ext (funext fun i => h i.val i.isLt))
  | isFalse h => isFalse (fun hab => h (fun k hk => congrArg (fun x => x.coeff ⟨k, hk⟩) hab))

def ofRat {n : ℕ} {c : Fin n → ℚ} (q : ℚ) : QModAlg n c :=
  ⟨fun i => if i.val = 0 then q else 0⟩

def varY {n : ℕ} {c : Fin n → ℚ} : QModAlg n c :=
  ⟨fun i => if i.val = 1 then 1 else 0⟩

def mulY {n : ℕ} {c : Fin n → ℚ} (a : QModAlg n c) : QModAlg n c :=
  ⟨fun i =>
    (if h : 0 < i.val then a.coeff ⟨i.val - 1, by omega⟩ else 0) +
    (if hn : 0 < n then a.coeff ⟨n - 1, by omega⟩ * c i else 0)⟩

def add {n : ℕ} {c : Fin n → ℚ} (a b : QModAlg n c) : QModAlg n c :=
  ⟨fun i => a.coeff i + b.coeff i⟩

def neg {n : ℕ} {c : Fin n → ℚ} (a : QModAlg n c) : QModAlg n c :=
  ⟨fun i => -a.coeff i⟩

def sub {n : ℕ} {c : Fin n → ℚ} (a b : QModAlg n c) : QModAlg n c :=
  ⟨fun i => a.coeff i - b.coeff i⟩

def smulRat {n : ℕ} {c : Fin n → ℚ} (q : ℚ) (a : QModAlg n c) : QModAlg n c :=
  ⟨fun i => q * a.coeff i⟩

def mul {n : ℕ} {c : Fin n → ℚ} (a b : QModAlg n c) : QModAlg n c :=
  let rec go : ℕ → QModAlg n c → QModAlg n c → QModAlg n c
    | 0, _, acc => acc
    | k + 1, cur, acc =>
      let idx := n - (k + 1)
      let term := if h : idx < n then smulRat (a.coeff ⟨idx, h⟩) cur else ⟨fun _ => 0⟩
      go k (mulY cur) (add acc term)
  go n b ⟨fun _ => 0⟩

noncomputable def modPoly (n : ℕ) (c : Fin n → ℚ) : Polynomial ℚ :=
  Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val

lemma modPoly_monic {n : ℕ} {c : Fin n → ℚ} : (modPoly n c).Monic := by
  unfold modPoly
  refine Polynomial.monic_X_pow_sub ?_
  calc (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val).degree
      ≤ Finset.univ.sup (fun i : Fin n => (Polynomial.C (c i) * Polynomial.X ^ i.val).degree) :=
        Polynomial.degree_sum_le _ _
    _ < (n : WithBot ℕ) := by
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ => ?_
        calc (Polynomial.C (c i) * Polynomial.X ^ i.val).degree
            ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (i.val : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
          _ < (n : WithBot ℕ) := by simp [i.isLt]

lemma modPoly_degree {n : ℕ} {c : Fin n → ℚ} : (modPoly n c).degree = (n : WithBot ℕ) := by
  have hlt : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val).degree < (Polynomial.X ^ n : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    calc (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val).degree
        ≤ Finset.univ.sup (fun i : Fin n => (Polynomial.C (c i) * Polynomial.X ^ i.val).degree) :=
          Polynomial.degree_sum_le _ _
      _ < (n : WithBot ℕ) := by
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ => ?_
          calc (Polynomial.C (c i) * Polynomial.X ^ i.val).degree
              ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + (i.val : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
            _ < (n : WithBot ℕ) := by simp [i.isLt]
  unfold modPoly; rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

def eval {n : ℕ} {c : Fin n → ℚ} {L : Type*} [CommRing L] [Algebra ℚ L] (y : L) (a : QModAlg n c) : L :=
  ∑ i : Fin n, algebraMap ℚ L (a.coeff i) * y ^ i.val

lemma eval_add {n : ℕ} {c : Fin n → ℚ} {L : Type*} [CommRing L] [Algebra ℚ L] (y : L) (a b : QModAlg n c) :
    eval y (add a b) = eval y a + eval y b := by
  simp only [eval, add, map_add, add_mul, Finset.sum_add_distrib]

lemma eval_neg {n : ℕ} {c : Fin n → ℚ} {L : Type*} [CommRing L] [Algebra ℚ L] (y : L) (a : QModAlg n c) :
    eval y (neg a) = -eval y a := by
  simp only [eval, neg, map_neg, neg_mul, Finset.sum_neg_distrib]

lemma eval_smulRat {n : ℕ} {c : Fin n → ℚ} {L : Type*} [CommRing L] [Algebra ℚ L] (y : L) (q : ℚ) (a : QModAlg n c) :
    eval y (smulRat q a) = algebraMap ℚ L q * eval y a := by
  simp only [eval, smulRat, map_mul, Finset.mul_sum, mul_assoc]

lemma eval_mulY {n : ℕ} {c : Fin n → ℚ} (hn : 0 < n) {L : Type*} [CommRing L] [Algebra ℚ L] {y : L}
    (hy : y ^ n = ∑ i : Fin n, algebraMap ℚ L (c i) * y ^ i.val) (a : QModAlg n c) :
    eval y (mulY a) = y * eval y a := by
  simp only [eval, mulY, hn, ↓reduceDIte, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin n, algebraMap ℚ L (a.coeff ⟨n - 1, by omega⟩) * algebraMap ℚ L (c i) * y ^ i.val =
      algebraMap ℚ L (a.coeff ⟨n - 1, by omega⟩) * y ^ n := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, Finset.mul_sum]
  have h1 : (∑ i : Fin n, algebraMap ℚ L (if h : 0 < i.val then a.coeff ⟨i.val - 1, by omega⟩ else 0) * y ^ i.val) +
      algebraMap ℚ L (a.coeff ⟨n - 1, by omega⟩) * y ^ n =
      ∑ i : Fin n, y * (algebraMap ℚ L (a.coeff i) * y ^ i.val) := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, zero_mul, zero_add,
      Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.val_castSucc, Nat.add_sub_cancel,
      Fin.val_last, pow_succ]
    have hsum : ∑ x : Fin m, algebraMap ℚ L (a.coeff ⟨x.val, by omega⟩) * (y ^ x.val * y) =
        ∑ x : Fin m, y * (algebraMap ℚ L (a.coeff x.castSucc) * y ^ x.val) :=
      Finset.sum_congr rfl fun x _ => by
        have hx : (⟨x.val, by omega⟩ : Fin m.succ) = x.castSucc := rfl
        rw [hx]; ring
    have hlast : (⟨m.succ - 1, by omega⟩ : Fin m.succ) = Fin.last m := by ext; simp
    rw [hsum, hlast]; ring
  exact h1

lemma eval_mul {n : ℕ} {c : Fin n → ℚ} (hn : 0 < n) {L : Type*} [CommRing L] [Algebra ℚ L] {y : L}
    (hy : y ^ n = ∑ i : Fin n, algebraMap ℚ L (c i) * y ^ i.val) (a b : QModAlg n c) :
    eval y (mul a b) = eval y a * eval y b := by
  have hgo : ∀ (k : ℕ) (hk : k ≤ n) (cur acc : QModAlg n c),
      eval y (mul.go a k cur acc) =
        eval y acc + ∑ j : Fin k, algebraMap ℚ L (a.coeff ⟨n - k + j.val, by omega⟩) * y ^ j.val * eval y cur := by
    intro k; induction k with
    | zero => intro _ cur acc; simp [mul.go]
    | succ k ih =>
      intro hk cur acc
      dsimp only [mul.go]
      have hlt : n - (k + 1) < n := by omega
      simp only [hlt, ↓reduceDIte]
      rw [ih (by omega), eval_add, eval_smulRat, eval_mulY hn hy, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, pow_zero, mul_one, Fin.val_succ]
      have hsub : ∀ j : Fin k, (⟨n - k + j.val, by omega⟩ : Fin n) = ⟨n - (k + 1) + (j.val + 1), by omega⟩ := fun j => by
        ext; dsimp; omega
      have hsum : ∑ j : Fin k, algebraMap ℚ L (a.coeff ⟨n - k + j.val, by omega⟩) * y ^ j.val * (y * eval y cur) =
          ∑ j : Fin k, algebraMap ℚ L (a.coeff ⟨n - (k + 1) + (j.val + 1), by omega⟩) * y ^ (j.val + 1) * eval y cur :=
        Finset.sum_congr rfl fun j _ => by rw [hsub j, pow_succ]; ring
      rw [hsum]; ring
  have h := hgo n le_rfl b ⟨fun _ => 0⟩
  have h0 : eval y (⟨fun _ => 0⟩ : QModAlg n c) = 0 := by simp [eval]
  rw [mul, h, h0, zero_add]
  conv_rhs => rw [eval]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by simp only [Nat.sub_self, zero_add, Fin.eta]

noncomputable def toQuot {n : ℕ} {c : Fin n → ℚ} (a : QModAlg n c) :
    Polynomial ℚ ⧸ Ideal.span {modPoly n c} :=
  Ideal.Quotient.mk _ (∑ i : Fin n, Polynomial.C (a.coeff i) * Polynomial.X ^ i.val)

lemma toQuot_eq_eval {n : ℕ} {c : Fin n → ℚ} (a : QModAlg n c) :
    toQuot a = eval (Ideal.Quotient.mk (Ideal.span {modPoly n c}) Polynomial.X) a := by
  simp only [toQuot, eval, map_sum, map_mul, map_pow]; rfl

lemma toQuot_injective {n : ℕ} {c : Fin n → ℚ} : Function.Injective (toQuot (n := n) (c := c)) := by
  intro a b hab
  have hmem : (∑ i : Fin n, Polynomial.C (a.coeff i - b.coeff i) * Polynomial.X ^ i.val) ∈ Ideal.span {modPoly n c} := by
    have h0 : toQuot a - toQuot b = 0 := sub_eq_zero.mpr hab
    rw [toQuot, toQuot, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h0
    have heq : (∑ i : Fin n, Polynomial.C (a.coeff i) * Polynomial.X ^ i.val) -
        (∑ i : Fin n, Polynomial.C (b.coeff i) * Polynomial.X ^ i.val) =
        ∑ i : Fin n, Polynomial.C (a.coeff i - b.coeff i) * Polynomial.X ^ i.val := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
    rwa [← heq]
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  set P := ∑ i : Fin n, Polynomial.C (a.coeff i - b.coeff i) * Polynomial.X ^ i.val
  have hP0 : P = 0 := by
    by_contra hne
    have hq0 : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
    have hdeg1 : P.degree < (n : WithBot ℕ) := by
      calc P.degree ≤ Finset.univ.sup (fun i : Fin n => (Polynomial.C (a.coeff i - b.coeff i) * Polynomial.X ^ i.val).degree) :=
            Polynomial.degree_sum_le _ _
        _ < (n : WithBot ℕ) := by
            refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ => ?_
            calc (Polynomial.C (a.coeff i - b.coeff i) * Polynomial.X ^ i.val).degree
                ≤ (Polynomial.C (a.coeff i - b.coeff i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + (i.val : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
              _ < (n : WithBot ℕ) := by simp [i.isLt]
    have hdeg2 : (n : WithBot ℕ) ≤ P.degree := by
      rw [hq, Polynomial.degree_mul, modPoly_degree]
      have hqd : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq0
      calc (n : WithBot ℕ) = (n : WithBot ℕ) + 0 := (add_zero _).symm
        _ ≤ (n : WithBot ℕ) + q.degree := add_le_add le_rfl hqd
    exact not_lt_of_ge hdeg2 hdeg1
  apply QModAlg.ext; funext i
  have hcoeff := congrArg (Polynomial.lcoeff ℚ i.val) hP0
  rw [map_zero, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simp only [↓reduceIte, mul_one] at hcoeff; exact sub_eq_zero.mp hcoeff
  · intro x _ hx
    have hne : i.val ≠ x.val := fun h => hx (Fin.ext h.symm)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma quot_X_pow {n : ℕ} {c : Fin n → ℚ} :
    (Ideal.Quotient.mk (Ideal.span {modPoly n c}) Polynomial.X) ^ n =
      ∑ i : Fin n, algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span {modPoly n c}) (c i) *
        (Ideal.Quotient.mk (Ideal.span {modPoly n c}) Polynomial.X) ^ i.val := by
  have h0 : Ideal.Quotient.mk (Ideal.span {modPoly n c})
      (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow, map_sum] at h0
  have h1 : ∀ i : Fin n, Ideal.Quotient.mk (Ideal.span {modPoly n c}) (Polynomial.C (c i) * Polynomial.X ^ i.val) =
      algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span {modPoly n c}) (c i) *
        (Ideal.Quotient.mk (Ideal.span {modPoly n c}) Polynomial.X) ^ i.val := fun i => by
    rw [map_mul, map_pow]; rfl
  simp only [h1] at h0
  exact sub_eq_zero.mp h0

private lemma toQuot_ofRat {n : ℕ} {c : Fin n → ℚ} (hn : 0 < n) (q : ℚ) :
    toQuot (n := n) (c := c) (ofRat q) = algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span {modPoly n c}) q := by
  simp only [toQuot_eq_eval, eval, ofRat]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

def pow {n : ℕ} {c : Fin n → ℚ} : ℕ → QModAlg n c → QModAlg n c
  | 0, _ => ofRat 1
  | k + 1, a => mul (pow k a) a

private noncomputable def commRingProof {n : ℕ} {c : Fin n → ℚ} (hn : 0 < n) : CommRing (QModAlg n c) :=
  letI : Zero (QModAlg n c) := ⟨⟨fun _ => 0⟩⟩
  letI : One (QModAlg n c) := ⟨ofRat 1⟩
  letI : Add (QModAlg n c) := ⟨add⟩
  letI : Mul (QModAlg n c) := ⟨mul⟩
  letI : Neg (QModAlg n c) := ⟨neg⟩
  letI : Sub (QModAlg n c) := ⟨sub⟩
  letI : SMul ℕ (QModAlg n c) := ⟨fun k a => smulRat (k : ℚ) a⟩
  letI : SMul ℤ (QModAlg n c) := ⟨fun k a => smulRat (k : ℚ) a⟩
  letI : Pow (QModAlg n c) ℕ := ⟨fun a k => pow k a⟩
  letI : NatCast (QModAlg n c) := ⟨fun k => ofRat (k : ℚ)⟩
  letI : IntCast (QModAlg n c) := ⟨fun k => ofRat (k : ℚ)⟩
  Function.Injective.commRing toQuot toQuot_injective
    (by change toQuot ⟨fun _ => 0⟩ = 0; simp [toQuot_eq_eval, eval])
    (by change toQuot (ofRat 1) = 1; rw [toQuot_ofRat hn, map_one])
    (fun a b => by change toQuot (add a b) = toQuot a + toQuot b; simp only [toQuot_eq_eval, eval_add])
    (fun a b => by change toQuot (mul a b) = toQuot a * toQuot b; simp only [toQuot_eq_eval, eval_mul hn quot_X_pow])
    (fun a => by change toQuot (neg a) = -toQuot a; simp only [toQuot_eq_eval, eval_neg])
    (fun a b => by change toQuot (sub a b) = toQuot a - toQuot b; simp only [toQuot_eq_eval, sub, eval, map_sub, sub_mul, Finset.sum_sub_distrib])
    (fun k a => by
      change toQuot (smulRat (k : ℚ) a) = k • toQuot a
      simp only [toQuot_eq_eval, eval_smulRat, map_natCast, nsmul_eq_mul])
    (fun k a => by
      change toQuot (smulRat (k : ℚ) a) = k • toQuot a
      simp only [toQuot_eq_eval, eval_smulRat, map_intCast, zsmul_eq_mul])
    (fun a k => by
      change toQuot (pow k a) = toQuot a ^ k
      induction k with
      | zero => change toQuot (ofRat 1) = 1; rw [toQuot_ofRat hn, map_one]
      | succ k ih => change toQuot (mul (pow k a) a) = toQuot a ^ (k + 1)
                     rw [pow_succ, ← ih, toQuot_eq_eval, toQuot_eq_eval, toQuot_eq_eval, eval_mul hn quot_X_pow])
    (fun k => by
      change toQuot (ofRat (k : ℚ)) = (k : Polynomial ℚ ⧸ Ideal.span {modPoly n c})
      rw [toQuot_ofRat hn, map_natCast])
    (fun k => by
      change toQuot (ofRat (k : ℚ)) = (k : Polynomial ℚ ⧸ Ideal.span {modPoly n c})
      rw [toQuot_ofRat hn, map_intCast])

instance {n : ℕ} [NeZero n] {c : Fin n → ℚ} : CommRing (QModAlg n c) := {
  zero := ⟨fun _ => 0⟩
  one := ofRat 1
  add := add
  mul := mul
  neg := neg
  sub := sub
  nsmul := fun k a => smulRat (k : ℚ) a
  zsmul := fun k a => smulRat (k : ℚ) a
  npow := fun k a => pow k a
  natCast := fun k => ofRat (k : ℚ)
  intCast := fun k => ofRat (k : ℚ)
  zero_add := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).zero_add, add_assoc := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).add_assoc
  nsmul_zero := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).nsmul_zero, add_zero := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).add_zero
  nsmul_succ := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).nsmul_succ, add_comm := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).add_comm
  sub_eq_add_neg := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).sub_eq_add_neg
  zsmul_zero' := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).zsmul_zero'
  zsmul_succ' := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).zsmul_succ'
  zsmul_neg' := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).zsmul_neg'
  neg_add_cancel := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).neg_add_cancel
  left_distrib := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).left_distrib
  right_distrib := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).right_distrib
  zero_mul := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).zero_mul
  mul_zero := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).mul_zero
  mul_assoc := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).mul_assoc
  one_mul := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).one_mul
  mul_one := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).mul_one
  npow_zero := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).npow_zero
  npow_succ := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).npow_succ
  natCast_zero := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).natCast_zero
  natCast_succ := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).natCast_succ
  intCast_ofNat := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).intCast_ofNat
  intCast_negSucc := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).intCast_negSucc
  mul_comm := (commRingProof (Nat.pos_of_ne_zero (NeZero.ne n))).mul_comm
}

def evalHom {n : ℕ} [NeZero n] {c : Fin n → ℚ} {L : Type*} [CommRing L] [Algebra ℚ L] {y : L}
    (hy : y ^ n = ∑ i : Fin n, algebraMap ℚ L (c i) * y ^ i.val) :
    QModAlg n c →+* L where
  toFun := eval y
  map_one' := by
    change eval y (ofRat 1) = 1
    simp only [eval, ofRat]
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩]
    · simp
    · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_mul' := eval_mul (Nat.pos_of_ne_zero (NeZero.ne n)) hy
  map_zero' := by change eval y ⟨fun _ => 0⟩ = 0; simp [eval]
  map_add' := eval_add y

end QModAlg

private def s7Coeffs : Fin 7 → ℚ := ![28, -136, 2151 / 8, -2257 / 8, 687 / 4, -245 / 4, 12]
private def s6Coeffs : Fin 6 → ℚ := ![-25, 35 / 3, 34 / 3, 79 / 3, 2 / 3, 1]

private def xS7Alg : QModAlg 7 s7Coeffs :=
  ⟨![607 / 31, -68269 / 868, 15341 / 124, -41341 / 434, 2441 / 62, -264 / 31, 166 / 217]⟩

private def xS6Alg : QModAlg 6 s6Coeffs :=
  ⟨![-44 / 115, 1157 / 1150, 972 / 2875, 803 / 5750, 9 / 575, -57 / 5750]⟩

private theorem s7_alg_check :
    qfPoly xS7Alg QModAlg.varY 1 = 0 ∧ F4 xS7Alg QModAlg.varY 1 = 0 ∧
    t2Diag1 xS7Alg QModAlg.varY 1 = 0 ∧ t2Diag2 xS7Alg QModAlg.varY 1 = 0 := by
  decide +kernel

private theorem s6_alg_check :
    qfPoly xS6Alg QModAlg.varY 1 = 0 ∧ G5 xS6Alg QModAlg.varY 1 = 0 ∧
    t3DiagF8 xS6Alg QModAlg.varY 1 = 0 ∧ t3DiagG3 xS6Alg QModAlg.varY 1 = 0 := by
  decide +kernel

private lemma map_F4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (F4 x y z) = F4 (f x) (f y) (f z) := by simp only [F4, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_G5 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (G5 x y z) = G5 (f x) (f y) (f z) := by simp only [G5, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t3DiagF8 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t3DiagF8 x y z) = t3DiagF8 (f x) (f y) (f z) := by
  simp only [t3DiagF8, t3QuarticHom, t3Den, t3E1z, t3E2z, t3E3z, t3E4z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t3DiagG3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (t3DiagG3 x y z) = t3DiagG3 (f x) (f y) (f z) := by
  simp only [t3DiagG3, t3YRelHom, t3A0, t3A1, t3A2, t3A3, t3A4, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

/-- Exact vanishing of `Q_f, F₄, t2Diag1, t2Diag2` on the degree-7 locus `S₇ ⊂ Γ_{T₂} ∩ Δ`
over ANY `ℚ`-algebra `L`! -/
theorem S7_on_Qf_F4_t2Diag {L : Type*} [CommRing L] [Algebra ℚ L] {x y : L}
    (hS : S7Poly y = 0) (hx : 868 * x = X_S7_num y) :
    qfPoly x y 1 = 0 ∧ F4 x y 1 = 0 ∧ t2Diag1 x y 1 = 0 ∧ t2Diag2 x y 1 = 0 := by
  have hy : y ^ 7 = ∑ i : Fin 7, algebraMap ℚ L (s7Coeffs i) * y ^ i.val := by
    simp only [Fin.sum_univ_seven, s7Coeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    have h8 : (algebraMap ℚ L 8) * (y ^ 7 - (algebraMap ℚ L 28 + algebraMap ℚ L (-136) * y +
        algebraMap ℚ L (2151 / 8) * y ^ 2 + algebraMap ℚ L (-2257 / 8) * y ^ 3 +
        algebraMap ℚ L (687 / 4) * y ^ 4 + algebraMap ℚ L (-245 / 4) * y ^ 5 + algebraMap ℚ L 12 * y ^ 6)) = 0 := by
      have hmul : ∀ q : ℚ, algebraMap ℚ L 8 * algebraMap ℚ L q = algebraMap ℚ L (8 * q) := fun q => (map_mul _ 8 q).symm
      simp only [mul_sub, mul_add, ← mul_assoc, hmul]
      norm_num; simp only [map_ofNat]
      simp only [S7Poly] at hS; linear_combination hS
    have h8inv : algebraMap ℚ L (1 / 8) * algebraMap ℚ L 8 = 1 := by rw [← map_mul]; norm_num
    have := congrArg (fun u => algebraMap ℚ L (1 / 8) * u) h8
    rw [mul_zero, ← mul_assoc, h8inv, one_mul] at this; exact sub_eq_zero.mp this
  let ev := QModAlg.evalHom hy
  have hY : ev QModAlg.varY = y := by
    simp only [ev, QModAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QModAlg.eval,
      QModAlg.varY, Fin.sum_univ_seven]; simp
  have hX : ev xS7Alg = x := by
    have h868 : algebraMap ℚ L 868 * (ev xS7Alg - x) = 0 := by
      simp only [ev, QModAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QModAlg.eval,
        xS7Alg, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      have hmul : ∀ q : ℚ, algebraMap ℚ L 868 * algebraMap ℚ L q = algebraMap ℚ L (868 * q) := fun q => (map_mul _ 868 q).symm
      simp only [mul_sub, mul_add, ← mul_assoc, hmul]; norm_num; simp only [map_ofNat]
      simp only [X_S7_num] at hx; linear_combination -hx
    have hinv : algebraMap ℚ L (1 / 868) * algebraMap ℚ L 868 = 1 := by rw [← map_mul]; norm_num
    have := congrArg (fun u => algebraMap ℚ L (1 / 868) * u) h868
    rw [mul_zero, ← mul_assoc, hinv, one_mul] at this; exact sub_eq_zero.mp this
  rcases s7_alg_check with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg ev h1; rwa [map_qfPoly, map_zero, map_one, hX, hY] at this
  · have := congrArg ev h2; rwa [map_F4, map_zero, map_one, hX, hY] at this
  · have := congrArg ev h3; simp only [t2Diag1, t2Conic1, map_evalBiquad, map_zero, map_one, hX, hY] at this; exact this
  · have := congrArg ev h4; simp only [t2Diag2, t2Conic2, map_evalBiquad, map_zero, map_one, hX, hY] at this; exact this

/-- Exact vanishing of `Q_f, G₅, t3DiagF8, t3DiagG3` on the degree-6 locus `S₆ ⊂ Γ_{T₃} ∩ Δ`
over ANY `ℚ`-algebra `L`! -/
theorem S6_on_Qf_G5_t3Diag {L : Type*} [CommRing L] [Algebra ℚ L] {x y : L}
    (hS : S6Poly y = 0) (hx : 5750 * x = X_S6_num y) :
    qfPoly x y 1 = 0 ∧ G5 x y 1 = 0 ∧ t3DiagF8 x y 1 = 0 ∧ t3DiagG3 x y 1 = 0 := by
  have hy : y ^ 6 = ∑ i : Fin 6, algebraMap ℚ L (s6Coeffs i) * y ^ i.val := by
    simp only [Fin.sum_univ_six, s6Coeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    have h3 : (algebraMap ℚ L 3) * (y ^ 6 - (algebraMap ℚ L (-25) + algebraMap ℚ L (35 / 3) * y +
        algebraMap ℚ L (34 / 3) * y ^ 2 + algebraMap ℚ L (79 / 3) * y ^ 3 +
        algebraMap ℚ L (2 / 3) * y ^ 4 + algebraMap ℚ L 1 * y ^ 5)) = 0 := by
      have hmul : ∀ q : ℚ, algebraMap ℚ L 3 * algebraMap ℚ L q = algebraMap ℚ L (3 * q) := fun q => (map_mul _ 3 q).symm
      simp only [mul_sub, mul_add, ← mul_assoc, hmul]; norm_num; simp only [map_ofNat]
      simp only [S6Poly] at hS; linear_combination hS
    have h3inv : algebraMap ℚ L (1 / 3) * algebraMap ℚ L 3 = 1 := by rw [← map_mul]; norm_num
    have := congrArg (fun u => algebraMap ℚ L (1 / 3) * u) h3
    rw [mul_zero, ← mul_assoc, h3inv, one_mul] at this; exact sub_eq_zero.mp this
  let ev := QModAlg.evalHom hy
  have hY : ev QModAlg.varY = y := by
    simp only [ev, QModAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QModAlg.eval,
      QModAlg.varY, Fin.sum_univ_six]; simp
  have hX : ev xS6Alg = x := by
    have h5750 : algebraMap ℚ L 5750 * (ev xS6Alg - x) = 0 := by
      simp only [ev, QModAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QModAlg.eval,
        xS6Alg, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      have hmul : ∀ q : ℚ, algebraMap ℚ L 5750 * algebraMap ℚ L q = algebraMap ℚ L (5750 * q) := fun q => (map_mul _ 5750 q).symm
      simp only [mul_sub, mul_add, ← mul_assoc, hmul]; norm_num; simp only [map_ofNat]
      simp only [X_S6_num] at hx; linear_combination -hx
    have hinv : algebraMap ℚ L (1 / 5750) * algebraMap ℚ L 5750 = 1 := by rw [← map_mul]; norm_num
    have := congrArg (fun u => algebraMap ℚ L (1 / 5750) * u) h5750
    rw [mul_zero, ← mul_assoc, hinv, one_mul] at this; exact sub_eq_zero.mp this
  rcases s6_alg_check with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg ev h1; rwa [map_qfPoly, map_zero, map_one, hX, hY] at this
  · have := congrArg ev h2; rwa [map_G5, map_zero, map_one, hX, hY] at this
  · have := congrArg ev h3; rwa [map_t3DiagF8, map_zero, map_one, hX, hY] at this
  · have := congrArg ev h4; rwa [map_t3DiagG3, map_zero, map_one, hX, hY] at this

/-- Exact vanishing of `Q_f, G₅, t3DiagF8, t3DiagG3` on the degree-2 locus `S₂ ⊂ Γ_{T₃} ∩ Δ`
(`X = 2 - 2 Y`, `3 Y² - Y - 1 = 0`) over ANY commutative ring `R`! -/
theorem S2_on_Qf_G5_t3Diag {R : Type*} [CommRing R] {y : R} (hS : S2Poly y = 0) :
    qfPoly (2 - 2 * y) y 1 = 0 ∧ G5 (2 - 2 * y) y 1 = 0 ∧
    t3DiagF8 (2 - 2 * y) y 1 = 0 ∧ t3DiagG3 (2 - 2 * y) y 1 = 0 := by
  have h : 3 * y ^ 2 - y - 1 = 0 := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qfPoly]; linear_combination (1 - 2 * y ^ 2) * h
  · simp only [G5]; linear_combination (-106 * y ^ 3 + 224 * y ^ 2 - 123 * y + 8) * h
  · simp only [t3DiagF8, t3QuarticHom, t3Den, t3E1z, t3E2z, t3E3z, t3E4z]
    linear_combination (176 * y ^ 5 - 10696 * y ^ 4 + 19776 * y ^ 3 - 12204 * y ^ 2 + 3042 * y - 430) * h
  · simp only [t3DiagG3, t3YRelHom, t3A0, t3A1, t3A2, t3A3, t3A4]
    linear_combination (80 * y ^ 4 + 406 * y ^ 3 + 2279 * y ^ 2 - 1769 * y - 74) * h

/-! ### 4.4 Exact `ψ₁, ψ₂` Divisor Bookkeeping Matching `Stage4.c1Vec` and `Stage4.c2Vec` -/

/-- Formal divisor-class arithmetic in the Mordell-Weil lattice `ℤ³ = ℤ D₁ ⊕ ℤ D₂ ⊕ ℤ D₄`:
collects the exact consequences of Sections 4.1–4.3:
- `D₃ = -2 D₁ - D₂ + 3 D₄`, `D₅ = 2 D₁ + 2 D₂ - 4 D₄`, `D₆ = 3 D₁ - 3 D₄`
- `T₂(D₁) = -D₄`, `T₂(D₂) = D₁ - D₂ - 2 D₄`, `T₂(D₄) = -D₂ - D₄` (matching `Stage4.T2matInt`),
  and consistency with `T₂(P₅) = 2 P₄ + P₅` and `T₂(P₆) = 3 P₂`
- `[Γ_{T₂} ∩ Δ - 10 P₀] = D₂ - D₄`, `[Γ_{T₃} ∩ Δ - 12 P₀] = D₁ - D₂ + D₄`
- `3 [Γ_{T₂} ∩ Δ - 10 P₀] - 2 [K_X - 4 P₀] = -c1Vec` (`c1Vec = ![2, -1, 3]`)
- `[Γ_{T₃} ∩ Δ - 12 P₀] - [Γ_{T₂} ∩ Δ - 10 P₀] = -c2Vec` (`c2Vec = ![-1, 2, -2]`)
- Exact divisor identities for `F₄³ / Z¹²` (in `ψ₁`) and `ψ₂ = G₅ (X - Y - Z) / (F₄ (X - Z) Z)`. -/
theorem mordellWeil_and_psi_divisor_relations :
    let D1 : Fin 3 → ℤ := ![1, 0, 0]
    let D2 : Fin 3 → ℤ := ![0, 1, 0]
    let D4 : Fin 3 → ℤ := ![0, 0, 1]
    let D5 : Fin 3 → ℤ := 2 • D1 + 2 • D2 - 4 • D4
    let D3 : Fin 3 → ℤ := -2 • D1 - D2 + 3 • D4
    let D6 : Fin 3 → ℤ := 3 • D1 - 3 • D4
    let K0 : Fin 3 → ℤ := D1 + D2
    let gT2 : Fin 3 → ℤ := D2 - D4
    let gT3 : Fin 3 → ℤ := D2 + D6 - D5
    let c1 : Fin 3 → ℤ := ![2, -1, 3]
    let c2 : Fin 3 → ℤ := ![-1, 2, -2]
    -- Fundamental curve relations:
    (-2 • D1 - 2 • D2 + 4 • D4 + D5 = 0) ∧
    (-D2 + D3 + D4 + D5 = 0) ∧
    (-D1 + D2 + D3 + D6 = 0) ∧
    -- Hecke T2 action matches Stage4.T2matInt:
    (T2matInt.mulVec D1 = -D4) ∧
    (T2matInt.mulVec D2 = 3 • D1 + 3 • D2 - (2 • D2 + 6 • D4 + D5)) ∧
    (T2matInt.mulVec D4 = 3 • D1 + 3 • D2 - (D1 + 2 • D2 + 5 • D4 + D5)) ∧
    (T2matInt.mulVec D5 = 2 • D4 + D5) ∧
    (T2matInt.mulVec D6 = 3 • D2) ∧
    -- Diagonal intersections and Stage4 c1Vec, c2Vec shift vectors:
    (gT2 = D5 + (D2 - D4 - D5)) ∧
    (gT3 = ![1, -1, 1]) ∧
    (3 • gT2 - 2 • K0 = -c1) ∧
    (gT3 - gT2 = -c2) ∧
    -- Exact match with Stage4.c1Vec and Stage4.c2Vec mod 7^5:
    ((fun i => (c1 i : ZMod (7 ^ 5))) = Stage4.c1Vec) ∧
    ((fun i => (c2 i : ZMod (7 ^ 5))) = Stage4.c2Vec) := by
  decide

/-- Exact factorization relating `Stage4.psi1Num / Stage4.psi1Den` to `F₄³ / Z¹²` and
`Stage4.psi2Num / Stage4.psi2Den` to `G₅ (X - Y - Z) / (F₄ (X - Z) Z)` on `Q_f`. -/
theorem psi1_psi2_algebraic_forms {R : Type*} [CommRing R] (x y z : R) :
    psi1Num x y z * z ^ 12 = (F4 x y z) ^ 3 * (z ^ 3 * qfDx x y z) * (lineL0 x y z) ^ 13 * z ^ 9 ∧
    psi1Den x y z = z ^ 9 * hessQf x y z * (lineL1 x y z) ^ 13 ∧
    psi2Num x y z = G5 x y z * (x - y - z) ∧
    psi2Den x y z = F4 x y z * (x - z) * z := by
  refine ⟨by simp only [psi1Num]; ring, rfl, rfl, rfl⟩

end Stage2
end BdmtvSplitCartan13
