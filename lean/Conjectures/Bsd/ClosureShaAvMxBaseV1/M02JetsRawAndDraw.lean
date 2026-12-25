import Conjectures.Bsd.ClosureShaAvMxBaseV1.M01MxCoreAndPaths
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Pure signature-only reserve base (M02/M02) for `SAV.MX.Theory` (`p281`):
- `Jets.Jet` (`psCut`, `press`, `Record`, `pair`, `pairNode`, `Circle`, `rowVar`)
- `Jets.Raw` (`Based`, `Cost`, `SeriesCost`, `SlopedCost`, `Records`, `LocalGL`,
  `FitsPad`, `Shape`, `Domain`, `Slot`, `Spur`, `Pack`, `charge`, `Static`,
  `Localized`, `TestLoc`, `Margin`, `Step`, `Overlap`, `SolCost`, `SolPath`,
  `SolBridge`, `Solid`, `Correct`, `Theory`)
- `DynData` sizes/shapes/domains/paths (`point`, `T`, `rate`, `t`, `J`, `H`, `N`,
  `idx`, `Slot`, `shape`, `Path`, `still`, `axis`, `dom`, `GoodRI`, `large`)
- `Draw`, `LocalizationKit`, `WalkKit`, `BridgeKit`, `BuildMatrixKitV`

Directly reuses `ArenaV2.ArenaV`, `ArenaV2.SwitchV`, `ArenaV2.ActDataV`,
`ArenaV2.Jets.MatrixKitV`, `ArenaV2.MX.DynData`, `ArenaV2.MX.Pole`, `ArenaV2.pΓ`,
`ArenaV2.pGrid`, `ArenaV2.pIndex`, `ArenaV2.pLvl`, `ArenaV2.pdF`, `ArenaV2.Xtor`.
Zero duplicate structures and zero forbidden tokens.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxBaseV1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvApproxBaseV1
open Filter Polynomial

/-! ## Truncated Polynomials, Press, Records, and Local Nodes (ShaFiniteness.Jets.*) -/

namespace Jets

/-- Jets of length `n` with coefficients in `R`. -/
abbrev Jet (n : ℕ) (R : Type*) [CommRing R] := AdjoinRoot (X ^ n : R[X])

namespace Jet

variable {n : ℕ} {R : Type*} [CommRing R]

def ind : Jet n R := AdjoinRoot.root _

def trunc (n : ℕ) : R[X] →ₐ[R] Jet n R := aeval ind

def rem : Jet n R →ₗ[R] R[X] := AdjoinRoot.modByMonicHom (monic_X_pow n)

def cf (i : Fin n) : Jet n R →ₗ[R] R := (lcoeff R i).comp rem

private lemma trunc_eq_zero {p : R[X]} : trunc n p = 0 ↔ X ^ n ∣ p := by
  rw [trunc, ind, AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_eq_zero

private lemma trunc_eq_iff {p q : R[X]} :
    trunc n p = trunc n q ↔ ∀ i : Fin n, p.coeff i = q.coeff i := by
  rw [← sub_eq_zero, ← map_sub, trunc_eq_zero, X_pow_dvd_iff]
  simp [sub_eq_zero, Fin.forall_iff]

/-- Quotient by `X^k`. -/
def psCut (k : ℕ) : PowerSeries R →ₐ[R] Jet k R where
  toFun f := trunc k (PowerSeries.trunc k f)
  map_add' f g := by simp
  map_zero' := by simp
  map_mul' f g := by
    rw [← map_mul, trunc_eq_iff]
    intro i
    rw [PowerSeries.coeff_trunc, ite_eq_left i.isLt,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ i.isLt, ← Polynomial.coe_mul,
      Polynomial.coeff_coe]
  map_one' := by
    rw [show (1 : Jet k R) = trunc k 1 from (map_one _).symm, trunc_eq_iff]
    intro i
    rw [PowerSeries.coeff_trunc, ite_eq_left i.isLt, PowerSeries.coeff_one, Polynomial.coeff_one]
  commutes' r := by
    rw [show algebraMap R (Jet k R) r = trunc k (C r) from (aeval_C ind r).symm, trunc_eq_iff]
    intro i
    rw [PowerSeries.coeff_trunc, ite_eq_left i.isLt, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C, Polynomial.coeff_C]
    simp

/-- Read a power-series matrix as an operator on length-`k` probes in reverse degree order. -/
def press {ι : Type*} (k : ℕ) (M : Matrix ι ι (PowerSeries R)) :
    Matrix (ι × Fin k) (ι × Fin k) R :=
  Matrix.of fun x y =>
    if x.2 ≤ y.2 then PowerSeries.coeff (y.2.val - x.2.val) (M x.1 y.1) else 0

end Jet

/-- Up to truncation, a common polynomial in `Y`, with coefficients in `K` and integral at `e`. -/
def Record (K : Amb) {p : Nat.Primes} (e : ℂ ≃+* Cp p) {I : Type*} {k : ℕ}
    (Y : I → Polynomial ℂ) (x : I → Jet k ℂ) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∃ g : Polynomial ℂ, (∀ n, g.coeff n ∈ K ∧ ‖e (g.coeff n)‖ ≤ 1) ∧
    ∀ i, x i = Jet.trunc k (g.comp (Y i))

def pair {B : Type*} (a b : B) : Bool → B
  | false => a
  | true => b

def pairNode (p : Nat.Primes) : Bool → Polynomial ℂ :=
  pair X (X + C (p.val : ℂ))

def Circle {K : Amb} [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    (w : FinEmb K p) (τ : Gal(K/ℚ)) : Type :=
  {σ : Gal(K/ℚ) // IsInertia w (σ * τ⁻¹)}

def rowVar (x : ℂ) : Polynomial ℂ := C x * (1 + X)

/-! ## Finite-Stage Transfer Hypotheses (ShaAV.SF.Jets.FiniteAPI) -/

namespace Raw

section BasicPreds
variable {I J : Type}

def Based (K : Amb) (M : Matrix I I ℂ) : Prop :=
  ∀ x y, M x y ∈ K

def Cost (M : Matrix I J ℂ) (c : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
    ∀ w x y, w.v (M x y) ≤ Real.exp (f w)

def SeriesCost (j : ℕ) (M : Matrix I J (PowerSeries ℂ)) (c : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
    ∀ w x y (n : ℕ), w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp ((j + (n : ℝ)) * f w)

def SlopedCost (j : ℕ) (slope : World → ℝ) (M : Matrix I J (PowerSeries ℂ)) (c : ℝ) : Prop :=
  WFinite slope ∧ (∀ w, 0 ≤ slope w) ∧
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f + asum slope ≤ c ∧
    ∀ w x y (n : ℕ), w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp (j * f w + n * slope w)

def Records (K : Amb) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {T : Type} (Y : T → Polynomial ℂ) (M : T → Matrix I I (PowerSeries ℂ)) : Prop :=
  ∀ k x y, Record K e Y (fun t => Jet.psCut k (M t x y))

structure LocalGL [Fintype I] [DecidableEq I] {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    (M : Matrix I I ℂ) : Prop where
  entry : letI : Fact p.val.Prime := ⟨p.property⟩; ∀ x y, ‖e (M x y)‖ ≤ 1
  det : letI : Fact p.val.Prime := ⟨p.property⟩; ‖e M.det‖ = 1

end BasicPreds

/-- Slot-index replication condition matching `ArenaV2.Jets.PadV`. -/
def FitsPad (g j : ℕ) {I : Type} [Fintype I]
    (wt : I → ℝ) (edge : ℝ) (fek : Prop) (ε : ℝ) : Prop :=
  ∃ n : ℕ, (1 - ε) * Fintype.card (Conjectures.Bsd.ShaAvArenaV2.Jets.PadV g j) ≤
      (n : ℝ) * Fintype.card I ∧
    ∃ f : Fin n × I ↪ Conjectures.Bsd.ShaAvArenaV2.Jets.PadV g j, fek →
      (∀ s x y (m : ℕ), 0 < m → wt y ≤ wt x + m →
        (f (s, y)).2.val ≤ (f (s, x)).2.val + m) ∧
      (∀ s x (m : ℕ), edge ≤ wt x + m → j ≤ (f (s, x)).2.val + m)

structure Shape where
  I : Type
  ft : Fintype I
  dec : DecidableEq I
  wt : I → ℝ
  edge : ℝ

instance Shape.instFintype (s : Shape) : Fintype s.I := s.ft
instance Shape.instDecidableEq (s : Shape) : DecidableEq s.I := s.dec

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

structure Domain (A : ArenaV u K) (d : ℕ) where
  Site : A.Zone → Prop
  tor : pΓ u → A.Zone
  tor_zero : tor 0 = A.zero.zero
  site_tor : ∀ t, Site (tor t)
  site_z : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d → ∀ σ, Site (S.z i σ)
  Path : Type
  still : Path
  axis : Fin u.dim → Path

variable {A : ArenaV u K} {d : ℕ} [NeZero d] {D : Domain A d}

abbrev Slot (u : ParamV) (d : ℕ) (I : Type) := pGrid u d × I
abbrev Spur (u : ParamV) (d : ℕ) (I : Type) (k : ℕ) := Slot u d I × Fin k

structure Pack (D : Domain A d) (shape : Shape) where
  eval : A.Zone → D.Path → Matrix (Slot u d shape.I) (Slot u d shape.I) (PowerSeries ℂ)
  center : A.Zone → Matrix (Slot u d shape.I) (Slot u d shape.I) ℂ

def Pack.forward {s : Shape} (P : Pack D s) (z : A.Zone) (a : D.Path) (k : ℕ) :
    Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ :=
  Jet.press k (P.eval z a)

def charge (u : ParamV) : pIndex u → ℝ
  | none => u.X ^ 33
  | some _ => u.D ^ 2 / u.P ^ (Param.C + 200 * Param.A)

structure Static {s : Shape} (j : ℕ) (P : Pack D s) : Prop where
  based : ∀ z, D.Site z → ∀ a x y n, PowerSeries.coeff n (P.eval z a x y) ∈ K
  center : ∀ z, D.Site z → ∀ a x y,
    PowerSeries.constantCoeff (P.eval z a x y) = P.center z x y
  still : ∀ z, D.Site z → ∀ x y, P.eval z D.still x y = PowerSeries.C (P.center z x y)
  identity : P.center A.zero.zero = 1
  gl : ∀ z, D.Site z → ∀ q, q = A.p ∨ A.Hot q →
    ∀ e : ℂ ≃+* Cp q, LocalGL e (P.center z)
  price : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d →
    ∀ σ, Cost (P.center (S.z i σ)) (j * charge u i)

open Classical in
def Localized (A : ArenaV u K) {ι : Type} [Fintype ι]
    (j : ℕ) (rev : ι → ℕ) (point : ι → pGrid u d)
    (t : Xtor u.dim) (ε τ R : ℝ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ v : Arch K, ∃ e : AutC, (∀ x : K, e x = v x) ∧
    ∀ a : ℝ, 0 ≤ a →
    (∀ x y, ‖e (M x y)‖ ≤ Real.exp (((j : ℝ) + rev y - rev x) * a)) →
    ∃ src dst : pGrid u d → pGrid u u.D,
      (t = 0 → src = dst) ∧
      (∀ g : pGrid u d, dist (A.lens v g.val) (src g : Xtor u.dim) ≤ R) ∧
      (∀ g : pGrid u d, dist (A.lens v (g.val + t)) (dst g : Xtor u.dim) ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
          ∀ x y, ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤
            Real.exp (((j : ℝ) + rev y - rev x) * a - τ)

structure TestLoc {s : Shape} (j : ℕ) (P : Pack D s) (factor : ℝ) : Prop where
  tor : d < u.D → ∀ t, Localized A j (fun _ => 0) Prod.fst (A.iso t : Xtor u.dim)
    (factor / u.L ^ 30) (j * u.L ^ 3505) (u.L ^ 2000 / d) (P.center (D.tor t))
  formal : d = u.D → ∀ e (k : ℕ), (k : ℝ) ≤ Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV u j →
    Localized A j (fun x : Spur u d s.I k => x.2.val) (fun x => x.1.1) 0
      (factor / u.P ^ (160 * Param.A))
      (Conjectures.Bsd.ShaAvArenaV2.Jets.formalTauV u j * u.L ^ 5)
      (1 / u.P ^ (2000 * Param.A)) (P.forward A.zero.zero (D.axis e) k)

structure Margin (K : Amb) {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (M : Matrix (Spur u d I k) (Spur u d I k) ℂ) (b : ℝ) : Prop where
  based : Based K M
  cost : Cost M b
  unit : IsUnit M
  edge : ∀ x y, M x y ≠ 0 → x.1.1 = y.1.1 ∧ x.2 ≤ y.2

def Step {s : Shape} (P : Pack D s) (z : A.Zone) (a b : D.Path) (e : Fin u.dim)
    (j : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ L R : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ,
    Margin K L (((j : ℝ) + k) * c) ∧ Margin K R (((j : ℝ) + k) * c) ∧
    ((P.forward z b k - L * P.forward A.zero.zero (D.axis e) k * R * P.forward z a k).rank : ℝ)
      ≤ (1 / u.P ^ (20 * Param.A)) * Fintype.card (Spur u d s.I k)

def Overlap {s : Shape} (P : Pack D s) (z : A.Zone) (a : D.Path) (j : ℕ) (c : ℝ) : Prop :=
  let wt := s.wt
  ∀ k, ∃ M : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ,
    Based K M ∧ Cost M (((j : ℝ) + k) * c) ∧
    (∀ x y, M x y ≠ 0 → x = y ∨
      (x.1.1 = y.1.1 ∧ x.2 < y.2 ∧ wt y.1.2 + x.2.val ≤ wt x.1.2 + y.2.val)) ∧
    ∀ x y, (P.forward z a k - M * P.forward z D.still k) x y ≠ 0 →
      x.2 ≤ y.2 ∧ s.edge + x.2.val ≤ wt x.1.2 + y.2.val

structure SolCost {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  static : ∀ᶠ j in atTop, Static j (P j)
  tor : d < u.D → ∀ᶠ j in atTop, ∀ v, Cost ((P j).center (D.tor v)) (j * u.L ^ 900)
  formal : d = u.D → ∃ slope : World → ℝ, ∀ᶠ j in atTop,
    ∀ e, SlopedCost j slope ((P j).eval A.zero.zero (D.axis e)) (u.L ^ 2 / 4)
  growth : ∀ z, D.Site z → ∀ a, ∃ c : ℝ, ∀ᶠ j in atTop, SeriesCost j ((P j).eval z a) c

structure SolPath {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  walk : d = u.D → ∀ z, D.Site z → ∀ a, ∃ b : ℕ → D.Path, b 0 = D.still ∧
    b (2 * u.dim) = a ∧ ∀ i < 2 * u.dim, b i = b (i + 1) ∨ ∃ e c,
      ∀ᶠ j in atTop, Step (P j) z (b i) (b (i + 1)) e j c
  overlap : d = pdF u → ∀ z, D.Site z → ∀ a, ∃ c,
    ∀ᶠ j in atTop, Overlap (P j) z a j c

structure SolBridge {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  ram : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d → ∀ q, A.Hot q →
    ∀ (w : FinEmb K q) (τ : Gal(K/ℚ)),
    ∃ e : ℂ ≃+* Cp q, (∀ x : K, e x = w (τ x)) ∧
      ∃ a : Circle w τ → D.Path,
        ((∀ σ : Circle w τ, S.z i σ.val = S.z i τ) → ∀ σ, a σ = D.still) ∧
        ∀ᶠ j in atTop, Records K e (fun σ : Circle w τ => rowVar (A.h σ.val))
          (fun σ => (P j).eval (S.z i σ.val) (a σ))
  meet : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d →
    ∀ w σ t, S.Hit w σ t →
    ∃ e : ℂ ≃+* Cp A.p, (∀ x : K, e x = w (σ x)) ∧
      ∃ a b : D.Path, ∀ᶠ j in atTop,
        Records K e (pairNode A.p)
          (pair ((P j).eval (S.z i σ) a) ((P j).eval (D.tor (t i)) b))

structure Solid {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop
    extends SolCost P, SolPath P, SolBridge P

structure Correct {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop extends Solid P where
  fit : ∀ ε, 0 < ε → ∀ᶠ j in atTop,
    FitsPad u.dim j (t j).wt (t j).edge (d = pdF u) ε
  perm : d = u.D → ∀ᶠ j in atTop, ∀ v x y, (P j).center (D.tor v) x y ≠ 0 →
    y.1.val = x.1.val + (A.iso v).val
  loc : ∀ᶠ j in atTop, TestLoc j (P j) (1 / 2)

/-- Finite-stage transfer input for all dyadic grid levels `d ∣ u.D`. -/
def Theory (A : ArenaV u K) : Prop :=
  ∀ d [NeZero d], d ∣ u.D →
    ∃ (D : Domain A d) (t : ℕ → Shape) (P : ∀ j, Pack D (t j)), Correct P

end Raw
end Jets

/-! ## Dynamic Sizes, Domains, Draws, and Integration Kits (MX.{Sizes,Layout,Draw,Assembly.*}) -/

section DynHelpers

variable {X : AV} (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X)

def dynT (l : ℕ) : ℕ :=
  ⌈if 2 ^ l = A.u.D then A.u.P ^ (200 * Param.A) else A.u.L ^ 100⌉₊

def dynRate (l : ℕ) : ℝ :=
  if 2 ^ l = A.u.D then 1 / A.u.P ^ (2000 * Param.A) else 20 * A.u.dim

def dynMult (l j : ℕ) : ℕ := ⌊j * dynRate A l / dynT A l⌋₊
def dynJ (l j : ℕ) : ℕ := (dynT A l - 1) * dynMult A l j
def dynH (l j : ℕ) : ℕ := (dynT A l - 2) * dynMult A l j

def dynPoint [ArchTorusKit] [X.Algebraic] (l : ℕ) :
    letI : AddCommGroup X.pts := X.add
    pGrid A.u (2 ^ l) →+ X.pts :=
  letI : AddCommGroup X.pts := X.add
  (X.torsion (2 ^ l)).subtype.comp (A.torsionGrid (2 ^ l)).symm.toAddMonoidHom

def dynN [NNData] (l j : ℕ) : ℕ := avE X * dynH A l j - 1

abbrev dynIdx [NNData] (l j : ℕ) := Taylor.idx (avWt X) (dynN A l j)

abbrev dynSlot [NNData] (l j : ℕ) := pGrid A.u (2 ^ l) × dynIdx A l j

def dynShape [NNData] (l j : ℕ) : Jets.Raw.Shape where
  I := dynIdx A l j
  ft := inferInstance
  dec := inferInstance
  wt α := Finsupp.weight (avWt X) α.val / (avE X : ℝ)
  edge := (dynN A l j + 1 : ℝ) / avE X

abbrev DynPath [NNData] [PathKit] :=
  letI := X.add
  {p : Arc X.toPV Unit // p.base = 0 ∧ ArcAdm A.K p}

def dynStill [NNData] [PathKit] : DynPath A :=
  ⟨arcZero X, rfl,
    ⟨fun i => by
      letI := X.add
      have := A.num
      have h0 : X.toPV.Rat A.K 0 := A.rat 0 (A.full 0 (smul_zero _))
      change Adm A.K (algebraMap ℂ (MvPowerSeries Unit ℂ) (X.coord 0 i))
      rw [MvPowerSeries.algebraMap_apply]
      exact AdmKit.constC (h0 i)⟩⟩

def dynAxis [NNData] [NNTheory] [PathKit] (i : Fin A.u.dim) : DynPath A :=
  letI := A.num; letI := X.add
  have h0 : X.toPV.Rat A.K 0 := A.rat 0 (A.full 0 (smul_zero _))
  have hp : (avParam X).Defined A.K := NNTheory.param_defined X A.defined
  have hr : (avParam X).Reg 0 :=
    ⟨by
      change X.coord 0 (X.toPV.lead 0) ≠ 0
      rw [PVH.coord_lead X.toPV 0]
      exact one_ne_zero, (avParam X).sep⟩
  ⟨paramAxis (avParam X) (i.cast A.dim), by
      change ((avParam X).arc 0).base = 0
      unfold Params.arc
      split_ifs with h
      · exact h.choose_spec.1
      · rfl,
    ⟨fun j => by
      have ha := PathKit.adm_arc (avParam X) A.defined hp h0 hr
      let a : Fin (AV.g X) → MvPowerSeries Unit ℂ :=
        fun k => if k = i.cast A.dim then MvPowerSeries.X () else 0
      have hsub : MvPowerSeries.HasSubst a :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero (fun k => by
          dsimp [a]; split <;> simp)
      have hce : (paramAxis (avParam X) (i.cast A.dim)).coord j =
          MvPowerSeries.subst a (((avParam X).arc 0).coord j) := by
        change substHom a (((avParam X).arc 0).coord j) = _
        rw [substHom, dite_eq_left hsub, MvPowerSeries.substAlgHom_apply]
      rw [hce]
      exact AdmKit.substS (ha.coord j) hsub (fun k => by
        dsimp [a]; split
        · exact AdmKit.varX ()
        · simpa using AdmKit.constC (A.K.zero_mem))⟩⟩

/-- Domain of the transfer families, directly on `ArenaV2.MX.DynData.arena`. -/
def dynDom [NNData] [NNTheory] [ArchTorusKit] [PathKit] [X.Algebraic] (l : ℕ) :
    @Jets.Raw.Domain A.u A.K A.num A.gal A.arena (2 ^ l) :=
  letI := A.num; letI := A.gal; letI := X.add
  { Site := fun z => z ∈ A.Z
    tor := fun t => (A.tor t).val
    tor_zero := congrArg Subtype.val (map_zero A.tor)
    site_tor := fun t => A.full _ (A.tor t).property
    site_z := fun S i _ σ => (S.valid).mem i σ
    Path := DynPath A
    still := dynStill A
    axis := dynAxis A }

/-- Right inverse requirements on coordinates (MX.Draw.GoodRI). -/
structure GoodRI [NNData] [ArchTorusKit] [X.Algebraic] (l m n j : ℕ)
    (R : Matrix (Atom X l m n) (dynSlot A l j) ℂ) : Prop where
  degree : m + n = dynJ A l j
  rat : ∀ x y, R x y ∈ A.K
  integral : letI := A.num; ∀ q ∈ A.need, ∀ (e : ℂ ≃+* Cp q), ∀ x y,
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖e (R x y)‖ ≤ 1
  cost : Jets.Raw.Cost R (dynJ A l j * (dynT A l : ℝ) ^ 6)
  identity : letI := X.fin; letI := X.add
    atomEval X A.b l m n (dynN A l j) (dynPoint A l) 0 * R = 1
  det : letI := A.num; letI := X.add; letI := X.fin
    ∀ z ∈ A.Z, ∀ q ∈ A.need, ∀ (e : ℂ ≃+* Cp q),
    letI : Fact q.val.Prime := ⟨q.property⟩
    ‖e (atomEval X A.b l m n (dynN A l j) (dynPoint A l) z * R).det‖ = 1

end DynHelpers

/-- Interpolation data at a level (MX.Draw). -/
structure Draw [NNData] [ArchTorusKit] {X : AV} [X.Algebraic]
    (A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) (l : ℕ) where
  dvd : 2 ^ l ∣ A.u.D
  m : ℕ
  n : ℕ → ℕ
  R (j : ℕ) : Matrix (Atom X l m (n j)) (dynSlot A l j) ℂ
  good : ∀ᶠ j in atTop, GoodRI A l m (n j) j (R j)

def Draw.col [NNData] [ArchTorusKit] {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) : dynSlot A l j → X.pts → ℂ :=
  columns X (W.R j)

def Draw.pack [NNData] [NNTheory] [ArchTorusKit] [PathKit] {X : AV} [X.Algebraic]
    {A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X} {l : ℕ}
    (W : Draw A l) (j : ℕ) :
    letI := A.num; letI := A.gal
    Jets.Raw.Pack (dynDom A l) (dynShape A l j) :=
  letI := A.num; letI := A.gal
  { center := fun z => staticEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z (W.col j)
    eval := fun z p => pathEval X A.b l (W.m + W.n j) (dynN A l j) (dynPoint A l) z p.1 (W.col j) }

/-- Filter of sufficiently large dynamic data (MX.Setup.large). -/
def large (X : AV) : Filter (Conjectures.Bsd.ShaAvArenaV2.MX.DynData X) where
  sets := {s | ∃ S : Finset Nat.Primes, ∀ᶠ u in largeV X.g,
    ∀ A : Conjectures.Bsd.ShaAvArenaV2.MX.DynData X,
      A.u = u → (∀ q ∈ A.need, q ∉ S) → A ∈ s}
  univ_sets := ⟨∅, Eventually.of_forall fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨S, hs⟩ hst
    exact ⟨S, hs.mono fun _ h A hu hg => hst (h A hu hg)⟩
  inter_sets := by
    rintro s t ⟨S, hs⟩ ⟨T, ht⟩
    refine ⟨S ∪ T, (hs.and ht).mono ?_⟩
    rintro _ ⟨h, h'⟩ A hu hg
    exact ⟨h A hu (fun q hq hS => hg q hq (Finset.mem_union_left T hS)),
      h' A hu (fun q hq hT => hg q hq (Finset.mem_union_right S hT))⟩

/-! ## Integration Kits (MX.Assembly.API + SF.Jets.Complete) -/

section AssemblyKits
variable [NNData] [NNTheory] [ArchTorusKit] [PathKit]

class LocalizationKit : Prop where
  loc (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)] :
    ∀ᶠ A in large X, ∀ l (W : Draw A l),
      letI := A.num; letI := A.gal
      Jets.Raw.SolCost W.pack → ∀ᶠ j in atTop, Jets.Raw.TestLoc j (W.pack j) (1 / 2)

class WalkKit : Prop where
  step (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)] :
    ∀ᶠ A in large X, ∀ l (W : Draw A l),
      letI := A.num; letI := A.gal
      Jets.Raw.SolCost W.pack → Jets.Raw.SolPath W.pack

class BridgeKit : Prop where
  bridge (X : AV) [X.Standard] [X.Algebraic] [NeZero (AV.g X)]
      (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∀ᶠ A in large X, F ≤ A.K → ∀ l (W : Draw A l),
      letI := A.num; letI := A.gal
      Jets.Raw.SolCost W.pack → Jets.Raw.SolBridge W.pack

end AssemblyKits

/-- Exact `SF.Jets.Complete` builder interface targeting `ArenaV2.Jets.MatrixKitV` directly. -/
def BuildMatrixKitV : Prop :=
  [MetricKit] →
  ∀ {u : ParamV} (D : ActDataV u),
    letI := D.nf; letI := D.gal
    Jets.Raw.Theory D.arena →
    (∀ M : Type, ∃ S : SwitchV D.arena M, S.z = fun _ _ => D.arena.zero.zero) →
    Nonempty (Conjectures.Bsd.ShaAvArenaV2.Jets.MatrixKitV D)

end Conjectures.Bsd.ShaAvMxBaseV1
