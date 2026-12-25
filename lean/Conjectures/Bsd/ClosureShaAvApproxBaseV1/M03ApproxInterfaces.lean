import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M02InfAndParams

/-!
Pure signature-only reserve base (M03/M03) for `SAV.Approximation` (`p257`):
Verbatim exports of every interface class needed by the 4 sweet-spot public
sub-blocks (`S1_Pads`, `S2_GeomMark`, `S3_VolMajSpan`, `S4_SmallTrapAux`) and
`Glue_SeedProofAsm`:
- Base kits: `NNData`, `NNTheory`, `SmoothKit`, `DiscKit`
- Sections & jets: `geo`, `geoLM`, `sec`, `meter`, `fee`, `SmallSec`,
  `Mark.jet`, `Inner.binomial`
- S2_GeomMark: `CI.Theory`, `BertiniTheory`, `PacketKit`, `Inner.PatchKit`,
  `Mark.Lifting`, `Mark.Target`
- S3_VolMajSpan: `Volume.Theory`, `Inner.MajorityKit`, `IndexTheory`, `Span.API`
- S4_SmallTrapAux: `SeedSmall.Theory`, `Trap.Theory`, `Auxiliary.Theory`

Zero duplicate `PV`/`AV`/`AbVar`/`Action`/`Twist`/`World`/`Slack` structures.
Zero forbidden tokens and zero proxy adapters.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxBaseV1

open Conjectures.Bsd.ShaAvCoarseV1
open Filter Module Real MvPowerSeries

/-! ## Base kits: `NNData`, `NNTheory`, `SmoothKit`, `DiscKit` -/

structure NNConfig (X : SAV.AV) where
  e : ℕ
  e_pos : 0 < e
  param : Params X
  slack : ℕ

class NNData where
  data (X : SAV.AV) : NNConfig X

def avE [NNData] (X : SAV.AV) : ℕ := (NNData.data X).e

def avParam [NNData] (X : SAV.AV) : Params X := (NNData.data X).param

def avWt [NNData] (X : SAV.AV) (i : Fin (SAV.AV.g X)) : ℕ :=
  if i.val + 1 = SAV.AV.g X then 1 else avE X

def avJetSlack [NNData] (X : SAV.AV) : ℕ := (NNData.data X).slack

def JetSurj [NNData] (X : SAV.AV) (S : ℂ → Prop) : Prop :=
  letI := X.add
  ∀ (n : ℕ) (α : Fin (SAV.AV.g X) →₀ ℕ),
    ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous (n + avJetSlack X) ∧
      (∀ i, S (f.coeff i)) ∧
      ∀ β, Finsupp.weight (avWt X) β ≤ n * avE X →
        coeff β (MvPolynomial.aeval ((avParam X).arc 0).coord f) = if β = α then 1 else 0

def GoodJet [NNData] (X : SAV.AV) (p : Nat.Primes) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  letI := X.add
  ∀ v : Pad p, (∀ j β, ‖v (coeff β (((avParam X).arc 0).coord j))‖ ≤ 1) →
    ∀ F : Amb, X.Defined F → JetSurj X (fun z => z ∈ F ∧ ‖v z‖ ≤ 1)

class NNTheory [NNData] : Prop where
  hilbert_lower (X : SAV.AV) (n : ℕ) :
    avE X * (n + SAV.AV.g X).choose (SAV.AV.g X) ≤
      Module.finrank ℂ (X.toPV.forms (n + avJetSlack X))
  hilbert_upper (X : SAV.AV) (n : ℕ) :
    Module.finrank ℂ (X.toPV.forms n) ≤
      avE X * (n + avJetSlack X + SAV.AV.g X).choose (SAV.AV.g X)
  param_defined (X : SAV.AV) {F : Amb} : X.Defined F → (avParam X).Defined F
  jetSurj (X : SAV.AV) {F : Amb} : X.Defined F → JetSurj X (· ∈ F)
  eventually_goodJet (X : SAV.AV) [X.Algebraic] : ∀ᶠ p in cofinite, GoodJet X p
  detect {X : SAV.AV} (p : Params X) {x : X.pts} (hx : p.Reg x)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d)
    (h : MvPolynomial.aeval (p.arc x).coord f = 0) : X.toPV.ev f = 0

class SmoothKit : Prop where
  dim (X : SAV.AV) (x : X.pts) (i : X.ι) : X.coord x i ≠ 0 →
    Module.finrank ℂ (SAV.AV.tangent X.toPV x i) = SAV.AV.g X
  exists_arc {X : SAV.AV} (p : Params X) (x : X.pts) : p.Reg x → ∃ ξ, p.IsArc x ξ

class DiscKit : Prop where
  local_disc {X : SAV.AV} (p : Params X) (w : World) : ∃ r, p.Disc w r
  global_disc {X : SAV.AV} [X.Algebraic] {p : Params X} (hp : p.Defined alg)
    (w : World) : p.Disc w (p.discSlack.toFun w)⁻¹
  arc_gauss {X : SAV.AV} [X.Algebraic] {p : Params X} (hp : p.Defined alg)
    {x : X.pts} (hx : X.toPV.Rat alg x) (h : p.Reg x) :
    ∃ C : Slack, ∀ (w : World) j, WorldA.Gauss w (fun _ => (C.toFun w)⁻¹) ((p.arc x).coord j) (C.toFun w)

/-! ## Sections, fees, jets, and binomial targets (Seed.Sec, Mark.Jet, Inner.Factor) -/

def geo (X : SAV.AV) (n l : ℕ) (f : X.pts → ℂ) (x : X.pts) : ℂ :=
  X.normer n x ^ l * f x

def geoLM (X : SAV.AV) (n l : ℕ) : (X.pts → ℂ) →ₗ[ℂ] (X.pts → ℂ) :=
  LinearMap.mulLeft ℂ (fun x => X.normer n x ^ l)

def sec (X : SAV.AV) (n l : ℕ) : Submodule ℂ (X.pts → ℂ) :=
  (X.toPV.forms (n ^ 2 * l)).comap (geoLM X n l)

def meter (X : SAV.AV) (n l : ℕ) (w : World) (x : X.pts) : ℝ :=
  letI := X.add
  X.weight w (n • x) ^ l

def fee (X : SAV.AV) (n l : ℕ) (w : World) (f : X.pts → ℂ) (x : X.pts) : ℝ :=
  w.v (f x) * meter X n l w x

structure SmallSec (X : SAV.AV) (n l : ℕ) (act : AutC → X.pts → X.pts)
    (K : Amb) (B : ℝ) (f : X.pts → ℂ) : Prop where
  mem : f ∈ sec X n l
  cov : Covariant act K f
  bound : ∀ w x, fee X n l w f x ≤ exp (winf B w)

def markJet [NNData] (X : SAV.AV) (z : X.pts) (i : X.ι) (L : ℕ) (f : X.pts → ℂ) :
    MvPowerSeries (Fin (SAV.AV.g X)) ℂ :=
  letI := X.add
  ((avParam X).arc 0).eval (fun y => f (z + y) / X.coord (z + y) i ^ L)

def binomial {ι : Type*} (i : ι) (n : ℕ) (c : ℂ) : MvPowerSeries ι ℂ :=
  MvPowerSeries.X i ^ n - MvPowerSeries.C c

/-! ## S2_GeomMark interfaces -/

namespace CI

structure Interp (X : SAV.PV) (d : ℕ) {ι : Type*} (f : ι → X.pts → ℂ) (m : ℕ) : Prop where
  finite : (zeros f).Finite
  surj (a : zeros f → ℂ) : ∃ g ∈ X.forms m, ∀ x : zeros f, g x = a x
  kernel {g} : g ∈ X.forms m → (∀ x ∈ zeros f, g x = 0) →
    g ∈ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d), p = q * f i}

def Bound (X : SAV.PV) (r : ℕ) : Prop :=
  ∀ {d : ℕ} {ι : Type} {f : ι → X.pts → ℂ} {m : ℕ},
    0 < d → (∀ i, f i ∈ X.forms d) → Transverse X d f → r * d ≤ m →
    Interp X d f m

class Theory [NNData] : Prop where
  bound (X : SAV.PV) : ∃ r ≥ 2, Bound X r
  card (X : SAV.AV) {d : ℕ} {f : Fin (SAV.AV.g X) → X.pts → ℂ} :
    0 < d → (∀ i, f i ∈ X.toPV.forms d) → Transverse X.toPV d f →
    (zeros f).ncard = avE X * d ^ SAV.AV.g X

end CI

class BertiniTheory : Prop where
  bertini (X : SAV.AV) :
    ∃ C : ℕ, ∀ {d : ℕ} {T : Type} [Fintype T]
      (f : Fin (SAV.AV.g X) → X.pts → ℂ) (u : T → X.pts → ℂ),
      (∀ j, f j ∈ X.toPV.forms d) →
      (∀ i, u i ∈ X.toPV.forms d) →
      (∀ x, ∃ i, u i x ≠ 0) →
      ∀ (v : AbsoluteValue ℂ ℝ), (∀ a b, v (a + b) ≤ max (v a) (v b)) →
      ∀ (s : Finset ℂ), (∀ a ∈ s, v a ≤ 1) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b)) →
      (d + 2) ^ C < s.card →
        ∃ a : Fin (SAV.AV.g X) → T → ℂ, (∀ j i, a j i ∈ s) ∧
          ∀ b : Fin (SAV.AV.g X) → T → ℂ, (∀ j i, v (b j i - a j i) < 1) →
            Transverse X.toPV d (fun j => f j + ∑ i, b j i • u i)

namespace Packet

def Fits [NNData] (X : SAV.AV) (f : MvPolynomial X.ι ℂ) (z : X.pts) (i : X.ι)
    (R : ℕ) (y : MvPowerSeries (Fin (SAV.AV.g X)) ℂ) : Prop :=
  letI := X.add
  ∀ d : Fin (SAV.AV.g X) →₀ ℕ, d.weight (avWt X) ≤ R →
    coeff d (MvPolynomial.aeval ((Inf.add X (Inf.lift X.toPV z) ((avParam X).arc 0)).aff i) f) =
      coeff d y

end Packet

class PacketKit [NNData] : Prop where
  interpolate (X : SAV.AV) [X.Standard] [X.Algebraic]
      {q : Nat.Primes} (e : Pad q)
      (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) (hg : GoodJet X q)
      {M : Type} [Fintype M] (z : M → X.pts) (i : M → X.ι)
      (hi : ∀ a, X.toPV.Peak (.fin e) (z a) (i a))
      (sep : Pairwise fun a b => 1 ≤ X.toPV.chord (.fin e) (z a) (z b))
      {L : ℕ} (m : ℕ)
      (hL : m + avJetSlack X + 2 +
        (Fintype.card M - 1) * (m * avE X + 1) ≤ L)
      (y : M → MvPowerSeries (Fin (SAV.AV.g X)) ℂ)
      (hy : ∀ a d, (World.fin e).v (coeff d (y a)) ≤ 1) :
      ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous L ∧
        (∀ d, (World.fin e).v (f.coeff d) ≤ 1) ∧
        (∀ a, Packet.Fits X f (z a) (i a) (m * avE X) (y a))
  mix (X : SAV.AV) [X.Standard] [X.Algebraic]
      {q : Nat.Primes} (e : Pad q)
      (hs : X.slack.toFun (.fin e) = 1) (hd : (avParam X).Disc (.fin e) 1) (hg : GoodJet X q)
      {M : Type} [Fintype M] (z : M → X.pts) (i : M → X.ι)
      (hi : ∀ a, X.toPV.Peak (.fin e) (z a) (i a))
      (sep : Pairwise fun a b => 1 ≤ X.toPV.chord (.fin e) (z a) (z b))
      (t : X.pts) (j : X.ι) (hj : X.toPV.Peak (.fin e) t j)
      (sep_t : ∀ a, 1 ≤ X.toPV.chord (.fin e) (z a) t)
      {L : ℕ} (m : ℕ)
      (hL : m + avJetSlack X + 2 +
        (Fintype.card M - 1) * (m * avE X + 1) + (avE X + 1) ≤ L)
      (y : M → MvPowerSeries (Fin (SAV.AV.g X)) ℂ)
      (hy : ∀ a d, (World.fin e).v (coeff d (y a)) ≤ 1)
      (v : MvPowerSeries (Fin (SAV.AV.g X)) ℂ) (hv : ∀ d, (World.fin e).v (coeff d v) ≤ 1) :
      ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous L ∧
        (∀ d, (World.fin e).v (f.coeff d) ≤ 1) ∧
        (∀ a, Packet.Fits X f (z a) (i a) (m * avE X) (y a)) ∧ Packet.Fits X f t j (avE X) v

namespace Inner

structure Results [NNData] (X : SAV.AV) (w : World) (z : X.pts)
    (n : Fin (SAV.AV.g X) → ℕ) (ρ : Fin (SAV.AV.g X) → ℝ)
    (L : ℕ) (f : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop where
  count : {x ∈ zeros f | X.toPV.chord w x z < 1}.ncard = ∏ i, n i
  radius {x} : letI := X.add
    x ∈ zeros f → X.toPV.chord w x z < 1 →
      ∀ i, w.v ((avParam X).eval (x - z) i) = ρ i
  transverse {x} : x ∈ zeros f → X.toPV.chord w x z < 1 →
    TransverseAt X.toPV x L f
  separated {x y} : letI := X.add
    x ∈ zeros f → X.toPV.chord w x z < 1 →
    y ∈ zeros f → X.toPV.chord w y z < 1 →
    (∀ i, w.v ((avParam X).eval (x - z) i - (avParam X).eval (y - z) i) < ρ i) → x = y

class PatchKit [NNData] : Prop where
  patch {X : SAV.AV} [X.Standard] [X.Algebraic] {w : World} [Ultra w.v]
    {z : X.pts} {j : X.ι} (hd : (avParam X).Disc w 1) (hs : X.slack.toFun w = 1)
    (hj : X.toPV.Peak w z j)
    {n : Fin (SAV.AV.g X) → ℕ} {c : ℂ} {ρ : Fin (SAV.AV.g X) → ℝ}
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1)
    (hp : ∀ i, 0 < ρ i) (scale : ∀ i, ρ i ^ n i = w.v c)
    {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * avWt X i ≤ N)
    {L : ℕ} {f t : Fin (SAV.AV.g X) → X.pts → ℂ}
    (hf : ∀ i, f i ∈ X.toPV.forms L)
    (ht : ∀ i, t i ∈ X.toPV.forms L)
    (jets : ∀ i (α : Fin (SAV.AV.g X) →₀ ℕ), α.weight (avWt X) ≤ N →
      coeff α (markJet X z j L (t i)) = coeff α (binomial i (n i) c))
    (bound : ∀ i x, fee X 1 L w (f i) x ≤ 1)
    {B : ℝ} (hB : B < w.v c)
    (approx : letI := X.add
      ∀ i, ∀ s ∈ WorldA.disc w ρ,
        fee X 1 L w (f i - t i) (z + (avParam X).disc w s) ≤ B) :
    Results X w z n ρ L f

end Inner

namespace Mark

variable [NNData]

class Lifting : Prop where
  solveMarks (X : SAV.AV) [X.Standard] [X.Algebraic] (hg : 0 < SAV.AV.g X) :
    ∃ C : ℕ, ∀ᶠ p in cofinite, ∀ (v : Pad p) (K : Amb), X.Defined K →
    ∀ m L : ℕ, 0 < m → m + C ≤ L →
    ∀ z : X.pts, X.toPV.Rat K z → ∀ i, X.toPV.Peak (.fin v) z i →
    ∀ b : MvPowerSeries (Fin (SAV.AV.g X)) ℂ,
    (∀ β, coeff β b ∈ K) → (∀ β, letI : Fact p.val.Prime := ⟨p.property⟩; ‖v (coeff β b)‖ ≤ 1) →
    ∃ t : X.pts → ℂ, t ∈ X.toPV.forms L ∧ Covariant X.toPV.act K t ∧
      (∀ x, fee X 1 L (.fin v) t x ≤ 1) ∧
      ∀ β, Finsupp.weight (avWt X) β ≤ m * avE X →
        coeff β (markJet X z i L t) = coeff β b
  observations (X : SAV.AV) [X.Standard] [X.Algebraic] :
    ∀ᶠ p in cofinite, ∀ (v : Pad p) (K : Amb), X.Defined K →
    ∀ (n L : ℕ) (z : X.pts), X.toPV.Rat K z →
    ∃ φ : Fin (n ^ SAV.AV.g X) → (X.toPV.forms L →ₗ[ℂ] ℂ),
      (∀ f, Covariant X.toPV.act K (f : X.toPV.forms L) → ∀ i, φ i f ∈ K) ∧
      ∀ f : X.toPV.forms L, (∀ x, fee X 1 L (.fin v) f x ≤ 1) →
        letI : Fact p.val.Prime := ⟨p.property⟩
        (∀ i, ‖v (φ i f)‖ ≤ 1) ∧
        ((∀ i, ‖v (φ i f)‖ ≤ (p.val : ℝ)⁻¹ ^ n) →
          ∀ x, X.toPV.chord (.fin v) x z ≤ (p.val : ℝ)⁻¹ →
          fee X 1 L (.fin v) f x ≤ (p.val : ℝ)⁻¹ ^ n)

structure Success (X : SAV.AV) {p : Nat.Primes} (v : Pad p) (K : Amb) (m L : ℕ)
    {ι : Type} (z : ι → X.pts) (f : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop where
  transverse : Transverse X.toPV L f
  count (j : ι) :
    {x ∈ zeros f | X.toPV.chord (.fin v) x (z j) < 1}.ncard = avE X * m ^ SAV.AV.g X
  fixed : K ≤ padAlg v → ∀ x ∈ zeros f, X.toPV.Rat (padAlg v) x →
    ∀ g ∈ inertia v, Fixes g K → X.toPV.act g x ∈ zeros f → X.toPV.act g x = x

class Target : Prop where
  target (X : SAV.AV) [X.Standard] [X.Algebraic] (hg : 0 < SAV.AV.g X) :
    ∃ C : ℕ, ∀ (m L : ℕ), 0 < m →
    ∀ (ι : Type) [Fintype ι],
    ((Fintype.card ι ≤ 1 ∧ m + C ≤ L) ∨ (Fintype.card ι ≤ 2 ∧ (m + 1) * C ≤ L)) →
    ∀ (p : Nat.Primes), (L + 2) ^ C ≤ p.val →
    ∀ (v : Pad p) (K : Amb), X.Defined K →
    ∀ z : ι → X.pts, (∀ j, X.toPV.Rat K (z j)) →
    (∀ j k, j ≠ k → X.toPV.chord (.fin v) (z j) (z k) = 1) →
    ∃ t : Fin (SAV.AV.g X) → X.pts → ℂ,
      (∀ i, t i ∈ X.toPV.forms L) ∧ (∀ i, Covariant X.toPV.act K (t i)) ∧
      (∀ i x, fee X 1 L (.fin v) (t i) x ≤ 1) ∧
      ∀ f : Fin (SAV.AV.g X) → X.pts → ℂ, (∀ i, f i ∈ X.toPV.forms L) →
      (∀ i x, fee X 1 L (.fin v) (f i - t i) x ≤ (p.val : ℝ)⁻¹) →
      (∀ i j x, X.toPV.chord (.fin v) x (z j) ≤ (p.val : ℝ)⁻¹ →
        fee X 1 L (.fin v) (f i - t i) x ≤ (p.val : ℝ)⁻¹ ^ (m * avE X + 1)) →
      Success X v K m L z f

end Mark

/-! ## S3_VolMajSpan interfaces -/

namespace Volume

variable [NNData]

structure Report (X : SAV.AV) (C : ℝ) {F : Amb} (A : SAV.Action F X.pts) (K : Amb) [NumberField K]
    (d l : ℕ) (H : ℝ) (f : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop where
  finite : (zeros f).Finite
  nonempty : (zeros f).Nonempty
  card : (zeros f).ncard = avE X * d ^ SAV.AV.g X
  orbit {x} : x ∈ zeros f → ActionH.orbit A K x ⊆ zeros f
  smooth {x} : x ∈ zeros f → A.Smooth x
  rat {x} : x ∈ zeros f → X.toPV.Rat alg x
  height : (∑ x ∈ finite.toFinset, d * X.height x) ≤
    (zeros f).ncard * (C * (H + l + log d))
  cost {x} : x ∈ zeros f → ∀ [NumberField (ActionH.field A K x)],
    adelicCost (ActionH.field A K x) ≤ C * (adelicCost K + H + d * X.height x + (log d) ^ 2)

def Bound (X : SAV.AV) (C : ℝ) : Prop :=
  ∀ {F : Amb} [NumberField F] (A : SAV.Action F X.pts)
    {K : Amb} [NumberField K] (_ : F ≤ K),
    ActionH.Modest A → (∀ x, A.Smooth x ↔ X.toPV.Rat alg x) →
    ∀ {act : AutC → X.pts → X.pts}, (∀ g : fixer F, act g.val = A.act g) →
    ∀ {n l : ℕ} {H : ℝ} {f : Fin (SAV.AV.g X) → X.pts → ℂ},
    0 < n → 0 < l → 1 ≤ H →
    sec X n l ≤ Submodule.span ℂ {p | SmallSec X n l act K H p} →
    (∀ i, SmallSec X n l act K H (f i)) →
    Transverse X.toPV (n ^ 2 * l) (fun i => geo X n l (f i)) →
    Report X C A K (n ^ 2 * l) l H f

class Theory : Prop where
  exists_bound (X : SAV.AV) [X.Standard] [X.Algebraic] : ∃ C : ℝ, 1 ≤ C ∧ Bound X C

end Volume

namespace Inner

class MajorityKit [NNData] : Prop where
  often (X : SAV.AV) [X.Standard] [X.Algebraic] (hg : 0 < SAV.AV.g X) :
    ∀ᶠ q : Nat.Primes in cofinite, ∃ C : ℕ, 0 < C ∧
      ∀ (K : Amb) [NumberField K], X.Defined K →
      ∀ (e : Pad q) (L : ℕ), C ≤ L →
        ∃ t : Fin (SAV.AV.g X) → X.pts → ℂ, (∀ i, t i ∈ sec X 1 L) ∧
          (∀ i, Covariant X.toPV.act K (t i)) ∧
          (∀ i x, fee X 1 L (.fin e) (t i) x ≤ 1) ∧
          ∀ f : Fin (SAV.AV.g X) → X.pts → ℂ, (∀ i, f i ∈ sec X 1 L) →
            (∀ i x, fee X 1 L (.fin e) (f i - t i) x ≤ (q.val : ℝ)⁻¹ ^ 2) →
            ∃ x ∈ zeros f, ∀ (H : Amb) [NumberField H], K ≤ H → X.toPV.Rat H x →
              avE X * (L - C) ^ SAV.AV.g X * finrank ℚ K ≤ finrank ℚ H

end Inner

class IndexTheory : Prop where
  index (X : SAV.AV) [X.Simple] :
    ∃ C : ℕ, ∀ {F K : Amb} [NumberField K] (hF : X.Defined F)
      (T : @SAV.Twist F X.pts X.add (X.auto hF)) (d : ℕ) (S : Set X.pts) (u : X.pts),
      S.Nonempty →
      S ≠ Set.univ →
      (∀ x ∉ S, ∃ f ∈ X.toPV.forms d, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0) →
      (letI := X.add; ∀ g : fixer F, Fixes g.val K → ∀ x ∈ S, T.act g (u + x) - u ∈ S) →
      ¬ @SAV.Twist.Hard F X.pts X.add (X.auto hF) T ((finrank ℚ K : ℝ) * ((d : ℝ) + 2) ^ C)

namespace Span

def TubeBound {X : SAV.AV} {F : Amb} {hF : X.Defined F}
    (T : @SAV.Twist F X.pts X.add (X.auto hF)) (u τ : X.pts)
    (p : Nat.Primes) (j d : ℕ) (f : X.pts → ℂ) : Prop :=
  letI := X.add
  ∀ e : Pad p, ∀ t : X.pts, (t = 0 ∨ t = τ) →
    ∀ x, X.toPV.chord (.fin e) x (T.ctr e - u + t) ≤ (p.val : ℝ)⁻¹ →
      fee X 1 d (.fin e) f x ≤ (p.val : ℝ)⁻¹ ^ j

class PlainAPI : Prop where
  plain (X : SAV.AV) [X.Standard] [X.Algebraic] :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Amb), X.Defined K → ∀ d : ℕ,
      Submodule.span ℂ {f | SmallSec X 1 d X.toPV.act K (C * d) f} = sec X 1 d

class API [NNData] : Prop extends PlainAPI where
  for_switch (X : SAV.AV) [X.Standard] [X.Algebraic] [X.Simple] (hg : 0 < SAV.AV.g X)
      (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ {K : Amb} [NumberField K] {u τ : X.pts} {p : Nat.Primes} {m L D M : ℕ}
      (T : @SAV.Twist F X.pts X.add (X.auto hF)),
      letI := X.add
      F ≤ K → T.toAction.Defined K u → X.toPV.Rat alg u → X.height u ≤ 1 →
      X.toPV.Rat K τ → 1 ≤ D → D • τ = 0 → adelicCost K ≤ L → C ≤ p.val →
      0 < m → C ≤ L → log p.val * ((m : ℝ) / L) ^ (SAV.AV.g X + 1) ≤ 2 → log p.val ≤ L →
      1 ≤ M → @SAV.Twist.Killed F X.pts X.add (X.auto hF) T M →
      @SAV.Twist.Hard F X.pts X.add (X.auto hF) T (((L : ℝ) * D + 2) ^ C) →
      Submodule.span ℂ {f | SmallSec X 1 L X.toPV.act K ((C : ℝ) * L) f ∧
        TubeBound T u τ p (m * avE X) L f} = sec X 1 L

end Span

/-! ## S4_SmallTrapAux interfaces -/

namespace SeedSmall

class Theory : Prop where
  small_span (X : SAV.AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F]
      (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (T : @SAV.Twist F X.pts X.add (X.auto d)),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T n →
      ∀ (K : Amb) [NumberField K], F ≤ K →
      (letI := X.add; T.toAction.Defined K 0) →
        Submodule.span ℂ {f | SmallSec X n 1 (letI := X.add; TwistH.actAll T) F
          (C * (1 + log n) + log (finrank ℚ K) + adelicCost K + 1) f} = sec X n 1
  mixed_local (X : SAV.AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F]
      (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (T : @SAV.Twist F X.pts X.add (X.auto d)),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T n →
      ∀ (p : Nat.Primes) (e : Pad p),
      ∃ (m : Fin 6 → ℕ) (b : Fin 6 → X.pts) (f : (Fin 6 → X.ι) → X.pts → ℂ),
        letI := X.add
        m 0 = 1 ∧ (∀ j, m j ≤ n) ∧ b 0 = 0 ∧ (∀ j, X.toPV.Rat (F ⊔ padQ e) (b j)) ∧
        (∀ i, f i ∈ sec X n 1) ∧ (∀ i, Covariant (TwistH.actAll T) (F ⊔ padQ e) (f i)) ∧
        (∀ x, ∃ a : ℂ, ∀ i, f i x =
          a * ∏ j, X.coord (m j • (T.ctr e - x) + b j) (i j)) ∧
        (∀ i x, fee X n 1 (.fin e) (f i) x ≤ 1) ∧
        (∀ x, ∃ i, C⁻¹ ≤ fee X n 1 (.fin e) (f i) x)

end SeedSmall

namespace Trap

structure Target (X : SAV.AV) {F : Amb} {d : X.Defined F}
    (T : @SAV.Twist F X.pts X.add (X.auto d)) (n : ℕ) (V : Amb) [NumberField V]
    {p : Nat.Primes} (e : Pad p) (r C : ℕ) (h : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop where
  sections : letI := X.add; ∀ j, h j ∈ sec X n 1 ∧ Covariant (TwistH.actAll T) (V ⊔ padQ e) (h j) ∧
    ∀ x, fee X n 1 (.fin e) (h j) x ≤ 1
  robust : letI := X.add; ∀ f : Fin (SAV.AV.g X) → X.pts → ℂ,
    (∀ j, f j ∈ sec X n 1) →
    (∀ j, Covariant (TwistH.actAll T) V (f j)) →
    (∀ j x, fee X n 1 (.fin e) (f j - h j) x ≤ (p.val : ℝ)⁻¹ ^ r) →
      Transverse X.toPV (n ^ 2 * 1) (fun j => geo X n 1 (f j)) ∧
      ∀ u ∈ zeros f, T.toAction.Smooth u → ∀ [NumberField (TwistH.field T V u)],
        localDiff (TwistH.field T V u) e ≤ localDiff V e + C

class Theory : Prop where
  trap (X : SAV.AV) [X.Standard] {F : Amb} [NumberField F] (d : X.Defined F) :
    ∃ C r : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∀ T : @SAV.Twist F X.pts X.add (X.auto d),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T n →
      ∀ (V : Amb) [NumberField V], F ≤ V →
      ∀ p, ResidueWide V p (n ^ C) →
      ∀ e : Pad p, ∃ h, Target X T n V e r C h

end Trap

namespace Auxiliary

class Theory : Prop where
  origin (X : SAV.AV) [X.Standard] [X.Simple] [X.Algebraic] (F : Amb) [NumberField F]
      (d : X.Defined F) (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (T : @SAV.Twist F X.pts X.add (X.auto d)),
      @SAV.Twist.Killed F X.pts X.add (X.auto d) T m →
      ∀ (p : Nat.Primes), C ≤ p.val → p.val ≤ m →
      ∃ (u : X.pts) (L : Amb) (_ : NumberField L),
        letI := X.add
        F ≤ L ∧ T.toAction.Defined L u ∧ X.toPV.Rat alg u ∧
        (m : ℝ) ^ 2 * X.height u ≤ C * (1 + log m) ^ 2 ∧
        log (finrank ℚ L) ≤ C * (1 + log m) ∧
        adelicCost L ≤ C * (1 + log m) ^ 2 ∧
        Unram L p ∧
        ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ C

end Auxiliary

end Conjectures.Bsd.ShaAvApproxBaseV1
