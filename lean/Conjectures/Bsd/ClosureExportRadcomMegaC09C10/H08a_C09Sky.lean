import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H01_Common
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H07_DiagTheory

/-!
Faithful explicit signature export for `HasOrder`, `Rotor`, `HasTapes`, `C09.Sky`,
`C09.Sky.CenterLaw`, and `C09.Sky.MatrixLaw` (part A of `C09.Spine`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`HasOrder.lean`, `C08/Core/{RotorDefs,InputDefs}.lean`, `C09/Energy/Packet.lean`,
`C09/Volume/{Budget,Error,Edges,Sky,MiddleLaw}.lean`, `C09/Center/{Coeff,BaseLaw,CenterLaw}.lean`,
`C09/Matrix/{SpreadVol,MatrixLaw}.lean`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology MeasureTheory
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13b

/-! ## 1. Analytic rank input (`EllipticRank/Statement.lean`, `HasOrder.lean`) -/

def localFactor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def IsLFunction (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes => localFactor E s p) (L s)

def curveIntegral (E : Curve) : WeierstrassCurve ℤ := ⟨0, 0, 0, E.a, E.b⟩
def curveWeier (E : Curve) (R : Type*) [CommRing R] : WeierstrassCurve R :=
  (curveIntegral E).map (Int.castRingHom R)

/-- Analytic order `a` at `s = 1` for a short model (`HasOrder.lean:18`). -/
def HasOrder (W : Curve) (a : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic)
    (u : WeierstrassCurve.VariableChange ℚ) (_ : u • E = curveWeier W ℚ)
    (L : ℂ → ℂ), IsLFunction E L ∧ analyticOrderAt L 1 = (a : ℕ∞)

/-! ## 2. Rotor, Kernel, and HasTapes (`C08/Core/{RotorDefs,InputDefs}.lean`) -/

structure Germ {B : EvalBase.{1}} {G : QGroup} (R : Rotation B G) where
  u : Ultrafilter (ℝ × B.Site)
  z : Z G
  time : Tendsto Prod.fst u.toFilter atTop
  tendsto : Tendsto (fun i => R.θ i.1 i.2) u.toFilter (𝓝 z)
  avoid (A : ℝ → Set B.Site) :
    Tendsto (fun n => B.β (A n)) (u.map Prod.fst) (𝓝 0) → ∀ᶠ i in u.toFilter, i.2 ∉ A i.1

structure Rotor (W : SeedC03.Coh) (G : QGroup) where
  base : EvalBase.{1}
  rotation : Rotation base G
  v : base.good → W.Place
  eval : ∀ p, base.Ω p → W.C.LocLen

namespace Rotor
variable {W : SeedC03.Coh} {G : QGroup} (R : Rotor W G)

def duration (p : R.base.good) (b : ℝ) : ℝ := b * pWeight p.val
def spec (p : R.base.good) (b : ℝ) := (R.v p).spec (R.duration p b)
def down (p : R.base.good) (long short : ℝ) :=
  (R.v p).down (R.duration p long) (R.duration p short)
def leak (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  limUnder g.u.toFilter fun i =>
    (R.eval i.2.1 i.2.2).gap (R.spec i.2.1 b A (x i.1)) (R.spec i.2.1 b A (y i.1))
    / pWeight i.2.1.val
def miss (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  R.leak g b A x y + R.leak g b A y x

structure Family (A : W.C.Ob) (x : Z G → W.G.Cut) : Prop where
  neutral : W.Neutral A
  visible (z) : W.Visible A (x z)
  continuous : Continuous x
  cheap (u : Z G) : W.Cheap A atTop (fun n : ℝ => x (u * Z.tau (-n)))
  matching : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (g : Germ R.rotation) (z : Z G) (b : ℝ), 0 < b → b ≤ δ * z.R →
      R.miss g b A (fun _ => x z) (fun n : ℝ => x (z * g.z⁻¹ * Z.tau (-n))) ≤ ε * b

def action : CoreAction W G := ⟨R.Family⟩

def Interp (g : Germ R.rotation) (A : W.C.Ob) (B b : ℝ)
    (X : W.G.Cut) (y : ℝ → W.G.Cut) (X' : W.G.Cut) (y' : ℝ → W.G.Cut) : Prop :=
  Tendsto (fun i =>
    let p := i.2.1
    (R.eval p i.2.2).gap
      ((R.down p B b A).map (R.spec p B A X ⊓ R.spec p B A (y i.1)))
      (R.spec p b A X' ⊓ R.spec p b A (y' i.1)) / pWeight p.val)
    g.u.toFilter (𝓝 0)

end Rotor

def mkRotor {W : SeedC03.Coh} [W.Here] {P : SeedC04.GoodSet} {G : QGroup}
    (ev : SeedC04.EvalTheory) (R : Rotation (@SeedC03.Coh.evalBase ev W _ P) G) : Rotor W G where
  base := @SeedC03.Coh.evalBase ev W _ P
  rotation := R
  v p := W.place (some p.val)
  eval _ e := @SeedC03.Coh.Place.Ev.len ev W _ _ e

structure Kernel (W : SeedC03.Coh) (G : QGroup) where
  obj : W.C.Ob
  ker : Profile G → W.G.Cut
  width : ℝ
  ρ : ℝ

namespace Kernel
variable {W : SeedC03.Coh} {G : QGroup} (T : Kernel W G)

structure Basic : Prop where
  neutral : W.Neutral T.obj
  width_nonneg : 0 ≤ T.width
  ρ_pos : 0 < T.ρ
  rank : W.r T.obj = T.ρ * T.width
  visible (P) : W.Visible T.obj (T.ker P)
  ker_sup (P Q) : T.ker (P ⊔ Q) = T.ker P ⊓ T.ker Q
  len_ker (P) : len (T.ker P) = T.ρ * max (T.width - P.mass) 0

def Fusion (R : Rotor W G) (g : Germ R.rotation) (P Q D : Profile G) (B b : ℝ) : Prop :=
  R.Interp g T.obj B b
    (T.ker P) (fun n : ℝ => T.ker (Q.rt (g.z⁻¹ * Z.tau (-n))))
    (T.ker D) (fun n : ℝ => T.ker (D.rt (g.z⁻¹ * Z.tau (-n))))

def Interpolation (R : Rotor W G) : Prop :=
  ∀ (g : Germ R.rotation) (M : ℝ), 0 < M → ∃ η : ℝ, 0 < η ∧
    ∀ (l h : ℝ), l < h → h - l < η →
    ∀ (V : Set (Z G)), MeasurableSet V → (∀ z ∈ V, z.t ∈ Ioo l h) →
    ∀ (a t r B b : ℝ), a ∈ Icc 0 M → t ∈ Icc 0 M → r ∈ Icc 0 M →
      0 < b → b ≤ B → Real.exp h * (a + t) ≤ B → r + b / Real.exp l ≤ a + t →
      T.Fusion R g (Profile.step V a) (Profile.step V t) (Profile.step V r) B b

structure Input (R : Rotor W G) : Prop extends T.Basic where
  interpolation : T.Interpolation R
  cheap (P : Profile G) : W.Cheap T.obj atTop (fun n : ℝ => T.ker (P.rt (Z.tau (-n))))
  dense : Dense {P : Profile G | P.Lsc ∧ W.Reg T.obj (T.ker P)}
  focus : 0 < T.width → ∀ (z : Z G) (ε : ℝ), 0 < ε →
    ∃ F : Profile G, F.Lsc ∧ F.ThinAt z ε ∧ 0 < F.mass ∧ W.Reg T.obj (T.ker F) ∧
      -W.deg T.obj (T.ker F) ≤ T.ρ * (T.width * F.comass + ε * F.mass)

end Kernel

class HasTapes {W : SeedC03.Coh} {G : QGroup} (R : Rotor W G) : Prop where
  exists_tape (w : ℝ) : 0 ≤ w → ∃ T : Kernel W G, T.Input R ∧ T.width = w ∧ T.ρ = 1

/-! ## 3. Matrix helpers, Packets, Edges, Sky, and MatrixLaw (`C09/*`) -/

namespace C09

def qmatOfFun {ι κ : Type} [Finite ι] [Finite κ] (f : ι → κ → Quaternion ℝ) :
    SeedC03.QMat ι κ :=
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  ⟨Matrix.of f, Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def qmatVcat {ι κ γ : Type} [Finite ι] [Finite κ] [Finite γ]
    (A : SeedC03.QMat ι γ) (B : SeedC03.QMat κ γ) : SeedC03.QMat (ι ⊕ κ) γ :=
  qmatOfFun fun x j => match x with | .inl i => A.toMatrix i j | .inr i => B.toMatrix i j

def hmatOfFun {ι : Type} [Finite ι] (f : ι → ι → Quaternion ℝ) : SeedC03.HMat ι :=
  let M := qmatOfFun f
  ⟨⟨(1 / 2 : ℝ) • (M.toMatrix + M.adj.toMatrix),
    letI := Fintype.ofFinite ι
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩,
   by
     apply SeedC03.QMat.ext; intro i j
     rw [SeedC03.QMat.adj_apply]
     change star ((1 / 2 : ℝ) • (f j i + star (f i j))) = (1 / 2 : ℝ) • (f i j + star (f j i))
     simp [star_smul, star_add, add_comm]⟩

def hmatDiag {ι : Type} [Finite ι] (d : ι → ℝ) : SeedC03.HMat ι :=
  hmatOfFun fun i j => by classical exact if i = j then (d i : Quaternion ℝ) else 0

def hmatDiagonal {ι : Type} (D : SeedC03.HMat ι) (i : ι) : ℝ := (D.mat.toMatrix i i).re

def hmatSelect {ι κ : Type} [Finite ι] [Finite κ] (f : κ → ι) (D : SeedC03.HMat ι) :
    SeedC03.HMat κ :=
  hmatOfFun fun i j => D.mat.toMatrix (f i) (f j)

def hmatBlock {ι κ : Type} [Finite ι] [Finite κ]
    (A : SeedC03.HMat ι) (X : SeedC03.QMat ι κ) (C : SeedC03.HMat κ) :
    SeedC03.HMat (ι ⊕ κ) :=
  hmatOfFun fun x y => match x, y with
    | .inl i, .inl j => A.mat.toMatrix i j
    | .inr i, .inr j => C.mat.toMatrix i j
    | .inl i, .inr j => X.toMatrix i j
    | .inr i, .inl j => star (X.toMatrix j i)

def hmatAug {ι : Type} [Finite ι] (D : SeedC03.HMat ι) (x : SeedC03.QCol ι) (t : ℝ) :
    SeedC03.HMat (ι ⊕ Unit) :=
  hmatBlock D x (hmatDiag fun _ : Unit => t)

def hmatUl {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat J :=
  hmatSelect Sum.inl D
def hmatUr {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.QMat J K :=
  qmatOfFun fun j k => D.mat.toMatrix (.inl j) (.inr k)
def hmatLr {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat K :=
  hmatSelect Sum.inr D
def qmatInv {J : Type} [Finite J] (M : SeedC03.QMat J J) : SeedC03.QMat J J :=
  Classical.epsilon fun B : SeedC03.QMat J J => M * B = 1 ∧ B * M = 1
def hmatSchur {J K : Type} [Finite J] [Finite K]
    (A : SeedC03.HMat J) (X : SeedC03.QMat J K) (C : SeedC03.HMat K) : SeedC03.HMat K :=
  hmatOfFun fun k₁ k₂ => C.mat.toMatrix k₁ k₂ - ((X.adj * qmatInv A.mat * X).toMatrix k₁ k₂)
def hmatPush {ι : Type} [Finite ι] (D : SeedC03.HMat ι) (M : SeedC03.QMat ι ι) :
    SeedC03.HMat ι :=
  hmatOfFun fun i j => (M * D.mat * M.adj).toMatrix i j
def hmatLe {ι : Type} [Finite ι] (A B : SeedC03.HMat ι) : Prop :=
  A ≤ B

/-- Entrywise topology on `HMat ι`, matching the unique Hausdorff vector topology. -/
local instance {ι : Type} : TopologicalSpace (SeedC03.HMat ι) :=
  TopologicalSpace.induced (fun D => D.mat.toMatrix) inferInstance

structure Wave where
  q : Quaternion ℝ
  b : ℝ
  left : ℝ
  right : ℝ
  amp : 8 * ‖q‖ ≤ b
  len : left + 1 < right

def Wave.L (w : Wave) : ℝ := w.right - w.left
def Wave.δ (w : Wave) : ℝ := w.b / Real.sqrt w.L
def Wave.mass (w : Wave) : ℝ :=
  2 * (Real.exp (-w.left / 2) - Real.exp (-w.right / 2)) * w.b / w.L
def Wave.starW (w : Wave) : Wave :=
  ⟨star w.q, w.b, -w.right, -w.left, by simpa using w.amp, by linarith [w.len]⟩
def Wave.comass (w : Wave) : ℝ := w.starW.mass
def Wave.biscale (r s : ℝ) (w : Wave) : Wave :=
  ⟨Real.exp ((r + s) / 2) • w.q, Real.exp ((r + s) / 2) * w.b,
   w.left + (s - r), w.right + (s - r),
   by
     rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm]
     exact mul_le_mul_of_nonneg_left w.amp (Real.exp_nonneg _),
   by linarith [w.len]⟩

def Wave.toProfile (G : QGroup) (w : Wave) : Profile G where
  toFun z := by
    classical
    exact if z.g = (1 : G) ∧ w.left ≤ z.t ∧ z.t ≤ w.right then w.b / w.L else 0
  nonneg _ := by
    classical
    show 0 ≤ (if _ then w.b / w.L else 0)
    split_ifs
    · exact div_nonneg ((by positivity : 0 ≤ 8 * ‖w.q‖).trans w.amp)
        (by unfold Wave.L; linarith [w.len])
    · exact le_rfl
  measurable := by
    classical
    have h1 : MeasurableSet {z : Z G | z.g = (1 : G)} := by
      have : {z : Z G | z.g = (1 : G)} = (Prod.snd ∘ Z.equivProd) ⁻¹' {(1 : G)} := rfl
      rw [this]
      exact (isClosed_singleton.preimage (continuous_snd.comp Z.equivProd.continuous)).measurableSet
    have h2 : MeasurableSet {z : Z G | w.left ≤ z.t ∧ z.t ≤ w.right} := by
      have : {z : Z G | w.left ≤ z.t ∧ z.t ≤ w.right} =
          (Prod.fst ∘ Z.equivProd) ⁻¹' Set.Icc w.left w.right := rfl
      rw [this]
      exact isClosed_Icc.measurableSet.preimage (continuous_fst.comp Z.equivProd.continuous).measurable
    exact Measurable.ite (h1.inter h2) measurable_const measurable_const
  bddAbove := ⟨w.b / w.L, by
    rintro _ ⟨z, rfl⟩; classical
    show (if z.g = (1 : G) ∧ w.left ≤ z.t ∧ z.t ≤ w.right then w.b / w.L else 0) ≤ w.b / w.L
    split_ifs
    · exact le_rfl
    · exact div_nonneg ((by positivity : 0 ≤ 8 * ‖w.q‖).trans w.amp)
        (by unfold Wave.L; linarith [w.len])⟩
  hasCompactSupport := by
    classical
    have hcomp : IsCompact {z : Z G | z.g = (1 : G) ∧ w.left ≤ z.t ∧ z.t ≤ w.right} := by
      have hset : {z : Z G | z.g = (1 : G) ∧ w.left ≤ z.t ∧ z.t ≤ w.right} =
          Z.equivProd.symm '' (Set.Icc w.left w.right ×ˢ ({(1 : G)} : Set G)) := by
        ext z; constructor
        · intro hz; exact ⟨Z.equivProd z, ⟨⟨hz.2.1, hz.2.2⟩, hz.1⟩, by simp⟩
        · rintro ⟨⟨t, g⟩, ⟨ht, hg⟩, rfl⟩; exact ⟨hg, ht⟩
      rw [hset]
      exact (isCompact_Icc.prod isCompact_singleton).image Z.equivProd.symm.continuous
    refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
    intro z hz
    simp only [Function.mem_support] at hz
    by_contra hnot
    exact hz (ite_eq_right hnot)

abbrev Packet := Multiset Wave

def Packet.fold {M : Type*} [AddCommMonoid M] (f : Wave → M) (p : Packet) : M :=
  (Multiset.map f p).sum
def Packet.q (p : Packet) : Quaternion ℝ := Packet.fold Wave.q p
def Packet.b (p : Packet) : ℝ := Packet.fold Wave.b p
def Packet.δ (p : Packet) : ℝ := Packet.fold Wave.δ p
def Packet.mass (p : Packet) : ℝ := Packet.fold Wave.mass p
def Packet.comass (p : Packet) : ℝ := Packet.fold Wave.comass p
def Packet.biscale (r s : ℝ) (p : Packet) : Packet := p.map (Wave.biscale r s)
def Packet.starP (p : Packet) : Packet := p.map Wave.starW
def Packet.toProfile (G : QGroup) (p : Packet) : Profile G :=
  Packet.fold (Wave.toProfile G) p

instance : Star Packet where star := Packet.starP
instance : StarAddMonoid Packet where
  star_involutive p := by
    change (p.map Wave.starW).map Wave.starW = p
    rw [Multiset.map_map]
    have hfun : Wave.starW ∘ Wave.starW = id := funext fun w => by cases w; simp [Wave.starW]
    rw [hfun, Multiset.map_id]
  star_add p q := Multiset.map_add Wave.starW p q

def budget {ι : Type} (k : ι → ℝ) : ℝ := Real.exp (∑ᶠ i, (k i - 1))

structure Edges (ι M : Type) [AddCommMonoid M] [StarAddMonoid M] where
  toFun : ι → ι → M
  diag : ∀ i, toFun i i = 0
  flip : ∀ i j, star (toFun i j) = toFun j i

namespace Edges
variable {ι κ M : Type} [AddCommMonoid M] [StarAddMonoid M]
instance : Zero (Edges ι M) := ⟨⟨0, by simp, by simp⟩⟩
instance : Add (Edges ι M) :=
  ⟨fun E F => ⟨E.toFun + F.toFun, by simp [E.diag, F.diag], by simp [E.flip, F.flip]⟩⟩
def submatrix (E : Edges ι M) (f : κ → ι) : Edges κ M :=
  ⟨fun i j => E.toFun (f i) (f j), fun _ => E.diag _, fun _ _ => E.flip _ _⟩
def erase (E : Edges ι M) (i : ι) : Edges {j // j ≠ i} M := E.submatrix Subtype.val
def block (E : Edges ι M) (F : Edges κ M) (g : ι → κ → M) : Edges (ι ⊕ κ) M :=
  ⟨fun x y => match x, y with
    | .inl i, .inl j => E.toFun i j
    | .inr i, .inr j => F.toFun i j
    | .inl i, .inr j => g i j
    | .inr i, .inl j => star (g j i),
   fun x => by cases x <;> simp [E.diag, F.diag],
   fun x y => by cases x <;> cases y <;> simp [E.flip, F.flip]⟩
def aug (E : Edges ι M) (p : ι → M) : Edges (ι ⊕ Unit) M :=
  E.block (0 : Edges Unit M) (fun i _ => p i)
def single (i j : ι) (x : M) : Edges ι M :=
  ⟨fun a b => by
    classical
    exact if a = b then 0 else if a = i ∧ b = j then x else if a = j ∧ b = i then star x else 0,
   fun a => by classical simp,
   fun a b => by
     classical
     by_cases hab : a = b
     · subst hab; simp
     · have hba : b ≠ a := Ne.symm hab
       by_cases h1 : a = i ∧ b = j
       · rcases h1 with ⟨rfl, rfl⟩; simp [hab, hba]
       · by_cases h2 : a = j ∧ b = i
         · rcases h2 with ⟨rfl, rfl⟩; simp [hab, hba]
         · have h1' : ¬(b = i ∧ a = j) := fun p => h2 ⟨p.2, p.1⟩
           have h2' : ¬(b = j ∧ a = i) := fun p => h1 ⟨p.2, p.1⟩
           simp [hab, hba, h1, h2, h1', h2']⟩
def All (E : Edges ι M) (p : M → Prop) : Prop := ∀ i j, p (E.toFun i j)
def fee (B : Edges ι Packet) (i : ι) : ℝ := ∑ᶠ j, (B.toFun j i).mass
def cost {G : QGroup} (E : Edges ι (Profile G)) (i : ι) : ℝ := ∑ᶠ j, (E.toFun j i).mass
def Lsc {G : QGroup} (E : Edges ι (Profile G)) : Prop := E.All Profile.Lsc
def err {ι : Type} [Finite ι] (A : Edges ι Packet) (r : ι → ℕ) : ℝ :=
  ∑ᶠ i, ∑ᶠ j, if r i ≤ r j then (A.toFun i j).δ + (A.toFun i j).comass else 0
def coeff {ι : Type} [Finite ι] (A : Edges ι Packet) (a : ℕ) (k : ι → ℝ) : SeedC03.HMat ι :=
  hmatOfFun fun i j => by
    classical exact if i = j then ((k i / a : ℝ) : Quaternion ℝ) else (A.toFun i j).q
end Edges

def atOne {ι α : Type} [Zero α] (i : ι) (x : α) : ι → α :=
  fun j => by classical exact if j = i then x else 0
def vaug {ι α : Type} (k : ι → α) (x : α) : ι ⊕ Unit → α := Sum.elim k (fun _ => x)
def verase {ι α : Type} (k : ι → α) (i : ι) : {j // j ≠ i} → α := k ∘ Subtype.val
def widths {ι : Type} (a : ℕ) (D : SeedC03.HMat ι) (i : ι) : ℝ := a * hmatDiagonal D i
def wdiag {ι : Type} [Finite ι] (a : ℕ) (k : ι → ℝ) : SeedC03.HMat ι :=
  hmatDiag fun i => k i / a
def fiberSize {L J : Type} [Finite L] (f : L → J) (j : J) : ℕ :=
  Nat.card {l : L // f l = j}
def expandMat {J K L : Type} [Finite J] [Finite K] [Finite L]
    (f : L → J) (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat (L ⊕ K) :=
  hmatSelect (Sum.map f id) D

structure Centering (a : ℕ) {ι α : Type} (l : Filter α) [Finite ι]
    (r : ι → ℕ) (A : α → Edges ι Packet) (k : α → ι → ℝ) (D : SeedC03.HMat ι) : Prop where
  err : Tendsto (fun n => (A n).err r) l (𝓝 0)
  coeff : Tendsto (fun n => (A n).coeff a (k n)) l (𝓝 D)

structure Sky (G : QGroup) (a : ℕ) where
  vol {ι : Type} [Finite ι] : Edges ι (Profile G) → (ι → ℝ) → ℝ
  packProfile {ι : Type} [Finite ι] : Edges ι Packet → Edges ι (Profile G)
  regular : Profile G → Prop
  price : ℝ → Profile G → ℝ
  layer : ℝ → Profile G → Profile G → Measure ℝ
  C : ℝ

namespace Sky
variable {G : QGroup} {a : ℕ} (S : Sky G a)

def energy (p : Packet) (t : ℝ) : ℝ := S.price (t + p.mass) (p.toProfile G) - t * p.comass
def raw {ι : Type} [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ) : ℝ := S.vol E (w - E.cost)
def v {ι : Type} [Finite ι] (B : Edges ι Packet) := S.vol (S.packProfile B)
def IsCenter {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) (x : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃r A k⦄, Centering a l r A k D →
    Tendsto (fun n => S.v (B + A n) (k n)) l (𝓝 x)
def center {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) : ℝ :=
  Classical.epsilon (S.IsCenter B D)
def loss {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
    (x : SeedC03.QCol ι) (t : ℝ) : ℝ :=
  t * S.center B D - S.center (B.aug 0) (hmatAug D x (t / a))
def rate {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
    (x : SeedC03.QCol ι) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), S.loss B D x t
def spreadVol {J K : Type} [Finite J] [Finite K] (B : Edges K Packet)
    (D : SeedC03.HMat (J ⊕ K)) : ℝ :=
  (hmatUl D).detP ^ a * S.center B (hmatSchur (hmatUl D) (hmatUr D) (hmatLr D))

class Basic : Prop where
  full' : G.Full
  pos' : 0 < a
  C_nonneg' : 0 ≤ S.C
  pack_eq {ι : Type} [Finite ι] (B : Edges ι Packet) (i j : ι) :
    (S.packProfile B).toFun i j = (B.toFun i j).toProfile G
  nonneg {ι : Type} [Finite ι] (E : Edges ι (Profile G)) (k) : 0 ≤ S.vol E k
  bound {ι : Type} [Fintype ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) :
    S.vol E k ≤ ∏ i, max (k i) 0
  zero {ι : Type} [Fintype ι] (k : ι → ℝ) : S.vol 0 k = ∏ i, max (k i) 0
  secant {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) (i : ι)
      {s : ℝ} (hs : 0 ≤ s) :
    S.vol E (k + atOne i s) - S.vol E k ∈ Set.Icc 0 (s * S.vol (E.erase i) (verase k i))
  convex {ι : Type} [Finite ι] {E : Edges ι (Profile G)} (h : E.Lsc) (k) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.vol E (k + atOne i s))
  reindex {ι κ : Type} [Finite ι] [Finite κ] {E : Edges ι (Profile G)} (h : E.Lsc)
      (f : κ ≃ ι) (k) : S.vol (E.submatrix f) (k ∘ f) = S.vol E k
  block {ι κ : Type} [Finite ι] [Finite κ]
      {E : Edges ι (Profile G)} {F : Edges κ (Profile G)} (h : E.Lsc) (h' : F.Lsc) (k l) :
    S.vol (E.block F 0) (Sum.elim k l) = S.vol E k * S.vol F l
  raw_le {ι : Type} [Finite ι] {E F : Edges ι (Profile G)}
      (h : E.Lsc) (h' : F.Lsc) (hle : ∀ i j, E.toFun i j ≤ F.toFun i j) (w) :
    S.raw F w ≤ S.raw E w
  energy_est (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy p t - a * ‖p.q‖ ^ 2 ∈ Set.Icc 0 (S.C * p.δ ^ 2)
  regular_lsc {P} (h : S.regular P) : P.Lsc
  regular_profile (p : Packet) : S.regular (p.toProfile G)
  layer_law {P Q} (h : S.regular P) (h' : S.regular Q) (hle : P ≤ Q)
      {w : ℝ} (hw : Q.mass < w) :
    IsFiniteMeasure (S.layer w P Q) ∧
    (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧
    Integrable id (S.layer w P Q) ∧
    (∫ x, x ∂S.layer w P Q) = S.price w Q - S.price w P

class Layered : Prop extends Basic S where
  width {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
      {x y : ι} (hne : x ≠ y) (hy : 0 < k y) (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.v B (k - atOne x (S.energy p t / t)) / k y ≤
      S.v (B + Edges.single x y p) (k + atOne y t) / (k y + t)

class BaseLaw : Prop extends Layered S where
  isCenter {ι : Type} [Finite ι] (B : Edges ι Packet) (D) : S.IsCenter B D (S.center B D)
  continuous_center {ι : Type} [Finite ι] (B : Edges ι Packet) : Continuous (S.center B)
  center_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) : 0 ≤ S.center B D
  center_bound {ι : Type} [Fintype ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ ∏ i, max (widths a D i) 0
  center_le_budget {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ budget (widths a D)
  center_eq_zero {ι : Type} [Finite ι] (B : Edges ι Packet) {D} {i}
      (hi : widths a D i ≤ 0) : S.center B D = 0
  center_wdiag {ι : Type} [Finite ι] (B : Edges ι Packet) (k) :
    S.center B (wdiag a k) = S.v B k
  center_reindex {ι κ : Type} [Finite ι] [Finite κ] (B : Edges ι Packet)
      (D : SeedC03.HMat ι) (f : κ ≃ ι) :
    S.center (B.submatrix f) (hmatSelect f D) = S.center B D
  center_block {ι κ : Type} [Finite ι] [Finite κ]
      (B : Edges ι Packet) (B' : Edges κ Packet) (D D') :
    S.center (B.block B' 0) (hmatBlock D 0 D') = S.center B D * S.center B' D'
  center_secant {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) (i : ι)
      {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + wdiag a (atOne i s)) - S.center B D ∈
      Set.Icc 0 (s * S.center (B.erase i) (hmatSelect Subtype.val D))
  center_convex {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.center B (D + wdiag a (atOne i s)))
  center_scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
      (s : ι → ℝ) (hs : 0 ≤ s) (hsupp : ∀ i, s i ≠ 1 → ∀ j, B.toFun i j = 0) :
    S.center B (hmatPush D (hmatDiag s).mat) = (∏ i, s i ^ 2) * S.center B D

class CenterLaw : Prop extends BaseLaw S where
  center_mono {ι : Type} [Finite ι] (B : Edges ι Packet) {D D' : SeedC03.HMat ι}
      (h : hmatLe D D') : S.center B D ≤ S.center B D'
  loss_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι)
      {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.loss B D x t
  rate_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι) :
    0 ≤ S.rate B D x
  tendsto_loss {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι) :
    Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x))
  secant_cov {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
      (x : SeedC03.QCol ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + s • x.cov) - S.center B D ∈
      Set.Icc (s * S.rate B D x) (s * S.rate B (D + s • x.cov) x)
  deriv_center {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
      (x : SeedC03.QCol ι) (t : ℝ) :
    HasDerivWithinAt (fun s => S.center B (D + s • x.cov))
      (S.rate B (D + t • x.cov) x) (Set.Iic t) t

class MatrixLaw : Prop extends CenterLaw S where
  center_repeat {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) (f : L → J)
      (hf : ∀ j, fiberSize f j = a) :
    S.center (Edges.block 0 B 0) (hmatSelect (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D
  center_expand {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K))
      {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ᶠ D' in 𝓝 D, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J)
      (_ : ∀ j, (∀ i, (D - 1).mat.toMatrix (.inl j) i = 0) ∨ m ≤ fiberSize f j),
      dist (S.center (Edges.block 0 B 0) (expandMat f D')) (S.spreadVol B D) < ε
  continuous_spreadVol {J K : Type} [Finite J] [Finite K] (B : Edges K Packet) :
    Continuous (S.spreadVol (J := J) B)
  spreadVol_mono {J K : Type} [Finite J] [Finite K] (B : Edges K Packet)
      {D D' : SeedC03.HMat (J ⊕ K)} (h : hmatLe D D') :
    S.spreadVol B D ≤ S.spreadVol B D'
  spreadVol_reindex {J K J' K' : Type} [Finite J] [Finite K] [Finite J'] [Finite K']
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) (f : J' ≃ J) (g : K' ≃ K) :
    S.spreadVol (B.submatrix g) (hmatSelect (Sum.map f g) D) = S.spreadVol B D
  spreadVol_elim {I J K : Type} [Finite I] [Finite J] [Finite K]
      (B : Edges K Packet) (A : SeedC03.HMat I) (X : SeedC03.QMat I (J ⊕ K))
      (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B (hmatSelect (Equiv.sumAssoc I J K) (hmatBlock A X D)) =
      A.detP ^ a * S.spreadVol B (hmatSchur A X D)
  spreadVol_no_spread {J K : Type} [IsEmpty J] [Finite K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) : S.spreadVol B D = S.center B (hmatLr D)
  spreadVol_all_spread {J K : Type} [Finite J] [IsEmpty K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) : S.spreadVol B D = (hmatUl D).detP ^ a

end Sky
end C09
end Conjectures.Bsd.RadcomMegaC09C10
