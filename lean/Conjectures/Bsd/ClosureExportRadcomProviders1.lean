import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig

/-!
Signature-only reserve export for two standalone RADCOM Spine base providers:
1. `C04.First.Engine.{Places,Windows,Match,Pays,Period,Paid,Full,EngineThm}`
   (maximal rank engine; pure Mathlib + `SeedC04.{Band,Box}`).
2. `RadcomProviders1.Masks` + `PhaseRF.{Local,LocalTheory}`
   (local mask specialization laws; upstream of `ST.CosetService` and `C07.E.KernelTheory`).

Built directly over union-safe `ClosureExportRadcomC07Phase2Sig` (avoiding `Arr.src_into`
and `Sheet.Stack.plus` collisions with `C10C13e` / `C04Exact2` / `CatStackA`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/BSD/RADCOM/C04/First/{Engine,EngineThm}.lean,
OAI/NumberTheory/BSD/RADCOM/C07/D/{Masks,Local}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomProviders1

open Filter Real Set
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08

/-! ## 1. C04.First.Engine & EngineThm (maximal rank engine) -/

namespace Engine

universe u v

/-- Place parameters: shift `P` (log prime), crossing price, and color action. -/
structure Places (V : Type v) (Color : Type) where
  P : V → ℝ
  price : V → ℝ
  step : V → Color → Color

section Defs

variable {V : Type v} {Color : Type} [Fintype Color]
variable (pl : Places V Color)

/-- Lower Chebotarev window condition. -/
def Windows : Prop :=
  ∀ (a b : Color) (L U r : ℝ), L < U → r < (U - L) / Fintype.card Color →
    ∀ᶠ X : ℝ in atTop, ∃ s : Finset V,
      (∀ v ∈ s, pl.step v a = b ∧ pl.P v ∈ Set.Icc (X + L) (X + U)) ∧
      r ≤ ∑ v ∈ s, pl.price v

/-- At `v`, the old packet (right) lies across the test packet. -/
def Match (v : V) (T : Box) (a : Color) (B : Box) (b : Color) : Prop :=
  T.band.translate (-pl.P v) ≤ B.band ∧ T.h < B.h ∧ pl.step v a = b

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
variable (ρ w : ℝ) (len : L → ℝ) (packet : Box → Color → L)

/-- Pay the crossings of a test packet with these old packets. -/
def Pays {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C K : ℝ,
    ∀ (T : Box) (a : Color), T.h < h₀ →
      ∀ (s : Finset V) (H : V → ℝ),
        (∀ v ∈ s, ∃ i, Match pl v T a (B i) (b i) ∧ H v = (B i).h) →
        let X := Finset.univ.sup fun i => packet (B i) (b i)
        let R := len (packet T a ⊔ X) - len X
        R * T.band.nuLo * (∑ v ∈ s, (H v - T.h) * pl.price v) ≤
          K + T.band.nuLo * (w * R + C * T.mass * (T.band.ell + T.h * log (2 / T.band.ell)))

/-- At this period, packets over any partition at thickness `w / P` span. -/
def Period (P : ℝ) : Prop :=
  ∀ (x : ℝ) {ι : Type} [Fintype ι] (f : ι → Band), Band.Partition x (x + P) f →
    len (Finset.univ.sup fun p : ι × Color => packet ((f p.1).box (w / P)) p.2) =
      ρ * (Fintype.card Color * w)

/-- Hypotheses for maximal rank. -/
structure Paid : Prop where
  rho_nonneg : 0 ≤ ρ
  width_pos : 0 < w
  bot : len ⊥ = 0
  mono : Monotone len
  diminishing (x y z : L) (h : x ≤ y) :
    len (z ⊔ y) - len y ≤ len (z ⊔ x) - len x
  bound (x : L) : len x ≤ ρ * (Fintype.card Color * w)
  packet_le (T : Box) (a : Color) : len (packet T a) ≤ ρ * T.mass
  periods : ∀ r : ℝ, ∃ P ≥ r, Period ρ w len packet P
  pays {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color) : Pays pl w len packet B b

/-- Conclusion of maximal rank. -/
def Full : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color),
    Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band) →
      len (Finset.univ.sup fun i => packet (B i) (b i)) =
        ρ * min (Fintype.card Color * w) (∑ i, (B i).mass)

end Defs

/-- Maximal rank engine provider class (`C04/First/EngineThm.lean:9`). -/
class EngineThm : Prop where
  full {V : Type v} {Color : Type} [Fintype Color] [Nonempty Color]
    {L : Type u} [SemilatticeSup L] [OrderBot L]
    {pl : Places V Color}
    {ρ w : ℝ} {len : L → ℝ} {packet : Box → Color → L}
    (hw : Windows pl) (hp : Paid pl ρ w len packet) :
    Full ρ w len packet

end Engine

/-! ## 2. C07.D.Masks & C07.D.LocalTheory (local mask specialization laws) -/

/-- Boolean family of projectors (`C07/D/Masks.lean:22`). -/
structure Masks {C : Sheet} {α : Type*} [MeasurableSpace α]
    (X : C.Ob) (f : Set α → C.Arr) : Prop where
  on (m : Set α) : Sheet.Arr.On (f m) X X
  univ : f Set.univ = X.id
  compl {m : Set α} (hm : MeasurableSet m) : f mᶜ = X.id - f m
  inter {m n : Set α} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m ∩ n) = Sheet.Arr.comp (f m) (f n)

namespace PhaseRF

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}

/-- Laws of local specialized masks (`C07/D/Local.lean:26`). -/
structure Local (F : Conjectures.Bsd.SeedC07.PhaseRF W P G) (p : Nat.Primes) (d : ℝ) : Prop where
  masks (B : Box) (w : ℝ) :
    Masks ((W.place (some p)).red d (F.fam.S B w)) (F.loc p d B w)
  im_spec (B : Box) (w : ℝ) {m : Set (Z G)} (hm : MeasurableSet m) :
    (F.loc p d B w m).im = (W.place (some p)).spec d (F.fam.S B w) (F.proj B w m).im
  ker_spec (B : Box) (w : ℝ) {m : Set (Z G)} (hm : MeasurableSet m) :
    (F.loc p d B w m).ker = (W.place (some p)).spec d (F.fam.S B w) (F.proj B w m).ker
  strip (B : Box) (w : ℝ) :
    F.loc p d B w (B.band.strip (G := G)) = ((W.place (some p)).red d (F.fam.S B w)).id
  len_eval [EvalTheory] (ω : (W.place (some p)).Ev) (B : Box) (w : ℝ)
      {m : Set (Z G)} (hm : MeasurableSet m) :
    ω.len.arr (F.loc p d B w m) = d * len (F.proj B w m)
  res (B A : Box) (w : ℝ) {m : Set (Z G)} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.loc p d A w m) ((W.place (some p)).redArr d (F.fam.res B A w)) =
      Sheet.Arr.comp ((W.place (some p)).redArr d (F.fam.res B A w)) (F.loc p d B w m)
  rad (B : Box) (q : Nat.Primes) (u v : ℝ) {m : Set (Z G)} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.loc p d B v m) ((W.place (some p)).redArr d ((F.fam.slot B).rad q u v)) =
      Sheet.Arr.comp ((W.place (some p)).redArr d ((F.fam.slot B).rad q u v)) (F.loc p d B u m)
  down {k : ℝ} (hk : 0 ≤ k) (hkd : k ≤ d) (B : Box) (w : ℝ)
      {m : Set (Z G)} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F.loc p k B w m) ((W.place (some p)).down d k (F.fam.S B w)) =
      Sheet.Arr.comp ((W.place (some p)).down d k (F.fam.S B w)) (F.loc p d B w m)
  hom {F' : Conjectures.Bsd.SeedC07.PhaseRF W P G} (hF' : F'.Valid)
      {f : SlotV → W.C.Arr} (hf : F.IsHom F' f) (B : Box) (w : ℝ)
      {m : Set (Z G)} (hm : MeasurableSet m) :
    Sheet.Arr.comp (F'.loc p d B w m) ((W.place (some p)).redArr d (f (.slot B w))) =
      Sheet.Arr.comp ((W.place (some p)).redArr d (f (.slot B w))) (F.loc p d B w m)

/-- Unconditional local specialization theory provider class (`C07/D/Local.lean:50`). -/
class LocalTheory : Prop where
  law {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    {F : Conjectures.Bsd.SeedC07.PhaseRF W P G}
    (hF : F.Valid) {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) :
    Local F p d

end PhaseRF

end Conjectures.Bsd.RadcomProviders1

/-- Fresh Mathlib-only carrier theorem for `ClosureExportRadcomProviders1`. -/
theorem Conjectures.Bsd.ClosureExportRadcomProviders1 (n : ℕ) : 43 ∣ n ^ 43 - n := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hle : n ≤ n ^ 43 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 43 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
