import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

/-!
Wave 1 (part 1/2) of verbatim `OAI` signature port `ClosureShaInitialV2`
(carrier prime 619): `ScaleSeq`, `Scale`, `Scale.R`, `Trop.Defs`, and `NSA.StdPart`.

DEFEC-ANCHORED directly onto merged `Conjectures.Bsd.ShaAvArenaV2` and
`Conjectures.Bsd.ShaAvImpossibleV1` via `abbrev` / direct re-export:
- NEVER defines a second parallel `NSA.Obj`, `Hy`, `std`, `Arr`, `ProdObj`,
  `HFin`, `HMatrix`, `Script`, `WC`, `Square`, `Model`, or `Opening`.
- `idx`, `Qbits`, `QN` are definitionally equal to
  `ShaAvImpossibleV1.{scriptIdx, scriptQbits, scriptQN}`.
- Zero custom tactics, zero custom sugar, zero proof bloat.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{Scale,Coefficient,Residue,StdPart,Horizon,Saturation}.lean
- OAI/NumberTheory/RankCircuits/Trop/Defs.lean
- OAI/NumberTheory/RankCircuits/ScaleSeq.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W1

/-! ## 1. Direct Re-Exports of `ShaAvArenaV2.Growth` and `ShaAvArenaV2.NSA` -/

abbrev Grow {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.Grow g x y

abbrev Much {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.Much g x y

abbrev AlmostLE {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostLE g x y

abbrev AlmostEq {K : Type*} [Field K] [LinearOrder K] (g x y : K) : Prop :=
  Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostEq g x y

abbrev Obj := Conjectures.Bsd.ShaAvArenaV2.NSA.Obj
abbrev Hy := Conjectures.Bsd.ShaAvArenaV2.NSA.Hy
abbrev std {α : Type*} (a : α) : Hy α := Conjectures.Bsd.ShaAvArenaV2.NSA.std a
abbrev fixed (α : Type*) : Obj := Conjectures.Bsd.ShaAvArenaV2.NSA.fixed α
abbrev Arr := Conjectures.Bsd.ShaAvArenaV2.NSA.Arr
abbrev ProdObj := Conjectures.Bsd.ShaAvArenaV2.NSA.ProdObj
abbrev HEquiv := Conjectures.Bsd.ShaAvArenaV2.NSA.HEquiv
abbrev HPerm := Conjectures.Bsd.ShaAvArenaV2.NSA.HPerm
abbrev HFin := Conjectures.Bsd.ShaAvArenaV2.NSA.HFin
abbrev HMatrix := Conjectures.Bsd.ShaAvArenaV2.NSA.HMatrix
abbrev HIdx := Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx
abbrev hcard := Conjectures.Bsd.ShaAvArenaV2.NSA.hcard
abbrev IsHFinite := Conjectures.Bsd.ShaAvArenaV2.NSA.IsHFinite
abbrev HFinite := Conjectures.Bsd.ShaAvArenaV2.NSA.HFinite
abbrev IPred := Conjectures.Bsd.ShaAvArenaV2.NSA.IPred
abbrev Truth := Conjectures.Bsd.ShaAvArenaV2.NSA.Truth
abbrev GermKit := Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.G
abbrev germ := @Conjectures.Bsd.ShaAvArenaV2.NSA.germ
abbrev hyMap := @Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap
abbrev hyMap₂ := @Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap₂
abbrev hyPred := @Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred
abbrev hyPred₂ := @Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred₂

abbrev HNat : Obj.{0} := Conjectures.Bsd.ShaAvArenaV2.NSA.HNat
abbrev HInt : Obj.{0} := Conjectures.Bsd.ShaAvArenaV2.NSA.HInt
abbrev HReal : Obj.{0} := Conjectures.Bsd.ShaAvArenaV2.NSA.HReal
abbrev HComplex : Obj.{0} := Conjectures.Bsd.ShaAvArenaV2.NSA.HComplex

abbrev hnatToReal := Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal
abbrev hnatToInt := Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToInt
abbrev hintToReal := Conjectures.Bsd.ShaAvArenaV2.NSA.hintToReal
abbrev hlog := Conjectures.Bsd.ShaAvArenaV2.NSA.hlog
abbrev hexp := Conjectures.Bsd.ShaAvArenaV2.NSA.hexp
abbrev hsqrt := Conjectures.Bsd.ShaAvArenaV2.NSA.hsqrt
abbrev hnceil := Conjectures.Bsd.ShaAvArenaV2.NSA.hnceil

abbrev EmbedStd := Conjectures.Bsd.ShaAvArenaV2.NSA.EmbedStd
abbrev HasSt := @Conjectures.Bsd.ShaAvArenaV2.NSA.HasSt
abbrev sts := @Conjectures.Bsd.ShaAvArenaV2.NSA.sts

/-! ## 2. Horizon & Scale Index (defeq to `ShaAvImpossibleV1.script*`) -/

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1

/-- Hypernatural index parameter (defeq to `ShaAvImpossibleV1.scriptIdx`). -/
abbrev idx : Hy ℕ := scriptIdx

/-- Sparse horizon count parameter (verbatim `NSA.Horizon.horizonN`). -/
def horizonN : Hy ℕ :=
  germ Stage.first (fun s => max s.idx (horizonCount s.idx))

/-- Real-valued sparse horizon (verbatim `NSA.Scale.horizonH`). -/
def horizonH : Hy ℝ := hnatToReal horizonN

/-- Polynomial growth strictly below `horizonH` (verbatim `NSA.Scale.BelowHorizon`). -/
def BelowHorizon (x : Hy ℝ) : Prop := Much x 1 horizonH

/-! ## 3. Polynomial Scales and Residue Field (verbatim `NSA/Scale,Coefficient,Residue`) -/

private theorem grow_refl_hy {g x : Hy ℝ} : Grow g x x :=
  ⟨0, by simp⟩

private theorem grow_trans_hy {g x y z : Hy ℝ} (h1 : Grow g x y) (h2 : Grow g y z) :
    Grow g x z := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨n + m, ?_⟩
  rw [pow_add, mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hm (pow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _))

private theorem grow_change_base {x y : Hy ℝ} (h : Grow y x 1) {z : Hy ℝ} :
    Grow x z 1 → Grow y z 1 := by
  rintro ⟨m, hm⟩
  obtain ⟨n, hn⟩ := h
  change |x| ≤ max 2 |y| ^ n * |1| at hn
  change |z| ≤ max 2 |x| ^ m * |1| at hm
  rw [abs_one, mul_one] at hn hm
  have h1 : (1 : Hy ℝ) ≤ max 2 |y| := le_trans (by norm_num) (le_max_left _ _)
  have h2 : max 2 |x| ≤ max 2 |y| ^ max 1 n := by
    apply max_le
    · calc (2 : Hy ℝ) ≤ max 2 |y| := le_max_left _ _
        _ = max 2 |y| ^ 1 := (pow_one _).symm
        _ ≤ max 2 |y| ^ max 1 n := pow_le_pow_right₀ h1 (le_max_left _ _)
    · exact hn.trans (pow_le_pow_right₀ h1 (le_max_right _ _))
  refine ⟨max 1 n * m, ?_⟩
  rw [abs_one, mul_one, pow_mul]
  exact hm.trans (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _)) h2 m)

/-- Equivalence relation defining polynomial scale classes (verbatim `NSA.scaleSetoid`). -/
def scaleSetoid : Setoid (Hy ℝ) where
  r x y := Grow y x 1 ∧ Grow x y 1
  iseqv :=
    { refl := fun x =>
        ⟨⟨1, by rw [pow_one, abs_one, mul_one]; exact le_max_right _ _⟩,
         ⟨1, by rw [pow_one, abs_one, mul_one]; exact le_max_right _ _⟩⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 =>
        ⟨grow_change_base h2.1 h1.1, grow_change_base h1.2 h2.2⟩ }

/-- A polynomial scale strictly below `horizonH` (verbatim `NSA.Scale`). -/
structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

namespace Scale

open scoped Classical

private def std_hom_ring : ℝ →+* Hy ℝ where
  toFun := Conjectures.Bsd.ShaAvArenaV2.NSA.std
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := (hyMap₂_std (· + ·) a b).symm
  map_mul' a b := (hyMap₂_std (· * ·) a b).symm

private theorem below_two : BelowHorizon (2 : Hy ℝ) := by
  intro ⟨n, hn⟩
  rw [abs_one, mul_one, show |(2 : Hy ℝ)| = 2 by norm_num, max_eq_right le_rfl] at hn
  have hgt : Conjectures.Bsd.ShaAvArenaV2.NSA.std ((2 ^ n : ℕ) : ℝ) < horizonH := by
    have hmem : ∀ᶠ s in (base Stage.first), 2 ^ n < max s.idx (horizonCount s.idx) := by
      have hw : ∀ᶠ w : ShelfModel.World in ShelfModel.full,
          2 ^ n + 1 ≤ (trim Stage.first w).idx :=
        (ShelfModel.idx_ge (fun _ => 2 ^ n + 1)).mono fun w hw => hw
      exact hw.mono fun _ hs =>
        lt_of_lt_of_le (Nat.lt_succ_self (2 ^ n)) (hs.trans (le_max_left _ _))
    rw [← Conjectures.Bsd.ShaAvArenaV2.NSA.germ_const Stage.first ((2 ^ n : ℕ) : ℝ),
        horizonH, horizonN]
    change Conjectures.Bsd.ShaAvArenaV2.NSA.germ Stage.first (fun _ => ((2 ^ n : ℕ) : ℝ)) <
      Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap (fun k : ℕ => (k : ℝ))
        (Conjectures.Bsd.ShaAvArenaV2.NSA.germ Stage.first (fun s => max s.idx (horizonCount s.idx)))
    rw [Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap_germ]
    exact (Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred₂_iff (· < ·)).mpr
      (hmem.mono fun _ hi => by exact_mod_cast hi)
  have hcast : Conjectures.Bsd.ShaAvArenaV2.NSA.std ((2 ^ n : ℕ) : ℝ) = (2 : Hy ℝ) ^ n := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact map_pow std_hom_ring (2 : ℝ) n
  rw [hcast] at hgt
  exact hgt.not_ge ((le_abs_self horizonH).trans hn)

/-- Construct a `Scale` from a hyperreal strictly below `horizonH` (verbatim `NSA.Scale.of`). -/
def of (x : Hy ℝ) (h : BelowHorizon x) : Scale :=
  ⟨Quotient.mk scaleSetoid x, by
    let y := (Quotient.mk scaleSetoid x).out
    have r : scaleSetoid.r y x := Quotient.exact (Quotient.out_eq (Quotient.mk scaleSetoid x))
    intro hy
    exact h (grow_change_base r.1 hy)⟩

instance : Bot Scale := ⟨of 2 below_two⟩

/-- Representative hyperreal `≥ 2` of a scale (verbatim `NSA.Scale.v`). -/
def v (G : Scale) : Hy ℝ :=
  if G = ⊥ then 2 else max 2 |G.cls.out|

/-- Moderate elements at scale `G` (verbatim `NSA.Scale.Mod`). -/
def Mod (G : Scale) (x : Hy ℝ) : Prop := Grow G.v x 1

/-- Infinitesimal elements at scale `G` (verbatim `NSA.Scale.Tiny`). -/
def Tiny (G : Scale) (x : Hy ℝ) : Prop := Much G.v x 1

instance : LE Scale := ⟨fun G H => Grow H.v G.v 1⟩
instance : LT Scale := ⟨fun G H => Much G.v 1 H.v⟩

def IsModField (G : Scale) (K : Subfield (Hy ℝ)) : Prop := ∀ x ∈ K, G.Mod x

private theorem std_grow_one (x : ℝ) : Grow (2 : Hy ℝ) (std x) 1 := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rw [abs_one, mul_one, show |(2 : Hy ℝ)| = 2 by norm_num, max_eq_right le_rfl]
  have h1 : |Conjectures.Bsd.ShaAvArenaV2.NSA.std x| =
      Conjectures.Bsd.ShaAvArenaV2.NSA.std |x| := by
    rcases le_total 0 x with hx | hx
    · have hsx : (0 : Hy ℝ) ≤ Conjectures.Bsd.ShaAvArenaV2.NSA.std x :=
        std_strictMono.monotone hx
      rw [abs_of_nonneg hx, abs_of_nonneg hsx]
    · have hsx : Conjectures.Bsd.ShaAvArenaV2.NSA.std x ≤ (0 : Hy ℝ) :=
        std_strictMono.monotone hx
      rw [abs_of_nonpos hx, abs_of_nonpos hsx]
      exact (map_neg std_hom_ring x).symm
  have h2 : (2 : Hy ℝ) ^ n = Conjectures.Bsd.ShaAvArenaV2.NSA.std ((2 : ℝ) ^ n) :=
    (map_pow std_hom_ring (2 : ℝ) n).symm
  rw [h1, h2]
  exact std_strictMono.monotone h.le

private theorem v_two_le (G : Scale) : (2 : Hy ℝ) ≤ G.v := by
  unfold v
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem mod_of_std (G : Scale) (x : ℝ) : G.Mod (std x) := by
  obtain ⟨n, hn⟩ := std_grow_one x
  change |std x| ≤ max 2 |(2 : Hy ℝ)| ^ n * |1| at hn
  rw [abs_one, mul_one, show |(2 : Hy ℝ)| = 2 by norm_num, max_eq_right le_rfl] at hn
  refine ⟨n, ?_⟩
  change |std x| ≤ max 2 |G.v| ^ n * |1|
  rw [abs_one, mul_one]
  have hle : (2 : Hy ℝ) ≤ max 2 |G.v| := le_max_left _ _
  exact hn.trans (pow_le_pow_left₀ (by norm_num) hle n)

/-- Maximal moderate subfield representing the residue field at scale `G`
(verbatim `NSA.Scale.coefficientChoice` / `coefficient`, using `Classical.indefiniteDescription`). -/
def coefficientChoice (G : Scale) :
    {K : Subfield (Hy ℝ) //
      std_hom_ring.fieldRange ≤ K ∧
      Maximal G.IsModField K} := by
  apply Classical.indefiniteDescription
  refine zorn_le_nonempty₀ {K : Subfield (Hy ℝ) | G.IsModField K} ?_ _ ?_
  · intro c hc hchain K hK
    have : Nonempty c := ⟨⟨K, hK⟩⟩
    refine ⟨⨆ x : c, x.val, ?_, fun x hx => le_iSup (fun y : c => y.val) ⟨x, hx⟩⟩
    intro x hx
    obtain ⟨L, hL⟩ := (Subfield.mem_iSup_of_directed hchain.directedOn.directed_val).mp hx
    exact hc L.2 x hL
  · rintro _ ⟨x, rfl⟩
    exact mod_of_std G x

/-- Residue coefficient subfield inside `Hy ℝ` (verbatim `NSA.Scale.coefficient`). -/
def coefficient (G : Scale) : Subfield (Hy ℝ) := G.coefficientChoice.val

/-- Residue field at scale `G` (verbatim `NSA.Scale.R`). -/
def R (G : Scale) := ↥G.coefficient

instance (G : Scale) : Field G.R := inferInstanceAs (Field ↥G.coefficient)
instance (G : Scale) : LinearOrder G.R := inferInstanceAs (LinearOrder ↥G.coefficient)
instance (G : Scale) : IsStrictOrderedRing G.R := inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)
instance (G : Scale) : Inhabited G.R := ⟨0⟩

/-- Inclusion of `G.R` into `Hy ℝ` (verbatim `NSA.Scale.R.val`). -/
def R.val {G : Scale} (x : G.R) : Hy ℝ := Subtype.val x

/-- Standard embedding of `ℝ` into `G.R` (verbatim `NSA.Scale.ofReal`). -/
def ofReal (G : Scale) (x : ℝ) : G.R :=
  ⟨std x, G.coefficientChoice.property.1 ⟨x, rfl⟩⟩

/-- Smallness of an internal object relative to scale `G` (verbatim `NSA.Scale.Small`). -/
def Small (G : Scale) (I : Obj.{0}) : Prop :=
  IsHFinite I ∧ G.Mod (hnatToReal (hcard I))

/-- Mod-equivalence at scale `G` (verbatim `Trop` `=ₐ[G.v]`). -/
def EqMod (G : Scale) (x y : Hy ℝ) : Prop := AlmostEq G.v x y

/-- Approximate inequality at scale `G` (verbatim `Trop` `≤ₐ[G.v]`). -/
def LeMod (G : Scale) (x y : Hy ℝ) : Prop := AlmostLE G.v x y

end Scale

/-! ## 4. Hyperfinite Scale Sequence (verbatim `RankCircuits.ScaleSeq`, defeq to `scriptQ*`) -/

namespace ScaleSeq

/-- Bit length sequence (defeq to `ShaAvImpossibleV1.scriptQbits`). -/
abbrev Qbits (i : ℕ) : Hy ℕ := scriptQbits i

/-- Dyadic scale sequence (defeq to `ShaAvImpossibleV1.scriptQN`). -/
abbrev QN (i : ℕ) : Hy ℕ := scriptQN i

/-- Real-valued dyadic scale sequence (verbatim `ScaleSeq.Q`). -/
abbrev Q (i : ℕ) : Hy ℝ := hnatToReal (QN i)

/-- Pre-rounding log of the sparse horizon (verbatim `ScaleSeq.logHorizonCore`). -/
def logHorizonCore : Hy ℝ :=
  hexp ((57 / 100000 : Hy ℝ) * hlog (Q 510000000))

/-- Log scale chain (verbatim `ScaleSeq.chainLog`). -/
def chainLog (i : ℕ) : Hy ℝ := hlog (Q i)

/-- Slack & cloud sequences (defeq to `ShaAvImpossibleV1.scriptSlack/scriptCloud`). -/
abbrev Slack (i : ℕ) : Hy ℝ := scriptSlack i
abbrev Cloud (i : ℕ) : Hy ℝ := scriptCloud i

end ScaleSeq

end Conjectures.Bsd.ShaInitialV2.W1
