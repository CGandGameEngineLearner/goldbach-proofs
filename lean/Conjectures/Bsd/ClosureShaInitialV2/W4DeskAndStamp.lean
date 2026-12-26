import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W4AnchorMap

/-!
p619 W4 Part 1 (`W1`-only ready, zero `W2`/`W3` deps, zero custom sugar,
100 percent pure-germ expansion of `★(...)` onto `ShaAvArenaV2.NSA` + `W1`!).

Verbatim pure-signature port of:
1. `OAI.NumberTheory.RankCircuits.Frames.Size`
2. `OAI.NumberTheory.RankCircuits.DeskTheory.Band` (anchored onto `ShaAvImpossibleV1.Band`)
3. `OAI.NumberTheory.RankCircuits.Square.Stamp` (anchored onto `ShaAvImpossibleV1.Stamp`)
4. `OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder` (`PartialOrder Slot`)
5. `OAI.NumberTheory.RankCircuits.NSA.HZMod` (pure-germ `ZMod` object via `GermKit`)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W4

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

/-! ## 1. `RankCircuits.Frames.Size` (verbatim) -/

namespace Frames

def radius (d : ℕ) : ℕ := ((8 * d ^ 4) ^ Nat.clog 2 d) * (2048 * (2 * d + 6))

theorem radius_pos {d : ℕ} (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

def bins (d : ℕ) : ℕ := 2 * radius d * 256 ^ d + 1

def length (d : ℕ) : ℕ := (bins d ^ (d * d)) ^ 2 * 256 ^ d

theorem length_pos (d : ℕ) : 0 < length d := by unfold length bins; positivity

end Frames

/-! ## 2. `RankCircuits.DeskTheory.Band` (anchored onto `ShaAvImpossibleV1.Band`) -/

namespace BandExt

variable (I J : Band)

def region (I : Band) : Set ℝ := Set.Ioo I.a I.b

def Inside (I J : Band) : Prop := J.a < I.a ∧ I.b < J.b

def ell (I : Band) : ℝ := Real.log (I.b / I.a)

def mu (I : Band) : ℝ := I.a⁻¹ - I.b⁻¹

theorem ell_pos : 0 < ell I :=
  Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem mu_pos : 0 < mu I :=
  sub_pos.mpr ((inv_lt_inv₀ (I.pos.trans I.lt) I.pos).mpr I.lt)

theorem ell_eq : ell I = Real.log I.b - Real.log I.a :=
  Real.log_div (I.pos.trans I.lt).ne' I.pos.ne'

def scale (I : Band) (t : ℝ) : Band :=
  if h : 0 < t then
    ⟨t * I.a, t * I.b, mul_pos h I.pos, mul_lt_mul_of_pos_left I.lt h⟩
  else I

theorem a_scale {t : ℝ} (h : 0 < t) : (scale I t).a = t * I.a := by
  rw [scale, dite_eq_left h]

theorem b_scale {t : ℝ} (h : 0 < t) : (scale I t).b = t * I.b := by
  rw [scale, dite_eq_left h]

theorem ell_scale {t : ℝ} (h : 0 < t) : ell (scale I t) = ell I := by
  rw [ell, ell, b_scale _ h, a_scale _ h, mul_div_mul_left _ _ h.ne']

theorem mu_scale {t : ℝ} (h : 0 < t) : mu (scale I t) = mu I / t := by
  rw [mu, mu, b_scale _ h, a_scale _ h, mul_inv_rev, mul_inv_rev, ← sub_mul, ← div_eq_mul_inv]

def Subset (I J : Band) : Prop := ∀ ⦃x : ℝ⦄, x ∈ region I → x ∈ region J

theorem subset_iff {I J : Band} : Subset I J ↔ J.a ≤ I.a ∧ I.b ≤ J.b :=
  Set.Ioo_subset_Ioo_iff I.lt

end BandExt

/-! ## 3. `RankCircuits.Square.Stamp` + `Rectangle.SlotOrder` (pure-germ, anchored onto `Stamp`) -/

def stampM (s : Stamp) (n : ℕ) : ℕ := ⌈(n : ℝ) * s.t⌉₊

def stampLe (s v : Stamp) : Prop := BandExt.Subset s.toBand v.toBand ∧ s.t ≤ v.t

instance instInhabitedStamp : Inhabited Stamp :=
  ⟨⟨⟨1, 2, by norm_num, by norm_num⟩, 1, by norm_num, by norm_num⟩⟩

/-- Internal band (verbatim `HB := Hy Band`). -/
abbrev HB := Hy Band

namespace HB

def a (I : HB) : Hy ℝ := hyMap ShaAvImpossibleV1.Band.a I
def b (I : HB) : Hy ℝ := hyMap ShaAvImpossibleV1.Band.b I
def ell (I : HB) : Hy ℝ := hyMap BandExt.ell I

def mem (I : HB) (x : Hy ℝ) : Prop := hyPred₂ (fun (u : Band) (r : ℝ) => r ∈ BandExt.region u) I x
def sub (I J : HB) : Prop := hyPred₂ BandExt.Subset I J

instance : Membership (Hy ℝ) HB := ⟨fun I x => mem I x⟩
instance : HasSubset HB := ⟨sub⟩

def scale (I : HB) (c : Hy ℝ) : HB := hyMap₂ BandExt.scale I c

def Apart (I J : HB) : Prop := b I ≤ a J ∨ b J ≤ a I

theorem hy_single' {α : Type} (x : Hy α) :
    ∃ (j : ShelfModel.Stage) (xv : Sample → α), x = germ j xv := by
  obtain ⟨j, xv, hx⟩ := hy_single_germ x; exact ⟨j, xv, hx.symm⟩

theorem hy_pair' {α β : Type} (x : Hy α) (y : Hy β) :
    ∃ (j : ShelfModel.Stage) (xv : Sample → α) (yv : Sample → β),
      x = germ j xv ∧ y = germ j yv := by
  obtain ⟨j, xv, yv, hx, hy⟩ := hy_pair_germ x y; exact ⟨j, xv, yv, hx.symm, hy.symm⟩

theorem ext {I J : HB} (ha : a I = a J) (hb : b I = b J) : I = J := by
  obtain ⟨j, iv, jv, hi, hj⟩ := hy_pair' I J
  rw [hi, hj] at ha hb ⊢
  change hyMap ShaAvImpossibleV1.Band.a (germ j iv) = hyMap ShaAvImpossibleV1.Band.a (germ j jv) at ha
  change hyMap ShaAvImpossibleV1.Band.b (germ j iv) = hyMap ShaAvImpossibleV1.Band.b (germ j jv) at hb
  rw [hyMap_germ, hyMap_germ, germ_eq] at ha hb
  refine germ_eq.mpr ((ha.and hb).mono fun k ⟨ea, eb⟩ => ?_)
  cases h1 : iv k; cases h2 : jv k; simp only [h1, h2] at ea eb; subst ea; subst eb; rfl

theorem a_pos (I : HB) : (0 : Hy ℝ) < a I := by
  obtain ⟨j, iv, hi⟩ := hy_single' I
  rw [hi, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
  change germ j _ < hyMap ShaAvImpossibleV1.Band.a (germ j iv)
  rw [hyMap_germ]
  exact (hyPred₂_iff (· < ·)).mpr (Filter.Eventually.of_forall fun k => (iv k).pos)

theorem lt (I : HB) : a I < b I := by
  obtain ⟨j, iv, hi⟩ := hy_single' I
  rw [hi]
  change hyMap ShaAvImpossibleV1.Band.a (germ j iv) < hyMap ShaAvImpossibleV1.Band.b (germ j iv)
  rw [hyMap_germ, hyMap_germ]
  exact (hyPred₂_iff (· < ·)).mpr (Filter.Eventually.of_forall fun k => (iv k).lt)

theorem b_pos (I : HB) : (0 : Hy ℝ) < b I := (HB.a_pos I).trans (HB.lt I)

theorem ell_pos (I : HB) : (0 : Hy ℝ) < ell I := by
  obtain ⟨j, iv, hi⟩ := hy_single' I
  rw [hi, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
  change germ j _ < hyMap BandExt.ell (germ j iv)
  rw [hyMap_germ]
  exact (hyPred₂_iff (· < ·)).mpr (Filter.Eventually.of_forall fun k => BandExt.ell_pos (iv k))

theorem subset_iff {I J : HB} : I ⊆ J ↔ a J ≤ a I ∧ b I ≤ b J := by
  obtain ⟨j, iv, jv, hi, hj⟩ := hy_pair' I J
  rw [hi, hj]
  change hyPred₂ BandExt.Subset (germ j iv) (germ j jv) ↔
    hyMap ShaAvImpossibleV1.Band.a (germ j jv) ≤ hyMap ShaAvImpossibleV1.Band.a (germ j iv) ∧
    hyMap ShaAvImpossibleV1.Band.b (germ j iv) ≤ hyMap ShaAvImpossibleV1.Band.b (germ j jv)
  rw [hyMap_germ, hyMap_germ, hyMap_germ, hyMap_germ]
  change hyPred₂ BandExt.Subset (germ j _) (germ j _) ↔
    hyPred₂ (· ≤ ·) (germ j _) (germ j _) ∧ hyPred₂ (· ≤ ·) (germ j _) (germ j _)
  simp only [hyPred₂_iff]
  constructor
  · intro h
    exact ⟨h.mono fun k hk => (BandExt.subset_iff.mp hk).1,
           h.mono fun k hk => (BandExt.subset_iff.mp hk).2⟩
  · rintro ⟨ha, hb⟩
    exact (ha.and hb).mono fun k ⟨ea, eb⟩ => BandExt.subset_iff.mpr ⟨ea, eb⟩

end HB

/-- Internal slot (verbatim `Slot := Hy Stamp`). -/
abbrev Slot := Hy Stamp

namespace Slot

def I (s : Slot) : HB := hyMap ShaAvImpossibleV1.Stamp.toBand s
def t (s : Slot) : Hy ℝ := hyMap ShaAvImpossibleV1.Stamp.t s
abbrev a (s : Slot) : Hy ℝ := HB.a (I s)
abbrev b (s : Slot) : Hy ℝ := HB.b (I s)
abbrev ell (s : Slot) : Hy ℝ := HB.ell (I s)

def mu (s : Slot) : Hy ℝ := t s * ell s
def nu (s : Slot) : Hy ℝ := t s * ((a s)⁻¹ - (b s)⁻¹)
def m (s : Slot) (n : Hy ℕ) : Hy ℕ := hyMap₂ stampM s n

instance : LE Slot := ⟨fun s v => hyPred₂ stampLe s v⟩
instance : LT Slot := ⟨fun s v => hyPred₂ (fun x y => stampLe x y ∧ ¬ stampLe y x) s v⟩
instance : Inhabited Slot := ⟨std default⟩

def Apart (s v : Slot) : Prop := HB.Apart (I s) (I v)

def Mod (g : W1.Scale) (s : Slot) : Prop := g.Mod (a s) ∧ g.Mod (a s)⁻¹ ∧ g.Mod (t s)
def Good (g : W1.Scale) (s : Slot) : Prop := Mod g s ∧ g.Mod (t s)⁻¹ ∧ g.Mod (ell s)⁻¹

def self (s : Slot) : Hy ℝ := t s * nu s * hlog (2 / ell s)

theorem ext {s u : Slot} (h : I s = I u) (e : t s = t u) : s = u := by
  obtain ⟨j, sv, uv, hs, hu⟩ := HB.hy_pair' s u
  rw [hs, hu] at h e ⊢
  change hyMap ShaAvImpossibleV1.Stamp.toBand (germ j sv) = hyMap ShaAvImpossibleV1.Stamp.toBand (germ j uv) at h
  change hyMap ShaAvImpossibleV1.Stamp.t (germ j sv) = hyMap ShaAvImpossibleV1.Stamp.t (germ j uv) at e
  rw [hyMap_germ, hyMap_germ, germ_eq] at h e
  refine germ_eq.mpr ((h.and e).mono fun k ⟨eh, ee⟩ => ?_)
  cases h1 : sv k; cases h2 : uv k; simp only [h1, h2] at eh ee; subst eh; subst ee; rfl

theorem le_def (s v : Slot) : s ≤ v ↔ I s ⊆ I v ∧ t s ≤ t v := by
  obtain ⟨j, sv, vv, hs, hv⟩ := HB.hy_pair' s v
  rw [hs, hv]
  change hyPred₂ stampLe (germ j sv) (germ j vv) ↔
    hyPred₂ BandExt.Subset (hyMap ShaAvImpossibleV1.Stamp.toBand (germ j sv)) (hyMap ShaAvImpossibleV1.Stamp.toBand (germ j vv)) ∧
    hyMap ShaAvImpossibleV1.Stamp.t (germ j sv) ≤ hyMap ShaAvImpossibleV1.Stamp.t (germ j vv)
  rw [hyMap_germ, hyMap_germ, hyMap_germ, hyMap_germ]
  change hyPred₂ stampLe (germ j _) (germ j _) ↔
    hyPred₂ BandExt.Subset (germ j _) (germ j _) ∧ hyPred₂ (· ≤ ·) (germ j _) (germ j _)
  simp only [hyPred₂_iff]
  exact ⟨fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩,
         fun ⟨h1, h2⟩ => (h1.and h2).mono fun _ hk => hk⟩

instance instPartialOrderSlot : PartialOrder Slot where
  lt_iff_le_not_ge s v := by
    obtain ⟨j, sv, vv, hs, hv⟩ := HB.hy_pair' s v
    rw [hs, hv]
    change hyPred₂ (fun x y => stampLe x y ∧ ¬ stampLe y x) (germ j sv) (germ j vv) ↔
      hyPred₂ stampLe (germ j sv) (germ j vv) ∧ ¬ hyPred₂ stampLe (germ j vv) (germ j sv)
    rw [hyPred₂_iff, hyPred₂_iff, hyPred₂_iff]
    constructor
    · intro h
      refine ⟨h.mono fun _ hk => hk.1, fun hge => ?_⟩
      have hemp := (h.and hge).mono fun _ ⟨h1, h2⟩ => h1.2 h2
      exact absurd hemp (by
        intro hf
        have := hf.exists
        obtain ⟨_, hk⟩ := this
        exact hk)
    · rintro ⟨hle, hnge⟩
      -- In an ultrafilter base, ¬(∀ᶠ k, P k) implies ∀ᶠ k, ¬ P k; use base_mem_or_compl
      have hnot : ∀ᶠ k in base j, ¬ stampLe (vv k) (sv k) := by
        rcases (uf.map (trim j)).mem_or_compl_mem {k | stampLe (vv k) (sv k)} with hm | hc
        · exact (hnge hm).elim
        · exact hc
      exact (hle.and hnot).mono fun _ hk => hk
  le_refl s := by
    rw [le_def, HB.subset_iff]
    exact ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩
  le_trans s v u h g := by
    rw [le_def, HB.subset_iff] at h g ⊢
    exact ⟨⟨g.1.1.trans h.1.1, h.1.2.trans g.1.2⟩, h.2.trans g.2⟩
  le_antisymm s v h g := by
    rw [le_def, HB.subset_iff] at h g
    exact ext (HB.ext (g.1.1.antisymm h.1.1) (h.1.2.antisymm g.1.2)) (h.2.antisymm g.2)

theorem t_pos (s : Slot) : (0 : Hy ℝ) < t s := by
  obtain ⟨j, sv, hs⟩ := HB.hy_single' s
  rw [hs, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const j 0).symm]
  change germ j _ < hyMap ShaAvImpossibleV1.Stamp.t (germ j sv)
  rw [hyMap_germ]
  exact (hyPred₂_iff (· < ·)).mpr (Filter.Eventually.of_forall fun k => (sv k).t_pos)

theorem a_pos (s : Slot) : (0 : Hy ℝ) < a s := HB.a_pos (I s)
theorem b_pos (s : Slot) : (0 : Hy ℝ) < b s := HB.b_pos (I s)
theorem lt (s : Slot) : a s < b s := HB.lt (I s)
theorem ell_pos (s : Slot) : (0 : Hy ℝ) < ell s := HB.ell_pos (I s)

theorem b_le (s : Slot) : b s ≤ 2 * a s := by
  obtain ⟨j, sv, hs⟩ := HB.hy_single' s
  rw [hs]
  change hyMap ShaAvImpossibleV1.Band.b (hyMap ShaAvImpossibleV1.Stamp.toBand (germ j sv)) ≤
    (2 : Hy ℝ) * hyMap ShaAvImpossibleV1.Band.a (hyMap ShaAvImpossibleV1.Stamp.toBand (germ j sv))
  rw [hyMap_germ, hyMap_germ]
  rw [two_mul, hyMap_germ]
  have hadd : germ j (fun k => (sv k).a) + germ j (fun k => (sv k).a) =
      germ j (fun k => 2 * (sv k).a) := by
    change hyMap₂ (· + ·) (germ j _) (germ j _) = _
    rw [hyMap₂_germ]; exact germ_eq.mpr (Filter.Eventually.of_forall fun k => (two_mul _).symm)
  rw [hadd]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Filter.Eventually.of_forall fun k => (sv k).b_le)

end Slot

/-! ## 4. `RankCircuits.NSA.HZMod` (pure-germ `ZMod` object via `GermKit`) -/

def HZMod (n : Hy ℕ) : Obj.{0} :=
  (Equiv.ofBijective (@image Type) (image_bijective Type)).symm
    (GermKit.G.map (fun m : ℕ => (ZMod m : Type)) (germEquiv ℕ n))

end Conjectures.Bsd.ShaInitialV2.W4
