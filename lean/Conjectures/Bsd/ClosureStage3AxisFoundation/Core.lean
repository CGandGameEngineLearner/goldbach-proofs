import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega.FrozenTargets
import Conjectures.Bsd.ClosureBridgeUpperMega.FrozenTargets
import Conjectures.Bsd.ClosureLowShortBridge
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Bsd.PortC15TrackIndependent
import Conjectures.Bsd.NonvanishingRational
import Conjectures.Bsd.OrderFiniteRational
import Conjectures.Bsd.RankOfIndependentRational
import Conjectures.Bsd.LfunctionRational
import Conjectures.Bsd.EulerProductRational
import Conjectures.Bsd.BridgeLowerTrackToLowerRational
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Endpoint
import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Bsd.ClosureMegaBackApi
import Conjectures.Bsd.ClosureP02DomChargeSpec
import Conjectures.Bsd.ClosureMegaEndpointFactor
import Conjectures.Bsd.ClosureMegaEndpointSlope
import Conjectures.Bsd.WavebC14BackRules.H

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Clean Stage 3 direct-inline fasttrack for `L-bsd-rank-lower-independent-rational`
and `L-bsd-rank-lower-rational` (plus `WeakBSD` endgame stitch).

The rank statements use only the curve and order reduction.

Adapted from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/BSD/{RADCOM/ShortBridge,WeakBSD}.lean`) and `C18` templates (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.LowerDirectFasttrack

open Conjectures.Bsd
open Conjectures.Bsd.BridgeLowerMega

/-- Verbatim frozen statement of `L-bsd-rank-lower-independent-rational`
(`SHA256 = 64b8e37daf87e6150458286492dd9af1ebe6666a9a500d19c5a4daac3df02d90`). -/
def RankLowerIndependentRationalProp : Prop := by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0

/-- Verbatim frozen statement of `L-bsd-rank-lower-rational`
(`SHA256 = 4eaf28eb5281e62b1dc44f2fe8747e51a4a8d3838f56e76df00f08783a364383`). -/
def RankLowerRationalProp : Prop :=
  BridgeLowerMega.RankLowerRational

/-- Verbatim frozen statement of Stage 2 `L-bsd-rank-upper-rational` (explicit parameter
until Stage 2 merges). -/
def RankUpperRationalProp : Prop :=
  BridgeUpperMega.Frozen.RankUpperRational

/-- Verbatim frozen statement of Stage 2 `L-bsd-rank-upper-core-rational`. -/
def RankUpperCoreRationalProp : Prop := by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) → pointRank E ≤ (a : Cardinal)

/-- Verbatim frozen statement of `L-millennium-weak-bsd-rational`. -/
def WeakBsdRationalProp : Prop := by
  classical
  exact
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, Meromorphic L ∧
        (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Definitional check that `RankLowerRationalProp` matches the exact frozen text. -/
example : RankLowerRationalProp = (by
  classical
  exact
    let localFactor : (E : WeierstrassCurve.Affine ℚ) → ℂ → Nat.Primes → ℂ :=
      fun E s p =>
        letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
        let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
        (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsLFunction : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
    let pointRank : WeierstrassCurve.Affine ℚ → Cardinal.{0} :=
      fun E => Module.rank ℤ E.Point
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 → (m : Cardinal) ≤ pointRank E) := rfl

/-- Endpoint point family on `SeedEC.Curve`, before short-model equivalence. -/
def SeedPoints : Prop :=
  ∀ (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ), 0 < k → HasOrder a b k →
    ∃ P : Fin k → (⟨a, b, h⟩ : SeedEC.Curve).Point ℚ,
      ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0

/-- Transport `SeedPoints` across `SeedEC.Curve.pointEquiv`. -/
theorem shortOfSeed (points : SeedPoints) : SpineLowerShort := by
  intro a b h k hk ord
  obtain ⟨P, free⟩ := points a b h k hk ord
  let e := SeedEC.Curve.pointEquiv ⟨a, b, h⟩ ℚ
  refine ⟨fun i => e (P i), fun v hv => ?_⟩
  apply free v
  apply e.injective
  simp only [map_sum, map_zsmul, map_zero]
  exact hv

/-- Convert `PortShortTrackData` directly to `SpineLowerShort` without `C06Stage`. -/
theorem shortOfTrack (data : PortShortTrackData) : SpineLowerShort := by
  intro a b h k hk ord
  obtain ⟨R, c, pos, large, P, C, B, bound⟩ := data a b h k hk ord
  exact ⟨P, PortC15TrackIndependent _ k hk R c pos large P C B bound⟩

private theorem finiteOrder (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : IsLFunctionAffine E L) :
    ∃ k : ℕ, analyticOrderAt L 1 = (k : ℕ∞) :=
  OrderFiniteRational L hL.1 ⟨3, NonvanishingRational E L hL 3 (by norm_num)⟩

/-- Direct proof of `L-bsd-rank-lower-independent-rational` from `SpineLowerShort`
using the finite-order and short-model bridge. -/
theorem independentOfShort (short : SpineLowerShort) : RankLowerIndependentRationalProp := by
  intro E hE L hL m hm
  by_cases m0 : m = 0
  · subst m
    exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨k, ord⟩ := finiteOrder E L hL
  rw [ord, ENat.natCast_le_natCast] at hm
  obtain ⟨a, b, good, c, hc⟩ := ClosureLowShortBridge.1 E hE
  have pts := short a b good k (lt_of_lt_of_le (Nat.pos_of_ne_zero m0) hm)
    ⟨E, hE, c, hc, L, hL, ord⟩
  change c • E = weier a b at hc
  rw [← hc] at pts
  obtain ⟨P, free⟩ := pts
  have hp : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr
    fun v hv i => congrFun (free v hv) i
  let f := (ChangePoints.hom E c).toIntLinearMap
  have hq := (hp.comp _ (Fin.castLE_injective hm)).map' f
    (LinearMap.ker_eq_bot.mpr (ChangePoints.inj E c))
  refine ⟨f ∘ (P ∘ Fin.castLE hm), fun v hv => ?_⟩
  obtain ⟨n, hn, hz⟩ := hv.exists_nsmul_eq_zero
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  funext i
  apply (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hq
    (fun j => (n : ℤ) * v j) ?_ i)).resolve_left hn'
  rw [← Nat.cast_smul_eq_nsmul ℤ, Finset.smul_sum] at hz
  simpa only [mul_smul] using hz

theorem independentOfTrack (data : PortShortTrackData) : RankLowerIndependentRationalProp :=
  independentOfShort (shortOfTrack data)

theorem independentOfSeed (points : SeedPoints) : RankLowerIndependentRationalProp :=
  independentOfShort (shortOfSeed points)

/-- Direct proof of `L-bsd-rank-lower-rational` from `L-bsd-rank-lower-independent-rational`. -/
theorem lowerOfIndependent (indep : RankLowerIndependentRationalProp) : RankLowerRationalProp := by
  intro E _ L hL m hm
  obtain ⟨P, free⟩ := indep E L hL m hm
  exact RankOfIndependentRational E m P free

theorem lowerOfShort (short : SpineLowerShort) : RankLowerRationalProp :=
  lowerOfIndependent (independentOfShort short)

theorem lowerOfTrack (data : PortShortTrackData) : RankLowerRationalProp :=
  lowerOfShort (shortOfTrack data)

theorem lowerOfSeed (points : SeedPoints) : RankLowerRationalProp :=
  lowerOfShort (shortOfSeed points)

/-- Stage 2 → Stage 3 bridge taking frozen `RankUpperRational` explicitly (zero `C06Stage`). -/
theorem lowerOfUpperAndTrack (upper : RankUpperRationalProp) (data : PortShortTrackData) :
    SpineLowerShort ∧ RankLowerRationalProp :=
  BridgeLowerTrackToLowerRational upper data

/-- Exact Stage 2 → Stage 3 Weak BSD closure from `RankUpperCoreRational` + `RankLowerRational`. -/
theorem weakBsdOfUpperAndLower (upper : RankUpperCoreRationalProp) (lower : RankLowerRationalProp) :
    WeakBsdRationalProp := by
  intro E _
  obtain ⟨L, hL, _⟩ := LfunctionRational E
  obtain ⟨a, ha⟩ := finiteOrder E L hL
  have hle : Module.rank ℤ E.Point ≤ (a : Cardinal) := upper E L hL a ha
  have hge : (a : Cardinal) ≤ Module.rank ℤ E.Point := lower E L hL a ha.ge
  have hf := Module.finrank_eq_of_rank_eq (le_antisymm hle hge)
  refine ⟨L, fun z => (hL.1.analyticAt z).meromorphicAt, ?_, ?_⟩
  · intro s hs
    exact (hL.2 s hs).unique (EulerProductRational E s hs)
  · rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast, hf]
    rfl

theorem weakBsdOfUpperAndShort (upper : RankUpperCoreRationalProp) (short : SpineLowerShort) :
    WeakBsdRationalProp :=
  weakBsdOfUpperAndLower upper (lowerOfShort short)

theorem weakBsdOfUpperAndTrack (upper : RankUpperCoreRationalProp) (data : PortShortTrackData) :
    WeakBsdRationalProp :=
  weakBsdOfUpperAndLower upper (lowerOfTrack data)

end Conjectures.Bsd.LowerDirectFasttrack
end

/-!
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
BSD/RADCOM/{Mix/Frame,C15/StageProof,C15/Endpoint/Combine}.lean (Apache-2.0).
Use the merged coordinate maps. The fourth auxiliary coordinate may itself
be a marker, so reserve separate ranges for the five rows of posts.
-/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix

variable {a : ℕ}

/-- Five posts per direction. Row zero retains the original marker. -/
def post (n : Fin 5) (i : Fin a) : Post a :=
  ⟨a * n.val + i.val, (i, n.val + 5)⟩

theorem marker (i : Fin a) : (post 0 i).z = z i := by
  simp [post, Post.z, z, startPost]

private def key (n : Fin 5) (i : Fin a) := a * n.val + i.val

private theorem key_lt (n : Fin 5) (i : Fin a) : key n i < 5 * a := by
  have b := Nat.mul_le_mul_left a (show n.val ≤ 4 by omega)
  unfold key
  omega

private theorem key_inj {n m : Fin 5} {i j : Fin a}
    (e : key n i = key m j) : n = m ∧ i = j := by
  have rem (p : Fin 5) (k : Fin a) : key p k % a = k.val := by
    rw [key, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  have h : i = j := Fin.ext ((rem n i).symm.trans ((congrArg (· % a) e).trans (rem m j)))
  subst j
  exact ⟨Fin.ext (Nat.mul_left_cancel i.pos (Nat.add_right_cancel e)), rfl⟩

private theorem cell {n : Fin 5} {i : Fin a} {x : ℕ} (hx : x ∈ (post n i).fr.axes) :
    x = 8 * key n i ∨
      (8 * (key n i + 5 * a) < x ∧ x ≤ 8 * (key n i + 5 * a) + 8) := by
  simp only [post, Post.fr, Frame.axes, Frame.unary, Frame.aux, muSupp, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hx
  rcases hx with hx | ⟨l, hl, j, _, hj⟩
  · exact Or.inl hx
  · subst l
    simp only [mu, Nat.mul_add] at hj
    right
    unfold key
    omega

theorem apart {n m : Fin 5} {i j : Fin a} (h : n ≠ m ∨ i ≠ j) :
    (post n i).Apart (post m j) := by
  have ne : key n i ≠ key m j := fun e =>
    h.elim (fun hn => hn (key_inj e).1) (fun hi => hi (key_inj e).2)
  refine ⟨Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  have bn := key_lt n i
  have bm := key_lt m j
  rcases cell hx with hx | hx <;> rcases cell hy with hy | hy <;> omega

theorem twin {n m : Fin 5} (h : n ≠ m) (i : Fin a) :
    (post n i).Twin (post m i) := ⟨apart (Or.inl h), rfl⟩

theorem five (i : Fin a) : List.Pairwise Post.Twin
    [post 1 i, post 0 i, post 2 i, post 3 i, post 4 i] := by
  have h : List.Pairwise (· ≠ ·) [1, 0, 2, 3, (4 : Fin 5)] := by decide
  change List.Pairwise _ (List.map (fun n => post n i) [1, 0, 2, 3, 4])
  exact List.pairwise_map.mpr (h.imp (fun e => twin e i))

def frame (a : ℕ) : Frame a := Finset.univ.sup fun i : Fin a => (post 0 i).fr

theorem shape (a : ℕ) :
    frame a = ⟨Finset.univ.image (fun i : Fin a => xi i.val),
      Finset.univ.image (fun i : Fin a => (i, 5))⟩ := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    constructor <;> simp [post, Post.fr, Frame.unary]
  · have sub (i : Fin a) : (post 0 i).fr ≤ frame a :=
      Finset.le_sup (f := fun j : Fin a => (post 0 j).fr) (Finset.mem_univ i)
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (sub i).1 (by simp [post, Post.fr, Frame.unary])
    · intro l hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact (sub i).2 (by simp [post, Post.fr, Frame.unary])

theorem frameValid (a : ℕ) : (frame a).Valid := by
  rw [shape]
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    unfold color xi
    exact if_pos (by omega)
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp he
    simp only [xi, mu] at eq
    omega

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
Based on BSD/RADCOM/C15/Endpoint/Geometry.lean in
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Evaluate the ray and marker forms on arbitrary quaternion columns.
-/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open scoped Quaternion

variable {ι κ : Type} {a : ℕ}

def raysAt (m : Fin a → ℕ) (c : Fin a → ℚ) : HMat ℕ :=
  ∑ i, (m i : ℚ) • (post 0 i).ray (c i)

def aux (i : Fin a) := (post 0 i).u

theorem aux_mem (i : Fin a) : aux i ∈ (frame a).aux := by
  rw [shape]
  exact Finset.mem_biUnion.mpr ⟨(i, 5), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem aux_out (i : Fin a) : aux i ∉ (frame a).mark :=
  fun h => Finset.disjoint_left.mp (frameValid a).disj h (aux_mem i)

theorem mark_mem (i : Fin a) : z i ∈ (frame a).mark := by
  rw [shape]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def entry (i : ι) (j : κ) : QMat ι κ →+ ℍ where
  toFun A := A i j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_entry {α : Type} (s : Finset α) (f : α → QMat ι κ) (i : ι) (j : κ) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := map_sum (entry i j) f s

theorem aux_incidence (i k : Fin a) (j : Fin 4) :
    (frame a).incidence (aux i) (k, j) = if i = k ∧ j = 0 then 1 else 0 := by
  rw [Frame.incidence, shape]
  have iff (p : Fin a) (q : Fin 4) :
      aux i = mu (p, 5) q ↔ i = p ∧ q = 0 := by
    change mu (i, 5) 0 = mu (p, 5) q ↔ _
    simp only [mu, Fin.val_zero]
    constructor
    · intro h
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have inj : Function.Injective (fun p : Fin a => (p, (5 : ℕ))) :=
    fun _ _ h => congrArg Prod.fst h
  rw [Finset.sum_image inj.injOn]
  simp only [sum_entry, QMat.single_apply, iff, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [eq_comm]
    · intro q _ hq
      simp [hq]
    · simp
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ => if_neg fun h => hp h.1.1.symm
  · simp

theorem mulUnitRow (B : QMat ι κ) (i : ι) (j : κ) :
    (QMat.unitRow i * B) () j = B i j := by
  classical
  have h : (QMat.unitRow i).Cols {i} := by
    intro k l hk
    by_contra hn
    have ne : l ≠ i := by simpa using hn
    exact hk (by simp [QMat.unitRow, QMat.single_apply, ne])
  rw [QMat.mul_apply_of_cols h]
  simp [QMat.unitRow, QMat.single_apply]

theorem sq_quad (u : QRow ι) (x : QCol ι) :
    u.sq.quad x = Quaternion.normSq ((u * x) () ()) := by
  have e : x.adj * u.sq.mat * x = (u * x).adj * (u * x) := by
    simp only [HMat.mat_sq, QMat.adj_mul, QMat.mul_assoc]
  rw [HMat.quad, e, QMat.tr_fintype, Fintype.sum_unique, QMat.mul_apply_fintype,
    Fintype.sum_unique, QMat.adj_apply, QMat.re_mul_comm, Quaternion.normSq_def]

theorem real_sq_le (q : ℍ) : q.re ^ 2 ≤ Quaternion.normSq q := by
  rw [Quaternion.normSq_def']
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))

def quadMap (x : QCol ι) : HMat ι →+ ℝ where
  toFun A := A.quad x
  map_zero' := HMat.zero_quad _
  map_add' _ _ := HMat.add_quad _ _ _

def actMap (x : QCol ι) : QRow ι →+ ℍ where
  toFun u := (u * x) () ()
  map_zero' := by simp
  map_add' _ _ := by simp [QMat.add_mul]

theorem row_act (w : Fin a → ℤ) (x : QCol ℕ) :
    (row w * x) () () = ∑ i, (w i : ℝ) • x (z i) () := by
  change actMap x (∑ i, (w i : ℚ) • QMat.unitRow (z i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((w i : ℚ) • QMat.unitRow (z i)) * x) () () = _
  rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, QMat.smul_mul, QMat.smul_apply, mulUnitRow]

theorem marker_quad (w : Fin a → ℤ) (x : QCol ℕ) :
    (S w).quad x = 8 * (a : ℝ) * Quaternion.normSq (∑ i, (w i : ℝ) • x (z i) ()) := by
  rw [S, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad, sq_quad, row_act, Rat.cast_natCast,
    depth, Nat.cast_mul, Nat.cast_ofNat]

theorem rays_quad (m : Fin a → ℕ) (c : Fin a → ℚ) (x : QCol ℕ) :
    (raysAt m c).quad x =
      ∑ i, (m i : ℝ) * Quaternion.normSq (x (z i) () - (c i : ℝ) • x (aux i) ()) := by
  change quadMap x (∑ i, (m i : ℚ) • (post 0 i).ray (c i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((m i : ℚ) • (post 0 i).ray (c i)).quad x = _
  rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, HMat.smul_quad, Post.ray, sq_quad,
    QMat.sub_mul, QMat.sub_apply, mulUnitRow, marker, ← Rat.cast_smul_eq_qsmul ℝ,
    QMat.smul_mul, QMat.smul_apply, mulUnitRow]
  rfl

def TestBound (m : Fin a → ℕ) (c : Fin a → ℚ) (w : Fin a → ℤ) (h : ℝ) : Prop :=
  ∀ u : Fin a → ℝ, (∀ z' y : Fin a → ℝ,
    4 * (a : ℝ) * (∑ i, u i * y i) ^ 2 ≤
      (∑ i, (m i : ℝ) * (z' i - (c i : ℝ) * y i) ^ 2) +
      8 * (a : ℝ) * (∑ i, (w i : ℝ) * z' i) ^ 2) →
    4 * (a : ℝ) * (∑ i, (u i) ^ 2) ≤ h

theorem realProjection (m : Fin a → ℕ) (c : Fin a → ℚ) (w : Fin a → ℤ) (x : QCol ℕ) :
    (∑ i, (m i : ℝ) * ((x (z i) ()).re - (c i : ℝ) * (x (aux i) ()).re) ^ 2) +
      8 * (a : ℝ) * (∑ i, (w i : ℝ) * (x (z i) ()).re) ^ 2 ≤
        (raysAt m c + S w).quad x := by
  rw [HMat.add_quad, rays_quad, marker_quad]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul] using
      real_sq_le (x (z i) () - (c i : ℝ) • x (aux i) ())
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [QMat.re_sum, Quaternion.re_smul, smul_eq_mul] using
      real_sq_le (∑ i, (w i : ℝ) • x (z i) ())

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
The energy in RADCOM C15 is a trace against an incidence Gram matrix.
This column proof works with the generalized inverse in the merged
signature, including its value at a singular restricted matrix.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open scoped Quaternion

variable {ι κ : Type}

theorem column [Fintype κ] (B : QMat ι κ) (j : κ) (i : ι) :
    (B * QMat.unitCol j) i () = B i j := by
  classical
  simp [QMat.mul_apply_fintype, QMat.unitCol, QMat.single_apply]

theorem rowPick (x : QCol ι) (i : ι) :
    (QMat.unitRow i * x) () () = x i () := by
  classical
  have h : (QMat.unitRow i).Cols {i} := by
    intro k l hk
    by_contra hn
    have ne : l ≠ i := by simpa using hn
    exact hk (by simp [QMat.unitRow, QMat.single_apply, ne])
  rw [QMat.mul_apply_of_cols h]
  simp [QMat.unitRow, QMat.single_apply]

theorem gramTrace [Fintype κ] (A : HMat ι) (B : QMat ι κ) :
    hmatInner A B.cov = ∑ j : κ, A.quad (B * QMat.unitCol j) := by
  classical
  rw [hmatInner, HMat.mat_cov, ← QMat.mul_assoc, QMat.tr_mul_comm,
    QMat.tr_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have h : (QMat.unitCol j).adj = QMat.unitRow j := by
    apply QMat.ext
    intro i l
    by_cases e : l = j <;>
      simp [QMat.unitCol, QMat.unitRow, QMat.adj_apply, QMat.single_apply, e]
  rw [HMat.quad, QMat.adj_mul, h, QMat.tr_fintype, Fintype.sum_unique]
  have eval : QMat.unitRow j * (B.adj * (A.mat * (B * QMat.unitCol j))) =
      QMat.unitRow j * ((B.adj * (A.mat * B)) * QMat.unitCol j) := by
    simp only [QMat.mul_assoc]
  simp only [QMat.mul_assoc]
  rw [eval, rowPick, column]

theorem elimLift (A : HMat ι) (s : Finset ι) (x : QCol ι) :
    ∃ y : QCol ι, (∀ i ∉ s, y i () = x i ()) ∧
      (hmatElimOn A s).quad x = A.quad y := by
  classical
  let P := QMat.select (Subtype.val : s → ι)
  let D := (A.restr s).mat
  let J := (hmatInv (A.restr s)).mat
  let v : QCol s := J * (P * (A.mat * x))
  let y : QCol ι := x - P.adj * v
  refine ⟨y, ?_, ?_⟩
  · intro i hi
    have z (l : s) : P.adj i l = 0 := by
      have ne : l.val ≠ i := fun h => hi (h ▸ l.property)
      simp [P, QMat.adj_apply, QMat.select_apply, ne]
    simp only [y, QMat.sub_apply, QMat.mul_apply_fintype, z, zero_mul,
      Finset.sum_const_zero, sub_zero]
  · have eval : (hmatElimOn A s).mat * x = A.mat * y := by
      unfold hmatElimOn hmatSchur
      simp only [HMat.mat_sub, HMat.mat_pull, QMat.sub_mul, QMat.adj_mul,
        A.adj_mat, QMat.mul_assoc, y, v, J, P, QMat.mul_sub]
    have cross : v.adj * (P * (A.mat * y)) = 0 := by
      by_cases h : IsUnit D
      · have hJ : D * J = 1 := Ring.mul_inverse_cancel _ h
        have hP : P * (A.mat * y) = 0 := by
          have hv : D * v = P * (A.mat * x) := by
            unfold v
            rw [← QMat.mul_assoc, hJ, QMat.one_mul]
          change (P * A.mat * P.adj) * v = _ at hv
          simp only [QMat.mul_assoc] at hv
          simp only [y, QMat.mul_sub, hv, sub_self]
        rw [hP, QMat.mul_zero]
      · have z : J = 0 := Ring.inverse_non_unit _ h
        simp [v, z]
    unfold HMat.quad
    rw [QMat.mul_assoc, eval, QMat.mul_assoc]
    have adj : y.adj = x.adj - v.adj * P := by simp [y]
    rw [adj, QMat.sub_mul, QMat.mul_assoc, cross, sub_zero]

theorem energyColumns {a : ℕ} (b : Frame a) (A : HMat ℕ) :
    ∃ y : Fin a × Fin 4 → QCol ℕ,
      (∀ j i, i ∉ b.mark → y j i () = b.incidence i j) ∧
      b.energy A = ∑ j, A.quad (y j) := by
  choose y h e using fun j : Fin a × Fin 4 => elimLift A b.mark (b.incidence * QMat.unitCol j)
  refine ⟨y, fun j i hi => (h j i hi).trans (column _ _ _), ?_⟩
  rw [Frame.energy, Frame.gram, gramTrace]
  exact Finset.sum_congr rfl (fun j _ => e j)

end Conjectures.Bsd.MegaC14C15.Endpoint.W32

end

/-!
Port of the geometry for BSD/RADCOM/C15/Endpoint/Combine, adapted to
the separated final posts. Source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0). The ticket supplies positivity of the original form.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open scoped Quaternion

variable {a : ℕ}

theorem rowRay (w : Fin a → ℤ) : (row w).Ray .E := by
  apply QMat.Graded.sum
  intro i _
  have h := QMat.Graded.unitRow (K := Color.coeff) (c := color) (z i)
  rw [(frameValid a).color_mark _ (mark_mem i)] at h
  exact h.rat_smul _

theorem rowCols (w : Fin a → ℤ) : (row w).Cols (frame a).mark := by
  intro k l nz
  by_contra outside
  apply nz
  rw [row, sum_entry]
  apply Finset.sum_eq_zero
  intro i _
  have ne : l ≠ (startPost i).z := fun e => outside (e.symm ▸ mark_mem i)
  simp [QMat.rat_smul_apply, QMat.unitRow, QMat.single_apply, ne]

theorem stepS (ha : 0 < a) (w : Fin a → ℤ) : (S w).Step :=
  ⟨.E, row w, depth a, rowRay w, by unfold depth; positivity, rfl⟩

theorem widthS (w : Fin a → ℤ) : (S w).Width (frame a).mark := by
  refine ⟨(QMat.Graded.sq (rowRay w)).rat_smul _, ?_⟩
  have h := rowCols w
  have ho : (row w).sq.mat.On (frame a).mark :=
    ⟨h.adj.mul (row w), h.mul (row w).adj⟩
  rw [S, ← Rat.cast_smul_eq_qsmul ℝ, HMat.On, HMat.mat_smul]
  refine ⟨ho.1.smul _, ?_⟩
  intro i j nz
  exact ho.2 (i := i) (j := j) (fun h0 => nz (by rw [QMat.smul_apply, h0, smul_zero]))

theorem squareEntry (u : QRow ℕ) (i j : ℕ) :
    u.sq.mat i j = star (u () i) * u () j := by
  rw [HMat.mat_sq, QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply]

theorem markRays (m : Fin a → ℕ) (c : Fin a → ℚ) :
    hmatOnSet ((frame a).mark : Set ℕ) (raysAt m c) = diagonal z m := by
  classical
  have on (s : Set ℕ) (A : HMat ℕ) (i j : ℕ) :
      (hmatOnSet s A).mat i j = if i ∈ s ∧ j ∈ s then A.mat i j else 0 := by
    unfold hmatOnSet
    simp only [QMat.of_apply]
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [on, diagonal, HMat.mat_sum, sum_entry]
  simp only [Finset.mem_coe]
  split
  · rename_i h
    rw [raysAt, HMat.mat_sum, sum_entry]
    apply Finset.sum_congr rfl
    intro k _
    have van {l : ℕ} (hl : l ∈ (frame a).mark) :
        QMat.unitRow (post 0 k).u () l = 0 := by
      have ne : l ≠ (post 0 k).u := by
        intro e
        subst l
        exact aux_out k hl
      simp [QMat.unitRow, QMat.single_apply, ne]
    simp only [Post.ray, HMat.mat_rat_smul, QMat.rat_smul_apply, squareEntry,
      QMat.sub_apply, van h.1, van h.2, smul_zero, sub_zero, marker]
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [HMat.mat_rat_smul, QMat.rat_smul_apply, squareEntry]
    by_cases hi : i = z k
    · have hj : j ≠ z k := fun e => h ⟨hi.symm ▸ mark_mem k, e.symm ▸ mark_mem k⟩
      simp [QMat.unitRow, QMat.single_apply, hj]
    · simp [QMat.unitRow, QMat.single_apply, hi]

theorem markerCS (w : Fin a → ℤ) (x : Fin a → ℍ) :
    Quaternion.normSq (∑ i, (w i : ℝ) • x i) ≤
      (mass w : ℝ) * ∑ i, Quaternion.normSq (x i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |(w i : ℝ)|)
    (fun i => ‖x i‖)
  have hv : ‖∑ i, (w i : ℝ) • x i‖ ≤ ∑ i, |(w i : ℝ)| * ‖x i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun i => (w i : ℝ) • x i)
  have step := (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans h
  simpa only [mass, Nat.cast_sum, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs,
    Quaternion.normSq_eq_norm_mul_self, ← sq] using step

theorem markerBound {w : Fin a → ℤ} {m : Fin a → ℕ} (c : Fin a → ℚ)
    (hl : ∀ i, scale w ≤ m i) (x : QCol ℕ) (hx : x.Rows (frame a).mark) :
    10 * (S w).quad x ≤ (raysAt m c).quad x := by
  rw [marker_quad, rays_quad]
  have e (i : Fin a) : x (aux i) () = 0 := hx.eq_zero (aux_out i) _
  simp only [e, smul_zero, sub_zero]
  have h := markerCS w (fun i => x (z i) ())
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8 * (a : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 10)).trans ?_
  simp only [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs : (scale w : ℝ) ≤ m i := Nat.cast_le.mpr (hl i)
  apply mul_le_mul_of_nonneg_right _ (by rw [Quaternion.normSq_eq_norm_mul_self]; positivity)
  simpa only [scale, depth, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hs

theorem fitsFour {w : Fin a → ℤ} {m : Fin a → ℕ} {c : Fin a → ℚ}
    (ok : (frame a).OK (raysAt m c)) (hl : ∀ i, scale w ≤ m i) :
    (frame a).Fits (raysAt m c) ((4 : ℚ) • S w) := by
  have hw := widthS w
  have on : ((4 : ℚ) • S w).On (frame a).mark := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, HMat.On, HMat.mat_smul]
    refine ⟨hw.on.1.smul _, ?_⟩
    intro i j nz
    exact hw.on.2 (i := i) (j := j) (fun h => nz (by rw [QMat.smul_apply, h, smul_zero]))
  refine ⟨ok, ⟨ok.valid, ⟨ok.width.allowed.sub (hw.allowed.rat_smul _), ?_⟩, ?_⟩, on⟩
  · have sub : (frame a).mark ⊆ (frame a).axes := Finset.subset_union_left
    rw [HMat.On, HMat.mat_sub]
    constructor
    · intro i j nz
      by_contra h
      exact nz (by rw [QMat.sub_apply, ok.width.on.1.eq_zero h, on.1.eq_zero (mt (@sub i) h), sub_self])
    · intro i j nz
      by_contra h
      exact nz (by rw [QMat.sub_apply, ok.width.on.2.eq_zero h, on.2.eq_zero (mt (@sub j) h), sub_self])
  · intro x hx hn
    rw [HMat.sub_quad, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad, Rat.cast_ofNat]
    linarith only [ok.pd hx hn, markerBound c hl x hx]

end Conjectures.Bsd.MegaC14C15.Endpoint.W32

end

/-!
Pass from the actual quaternionic Schur energy to the real quadratic
test used in PortC15TrackIndependent. No spectral comparison or
invertibility input is needed. The extra three columns contribute
nonnegative terms.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open scoped Quaternion

variable {a : ℕ}

theorem energyTest (m : Fin a → ℕ) (c : Fin a → ℚ) (w : Fin a → ℤ) :
    TestBound m c w ((frame a).energy (raysAt m c + S w)) := by
  intro u test
  obtain ⟨x, off, en⟩ := energyColumns (frame a) (raysAt m c + S w)
  have col (p : Fin a × Fin 4) :
      4 * (a : ℝ) * (∑ i, u i * (x p (aux i) ()).re) ^ 2 ≤
        (raysAt m c + S w).quad (x p) :=
    (test (fun i => (x p (z i) ()).re) (fun i => (x p (aux i) ()).re)).trans
      (realProjection m c w (x p))
  rw [en, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have site (i : Fin a) : (x (k, 0) (aux i) ()).re = if i = k then 1 else 0 := by
    rw [off (k, 0) _ (aux_out i), aux_incidence]
    by_cases h : i = k <;> simp [h]
  have first : 4 * (a : ℝ) * (u k) ^ 2 ≤ (raysAt m c + S w).quad (x (k, 0)) := by
    simpa [site] using col (k, 0)
  exact first.trans (Finset.single_le_sum
    (f := fun j : Fin 4 => (raysAt m c + S w).quad (x (k, j)))
    (fun j _ => le_trans (by positivity) (col (k, j))) (Finset.mem_univ 0))

theorem energyCeiling {m : Fin a → ℕ} {c : Fin a → ℚ} {w : Fin a → ℤ} {h : ℝ}
    (bound : (frame a).energy (raysAt m c + S w) ≤ h) : TestBound m c w h :=
  fun u test => (energyTest m c w u test).trans bound

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
Port of the coordinate descent in LitMult/Coord, simultaneous support in
C15/StageProof and rational sites in C15/Endpoint/Combine. All facts
are used at one gauge and on the separated posts from W32Frames.
-/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Sheet (Back)
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult

variable {E : Curve} {a : ℕ} {T : Tower} {W : Coh} {gs : GaugeSpec T.E} {M : Mix T W a}

theorem label_ext {F : Type} [Field F] {P Q : E.Point F}
    (h : ∀ d : Coord, d.label P = d.label Q) : P = Q := by
  have hx := h .X
  have hy := h .Y
  cases P <;> cases Q <;> cases hx <;> cases hy <;> rfl

theorem rationalPoint {P : E.Point KB} (h : ∀ d : Coord, RationalLabel (d.label P)) :
    ∃ U : E.Point ℚ, Curve.map E (algebraMap ℚ KB) U = P := by
  revert h
  refine Curve.cases E (motive := fun P : E.Point KB =>
    (∀ d : Coord, RationalLabel (d.label P)) →
      ∃ U : E.Point ℚ, Curve.map E (algebraMap ℚ KB) U = P) ?_ ?_ P
  · intro
    exact ⟨0, rfl⟩
  · intro x y he h
    obtain ⟨u, rfl⟩ : ∃ u : ℚ, (u : KB) = x := h .X
    obtain ⟨v, rfl⟩ : ∃ v : ℚ, (v : KB) = y := h .Y
    have hu : Curve.On E u v := by
      unfold Curve.On at he ⊢
      exact_mod_cast he
    exact ⟨Curve.affine E u v hu, rfl⟩

theorem rationalSite {x : Coord → Option KB} (hx : ∀ d, RationalLabel (x d)) :
    ∃ P : E.Point ℚ, Site x (Curve.map E (algebraMap ℚ KB) P) := by
  by_cases h : ∃ Q : E.Point KB, ∀ d : Coord, d.label Q = x d
  · obtain ⟨Q, hQ⟩ := h
    obtain ⟨P, hp⟩ := rationalPoint (P := Q) (fun d => (hQ d).symm ▸ hx d)
    refine ⟨P, ?_⟩
    rw [hp]
    exact fun _ he => label_ext fun d => (he d).trans (hQ d).symm
  · exact ⟨0, fun Q hQ => (h ⟨Q, hQ⟩).elim⟩

def Supported (gs : GaugeSpec T.E) (M : Mix T W a) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ,
    200 * (a : ℝ) * R ≤ (c : ℝ) ^ 2 ∧ M.SupportedAt gs (post 0 i) R c

/-- Only the specified place, gauge and five rows occur. -/
structure AtPlace [W.Here] (gs : GaugeSpec T.E) (M : Mix T W a) (v : W.Place) : Prop where
  weight : v.weight = 1
  extended : v.Extended
  returns : ∀ C : ℝ, ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
    C * R < (c i : ℝ) ^ 2 ∧ M.Returns gs v R (c i) (post 1 i)
  propagation : M.Propagates gs
  comparison : ∃ R₂ : ℝ, ∀ R ≥ R₂, ∀ (c : ℚ) (i : Fin a),
    M.Comparable gs v R c (post 3 i) (post 4 i)
  support : ∀ (i : Fin a) (R : ℝ) (c : ℚ), 0 < R →
    M.Comparable gs v R c (post 3 i) (post 4 i) →
    M.Propagated gs v R c (post 0 i) (post 2 i) (post 3 i) (post 4 i) →
    M.SupportedAt gs (post 0 i) R c

theorem supportAt [W.Here] {v : W.Place} (s : AtPlace gs M v) : Supported gs M := by
  obtain ⟨R₁, prop⟩ := s.propagation
  obtain ⟨R₂, comp⟩ := s.comparison
  let C := max (200 * (a : ℝ)) (max R₁ R₂)
  have ca : 200 * (a : ℝ) ≤ C := le_max_left _ _
  obtain ⟨R, hR, c, hc⟩ := s.returns C
  have cut := (le_max_right (200 * (a : ℝ)) (max R₁ R₂)).trans hR.le
  have rp : 0 < R := lt_of_le_of_lt ((by positivity : 0 ≤ 200 * (a : ℝ)).trans ca) hR
  refine ⟨R, rp, fun i => ⟨c i, ?_, ?_⟩⟩
  · rw [Rat.cast_intCast]
    exact (mul_le_mul_of_nonneg_right ca rp.le).trans (hc i).1.le
  · exact s.support i R (c i) rp (comp R ((le_max_right _ _).trans cut) (c i) i)
      (prop R ((le_max_left _ _).trans cut) s.weight s.extended (five i) (hc i).2)

def CutAt (gs : GaugeSpec T.E) (M : Mix T W a) (i : Fin a) (R : ℝ) (c : ℚ)
    (x : Coord → Option KB) (m : ℕ) : Prop :=
  let p := post 0 i
  let A := (m : ℚ) • p.ray c
  ∃ U : (Back W.G).Cut, Coh.Regular W (M.obj p.fr A) U ∧ U ≠ ⊥ ∧
    Coh.cost W (M.obj p.fr A) U ≤ R * (m : ℝ) * len U ∧
    ∀ d, U ≤ (M.test gs p A d (x d) 2).ker

/-- Simultaneously chosen rational sites are fixed before the width grows. -/
structure Sites (gs : GaugeSpec T.E) (M : Mix T W a) where
  R : ℝ
  pos : 0 < R
  c : Fin a → ℚ
  big (i) : 200 * (a : ℝ) * R ≤ (c i : ℝ) ^ 2
  x : Fin a → Coord → Option KB
  rational (i d) : RationalLabel (x i d)
  P : Fin a → T.E.Point ℚ
  site (i) : Site (x i) (Curve.map T.E (algebraMap ℚ KB) (P i))
  available : ∀ᶠ N : ℕ in atTop, ∃ m : Fin a → ℕ, (∀ i, N ≤ m i) ∧
    (∀ i, m i ≤ 2 * N) ∧ ∀ i, CutAt gs M i R (c i) (x i) (m i)

theorem sites (s : Supported gs M) : Nonempty (Sites gs M) := by
  obtain ⟨R, rp, supports⟩ := s
  choose c hc hs using supports
  unfold Mix.SupportedAt at hs
  choose x hx he using hs
  choose P hP using fun i => rationalSite (E := T.E) (hx i)
  refine ⟨⟨R, rp, c, hc, x, hx, P, hP, ?_⟩⟩
  filter_upwards [eventually_all.mpr he] with N hN
  choose m lo hi ht using hN
  exact ⟨m, lo, hi, ht⟩

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), BSD/RADCOM/{Hub/Spine,C15/Endpoint/Combine}.lean.
The input services refer to one tower, one gauge, and the separated rows.
The curve tower is supplied by the merged tower construction.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.BridgeLowerMega
open Conjectures.Bsd.LowerDirectFasttrack

variable {a : ℕ} {T : Tower} {W : Coh} {gs : GaugeSpec T.E} {M : Mix T W a}

def portion (s : Finset (Fin a)) : Frame a := s.sup fun i => (post 0 i).fr

theorem portionApart (i : Fin a) (s : Finset (Fin a)) (hi : i ∉ s) :
    (post 0 i).fr.Apart (portion s) := by
  classical
  have shape' : portion s = ⟨s.image (fun j => xi j.val), s.image (fun j => (j, 5))⟩ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      constructor <;> simp [post, Post.fr, Frame.unary, hj]
      exact ⟨j, hj, rfl⟩
    · have sub (j : Fin a) (hj : j ∈ s) : (post 0 j).fr ≤ portion s :=
        Finset.le_sup (f := fun k : Fin a => (post 0 k).fr) hj
      constructor
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (sub j hj).1 (by simp [post, Post.fr, Frame.unary])
      · intro l hl
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
        exact (sub j hj).2 (by simp [post, Post.fr, Frame.unary])
  refine ⟨Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  have away (j : Fin a) (hj : j ∈ s) : x ∉ (post 0 j).fr.axes :=
    Finset.disjoint_left.mp (apart (n := 0) (m := 0)
      (Or.inr (ne_of_mem_of_not_mem hj hi).symm)).disj hx
  rw [shape'] at hy
  rcases Finset.mem_union.mp hy with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact away j hj (Finset.mem_union_left _ (by simp [post, Post.fr, Frame.unary]))
  · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    exact away j hj (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(j, 5), by simp [post, Post.fr, Frame.unary], hxl⟩))

/-- A one-axis quotient and the two basic tensor operations on quotients.
No simultaneous ticket is required here. -/
structure TicketOps (gs : GaugeSpec T.E) (M : Mix T W a) : Prop where
  unit : Nonempty (Ticket M ⊥ 0 0)
  axis (i : Fin a) (R : ℝ) (c : ℚ) (x : Coord → Option KB) (m : ℕ) :
    (∀ d, RationalLabel (x d)) → 10 < m → CutAt gs M i R c x m →
    ∃ t : Ticket M (post 0 i).fr ((m : ℚ) • (post 0 i).ray c) (R * m),
      ∀ d : Coord, t.Support gs (d.width (z i) 2) (d.ell T.E gs (z i) (x d) 2)
  tensor {b b' : Frame a} {A A' : HMat ℕ} {h h' : ℝ}
      (t : Ticket M b A h) (t' : Ticket M b' A' h') : b.Apart b' →
    ∃ u : Ticket M (b ⊔ b') (A + A') (h + h'),
      (∀ d l, t.Support gs d l → u.Support gs d l) ∧
      (∀ d l, t'.Support gs d l → u.Support gs d l)

theorem simultaneous (ops : TicketOps gs M) (r : Sites gs M) {m : Fin a → ℕ}
    (hm : ∀ i, 10 < m i) (cuts : ∀ i, CutAt gs M i r.R (r.c i) (r.x i) (m i)) :
    ∃ t : Ticket M (frame a) (raysAt m r.c) (∑ i, r.R * m i),
      ∀ p, t.Support gs (dec z p) (sh T.E gs z r.x p) := by
  choose single supported using fun i => ops.axis i r.R (r.c i) (r.x i) (m i)
    (r.rational i) (hm i) (cuts i)
  have many (s : Finset (Fin a)) :
      ∃ t : Ticket M (portion s) (∑ i ∈ s, (m i : ℚ) • (post 0 i).ray (r.c i))
        (∑ i ∈ s, r.R * m i), ∀ i ∈ s, ∀ d : Coord,
        t.Support gs (d.width (z i) 2) (d.ell T.E gs (z i) (r.x i d) 2) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [portion, Finset.sup_empty, Finset.sum_empty, Finset.sum_empty]
      exact ⟨ops.unit.some, by simp⟩
    | @insert i s hi ih =>
      rw [portion, Finset.sup_insert, Finset.sum_insert hi, Finset.sum_insert hi]
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, left, right⟩ := ops.tensor (single i) t (portionApart i s hi)
      refine ⟨u, fun j hj d => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact left _ _ (supported _ d)
      · exact right _ _ (ht _ h d)
  obtain ⟨t, ht⟩ := many Finset.univ
  exact ⟨t, fun p => ht p.1 (Finset.mem_univ _) p.2⟩

section
variable [T.Bridge] {bm : BaseMultSpec T}

/-- The split is only needed at this gauge and on the actual marker axes. -/
def SplitAt (a : ℕ) (gs : GaugeSpec T.E) (bm : BaseMultSpec T) : Prop :=
  ∃ C : ℝ, ∀ (w : Fin a → ℤ) (m : Fin a → ℕ) (x : Fin a → Coord → Option KB)
    (P : Fin a → T.E.Point KB), (∀ i, 10 < m i) → (∀ i, Site (x i) (P i)) →
    (∑ i, w i • P i) = 0 →
    Nonempty (Pair T gs bm (diagonal z m) (S w) (dec z) (sh T.E gs z x) C)

def DescentAt (gs : GaugeSpec T.E) (bm : BaseMultSpec T) (M : Mix T W a) : Prop :=
  ∀ {A L : HMat ℕ} {h C : ℝ} {x : Fin a → Coord → Option KB}
    (t : Ticket M (frame a) A h)
    (k : Pair T gs bm (hmatOnSet ((frame a).mark : Set ℕ) A) L (dec z) (sh T.E gs z x) C),
    Rig gs bm t k → (frame a).energy (A + L) ≤ h + C

theorem localDescent (d : Descent) [T.Laws] [T.Levels] [Coh.Coords W]
    (hd : HorizontalData W T.E) [Core M gs hd bm] [Energy M] [Transfer M gs] :
    DescentAt gs bm M := by
  intro A L h C x t k r
  exact d.bound gs hd bm t k r.step r.width r.space r.support

theorem bounds (ha : 0 < a) (ops : TicketOps gs M) (split : SplitAt a gs bm)
    (down : DescentAt gs bm M) (r : Sites gs M) :
    ∃ C : ℝ, ∃ B : ℕ, ∀ w : Fin a → ℤ, (∑ i, w i • r.P i) = 0 → B ≤ scale w →
      ∃ m : Fin a → ℕ, (∀ i, scale w ≤ m i) ∧ (∀ i, m i ≤ 2 * scale w) ∧
        TestBound m r.c w ((∑ i, r.R * m i) + C) := by
  obtain ⟨C, pair⟩ := split
  obtain ⟨B, large⟩ := eventually_atTop.1 (r.available.and (eventually_gt_atTop 10))
  refine ⟨C, B, fun w rel hB => ?_⟩
  obtain ⟨⟨m, lo, hi, cuts⟩, hn⟩ := large (scale w) hB
  have hm (i) := hn.trans_le (lo i)
  obtain ⟨t, ht⟩ := simultaneous ops r hm cuts
  let f := Curve.map T.E (algebraMap ℚ KB)
  have he : (∑ i, w i • f (r.P i)) = 0 := by
    simpa only [map_sum, map_zsmul, map_zero] using congrArg f rel
  have hs : Nonempty (Pair T gs bm
      (hmatOnSet ((frame a).mark : Set ℕ) (raysAt m r.c))
      (S w) (dec z) (sh T.E gs z r.x) C) := by
    rw [markRays]
    exact pair w m r.x _ hm r.site he
  have ceiling := down t hs.some ⟨stepS ha w, widthS w, fitsFour t.ok lo, ht⟩
  exact ⟨m, lo, hi, energyCeiling ceiling⟩

theorem independent (ha : 0 < a) (ops : TicketOps gs M) (split : SplitAt a gs bm)
    (down : DescentAt gs bm M) (r : Sites gs M) :
    ∀ v : Fin a → ℤ, (∑ i, v i • r.P i) = 0 → v = 0 := by
  obtain ⟨C, B, pay⟩ := bounds ha ops split down r
  exact PortC15TrackIndependent _ a ha r.R r.c r.pos r.big r.P C B pay

def Inputs (T : Tower) [T.Bridge] (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : W.Here) (gs : GaugeSpec T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) (v : W.Place),
    AtPlace gs M v ∧ TicketOps gs M ∧ SplitAt a gs bm ∧ DescentAt gs bm M

theorem points (ha : 0 < a) (h : Inputs T a) :
    ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0 := by
  obtain ⟨W, here, gs, bm, M, v, atV, ops, split, down⟩ := h
  obtain ⟨r⟩ := sites (supportAt atV)
  exact ⟨r.P, independent ha ops split down r⟩

theorem trackAt (ha : 0 < a) (h : Inputs T a) : TrackQuadDatum T.E.a T.E.b a := by
  obtain ⟨W, here, gs, bm, M, v, atV, ops, split, down⟩ := h
  obtain ⟨r⟩ := sites (supportAt atV)
  obtain ⟨C, B, pay⟩ := bounds ha ops split down r
  let e := SeedEC.Curve.pointEquiv T.E ℚ
  refine ⟨r.R, r.c, r.pos, r.big, fun i => e (r.P i), C, B, fun w hw => pay w ?_⟩
  apply e.injective
  simp only [map_sum, map_zsmul, map_zero]
  exact hw
end

/-- Remaining construction problem, with the tower existence step discharged below. -/
def FromOrder : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ),
    0 < a → HasOrder T.E.a T.E.b a → Inputs T a

theorem seed (build : FromOrder) : SeedPoints := by
  intro A B h k hk ord
  obtain ⟨T, eq, laws, levels, ⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A, B, h⟩
  have hT : HasOrder T.E.a T.E.b k := by rw [eq]; exact ord
  have family := points hk (build T k hk hT)
  rw [eq] at family
  exact family

theorem track (build : FromOrder) : PortShortTrackData := by
  intro A B h k hk ord
  obtain ⟨T, eq, laws, levels, ⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A, B, h⟩
  have hT : HasOrder T.E.a T.E.b k := by rw [eq]; exact ord
  have result := trackAt hk (build T k hk hT)
  rw [eq] at result
  exact result

theorem short (build : FromOrder) : SpineLowerShort := shortOfSeed (seed build)

theorem lowerIndependent (build : FromOrder) : RankLowerIndependentRationalProp :=
  independentOfShort (short build)

theorem lower (build : FromOrder) : RankLowerRationalProp :=
  lowerOfIndependent (lowerIndependent build)

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
BSD/RADCOM/C15/Endpoint/Splitting.lean, Patch.cover through Patch.pair.
Work at a single chosen gauge. The arithmetic and the multiplier
representative are explicit and need not extend to arbitrary gauges.
-/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Filter
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.MegaC14C15.LitMult

variable {E : Curve} {T : Tower} [T.Bridge] {gs : GaugeSpec T.E} {bm : BaseMultSpec T}
variable {A L : HMat ℕ} {C : ℝ} {ι : Type} [Fintype ι]
variable {d : ι → HMat ℕ} {m : ι → LitMult T.E}
variable {Ω : ℕ → {R : LR KB} → Ec.world T.E R → Prop}

theorem lineAdd {D : ℕ} (h : (D ^ 2 • L).Standard True color) :
    Ec.dLine E D (A + L) = Ec.dLine E D A + Ec.dLine E D L := by
  unfold Ec.dLine Ec.wLine
  rw [smul_add, Curve.width_add E kbI h]

theorem under {D : ℕ} (h : (D ^ 2 • L).Standard True color)
    {f g : (Ec.world E).Fn} (hf : f ∈ (Ec.dLine E D L).sects)
    (hg : g ∈ (Ec.dLine E D (A - L)).sects) : f * g ∈ (Ec.dLine E D A).sects := by
  have hh := Line.mul_mem hf hg
  rw [add_comm, ← lineAdd h, sub_add_cancel] at hh
  exact hh

theorem patchCover (p : Patch T gs bm L Ω C) (s : Absorbs T Ω A d m) (i : Bool) :
    ImgLE A (dbl L) (rep bm L (p.φ i)) (also d L) (also m (p.τ i)) := by
  filter_upwards [s, p.split, (p.good i).mem,
    HMat.Graded.eventually_doubled_sq (p.good i).allowed] with D hs spl ht hd
  have h := hd.standard
  have h2 : (D ^ 2 • dbl L).Standard True color := by
    rw [dbl, smul_add]
    exact h.add h
  intro f hf
  obtain ⟨V,hV,e⟩ := spl
  have h0 := hf
  rw [dbl, ← sub_sub] at hf
  have hVf := under (A := A - L) h hV hf
  have mem : rep bm L (p.φ i) D * f - p.τ i D * (V*f) ∈ (Ec.dLine T.E D A).sects :=
    Submodule.sub_mem _ (under h2 (bm.baseMult_mem _ _ _) h0) (under h ht hVf)
  obtain ⟨g,hg,eq⟩ := hs _ mem fun {R} w hw => by
    change rep bm L (p.φ i) D w * f w - p.τ i D w * (V w * f w) = 0
    rw [e i w hw, mul_assoc, sub_self]
  refine ⟨also g (V*f), ?_, ?_⟩
  · rintro (_|j)
    · exact hVf
    · exact hg j
  rw [Fintype.sum_option]
  exact sub_eq_iff_eq_add'.mp eq

theorem patchVanish (p : Patch T gs bm L Ω C) (s : Absorbs T Ω A d m) :
    ImgLE A (L + dbl L)
      (p.τ false * rep bm L (p.φ true) - p.τ true * rep bm L (p.φ false)) d m := by
  filter_upwards [s, p.split, (p.good false).mem, (p.good true).mem,
    HMat.Graded.eventually_doubled_sq (p.good false).allowed] with D hs spl h0 h1 hd
  have h := hd.standard
  have h2 : (D ^ 2 • dbl L).Standard True color := by
    rw [dbl, smul_add]
    exact h.add h
  have h3 : (D ^ 2 • (L + dbl L)).Standard True color := by
    rw [smul_add]
    exact h.add h2
  intro f hf
  obtain ⟨V, _, e⟩ := spl
  apply hs
  · refine under h3 ?_ hf
    rw [lineAdd h2, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
    exact Submodule.sub_mem _ (Line.mul_mem h0 (bm.baseMult_mem _ _ _))
      (Line.mul_mem h1 (bm.baseMult_mem _ _ _))
  · intro R w hw
    change (p.τ false D w * rep bm L (p.φ true) D w -
      p.τ true D w * rep bm L (p.φ false) D w) * f w = 0
    rw [e true w hw, e false w hw, mul_left_comm, sub_self, zero_mul]

theorem patchPair (p : Patch T gs bm L Ω C) (s : Absorbs T Ω A d m) :
    Nonempty (Pair T gs bm A L d m C) :=
  ⟨⟨p.φ, p.pen, p.τ, p.good, patchCover p s, patchVanish p s⟩⟩

def RelationPatch (a : ℕ) (gs : GaugeSpec T.E) (bm : BaseMultSpec T) : Prop :=
  ∃ C : ℝ, ∀ (w : Fin a → ℤ) (P : Fin a → T.E.Point KB),
    (∑ i, w i • P i) = 0 → Nonempty (Patch T gs bm (S w) (Thick z P) C)

def RectangleAt (a : ℕ) (gs : GaugeSpec T.E) : Prop :=
  ∀ (m : Fin a → ℕ) (x : Fin a → Coord → Option KB) (P : Fin a → T.E.Point KB),
    (∀ i, 10 < m i) → (∀ i, Site (x i) (P i)) →
    Absorbs T (Thick z P) (diagonal z m) (dec z) (sh T.E gs z x)

theorem buildSplit {a : ℕ} (patch : RelationPatch a gs bm) (rect : RectangleAt a gs) :
    SplitAt a gs bm := by
  obtain ⟨C, p⟩ := patch
  exact ⟨C, fun w m x P hm site rel => patchPair (p w P rel).some (rect m x P hm site)⟩

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end


/-!
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), BSD/RADCOM/C15/Endpoint/{Geometry,Splitting}.lean.
Send a rectangle of thickened sites with a genuine group relation into the
one-dimensional tube by an integral substitution on the marker axes.
-/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space

variable {a : ℕ} {E : Curve}

section
variable {A : Type} [CommRing A] [IsLocalRing A]
    {P Q : E.Proj A} {n m k : ℕ}

theorem residue (h : P.z ^ n = 0) : P.map (IsLocalRing.residue A) = 0 := by
  have hz : IsLocalRing.residue A P.z = 0 :=
    by_contradiction fun e => pow_ne_zero n e (by rw [← map_pow, h, map_zero])
  have he := P.map_z (IsLocalRing.residue A)
  rw [hz, Curve.Proj.factor_eq_one_of_local] at he
  simpa using he.symm

variable [E.Smooth A]

theorem nilAdd (h : P.z ^ n = 0) (g : Q.z ^ m = 0) (hk : n + m ≤ k + 1) :
    (P+Q).z ^ k = 0 := by
  obtain ⟨u,v,-,-,e⟩ := Curve.z_add_linear _ (residue h) (residue g)
  rw [e]
  apply (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero _ _ hk
  · rw [mul_pow, h, zero_mul]
  · rw [mul_pow, g, zero_mul]

theorem nilZsmul (h : P.z ^ n = 0) (j : ℤ) : (j • P).z ^ n = 0 := by
  obtain ⟨u,-,e⟩ := Curve.z_zsmul_linear _ (residue h) j
  rw [e, mul_pow, h, zero_mul]

theorem nilSum {ι : Type} {p : ι → E.Proj A} (h : ∀ i, (p i).z ^ n = 0)
    (s : Finset ι) : (∑ i ∈ s, p i).z ^ max 1 (s.card*n) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul]
    exact nilAdd (h i) ih (by omega)
end

def matrix (v : Fin a → ℤ) : QMat ℕ ℕ := QMat.unitCol 0 * row v

theorem select (v : Fin a → ℤ) : QMat.unitRow 0 * matrix v = row v := by
  rw [matrix, ← QMat.mul_assoc, QMat.unitRow_mul_unitCol_self, QMat.one_mul]

theorem colorZ (i : Fin a) : color (z i) = .E :=
  (frameValid a).color_mark _ (mark_mem i)

theorem markerInt (i : Fin a) : (QMat.unitRow (z i)).Integral True (fun _ => .E) color := by
  have h := QMat.Graded.unitRow (K := Color.intCoeff True) (c := color) (z i)
  rw [colorZ i] at h
  exact h

theorem rowInt (v : Fin a → ℤ) : (row v).Integral True (fun _ => .E) color := by
  refine QMat.Graded.sum fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact (markerInt i).zsmul _

theorem matrixInt (v : Fin a → ℤ) : (matrix v).Integral True color color :=
  (QMat.Graded.unitCol 0).mul (rowInt v)

theorem pullCenter (v : Fin a → ℤ) : (center a).pull (matrix v) = S v := by
  rw [center, width_nsmul_pull, ← QMat.sq_unitRow, ← QMat.sq_mul, select,
    S, Nat.cast_smul_eq_nsmul]

open CategoryTheory in
theorem matrixAxis (E : Curve) (v : Fin a → ℤ) :
    E.lin kbI color color (matrix v) ≫ Ec.projE E 0 =
      ∑ i, v i • Ec.projE E (z i) := by
  change _ ≫ E.axisAt KB .E color 0 =
    ∑ i, v i • E.axisAt KB .E color (z i)
  rw [← E.row_unitRow_any kbI,
    ← E.row_mul (a := .E) kbI (QMat.Graded.unitRow (c := color) 0) (matrixInt v), select]
  unfold row
  simp only [Int.cast_smul_eq_zsmul]
  change E.row kbI .E color (∑ i, v i • QMat.unitRow (z i)) = _
  generalize (Finset.univ : Finset (Fin a)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, E.row_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm,
      E.row_add kbI ((markerInt i).zsmul _), E.row_zsmul kbI (markerInt i), ih,
      E.row_unitRow_any, add_comm]

theorem tubeOfThick {P : Fin a → E.Point KB} {v : Fin a → ℤ}
    (rel : ∑ i, v i • P i = 0) {D : ℕ} (ha : 0 < a) (hD : 0 < D)
    {R : LR KB} {w : Ec.world E R} (hw : Thick z P D w) :
    Tube E a D (E.lin kbI color color (matrix v) w) := by
  let f := (Curve.Proj.mapAddHom (algebraMap KB R)).comp (E.project KB).toAddMonoidHom
  let q (i : Fin a) : E.Proj R := Ec.projE E (z i) w
  let δ i : E.Proj R := v i • (q i - f (P i))
  have e : ∑ i, v i • f (P i) = 0 := by
    rw [← map_zero f, ← rel, map_sum]
    simp_rw [map_zsmul]
  have eq : ∑ i, δ i = ∑ i, v i • q i := by
    calc
      _ = ∑ i, (v i • q i - v i • f (P i)) :=
        Finset.sum_congr rfl fun i _ => smul_sub (v i) (q i) (f (P i))
      _ = _ := by rw [Finset.sum_sub_distrib, e, sub_zero]
  have hd (i) : (δ i).z ^ (4 * D^2) = 0 :=
    nilZsmul (P := q i - f (P i)) (hw i) (v i)
  have nil := nilSum hd Finset.univ
  rw [Finset.card_univ, Fintype.card_fin,
    show a * (4 * D^2) = 4 * a * D^2 by ring,
    max_eq_right (by exact Nat.succ_le_of_lt (by positivity)), eq] at nil
  rw [Tube, ← Space.comp_apply, matrixAxis, Hom.sum_apply]
  simp only [Hom.zsmul_apply]
  exact nil

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

/-!
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
Apache-2.0, BSD/RADCOM/{LitMult/Bridge,C15/Endpoint/Splitting}.lean.
Canonical tower representatives and the passage from a single patch at
the center to a splitting pair for every integral relation. Only the two
chosen multipliers require arithmetic compatibility with substitution.
-/
noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32

open Filter
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.SeedC03 (RP Abs NF)

def canonical (T : Tower) [T.CoreBridge] : BaseMultSpec T where
  baseMult d s D := T.levelSection D d s
  baseMult_mem D s n := T.levelSection_mem n D s

variable {a : ℕ} {T : Tower} [T.Bridge] [T.Levels] {gs : GaugeSpec T.E}

theorem canonicalPull {L : HMat ℕ} {B : QMat ℕ ℕ} {s : T.A}
    (hB : B.Integral True color color) (hL : L.Allowed) (hs : s ∈ T.H L) :
    (canonical T).baseMult (L.pull B) (T.pull B s) =ᶠ[divFilter]
      LitMult.pull L B ((canonical T).baseMult L s) := by
  filter_upwards [divFilter.eventually_pos, HMat.Graded.eventually_doubled_sq hL,
    T.eventually_level hs] with D hD hd h
  exact T.levelSection_pull hD hd hB rfl h

/-- Gauge compatibility on the two literal sequences of the selected patch. -/
structure Stable {E : Curve} (gs : GaugeSpec E) (a : ℕ) (s : LitMult E) : Prop where
  fieldOfDef (w : Fin a → ℤ) (F : NF) : ∀ᶠ D in divFilter,
    gs.isOver F (s D) → gs.isOver F (LitMult.pull (center a) (matrix w) s D)
  size (w : Fin a → ℤ) : ∀ᶠ D in divFilter, ∀ {r : RP} (v : Abs r) (b : ℝ),
    LineLE gs (Ec.dLine E D (center a)) v (s D) b →
    LineLE gs (Ec.dLine E D (S w)) v (LitMult.pull (center a) (matrix w) s D) b

theorem pullGood {E : Curve} {γ : GaugeSpec E} {s : LitMult E} {C : ℝ}
    (w : Fin a → ℤ) (h : Good γ (center a) s C) (stable : Stable γ a s) :
    Good γ ((center a).pull (matrix w)) (LitMult.pull (center a) (matrix w) s) C := by
  let _ := cubeLaw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pullCenter]
    exact (widthS w).allowed
  · filter_upwards [h.mem, HMat.Graded.eventually_doubled_sq h.allowed] with D hD hd
    rw [Ec.dLine, ← width_nsmul_pull]
    exact E.widthPull_mem kbI hd (matrixInt w) hD
  · obtain ⟨F,hF⟩ := h.isOver
    refine ⟨F, ?_⟩
    filter_upwards [hF, stable.fieldOfDef w F] with D hf he
    exact he hf
  · obtain ⟨n, hn, hn'⟩ := h.bound
    refine ⟨n, hn, ?_⟩
    filter_upwards [hn', stable.size w] with D hb hs
    intro r v
    rw [pullCenter]
    exact hs v _ (hb v)

def AxisAt (a : ℕ) (gs : GaugeSpec T.E) : Prop :=
  ∃ C : ℝ, ∃ p : Patch T gs (canonical T) (center a) (Tube T.E a) C,
    ∀ i, Stable gs a (p.τ i)

variable [T.Laws] {C : ℝ}

theorem transport (p : Patch T gs (canonical T) (center a) (Tube T.E a) C)
    (stable : ∀ i, Stable gs a (p.τ i)) {P : Fin a → T.E.Point KB} {w : Fin a → ℤ}
    (ha : 0 < a) (rel : (∑ i, w i • P i) = 0) :
    Nonempty (Patch T gs (canonical T) (S w) (Thick z P) C) := by
  let _ := cubeLaw
  have hB := matrixInt w
  have hL := (p.good false).allowed
  have mem (i) : p.φ i ∈ T.H (dbl (center a)) :=
    match i with
    | false => p.pen.left
    | true => p.pen.right
  have hrep (i) : rep (canonical T) ((center a).pull (matrix w)) (T.pull (matrix w) (p.φ i))
      =ᶠ[divFilter] LitMult.pull (dbl (center a)) (matrix w)
        (rep (canonical T) (center a) (p.φ i)) := by
    rw [rep, dbl, ← HMat.add_pull]
    exact canonicalPull hB (hL.add hL) (mem i)
  rw [← pullCenter]
  refine ⟨⟨fun i => T.pull (matrix w) (p.φ i), ?_,
    fun i => LitMult.pull (center a) (matrix w) (p.τ i),
    fun i => pullGood w (p.good i) (stable i), ?_⟩⟩
  · rw [dbl, ← HMat.add_pull]
    exact p.pen.pull hB.coeff
  filter_upwards [p.split, HMat.Graded.eventually_doubled_sq hL,
    eventually_all.mpr hrep, divFilter.eventually_pos] with D h hd he hD
  obtain ⟨V,hV,eq⟩ := h
  refine ⟨T.E.widthPull kbI color color (D ^ 2 • center a) (matrix w) V, ?_,
    fun i {R} x hx => ?_⟩
  · rw [Ec.dLine, ← width_nsmul_pull]
    exact T.E.widthPull_mem kbI hd hB hV
  rw [he i, LitMult.pull, LitMult.pull, ← Fn.mul_apply, ← T.E.widthPull_mul kbI hd hd hB]
  rw [show D^2 • center a + D^2 • center a = D^2 • dbl (center a) from (smul_add ..).symm]
  rw [Curve.widthPull, Line.cpull_apply, Line.cpull_apply, Fn.mul_apply,
    eq i _ (tubeOfThick rel ha hD hx)]

theorem splitFromAxis (ha : 0 < a) (axis : AxisAt a gs) (rect : RectangleAt a gs) :
    SplitAt a gs (canonical T) := by
  obtain ⟨C, p, stable⟩ := axis
  exact buildSplit ⟨C, fun _ _ rel => transport p stable ha rel⟩ rect

end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Filter CategoryTheory
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.SeedC03 (Coh RP NF Abs)
open Curve
open scoped Classical

def TestAdmissible (a : ℕ) {E : Curve} (gs : GaugeSpec E) : Prop :=
  ∀ (i : Fin a) (d : Coord) (x : Option KB), RationalLabel x →
    Adm gs (d.width (z i) 2) (d.ell E gs (z i) x 2)

section
variable {T : Tower} [T.Bridge]
structure AdmissibleRules (gs : GaugeSpec T.E) (bm : BaseMultSpec T) : Prop where
  base {D : HMat ℕ} {s : T.A} : D.Allowed → s ∈ T.H D → Adm gs D (bm.baseMult D s)
  product {D F : HMat ℕ} {x y : LitMult T.E} :
    Adm gs D x → Adm gs F y → Adm gs (D+F) (x*y)
  difference {D : HMat ℕ} {x y : LitMult T.E} :
    Adm gs D x → Adm gs D y → Adm gs D (x-y)
end

namespace L

/-- Restrict a section to the origin in the residue field. -/
def atO {E : Curve} (s : (Ec.world E).Fn) : KB := s (R := LR.self KB) 0

/-- Local arithmetic test at the origin with pointwise detection of the
nonvanishing locus. Only used to check the geometric and ticket hypotheses. -/
def origin (E : Curve) : GaugeSpec E where
  size v _ s := fun {_} x => max (v.abs (atO s)) (if s x = 0 then 0 else 1)
  isOver F s := atO s ∈ F
  deck _ t := (AG.Space.translate t).comap.toLinearMap
  thetaDeck _ _ t := (AG.Space.translate t).comap
  normScale _ := 1
  normScale_pos _ := Nat.one_pos
  wallCost := 0
  wallCost_nonneg := le_rfl
  denom _ := 1
  denom_pos _ := Nat.one_pos

def proj0 (E : Curve) : Ec.world E ⟶ E.X KB := E.axis KB color 0

def embed0 (E : Curve) : E.X KB ⟶ Ec.world E :=
  vary (F := fun i => ((color i).curve E).X KB) 0 0

abbrev halfIndex (a D : ℕ) := 4 * a * D^2

/-- Bad-prime denominator clearing scale (gs.normScale .E)^(2*k), matching
    upstream OAI/NumberTheory/BSD/RADCOM/C15/Endpoint/Axis.lean:26 verbatim. -/
def scale (E : Curve) (gs : GaugeSpec E) (k : ℕ) : KB := (gs.normScale .E : KB) ^ (2 * k)

/-- The monomials surviving division by X^k on Z^k = 0, scaled by `scale E gs k`. -/
def head (E : Curve) (gs : GaugeSpec E) (k : ℕ) (p : Pole (4*k)) : (E.X KB).Fn :=
  if k ≤ xp p then
    scale E gs k • (E.sx KB ^ (xp p-k) * E.sy KB ^ yp p * E.sz KB ^ (4*k-p.val))
  else 0

def coeff (E : Curve) (k : ℕ) (s : (E.X KB).Fn) : Pole (4*k) → KB :=
  if h : s ∈ ((4*k) • E.theta KB).sects then (E.mono_expansion KB h).choose
  else 0

def truncateX (E : Curve) (gs : GaugeSpec E) (k : ℕ) (s : (E.X KB).Fn) : (E.X KB).Fn :=
  ∑ p, coeff E k s p • head E gs k p

def pencil (T : Tower) (a : ℕ) (i : Bool) : T.A :=
  bif i then (T.sz 0 ^ 2)^depth a else T.sx 0 ^ depth a

def halves (T : Tower) [T.Bridge] (a : ℕ) (gs : GaugeSpec T.E) (i : Bool) : LitMult T.E :=
  fun D => (proj0 T.E).comap (truncateX T.E gs (halfIndex a D)
    ((embed0 T.E).comap (rep (canonical T) (center a) (pencil T a i) D)))

/-- Only arithmetic estimates, no global section or splitting assumptions.
The constructor may choose a different arithmetic gauge for the order problem. -/
structure CenterBounds (T : Tower) [T.Bridge] (a : ℕ) (gs : GaugeSpec T.E) : Prop where
  definedOver (i : Bool) : ∃ F : NF, ∀ᶠ D in divFilter, gs.isOver F (halves T a gs i D)
  cost : ∃ C : ℝ, ∀ i : Bool, ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter,
    ∀ ⦃r : RP⦄ (v : Abs r), LineLE gs (Ec.dLine T.E D (center a)) v (halves T a gs i D)
      (kCost r n * archLoss r (Real.exp (C * (D : ℝ) ^ 2)))
  stable (i : Bool) : Stable gs a (halves T a gs i)

/-- The tensor proof needs only the two unit extensions, never integrality
at an unrelated gauge. The two fits refer to the original frames. -/
class Products {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a) (gs : GaugeSpec T.E) : Prop where
  unit : M.obj ⊥ 0 = 1
  obj_add {b c Q R} : Frame.Apart b c → b.OK Q → c.OK R →
    M.obj (b ⊔ c) (Q + R) = M.obj b Q * M.obj c R
  mult {b c Q R d e m n} :
    Frame.Apart b c → b.Fits Q d → c.Fits R e → Adm gs d m → Adm gs e n →
    (m = 1 ∨ n = 1) →
    M.mult (b ⊔ c) (Q + R) (d + e) (m * n) = M.mult b Q d m * M.mult c R e n

def AxisTask : Prop :=
  ∀ (T : Tower) [T.Bridge] [T.Levels] [T.Laws] (a : ℕ), 0 < a →
    CenterBounds T a (origin T.E) ∧ Adm (origin T.E) 0 1 ∧ TestAdmissible a (origin T.E) ∧
    ∀ gs : GaugeSpec T.E, CenterBounds T a gs → AxisAt (T := T) a gs

def RectangleTask : Prop :=
  ∀ (T : Tower) (a : ℕ), 0 < a → ∀ gs : GaugeSpec T.E, RectangleAt (T := T) a gs

def TicketTask : Prop :=
  ∀ (T : Tower) (a : ℕ) (W : Coh) [W.Here] (gs : GaugeSpec T.E),
    (∃ M : Mix T W a, Products M gs) ∧
    ∀ M : Mix T W a, Products M gs → Adm gs 0 1 → TestAdmissible a gs → TicketOps gs M

end L
end Conjectures.Bsd.MegaC14C15.Endpoint.W32
end

