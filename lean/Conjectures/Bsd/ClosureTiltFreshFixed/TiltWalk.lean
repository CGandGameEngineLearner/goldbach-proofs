import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceMod
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceWalk
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceExcess
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceMul
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.HeatSLaw
import Conjectures.Bsd.ClosureTiltFreshFixed.HeatCore
import Conjectures.Bsd.ClosureTiltFreshFixed.TiltBase

/-!
Proof of `Conjectures.Bsd.ClosureTiltFreshFixed`:
given a pairwise coprime sequence of places `v : ℕ → W.Place` and `W.Dense`,
every `W.Strict`, `W.Metric`, `W.TensorCompat` coherent structure satisfies
`W.TiltCompat`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Main

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.Mod
open Conjectures.Bsd.TiltFresh.Walk Conjectures.Bsd.TiltFresh.Excess
open Conjectures.Bsd.TiltFresh.Mul Conjectures.Bsd.TiltFresh.PTensor
open Conjectures.Bsd.TiltFresh.HeatH Conjectures.Bsd.TiltFresh.TiltH
open scoped Classical

section LFlagDist

variable {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
  [G.Length] [G.ProductLength] [G.Complete]

private lemma g_inf_mul_right {X Y : G.Ob} {U V : G.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full) :
    (U * Y.full) ⊓ (V * Y.full) = (U ⊓ V) * Y.full := by
  let q := Arr.comp (X.proj V) (X.incl U)
  have hq_ker : q.ker = (X.incl U).comap V := by
    rw [Arr.ker, comap_comp (X.proj V) (X.incl U) (by rw [proj_src, incl_tgt]), ← Arr.ker, proj_ker hV]
  have hex : Exact (q.src.incl q.ker) q :=
    ⟨by rw [incl_tgt], incl_im (ker_le_full q)⟩
  have hexY := Biexact.flat Y hex
  have hkerY : (q * Y.id).ker = q.ker * Y.full := by
    rw [← hexY.eq, im_mul_id, incl_im (ker_le_full q)]
  have hcomp : q * Y.id = Arr.comp (X.proj V * Y.id) (X.incl U * Y.id) := by
    rw [← comp_mul_comp (by rw [proj_src, incl_tgt]) rfl, show Arr.comp Y.id Y.id = Y.id from id_comp Y.id]
  have hcom : (X.incl U * Y.id).comap (V * Y.full) = q.ker * Y.full := by
    rw [← ker_proj_mul_id (Biexact.flat Y) hV, Arr.ker,
      ← comap_comp (X.proj V * Y.id) (X.incl U * Y.id)
        (by rw [Tensor.src_mul, Tensor.tgt_mul, proj_src, incl_tgt]; rfl), ← hcomp]
    exact hkerY
  calc (U * Y.full) ⊓ (V * Y.full)
      = (V * Y.full) ⊓ (X.incl U * Y.id).im := by rw [im_mul_id, incl_im hU, inf_comm]
    _ = (X.incl U * Y.id).map ((X.incl U * Y.id).comap (V * Y.full)) := (Cat.map_comap _ _).symm
    _ = (X.incl U * Y.id).map (q.ker * Y.full) := by rw [hcom]
    _ = (X.incl U).map ((X.incl U).comap V) * Y.full := by
        have h1 := map_mul_cut (f := X.incl U) (g := Y.id) (U := q.ker) (V := Y.id.src.full) (ker_le_full q) le_rfl
        rw [show Y.id.src = Y from rfl, show Y.id.map Y.full = Y.full from map_id le_rfl] at h1
        rw [h1, hq_ker]
    _ = (U ⊓ V) * Y.full := by rw [comap_incl hU]

private lemma g_inf_mul_left {X Y : G.Ob} {U V : G.Cut} (hU : U ≤ Y.full) (hV : V ≤ Y.full) :
    (X.full * U) ⊓ (X.full * V) = X.full * (U ⊓ V) := by
  have hsw : (X.swap Y).map ((X.full * U) ⊓ (X.full * V)) =
      (X.swap Y).map (X.full * U) ⊓ (X.swap Y).map (X.full * V) :=
    mono_map_inf (swap_iso X Y).1 (by rw [(swap_on X Y).src]; exact mul_le_full_cut le_rfl hU)
      (by rw [(swap_on X Y).src]; exact mul_le_full_cut le_rfl hV)
  rw [Rectangle.map_swap le_rfl hU, Rectangle.map_swap le_rfl hV, g_inf_mul_right hU hV] at hsw
  have heq : (X.swap Y).map (X.full * (U ⊓ V)) = (U ⊓ V) * X.full :=
    Rectangle.map_swap le_rfl (inf_le_left.trans hU)
  exact mono_map_inj (swap_iso X Y).1
    (by rw [(swap_on X Y).src]; exact inf_le_left.trans (mul_le_full_cut le_rfl hU))
    (by rw [(swap_on X Y).src]; exact mul_le_full_cut le_rfl (inf_le_left.trans hU))
    (hsw.trans heq.symm)

private lemma pair_lFlag_ind (X Y : G.Ob) (x : X.Flag) (U : Set.Iic X.full) :
    pair (X.lFlag Y x) (indic ((X * Y).full.bound ((U : G.Cut) * Y.full))) =
      Y.rk * pair x (indic U) := by
  rw [← integral_layer_pair, ← integral_layer_pair, ← integral_const_mul]
  congr 1; funext t
  have hU_le : (U : G.Cut) * Y.full ≤ (X * Y).full := mul_le_full_cut U.2 le_rfl
  have hval : ∀ s, len ((X.lFlag Y x).atCut s ⊓ ((U : G.Cut) * Y.full ⊓ (X * Y).full)) =
      Y.rk * len (x.atCut s ⊓ (U : G.Cut)) := fun s => by
    rw [inf_eq_left.mpr hU_le, atCut_lFlag, g_inf_mul_right (atCut_le x s) U.2,
      ProductLength.len_mul (inf_le_left.trans (atCut_le x s)) le_rfl, mul_comm]; rfl
  have htop : len ((X * Y).full ⊓ ((U : G.Cut) * Y.full ⊓ (X * Y).full)) =
      Y.rk * len (X.full ⊓ (U : G.Cut)) := by
    rw [inf_eq_left.mpr hU_le, inf_eq_right.mpr hU_le, inf_eq_right.mpr U.2,
      ProductLength.len_mul U.2 le_rfl, mul_comm]; rfl
  simp only [layer, indic, pair_ind]
  change len ((X.lFlag Y x).atCut t ⊓ ((U : G.Cut) * Y.full ⊓ (X * Y).full)) -
      (if t ≤ 0 then len ((X * Y).full ⊓ ((U : G.Cut) * Y.full ⊓ (X * Y).full)) else 0) =
    Y.rk * (len (x.atCut t ⊓ (U : G.Cut)) - if t ≤ 0 then len (X.full ⊓ (U : G.Cut)) else 0)
  rw [hval t, htop]; split_ifs <;> ring

private lemma pair_lFlag (X Y : G.Ob) (x x' : X.Flag) :
    pair (X.lFlag Y x) (X.lFlag Y x') = Y.rk * pair x x' := by
  rw [HeckeWeil.AR.pair_comm (X.lFlag Y x), ← integral_layer_pair, HeckeWeil.AR.pair_comm x, ← integral_layer_pair,
    ← integral_const_mul]
  congr 1; funext t
  have htop : pair (X.lFlag Y x) (indic ⊤) = Y.rk * pair x (indic ⊤) := by
    have h1 := pair_lFlag_ind X Y x ⊤
    have hb : (X * Y).full.bound ((⊤ : Set.Iic X.full).1 * Y.full) = ⊤ := Subtype.ext (by
      change X.full * Y.full ⊓ (X * Y).full = (X * Y).full
      rw [Rectangle.full_mul, inf_idem])
    rwa [hb] at h1
  have ht : pair (X.lFlag Y x) (indic (cut (X.lFlag Y x') t)) = Y.rk * pair x (indic (cut x' t)) := by
    rw [cut_lFlag]; exact pair_lFlag_ind X Y x (cut x' t)
  simp only [layer, indic] at ht htop ⊢
  rw [HeckeWeil.AR.pair_comm (ind (cut (X.lFlag Y x') t)), HeckeWeil.AR.pair_comm (ind ⊤),
    HeckeWeil.AR.pair_comm (ind (cut x' t)), HeckeWeil.AR.pair_comm (ind ⊤), ht, htop]
  split_ifs <;> ring

private lemma pair_rFlag_ind (X Y : G.Ob) (y : Y.Flag) (V : Set.Iic Y.full) :
    pair (X.rFlag Y y) (indic ((X * Y).full.bound (X.full * (V : G.Cut)))) =
      X.rk * pair y (indic V) := by
  rw [← integral_layer_pair, ← integral_layer_pair, ← integral_const_mul]
  congr 1; funext t
  have hV_le : X.full * (V : G.Cut) ≤ (X * Y).full := mul_le_full_cut le_rfl V.2
  have hval : ∀ s, len ((X.rFlag Y y).atCut s ⊓ (X.full * (V : G.Cut) ⊓ (X * Y).full)) =
      X.rk * len (y.atCut s ⊓ (V : G.Cut)) := fun s => by
    rw [inf_eq_left.mpr hV_le, atCut_rFlag, g_inf_mul_left (atCut_le y s) V.2,
      ProductLength.len_mul le_rfl (inf_le_left.trans (atCut_le y s))]; rfl
  have htop : len ((X * Y).full ⊓ (X.full * (V : G.Cut) ⊓ (X * Y).full)) =
      X.rk * len (Y.full ⊓ (V : G.Cut)) := by
    rw [inf_eq_left.mpr hV_le, inf_eq_right.mpr hV_le, inf_eq_right.mpr V.2,
      ProductLength.len_mul le_rfl V.2]; rfl
  simp only [layer, indic, pair_ind]
  change len ((X.rFlag Y y).atCut t ⊓ (X.full * (V : G.Cut) ⊓ (X * Y).full)) -
      (if t ≤ 0 then len ((X * Y).full ⊓ (X.full * (V : G.Cut) ⊓ (X * Y).full)) else 0) =
    X.rk * (len (y.atCut t ⊓ (V : G.Cut)) - if t ≤ 0 then len (Y.full ⊓ (V : G.Cut)) else 0)
  rw [hval t, htop]; split_ifs <;> ring

private lemma pair_rFlag (X Y : G.Ob) (y y' : Y.Flag) :
    pair (X.rFlag Y y) (X.rFlag Y y') = X.rk * pair y y' := by
  rw [HeckeWeil.AR.pair_comm (X.rFlag Y y), ← integral_layer_pair, HeckeWeil.AR.pair_comm y, ← integral_layer_pair,
    ← integral_const_mul]
  congr 1; funext t
  have htop : pair (X.rFlag Y y) (indic ⊤) = X.rk * pair y (indic ⊤) := by
    have h1 := pair_rFlag_ind X Y y ⊤
    have hb : (X * Y).full.bound (X.full * (⊤ : Set.Iic Y.full).1) = ⊤ := Subtype.ext (by
      change X.full * Y.full ⊓ (X * Y).full = (X * Y).full
      rw [Rectangle.full_mul, inf_idem])
    rwa [hb] at h1
  have ht : pair (X.rFlag Y y) (indic (cut (X.rFlag Y y') t)) = X.rk * pair y (indic (cut y' t)) := by
    rw [cut_rFlag]; exact pair_rFlag_ind X Y y (cut y' t)
  simp only [layer, indic] at ht htop ⊢
  rw [HeckeWeil.AR.pair_comm (ind (cut (X.rFlag Y y') t)), HeckeWeil.AR.pair_comm (ind ⊤),
    HeckeWeil.AR.pair_comm (ind (cut y' t)), HeckeWeil.AR.pair_comm (ind ⊤), ht, htop]
  split_ifs <;> ring

private lemma dist_lFlag_eq (X Y : G.Ob) (x x' : X.Flag) :
    dist (X.lFlag Y x) (X.lFlag Y x') = Real.sqrt Y.rk * dist x x' := by
  have hsq : dist (X.lFlag Y x) (X.lFlag Y x') ^ 2 = (Real.sqrt Y.rk * dist x x') ^ 2 := by
    rw [dist_sq_eq, mul_pow, Real.sq_sqrt (g_rk_nonneg Y), dist_sq_eq,
      pair_lFlag, ← pair_self, ← pair_self, ← pair_self, ← pair_self,
      pair_lFlag, pair_lFlag]; ring
  have hnn := mul_nonneg (Real.sqrt_nonneg Y.rk) (dist_nonneg (x := x) (y := x'))
  exact le_antisymm (le_of_sq_le_sq hsq.le hnn) (le_of_sq_le_sq hsq.symm.le dist_nonneg)

private lemma dist_rFlag_eq (X Y : G.Ob) (y y' : Y.Flag) :
    dist (X.rFlag Y y) (X.rFlag Y y') = Real.sqrt X.rk * dist y y' := by
  have hsq : dist (X.rFlag Y y) (X.rFlag Y y') ^ 2 = (Real.sqrt X.rk * dist y y') ^ 2 := by
    rw [dist_sq_eq, mul_pow, Real.sq_sqrt (g_rk_nonneg X), dist_sq_eq,
      ← pair_self, ← pair_self, ← pair_self, ← pair_self,
      pair_rFlag, pair_rFlag, pair_rFlag]; ring
  have hnn := mul_nonneg (Real.sqrt_nonneg X.rk) (dist_nonneg (x := y) (y := y'))
  exact le_antisymm (le_of_sq_le_sq hsq.le hnn) (le_of_sq_le_sq hsq.symm.le dist_nonneg)

theorem dist_tensorFlag_le (X Y : G.Ob) (x x' : X.Flag) (y y' : Y.Flag) :
    dist (X.tensorFlag Y x y) (X.tensorFlag Y x' y') ≤
      Real.sqrt Y.rk * dist x x' + Real.sqrt X.rk * dist y y' := by
  rw [Ob.tensorFlag, Ob.tensorFlag]
  exact (dist_cadd_le _ _ _ _).trans_eq (by rw [dist_lFlag_eq, dist_rFlag_eq])

end LFlagDist

section FreshProof

variable {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]

theorem anchor_castFlag {U V : W.G.Ob} (e : U = V) {w : V.Flag} (h0 : anchor 0 ≤ w) :
    anchor 0 ≤ castFlag e w := by subst e; exact h0

theorem pair_castFlag_indic {U V : W.G.Ob} (e : U = V) (w : V.Flag) (Y : W.G.Cut) :
    pair (castFlag e w) (indic (U.full.bound Y)) = pair w (indic (V.full.bound Y)) := by
  subst e; rfl

theorem cutSeq_congr (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    {x₁ x₂ : (W.η.ob A).Flag} (g₁ : SGrid x₁) (g₂ : SGrid x₂)
    (hx : ∀ t, x₁.atCut t = x₂.atCut t) (hn : g₁.n = g₂.n)
    (hv : ∀ k : Fin (g₁.n + 1), g₁.val k = g₂.val ⟨k.val, by omega⟩)
    (k : Fin (g₁.n + 1)) :
    cutSeq v s hs A g₁ k = cutSeq v s hs A g₂ ⟨k.val, by omega⟩ := by
  induction k using Fin.induction with
  | zero =>
    change (v.line (s * g₁.val 0)).full * A.full = (v.line (s * g₂.val 0)).full * A.full
    rw [hv 0]; rfl
  | succ i ih =>
    have hi : i.val < g₂.n := by omega
    let i' : Fin g₂.n := ⟨i.val, hi⟩
    have hs1 : (⟨i.succ.val, by omega⟩ : Fin (g₂.n + 1)) = i'.succ := rfl
    have ih' : cutSeq v s hs A g₁ i.castSucc = cutSeq v s hs A g₂ i'.castSucc := ih
    rw [cutSeq_succ, hs1, cutSeq_succ, ih']
    have hv_s : g₁.val i.succ = g₂.val i'.succ := hv i.succ
    have hv_c : g₁.val i.castSucc = g₂.val i'.castSucc := hv i.castSucc
    have hli_eq : ∀ {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂),
        a₁ = a₂ → b₁ = b₂ → lineIncl v h₁ = lineIncl v h₂ := by
      rintro _ _ _ _ h₁ h₂ rfl rfl; rfl
    have hli := hli_eq (mul_le_mul_of_nonneg_left (g₁.strictMono i.castSucc_lt_succ).le hs)
      (mul_le_mul_of_nonneg_left (g₂.strictMono i'.castSucc_lt_succ).le hs)
      (congrArg (s * ·) hv_c) (congrArg (s * ·) hv_s)
    rw [hli, hv_s, hx]

theorem modAt_congr (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    {x₁ x₂ : (W.η.ob A).Flag} (g₁ : SGrid x₁) (g₂ : SGrid x₂)
    (hx : ∀ t, x₁.atCut t = x₂.atCut t) (hn : g₁.n = g₂.n)
    (hv : ∀ k : Fin (g₁.n + 1), g₁.val k = g₂.val ⟨k.val, by omega⟩) :
    modAt v s hs A g₁ = modAt v s hs A g₂ := by
  unfold modAt
  have hlast : g₁.val (Fin.last g₁.n) = g₂.val (Fin.last g₂.n) := by
    simpa [Fin.last, hn] using hv (Fin.last g₁.n)
  have hcs := cutSeq_congr v s hs A g₁ g₂ hx hn hv (Fin.last g₁.n)
  have hfl : (⟨(Fin.last g₁.n).val, by omega⟩ : Fin (g₂.n + 1)) = Fin.last g₂.n :=
    Fin.ext (by simp [Fin.last, hn])
  rw [hfl] at hcs
  rw [hlast, hcs]

theorem tensorFlag_castFlag {U₁ V₁ U₂ V₂ : W.G.Ob} (e₁ : U₁ = V₁) (e₂ : U₂ = V₂)
    (x : V₁.Flag) (y : V₂.Flag) (t : ℝ) :
    (U₁.tensorFlag U₂ (castFlag e₁ x) (castFlag e₂ y)).atCut t =
      (V₁.tensorFlag V₂ x y).atCut t := by subst e₁; subst e₂; rfl

-- Clean dependent-free wrapper
structure WalkState (W : Coh) (A₀ : W.C.Ob) where
  ob : W.C.Ob
  bundle : W.Bundle ob
  eta : W.η.ob A₀ = W.η.ob ob
  reg : ∀ Z, W.Reg ob Z ↔ W.Reg A₀ Z
  below : W.Below A₀ ob

theorem below_trans {A B C : W.C.Ob} (h1 : W.Below A B) (h2 : W.Below B C) : W.Below A C := by
  obtain ⟨hA, hB, ⟨_, hAB⟩, f, hf_on, hf_eta⟩ := h1.toIntegral
  obtain ⟨_, hC, ⟨_, hBC⟩, g, hg_on, hg_eta⟩ := h2.toIntegral
  have hAB' : W.η.ob A = W.η.ob B := hAB
  refine ⟨⟨hA, hC, ⟨rfl, hAB'.trans hBC⟩, Arr.comp g f, on_comp hg_on hf_on, ?_⟩⟩
  rw [map_arr_comp W.η (hf_on.tgt.trans hg_on.src.symm), hg_eta, hf_eta, ← hAB']
  exact id_comp (W.η.ob A).id

theorem step_state (v : W.Place) (s : ℝ) (hs : 0 ≤ s)
    {A₀ : W.C.Ob} (B : WalkState W A₀) (x : (W.η.ob A₀).Flag) (g : SGrid x)
    (hreg : ∀ i, W.Reg A₀ (x.atCut (g.val i))) :
    ∃ B' : WalkState W A₀,
      B'.ob = modAt v s hs B.ob (castSGrid B.eta.symm g) ∧
      W.Below B.ob B'.ob := by
  have hregB : ∀ i, W.Reg B.ob ((castFlag B.eta.symm x).atCut ((castSGrid B.eta.symm g).val i)) := fun i => by
    rw [atCut_castFlag]; exact (B.reg _).mpr (hreg i)
  let ob' := modAt v s hs B.ob (castSGrid B.eta.symm g)
  have hbelow : W.Below B.ob ob' := below_modAt v s hs B.ob B.bundle (castSGrid B.eta.symm g) hregB
  have hSR := SameRat.of_below hbelow
  refine ⟨⟨ob', hSR.right, B.eta.trans hSR.eta, fun Z => (hSR.reg Z).symm.trans (B.reg Z),
    below_trans B.below hbelow⟩, rfl, hbelow⟩

def walkStep (v : ℕ → W.Place) (N : ℕ) {A₀ : W.C.Ob} (hA₀ : W.Bundle A₀)
    (x : (W.η.ob A₀).Flag) (g : SGrid x) (hreg : ∀ i, W.Reg A₀ (x.atCut (g.val i))) :
    List ℕ → WalkState W A₀
  | [] => ⟨A₀, hA₀, rfl, fun _ => Iff.rfl, ⟨⟨hA₀, hA₀, ⟨rfl, rfl⟩, A₀.id, on_id A₀, map_arr_id W.η A₀⟩⟩⟩
  | i :: l =>
    let B := walkStep v N hA₀ x g hreg l
    let s := 1 / ((N : ℝ) * (v i).weight)
    have hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)
    (step_state (v i) s hs B x g hreg).choose

theorem walkStep_cons_eq (v : ℕ → W.Place) (N : ℕ) {A₀ : W.C.Ob} (hA₀ : W.Bundle A₀)
    (x : (W.η.ob A₀).Flag) (g : SGrid x) (hreg : ∀ i, W.Reg A₀ (x.atCut (g.val i)))
    (i : ℕ) (l : List ℕ) :
    let B := walkStep v N hA₀ x g hreg l
    let s := 1 / ((N : ℝ) * (v i).weight)
    (walkStep v N hA₀ x g hreg (i :: l)).ob =
      modAt (v i) s (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le))
        B.ob (castSGrid B.eta.symm g) :=
  (step_state (v i) _ _ _ x g hreg).choose_spec.1

theorem walkStep_d (v : ℕ → W.Place) (N : ℕ) (hN : 0 < N) {A₀ : W.C.Ob} (hA₀ : W.Bundle A₀)
    (x : (W.η.ob A₀).Flag) (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A₀ (x.atCut (g.val i))) (l : List ℕ) :
    W.d (walkStep v N hA₀ x g hreg l).ob = W.d A₀ + (l.length : ℝ) / N * len x := by
  induction l with
  | nil => simp [walkStep]
  | cons i l ih =>
    let B := walkStep v N hA₀ x g hreg l
    let s := 1 / ((N : ℝ) * (v i).weight)
    have hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)
    rw [walkStep_cons_eq v N hA₀ x g hreg i l]
    have hB0 : anchor 0 ≤ castFlag B.eta.symm x := anchor_castFlag B.eta.symm h0
    have hBr : ∀ k, W.Reg B.ob ((castFlag B.eta.symm x).atCut ((castSGrid B.eta.symm g).val k)) := fun k => by
      rw [atCut_castFlag]; exact (B.reg _).mpr (hreg k)
    have hd := d_modAt (v i) s hs B.ob B.bundle hB0 (castSGrid B.eta.symm g) hBr
    rw [len_castFlag] at hd
    have hw : (v i).weight * s = 1 / (N : ℝ) := by
      dsimp [s]; have hw0 := (v i).pos.ne'; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp
    rw [hd, hw, ih, List.length_cons]; push_cast; ring

theorem walkStep_mul (v : ℕ → W.Place) (N : ℕ) {A B : W.C.Ob}
    (hA : W.Bundle A) (hB : W.Bundle B)
    {x : (W.η.ob A).Flag} {y : (W.η.ob B).Flag}
    (h0x : anchor 0 ≤ x) (h0y : anchor 0 ≤ y)
    (gx : SGrid x) (gy : SGrid y)
    (hrx : ∀ i, W.Reg A (x.atCut (gx.val i)))
    (hry : ∀ j, W.Reg B (y.atCut (gy.val j)))
    (gz : SGrid ((W.η.ob A).tensorFlag (W.η.ob B) x y))
    (hc_last : gz.val (Fin.last gz.n) = gx.val (Fin.last gx.n) + gy.val (Fin.last gy.n))
    (hc_mem : ∀ i j, ∃ k, gz.val k = gx.val i + gy.val j)
    (hrz : ∀ k, W.Reg (A * B) ((castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) x y)).atCut
      ((castSGrid (map_ob_mul W.η A B) gz).val k)))
    (l : List ℕ) :
    (walkStep v N hA x gx hrx l).ob * (walkStep v N hB y gy hry l).ob =
      (walkStep v N (hA.mul hB) (castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) x y))
        (castSGrid (map_ob_mul W.η A B) gz) hrz l).ob := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let BA := walkStep v N hA x gx hrx l
    let BB := walkStep v N hB y gy hry l
    let BC := walkStep v N (hA.mul hB) _ (castSGrid (map_ob_mul W.η A B) gz) hrz l
    let s := 1 / ((N : ℝ) * (v i).weight)
    have hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)
    rw [walkStep_cons_eq v N hA x gx hrx i l,
        walkStep_cons_eq v N hB y gy hry i l,
        walkStep_cons_eq v N (hA.mul hB) _ (castSGrid (map_ob_mul W.η A B) gz) hrz i l]
    have h0x' : anchor 0 ≤ castFlag BA.eta.symm x := anchor_castFlag BA.eta.symm h0x
    have h0y' : anchor 0 ≤ castFlag BB.eta.symm y := anchor_castFlag BB.eta.symm h0y
    have hrx' : ∀ k, W.Reg BA.ob ((castFlag BA.eta.symm x).atCut ((castSGrid BA.eta.symm gx).val k)) := fun k => by
      rw [atCut_castFlag]; exact (BA.reg _).mpr (hrx k)
    have hry' : ∀ k, W.Reg BB.ob ((castFlag BB.eta.symm y).atCut ((castSGrid BB.eta.symm gy).val k)) := fun k => by
      rw [atCut_castFlag]; exact (BB.reg _).mpr (hry k)
    let zB := (W.η.ob BA.ob).tensorFlag (W.η.ob BB.ob) (castFlag BA.eta.symm x) (castFlag BB.eta.symm y)
    let gzB : SGrid zB :=
      ⟨gz.n, gz.val, gz.strictMono, gz.zero_eq,
        fun t ht => Subtype.ext (show zB.atCut t = ⊥ by
          rw [tensorFlag_castFlag BA.eta.symm BB.eta.symm x y t]
          exact congrArg Subtype.val (gz.hi_bot t ht)),
        fun k t hlo hhi => Subtype.ext (show zB.atCut t = zB.atCut (gz.val k.succ) by
          rw [tensorFlag_castFlag BA.eta.symm BB.eta.symm x y t,
            tensorFlag_castFlag BA.eta.symm BB.eta.symm x y (gz.val k.succ)]
          exact congrArg Subtype.val (gz.const k hlo hhi))⟩
    have hmul := modAt_mul (v i) s hs BA.bundle BB.bundle h0x' h0y'
      (castSGrid BA.eta.symm gx) (castSGrid BB.eta.symm gy) hrx' hry' gzB hc_last hc_mem
    refine hmul.trans ?_
    have heq : BA.ob * BB.ob = BC.ob := ih
    have aux : ∀ (O₁ O₂ : W.C.Ob) (e : O₁ = O₂)
        {w₁ : (W.η.ob O₁).Flag} {w₂ : (W.η.ob O₂).Flag} (g₁ : SGrid w₁) (g₂ : SGrid w₂),
        (∀ t, w₁.atCut t = w₂.atCut t) → (hn : g₁.n = g₂.n) →
        (∀ k : Fin (g₁.n + 1), g₁.val k = g₂.val ⟨k.val, by omega⟩) →
        modAt (v i) s hs O₁ g₁ = modAt (v i) s hs O₂ g₂ := by
      rintro O₁ _ rfl w₁ w₂ g₁ g₂ hw hn hv
      exact modAt_congr (v i) s hs O₁ g₁ g₂ hw hn hv
    refine aux (BA.ob * BB.ob) BC.ob heq _ _ (fun t => ?_) rfl (fun _ => rfl)
    rw [atCut_castFlag, tensorFlag_castFlag BA.eta.symm BB.eta.symm x y t, atCut_castFlag, atCut_castFlag]

theorem hprocess_walk {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {A : W.C.Ob} (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) {m : ℕ} (xs : Fin m → (W.η.ob A).Flag) :
    HProcess ((W.D A).tilt (Fin.cons x xs)).slope
      (fun N l =>
        let B := walkStep v N hA x g hreg l
        let t := max 0 (1 - (l.length : ℝ) / N)
        ((W.D B.ob).tilt (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t x) xs j))).slope)
      (g.val (Fin.last g.n)) := by
  refine ⟨fun N hN => by simp [walkStep, div_zero]; rfl, fun N l hlt => ?_⟩
  have hN : 0 < N := (Nat.zero_le l.length).trans_lt hlt
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let B := walkStep v N hA x g hreg l
  let t0 : ℝ := 1 - (l.length : ℝ) / N
  let t1 : ℝ := 1 - ((l.length + 1 : ℕ) : ℝ) / N
  have ht0_nn : 0 ≤ t0 := by
    dsimp [t0]; rw [sub_nonneg, div_le_one hNr]; exact_mod_cast hlt.le
  have ht1_nn : 0 ≤ t1 := by
    dsimp [t1]; rw [sub_nonneg, div_le_one hNr]; exact_mod_cast (Nat.succ_le_of_lt hlt)
  have ht0_eq : max 0 (1 - (l.length : ℝ) / N) = t0 := max_eq_right ht0_nn
  have ht1_eq : max 0 (1 - (((l.length + 1 : ℕ) : ℝ) / N)) = t1 := max_eq_right ht1_nn
  have hD_call : ∀ s, ((W.D B.ob).tilt (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t0 x) xs j))).slope.call s =
      ((W.D B.ob).tilt (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t0 x) xs j))).H s :=
    congrFun (tilt_slope_call B.bundle rfl _)
  have hE_call : ∀ i s,
      let Bi := walkStep v N hA x g hreg (i :: l)
      ((W.D Bi.ob).tilt (fun j => castFlag Bi.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t1 x) xs j))).slope.call s =
      ((W.D Bi.ob).tilt (fun j => castFlag Bi.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t1 x) xs j))).H s := fun i =>
    congrFun (tilt_slope_call (walkStep v N hA x g hreg (i :: l)).bundle rfl _)
  let U := (W.η.ob A).full
  have hmass_eq : ∀ (C : WalkState W A) (z : Fin (m + 1) → (W.η.ob A).Flag),
      ((W.D C.ob).tilt (fun j => castFlag C.eta.symm (z j))).slope.mass = len U := fun C z => by
    rw [tilt_slope_mass C.bundle rfl _]; change len (W.η.ob C.ob).full = len (W.η.ob A).full
    rw [C.eta]
  have hdiff_eq : ∀ i Y, W.Reg B.ob Y →
      let s := 1 / ((N : ℝ) * (v i).weight)
      let hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)
      ((W.D (walkStep v N hA x g hreg (i :: l)).ob).tilt
          (fun j => castFlag (walkStep v N hA x g hreg (i :: l)).eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t1 x) xs j))).deg Y -
      ((W.D B.ob).tilt (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t0 x) xs j))).deg Y =
        excessAt (v i) s hs B.ob (castSGrid B.eta.symm g) Y := fun i Y hY => by
    dsimp only
    have hp_eq : ∀ (C : WalkState W A) (z : Fin (m + 1) → (W.η.ob A).Flag),
        ∑ j, pair (castFlag C.eta.symm (z j)) (indic ((W.η.ob C.ob).full.bound Y)) =
          ∑ j, pair (z j) (indic (U.bound Y)) := fun C z =>
      Finset.sum_congr rfl fun j _ => pair_castFlag_indic C.eta.symm (z j) Y
    rw [Deg.deg_tilt, Deg.deg_tilt, Coh.D_deg, Coh.D_deg, hp_eq, hp_eq,
      walkStep_cons_eq v N hA x g hreg i l,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [pair_dil_left ht1_nn, pair_dil_left ht0_nn]
    have hw : (v i).weight * (1 / ((N : ℝ) * (v i).weight)) = 1 / (N : ℝ) := by
      have := (v i).pos.ne'; have := hNr.ne'; field_simp
    have hpair_B : pair (castFlag B.eta.symm x) (indic ((W.η.ob B.ob).full.bound Y)) =
        pair x (indic (U.bound Y)) := pair_castFlag_indic B.eta.symm x Y
    unfold excessAt
    rw [hpair_B, hw]
    dsimp [t0, t1]; push_cast; ring
  have hmom_eq : ∀ i,
      let Bi := walkStep v N hA x g hreg (i :: l)
      ((W.D Bi.ob).tilt (fun j => castFlag Bi.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t1 x) xs j))).slope.moment =
      ((W.D B.ob).tilt (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t0 x) xs j))).slope.moment := fun i => by
    dsimp only
    let Bi := walkStep v N hA x g hreg (i :: l)
    have hBi_full : (W.η.ob Bi.ob).full = U := congrArg (fun O : W.G.Ob => O.full) Bi.eta.symm
    have hB_full : (W.η.ob B.ob).full = U := congrArg (fun O : W.G.Ob => O.full) B.eta.symm
    rw [tilt_slope_moment Bi.bundle rfl _,
        tilt_slope_moment B.bundle rfl _]
    have e1 := congrArg (((W.D Bi.ob).tilt
      (fun j => castFlag Bi.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t1 x) xs j))).deg) hBi_full
    have e2 := congrArg (((W.D B.ob).tilt
      (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t0 x) xs j))).deg) hB_full
    rw [e1, e2]
    have hregU : W.Reg B.ob U := (B.reg U).mpr (reg_full W hA)
    have hdd := hdiff_eq i U hregU
    have hexU : excessAt (v i) (1 / ((N : ℝ) * (v i).weight))
        (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le))
        B.ob (castSGrid B.eta.symm g) U = 0 := by
      unfold excessAt
      let s := 1 / ((N : ℝ) * (v i).weight)
      let hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)
      let M := modAt (v i) s hs B.ob (castSGrid B.eta.symm g)
      have hB_h0 : anchor 0 ≤ castFlag B.eta.symm x := anchor_castFlag B.eta.symm h0
      have hB_hr : ∀ k, W.Reg B.ob ((castFlag B.eta.symm x).atCut ((castSGrid B.eta.symm g).val k)) := fun k => by
        rw [atCut_castFlag]; exact (B.reg _).mpr (hreg k)
      have hM_full : (W.η.ob B.ob).full = (W.η.ob M).full :=
        congrArg (fun O : W.G.Ob => O.full)
          (SameRat.of_below (below_modAt (v i) s hs B.ob B.bundle (castSGrid B.eta.symm g) hB_hr)).eta
      have hd_M : W.deg M (W.η.ob B.ob).full = W.deg M (W.η.ob M).full := congrArg (W.deg M) hM_full
      rw [hB_full.symm]
      change W.deg M (W.η.ob B.ob).full - W.deg B.ob (W.η.ob B.ob).full -
        (v i).weight * s * pair (castFlag B.eta.symm x) (indic ((W.η.ob B.ob).full.bound (W.η.ob B.ob).full)) = 0
      rw [hd_M, deg_full W (bundle_modAt (v i) s hs B.ob B.bundle (castSGrid B.eta.symm g)),
        deg_full W B.bundle, d_modAt (v i) s hs B.ob B.bundle hB_h0 (castSGrid B.eta.symm g) hB_hr,
        show (W.η.ob B.ob).full.bound (W.η.ob B.ob).full = ⊤ from Subtype.ext (inf_idem _),
        show indic (⊤ : Set.Iic (W.η.ob B.ob).full) = ind ⊤ from rfl,
        ind_top, pair_anchor]; ring
    linarith
  have hB_h0 : anchor 0 ≤ castFlag B.eta.symm x := anchor_castFlag B.eta.symm h0
  have hB_hr : ∀ k, W.Reg B.ob ((castFlag B.eta.symm x).atCut ((castSGrid B.eta.symm g).val k)) := fun k => by
    rw [atCut_castFlag]; exact (B.reg _).mpr (hreg k)
  have hstep := hstep_of_deg
    (D := (W.D B.ob).tilt (fun j => castFlag B.eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t0 x) xs j)))
    (E := fun i => (W.D (walkStep v N hA x g hreg (i :: l)).ob).tilt
      (fun j => castFlag (walkStep v N hA x g hreg (i :: l)).eta.symm (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil t1 x) xs j)))
    hD_call hE_call
    (by rw [hmass_eq, hmass_eq])
    (fun i => by rw [hmass_eq, hmass_eq])
    hmom_eq
    (fun _ _ hx hy => reg_sup W hx hy)
    (fun _ _ hx hy => reg_inf W hx hy)
    (fun _ _ hx hy => tilt_supermod B.bundle rfl _ hx hy)
    (fun i Y => by
      change W.Reg (walkStep v N hA x g hreg (i :: l)).ob Y ↔ W.Reg B.ob Y
      rw [(walkStep v N hA x g hreg (i :: l)).reg, B.reg])
    (tilt_score_bddAbove B.bundle _)
    (fun i => tilt_score_bddAbove (walkStep v N hA x g hreg (i :: l)).bundle _)
    ⟨⊥, reg_bot W B.bundle⟩
    (fun a b => Cut.dist_eq a b)
    (fun i Y => excessAt (v i) (1 / ((N : ℝ) * (v i).weight))
      (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)) B.ob (castSGrid B.eta.symm g) Y)
    hdiff_eq
    (fun i Y hY => excessAt_nonneg (v i) _ _ B.ob B.bundle hB_h0 (castSGrid B.eta.symm g) hB_hr hY)
    (δ := g.val (Fin.last g.n) / N)
    (fun i Y₁ Y₂ hY₁ hY₂ =>
      let s := 1 / ((N : ℝ) * (v i).weight)
      let hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le)
      (excessAt_lip (v i) s hs B.ob B.bundle hB_h0 (castSGrid B.eta.symm g) hB_hr hY₁ hY₂).trans_eq
        (by
          have hw : (v i).weight * s = 1 / (N : ℝ) := by
            have := (v i).pos.ne'; have := hNr.ne'; dsimp [s]; field_simp
          have hg_last : (castSGrid B.eta.symm g).val (Fin.last (castSGrid B.eta.symm g).n) =
              g.val (Fin.last g.n) := rfl
          rw [hw, hg_last]; ring))
    (fun Y hY => excessAt_fresh fresh (fun i => 1 / ((N : ℝ) * (v i).weight))
      (fun i => div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (v i).pos.le))
      B.ob B.bundle hB_h0 (castSGrid B.eta.symm g) hB_hr hY)
  simpa only [List.length_cons, ht0_eq, ht1_eq] using hstep

end FreshProof

end Conjectures.Bsd.TiltFresh.Main
