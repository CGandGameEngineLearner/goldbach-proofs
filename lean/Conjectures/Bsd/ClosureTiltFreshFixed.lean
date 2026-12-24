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
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.HeatSLaw
import Conjectures.Bsd.ClosureTiltFreshFixed.HeatCore
import Conjectures.Bsd.ClosureTiltFreshFixed.TiltBase
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.TiltWalk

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

section FreshProof

variable {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]

private lemma deg_eq {L V : Type*} {D₁ D₂ : Deg L V}
    (hr : D₁.Reg = D₂.Reg) (hd : ∀ X, D₁.deg X = D₂.deg X) : D₁ = D₂ := by
  cases D₁; cases D₂; congr; exact funext hd

private lemma simple_castFlag {U₁ U₂ : W.G.Ob} (e : U₁ = U₂) {x : U₂.Flag} (hx : Simple x) :
    Simple (castFlag e x) := by subst e; exact hx

private lemma castFlag_shift {U₁ U₂ : W.G.Ob} (e : U₁ = U₂) (x : U₂.Flag) (c : ℝ) :
    castFlag e (shift x c) = shift (castFlag e x) c := by subst e; rfl

private lemma tilt_congr_ob {O₁ O₂ : W.C.Ob} {U₁ U₂ : W.G.Ob} (eO : O₁ = O₂) (eU : U₁ = U₂)
    {r : ℕ} (u₁ : Fin r → U₁.Flag) (u₂ : Fin r → U₂.Flag)
    (hu : ∀ j t, (u₁ j).atCut t = (u₂ j).atCut t) :
    (W.D O₁).tilt u₁ = (W.D O₂).tilt u₂ := by
  subst eO; subst eU
  refine deg_eq rfl fun Y => ?_
  rw [Deg.deg_tilt, Deg.deg_tilt]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  have huf : u₁ j = u₂ j := HeckeWeil.AR.cut_ext fun t => Subtype.ext (hu j t)
  rw [huf]

private lemma tensor_rflag {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j)) :
    ∀ (n : ℕ) {A B : W.C.Ob} (hA : W.Bundle A) (hB : W.Bundle B)
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, RFlag W (x i)) → (∀ i, RFlag W (y i)) →
      ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  intro n
  induction n with
  | zero =>
    intro A B hA hB x y _ _
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    have hy : y = Fin.elim0 := funext fun i => Fin.elim0 i
    have hz : (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i)) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [hz, hx, hy, Deg.tilt_empty, Deg.tilt_empty, Deg.tilt_empty]
    exact Coh.TensorCompat.mul hA hB
  | succ n ih =>
    intro A B hA hB x y hrx hry
    let x0 := x 0; let xs := Fin.tail x
    let y0 := y 0; let ys := Fin.tail y
    obtain ⟨ax, _, hax, _⟩ := (hrx 0).simple.capped
    obtain ⟨ay, _, hay, _⟩ := (hry 0).simple.capped
    -- Shift x0, y0 so anchor 0 ≤ x0', y0'
    let x0' := shift x0 (-ax)
    let y0' := shift y0 (-ay)
    have h0x' : anchor 0 ≤ x0' := by
      have := anchor_le_iff.mp hax
      rw [anchor_le_iff, cut_shift, sub_neg_eq_add, zero_add]; exact this
    have h0y' : anchor 0 ≤ y0' := by
      have := anchor_le_iff.mp hay
      rw [anchor_le_iff, cut_shift, sub_neg_eq_add, zero_add]; exact this
    have hx0'_s : Simple x0' := (hrx 0).simple.shift (-ax)
    have hy0'_s : Simple y0' := (hry 0).simple.shift (-ay)
    have hx0'_r : ∀ t, W.Reg A (x0'.atCut t) := fun t => by
      have : x0'.atCut t = x0.atCut (t + ax) := by
        show (cut (shift x0 (-ax)) t).1 = (cut x0 (t + ax)).1
        rw [cut_shift, sub_neg_eq_add]
      rw [this]; exact (hrx 0).reg _
    have hy0'_r : ∀ t, W.Reg B (y0'.atCut t) := fun t => by
      have : y0'.atCut t = y0.atCut (t + ay) := by
        show (cut (shift y0 (-ay)) t).1 = (cut y0 (t + ay)).1
        rw [cut_shift, sub_neg_eq_add]
      rw [this]; exact (hry 0).reg _
    obtain ⟨gx, _⟩ := SGrid.exists_of_simple_nonneg hx0'_s h0x'
    obtain ⟨gy, _⟩ := SGrid.exists_of_simple_nonneg hy0'_s h0y'
    let z0' := (W.η.ob A).tensorFlag (W.η.ob B) x0' y0'
    let zs := fun j : Fin n => (W.η.ob A).tensorFlag (W.η.ob B) (xs j) (ys j)
    let z0C : (W.η.ob (A * B)).Flag := castFlag (map_ob_mul W.η A B) z0'
    let zsC : Fin n → (W.η.ob (A * B)).Flag := fun j => castFlag (map_ob_mul W.η A B) (zs j)
    obtain ⟨gz, hc_last, hc_mem⟩ := exists_sum_sgrid (W.η.ob A) (W.η.ob B) h0x' h0y' gx gy
    let gzC : SGrid z0C := castSGrid (map_ob_mul W.η A B) gz
    have h0z' : anchor 0 ≤ z0C := by
      rw [anchor_le_iff]; apply Subtype.ext
      change z0C.atCut 0 = (W.η.ob (A * B)).full
      rw [atCut_castFlag, map_ob_mul W.η]
      have hp0 : (0, 0) ∈ Finset.univ.filter (fun p : Fin (gx.n + 1) × Fin (gy.n + 1) => 0 ≤ gx.val p.1 + gy.val p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [gx.zero_eq, gy.zero_eq, add_zero]⟩
      rcases atCut_tensorFlag_simple (W.η.ob A) (W.η.ob B) h0x' h0y' gx gy 0 with ⟨hp, he⟩ | ⟨he, _⟩
      · apply le_antisymm (atCut_le z0' 0); rw [he]
        refine le_trans ?_ (Finset.le_sup' _ hp0)
        rw [gx.zero_eq, gy.zero_eq, show x0'.atCut 0 = (W.η.ob A).full from congrArg Subtype.val (anchor_le_iff.mp h0x'),
          show y0'.atCut 0 = (W.η.ob B).full from congrArg Subtype.val (anchor_le_iff.mp h0y'), Rectangle.full_mul]
      · rw [he] at hp0; exact (Finset.notMem_empty _ hp0).elim
    have hrz : ∀ k, W.Reg (A * B) (z0C.atCut (gzC.val k)) := fun k => by
      rw [atCut_castFlag]
      exact reg_tensorFlag_simple hA hB h0x' h0y' gx gy (fun i => hx0'_r _) (fun j => hy0'_r _) (gz.val k)
    have hpA := hprocess_walk fresh hA h0x' gx (fun i => hx0'_r _) xs
    have hpB := hprocess_walk fresh hB h0y' gy (fun j => hy0'_r _) ys
    have hpC := hprocess_walk fresh (hA.mul hB) h0z' gzC hrz zsC
    have hshifted :
        ((W.D (A * B)).tilt (Fin.cons z0C zsC)).slope =
          ((W.D A).tilt (Fin.cons x0' xs)).slope * ((W.D B).tilt (Fin.cons y0' ys)).slope := by
      have hcall : ∀ t,
          ((W.D (A * B)).tilt (Fin.cons z0C zsC)).slope.call t =
          (((W.D A).tilt (Fin.cons x0' xs)).slope * ((W.D B).tilt (Fin.cons y0' ys)).slope).call t := by
        intro t
        have hlimAB := slaw_mul_call_tendsto
          hpA.eventually_mass hpA.eventually_moment hpA.eventually_call_ge hpA.limit_call
          hpB.eventually_mass hpB.eventually_moment hpB.eventually_call_ge hpB.limit_call t
        have hlimC := hpC.limit_call t
        have heq_ev : ∀ᶠ l : List ℕ in hschedule,
            ((W.D (walkStep v l.length hA x0' gx (fun i => hx0'_r _) l).ob).tilt
              (fun j => castFlag (walkStep v l.length hA x0' gx (fun i => hx0'_r _) l).eta.symm
                (Fin.cons (α := fun _ => (W.η.ob A).Flag) (dil (max 0 (1 - (l.length : ℝ) / l.length)) x0') xs j))).slope *
            ((W.D (walkStep v l.length hB y0' gy (fun j => hy0'_r _) l).ob).tilt
              (fun j => castFlag (walkStep v l.length hB y0' gy (fun j => hy0'_r _) l).eta.symm
                (Fin.cons (α := fun _ => (W.η.ob B).Flag) (dil (max 0 (1 - (l.length : ℝ) / l.length)) y0') ys j))).slope =
            ((W.D (walkStep v l.length (hA.mul hB) z0C gzC hrz l).ob).tilt
              (fun j => castFlag (walkStep v l.length (hA.mul hB) z0C gzC hrz l).eta.symm
                (Fin.cons (α := fun _ => (W.η.ob (A * B)).Flag) (dil (max 0 (1 - (l.length : ℝ) / l.length)) z0C) zsC j))).slope := by
          filter_upwards [hschedule_length_pos] with l hp
          have hd0 : max 0 (1 - (l.length : ℝ) / l.length) = 0 := by
            rw [div_self (Nat.cast_ne_zero.mpr hp.ne'), sub_self, max_self]
          rw [hd0, dil_zero_left, dil_zero_left, dil_zero_left]
          let BA := walkStep v l.length hA x0' gx (fun i => hx0'_r _) l
          let BB := walkStep v l.length hB y0' gy (fun j => hy0'_r _) l
          let BC := walkStep v l.length (hA.mul hB) z0C gzC hrz l
          have hmul_ob : BA.ob * BB.ob = BC.ob :=
            walkStep_mul v l.length hA hB h0x' h0y' gx gy _ _ gz hc_last hc_mem hrz l
          have hzero_drop : ∀ {O : W.C.Ob} (C : WalkState W O) (ws : Fin n → (W.η.ob O).Flag),
              (W.D C.ob).tilt (fun j => castFlag C.eta.symm (Fin.cons (α := fun _ => (W.η.ob O).Flag) (0 : (W.η.ob O).Flag) ws j)) =
                (W.D C.ob).tilt (fun j => castFlag C.eta.symm (ws j)) := fun C ws => by
            refine deg_eq rfl fun Y => ?_
            rw [Deg.deg_tilt, Deg.deg_tilt]
            have hp_eq : ∀ {r : ℕ} (u : Fin r → (W.η.ob _).Flag),
                ∑ j, pair (castFlag C.eta.symm (u j)) (indic ((W.η.ob C.ob).full.bound Y)) =
                  ∑ j, pair (u j) (indic ((W.η.ob _).full.bound Y)) := fun u =>
              Finset.sum_congr rfl fun j _ => pair_castFlag_indic C.eta.symm (u j) Y
            rw [hp_eq, hp_eq, Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ, pair_zero_left, zero_add]
          rw [hzero_drop BA xs, hzero_drop BB ys, hzero_drop BC zsC]
          have hih := ih BA.bundle BB.bundle
            (fun j => castFlag BA.eta.symm (xs j)) (fun j => castFlag BB.eta.symm (ys j))
            (fun j => ⟨BA.bundle, simple_castFlag BA.eta.symm (hrx j.succ).simple, fun s => by
              rw [atCut_castFlag]; exact (BA.reg _).mpr ((hrx j.succ).reg s)⟩)
            (fun j => ⟨BB.bundle, simple_castFlag BB.eta.symm (hry j.succ).simple, fun s => by
              rw [atCut_castFlag]; exact (BB.reg _).mpr ((hry j.succ).reg s)⟩)
          rw [← hih]
          have ht : (W.D (BA.ob * BB.ob)).tilt
              (fun j => (W.η.ob BA.ob).tensorFlag (W.η.ob BB.ob) (castFlag BA.eta.symm (xs j)) (castFlag BB.eta.symm (ys j))) =
              (W.D BC.ob).tilt (fun j => castFlag BC.eta.symm (zsC j)) :=
            tilt_congr_ob hmul_ob ((map_ob_mul W.η BA.ob BB.ob).symm.trans (congrArg W.η.ob hmul_ob)) _ _ fun j t => by
              rw [tensorFlag_castFlag BA.eta.symm BB.eta.symm (xs j) (ys j) t,
                atCut_castFlag, atCut_castFlag]
          rw [ht]
        exact tendsto_nhds_unique (hlimC.congr' (heq_ev.mono fun l hl => congrArg (fun τ => τ.call t) hl.symm)) hlimAB
      apply SLaw.ext
      exact Strike.ext ((W.D (A * B)).tilt (Fin.cons z0C zsC)).slope.integrable
        (((W.D A).tilt (Fin.cons x0' xs)).slope * ((W.D B).tilt (Fin.cons y0' ys)).slope).integrable hcall
    -- Undo the shifts (-ax, -ay)
    have hcons_x : Fin.cons x0 xs = x := Fin.cons_self_tail x
    have hcons_y : Fin.cons y0 ys = y := Fin.cons_self_tail y
    have hcons_z : (fun j => castFlag (map_ob_mul W.η A B)
        (Fin.cons (α := fun _ => (W.η.ob A * W.η.ob B).Flag) ((W.η.ob A).tensorFlag (W.η.ob B) x0 y0) zs j)) =
        fun i => castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i)) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hz_shift : z0' = shift ((W.η.ob A).tensorFlag (W.η.ob B) x0 y0) (-(ax + ay)) := by
      rw [show -(ax + ay) = -ax + -ay by ring]
      exact tensorFlag_shift (W.η.ob A) (W.η.ob B) x0 y0 (-ax) (-ay)
    have hzC_shift : z0C = shift (castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) x0 y0)) (-(ax + ay)) := by
      dsimp [z0C]; rw [hz_shift]
      exact castFlag_shift (map_ob_mul W.η A B) _ _
    have hcast_eq : (W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i)) =
        (W.D (A * B)).tilt (fun i => castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))) :=
      tilt_congr_ob rfl (map_ob_mul W.η A B).symm _ _ fun i t => (atCut_castFlag _ _ _).symm
    apply SLaw.ext
    refine Strike.ext ((W.D (A * B)).tilt _).slope.integrable
      (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).integrable fun t => ?_
    rw [hcast_eq, ← hcons_z, ← hcons_x, ← hcons_y]
    have h1 := tilt_shift_call (hA.mul hB) rfl
      (castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) x0 y0)) zsC (-(ax + ay)) (t - (ax + ay))
    have h2 := slaw_mul_shift_call ((W.D A).tilt (Fin.cons x0 xs)).slope ((W.D B).tilt (Fin.cons y0 ys)).slope
      (-ax) (-ay) (t - (ax + ay)) ((W.D A).tilt (Fin.cons x0' xs)).slope ((W.D B).tilt (Fin.cons y0' ys)).slope
      (fun s => tilt_shift_call hA rfl x0 xs (-ax) s)
      (fun s => tilt_shift_call hB rfl y0 ys (-ay) s)
    rw [show t - (ax + ay) - -(ax + ay) = t by ring] at h1
    rw [show t - (ax + ay) - (-ax + -ay) = t by ring] at h2
    rw [← hzC_shift] at h1
    have hcons_z' : (fun j => castFlag (map_ob_mul W.η A B)
        (Fin.cons (α := fun _ => (W.η.ob A * W.η.ob B).Flag) ((W.η.ob A).tensorFlag (W.η.ob B) x0 y0) zs j)) =
        Fin.cons (castFlag (map_ob_mul W.η A B) ((W.η.ob A).tensorFlag (W.η.ob B) x0 y0)) zsC := by
      funext j; cases j using Fin.cases <;> rfl
    change ((W.D (A * B)).tilt _).slope.call t =
      (((W.D A).tilt (Fin.cons x0 xs)).slope * ((W.D B).tilt (Fin.cons y0 ys)).slope).call t
    rw [hcons_z', ← h1, hshifted, h2]

theorem tiltCompat_of_dense {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    [W.Dense] : W.TiltCompat where
  mul {A B} hA hB {n} x y := by
    let z := fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i)
    have hcall : ∀ t, ((W.D (A * B)).tilt z).slope.call t =
        (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t := fun t => by
      apply eq_of_forall_dist_le; intro ε hε
      by_cases hn : n = 0
      · subst hn
        have hx0 : x = Fin.elim0 := funext fun i => Fin.elim0 i
        have hy0 : y = Fin.elim0 := funext fun i => Fin.elim0 i
        have hz0 : z = Fin.elim0 := funext fun i => Fin.elim0 i
        have hm : (W.D (A * B)).slope = (W.D A).slope * (W.D B).slope := Coh.TensorCompat.mul hA hB
        rw [hz0, hx0, hy0, Deg.tilt_empty, Deg.tilt_empty, Deg.tilt_empty, hm, dist_self]
        exact hε.le
      · let K := (n : ℝ) * (Real.sqrt (len (W.η.ob A * W.η.ob B).full) *
              (Real.sqrt (W.η.ob B).rk + Real.sqrt (W.η.ob A).rk) +
            len (W.η.ob A).full * Real.sqrt (len (W.η.ob B).full) +
            len (W.η.ob B).full * Real.sqrt (len (W.η.ob A).full) + 1)
        have hK_pos : 0 < K := by
          have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have h1 := Cut.len_nonneg (W.η.ob A).full
          have h2 := Cut.len_nonneg (W.η.ob B).full
          positivity
        let δ := ε / K
        have hδ : 0 < δ := div_pos hε hK_pos
        have hex_x : ∀ i, ∃ u : (W.η.ob A).Flag, RFlag W u ∧ dist u (x i) < δ := fun i => by
          obtain ⟨u, hb, hr⟩ := Metric.dense_iff.mp (dense_rFlag hA) (x i) δ hδ
          exact ⟨u, hr, Metric.mem_ball.mp hb⟩
        have hex_y : ∀ i, ∃ w : (W.η.ob B).Flag, RFlag W w ∧ dist w (y i) < δ := fun i => by
          obtain ⟨w, hb, hr⟩ := Metric.dense_iff.mp (dense_rFlag hB) (y i) δ hδ
          exact ⟨w, hr, Metric.mem_ball.mp hb⟩
        choose x' hrx' hdx' using hex_x
        choose y' hry' hdy' using hex_y
        let z' := fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x' i) (y' i)
        have hrf := congrArg (fun τ : SLaw => τ.call t) (tensor_rflag fresh n hA hB x' y' hrx' hry')
        have hUAB : (W.η.ob A * W.η.ob B).full = (W.η.ob (A * B)).full :=
          congrArg (fun O : W.G.Ob => O.full) (map_ob_mul W.η A B).symm
        have he1 : |((W.D (A * B)).tilt z).slope.call t - ((W.D (A * B)).tilt z').slope.call t| ≤
            (n : ℝ) * (Real.sqrt (W.η.ob B).rk + Real.sqrt (W.η.ob A).rk) * δ *
              Real.sqrt (len (W.η.ob A * W.η.ob B).full) := by
          rw [congrFun (tilt_slope_call (hA.mul hB) hUAB z) t,
              congrFun (tilt_slope_call (hA.mul hB) hUAB z') t]
          refine (tilt_H_dist_le (hA.mul hB) z z' t).trans ?_
          have hsum : ∑ i : Fin n, dist (z i) (z' i) ≤
              (n : ℝ) * (Real.sqrt (W.η.ob B).rk + Real.sqrt (W.η.ob A).rk) * δ := by
            calc ∑ i : Fin n, dist (z i) (z' i)
                ≤ ∑ _i : Fin n, (Real.sqrt (W.η.ob B).rk * δ + Real.sqrt (W.η.ob A).rk * δ) :=
                  Finset.sum_le_sum fun i _ =>
                    (dist_tensorFlag_le (W.η.ob A) (W.η.ob B) (x i) (x' i) (y i) (y' i)).trans
                      (add_le_add (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (hdx' i).le) (Real.sqrt_nonneg _))
                        (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (hdy' i).le) (Real.sqrt_nonneg _)))
              _ = (n : ℝ) * (Real.sqrt (W.η.ob B).rk + Real.sqrt (W.η.ob A).rk) * δ := by
                  simp; ring
          exact mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
        have hby : ∀ s, |((W.D B).tilt y').slope.call s - ((W.D B).tilt y).slope.call s| ≤
            (n : ℝ) * δ * Real.sqrt (len (W.η.ob B).full) := fun s => by
          rw [congrFun (tilt_slope_call hB rfl y') s, congrFun (tilt_slope_call hB rfl y) s]
          refine (tilt_H_dist_le hB y' y s).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
          calc ∑ i : Fin n, dist (y' i) (y i) ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => (hdy' i).le
            _ = (n : ℝ) * δ := by simp
        have hbx : ∀ s, |((W.D A).tilt x').slope.call s - ((W.D A).tilt x).slope.call s| ≤
            (n : ℝ) * δ * Real.sqrt (len (W.η.ob A).full) := fun s => by
          rw [congrFun (tilt_slope_call hA rfl x') s, congrFun (tilt_slope_call hA rfl x) s]
          refine (tilt_H_dist_le hA x' x s).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
          calc ∑ i : Fin n, dist (x' i) (x i) ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => (hdx' i).le
            _ = (n : ℝ) * δ := by simp
        have he2 : |(((W.D A).tilt x').slope * ((W.D B).tilt y').slope).call t -
              (((W.D A).tilt x').slope * ((W.D B).tilt y).slope).call t| ≤
            len (W.η.ob A).full * ((n : ℝ) * δ * Real.sqrt (len (W.η.ob B).full)) := by
          rw [← tilt_slope_mass hA rfl x']
          exact slaw_mul_call_sub_le _ _ _ t _ hby
        have he3 : |(((W.D A).tilt x').slope * ((W.D B).tilt y).slope).call t -
              (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t| ≤
            len (W.η.ob B).full * ((n : ℝ) * δ * Real.sqrt (len (W.η.ob A).full)) := by
          rw [mul_comm ((W.D A).tilt x').slope, mul_comm ((W.D A).tilt x).slope,
            ← tilt_slope_mass hB rfl y]
          exact slaw_mul_call_sub_le _ _ _ t _ hbx
        rw [Real.dist_eq]
        have htot : |((W.D (A * B)).tilt z).slope.call t -
              (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t| ≤
            |((W.D (A * B)).tilt z).slope.call t - ((W.D (A * B)).tilt z').slope.call t| +
            |(((W.D A).tilt x').slope * ((W.D B).tilt y').slope).call t -
              (((W.D A).tilt x').slope * ((W.D B).tilt y).slope).call t| +
            |(((W.D A).tilt x').slope * ((W.D B).tilt y).slope).call t -
              (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t| := by
          rw [hrf]
          have htri1 := abs_sub_le (((W.D (A * B)).tilt z).slope.call t)
            ((((W.D A).tilt x').slope * ((W.D B).tilt y').slope).call t)
            ((((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t)
          have htri2 := abs_sub_le ((((W.D A).tilt x').slope * ((W.D B).tilt y').slope).call t)
            ((((W.D A).tilt x').slope * ((W.D B).tilt y).slope).call t)
            ((((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t)
          linarith
        refine htot.trans ((add_le_add (add_le_add he1 he2) he3).trans ?_)
        have hle_K : (n : ℝ) * (Real.sqrt (W.η.ob B).rk + Real.sqrt (W.η.ob A).rk) * δ *
              Real.sqrt (len (W.η.ob A * W.η.ob B).full) +
            len (W.η.ob A).full * ((n : ℝ) * δ * Real.sqrt (len (W.η.ob B).full)) +
            len (W.η.ob B).full * ((n : ℝ) * δ * Real.sqrt (len (W.η.ob A).full)) ≤ K * δ := by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          dsimp [K]; nlinarith
        exact hle_K.trans_eq (mul_div_cancel₀ ε hK_pos.ne')
    exact SLaw.ext (Strike.ext ((W.D (A * B)).tilt z).slope.integrable
      (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).integrable hcall)

end FreshProof

end Conjectures.Bsd.TiltFresh.Main

theorem Conjectures.Bsd.ClosureTiltFreshFixed : ∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric] [W.TensorCompat] {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j)) [W.Dense], W.TiltCompat := by
  intro W _ _ _ v fresh _
  exact Conjectures.Bsd.TiltFresh.Main.tiltCompat_of_dense fresh
