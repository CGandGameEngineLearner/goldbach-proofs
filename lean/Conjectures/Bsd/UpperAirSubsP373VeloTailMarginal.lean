import Mathlib
import Conjectures.Bsd.ClosureUpperAirSubsV1

/-!
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license (Apache-2.0).
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:
- OAI/NumberTheory/RankCircuits/Torque/Velocity/{Branch,Labels,Law,Distance,Marginal}.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsP373VeloTailMarginalAux

open OAI.NumberTheory.RankCircuits.Velo
open Conjectures.Bsd.UpperAirSubsV1.Velo
section FrameHelpers

variable {P : Type*} [Lattice P] [Zero P] [Kit P]
private lemma ray_one (R : Frame P) (v : R.V) :
    let := R.add
    let := R.mul
    R.ray v 1 = R.f v := by
  let := R.add
  let := R.mul
  simp [Frame.ray]
private lemma good_of_ray (R : Frame P) (v : R.V) : R.Good (R.ray v) :=
  fun S h => ⟨S, Set.Subset.rfl, h ⟨v, rfl⟩⟩
private lemma good_one {R : Frame P} {x : ℝ → P} (hx : R.Good x) :
    ∃ S : Frame P, x ∈ S.rays := by
  obtain ⟨S, -, e⟩ := hx R Set.Subset.rfl
  exact ⟨S, e⟩
private lemma good_both {R : Frame P} {x y : ℝ → P}
    (hx : R.Good x) (hy : R.Good y) (S : Frame P) (h : R.rays ⊆ S.rays) :
    ∃ T : Frame P, S.rays ⊆ T.rays ∧ x ∈ T.rays ∧ y ∈ T.rays := by
  obtain ⟨U, g, e⟩ := hx S h
  obtain ⟨T, k, j⟩ := hy U (h.trans g)
  exact ⟨T, g.trans k, k e, j⟩
private lemma good_pair_scale {R : Frame P} {x y : ℝ → P}
    (hx : R.Good x) (hy : R.Good y) (s : ℝ) :
    pair (x s) (y 1) = s * pair (x 1) (y 1) := by
  obtain ⟨T, -, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := good_both hx hy R Set.Subset.rfl
  let := T.add
  let := T.mul
  rw [ray_one, ray_one]
  exact T.flat.pair_smul s v w
private lemma good_pair_seg {R : Frame P} {x y z : ℝ → P}
    (hx : R.Good x) (hy : R.Good y) (hz : R.Good z)
    {s : ℝ} (hs : UnitSeg s) :
    pair (seg (x 1) (y 1) s) (z 1) = (1 - s) * pair (x 1) (z 1) + s * pair (y 1) (z 1) := by
  obtain ⟨S, g, e⟩ := hz R Set.Subset.rfl
  obtain ⟨T, h, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := good_both hx hy S g
  obtain ⟨u, rfl⟩ := h e
  let := T.add
  let := T.mul
  simp only [ray_one]
  rw [T.flat.seg_eq v w hs, T.flat.pair_chord]
private lemma good_flip {R : Frame P} {x : ℝ → P} (hx : R.Good x) :
    seg (x 1) (x (-1)) (1 / 2) = 0 := by
  obtain ⟨T, v, rfl⟩ := good_one hx
  let := T.add
  let := T.mul
  unfold Frame.ray
  rw [T.flat.seg_eq _ _ half]
  convert T.flat.base using 2
  module
private lemma good_scale {R : Frame P} {x : ℝ → P} (hx : R.Good x) (s : ℝ) :
    R.Good (fun t => x (t * s)) := by
  intro S h
  obtain ⟨T, k, v, rfl⟩ := hx S h
  let := T.add
  let := T.mul
  refine ⟨T, k, s • v, ?_⟩
  ext t
  exact congrArg T.f (smul_smul t s v)
private lemma good_segment {R : Frame P} {x y : ℝ → P}
    (hx : R.Good x) (hy : R.Good y) {s : ℝ} (hs : UnitSeg s) :
    R.Good (fun t => seg (x t) (y t) s) := by
  intro S h
  obtain ⟨T, k, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := good_both hx hy S h
  let := T.add
  let := T.mul
  refine ⟨T, k, (1 - s) • v + s • w, ?_⟩
  ext t
  unfold Frame.ray
  rw [T.flat.seg_eq _ _ hs]
  exact congrArg T.f (by module)
private lemma good_join {R : Frame P} {x y : ℝ → P}
    (hx : R.Good x) (hy : R.Good y) :
    R.Good (fun t => fold t (x t) (y t)) := by
  intro S h
  obtain ⟨T, k, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := good_both hx hy S h
  let := T.add
  let := T.mul
  let m : T.V := (1 / 2 : ℝ) • (v - w)
  refine ⟨{ V := T.V × ℝ, add := inferInstance, mul := inferInstance,
            f := band T.f m, flat := T.flat.band_flat m }, k.trans ?_,
    ((1 / 2 : ℝ) • (v + w), 1), funext fun t => band_join T.f v w t⟩
  rintro f ⟨u, rfl⟩
  refine ⟨(u, 0), ?_⟩
  ext t
  change band T.f m (t • (u, (0 : ℝ))) = T.f (t • u)
  rw [Prod.smul_mk, smul_zero, band_zero]
private lemma core_of_f (R : Frame P) (v : R.V) : R.Core (R.f v) :=
  ⟨R.ray v, good_of_ray R v, ray_one R v⟩
private lemma core_shifted {R : Frame P} {x : P} (hx : R.Core x) (s : ℝ) :
    R.Core (shift x s) := by
  obtain ⟨a, h, rfl⟩ := hx
  refine ⟨fun t => shift (a t) (t • s), ?_, by simp⟩
  intro S g
  obtain ⟨T, k, v, rfl⟩ := h S g
  let := T.add
  let := T.mul
  refine ⟨{ V := T.V × ℝ, add := inferInstance, mul := inferInstance,
            f := fun p => shift (T.f p.1) p.2, flat := T.flat.unit },
    k.trans ?_, (v, s), rfl⟩
  rintro f ⟨u, rfl⟩
  exact ⟨(u, 0), funext fun t => show shift (T.ray u t) (t • (0 : ℝ)) = T.ray u t by simp⟩
private lemma core_zero (R : Frame P) : R.Core 0 := by
  let := R.add
  let := R.mul
  exact R.flat.base ▸ core_of_f R 0
private lemma core_segment {R : Frame P} {x y : P}
    (hx : R.Core x) (hy : R.Core y) {s : ℝ} (hs : UnitSeg s) :
    R.Core (seg x y s) := by
  obtain ⟨a, h, rfl⟩ := hx
  obtain ⟨b, g, rfl⟩ := hy
  exact ⟨_, good_segment h g hs, rfl⟩
private lemma core_pair_seg {R : Frame P} {x y z : P}
    (hx : R.Core x) (hy : R.Core y) (hz : R.Core z) {s : ℝ} (hs : UnitSeg s) :
    pair (seg x y s) z = (1 - s) * pair x z + s * pair y z := by
  obtain ⟨a, h, rfl⟩ := hx
  obtain ⟨b, g, rfl⟩ := hy
  obtain ⟨c, k, rfl⟩ := hz
  exact good_pair_seg h g k hs
private lemma core_scale {R : Frame P} {x : P} (hx : R.Core x) (s : ℝ) :
    ∃ y, R.Core y ∧ ∀ z, R.Core z → pair y z = s * pair x z := by
  obtain ⟨a, h, rfl⟩ := hx
  refine ⟨a s, ⟨_, good_scale h s, by simp⟩, ?_⟩
  rintro _ ⟨b, g, rfl⟩
  exact good_pair_scale h g s
private lemma core_sup {R : Frame P} {x y : P} (hx : R.Core x) (hy : R.Core y) :
    R.Core (x ⊔ y) := by
  obtain ⟨a, h, rfl⟩ := hx
  obtain ⟨b, g, rfl⟩ := hy
  exact ⟨_, good_join h g, by simp [fold]⟩
private lemma core_inf {R : Frame P} {x y : P} (hx : R.Core x) (hy : R.Core y) :
    R.Core (x ⊓ y) := by
  obtain ⟨a, h, rfl⟩ := hx
  obtain ⟨b, g, rfl⟩ := hy
  exact ⟨_, good_scale (good_join (good_scale h (-1)) (good_scale g (-1))) (-1), by simp [fold]⟩
private lemma core_pair_sort {R : Frame P} {x y z : P}
    (hx : R.Core x) (hy : R.Core y) (hz : R.Core z) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  have e := fold_seg x y half
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, fold_self] at e
  have h := core_pair_seg hx hy hz half
  rw [e, core_pair_seg (core_inf hx hy) (core_sup hx hy) hz half] at h
  linear_combination 2 * h
private lemma dense_of {R : Frame P} {p : P → Prop}
    (h : ∀ x, R.Core x → 0 < x → p x) : R.Dense p :=
  fun x hx px => ⟨x, hx, px, le_rfl, fun _ hz pz _ => h _ hz pz⟩
private lemma dense_and {R : Frame P} {p q : P → Prop}
    (h : R.Dense p) (g : R.Dense q) : R.Dense (fun x => p x ∧ q x) := by
  intro x hx px
  obtain ⟨y, hy, py, l, a⟩ := h x hx px
  obtain ⟨z, hz, pz, m, b⟩ := g y hy py
  exact ⟨z, hz, pz, m.trans l, fun _ hw pw n => ⟨a _ hw pw (n.trans m), b _ hw pw n⟩⟩
private lemma dense_imp {R : Frame P} {p q : P → Prop}
    (h : R.Dense p) (g : ∀ x, R.Core x → 0 < x → p x → q x) : R.Dense q := by
  intro x hx px
  obtain ⟨y, hy, py, l, a⟩ := h x hx px
  exact ⟨y, hy, py, l, fun _ hz pz n => g _ hz pz (a _ hz pz n)⟩
private lemma core_positive_diff {R : Frame P} {x y : P}
    (hx : R.Core x) (hy : R.Core y) (h : y ≤ x) :
    ∃ w, R.Core w ∧ 0 ≤ w ∧
      ∀ z, R.Core z → 2 * pair w z = pair x z - pair y z := by
  obtain ⟨a, g, rfl⟩ := hy
  have n : R.Core (a (-1)) := ⟨_, good_scale g (-1), by simp⟩
  refine ⟨_, core_segment hx n half, (good_flip g ▸ seg_mono half h le_rfl),
    fun z hz => ?_⟩
  rw [core_pair_seg hx n hz half]
  obtain ⟨b, k, rfl⟩ := hz
  rw [good_pair_scale g k]
  ring
private lemma core_dense_sup {R : Frame P} {x y : P}
    (hx : R.Core x) (hy : R.Core y) :
    R.Dense (fun z => pair (x ⊔ y) z = max (pair x z) (pair y z)) := by
  obtain ⟨w, hw, pw, d⟩ := core_positive_diff (core_sup hx hy) hy le_sup_right
  have e : pair (x ⊔ y) w - pair x w = 0 := by
    rw [pair_sym _ w, pair_sym x]
    have k := d x hx
    have m := d _ (core_sup hx hy)
    rw [pair_sym (x ⊔ y) x, pair_sym y x] at k
    rw [pair_sym y] at m
    linear_combination (m - k + pair_orth_sup x y) / 2
  intro u hu pu
  have lo (z : P) (h : 0 < z) : max (pair x z) (pair y z) ≤ pair (x ⊔ y) z :=
    max_le (pair_mono le_sup_left h.le) (pair_mono le_sup_right h.le)
  rcases (le_inf pw pu.le).eq_or_lt with b | b
  · refine ⟨u, hu, pu, le_rfl, fun z hz pz l => le_antisymm ?_ (lo z pz)⟩
    have j : w ⊓ z = 0 :=
      le_antisymm ((inf_le_inf_left w l).trans b.ge) (le_inf pw pz.le)
    have k := d z hz
    rw [pair_disjoint j] at k
    exact le_trans (show _ ≤ pair y z by linarith only [k]) (le_max_right _ _)
  · refine ⟨_, core_inf hw hu, b, inf_le_right, fun z _ pz l => le_antisymm ?_ (lo z pz)⟩
    exact (sub_nonpos.mp
      ((pair_diff_mono le_sup_left (l.trans inf_le_left)).trans e.le)).trans (le_max_left _ _)
private lemma core_le_of_dense {R : Frame P} {x y : P}
    (hx : R.Core x) (hy : R.Core y)
    (h : R.Dense (fun z => pair x z ≤ pair y z)) : x ≤ y := by
  obtain ⟨w, hw, pw, d⟩ := core_positive_diff (core_sup hx hy) hy le_sup_right
  rcases pw.eq_or_lt with g | g
  · refine sup_eq_right.mp (eq_of_D ?_)
    have k := d y hy
    have m := d _ (core_sup hx hy)
    rw [← g, zero_pair] at k m
    unfold pair at k m
    rw [D_self] at k m
    rw [D_sym y (x ⊔ y)] at m
    linarith only [k, m]
  · obtain ⟨z, hz, pz, l, e⟩ := dense_and h (core_dense_sup hx hy) w hw g
    obtain ⟨k, m⟩ := e z hz pz le_rfl
    rw [max_eq_right k] at m
    exfalso
    linarith only [m, d z hz, pair_pos pz, pair_mono l pz.le]
private lemma tr_pos_of_pos {x : P} (h : 0 < x) : 0 < tr x := by
  have := tr_strict h
  rwa [tr_zero] at this
private lemma reads_mono {A : Plane P} {f g : Label} {x y : P}
    (r : A.Reads f x) (s : A.Reads g y) (h : f ≤ g) : x ≤ y := by
  refine core_le_of_dense r.core s.core (dense_imp (dense_and r.sample s.sample) ?_)
  rintro z _ p ⟨a, b⟩
  rw [a, b]
  exact mul_le_mul_of_nonneg_left (h _) (tr_pos_of_pos p).le
private lemma reads_unique {A : Plane P} {f : Label} {x y : P}
    (r : A.Reads f x) (s : A.Reads f y) : x = y :=
  le_antisymm (reads_mono r s le_rfl) (reads_mono s r le_rfl)
private lemma reads_sup {A : Plane P} {f g : Label} {x y : P}
    (r : A.Reads f x) (s : A.Reads g y) :
    A.Reads (fun z => max (f z) (g z)) (x ⊔ y) where
  core := core_sup r.core s.core
  sample := dense_imp (dense_and (dense_and r.sample s.sample) (core_dense_sup r.core s.core))
    (by
      rintro z _ p ⟨⟨a, b⟩, e⟩
      rw [e, a, b, mul_max_of_nonneg _ _ (tr_pos_of_pos p).le])
private lemma reads_inf {A : Plane P} {f g : Label} {x y : P}
    (r : A.Reads f x) (s : A.Reads g y) :
    A.Reads (fun z => min (f z) (g z)) (x ⊓ y) where
  core := core_inf r.core s.core
  sample := dense_imp (dense_and (dense_and r.sample s.sample) (core_dense_sup r.core s.core))
    (by
      rintro z hz p ⟨⟨a, b⟩, e⟩
      rw [mul_min_of_nonneg _ _ (tr_pos_of_pos p).le, ← a, ← b]
      apply add_right_cancel (b := pair (x ⊔ y) z)
      rw [core_pair_sort r.core s.core hz, e, min_add_max])
private lemma reads_segment {A : Plane P} {f g : Label} {x y : P}
    (r : A.Reads f x) (s : A.Reads g y) {t : ℝ} (ht : UnitSeg t) :
    A.Reads (fun z => (1 - t) * f z + t * g z) (seg x y t) where
  core := core_segment r.core s.core ht
  sample := dense_imp (dense_and r.sample s.sample)
    (by
      rintro z hz _ ⟨a, b⟩
      rw [core_pair_seg r.core s.core hz ht, a, b]
      ring)
private lemma reads_shifted {A : Plane P} {f : Label} {x : P}
    (r : A.Reads f x) (c : ℝ) :
    A.Reads (fun z => f z + c) (shift x c) where
  core := core_shifted r.core c
  sample := dense_imp r.sample
    (by
      intro z _ _ h
      rw [pair_shift, h]
      ring)
private lemma reads_dir (A : Plane P) (a b : ℝ) :
    A.Reads (fun z => a * z.1 + b * z.2) (A.base (a, b)) where
  core := core_of_f A.frm (a, b)
  sample := dense_of (by
    intro z hz p
    have h (t : ℝ) (v : Phase) :
        pair (A.base (t • v)) z = t * pair (A.base v) z := by
      obtain ⟨_, g, rfl⟩ := hz
      have := good_pair_scale (good_of_ray A.frm v) g t
      change pair (A.base (t • v)) _ = t * pair (A.base ((1 : ℝ) • v)) _ at this
      simpa using this
    have c := core_pair_seg (core_of_f A.frm ((2 * a) • ((1, 0) : Phase)))
      (core_of_f A.frm ((2 * b) • ((0, 1) : Phase))) hz half
    change pair (seg (A.base ((2 * a) • (1, 0))) (A.base ((2 * b) • (0, 1))) (1 / 2)) z =
      (1 - 1 / 2) * pair (A.base ((2 * a) • (1, 0))) z +
      1 / 2 * pair (A.base ((2 * b) • (0, 1))) z at c
    rw [h, h, A.flat.seg_eq _ _ half] at c
    have k : (1 - 1 / 2 : ℝ) • (2 * a) • ((1, 0) : Phase) +
        (1 / 2 : ℝ) • (2 * b) • ((0, 1) : Phase) = (a, b) := by
      ext <;> simp
      ring
    rw [k] at c
    change pair (A.base (a, b)) z = tr z * (a * (A.atom z).1 + b * (A.atom z).2)
    rw [show A.base (a, b) = A.frm.f (a, b) from rfl] at *
    have htr := tr_pos_of_pos p
    have hatom : A.atom z = (pair (A.base (1, 0)) z / tr z, pair (A.base (0, 1)) z / tr z) := rfl
    rw [hatom]
    change pair (A.base (a, b)) z = _ at c ⊢
    rw [c]
    field_simp [htr.ne']
    ring)
private lemma reads_pl (A : Plane P) {f : Label} (h : PL f) : ∃ x, A.Reads f x := by
  induction h with
  | aff a b c => exact ⟨_, reads_shifted (reads_dir A a b) c⟩
  | sup _ _ ih1 ih2 => exact ⟨_, reads_sup ih1.choose_spec ih2.choose_spec⟩
  | inf _ _ ih1 ih2 => exact ⟨_, reads_inf ih1.choose_spec ih2.choose_spec⟩
private lemma reads_eval {A : Plane P} {f : Label} {x : P} (h : A.Reads f x) :
    A.render f = x := by
  unfold Plane.render
  split_ifs with e
  · exact reads_unique e.choose_spec h
  · exact (e ⟨_, h⟩).elim
private lemma reads_of_pl (A : Plane P) {f : Label} (h : PL f) :
    A.Reads f (A.render f) := by
  obtain ⟨x, k⟩ := reads_pl A h
  rwa [reads_eval k]
private lemma pair_linear (A : Plane P) {f g : Label} {x : P}
    (h : PL f) (k : PL g) (hx : A.frm.Core x) (a b : ℝ) :
    pair (A.render (fun z => a * f z + b * g z)) x =
      a * pair (A.render f) x + b * pair (A.render g) x := by
  let r := reads_of_pl A h
  let s := reads_of_pl A k
  obtain ⟨u, cu, p⟩ := core_scale r.core (2 * a)
  obtain ⟨v, cv, q⟩ := core_scale s.core (2 * b)
  have e (z : P) (hz : A.frm.Core z) :
      pair (seg u v (1 / 2)) z =
        a * pair (A.render f) z + b * pair (A.render g) z := by
    rw [core_pair_seg cu cv hz half, p z hz, q z hz]
    ring
  have d : A.Reads (fun z => a * f z + b * g z) (seg u v (1 / 2)) :=
    { core := core_segment cu cv half
      sample := dense_imp (dense_and r.sample s.sample) (by
        rintro z hz _ ⟨i, j⟩
        rw [e z hz, i, j]
        ring) }
  rw [reads_eval d, e x hx]
private lemma tr_linear (A : Plane P) {f g : Label}
    (h : PL f) (k : PL g) (a b : ℝ) :
    tr (A.render (fun z => a * f z + b * g z)) =
      a * tr (A.render f) + b * tr (A.render g) := by
  have e (x : P) : pair x (shift 0 1) = tr x := by
    rw [pair_sym, pair_shift]; simp
  simpa only [e] using pair_linear A h k (core_shifted (core_zero A.frm) 1) a b
end FrameHelpers

section LawDistHelpers

open CompactlySupported CompactlySupportedContinuousMap Filter MeasureTheory Topology
open OAI.NumberTheory.RankCircuits.Velo
open Conjectures.Bsd.UpperAirSubsV1.Velo
open scoped ENNReal

variable {f g : Label}
private lemma pl_const (c : ℝ) : PL (fun _ => c) := by
  simpa using PL.aff 0 0 c
private lemma pl_first : PL (fun z => z.1) := by
  simpa using PL.aff 1 0 0
private lemma pl_second : PL (fun z => z.2) := by
  simpa using PL.aff 0 1 0
private lemma pl_add (h : PL f) (k : PL g) : PL (fun z => f z + g z) := by
  induction h with
  | sup _ _ i j => simpa only [max_add_add_right] using i.sup j
  | inf _ _ i j => simpa only [min_add_add_right] using i.inf j
  | aff a b c =>
    induction k with
    | sup _ _ i j => simpa only [max_add_add_left] using i.sup j
    | inf _ _ i j => simpa only [min_add_add_left] using i.inf j
    | aff a' b' c' =>
      convert PL.aff (a + a') (b + b') (c + c') using 1
      funext z; ring
private lemma pl_neg (h : PL f) : PL (fun z => -f z) := by
  induction h with
  | sup _ _ i j => simpa only [min_neg_neg] using i.inf j
  | inf _ _ i j => simpa only [max_neg_neg] using i.sup j
  | aff a b c =>
    convert PL.aff (-a) (-b) (-c) using 1
    funext z; ring
private lemma pl_sub (h : PL f) (k : PL g) : PL (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using pl_add h (pl_neg k)
private lemma pl_scale (h : PL f) (t : ℝ) : PL (fun z => t * f z) := by
  have k (s : ℝ) (hs : 0 ≤ s) : PL (fun z => s * f z) := by
    induction h with
    | sup _ _ i j => simpa only [mul_max_of_nonneg _ _ hs] using i.sup j
    | inf _ _ i j => simpa only [mul_min_of_nonneg _ _ hs] using i.inf j
    | aff a b c =>
      convert PL.aff (s * a) (s * b) (s * c) using 1
      funext z; ring
  rcases le_total 0 t with ht | ht
  · exact k t ht
  · simpa only [neg_mul, neg_neg] using pl_neg (k (-t) (neg_nonneg.mpr ht))
private lemma pl_abs (h : PL f) : PL (fun z => |f z|) :=
  PL.sup h (pl_neg h)
private lemma pl_cont (h : PL f) : Continuous f := by
  induction h with
  | aff => fun_prop
  | sup _ _ i j => exact i.max j
  | inf _ _ i j => exact i.min j
private lemma pl_normed : PL (fun z => ‖z‖) := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using PL.sup (pl_abs pl_first) (pl_abs pl_second)
private lemma hasMean_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {a b : ℝ} (h : HasMean μ f a) (k : HasMean μ g b) :
    HasMean μ (fun x => f x + g x) (a + b) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable, h.val, k.val]⟩
private lemma hasMean_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {a b : ℝ} (h : HasMean μ f a) (k : HasMean μ g b) :
    HasMean μ (fun x => f x - g x) (a - b) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.integrable k.integrable, h.val, k.val]⟩
private lemma hasMean_scale {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {a : ℝ} (h : HasMean μ f a) (c : ℝ) :
    HasMean μ (fun x => c * f x) (c * a) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.val]⟩
private lemma hasMean_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {a : ℝ} (h : HasMean μ f a) (hf : ∀ x, 0 ≤ f x) : 0 ≤ a :=
  h.val ▸ integral_nonneg hf
private lemma hasMean_monotone_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {a : ℝ} {g : ℕ → X → ℝ} {b : ℕ → ℝ}
    (h : ∀ n, HasMean μ (g n) (b n))
    (nn : ∀ n x, 0 ≤ g n x) (mono : Monotone g) (meas : Measurable f)
    (lim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (blim : Tendsto b atTop (𝓝 a)) : HasMean μ f a := by
  have L : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal a := by
    apply tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (h n).integrable.aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ hij => ENNReal.ofReal_le_ofReal (mono hij x))
      (.of_forall fun x => ENNReal.tendsto_ofReal (lim x)))
    refine (ENNReal.tendsto_ofReal blim).congr (fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (h n).integrable (.of_forall (nn n)), (h n).val]
  have hn : 0 ≤ᵐ[μ] f := .of_forall fun x => ge_of_tendsto' (lim x) (fun n => nn n x)
  refine ⟨⟨meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (by rw [L]; simp)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn meas.aestronglyMeasurable, L]
  exact ENNReal.toReal_ofReal (ge_of_tendsto' blim fun n => hasMean_nonneg (h n) (nn n))
private lemma hasMean_near {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f g : X → ℝ} {a C : ℝ}
    (h : HasMean μ f a) (meas : Measurable g) (b : ∀ x, |g x - f x| ≤ C) :
    Integrable g μ ∧ |(∫ x, g x ∂μ) - a| ≤ C := by
  have p : ∀ᵐ x ∂μ, ‖g x - f x‖ ≤ C := .of_forall fun x => by
    rw [Real.norm_eq_abs]; exact b x
  have hi : Integrable (g - f) μ :=
    .of_bound (meas.aestronglyMeasurable.sub h.integrable.aestronglyMeasurable) C p
  have k : Integrable g μ := by simpa using hi.add h.integrable
  refine ⟨k, ?_⟩
  have H := norm_integral_le_of_norm_le_const p
  rw [integral_sub k h.integrable, h.val] at H
  simpa using H
private lemma hinge_mono : Monotone hinge :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 h) 2
private lemma hinge_split (x y : ℝ) : hinge (x - y) + hinge (y - x) = (x - y) ^ 2 := by
  unfold hinge
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
private lemma hinge_taylor (x c : ℝ) :
    |hinge (x + c) - hinge x - 2 * c * max x 0| ≤ c ^ 2 := by
  unfold hinge
  rw [abs_le]
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]
    rcases le_total (x + c) 0 with k | k
    · rw [max_eq_right k]; constructor <;> nlinarith
    · rw [max_eq_left k]; constructor <;> nlinarith
  · rw [max_eq_left h]
    rcases le_total (x + c) 0 with k | k
    · rw [max_eq_right k]; constructor <;> nlinarith [sq_nonneg (x + c)]
    · rw [max_eq_left k]; constructor <;> nlinarith
private lemma quadratic_zero (d : ℝ → ℝ → ℝ) (add : ∀ s t u, d s u = d s t + d t u)
    {C : ℝ} (bound : ∀ s t, |d s t| ≤ C * (t - s) ^ 2) (s t : ℝ) : d s t = 0 := by
  have g (n : ℕ) : |d s t| ≤ (1 / 2) ^ n * (C * (t - s) ^ 2) := by
    induction n generalizing s t with
    | zero => simpa using bound s t
    | succ n ih =>
      rw [add s ((s + t) / 2) t, pow_succ]
      exact (abs_add_le _ _).trans ((add_le_add (ih _ _) (ih _ _)).trans (le_of_eq (by ring)))
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto' (h.mul_const _) g
private lemma hasMean_increments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℝ → X → ℝ} {Q : ℝ → ℝ} {C : ℝ}
    (bound : ∀ s t, Integrable (fun x => F t x - F s x) μ ∧
      |(∫ x, F t x - F s x ∂μ) - (Q t - Q s)| ≤ C * (t - s) ^ 2)
    (s t : ℝ) : HasMean μ (fun x => F t x - F s x) (Q t - Q s) := by
  refine ⟨(bound s t).1, sub_eq_zero.mp (quadratic_zero _ ?_ (fun a b => (bound a b).2) s t)⟩
  intro a b c
  have h := integral_add (bound b c).1 (bound a b).1
  simp only [sub_add_sub_cancel] at h
  rw [h]; ring
private lemma compact_of_outside (R : ℝ) (h : ∀ z : Phase, R < ‖z‖ → f z = 0) :
    HasCompactSupport f := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 R) (fun z hz => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun g => hz (h z g))
private lemma exists_majorant (F : C_c(Phase, ℝ)) :
    ∃ G : C_c(Phase, ℝ), PL G ∧ 0 ≤ G + F := by
  have K : IsCompact (tsupport F) := F.hasCompactSupport
  obtain ⟨B, hB⟩ := (K.image (continuous_norm.sub F.continuous)).bddAbove
  let h := PL.sup (pl_sub (pl_const B) pl_normed) (pl_const 0)
  refine ⟨⟨⟨_, pl_cont h⟩, compact_of_outside B (fun z hz => max_eq_right (sub_nonpos.mpr hz.le))⟩,
    h, ?_⟩
  intro z
  change 0 ≤ max (B - ‖z‖) 0 + F z
  rw [← neg_le_iff_add_nonneg]
  by_cases hz : F z = 0
  · rw [hz, neg_zero]; exact le_max_right _ _
  · refine le_max_of_le_left ?_
    have p : ‖z‖ - F z ≤ B := hB ⟨z, subset_closure hz, rfl⟩
    linarith
private lemma render_zero {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P) :
    A.render (fun _ => 0) = 0 := by
  simpa [show A.base (0, 0) = 0 from A.flat.base] using reads_eval (reads_dir A 0 0)
private lemma render_shift {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (h : PL f) (c : ℝ) : A.render (fun z => f z + c) = shift (A.render f) c :=
  reads_eval (reads_shifted (reads_of_pl A h) c)
private lemma render_const {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P) (c : ℝ) :
    A.render (fun _ => c) = shift 0 c := by
  simpa [render_zero] using render_shift A (pl_const 0) c
private lemma render_sup {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (h : PL f) (k : PL g) : A.render (fun z => max (f z) (g z)) = A.render f ⊔ A.render g :=
  reads_eval (reads_sup (reads_of_pl A h) (reads_of_pl A k))
private lemma tr_add {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (h : PL f) (k : PL g) : tr (A.render (fun z => f z + g z)) = tr (A.render f) + tr (A.render g) := by
  simpa using tr_linear A h k 1 1
private lemma tr_sub {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (h : PL f) (k : PL g) : tr (A.render (fun z => f z - g z)) = tr (A.render f) - tr (A.render g) := by
  simpa [sub_eq_add_neg] using tr_linear A h k 1 (-1)
private lemma tr_scale {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (h : PL f) (a : ℝ) : tr (A.render (fun z => a * f z)) = a * tr (A.render f) := by
  simpa using tr_linear A h h a 0
private lemma tr_nn {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    (h : PL f) (nn : 0 ≤ f) : 0 ≤ tr (A.render f) := by
  have hm := tr_mono (reads_mono (reads_of_pl A (pl_const 0)) (reads_of_pl A h) nn)
  rwa [render_zero, tr_zero] at hm
private lemma tail_limit {P : Type*} [Lattice P] [Zero P] [Kit P] (x y : P) :
    Tendsto (fun n : ℕ => D (shift x (-n) ⊔ y) y) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun ε h => .of_forall (fun _ => h.trans_le (D_nn _ _)), ?_⟩
  intro ε h
  obtain ⟨T, hT⟩ := D_tail x y (ε / 2) (half_pos h)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).mono
    (fun _ k => (hT _ k).trans_lt (half_lt_self h))
private lemma exists_law {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P) :
    ∃ μ : Measure Phase, IsProbabilityMeasure μ ∧
      (∀ f : Label, PL f → HasMean μ f (tr (A.render f))) ∧
      (∀ f g : Label, PL f → PL g →
        HasMean μ (fun z => hinge (f z - g z)) (D (A.render f ⊔ A.render g) (A.render g))) ∧
      (∀ f g : Label, PL f → PL g →
        HasMean μ (fun z => (f z - g z) ^ 2) (D (A.render f) (A.render g))) ∧
      (∀ f g : Label, PL f → PL g →
        HasMean μ (fun z => f z * g z) (pair (A.render f) (A.render g))) := by
  let p : C_c(Phase, ℝ) →ₗ.[ℝ] ℝ := {
    domain := ⟨⟨⟨{F | PL F}, fun h k => pl_add h k⟩, pl_const 0⟩, fun c _ h => pl_scale h c⟩
    toFun := {
      toFun := fun F => tr (A.render F.val)
      map_add' := fun F G => tr_add A F.prop G.prop
      map_smul' := fun c F => tr_scale A F.prop c } }
  let : PosSMulMono ℝ C_c(Phase, ℝ) :=
    ⟨fun _ hr _ _ h z => mul_le_mul_of_nonneg_left (h z) hr⟩
  obtain ⟨Λ, eqn, pos⟩ := riesz_extension (.positive _ _) p
    (fun F nn => tr_nn A F.prop nn)
    (fun F => by
      obtain ⟨G, h, k⟩ := exists_majorant F
      exact ⟨⟨G, h⟩, k⟩)
  let Λp : C_c(Phase, ℝ) →ₚ[ℝ] ℝ := .mk₀ Λ pos
  let μ : Measure Phase := RealRMK.rieszMeasure Λp
  have mean_compact {f : Label} (h : PL f) (k : HasCompactSupport f) :
      HasMean μ f (tr (A.render f)) := by
    let F : C_c(Phase, ℝ) := ⟨⟨_, pl_cont h⟩, k⟩
    exact ⟨(pl_cont h).integrable_of_hasCompactSupport k,
      (RealRMK.integral_rieszMeasure Λp F).trans (eqn ⟨F, h⟩)⟩
  have mean_nn {f : Label} (h : PL f) (nn : ∀ z, 0 ≤ f z) :
      HasMean μ f (tr (A.render f)) := by
    let gn (n : ℕ) (z : Phase) : ℝ := min (f z) (max ((n : ℝ) - ‖z‖) 0)
    have hp (n : ℕ) : PL (gn n) := PL.inf h (PL.sup (pl_sub (pl_const _) pl_normed) (pl_const 0))
    refine hasMean_monotone_limit (fun n => mean_compact (hp n) ?_) ?_ ?_ (pl_cont h).measurable ?_ ?_
    · apply compact_of_outside (n : ℝ)
      intro z hz
      change min (f z) (max ((n : ℝ) - ‖z‖) 0) = 0
      rw [max_eq_right (sub_nonpos.mpr hz.le), min_eq_right (nn z)]
    · intro n z; exact le_min (nn z) (le_max_right _ _)
    · intro i j hij z
      exact min_le_min le_rfl (max_le_max (sub_le_sub_right (Nat.cast_le.mpr hij) _) le_rfl)
    · intro z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (f z + ‖z‖))] with n hn
      exact (min_eq_left (le_max_of_le_left (le_sub_iff_add_le.mpr hn))).symm
    · have q := pl_add h pl_normed
      let x := A.render (fun z => f z + ‖z‖)
      have l := (tail_limit x 0).sqrt.const_sub (tr (A.render f))
      rw [Real.sqrt_zero, sub_zero] at l
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => ?_)
        (fun n => tr_mono (reads_mono (reads_of_pl A (hp n)) (reads_of_pl A h)
          (fun _ => min_le_left _ _)))
      rw [sub_le_comm, ← tr_sub A h (hp n)]
      refine le_trans (tr_mono (reads_mono (reads_of_pl A (pl_sub h (hp n)))
        (reads_of_pl A (PL.sup (pl_add q (pl_const (-(n : ℝ)))) (pl_const 0)))
        (fun z => ?_))) ?_
      · change f z - min (f z) (max ((n : ℝ) - ‖z‖) 0) ≤ max (f z + ‖z‖ + -(n : ℝ)) 0
        rw [sub_le_comm]
        refine le_min (sub_le_self _ (le_max_right _ _)) ?_
        linarith only [le_max_left ((n : ℝ) - ‖z‖) 0, le_max_left (f z + ‖z‖ + -(n : ℝ)) 0]
      · rw [render_sup A (pl_add q (pl_const _)) (pl_const _), render_shift A q, render_zero]
        apply Real.le_sqrt_of_sq_le
        have hsq := tr_sq_le (shift x (-(n : ℝ)) ⊔ 0) 0
        rwa [tr_zero, sub_zero] at hsq
  have mean_all (f : Label) (h : PL f) : HasMean μ f (tr (A.render f)) := by
    have nn (z : Phase) : 0 ≤ |f z| := abs_nonneg (f z)
    have g := mean_nn (pl_add h (pl_abs h))
      (fun z => neg_le_iff_add_nonneg'.mp (neg_le_abs (f z)))
    rw [tr_add A h (pl_abs h)] at g
    simpa using hasMean_sub g (mean_nn (pl_abs h) nn)
  have hprob : IsProbabilityMeasure μ := by
    have m := mean_all (fun _ => 1) (pl_const 1)
    have w := ofReal_integral_eq_lintegral_ofReal m.integrable (.of_forall fun _ => zero_le_one)
    rw [m.val, render_const, tr_shift, tr_zero, zero_add] at w
    exact ⟨by simpa using w.symm⟩
  have mean_hinge (f g : Label) (h : PL f) (k : PL g) :
      HasMean μ (fun z => hinge (f z - g z)) (D (A.render f ⊔ A.render g) (A.render g)) := by
    let F (t : ℝ) (z : Phase) : ℝ := hinge (f z - g z + t)
    let Q (t : ℝ) : ℝ := D (shift (A.render f) t ⊔ A.render g) (A.render g)
    have meas (t : ℝ) : Measurable (F t) :=
      (pl_cont (PL.sup (pl_add (pl_sub h k) (pl_const t)) (pl_const 0))).measurable.pow_const _
    have inc (s t : ℝ) : HasMean μ (fun z => F t z - F s z) (Q t - Q s) := by
      refine hasMean_increments (C := 2) (fun s t => ?_) s t
      have hs := pl_add h (pl_const s)
      have m := hasMean_scale (hasMean_sub (mean_all _ (PL.sup hs k)) (mean_all g k)) (2 * (t - s))
      rw [render_sup A hs k, render_shift A h] at m
      obtain ⟨i, b⟩ := hasMean_near m ((meas t).sub (meas s)) (C := (t - s) ^ 2) (fun z => by
        change |F t z - F s z - 2 * (t - s) * (max (f z + s) (g z) - g z)| ≤ _
        unfold F
        rw [← max_sub_sub_right, sub_self, show f z + s - g z = f z - g z + s by ring,
          show f z - g z + t = f z - g z + s + (t - s) by ring]
        exact hinge_taylor _ _)
      refine ⟨i, ?_⟩
      have d := D_taylor (shift (A.render f) s) (A.render g) (t - s)
      rw [shift_add, add_sub_cancel] at d
      rw [two_mul]
      exact le_trans (abs_sub_le _ _ _) (add_le_add b ((abs_sub_comm _ _).trans_le d))
    suffices HasMean μ (F 0) (Q 0) by simpa [F, Q] using this
    refine hasMean_monotone_limit (fun n => inc (-(n : ℝ)) 0) ?_ ?_ (meas 0) ?_ ?_
    · intro n z; exact sub_nonneg.mpr (hinge_mono (by simp))
    · intro i j hij z
      exact sub_le_sub_left (hinge_mono (add_le_add le_rfl (neg_le_neg (Nat.cast_le.mpr hij)))) _
    · intro z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (f z - g z))] with n hn
      have e : F (-(n : ℝ)) z = 0 := by
        unfold F hinge
        rw [← sub_eq_add_neg, max_eq_right (sub_nonpos.mpr hn)]
        norm_num
      rw [e, sub_zero]
    · have L := (tail_limit (A.render f) (A.render g)).const_sub (Q 0)
      rwa [sub_zero] at L
  have mean_dist (f g : Label) (h : PL f) (k : PL g) :
      HasMean μ (fun z => (f z - g z) ^ 2) (D (A.render f) (A.render g)) := by
    have p := hasMean_add (mean_hinge f g h k) (mean_hinge g f k h)
    simp only [hinge_split] at p
    rw [sup_comm (A.render g), D_sym _ (A.render f), add_comm, D_top] at p
    exact p
  have mean_sq (f : Label) (h : PL f) : HasMean μ (fun z => (f z) ^ 2) (D (A.render f) 0) := by
    simpa [render_zero] using mean_dist f (fun _ => 0) h (pl_const 0)
  have mean_pair (f g : Label) (h : PL f) (k : PL g) :
      HasMean μ (fun z => f z * g z) (pair (A.render f) (A.render g)) := by
    convert hasMean_scale (hasMean_sub (hasMean_add (mean_sq f h) (mean_sq g k))
      (mean_dist f g h k)) (1 / 2) using 1
    · funext z; ring
    · unfold pair; ring
  exact ⟨μ, hprob, mean_all, mean_hinge, mean_dist, mean_pair⟩
end LawDistHelpers

section MarginalHelpers

open Filter MeasureTheory Topology
open OAI.NumberTheory.RankCircuits.Velo
open Conjectures.Bsd.UpperAirSubsV1.Velo
private def cutFn (d x : ℝ) : ℝ :=
  (hinge x - hinge (x - d) - hinge (x - d) + hinge (x - 2 * d)) / (2 * d ^ 2)
private lemma cutFn_bound {d : ℝ} (p : 0 < d) (x : ℝ) : |cutFn d x| ≤ 1 := by
  unfold cutFn
  have s : 0 < 2 * d ^ 2 := by positivity
  rw [abs_div, abs_of_pos s, div_le_one s, abs_le]
  have m := hinge_taylor (x - d) d
  have n := hinge_taylor (x - d) (-d)
  rw [sub_add_cancel, abs_le] at m
  rw [show x - d + -d = x - 2 * d by ring, abs_le] at n
  exact ⟨by linear_combination m.1 + n.1, by linear_combination m.2 + n.2⟩
private def stepD (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma stepD_pos (n : ℕ) : 0 < stepD n := by unfold stepD; positivity
private lemma cutFn_lim (x a : ℝ) :
    Tendsto (fun n => cutFn (stepD n) (x + -a)) atTop
      (𝓝 ((Set.Ioi a).indicator (fun _ => (1 : ℝ)) x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge a x with h | h
  · have t : Tendsto stepD atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [t.eventually (gt_mem_nhds (half_pos (sub_pos.mpr h)))] with n hn
    have p := stepD_pos n
    change stepD n < (x - a) / 2 at hn
    have g : 0 ≤ x + -a := by linarith
    have j : 0 ≤ x + -a - stepD n := by linarith
    have k : 0 ≤ x + -a - 2 * stepD n := by linarith
    unfold cutFn hinge
    rw [Set.indicator_of_mem (show x ∈ Set.Ioi a from h),
      max_eq_left g, max_eq_left j, max_eq_left k]
    field_simp
    ring
  · refine .of_forall (fun n => ?_)
    have p := stepD_pos n
    have g : x + -a ≤ 0 := by linarith
    have j : x + -a - stepD n ≤ 0 := by linarith
    have k : x + -a - 2 * stepD n ≤ 0 := by linarith
    unfold cutFn hinge
    dsimp only
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioi a from not_lt.mpr h),
      max_eq_right g, max_eq_right j, max_eq_right k]
    simp
private def tailDiff (q : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (2 * s ^ 2)⁻¹ * (q c - q (c - s) - q (c - s) + q (c - 2 * s))
private lemma test_lim {μ : Measure ℝ} {q : ℝ → ℝ} [IsProbabilityMeasure μ]
    (h : TailTest μ q) (a : ℝ) :
    Tendsto (fun n => tailDiff q (-a) (stepD n)) atTop (𝓝 (μ.real (Set.Ioi a))) := by
  have m (c s : ℝ) : HasMean μ (fun x => cutFn s (x + c)) (tailDiff q c s) := by
    have e := h (c - s)
    simpa only [cutFn, tailDiff, add_sub_assoc, div_eq_inv_mul] using
      hasMean_scale (hasMean_add (hasMean_sub (hasMean_sub (h c) e) e) (h (c - 2 * s))) ((2 * s ^ 2)⁻¹)
  have t := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (m (-a) (stepD n)).integrable.aestronglyMeasurable)
    (integrable_const _)
    (fun n => .of_forall (fun x => by rw [Real.norm_eq_abs]; exact cutFn_bound (stepD_pos n) _))
    (.of_forall (fun x => cutFn_lim x a))
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one] at t
  exact t.congr (fun n => (m (-a) (stepD n)).val)
private lemma tailTest_unique {μ ν : Measure ℝ} {q : ℝ → ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TailTest μ q) (k : TailTest ν q) : μ = ν := by
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  have r := tendsto_nhds_unique (test_lim h a) (test_lim k a)
  have e : μ (Set.Ioi a) = ν (Set.Ioi a) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp r
  rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, e]
private lemma hasMean_map_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {φ : X → Y} {g : Y → ℝ} {a : ℝ}
    (p : Measurable φ) (k : Measurable g) :
    HasMean (m.map φ) g a ↔ HasMean m (fun x => g (φ x)) a := by
  have eqn := integral_map (μ := m) p.aemeasurable k.aestronglyMeasurable
  have i := integrable_map_measure (μ := m) k.aestronglyMeasurable p.aemeasurable
  exact ⟨fun h => ⟨i.mp h.integrable, eqn.symm.trans h.val⟩,
    fun h => ⟨i.mpr h.integrable, eqn.trans h.val⟩⟩
end MarginalHelpers
end Conjectures.Bsd.UpperAirSubsP373VeloTailMarginalAux

theorem Conjectures.Bsd.UpperAirSubsP373VeloTailMarginal :
    Conjectures.Bsd.UpperAirSubsV1.Velo.VeloMarginalProp := by
  open Conjectures.Bsd.UpperAirSubsV1.Velo
    Conjectures.Bsd.UpperAirSubsP373VeloTailMarginalAux in
  refine ⟨fun _ _ _ hμ hν h1 h2 => @tailTest_unique _ _ _ hμ hν h1 h2, ?_⟩
  intro P _ _ _ A
  obtain ⟨μ, hprob, hmean, hhinge, _, _⟩ := exists_law A
  have tail_diff : ∀ f g : Label, PL f → PL g →
      TailTest (μ.map (fun z => f z - g z)) (tailCurve (A.render f) (A.render g)) := by
    intro f g hf hg c
    rw [hasMean_map_iff (pl_cont (pl_sub hf hg)).measurable (by unfold hinge; fun_prop)]
    have m := hhinge (fun z => f z + c) g (pl_add hf (pl_const c)) hg
    rw [render_shift A hf c] at m
    simpa only [sub_add_eq_add_sub, tailCurve] using m
  refine ⟨μ, hprob, hmean, fun f hf => ?_, tail_diff⟩
  simpa [render_zero] using tail_diff f (fun _ => 0) hf (pl_const 0)
