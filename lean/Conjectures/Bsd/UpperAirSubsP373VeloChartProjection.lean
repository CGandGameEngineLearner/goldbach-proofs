import Mathlib
import Conjectures.Bsd.ClosureUpperAirSubsV1

/-!
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license (Apache-2.0).
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:
- OAI/NumberTheory/RankCircuits/Torque/Velocity/{Branch,Labels,Projection}.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsP373VeloChartProjectionAux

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


section ProjHelpers

open Filter Topology
open OAI.NumberTheory.RankCircuits.Velo
open Conjectures.Bsd.UpperAirSubsV1.Velo

private lemma eq_of_trace {P : Type*} [Lattice P] [Zero P] [Kit P]
    {x y : P} (h : x ≤ y) (k : tr x = tr y) : x = y :=
  by_contra fun n => (tr_strict (lt_of_le_of_ne h n)).ne k

private lemma quadratic_zero_p (d : ℝ → ℝ → ℝ) (add : ∀ s t u, d s u = d s t + d t u)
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

private lemma tail_limit_p {P : Type*} [Lattice P] [Zero P] [Kit P] (x y : P) :
    Tendsto (fun n : ℕ => D (shift x (-n) ⊔ y) y) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun ε h => .of_forall (fun _ => h.trans_le (D_nn _ _)), ?_⟩
  intro ε h
  obtain ⟨T, hT⟩ := D_tail x y (ε / 2) (half_pos h)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).mono
    (fun _ k => (hT _ k).trans_lt (half_lt_self h))

private lemma hinge_compare {P Q : Type*} [Lattice P] [Zero P] [Kit P]
    [Lattice Q] [Zero Q] [Kit Q] (x y : P) (u v : Q)
    (e : ∀ c, tr (shift x c ⊔ y) - tr y = tr (shift u c ⊔ v) - tr v) :
    D (x ⊔ y) y = D (u ⊔ v) v := by
  let f (c : ℝ) : ℝ := D (shift x c ⊔ y) y - D (shift u c ⊔ v) v
  have k (s t : ℝ) : f t - f s = 0 := by
    refine quadratic_zero_p (fun a b => f b - f a) (by intros; ring) (C := 2) (fun a b => ?_) s t
    have A := D_taylor (shift x a) y (b - a)
    have B := D_taylor (shift u a) v (b - a)
    rw [e] at A
    rw [shift_add, add_sub_cancel] at A B
    rcases abs_le.mp A with ⟨A1, A2⟩
    rcases abs_le.mp B with ⟨B1, B2⟩
    unfold f
    exact abs_le.mpr ⟨by linear_combination A1 + B2, by linear_combination A2 + B1⟩
  have z : f 0 = 0 := by
    have t := (tail_limit_p x y).sub (tail_limit_p u v)
    rw [sub_self] at t
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n : ℕ => (sub_eq_zero.mp (k 0 (-n))).symm) t
  simpa [f, sub_eq_zero] using z

private lemma twin_iso {P Q : Type*} [Lattice P] [Zero P] [Kit P]
    [Lattice Q] [Zero Q] [Kit Q] {R : Label → P} {S : Label → Q}
    (h : Twin R S) {f g : Label} (p : PL f) (q : PL g) :
    D (R f) (R g) = D (S f) (S g) := by
  have k {f g : Label} (a : PL f) (b : PL g) :
      D (R f ⊔ R g) (R g) = D (S f ⊔ S g) (S g) := by
    refine hinge_compare _ _ _ _ (fun c => ?_)
    have ha : PL (fun z => f z + c) := by
      clear b h
      induction a with
      | sup _ _ i j => simpa only [max_add_add_right] using i.sup j
      | inf _ _ i j => simpa only [min_add_add_right] using i.inf j
      | aff a1 a2 a3 =>
        convert PL.aff a1 a2 (a3 + c) using 1
        funext z; ring
    rw [← h.left.shifted a, ← h.right.shifted a,
      ← h.left.sup ha b, ← h.right.sup ha b,
      h.mass (ha.sup b), h.mass b]
  rw [← D_top (R f), ← D_top (S f), k p q,
    D_sym (R f), sup_comm (R f), k q p, sup_comm (S g), D_sym _ (S f)]

private lemma chart_render {P : Type*} [Lattice P] [Zero P] [Kit P]
    (A : Plane P) (R : Label → P) (h : Chart R) (e : ∀ v : Phase, aim R v = A.base v)
    {f : Label} (p : PL f) : R f = A.render f := by
  induction p with
  | aff a b c =>
    have hdir : PL (fun z => a * z.1 + b * z.2) := by simpa using PL.aff a b 0
    rw [h.shifted hdir c, reads_eval (reads_shifted (reads_dir A a b) c)]
    exact congrArg (shift · c) (e (a, b))
  | sup p q ih1 ih2 =>
    rw [h.sup p q, reads_eval (reads_sup (reads_of_pl A p) (reads_of_pl A q)), ih1, ih2]
  | inf p q ih1 ih2 =>
    rw [h.inf p q, reads_eval (reads_inf (reads_of_pl A p) (reads_of_pl A q)), ih1, ih2]

private lemma chart_same {P : Type*} [Lattice P] [Zero P] [Kit P]
    (R S : Label → P) (h : Chart R)
    (mono : ∀ f g : Label, PL f → PL g → f ≤ g → S f ≤ S g)
    (m : ∀ f : Label, PL f → tr (S f) = tr (R f))
    (e : ∀ a b c : ℝ, S (fun z => a * z.1 + b * z.2 + c) = R (fun z => a * z.1 + b * z.2 + c))
    {f : Label} (p : PL f) : S f = R f := by
  induction p with
  | aff a b c => exact e a b c
  | sup p q ih1 ih2 =>
    symm
    refine eq_of_trace ?_ (m _ (p.sup q)).symm
    rw [h.sup p q, ← ih1, ← ih2]
    exact sup_le (mono _ _ p (p.sup q) (fun _ => le_max_left _ _))
      (mono _ _ q (p.sup q) (fun _ => le_max_right _ _))
  | inf p q ih1 ih2 =>
    refine eq_of_trace ?_ (m _ (p.inf q))
    rw [h.inf p q, ← ih1, ← ih2]
    exact le_inf (mono _ _ (p.inf q) p (fun _ => min_le_left _ _))
      (mono _ _ (p.inf q) q (fun _ => min_le_right _ _))

end ProjHelpers

end Conjectures.Bsd.UpperAirSubsP373VeloChartProjectionAux

theorem Conjectures.Bsd.UpperAirSubsP373VeloChartProjection :
    Conjectures.Bsd.UpperAirSubsV1.Velo.VeloProjectionProp := by
  open Conjectures.Bsd.UpperAirSubsP373VeloChartProjectionAux in
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ htw _ _ hf hg => twin_iso htw hf hg,
    fun _ _ _ _ A R hch haim _ hf => chart_render A R hch haim hf,
    fun _ _ _ _ R S hch hmono hm haff _ hf => chart_same R S hch hmono hm haff hf⟩
