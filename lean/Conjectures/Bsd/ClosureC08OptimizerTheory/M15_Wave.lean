import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced
import Conjectures.Bsd.ClosureC08OptimizerTheory.M08_GeomPress
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST
import Conjectures.Bsd.ClosureC08OptimizerTheory.M10_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M11_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M12_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M13_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M14_Wave

/-!
Auto-ported bundle `M15_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob Cut

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr} {U : W.C.Cut}

 

theorem power_le (A) : v.power h A ≤ A.full := by unfold power; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem _s_power_le (A) : v.power h A ≤ A.full := v.power_le h A

private lemma _iso_mul_m15 {C : Conjectures.Bsd.SeedC03.Sheet} [C.Tensor] {f g : C.Arr} (hf : f.Iso) (hg : g.Iso) : (f * g).Iso :=
  ⟨Arr.mono_of_left_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]),
   Arr.epi_of_right_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul])⟩

@[simp] theorem power_zero (A) : v.power 0 A = A.full := by
  rw [power, incoming_zero, im_id]

theorem power_of_neg {h} (p : h < 0) (A) : v.power h A = ⊥ := by
  rw [power, v.incoming_of_neg p, im_zero]

theorem power_mul (A B : W.C.Ob) : v.power h (A * B) = v.power h A * B.full := by
  rw [power, incoming_mul, im_mul, im_id, power]

theorem mul_power (A B : W.C.Ob) : v.power h (A * B) = A.full * v.power h B := by
  rw [power, mul_incoming, im_mul, im_id, power]

theorem power_one_mul (A : W.C.Ob) : v.power h 1 * A.full = v.power h A := by
  rw [← power_mul, one_mul]

theorem power_one_mul_le (U) : v.power h 1 * U ≤ U :=
  calc
    _ ≤ 1 * U := mul_le_mul_left ((v.power_le h 1).trans_eq full_one) _
    _ = _ := one_mul _

theorem map_power_one_mul (u : U ≤ f.src.full) :
    f.map (v.power h 1 * U) = v.power h 1 * f.map U := by
  simpa only [id_one, one_mul] using map_id_mul (v.power_le h 1) u

theorem map_power (s : f.src = A) :
    f.map (v.power h A) = v.power h 1 * f.im := by
  focus (rewrite [← power_one_mul, map_power_one_mul, map_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_power_le (hf : (Arr.On (f) (A) (B))) :
    f.map (v.power h A) ≤ v.power h B := by
  rw [v.map_power _ hf.src, ← v.power_one_mul h B]
  exact mul_le_mul_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) _

theorem map_power_of_epi (hf : (Arr.On (f) (A) (B))) (e : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [v.map_power _ hf.src, e.im, hf.tgt, power_one_mul]

theorem map_incoming_shift (u : U ≤ A.full) :
    (v.incoming h A).map (v.shiftCut (-h) U) = v.power h 1 * U := by
  rw [power, incoming_one, incoming, shiftCut]
  focus (rewrite [map_mul_id, map_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem power_add {h} (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.power (h+k) A = v.power h 1 * v.power k A := by
  rw [power, v.incoming_add p q, im_comp, ← shiftCut_im]
  exact v.map_incoming_shift _ (v.power_le ..)

theorem power_anti {h k} (p : 0 ≤ h) (e : h ≤ k) (A) :
    v.power k A ≤ v.power h A := by
  rw [← sub_add_cancel k h, v.power_add (sub_nonneg.mpr e) p]
  exact v.power_one_mul_le ..

theorem eta_power {h} (p : 0 ≤ h) (A) :
    W.η.cut (v.power h A) = (W.η.ob A).full := by
  rw [power, W.η.cut_imT, v.eta_incoming p, im_id]

theorem power_shift (w : W.Place) (t) (A) :
    v.power h (w.shift t A) = w.shiftCut t (v.power h A) :=
  v.mul_power h _ _

 

variable {h}

theorem killed_iff (p : 0 ≤ h) : v.Killed h A ↔ v.power h A = ⊥ :=
  ⟨fun e => e.power, fun e => ⟨p,e⟩⟩

theorem killed_iff_incoming (p : 0 ≤ h) :
    v.Killed h A ↔ v.incoming h A = (v.shift (-h) A).zero A := by
  rw [v.killed_iff p, power, eq_zero_iff_im (v.incoming_on ..)]

theorem killed_iff_outgoing (p : 0 ≤ h) :
    v.Killed h A ↔ v.outgoing h A = A.zero (v.shift h A) := by
  rw [v.killed_iff_incoming p, ← v.shiftArr_inj h,
    ← outgoing_eq_shiftArr, shiftArr_zero_arr, shift_shift_neg]

theorem killed_zero (p : 0 ≤ h) : v.Killed h 0 :=
  ⟨p, le_bot_iff.mp ((v.power_le ..).trans_eq full_zero)⟩

@[simp] theorem killed_zero_iff : v.Killed 0 A ↔ A = 0 := by
  rw [v.killed_iff le_rfl, power_zero]
  exact ⟨StrictZero.eq_zero A, fun e => by rw [e, full_zero]⟩

namespace Killed
variable {v}

theorem incoming (a : v.Killed h A) :
    v.incoming h A = (v.shift (-h) A).zero A :=
  (v.killed_iff_incoming a.nonneg).mp a

theorem outgoing (a : v.Killed h A) :
    v.outgoing h A = A.zero (v.shift h A) :=
  (v.killed_iff_outgoing a.nonneg).mp a

theorem tor (a : v.Killed h A) : W.Tor A := by
  rw [W.tor_iff, ← v.eta_power a.nonneg, a.power, W.η.cut_bot]

theorem isLocal (a : v.Killed h A) : v.Local A := ⟨_, a⟩

theorem of_le (a : v.Killed h A) {k} (e : h ≤ k) : v.Killed k A :=
  ⟨a.nonneg.trans e, le_bot_iff.mp ((v.power_anti a.nonneg e A).trans_eq a.power)⟩

theorem map_power (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) :
    f.map (v.power h A) = ⊥ :=
  le_bot_iff.mp ((v.map_power_le _ hf).trans_eq b.power)

theorem le_ker (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) :
    v.power h A ≤ f.ker := by
  focus (rewrite [← map_eq_bot_iff, b.map_power hf]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem of_mono (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) (m : f.Mono) : v.Killed h A :=
  ⟨b.nonneg, le_bot_iff.mp ((b.le_ker hf).trans_eq m.ker)⟩

theorem of_epi (a : v.Killed h A) (hf : (Arr.On (f) (A) (B))) (e : f.Epi) : v.Killed h B := by
  refine ⟨a.nonneg, ?_⟩
  rw [← v.map_power_of_epi _ hf e, a.power, map_bot]

theorem sub (a : v.Killed h A) (U) : v.Killed h (A.sub U) :=
  a.of_mono (incl_on ..) (mono_incl ..)

theorem quot (a : v.Killed h A) (U) : v.Killed h (A.quot U) :=
  a.of_epi (Ob.proj_on ..) (Ob.epi_proj ..)

theorem tag (a : v.Killed h A) (r) : v.Killed h (A.tag r) :=
  a.of_epi (enter_on ..) (epi_enter ..)

theorem mul_right (a : v.Killed h A) (B) : v.Killed h (A * B) := by
  refine ⟨a.nonneg, ?_⟩
  rw [power_mul, a.power, bot_mul_cut]

theorem mul_left (a : v.Killed h A) (B) : v.Killed h (B * A) := by
  refine ⟨a.nonneg, ?_⟩
  rw [mul_power, a.power, mul_bot_cut]

theorem shift (a : v.Killed h A) (w : W.Place) (t) :
    v.Killed h (w.shift t A) :=
  a.mul_left _

theorem power_one_mul_eq (a : v.Killed h A) (u : U ≤ A.full) :
    v.power h 1 * U = ⊥ := by
  exact le_bot_iff.mp ((mul_le_mul_right u _).trans_eq
    ((v.power_one_mul h A).trans a.power))

end Killed

theorem power_plus (h) (A B : W.C.Ob) :
    v.power h ((HasPlus.plus (A) (B))) = A.box B (v.power h A) (v.power h B) := by
  rw [hp_ob_eq, box, map_power _ _ (src_inl ..), map_power _ _ (src_inr ..),
      ← mul_sup_cut, sup_im_inl_inr, power_one_mul]

variable {v} in
theorem Killed.plus (a : v.Killed h A) (b : v.Killed h B) :
    v.Killed h ((HasPlus.plus (A) (B))) := by
  refine ⟨a.nonneg, ?_⟩
  rw [power_plus, a.power, b.power, box, map_bot, map_bot, sup_bot_eq]

@[simp] theorem killed_plus :
    v.Killed h ((HasPlus.plus (A) (B))) ↔ v.Killed h A ∧ v.Killed h B :=
  ⟨fun a => ⟨a.of_mono ⟨Ob.src_inl .., by rw [hp_ob_eq]; exact Ob.tgt_inl ..⟩ Ob.mono_inl, a.of_mono ⟨Ob.src_inr .., by rw [hp_ob_eq]; exact Ob.tgt_inr ..⟩ Ob.mono_inr⟩,
    fun p => p.1.plus p.2⟩

@[simp] theorem killed_shift (w : W.Place) (t) :
    v.Killed h (w.shift t A) ↔ v.Killed h A :=
  ⟨fun a => by simpa only [shift_neg_shift] using a.shift w (-t),
    fun a => a.shift w t⟩

theorem killed_exact (ex : Exact f g)
    (a : v.Killed h f.src) {k} (b : v.Killed k g.tgt) :
    v.Killed (h+k) f.tgt := by
  refine ⟨add_nonneg a.nonneg b.nonneg, ?_⟩
  have le : v.power k f.tgt ≤ f.im := ex.eq.symm ▸ b.le_ker ⟨ex.mid.symm, rfl⟩
  rw [v.power_add a.nonneg b.nonneg]
  apply le_bot_iff.mp
  refine le_trans (mul_le_mul_right le _) ?_
  rw [← v.map_power h (f := f) rfl, a.power, map_bot]

theorem killed_quot_iff (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.quot U) ↔ v.power h A ≤ U := by
  focus (rewrite [v.killed_iff p, ← v.map_power_of_epi h (A.proj_on U) (A.epi_proj U),
    map_eq_bot_iff, ker_proj u]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem killed_sub_iff (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.sub U) ↔ v.power h 1 * U = ⊥ := by
  focus (rewrite [v.killed_iff p, ← (A.mono_incl U).map_inj, map_bot, map_power,
    im_incl u]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Local
variable {v}

theorem tor (a : v.Local A) : W.Tor A := a.elim fun _ h => h.tor

theorem of_mono (b : v.Local B) (hf : (Arr.On (f) (A) (B))) (m : f.Mono) :
    v.Local A := b.elim fun _ h => (h.of_mono hf m).isLocal

theorem of_epi (a : v.Local A) (hf : (Arr.On (f) (A) (B))) (e : f.Epi) :
    v.Local B := a.elim fun _ h => (h.of_epi hf e).isLocal

theorem sub (a : v.Local A) (U) : v.Local (A.sub U) :=
  a.of_mono (incl_on ..) (mono_incl ..)

theorem quot (a : v.Local A) (U) : v.Local (A.quot U) :=
  a.of_epi (Ob.proj_on ..) (Ob.epi_proj ..)

theorem tag (a : v.Local A) (r) : v.Local (A.tag r) :=
  a.of_epi (enter_on ..) (epi_enter ..)

theorem mul_right (a : v.Local A) (B) : v.Local (A * B) :=
  a.elim fun _ h => (h.mul_right B).isLocal

theorem mul_left (a : v.Local A) (B) : v.Local (B * A) :=
  a.elim fun _ h => (h.mul_left B).isLocal

theorem shift (a : v.Local A) (w : W.Place) (t) :
    v.Local (w.shift t A) :=
  a.mul_left _

theorem common (a : v.Local A) (b : v.Local B) :
    ∃ h, v.Killed h A ∧ v.Killed h B := by
  obtain ⟨h,a⟩ := a
  obtain ⟨k,b⟩ := b
  exact ⟨_, a.of_le (le_max_left h k), b.of_le (le_max_right ..)⟩

theorem plus (a : v.Local A) (b : v.Local B) : v.Local ((HasPlus.plus (A) (B))) := by
  obtain ⟨_, a, b⟩ := a.common b
  exact (a.plus b).isLocal

end Local

@[simp] theorem local_zero : v.Local 0 := (v.killed_zero (le_refl 0)).isLocal

@[simp] theorem local_plus :
    v.Local ((HasPlus.plus (A) (B))) ↔ v.Local A ∧ v.Local B :=
  ⟨fun a => ⟨a.of_mono ⟨Ob.src_inl .., by rw [hp_ob_eq]; exact Ob.tgt_inl ..⟩ Ob.mono_inl, a.of_mono ⟨Ob.src_inr .., by rw [hp_ob_eq]; exact Ob.tgt_inr ..⟩ Ob.mono_inr⟩,
    fun p => p.1.plus p.2⟩

@[simp] theorem local_shift (w : W.Place) (t) :
    v.Local (w.shift t A) ↔ v.Local A := by
  simp only [Local, killed_shift]

theorem local_exact (ex : Exact f g)
    (a : v.Local f.src) (b : v.Local g.tgt) : v.Local f.tgt := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  exact (v.killed_exact ex a b).isLocal

theorem local_shortExact (ex : ShortExact f g) :
    v.Local f.tgt ↔ v.Local f.src ∧ v.Local g.tgt :=
  ⟨fun h => ⟨h.of_mono (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ex.mono, h.of_epi ⟨ex.mid.symm,rfl⟩ ex.epi⟩,
    fun p => v.local_exact ex.toExact p.1 p.2⟩

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

 

theorem tape_eq :
    v.tape h = (1 : W.C.Ob).quot (v.power h 1) := by
  rw [power, incoming_one]; rfl

theorem tapeProj_eq :
    v.tapeProj h = (1 : W.C.Ob).proj (v.power h 1) := by
  rw [power, incoming_one]; rfl

theorem tapeProj_on : (Arr.On (v.tapeProj h) (1) (v.tape h)) := Ob.proj_on ..

@[simp] theorem src_tapeProj : (v.tapeProj h).src = 1 := (tapeProj_on ..).src
@[simp] theorem tgt_tapeProj : (v.tapeProj h).tgt = v.tape h := (tapeProj_on ..).tgt

theorem epi_tapeProj : (v.tapeProj h).Epi := Ob.epi_proj ..

theorem ker_tapeProj : (v.tapeProj h).ker = v.power h 1 := by
  focus (rewrite [tapeProj_eq, ker_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem exact_tapeProj : Exact (v.incoming h 1) (v.tapeProj h) :=
  ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), (ker_tapeProj ..).symm⟩

theorem killed_tape {h} (p : 0 ≤ h) : v.Killed h (v.tape h) := by
  rw [tape_eq]
  exact (v.killed_quot_iff p (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr le_rfl

theorem tor_tape {h} (p : 0 ≤ h) : W.Tor (v.tape h) :=
  (v.killed_tape p).tor

@[simp] theorem tape_zero : v.tape 0 = 0 := by
  rw [tape_eq, power_zero, quot_full]

theorem tape_of_neg {h} (n : h < 0) : v.tape h = 1 := by
  rw [tape_eq, v.power_of_neg n, quot_bot]

theorem tapeProj_of_neg {h} (n : h < 0) : v.tapeProj h = 1 := by
  rw [tapeProj_eq, v.power_of_neg n, proj_bot, id_one]

 

@[simp] theorem src_reduce (A) : (v.reduce h A).src = A := by
  rw [reduce, src_mul, src_tapeProj, src_id, one_mul]

@[simp] theorem tgt_reduce (A) : (v.reduce h A).tgt = v.red h A := by
  rw [reduce, tgt_mul, tgt_tapeProj, tgt_id, red]

theorem reduce_on (A) : (Arr.On (v.reduce h A) (A) (v.red h A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem epi_reduce (A) : (v.reduce h A).Epi :=
  (v.epi_tapeProj h).mul_id _

theorem red_one : v.red h 1 = v.tape h := mul_one _

theorem reduce_one : v.reduce h 1 = v.tapeProj h := by
  rw [reduce, id_one, mul_one]

theorem exact_reduce (A) : Exact (v.incoming h A) (v.reduce h A) := by
  have ex := (v.exact_tapeProj h).mul_id_of_epi (v.epi_tapeProj h) A
  rw [incoming_one] at ex
  exact ex

theorem ker_reduce (A) : (v.reduce h A).ker = v.power h A :=
  (v.exact_reduce h A).eq.symm

theorem shortExact_reduce {h} (p : 0 ≤ h) (a : W.Bundle A) :
    ShortExact (v.incoming h A) (v.reduce h A) :=
  ⟨v.exact_reduce h A, v.mono_incoming p a, v.epi_reduce ..⟩

theorem killed_red {h} (p : 0 ≤ h) (A) : v.Killed h (v.red h A) :=
  (v.killed_tape p).mul_right _

theorem tor_red {h} (p : 0 ≤ h) (A) : W.Tor (v.red h A) :=
  (v.killed_red p A).tor

theorem local_red {h} (p : 0 ≤ h) (A) : v.Local (v.red h A) :=
  (v.killed_red p A).isLocal

@[simp] theorem red_zero (A) : v.red 0 A = 0 := by
  rw [red, tape_zero, zero_mul]

@[simp] theorem red_zero_ob : v.red h 0 = 0 := mul_zero _

theorem red_of_neg {h} (n : h < 0) (A) : v.red h A = A := by
  rw [red, v.tape_of_neg n, one_mul]

theorem reduce_of_neg {h} (n : h < 0) (A) : v.reduce h A = A.id := by
  rw [reduce, v.tapeProj_of_neg n, one_mul]

theorem d_red {h} (p : 0 ≤ h) (a : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := by
  have e := W.d_shortExact (v.shortExact_reduce p a)
  rw [tgt_incoming, src_incoming, tgt_reduce, d_shift, mul_neg,
    neg_mul, add_assoc] at e
  exact (neg_add_eq_zero.mp (add_left_cancel ((add_zero _).trans e)).symm).symm

theorem d_tape {h} (p : 0 ≤ h) :
    W.d (v.tape h) = v.weight * h := by
  rw [← red_one, v.d_red p W.bundle_one, W.r_one, mul_one]

theorem red_ne_zero {h} (p : 0 < h) (a : W.Bundle A) (n : A ≠ 0) :
    v.red h A ≠ 0 := by
  intro z
  have t : 0 < W.d (v.red h A) := by
    rw [v.d_red p.le a]
    exact mul_pos (mul_pos v.pos p) (a.r_pos n)
  rw [z, W.d_zero] at t
  exact t.false

theorem red_not_bundle {h} (p : 0 ≤ h) (n : v.red h A ≠ 0) :
    ¬ W.Bundle (v.red h A) :=
  fun b => n (b.eq_zero (v.tor_red p A))

theorem tape_not_bundle {h} (p : 0 < h) : ¬ W.Bundle (v.tape h) := by
  intro b
  have t := v.d_tape p.le
  rw [b.eq_zero (v.tor_tape p.le), W.d_zero] at t
  exact (mul_pos v.pos p).ne t

 

theorem roof_tape {h} (p : 0 < h) :
    W.roof (v.tape h) = v.tapeProj h := by
  have n := v.tape_not_bundle p
  rw [tape_eq] at n ⊢
  focus (rewrite [W.roof_quot (v.power_le h 1) n, W.roof_id W.bundle_one, comp_id, tapeProj_eq]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem central_tape : (v.tape h).Central := by
  rcases lt_trichotomy h 0 with n|rfl|p
  · rw [v.tape_of_neg n]
    exact central_one
  · rw [tape_zero]
    exact central_zero
  intro X
  apply apart_of_roof_apart
  · rw [(v.tor_tape p.le).eta]
    exact zero_apart _
  · rw [v.roof_tape p, src_tapeProj]
    exact one_apart _

theorem reduce_eq_proj (A) :
    v.reduce h A = A.proj (v.power h A) := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.reduce_of_neg n, v.power_of_neg n, proj_bot]
  refine W.force_proj_tor (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (v.epi_reduce ..) (v.ker_reduce ..) (v.tor_red p A) ?_
  intro b
  have pos : 0 < h := p.lt_of_ne (by rintro rfl; simp at b)
  rw [red] at b ⊢
  focus (rewrite [W.roof_mul b, v.roof_tape pos, reduce,
    mul_eq_comp (v.tapeProj h) (W.roof A), W.roof_tgt,
    src_tapeProj, id_one, one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem red_eq_quot (A) :
    v.red h A = A.quot (v.power h A) := by
  rw [← tgt_reduce, reduce_eq_proj, Ob.tgt_proj]

theorem roof_red (n : ¬ W.Bundle (v.red h A)) :
    W.roof (v.red h A) = (Arr.comp (v.reduce h A) (W.roof A)) := by
  rw [red_eq_quot] at n ⊢
  rw [reduce_eq_proj]
  exact W.roof_quot (v.power_le ..) n

theorem roof_red_bundle {h} (p : h ≠ 0) (a : W.Bundle A) :
    W.roof (v.red h A) = v.reduce h A := by
  rcases p.lt_or_gt with n|p
  · rw [v.red_of_neg n, W.roof_id a, v.reduce_of_neg n]
  by_cases z : A = 0
  · rw [z, red_zero_ob, W.roof_id W.bundle_zero]
    have k := v.killed_zero p.le
    rw [reduce_eq_proj, k.power, proj_bot]
  focus (rewrite [v.roof_red h (v.red_not_bundle p.le (v.red_ne_zero p a z)), W.roof_id a, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Killed
variable {v h}

theorem red_eq (k : v.Killed h A) : v.red h A = A := by
  rw [red_eq_quot, k.power, quot_bot]

theorem reduce_eq (k : v.Killed h A) : v.reduce h A = A.id := by
  rw [reduce_eq_proj, k.power, proj_bot]

end Killed

theorem red_eq_band {h} (p : 0 ≤ h) (a : W.Bundle A) :
    v.red h A = W.band (v.shift (-h) A) A := by
  rw [red_eq_quot, power, v.incoming_eq_incl p a, band]

theorem reduce_eq_bandProj {h} (p : 0 ≤ h) (a : W.Bundle A) :
    v.reduce h A = W.bandProj (v.shift (-h) A) A := by
  rw [reduce_eq_proj, power, v.incoming_eq_incl p a, bandProj]

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

 

@[simp] theorem src_redArr (f) : (v.redArr h f).src = v.red h f.src :=
  src_mul ..

@[simp] theorem tgt_redArr (f) : (v.redArr h f).tgt = v.red h f.tgt :=
  tgt_mul ..

theorem redArr_on (hf : (Arr.On (f) (A) (B))) :
    (Arr.On (v.redArr h f) (v.red h A) (v.red h B)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem redArr_id (A : W.C.Ob) :
    v.redArr h A.id = (v.red h A).id :=
  (id_mul ..).symm

@[simp] theorem redArr_zero_arr (A B : W.C.Ob) :
    v.redArr h (A.zero B) = (v.red h A).zero (v.red h B) :=
  mul_zero_arr ..

theorem redArr_add (e : f.Par g) :
    v.redArr h (f + g) = v.redArr h f + v.redArr h g :=
  mul_add_arr _ e

@[simp] theorem redArr_neg (f) :
    v.redArr h (-f) = -v.redArr h f :=
  mul_neg_arr ..

theorem redArr_sub (e : f.Par g) :
    v.redArr h (f - g) = v.redArr h f - v.redArr h g :=
  mul_sub_arr _ e

theorem redArr_comp (mid : f.tgt = g.src) :
    v.redArr h ((Arr.comp (g) (f))) = (Arr.comp (v.redArr h g) (v.redArr h f)) :=
  id_mul_comp _ mid

theorem redArr_of_neg {h} (n : h < 0) (f) :
    v.redArr h f = f := by
  rw [redArr, v.tape_of_neg n, id_one, one_mul]

theorem iso_redArr (i : f.Iso) : (v.redArr h f).Iso :=
  _iso_mul_m15 (Ob.iso_id _) i

theorem epi_redArr (e : f.Epi) : (v.redArr h f).Epi :=
  e.id_mul _

theorem exact_redArr (ex : Exact f g) (e : g.Epi) :
    Exact (v.redArr h f) (v.redArr h g) :=
  ex.id_mul_of_epi e _

theorem shortExact_redArr (ex : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.redArr h f) (v.redArr h g) :=
  ex.id_mul_of_flat_tgt b.flat _

 

theorem redArr_reduce (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.redArr h f) (v.reduce h A)) = (Arr.comp (v.reduce h B) (f)) := by
  focus (rewrite [redArr, reduce, reduce, ← comp_mul_comp, id_comp, comp_id,
    mul_eq_comp (v.tapeProj h) f, src_tapeProj, id_one, one_mul, hf.tgt]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem redArr_eq_of_reduce (hf : (Arr.On (f) (A) (B)))
    (s : g.src = v.red h A)
    (e : (Arr.comp (g) (v.reduce h A)) = (Arr.comp (v.reduce h B) (f))) :
    v.redArr h f = g := by
  apply (v.epi_reduce h A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [v.redArr_reduce h hf, e]

theorem map_redArr_reduce (hf : (Arr.On (f) (A) (B))) (U) :
    (v.redArr h f).map ((v.reduce h A).map U) = (v.reduce h B).map (f.map U) := by
  rw [← map_comp, v.redArr_reduce h hf, map_comp]

theorem map_reduce {U} (u : U ≤ A.full) :
    (v.reduce h A).map U = (v.tape h).full * U := by
  calc
    _ = (v.tapeProj h * A.id).map ((1 : W.C.Ob).full * U) := by
      rw [reduce, full_one, one_mul]
    _ = _ := by
      focus (rewrite [map_mul_id _ u, map_full (by simp), (v.epi_tapeProj h).im, tgt_tapeProj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem im_redArr (t : f.tgt = B) :
    (v.redArr h f).im = (v.reduce h B).map f.im := by
  focus (rewrite [map_reduce, redArr, im_mul, im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Killed
variable {v h}

theorem redArr_eq (a : v.Killed h A) (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) :
    v.redArr h f = f := by
  apply v.redArr_eq_of_reduce h hf (hf.src.trans a.red_eq.symm)
  focus (rewrite [a.reduce_eq, b.reduce_eq, comp_id, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem redArr_reduce (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.redArr h f) (v.reduce h A)) = f := by
  rw [v.redArr_reduce h hf, b.reduce_eq, id_comp hf.tgt]

theorem tape_mul (a : v.Killed h A) {U} (u : U ≤ A.full) :
    (v.tape h).full * U = U := by
  rw [← v.map_reduce _ u, a.reduce_eq, map_id, inf_of_le_left u]

end Killed

 

theorem red_mul (A B : W.C.Ob) :
    v.red h (A * B) = v.red h A * B :=
  (mul_assoc ..).symm

theorem redArr_mul (f g : W.C.Arr) :
    v.redArr h (f * g) = v.redArr h f * g :=
  (mul_assoc ..).symm

theorem reduce_mul (A B : W.C.Ob) :
    v.reduce h (A * B) = v.reduce h A * B.id := by
  rw [reduce, id_mul, ← mul_assoc]
  rfl

theorem red_eq_right (A) :
    v.red h A = A * v.tape h :=
  (v.central_tape h).mul_comm _

theorem redArr_eq_right (f) :
    v.redArr h f = f * (v.tape h).id :=
  (v.central_tape h).id_comm _

theorem reduce_eq_right (A) :
    v.reduce h A = A.id * v.tapeProj h :=
  (v.tapeProj_on h).mul_comm central_one (v.central_tape h) _

theorem mul_red (A B : W.C.Ob) :
    v.red h (A * B) = A * v.red h B := by
  rw [red_eq_right, red_eq_right, mul_assoc]

theorem mul_redArr (f g : W.C.Arr) :
    v.redArr h (f * g) = f * v.redArr h g := by
  rw [redArr_eq_right, redArr_eq_right, mul_assoc]

theorem mul_reduce (A B : W.C.Ob) :
    v.reduce h (A * B) = A.id * v.reduce h B := by
  rw [reduce_eq_right, reduce_eq_right, id_mul, mul_assoc]

theorem swap_red_left (A B) :
    (v.red h A).swap B = v.redArr h (A.swap B) :=
  (v.central_tape h).swap_mul_left ..

theorem swap_red_right (A B : W.C.Ob) :
    A.swap (v.red h B) = v.redArr h (A.swap B) :=
  (v.central_tape h).swap_mul_right ..

 

theorem red_shift (w : W.Place) (t) (A) :
    v.red h (w.shift t A) = w.shift t (v.red h A) :=
  v.mul_red h _ _

theorem redArr_shiftArr (w : W.Place) (t) (f) :
    v.redArr h (w.shiftArr t f) = w.shiftArr t (v.redArr h f) :=
  v.mul_redArr h _ _

theorem reduce_shift (w : W.Place) (t) (A) :
    v.reduce h (w.shift t A) = w.shiftArr t (v.reduce h A) :=
  v.mul_reduce h _ _

theorem redArr_step (w : W.Place) (s t) (A) :
    v.redArr h (w.step s t A) = w.step s t (v.red h A) := by
  rw [step, mul_redArr, redArr_id, step]

theorem redArr_incoming (w : W.Place) (t) (A) :
    v.redArr h (w.incoming t A) = w.incoming t (v.red h A) := by
  rw [incoming_eq, redArr_step, incoming_eq]

theorem redArr_outgoing (w : W.Place) (t) (A) :
    v.redArr h (w.outgoing t A) = w.outgoing t (v.red h A) := by
  rw [outgoing_eq, redArr_step, outgoing_eq]

 

theorem red_comm (w : W.Place) (k) (A) :
    v.red h (w.red k A) = w.red k (v.red h A) :=
  v.mul_red h _ _

theorem redArr_comm (w : W.Place) (k) (f) :
    v.redArr h (w.redArr k f) = w.redArr k (v.redArr h f) :=
  v.mul_redArr h _ _

theorem redArr_on_reduce (w : W.Place) (k) (A) :
    v.redArr h (w.reduce k A) = w.reduce k (v.red h A) := by
  rw [reduce, mul_redArr, redArr_id, reduce]

theorem reduce_comm (w : W.Place) (k) (A) :
    (Arr.comp (v.reduce h (w.red k A)) (w.reduce k A)) = (Arr.comp (w.reduce k (v.red h A)) (v.reduce h A)) := by
  rw [← redArr_on_reduce, w.redArr_reduce k (v.reduce_on h A)]

 

theorem red_red_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.red k (v.red h A) = v.red h A :=
  ((v.killed_red p A).of_le le).red_eq

theorem red_red_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (A) :
    v.red k (v.red h A) = v.red k A := by
  rw [red_comm, v.red_red_of_ge p le]

theorem red_red {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A) :
    v.red h (v.red k A) = v.red (min h k) A := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.red_red_of_le p r]
  · rw [min_eq_right r, v.red_red_of_ge q r]

theorem redArr_redArr_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr h f :=
  ((v.killed_red p f.src).of_le le).redArr_eq
    ((v.killed_red p f.tgt).of_le le) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem redArr_redArr_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (f) :
    v.redArr k (v.redArr h f) = v.redArr k f := by
  rw [redArr_comm, v.redArr_redArr_of_ge p le]

theorem redArr_redArr {h k} (p : 0 ≤ h) (q : 0 ≤ k) (f) :
    v.redArr h (v.redArr k f) = v.redArr (min h k) f := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.redArr_redArr_of_le p r]
  · rw [min_eq_right r, v.redArr_redArr_of_ge q r]

theorem reduce_red_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.reduce k (v.red h A) = (v.red h A).id :=
  ((v.killed_red p A).of_le le).reduce_eq

theorem reduce_reduce_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Arr.comp (v.reduce k (v.red h A)) (v.reduce h A)) = v.reduce h A := by
  focus (rewrite [v.reduce_red_of_ge p le, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem reduce_reduce_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (A) :
    (Arr.comp (v.reduce k (v.red h A)) (v.reduce h A)) = v.reduce k A := by
  rw [reduce_comm, v.reduce_reduce_of_ge p le]

theorem reduce_reduce {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A) :
    (Arr.comp (v.reduce h (v.red k A)) (v.reduce k A)) = v.reduce (min h k) A := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.reduce_reduce_of_le p r]
  · rw [min_eq_right r, v.reduce_reduce_of_ge q r]

@[simp] theorem red_red_self (A) : v.red h (v.red h A) = v.red h A := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.red_of_neg n]
  · exact v.red_red_of_le p le_rfl A

@[simp] theorem redArr_redArr_self (f) : v.redArr h (v.redArr h f) = v.redArr h f := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.redArr_of_neg n]
  · exact v.redArr_redArr_of_le p le_rfl f

@[simp] theorem reduce_red_self (A) :
    v.reduce h (v.red h A) = (v.red h A).id := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.reduce_of_neg n]
  · exact v.reduce_red_of_ge p le_rfl A

 

theorem red_mul_red (A B) :
    v.red h A * v.red h B = v.red h (A * B) := by
  rw [← red_mul, ← mul_red, red_red_self]

theorem redArr_mul_redArr (f g) :
    v.redArr h f * v.redArr h g = v.redArr h (f * g) := by
  rw [← redArr_mul, ← mul_redArr, redArr_redArr_self]

theorem reduce_mul_reduce (A B) :
    v.reduce h A * v.reduce h B = v.reduce h (A * B) := by
  rw [mul_eq_comp, tgt_reduce, src_reduce, ← reduce_mul,
      ← mul_reduce, ← mul_red, reduce_red_self, id_comp (tgt_reduce ..)]

theorem redArr_swap (A B : W.C.Ob) :
    v.redArr h (A.swap B) = (v.red h A).swap (v.red h B) := by
  rw [swap_red_left, swap_red_right, redArr_redArr_self]

theorem red_mul_red_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.red h A * v.red k B = v.red (min h k) (A * B) := by
  rw [← red_mul, ← mul_red, v.red_red p q]

theorem redArr_mul_redArr_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (f g) :
    v.redArr h f * v.redArr k g = v.redArr (min h k) (f * g) := by
  rw [← redArr_mul, ← mul_redArr, v.redArr_redArr p q]

theorem reduce_mul_reduce_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.reduce h A * v.reduce k B = v.reduce (min h k) (A * B) := by
  rw [mul_eq_comp, tgt_reduce, src_reduce, ← reduce_mul,
      ← mul_reduce, ← mul_red, v.reduce_reduce p q]

namespace Killed
variable {v h}

theorem red_mul_eq (a : v.Killed h A) (B) : v.red h B * A = B * A := by
  rw [← red_mul, mul_red, a.red_eq]

theorem mul_red_eq (a : v.Killed h A) (B) : A * v.red h B = A * B := by
  rw [← mul_red, red_mul, a.red_eq]

theorem redArr_mul_eq (a : v.Killed h A) (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) (g) :
    v.redArr h g * f = g * f := by
  rw [← redArr_mul, mul_redArr, a.redArr_eq b hf]

theorem mul_redArr_eq (a : v.Killed h A) (b : v.Killed h B) (hf : (Arr.On (f) (A) (B))) (g) :
    f * v.redArr h g = f * g := by
  rw [← mul_redArr, redArr_mul, a.redArr_eq b hf]

theorem reduce_mul_id (a : v.Killed h A) (B) :
    v.reduce h B * A.id = (B * A).id := by
  rw [← reduce_mul, (a.mul_left _).reduce_eq]

theorem id_mul_reduce (a : v.Killed h A) (B) :
    A.id * v.reduce h B = (A * B).id := by
  rw [← mul_reduce, (a.mul_right _).reduce_eq]

theorem reduce_mul_eq (a : v.Killed h A) (t : f.tgt = A) (B) :
    v.reduce h B * f = B.id * f := by
  focus (rewrite [mul_eq_comp, t, a.reduce_mul_id, src_reduce, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_reduce_eq (a : v.Killed h A) (t : f.tgt = A) (B) :
    f * v.reduce h B = f * B.id := by
  focus (rewrite [mul_eq_comp', t, a.id_mul_reduce, src_reduce, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Killed

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X Y : W.G.Cut} {U : W.C.Cut} {f : W.C.Arr}
  {h k : ℝ} {v : W.Place}

 

namespace Place.Dom

theorem inf (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊓ Y) :=
  ⟨⟨a.bundle, inf_le_left.trans a.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).inf (b.ok.resolve_left e))⟩

theorem sup (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊔ Y) :=
  ⟨⟨a.bundle, sup_le a.le b.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).sup (b.ok.resolve_left e))⟩

theorem mul (a : v.Dom A X) (b : v.Dom B Y) : v.Dom (A * B) (X * Y) :=
  ⟨a.toHost.mul b.toHost, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).mul (b.ok.resolve_left e))⟩

theorem map (a : v.Dom A X) (b : W.Bundle B) (hf : (Arr.On (f) (A) (B))) :
    v.Dom B ((W.η.arr f).map X) :=
  ⟨⟨b, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))⟩, a.ok.imp_right (fun h => h.map b hf)⟩

theorem comap (b : v.Dom B Y) (a : W.Bundle A) (hf : (Arr.On (f) (A) (B))) :
    v.Dom A ((W.η.arr f).comap Y) :=
  ⟨⟨a, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))⟩, b.ok.imp_right (fun h => h.comap a hf)⟩

end Place.Dom

theorem Bundle.dom_full (a : W.Bundle A) (v : W.Place) : v.Dom A (W.η.ob A).full :=
  a.reg_full.dom v

theorem Bundle.dom_bot (a : W.Bundle A) (v : W.Place) : v.Dom A ⊥ :=
  a.reg_bot.dom v

 

namespace Reg
variable (a : W.Reg A X)
include a

theorem spec_eq (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.tape h).full * W.sat A X :=
  v.spec_reg p a

theorem spec_eq_reduce (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.map_reduce h a.sat_le, a.spec_eq v p]

theorem shortExact_red (v : W.Place) (h : ℝ) :
    ShortExact (v.redArr h (W.inc A X)) (v.redArr h (W.proj A X)) :=
  v.shortExact_redArr h (W.shortExact ..) (by rw [tgt_proj]; exact a.bundle_post)

theorem mono_red_inc (v : W.Place) (h : ℝ) : (v.redArr h (W.inc A X)).Mono :=
  (a.shortExact_red v h).mono

theorem im_red_inc (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.inc A X)).im = v.spec h A X := by
  rw [v.im_redArr h (W.tgt_inc ..), a.im_inc, a.spec_eq_reduce v p]

theorem ker_red_proj (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.proj A X)).ker = v.spec h A X :=
  (a.shortExact_red v h).eq.symm.trans (a.im_red_inc v p)

theorem spec_mul_killed (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    v.spec h A X * U = W.sat A X * U := by
  rw [a.spec_eq v p, (v.central_tape h).full_comm, mul_assoc, b.tape_mul u]

theorem killed_mul_spec (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    U * v.spec h A X = U * W.sat A X := by
  rw [a.spec_eq v p, ← mul_assoc, ← (v.central_tape h).full_comm, b.tape_mul u]

end Reg

namespace Place

theorem spec_full (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  rw [a.reg_full.spec_eq v p, sat_full, red, full_mul]

theorem spec_bot (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  rw [a.reg_bot.spec_eq v p, a.sat_bot]
  simp

 

namespace Dom

theorem spec_le (a : v.Dom A X) (p : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases a.ok with e | r
  · exact e.spec_le p a.toHost
  · rw [← r.im_red_inc v p]
    (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem _s_spec_le (a : v.Dom A X) (p : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := a.spec_le p

theorem charge_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases a.ok with e | r
  · exact e.charge_spec p a.toHost
  · focus (rewrite [← r.im_red_inc v p,
      W.d_im (A := v.red h (W.pre A X)), v.d_red p r.bundle_pre, r.r_pre]; all_goals (try (first | exact r.mono_red_inc v h | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_spec (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : (Arr.On (f) (A) (B))) (le : (W.η.arr f).map X ≤ Y) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.map_spec p a.toHost b.toHost hf le
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [r.spec_eq_reduce v p, s.spec_eq_reduce v p, v.map_redArr_reduce h hf]
  exact (v.reduce h B).map_mono (r.map_sat_le s hf le)

theorem mono (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : X ≤ Y) :
    v.spec h A X ≤ v.spec h A Y := by
  have i : (W.η.arr A.id).map X ≤ Y := by
    rw [W.η.arr_idT, map_id, inf_of_le_left a.le]
    exact le
  have j := a.map_spec p b (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) i
  rwa [redArr_id, map_id, inf_of_le_left (a.spec_le p)] at j

theorem down_spec (a : v.Dom A X) (p : 0 ≤ k) (le : k ≤ h) :
    (v.down h k A).map (v.spec h A X) = v.spec k A X := by
  rcases a.ok with e | r
  · exact e.down_spec p le a.toHost
  · rw [down, r.spec_eq_reduce v (p.trans le), r.spec_eq_reduce v p, ← map_comp,
      v.reduce_reduce_of_le p le]

theorem spec_mul (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A * B) (X * Y) = v.spec h A X * v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.spec_mul p a.toHost b.toHost
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  focus (rewrite [(r.mul s).spec_eq_reduce v p, r.spec_eq_reduce v p, s.spec_eq_reduce v p, r.sat_mul s,
    ← reduce_mul_reduce, map_mul_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem exchange (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.spec h A X * (v.red h B).full ⊓ (v.red h A).full * U = v.spec h A X * U := by
  rcases a.ok with e | r
  · exact e.exchange p a.toHost b u
  · have t := v.killed_red p B
    rw [r.spec_mul_killed p t le_rfl, r.spec_mul_killed p t u, v.red_eq_right h A,
      full_mul, mul_assoc, t.tape_mul u]
    exact r.saturated.exchange u

theorem charge_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (v.spec h A X * U) = len X * W.charge U := by
  rcases a.ok with e | r
  · exact e.charge_mul p a.toHost b u
  · rw [r.spec_mul_killed p (v.killed_red p B) u, r.saturated.charge_mul a.bundle u,
      r.eta_sat, (v.tor_red p B).cut u, Cut.len_bot, mul_zero, add_zero]

theorem exchange' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    U * (v.red h A).full ⊓ (v.red h B).full * v.spec h A X = U * v.spec h A X := by
  have t := congrArg ((v.red h A).swap (v.red h B)).map (a.exchange p b u)
  focus (rewrite [(mono_swap ..).map_inf, map_swap_mul, map_swap_mul, map_swap_mul] at t; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rwa [inf_comm]

theorem charge_mul' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (U * v.spec h A X) = W.charge U * len X := by
  rw [W.charge_mul_comm u (a.spec_le p), a.charge_mul p b u, mul_comm]

 

theorem spec_mul_red_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) = v.spec h A X * (v.red h B).full := by
  rw [a.spec_mul p (b.dom_full v), v.spec_full p b]

theorem spec_red_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) = (v.red h B).full * v.spec h A X := by
  rw [(b.dom_full v).spec_mul p a, v.spec_full p b]

theorem spec_mul_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) = v.spec h A X * B.full := by
  rw [a.spec_mul_red_full p b, red, full_mul, ← mul_assoc,
    ← (v.central_tape h).full_comm, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem spec_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) = B.full * v.spec h A X := by
  rw [a.spec_red_full_mul p b, red, full_mul, (v.central_tape h).full_comm,
    mul_assoc, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem shift (a : v.Dom A X) (w : W.Place) (t : ℝ) :
    v.Dom (w.shift t A) X := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    ((w.bundle_line t).dom_full v).mul a

theorem spec_shift (a : v.Dom A X) (p : 0 ≤ h) (w : W.Place) (t : ℝ) :
    v.spec h (w.shift t A) X = w.shiftCut t (v.spec h A X) := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    a.spec_full_mul p (w.bundle_line t)

 

theorem spec_inf_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A (X ⊓ Y) ≤ v.spec h A X ⊓ v.spec h A Y :=
  le_inf ((a.inf b).mono p a inf_le_left) ((a.inf b).mono p b inf_le_right)

theorem le_spec_sup (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A X ⊔ v.spec h A Y ≤ v.spec h A (X ⊔ Y) :=
  sup_le (a.mono p (a.sup b) le_sup_left) (b.mono p (a.sup b) le_sup_right)

theorem gap_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) ≤ v.weight * h * gap X Y := by
  rw [Charge.gap, gap, mul_sub, ← a.charge_spec p, ← (a.inf b).charge_spec p]
  exact sub_le_sub_left
    ((v.tor_red p A).strict.mono_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (a.spec_inf_le p b)) _

theorem d1_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.d1 (v.spec h A X) (v.spec h A Y) ≤ v.weight * h * d1 X Y := by
  rw [Charge.d1, d1, mul_add]
  exact add_le_add (a.gap_spec_le p b) (b.gap_spec_le p a)

theorem map_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (hf : (Arr.On (f) (A) (B))) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B ((W.η.arr f).map X) :=
  a.map_spec p (a.map b hf) hf le_rfl

theorem spec_comap_le (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A) (hf : (Arr.On (f) (A) (B))) :
    v.spec h A ((W.η.arr f).comap Y) ≤ (v.redArr h f).comap (v.spec h B Y) := by
  have c := b.comap a hf
  focus (rewrite [← map_le_iff_le_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact c.map_spec p b hf (by rw [map_comap]; exact inf_le_right)

theorem map_spec_eq (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : (Arr.On (f) (A) (B))) (m : (v.redArr h f).Mono)
    (le : (W.η.arr f).map X ≤ Y) (l : len Y ≤ len X) :
    (v.redArr h f).map (v.spec h A X) = v.spec h B Y := by
  have hle := a.map_spec p b hf le
  by_contra n
  have t := (v.tor_red p B).strict.mono_lt (b.spec_le p) (hle.lt_of_ne n)
  focus (rewrite [W.charge.map_mono_arr m, a.charge_spec p, b.charge_spec p] at t; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact t.not_ge (mul_le_mul_of_nonneg_left l (mul_nonneg v.pos.le p))

theorem gap_spec_of_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : Y ≤ X) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) = v.weight * h * gap X Y := by
  rw [Charge.gap, gap, inf_of_le_right le, inf_of_le_right (b.mono p a le),
    a.charge_spec p, b.charge_spec p, mul_sub]

theorem gap_full_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge.gap (v.red h A).full (v.spec h A X) =
      v.weight * h * gap (W.η.ob A).full X := by
  rw [← v.spec_full p a.bundle]
  exact (a.bundle.dom_full v).gap_spec_of_le p a a.le

theorem spec_map_of_mono (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (hf : (Arr.On (f) (A) (B))) (m : (v.redArr h f).Mono) :
    v.spec h B ((W.η.arr f).map X) = (v.redArr h f).map (v.spec h A X) :=
  (a.map_spec_eq p (a.map b hf) hf m le_rfl (len_map_le ..)).symm

theorem spec_comap_of_epi (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hf : (Arr.On (f) (A) (B))) (e : (v.redArr h f).Epi) :
    v.spec h A ((W.η.arr f).comap Y) = (v.redArr h f).comap (v.spec h B Y) := by
  have le := b.spec_comap_le p a hf
  have c := b.comap a hf
  have gaple : W.charge.gap (v.red h A).full (v.spec h A ((W.η.arr f).comap Y)) ≤
      W.charge.gap (v.red h A).full ((v.redArr h f).comap (v.spec h B Y)) := by
    focus (rewrite [← W.charge.gap_map, map_full, e.im, (v.redArr_on h hf).tgt,
      c.gap_full_spec p, b.gap_full_spec p, ← Arr.gap_map]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact mul_le_mul_of_nonneg_left (gap_mono_left (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) _) (mul_nonneg v.pos.le p)
  focus (rewrite [Charge.gap, Charge.gap, inf_of_le_right, inf_of_le_right, sub_le_sub_iff_left] at gaple; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  by_contra n
  exact ((v.tor_red p A).strict.mono_lt (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (le.lt_of_ne n)).not_ge gaple

end Dom
end Place
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place)
variable (h k : ℝ) {A B : W.C.Ob} {f : W.C.Arr}

 

@[simp] theorem src_down (A) : (v.down h k A).src = v.red h A := v.src_reduce ..

theorem epi_down (A) : (v.down h k A).Epi := v.epi_reduce ..

theorem down_mul (A B : W.C.Ob) :
    v.down h k (A * B) = v.down h k A * B.id := by
  rw [down, red_mul, reduce_mul, down]

theorem mul_down (A B : W.C.Ob) :
    v.down h k (A * B) = A.id * v.down h k B := by
  rw [down, mul_red, mul_reduce, down]

@[simp] theorem down_self (A) :
    v.down h h A = (v.red h A).id := v.reduce_red_self ..

theorem ker_down (A) :
    (v.down h k A).ker = v.power k (v.red h A) := v.ker_reduce ..

variable {h k}

theorem tgt_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    (v.down k h A).tgt = v.red h A := by
  rw [down, tgt_reduce, v.red_red_of_le p le]

theorem down_on (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Arr.On (v.down k h A) (v.red k A) (v.red h A)) :=
  ⟨v.src_down .., v.tgt_down p le _⟩

theorem down_reduce (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Arr.comp (v.down k h A) (v.reduce k A)) = v.reduce h A :=
  v.reduce_reduce_of_le p le A

theorem down_down (p : 0 ≤ h) (le : h ≤ k) {l} (le' : k ≤ l) (A) :
    (Arr.comp (v.down k h A) (v.down l k A)) = v.down l h A := by
  apply (v.epi_reduce l A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [comp_assoc, v.down_reduce (p.trans le) le', v.down_reduce p le,
    v.down_reduce p (le.trans le')]

theorem down_redArr (p : 0 ≤ h) (le : h ≤ k) (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.down k h B) (v.redArr k f)) = (Arr.comp (v.redArr h f) (v.down k h A)) := by
  rw [down, ← v.redArr_reduce h (v.redArr_on k hf),
      v.redArr_redArr_of_le p le, down]

 
theorem down_nat (h) (hf : (Arr.On (f) (v.red k A) (v.red k B))) :
    (Arr.comp (v.down k h B) (f)) = (Arr.comp (v.redArr h f) (v.down k h A)) :=
  (v.redArr_reduce h hf).symm

 

variable (h k)

private theorem up_ker (A) :
    (v.shiftArr (h-k) (v.reduce h A)).ker ≤
      ((Arr.comp (v.reduce k A) (v.incoming (k-h) A))).ker := by
  rw [← v.shiftCut_ker, ker_reduce]
  rcases lt_or_ge h 0 with n|p
  · rw [v.power_of_neg n, shiftCut_bot]
    exact bot_le
  have d : -(k-h) = h-k := neg_sub ..
  focus (rewrite [ker_comp, ker_reduce, ← map_le_iff_le_comap, ← d,
      v.map_incoming_shift _ (v.power_le ..)]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [src_incoming, d, ← shiftCut_full]; exact v.shiftCut_mono (h - k) (v.power_le h A)) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rcases lt_or_ge k h with n|le
  · rw [v.power_of_neg (sub_neg.mpr n), Cut.bot_mul_cut]
    exact bot_le
  rw [← v.power_add (sub_nonneg.mpr le) p, sub_add_cancel]

omit [W.Strict] in
theorem epi_shiftArr_of_epi {f : W.C.Arr} (e : f.Epi) :
    (v.shiftArr h f).Epi := (v.epi_shiftArr h).mpr e

private theorem up_rule (A) :
    ((Arr.On (v.up h k A) (v.shift (h-k) (v.red h A)) (v.red k A))) ∧
      (Arr.comp (v.up h k A) (v.shiftArr (h-k) (v.reduce h A))) =
        (Arr.comp (v.reduce k A) (v.incoming (k-h) A)) := by
  have d : -(k-h) = h-k := neg_sub ..
  unfold up
  exact Classical.epsilon_spec (show ∃ f,
      ((Arr.On (f) (v.shift (h-k) (v.red h A)) (v.red k A))) ∧
      (Arr.comp (f) (v.shiftArr (h-k) (v.reduce h A))) =
        (Arr.comp (v.reduce k A) (v.incoming (k-h) A)) from
    ⟨_, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), outOf_comp ((v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (v.up_ker ..)⟩)

theorem up_on (A) :
    (Arr.On (v.up h k A) (v.shift (h-k) (v.red h A)) (v.red k A)) := (up_rule ..).1

@[simp] theorem src_up (A) :
    (v.up h k A).src = v.shift (h-k) (v.red h A) := (up_on ..).src

@[simp] theorem tgt_up (A) :
    (v.up h k A).tgt = v.red k A := (up_on ..).tgt

theorem up_reduce (A) :
    (Arr.comp (v.up h k A) (v.shiftArr (h-k) (v.reduce h A))) =
      (Arr.comp (v.reduce k A) (v.incoming (k-h) A)) := (up_rule ..).2

@[simp] theorem up_self (A) : v.up h h A = (v.red h A).id := by
  have z := v.up_reduce h h A
  focus (rewrite [sub_self, shiftArr_zero, incoming_zero, comp_id] at z; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have m : h - h = 0 := sub_self _
  apply (v.epi_reduce h A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [z, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem up_redArr (hf : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.up h k B) (v.shiftArr (h-k) (v.redArr h f))) =
      (Arr.comp (v.redArr k f) (v.up h k A)) := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A)).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [comp_assoc, ← shiftArr_comp, v.redArr_reduce _ hf,
    shiftArr_comp, ← comp_assoc, up_reduce, comp_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rw [← neg_sub k h, v.incoming_nat _ hf, ← comp_assoc,
    ← v.redArr_reduce _ hf, comp_assoc, neg_sub]
  rw [comp_assoc (v.redArr _ _) (v.up ..), up_reduce]

theorem up_mul (A B : W.C.Ob) :
    v.up h k (A * B) = v.up h k A * B.id := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h (A * B))).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ?_
  · focus (rewrite [up_reduce, reduce_mul, incoming_mul,
      reduce_mul, shiftArr_mul, ← comp_mul_comp, ← comp_mul_comp, up_reduce]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · rw [tgt_shiftArr, tgt_reduce, red_mul, shift_mul]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem mul_up (A B : W.C.Ob) :
    v.up h k (A * B) = A.id * v.up h k B := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h (A * B))).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ?_
  · focus (rewrite [up_reduce, mul_reduce, mul_incoming,
      mul_reduce, mul_shiftArr, ← comp_mul_comp, ← comp_mul_comp, up_reduce]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · rw [tgt_shiftArr, tgt_reduce, mul_red, mul_shift]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem down_shift (k h) (w : W.Place) (t) (A) :
    v.down k h (w.shift t A) = w.shiftArr t (v.down k h A) :=
  v.mul_down ..

theorem up_shift (w : W.Place) (t) (A) :
    v.up h k (w.shift t A) = w.shiftArr t (v.up h k A) :=
  v.mul_up ..

variable {h k}

theorem up_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Arr.comp (v.up h k A) (v.shiftArr (h-k) (v.down k h A))) =
      v.incoming (k-h) (v.red k A) := by
  have d : -(k-h) = h-k := neg_sub ..
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce k A)).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [comp_assoc, ← shiftArr_comp, v.down_reduce p le, up_reduce,
    ← v.incoming_nat (k-h) (v.reduce_on k A), d]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem im_up (p : 0 ≤ h) (le : h ≤ k) (A) :
    (v.up h k A).im = v.power (k-h) (v.red k A) := by
  focus (rewrite [power, ← v.up_down p le,
    (v.epi_shiftArr_of_epi _ (v.epi_down ..)).im_comp (by simp [v.tgt_down p le])]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem exact_up_down (p : 0 ≤ h) (le : h ≤ k) (A) :
    Exact (v.up h k A) (v.down k (k-h) A) :=
  ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), (v.im_up p le A).trans (v.ker_down ..).symm⟩

 
theorem up_nat (p : 0 ≤ h) (le : h ≤ k)
    (hf : (Arr.On (f) (v.red k A) (v.red k B))) :
    (Arr.comp (v.up h k B) (v.shiftArr (h-k) (v.redArr h f))) =
      (Arr.comp (f) (v.up h k A)) := by
  apply (v.epi_shiftArr_of_epi (h-k) (v.epi_down k h A)).cancel
  · rw [tgt_shiftArr, v.tgt_down p le, src_comp, src_shiftArr, src_redArr,
        hf.src, v.red_red_of_le p le]
  · simp [v.tgt_down p le]
  · have m : (v.down k h A).tgt = (v.redArr h f).src := by
      rw [v.tgt_down p le, src_redArr, hf.src, v.red_red_of_le p le]
    focus (rewrite [comp_assoc, ← v.shiftArr_comp _ m, ← v.down_nat h hf,
      shiftArr_comp, ← comp_assoc, v.up_down p le,
      comp_assoc, v.up_down p le,
      ← v.incoming_nat _ hf, neg_sub]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mono_up (p : 0 ≤ h) (le : h ≤ k) (a : W.Bundle A) :
    (v.up h k A).Mono := by
  have ti := v.tor_red p A
  have t : W.Tor (v.up h k A).src := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  by_contra n
  have pos := W.charge_pos (ker_le_full _) (t.cut (ker_le_full _)) n
  have e := W.d_epi_eq (v.down_on (sub_nonneg.mpr le) (sub_le_self _ p) A) (v.epi_down ..)
  rw [← (v.exact_up_down p le A).eq, W.charge.im,
    v.d_red (p.trans le) a, v.d_red (sub_nonneg.mpr le) a] at e
  have f := W.charge.arr_add_ker (v.up h k A)
  rw [src_up, W.charge_obj, ti.d_shift, v.d_red p a] at f
  linarith only [e, f, pos]

theorem shortExact_up_down (p : 0 ≤ h) (le : h ≤ k) (a : W.Bundle A) :
    ShortExact (v.up h k A) (v.down k (k-h) A) :=
  ⟨v.exact_up_down p le A, v.mono_up p le a, v.epi_down ..⟩

theorem up_up (le : h ≤ k) {l} (le' : k ≤ l) (A) :
    (Arr.comp (v.up k l A) (v.shiftArr (k-l) (v.up h k A))) =
      v.up h l A := by
  have e : h-l = (k-l) + (h-k) := by ring
  apply (v.epi_shiftArr_of_epi (h-l) (v.epi_reduce h A)).cancel
  · rw [src_comp, src_shiftArr, src_up, tgt_shiftArr, tgt_reduce, e, shift_add]
  · (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  · rw [v.up_reduce h l]
    rw [comp_assoc, e, shiftArr_add]
    focus (rewrite [← shiftArr_comp, up_reduce]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    focus (rewrite [shiftArr_comp, ← comp_assoc, up_reduce, comp_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    rw [← neg_sub l k, ← v.incoming_add (sub_nonneg.mpr le') (sub_nonneg.mpr le),
        sub_add_sub_cancel]

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob

variable {W : Coh} (v : W.Place)

 
def Place.Live (A : W.C.Ob) : Prop :=
  ∀ ⦃h⦄, 0 < h → v.red h A = 0 → A = 0

variable [W.Strict] {A B : W.C.Ob}

theorem Bundle.live (a : W.Bundle A) : v.Live A :=
  fun _ p e => by_contra fun n => v.red_ne_zero p a n e

namespace Place

 
theorem red_eq_zero_of_red_eq_zero {h} (p : 0 < h) (e : v.red h A = 0)
    {k} (q : 0 ≤ k) : v.red k A = 0 := by
  have iff (t) : v.red t A = 0 ↔ v.power t A = A.full := by
    rw [red_eq_quot, quot_eq_zero (v.power_le ..)]
  have mul (n : ℕ) : v.power (n*h) A = A.full := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, power_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm,
          v.power_add p.le (mul_nonneg (Nat.cast_nonneg n) p.le),
          ih, power_one_mul, (iff h).mp e]
  obtain ⟨n, hn⟩ := exists_nat_gt (k/h)
  rw [iff]
  apply le_antisymm (v.power_le ..)
  exact le_trans (mul n).ge (v.power_anti q ((div_lt_iff₀ p).mp hn).le A)

variable {v} in
theorem Local.live (a : v.Local A) : v.Live A := by
  intro h p e
  obtain ⟨_, k⟩ := a
  exact k.red_eq.symm.trans (v.red_eq_zero_of_red_eq_zero p e k.nonneg)

variable {v} in
theorem Live.roof_red (a : v.Live A) {h} (p : h ≠ 0) :
    W.roof (v.red h A) = (Arr.comp (v.reduce h A) (W.roof A)) := by
  rcases p.lt_or_gt with n|p
  · focus (rewrite [v.red_of_neg n, v.reduce_of_neg n, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  by_cases z : A = 0
  · have k := v.killed_zero p.le
    focus (rewrite [z, k.red_eq, k.reduce_eq, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact v.roof_red h (v.red_not_bundle p.le (fun e => z (a p e)))

variable (h : ℝ)

private theorem reduce_plus_aux (A B : W.C.Ob) :
    (Arr.comp ((v.tape h).mulPlus A B) (v.reduce h ((HasPlus.plus (A) (B))))) =
      (HasPlus.plus (v.reduce h A) (v.reduce h B)) := by
  focus (rewrite [reduce, ← id_plus_id, mulPlus_nat_on (X := A) (Y := B)
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (v.tapeProj_on h),
    one_mulPlus, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem tape_mulPlus (a : v.Live A) (b : v.Live B) :
    (v.tape h).mulPlus A B = (v.tape h * ((HasPlus.plus (A) (B)))).id := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.tape_of_neg n, one_mulPlus, one_mul]
  change (v.tape h).mulPlus A B = (v.red h ((HasPlus.plus (A) (B)))).id
  have on : (Arr.On ((v.tape h).mulPlus A B) (v.red h ((HasPlus.plus (A) (B)))) ((HasPlus.plus (v.red h A) (v.red h B)))) :=
    mulPlus_on ..
  apply W.compare on (iso_mulPlus ..)
  · have t := (v.tor_red p A).plus (v.tor_red p B)
    rw [t.eta_arr_zero on.tgt, on.src, (v.tor_red p _).eta]
    symm
    rw [eq_zero_iff_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), im_id, full_zero]
  · intro nb
    have ne : h ≠ 0 := by rintro rfl; simp at nb
    focus (rewrite [v.roof_red h nb, ← comp_assoc, reduce_plus_aux,
      W.roof_plus A B, plus_comp_plus, W.roof_plus,
      ← a.roof_red ne, ← b.roof_red ne]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem red_plus (a : v.Live A) (b : v.Live B) :
    v.red h ((HasPlus.plus (A) (B))) = (HasPlus.plus (v.red h A) (v.red h B)) := by
  simpa only [red, tgt_id, tgt_mulPlus] using congrArg Arr.tgt (v.tape_mulPlus h a b).symm

private theorem tape_mulPlus_tgt (a : v.Live A) (b : v.Live B) :
    (v.tape h).mulPlus A B = ((HasPlus.plus (v.tape h * A) (v.tape h * B))).id :=
  (v.tape_mulPlus h a b).trans (congrArg Ob.id (v.red_plus h a b))

theorem reduce_plus (a : v.Live A) (b : v.Live B) :
    v.reduce h ((HasPlus.plus (A) (B))) = (HasPlus.plus (v.reduce h A) (v.reduce h B)) := by
  rw [← reduce_plus_aux, v.tape_mulPlus h a b]
  exact (id_comp (v.tgt_reduce h _)).symm

variable {v} in
theorem Live.plus (a : v.Live A) (b : v.Live B) : v.Live ((HasPlus.plus (A) (B))) := by
  have z (X Y : W.C.Ob) : (HasPlus.plus (X) (Y)) = 0 ↔ X = 0 ∧ Y = 0 := by
    focus (rewrite [← full_eq_bot, hp_ob_eq, ← box_full_full, ← box_bot_bot, box_inj,
      full_eq_bot, full_eq_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  intro k p e
  rw [v.red_plus k a b, z] at e
  exact (z ..).mpr ⟨a p e.1, b p e.2⟩

theorem redArr_fst (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.fst B) = (v.red h A).fst (v.red h B) := by
  have e := (fst_mulPlus (v.tape h) A B).symm
  rw [v.tape_mulPlus_tgt h a b, comp_id (by simp [hp_ob_eq])] at e
  exact e

theorem redArr_snd (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.snd B) = (v.red h A).snd (v.red h B) := by
  have e := (snd_mulPlus (v.tape h) A B).symm
  rw [v.tape_mulPlus_tgt h a b, comp_id (by simp [hp_ob_eq])] at e
  exact e

theorem redArr_inl (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.inl B) = (v.red h A).inl (v.red h B) := by
  have e := (mulPlus_inl (v.tape h) A B)
  rw [v.tape_mulPlus_tgt h a b, id_comp (by simp [hp_ob_eq]; simpa only [red, hp_ob_eq] using v.red_plus h a b)] at e
  exact e

theorem redArr_inr (a : v.Live A) (b : v.Live B) :
    v.redArr h (A.inr B) = (v.red h A).inr (v.red h B) := by
  have e := (mulPlus_inr (v.tape h) A B)
  rw [v.tape_mulPlus_tgt h a b, id_comp (by simp [hp_ob_eq]; simpa only [red, hp_ob_eq] using v.red_plus h a b)] at e
  exact e

variable {f g : W.C.Arr}

theorem redArr_pair (a : v.Live f.tgt) (b : v.Live g.tgt) (s : f.src = g.src) :
    v.redArr h (f.pair g) = (v.redArr h f).pair (v.redArr h g) := by
  have e := mulPlus_pair (f := f) (g := g) rfl rfl (tgt_id (v.tape h)) s
  rw [v.tape_mulPlus_tgt h a b, id_comp (by simp [hp_ob_eq]; simpa only [red, hp_ob_eq] using v.red_plus h a b)] at e
  exact e

theorem redArr_copair (a : v.Live f.src) (b : v.Live g.src) (t : f.tgt = g.tgt) :
    v.redArr h (f.copair g) = (v.redArr h f).copair (v.redArr h g) := by
  have e := mul_copair (f := f) (g := g) rfl rfl (src_id (v.tape h)) t
  rw [v.tape_mulPlus_tgt h a b, comp_id (by simp [hp_ob_eq])] at e
  exact e

theorem redArr_plus (a : v.Live f.src) (b : v.Live g.src)
    (c : v.Live f.tgt) (d : v.Live g.tgt) :
    v.redArr h ((HasPlus.plus (f) (g))) = (HasPlus.plus (v.redArr h f) (v.redArr h g)) := by
  have e := mulPlus_nat (v.tape h).id f g
  rw [tgt_id, src_id, v.tape_mulPlus_tgt h c d, v.tape_mulPlus_tgt h a b,
    id_comp (by simp [hp_ob_eq]; simpa only [red, hp_ob_eq] using v.red_plus h c d), comp_id (by simp [hp_ob_eq])] at e
  exact e

theorem map_reduce_graph (a : v.Live f.src) (b : v.Live f.tgt) :
    (v.reduce h ((HasPlus.plus (f.src) (f.tgt)))).map f.graph = (v.redArr h f).graph := by
  focus (rewrite [graph, ← v.im_redArr h, redArr_pair, redArr_id, graph, src_redArr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Strict --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U V : W.C.Cut} {f g : W.C.Arr}

instance : (v.shiftMap t).StrictAdd := (v.isLine t).strictAdd
instance : (v.shiftMap t).StrictTag := (v.isLine t).strictTag
instance : (v.shiftMap t).StrictSub := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictSub
instance : (v.shiftMap t).StrictQuot := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictQuot

theorem shift_plus (A B : W.C.Ob) :
    v.shift t ((HasPlus.plus (A) (B))) = (HasPlus.plus (v.shift t A) (v.shift t B)) :=
  (v.shiftMap t).ob_plusT A B

theorem shiftArr_plus (f g : W.C.Arr) :
    v.shiftArr t ((HasPlus.plus (f) (g))) = (HasPlus.plus (v.shiftArr t f) (v.shiftArr t g)) :=
  (v.shiftMap t).arr_plusT f g

theorem shiftArr_fst (A B : W.C.Ob) :
    v.shiftArr t (A.fst B) = (v.shift t A).fst (v.shift t B) :=
  (v.shiftMap t).arr_fstT A B

theorem shiftArr_snd (A B : W.C.Ob) :
    v.shiftArr t (A.snd B) = (v.shift t A).snd (v.shift t B) :=
  (v.shiftMap t).arr_sndT A B

theorem shiftArr_inl (A B : W.C.Ob) :
    v.shiftArr t (A.inl B) = (v.shift t A).inl (v.shift t B) :=
  (v.shiftMap t).arr_inlT A B

theorem shiftArr_inr (A B : W.C.Ob) :
    v.shiftArr t (A.inr B) = (v.shift t A).inr (v.shift t B) :=
  (v.shiftMap t).arr_inrT A B

theorem shiftArr_pair (s : f.src = g.src) :
    v.shiftArr t (f.pair g) = (v.shiftArr t f).pair (v.shiftArr t g) :=
  (v.shiftMap t).arr_pairT s

theorem shiftArr_copair (s : f.tgt = g.tgt) :
    v.shiftArr t (f.copair g) = (v.shiftArr t f).copair (v.shiftArr t g) :=
  (v.shiftMap t).arr_copairT s

theorem shift_sub (u : U ≤ A.full) :
    v.shift t (A.sub U) = (v.shift t A).sub (v.shiftCut t U) :=
  (v.shiftMap t).ob_subT u

theorem shiftArr_incl (u : U ≤ A.full) :
    v.shiftArr t (A.incl U) = (v.shift t A).incl (v.shiftCut t U) :=
  (v.shiftMap t).arr_inclT u

theorem shift_quot (u : U ≤ A.full) :
    v.shift t (A.quot U) = (v.shift t A).quot (v.shiftCut t U) :=
  (v.shiftMap t).ob_quotT u

theorem shiftArr_proj (u : U ≤ A.full) :
    v.shiftArr t (A.proj U) = (v.shift t A).proj (v.shiftCut t U) :=
  (v.shiftMap t).arr_projT u

theorem shiftCut_graph (f : W.C.Arr) :
    v.shiftCut t f.graph = (v.shiftArr t f).graph :=
  (v.shiftMap t).cut_graphT f

theorem shiftCut_box (u : U ≤ A.full) (w : V ≤ B.full) :
    v.shiftCut t (A.box B U V) =
      (v.shift t A).box (v.shift t B) (v.shiftCut t U) (v.shiftCut t V) :=
  (v.shiftMap t).cut_boxT u w

theorem shift_tag (A : W.C.Ob) (r) :
    v.shift t (A.tag r) = (v.shift t A).tag r :=
  (v.shiftMap t).ob_tagT A r

theorem shiftArr_enter (A : W.C.Ob) (r) :
    v.shiftArr t (A.enter r) = (v.shift t A).enter r :=
  (v.shiftMap t).arr_enterT A r

theorem redArr_enter (h) (A : W.C.Ob) (r) :
    v.redArr h (A.enter r) = (v.red h A).enter r := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.redArr_of_neg n, v.red_of_neg n]
  have on := v.redArr_on h (enter_on A r)
  have i := v.iso_redArr h (iso_enter A r)
  apply W.force_enter on i
  · have k : W.Tor ((v.red h A).tag r) :=
      (v.tor_red p A).of_epi (enter_on ..) (epi_enter ..)
    rw [← W.η.arr_enterT, k.eta_arr_zero (tgt_enter ..),
      (v.tor_red p _).eta_arr_zero on.tgt, on.src, src_enter]
  · intro n
    rw [v.roof_red h n, v.roof_red h ((W.bundle_iso on i).not.mp n),
      src_comp, src_comp]
    obtain ⟨s, eq⟩ := W.roof_tag A r
    refine ⟨s, ?_⟩
    rw [comp_assoc, eq, ← comp_assoc (v.redArr h _),
      v.redArr_reduce h (enter_on ..), comp_assoc]

theorem red_tag (h) (A : W.C.Ob) (r) :
    v.red h (A.tag r) = (v.red h A).tag r := by
  simpa using congrArg Arr.tgt (v.redArr_enter h A r)

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Window --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

 

variable {W : Coh} [W.Strict] (v : W.Place)
variable (l u : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

theorem win_eq_red (A) :
    v.win l u A = v.red (u-l) (v.shift u A) :=
  (v.red_shift ..).symm

theorem winArr_eq_redArr (f) :
    v.winArr l u f = v.redArr (u-l) (v.shiftArr u f) :=
  (v.redArr_shiftArr ..).symm

theorem winProj_eq_reduce (A) :
    v.winProj l u A = v.reduce (u-l) (v.shift u A) :=
  (v.reduce_shift ..).symm

@[simp] theorem src_winArr (f) :
    (v.winArr l u f).src = v.win l u f.src := by
  unfold winArr win
  (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem tgt_winArr (f) :
    (v.winArr l u f).tgt = v.win l u f.tgt := by
  unfold winArr win
  (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem winArr_on (s : (Arr.On (f) (A) (B))) :
    (Arr.On (v.winArr l u f) (v.win l u A) (v.win l u B)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem src_winProj (A) :
    (v.winProj l u A).src = v.shift u A := by
  unfold winProj; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem tgt_winProj (A) :
    (v.winProj l u A).tgt = v.win l u A := by
  unfold winProj win; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem winProj_on (A) :
    (Arr.On (v.winProj l u A) (v.shift u A) (v.win l u A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem epi_winProj (A) : (v.winProj l u A).Epi := by
  unfold winProj; exact (v.epi_shiftArr _).mpr (v.epi_reduce _ _)

theorem exact_winProj (A) : Exact (v.step l u A) (v.winProj l u A) := by
  rw [step_eq_incoming, winProj_eq_reduce]
  exact v.exact_reduce ..

theorem ker_winProj (A) :
    (v.winProj l u A).ker = (v.step l u A).im :=
  (v.exact_winProj l u A).eq.symm

theorem winProj_eq_proj (A) :
    v.winProj l u A = (v.shift u A).proj (v.step l u A).im := by
  rw [winProj_eq_reduce, reduce_eq_proj, power, step_eq_incoming]

theorem win_eq_quot (A) :
    v.win l u A = (v.shift u A).quot (v.step l u A).im := by
  rw [← tgt_winProj, winProj_eq_proj, Ob.tgt_proj]

@[simp] theorem win_self (A) : v.win l l A = 0 := by simp [win]

variable {l u}

theorem killed_win (p : l ≤ u) (A) : v.Killed (u-l) (v.win l u A) := by
  rw [win_eq_red]
  exact v.killed_red (sub_nonneg.mpr p) _

theorem tor_win (p : l ≤ u) (A) : W.Tor (v.win l u A) :=
  (v.killed_win p A).tor

theorem local_win (p : l ≤ u) (A) : v.Local (v.win l u A) :=
  (v.killed_win p A).isLocal

theorem d_win (p : l ≤ u) (a : W.Bundle A) :
    W.d (v.win l u A) = v.weight * (u-l) * W.r A := by
  focus (rewrite [win_eq_red, v.d_red (sub_nonneg.mpr p), r_shift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem shortExact_winProj (p : l ≤ u) (a : W.Bundle A) :
    ShortExact (v.step l u A) (v.winProj l u A) :=
  ⟨v.exact_winProj .., by rw [step_eq_incoming]; exact v.mono_incoming (sub_nonneg.mpr p) (by simp [a]), v.epi_winProj ..⟩

theorem winProj_eq_bandProj (p : l ≤ u) (a : W.Bundle A) :
    v.winProj l u A = W.bandProj (v.shift l A) (v.shift u A) := by
  rw [winProj_eq_proj, v.step_eq_incl p a, bandProj]

theorem win_eq_band (p : l ≤ u) (a : W.Bundle A) :
    v.win l u A = W.band (v.shift l A) (v.shift u A) := by
  rw [win_eq_quot, v.step_eq_incl p a, band]

variable (l u)

 

@[simp] theorem winArr_id (A : W.C.Ob) :
    v.winArr l u A.id = (v.win l u A).id := by
  rw [winArr, redArr_id, shiftArr_id, win]

theorem winArr_comp (e : f.tgt = g.src) :
    v.winArr l u ((Arr.comp (g) (f))) = (Arr.comp (v.winArr l u g) (v.winArr l u f)) := by
  unfold winArr
  focus (rewrite [redArr_comp, shiftArr_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem iso_winArr (i : f.Iso) : (v.winArr l u f).Iso := by
  rw [winArr, iso_shiftArr]; exact v.iso_redArr _ i

theorem epi_winArr (i : f.Epi) : (v.winArr l u f).Epi := by
  unfold winArr; exact (v.epi_shiftArr _).mpr (v.epi_redArr _ i)

theorem shortExact_winArr (h : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.winArr l u f) (v.winArr l u g) :=
  (v.shortExact_shiftArr u).mpr (v.shortExact_redArr _ h b)

theorem winArr_winProj (s : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.winArr l u f) (v.winProj l u A)) = (Arr.comp (v.winProj l u B) (v.shiftArr u f)) := by
  rw [winArr_eq_redArr, winProj_eq_reduce, winProj_eq_reduce]
  exact v.redArr_reduce _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem win_plus (a : v.Live A) (b : v.Live B) :
    v.win l u ((HasPlus.plus (A) (B))) = (HasPlus.plus (v.win l u A) (v.win l u B)) := by
  unfold win
  focus (rewrite [red_plus, shift_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem winProj_plus (a : v.Live A) (b : v.Live B) :
    v.winProj l u ((HasPlus.plus (A) (B))) = (HasPlus.plus (v.winProj l u A) (v.winProj l u B)) := by
  unfold winProj
  focus (rewrite [reduce_plus, shiftArr_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem winArr_plus (a : v.Live f.src) (b : v.Live g.src)
    (c : v.Live f.tgt) (d : v.Live g.tgt) :
    v.winArr l u ((HasPlus.plus (f) (g))) = (HasPlus.plus (v.winArr l u f) (v.winArr l u g)) := by
  unfold winArr
  focus (rewrite [redArr_plus, shiftArr_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem win_tag (A : W.C.Ob) (r) :
    v.win l u (A.tag r) = (v.win l u A).tag r := by
  unfold win
  rw [red_tag, shift_tag]

theorem winArr_enter (A : W.C.Ob) (r) :
    v.winArr l u (A.enter r) = (v.win l u A).enter r := by
  rw [winArr, redArr_enter, shiftArr_enter, win]

 

theorem win_mul (A B : W.C.Ob) :
    v.win l u (A * B) = v.win l u A * B := by
  rw [win, red_mul, shift_mul, win]

theorem mul_win (A B : W.C.Ob) :
    v.win l u (A * B) = A * v.win l u B := by
  rw [win, mul_red, mul_shift, win]

theorem winArr_mul (A B : W.C.Arr) :
    v.winArr l u (A * B) = v.winArr l u A * B := by
  rw [winArr, redArr_mul, shiftArr_mul, winArr]

theorem mul_winArr (A B : W.C.Arr) :
    v.winArr l u (A * B) = A * v.winArr l u B := by
  rw [winArr, mul_redArr, mul_shiftArr, winArr]

theorem winProj_mul (A B : W.C.Ob) :
    v.winProj l u (A * B) = v.winProj l u A * B.id := by
  rw [winProj, reduce_mul, shiftArr_mul, winProj]

theorem mul_winProj (A B : W.C.Ob) :
    v.winProj l u (A * B) = A.id * v.winProj l u B := by
  rw [winProj, mul_reduce, mul_shiftArr, winProj]

theorem win_shift (w : W.Place) (t) (A) :
    v.win l u (w.shift t A) = w.shift t (v.win l u A) :=
  v.mul_win ..

theorem shift_win (t) (A) :
    v.shift t (v.win l u A) = v.win (l+t) (u+t) A := by
  unfold win
  rw [← shift_add, add_sub_add_right_eq_sub, add_comm t]

theorem win_neg_zero (h) (A) :
    v.win (-h) 0 A = v.red h A := by
  simp [win]

variable {l u} in
theorem win_mul_win {l' u'} (e : u'-l' = u-l) (A B) :
    v.win l u A * v.win l' u' B = v.win (l+u') (u+u') (A * B) := by
  unfold win
  rw [add_sub_add_right_eq_sub, e, shift_mul_shift, red_mul_red]

theorem winArr_shiftArr (w : W.Place) (t) (A) :
    v.winArr l u (w.shiftArr t A) = w.shiftArr t (v.winArr l u A) :=
  v.mul_winArr ..

theorem shiftArr_winArr (t) (A) :
    v.shiftArr t (v.winArr l u A) = v.winArr (l+t) (u+t) A := by
  unfold winArr
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_comm t]

theorem winArr_neg_zero (h) (A) :
    v.winArr (-h) 0 A = v.redArr h A := by
  simp [winArr]

variable {l u} in
theorem winArr_mul_winArr {l' u'} (e : u'-l' = u-l) (A B) :
    v.winArr l u A * v.winArr l' u' B = v.winArr (l+u') (u+u') (A * B) := by
  unfold winArr
  rw [add_sub_add_right_eq_sub, e, shiftArr_mul_shiftArr, redArr_mul_redArr]

theorem winProj_shift (w : W.Place) (t) (A) :
    v.winProj l u (w.shift t A) = w.shiftArr t (v.winProj l u A) :=
  v.mul_winProj ..

theorem shiftArr_winProj (t) (A) :
    v.shiftArr t (v.winProj l u A) = v.winProj (l+t) (u+t) A := by
  unfold winProj
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_comm t]

theorem winProj_neg_zero (h) (A) :
    v.winProj (-h) 0 A = v.reduce h A := by
  simp [winProj]

variable {l u} in
theorem winProj_mul_winProj {l' u'} (e : u'-l' = u-l) (A B) :
    v.winProj l u A * v.winProj l' u' B = v.winProj (l+u') (u+u') (A * B) := by
  unfold winProj
  rw [add_sub_add_right_eq_sub, e, shiftArr_mul_shiftArr, reduce_mul_reduce]

 

section
variable (i j k : ℝ)

theorem winDown_eq_down (A) :
    v.winDown i j k A = v.down (k-i) (k-j) (v.shift k A) :=
  (v.down_shift ..).symm

theorem winDown_eq_reduce (A) :
    v.winDown i j k A = v.reduce (k-j) (v.win i k A) := by
  rw [winDown_eq_down, down, win_eq_red]

theorem winUp_eq_up (A) :
    v.winUp i j k A = v.up (j-i) (k-i) (v.shift k A) :=
  (v.up_shift ..).symm

@[simp] theorem src_winDown (A) :
    (v.winDown i j k A).src = v.win i k A := by
  rw [winDown_eq_reduce, src_reduce]

theorem epi_winDown (A) :
    (v.winDown i j k A).Epi := by rw [winDown_eq_reduce]; exact v.epi_reduce _ _

theorem ker_winDown (A) :
    (v.winDown i j k A).ker = v.power (k-j) (v.win i k A) := by
  rw [winDown_eq_reduce, ker_reduce]

@[simp] theorem tgt_winUp (A) :
    (v.winUp i j k A).tgt = v.win i k A := by
  rw [winUp_eq_up, tgt_up, win_eq_red]

@[simp] theorem src_winUp (A) :
    (v.winUp i j k A).src = v.win i j A := by
  rw [winUp, src_shiftArr, src_up, ← shift_add,
    show k + (j-i-(k-i)) = j by ring, win]

theorem winUp_on (A) :
    (Arr.On (v.winUp i j k A) (v.win i j A) (v.win i k A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem winUp_winProj (A) :
    (Arr.comp (v.winUp i j k A) (v.winProj i j A)) =
      (Arr.comp (v.winProj i k A) (v.step j k A)) := by
  have e := v.up_reduce (j-i) (k-i) (v.shift k A)
  rw [reduce_shift, ← shiftArr_add, show j-i-(k-i)+k = j by ring,
      show k-i-(j-i) = k-j by ring] at e
  rw [winUp_eq_up, winProj, e, winProj_eq_reduce, step_eq_incoming]

@[simp] theorem winUp_self (A) :
    v.winUp i k k A = (v.win i k A).id := by
  rw [winUp_eq_up, up_self, win_eq_red]

@[simp] theorem winDown_self (A) :
    v.winDown i i k A = (v.win i k A).id := by
  rw [winDown_eq_down, down_self, win_eq_red]

theorem winUp_mul (A B : W.C.Ob) :
    v.winUp i j k (A * B) = v.winUp i j k A * B.id := by
  rw [winUp, up_mul, shiftArr_mul, winUp]

theorem mul_winUp (A B : W.C.Ob) :
    v.winUp i j k (A * B) = A.id * v.winUp i j k B := by
  rw [winUp, mul_up, mul_shiftArr, winUp]

theorem winUp_shift (w : W.Place) (t) (A) :
    v.winUp i j k (w.shift t A) = w.shiftArr t (v.winUp i j k A) :=
  v.mul_winUp ..

theorem shiftArr_winUp (t) (A) :
    v.shiftArr t (v.winUp i j k A) = v.winUp (i+t) (j+t) (k+t) A := by
  unfold winUp
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_comm t k]

theorem winDown_mul (A B : W.C.Ob) :
    v.winDown i j k (A * B) = v.winDown i j k A * B.id := by
  rw [winDown, down_mul, shiftArr_mul, winDown]

theorem mul_winDown (A B : W.C.Ob) :
    v.winDown i j k (A * B) = A.id * v.winDown i j k B := by
  rw [winDown, mul_down, mul_shiftArr, winDown]

theorem winDown_shift (w : W.Place) (t) (A) :
    v.winDown i j k (w.shift t A) = w.shiftArr t (v.winDown i j k A) :=
  v.mul_winDown ..

theorem shiftArr_winDown (t) (A) :
    v.shiftArr t (v.winDown i j k A) = v.winDown (i+t) (j+t) (k+t) A := by
  unfold winDown
  rw [← shiftArr_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_comm t k]

theorem winUp_winArr (s : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.winUp i j k B) (v.winArr i j f)) =
      (Arr.comp (v.winArr i k f) (v.winUp i j k A)) := by
  apply (v.epi_winProj i j A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [comp_assoc, v.winArr_winProj _ _ s, ← comp_assoc,
    winUp_winProj, comp_assoc, v.step_nat _ _ s]
  rw [comp_assoc (v.winArr ..), winUp_winProj,
      ← comp_assoc (v.winArr ..), v.winArr_winProj _ _ s, comp_assoc]

variable {i j k}

theorem tgt_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winDown i j k A).tgt = v.win j k A := by
  rw [winDown_eq_down, win_eq_red]
  exact v.tgt_down (sub_nonneg.mpr q) (sub_le_sub_left p k) _

theorem winDown_on (p : i ≤ j) (q : j ≤ k) (A) :
    (Arr.On (v.winDown i j k A) (v.win i k A) (v.win j k A)) :=
  ⟨v.src_winDown .., v.tgt_winDown p q _⟩

theorem winDown_winProj (p : i ≤ j) (q : j ≤ k) (A) :
    (Arr.comp (v.winDown i j k A) (v.winProj i k A)) = v.winProj j k A := by
  rw [winDown_eq_down, winProj_eq_reduce, winProj_eq_reduce]
  exact v.down_reduce (sub_nonneg.mpr q) (sub_le_sub_left p k) _

theorem winDown_winArr (p : i ≤ j) (q : j ≤ k) (s : (Arr.On (f) (A) (B))) :
    (Arr.comp (v.winDown i j k B) (v.winArr i k f)) =
      (Arr.comp (v.winArr j k f) (v.winDown i j k A)) := by
  simp only [winDown_eq_down, winArr_eq_redArr]
  exact v.down_redArr (sub_nonneg.mpr q) (sub_le_sub_left p k) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem im_winUp (p : i ≤ j) (q : j ≤ k) (A) :
    (v.winUp i j k A).im = v.power (k-j) (v.win i k A) := by
  rw [winUp_eq_up, win_eq_red, v.im_up (sub_nonneg.mpr p) (sub_le_sub_right q i),
    show k-i-(j-i) = k-j by ring]

theorem exact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (A) :
    Exact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), (v.im_winUp p q A).trans (v.ker_winDown ..).symm⟩

theorem mono_winUp (p : i ≤ j) (q : j ≤ k) (a : W.Bundle A) :
    (v.winUp i j k A).Mono := by
  rw [winUp_eq_up]
  exact v.mono_up (sub_nonneg.mpr p) (sub_le_sub_right q i) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem shortExact_winUp_winDown (p : i ≤ j) (q : j ≤ k) (a : W.Bundle A) :
    ShortExact (v.winUp i j k A) (v.winDown i j k A) :=
  ⟨v.exact_winUp_winDown p q A, v.mono_winUp p q a, v.epi_winDown ..⟩

variable {l}

theorem winDown_winDown (p : i ≤ j) (q : j ≤ k) (r : k ≤ l) (A) :
    (Arr.comp (v.winDown j k l A) (v.winDown i j l A)) = v.winDown i k l A := by
  apply (v.epi_winProj i l A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [comp_assoc, v.winDown_winProj p (q.trans r), v.winDown_winProj q r,
    v.winDown_winProj (p.trans q) r]

theorem winUp_winUp (p : j ≤ k) (q : k ≤ l) (A) :
    (Arr.comp (v.winUp i k l A) (v.winUp i j k A)) = v.winUp i j l A := by
  apply (v.epi_winProj i j A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [comp_assoc, winUp_winProj, ← comp_assoc, winUp_winProj,
      winUp_winProj, comp_assoc, v.step_comp p q]

theorem winDown_winUp (p : i ≤ j) (q : j ≤ k) (r : k ≤ l) (A) :
    (Arr.comp (v.winDown i j l A) (v.winUp i k l A)) =
      (Arr.comp (v.winUp j k l A) (v.winDown i j k A)) := by
  apply (v.epi_winProj i k A).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [comp_assoc, winUp_winProj, ← comp_assoc, v.winDown_winProj p (q.trans r),
      comp_assoc, v.winDown_winProj p q, winUp_winProj]

end

end Conjectures.Bsd.SeedC03.Coh.Place

end
