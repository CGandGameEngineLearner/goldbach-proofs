import Conjectures.Bsd.ClosureShaAvTapeV1
import Conjectures.Bsd.ShaAvTapeP457Saturation.LowBase

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Saturation

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvTapeV1
open OAI.NumberTheory.ShaFiniteness.Tape (Slope)

section ModulesAndSections
open Stage.Obj
variable {D : Script} {S : Square D}

private def sqNeutral (S : Square D) (T : S.Sections) : Prop :=
  ∀ w, (S.V w).Neutral (T w)

private theorem sq_module_bot (S : Square D) : S.Module ⊥ :=
  fun _ _ _ _ _ _ => (Hom.map_bot _).le

private theorem sq_neutral_bot (S : Square D) : sqNeutral S ⊥ :=
  fun w => WC.Bundle.deg_bot (S.V w)

private theorem sq_module_inf {T U : S.Sections} (h : S.Module T) (k : S.Module U) :
    S.Module (T ⊓ U) := by
  intro f hf hsc v w hw
  rw [Pi.inf_apply, Pi.inf_apply]
  exact le_inf ((Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Hom.map_mono _ inf_le_right).trans (k hf hsc hw))

private theorem sq_module_sup {T U : S.Sections} (h : S.Module T) (k : S.Module U) :
    S.Module (T ⊔ U) := by
  intro f hf hsc v w hw
  rw [Pi.sup_apply, Pi.sup_apply, Hom.map_sup]
  exact sup_le_sup (h hf hsc hw) (k hf hsc hw)

private theorem sq_neutral_inf {T U : S.Sections} (h : sqNeutral S T) (k : sqNeutral S U) :
    sqNeutral S (T ⊓ U) :=
  fun w => wc_neutral_inf (S.neutral w) (h w) (k w)

private theorem sq_neutral_sup {T U : S.Sections} (h : sqNeutral S T) (k : sqNeutral S U) :
    sqNeutral S (T ⊔ U) :=
  fun w => wc_neutral_sup (S.neutral w) (h w) (k w)

private theorem sq_module_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply, iSup_apply, hom_map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

private theorem sq_neutral_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, sqNeutral S (F i)) :
    sqNeutral S (⨆ i, F i) := by
  intro w; rw [iSup_apply]
  exact wc_neutral_iSup (S.neutral w) fun i => h i w

private theorem sq_mod_one {T : S.Sections} (h : S.Module T) {v w : ℝ} (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D) (script_wc_one hw)

private theorem sq_mod_pow {T : S.Sections} (h : S.Module T) (q : Nat.Primes)
    {d v w : ℝ} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).map (T v) ≤ T w :=
  h (op_good_qpow q hd).1 (script_scalar_pow D q d) (script_wc_pow q hd hw)

private theorem sq_mod_len_mono {T : S.Sections} (h : S.Module T) :
    Monotone (fun w => len (T w)) :=
  fun _ _ hw =>
    (Hom.len_map_of_injective (cab_send_one_inj S.toCabinet hw) _).symm.trans_le
      (len_mono (sq_mod_one h hw))

private theorem sq_len_radix (S : Square D) (q : Nat.Primes) {v w u : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : u = v + w)
    (U : (S.V v).obj.Cut) (V : (S.V w).obj.Cut) :
    len ((S.send 1 v u).map U ⊔ (S.send (scriptPow D q v) w u).map V) = len U + len V := by
  have a : v ≤ u := by linarith
  have b : w + v ≤ u := by linarith
  have l := len_val ((S.send 1 v u).map U) ((S.send (scriptPow D q v) w u).map V)
  rw [Hom.len_map_of_injective (cab_send_one_inj S.toCabinet a),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hv b),
    bot_unique (le_trans (inf_le_inf (Hom.map_le_range ..) (Hom.map_le_range ..))
      (S.radix q hv hw hu).le),
    Cut.len_bot, zero_add] at l
  exact l

private theorem sq_mod_len_add {T : S.Sections} (h : S.Module T) {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    len (T v) + len (T w) ≤ len (T (v + w)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h1 : (S.send 1 v (v + w)).map (T v) ≤ T (v + w) := sq_mod_one h (by linarith)
  have h2 : (S.send (scriptPow D q v) w (v + w)).map (T w) ≤ T (v + w) :=
    sq_mod_pow h q hv (by linarith)
  have hl := sq_len_radix S q hv hw (rfl : v + w = v + w) (T v) (T w)
  exact hl.symm.le.trans (len_mono (sup_le h1 h2))

private def sqForward (S : Square D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f (w - c) w).map (T (w - c))

private def sqBackward (S : Square D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f w (w + c)).comap (T (w + c))

private theorem sq_forward_le_iff (S : Square D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c) := by
  constructor
  · intro h w; have := h (w + c); rwa [sqForward, add_sub_cancel_right] at this
  · intro h w; have := h (w - c); rwa [sub_add_cancel] at this

private theorem sq_forward_gc (S : Square D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ T ≤ sqBackward S f c U := by
  rw [sq_forward_le_iff]
  exact forall_congr' fun _ => (S.send f _ _).gc _ _

private theorem sq_neutral_forward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : sqNeutral S T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    sqNeutral S (sqForward S f c T) :=
  fun _ => wc_neutral_map (S.neutral _) (S.neutral _)
    (S.send_integral hf (by linarith)) (h _)

private theorem sq_neutral_backward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : sqNeutral S T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    sqNeutral S (sqBackward S f c T) :=
  fun _ => wc_neutral_comap (S.neutral _) (S.neutral _)
    (S.send_integral hf (by linarith)) (h _)

private theorem sq_module_forward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    S.Module (sqForward S f c T) := by
  intro g hg hsc v w hw
  have h' : v - c + Op.cost D.n g ≤ w - c := by linarith
  unfold sqForward
  rw [← Hom.comp_map, cab_send_comm S.toCabinet hg hf (script_scalar_commute hsc f)
    hw (by linarith) (by linarith) h', Hom.comp_map]
  exact Hom.map_mono _ (h hg hsc h')

private theorem sq_module_backward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    S.Module (sqBackward S f c T) := by
  intro g hg hsc v w hw
  have h' : v + c + Op.cost D.n g ≤ w + c := by linarith
  unfold sqBackward
  refine ((S.send f w (w + c)).gc _ _).mp ?_
  rw [← Hom.comp_map,
    cab_send_comm S.toCabinet hf hg (script_scalar_commute hsc f).symm
      (by linarith) hw h' (by linarith), Hom.comp_map]
  exact (Hom.map_mono _ (((S.send f v (v + c)).gc _ _).mpr le_rfl)).trans (h hg hsc h')

private def sqSample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) :
    (S.V d).obj.Cut :=
  ⨆ w, (sqLow S q d w).map (T w)

private theorem sq_low_le_sample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) (w : ℝ) :
    (sqLow S q d w).map (T w) ≤ sqSample S q d T :=
  le_iSup (fun v => (sqLow S q d v).map (T v)) w

private theorem sq_le_sample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) :
    T d ≤ sqSample S q d T := by
  have := sq_low_le_sample S q d T d
  rwa [sqLow_self, hom_one_map] at this

private theorem sq_sample_mono (S : Square D) (q : Nat.Primes) (d : ℝ) :
    Monotone (sqSample S q d) :=
  fun _ _ h => iSup_mono fun w => Hom.map_mono _ (h w)

private theorem sq_lowAct_sample (S : Square D) (q : Nat.Primes) (d : ℝ)
    {T U : S.Sections} {f : D.R} {c : ℝ} (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c)
    (h : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (sqLowAct S q d f).map (sqSample S q d T) ≤ sqSample S q d U := by
  rw [sqSample, hom_map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map, ← sqLow_send S q d hf (add_le_add_right hc w), Hom.comp_map]
  exact (Hom.map_mono _ (h w)).trans (sq_low_le_sample ..)

private theorem sq_mod_stable_sample {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    {f : D.R} (h : S.Module T) (hf : Op.Good D.n f) (hsc : OpScalar f) :
    (sqLowAct S q d f).map (sqSample S q d T) ≤ sqSample S q d T :=
  sq_lowAct_sample S q d hf le_rfl (fun _ => h hf hsc le_rfl)

private theorem sq_neutral_sample {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    (h : sqNeutral S T) : (S.V d).Neutral (sqSample S q d T) :=
  wc_neutral_iSup (S.neutral d) fun w =>
    wc_neutral_map (S.neutral w) (S.neutral d) (sqLow_integral S q d w) (h w)

private theorem sq_mod_mono_low {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    (h : S.Module T) : Monotone (fun w => (sqLow S q d w).map (T w)) := by
  intro v w hw; dsimp only
  rw [← sqLow_prefix S q d hw, Hom.comp_map]
  exact Hom.map_mono _ (sq_mod_one h hw)

private theorem sq_len_low (S : Square D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (T : S.Sections) (hw : v + d = w) :
    len ((sqLow S q d w).map (T w)) =
      len (T w) - len ((S.send (scriptPow D q d) v w).comap (T w)) := by
  rw [Hom.len_map, AR.gap_eq, sqLow_ker S q hd, show w - d = v by linarith, inf_comm,
    ← Hom.map_comap, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd hw.le)]

private def sqTestLow (S : Square D) (q : Nat.Primes) (U : S.Sections) : S.Sections :=
  fun w => ⨅ d, (sqLow S q d w).comap (sqSample S q d U)

private theorem sq_le_testLow_iff (S : Square D) (q : Nat.Primes) (T U : S.Sections) :
    T ≤ sqTestLow S q U ↔ ∀ d, sqSample S q d T ≤ sqSample S q d U := by
  change (∀ w, T w ≤ _) ↔ _
  simp only [sqTestLow, le_iInf_iff, sqSample, iSup_le_iff]
  rw [forall_comm]
  exact forall_congr' fun _ => forall_congr' fun _ => ((sqLow S q _ _).gc _ _).symm

private theorem sq_le_testLow (S : Square D) (q : Nat.Primes) (U : S.Sections) :
    U ≤ sqTestLow S q U :=
  (sq_le_testLow_iff S q U U).mpr fun _ => le_rfl

private theorem sq_testLow_le (S : Square D) (q : Nat.Primes) (U : S.Sections) (w : ℝ) :
    sqTestLow S q U w ≤ sqSample S q w U := by
  refine (iInf_le (fun d => (sqLow S q d w).comap (sqSample S q d U)) w).trans ?_
  rw [sqLow_self]
  exact le_rfl

private theorem sq_neutral_testLow {U : S.Sections} (q : Nat.Primes) (h : sqNeutral S U) :
    sqNeutral S (sqTestLow S q U) := fun w => by
  have hcl := wc_isClosed_neutral (S.neutral w)
  have hfin : ∀ s : Finset ℝ,
      (S.V w).Neutral (s.inf (fun d => (sqLow S q d w).comap (sqSample S q d U))) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact (S.neutral w).top
    | insert a s ha ih =>
      rw [Finset.inf_insert]
      exact wc_neutral_inf (S.neutral w)
        (wc_neutral_comap (S.neutral w) (S.neutral a) (sqLow_integral S q a w) (sq_neutral_sample q a h)) ih
  have htend : Tendsto (fun s : Finset ℝ => s.inf (fun d => (sqLow S q d w).comap (sqSample S q d U)))
      atTop (𝓝 (⨅ d, (sqLow S q d w).comap (sqSample S q d U))) := by
    have : (⨅ s : Finset ℝ, s.inf (fun d => (sqLow S q d w).comap (sqSample S q d U))) =
        ⨅ d, (sqLow S q d w).comap (sqSample S q d U) :=
      le_antisymm (le_iInf fun i => iInf_le_of_le {i} (by simp))
        (le_iInf fun _ => Finset.le_inf fun i _ => iInf_le _ i)
    rw [← this]
    exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)
  exact hcl.mem_of_tendsto htend (.of_forall hfin)

private theorem sq_module_testLow {U : S.Sections} (q : Nat.Primes) (h : S.Module U) :
    S.Module (sqTestLow S q U) := by
  intro f hf hsc v w hw
  refine le_iInf fun d => ?_
  rw [(S.send f v w).gc, ← Hom.comp_comap, sqLow_send S q d hf hw, Hom.comp_comap]
  refine (iInf_le _ d).trans ?_
  exact Hom.comap_mono _ (((sqLowAct S q d f).gc _ _).mp (sq_mod_stable_sample q d h hf hsc))

end ModulesAndSections

section TapeSatProof
open Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S)

private theorem sat_module' (X : t.Cut) : S.Module (t.sat X) := by
  have : t.sat X = ⨆ (T : S.Sections) (_ : S.Module T) (_ : sqNeutral S T) (_ : t.generic T ≤ X), T := by
    funext w; simp [Tape.sat, sqNeutral, WC.Bundle.Neutral, iSup_apply]
  rw [this]
  exact sq_module_iSup fun _ => sq_module_iSup fun h => sq_module_iSup fun _ => sq_module_iSup fun _ => h

private theorem neutral_sat' (X : t.Cut) : sqNeutral S (t.sat X) := by
  have : t.sat X = ⨆ (T : S.Sections) (_ : S.Module T) (_ : sqNeutral S T) (_ : t.generic T ≤ X), T := by
    funext w; simp [Tape.sat, sqNeutral, WC.Bundle.Neutral, iSup_apply]
  rw [this]
  exact sq_neutral_iSup fun _ => sq_neutral_iSup fun _ => sq_neutral_iSup fun h => sq_neutral_iSup fun _ => h

private theorem le_sat_of_neutral' {X : t.Cut} {T : S.Sections}
    (h : S.Module T) (hn : sqNeutral S T) (k : t.generic T ≤ X) : T ≤ t.sat X := fun w =>
  le_iSup_of_le T (le_iSup_of_le h (le_iSup_of_le hn (le_iSup_of_le k le_rfl)))

private theorem sat_mono' : Monotone t.sat := fun _ _ h w =>
  iSup_le fun _ => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => le_sat_of_neutral' t hT hn (k.trans h) w

variable (hr : RegisterOk t)
include hr

private theorem take_mono' : Monotone t.take :=
  fun _ _ h => inf_eq_left.mp (by rw [← hr.take_inf, inf_eq_left.mpr h])

private theorem generic_mono' : Monotone t.generic :=
  fun _ _ h => take_mono' t hr (fun _ => Hom.map_mono _ (h _))

private theorem generic_bot' : t.generic ⊥ = ⊥ := by
  rw [Tape.generic, show S.evalLong ⊥ = ⊥ from funext fun _ => Hom.map_bot _, hr.take_bot]

private theorem generic_inf' (U V : S.Sections) :
    t.generic (U ⊓ V) = t.generic U ⊓ t.generic V := by
  unfold Tape.generic
  rw [← hr.take_inf]
  exact congrArg t.take (funext fun n => hom_map_inf_of_injective (sq_ev_long S n).1 _ _)

private theorem generic_sup' (U V : S.Sections) :
    t.generic (U ⊔ V) = t.generic U ⊔ t.generic V := by
  unfold Tape.generic
  rw [← hr.take_sup]
  exact congrArg t.take (funext fun _ => Hom.map_sup ..)

private theorem len_generic_of_slope' {T : S.Sections} {r : ℝ}
    (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine hr.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    (fun n => ?_)
  rw [Square.evalLong, Hom.len_map_of_injective (sq_ev_long S n).1]
  rfl

private theorem slope_generic' {T : S.Sections} (h : S.Module T) :
    Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r, hr'⟩ := Slope.exists_superadditive (Cut.len_nonneg _) (sq_mod_len_mono h)
    (fun _ _ => sq_mod_len_add h) (fun _ hw => sq_V_len_le S hw _)
  rwa [len_generic_of_slope' t hr hr']

private theorem len_le_generic' {T : S.Sections} (h : S.Module T) {w : ℝ} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T) :=
  (slope_generic' t hr h).lower hw (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact sq_mod_len_add h hx hw)

private theorem len_generic_le' {T : S.Sections} (h : S.Module T) {r : ℝ}
    (k : ∀ w, 0 ≤ w → len (T w) ≤ w * r) : len (t.generic T) ≤ r :=
  (slope_generic' t hr h).le (Slope.linear _) ((eventually_ge_atTop 0).mono k)

private theorem generic_iSup' {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {U : ι → S.Sections} (hm : Monotone U) (h : ∀ i, S.Module (U i)) :
    t.generic (⨆ i, U i) = ⨆ i, t.generic (U i) := by
  refine (rank_eq (iSup_le fun i => generic_mono' t hr (le_iSup U i))
    (len_generic_le' t hr (sq_module_iSup h) ?_)).symm
  intro w hw
  rw [iSup_apply]
  refine rank_iSup_le (fun _ _ e => hm e w) (fun i => (len_le_generic' t hr (h i) hw).trans ?_)
  exact mul_le_mul_of_nonneg_left (len_mono (le_iSup (fun j => t.generic (U j)) i)) hw

private theorem generic_sat_le' (X : t.Cut) : t.generic (t.sat X) ≤ X := by
  let ι := {U : S.Sections // S.Module U ∧ sqNeutral S U ∧ t.generic U ≤ X}
  have : Nonempty ι := ⟨⊥, sq_module_bot S, sq_neutral_bot S, (generic_bot' t hr).le.trans bot_le⟩
  have : IsDirectedOrder ι := by
    constructor; intro U V
    refine ⟨⟨U.val ⊔ V.val, sq_module_sup U.property.1 V.property.1,
      sq_neutral_sup U.property.2.1 V.property.2.1, ?_⟩,
      le_sup_left (a := U.val), le_sup_right (b := V.val)⟩
    rw [generic_sup' t hr]
    exact sup_le U.property.2.2 V.property.2.2
  have e : t.sat X ≤ ⨆ i : ι, i.val := fun w =>
    iSup_le fun U => iSup_le fun hm => iSup_le fun hn => iSup_le fun k => by
      rw [iSup_apply]; exact le_iSup (fun i : ι => i.val w) ⟨U, hm, hn, k⟩
  refine (generic_mono' t hr e).trans ?_
  rw [generic_iSup' t hr (U := fun i : ι => i.val) (fun _ _ k => k) (fun i => i.property.1)]
  exact iSup_le fun i => i.property.2.2

private theorem generic_sat' {X : t.Cut} (hX : t.Small X) : t.generic (t.sat X) = X := by
  obtain ⟨c, h⟩ := hX
  refine rank_eq (generic_sat_le' t hr _) ((Slope.affine _ c).le
    (slope_generic' t hr (sat_module' t X)) (.of_forall fun w => ?_))
  exact sub_le_iff_le_add.mpr (h w)

private theorem sat_inf' (X Y : t.Cut) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y := by
  refine le_antisymm (le_inf (sat_mono' t inf_le_left) (sat_mono' t inf_le_right))
    (le_sat_of_neutral' t (sq_module_inf (sat_module' t X) (sat_module' t Y))
      (sq_neutral_inf (neutral_sat' t X) (neutral_sat' t Y)) ?_)
  rw [generic_inf' t hr]
  exact inf_le_inf (generic_sat_le' t hr X) (generic_sat_le' t hr Y)

private theorem generic_prefix' {T : S.Sections} {c : ℝ} (h : S.Module T) (hc : 0 ≤ c) :
    t.generic (sqForward S 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact generic_mono' t hr fun _ => sq_mod_one h (sub_le_self _ hc)
  · apply len_generic_of_slope' t hr
    have e : (fun w => len (sqForward S 1 c T w)) = fun w => len (T (w - c)) :=
      funext fun _ => Hom.len_map_of_injective (cab_send_one_inj S.toCabinet (sub_le_self _ hc)) _
    rw [e]
    exact (slope_generic' t hr h).shift c

private theorem generic_forward' {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    t.generic (sqForward S f c T) = (t.act f).map (t.generic T) := by
  have hn : 0 ≤ c := (op_cost_nonneg (Fits.large D.S (n := D.n)) hf).trans hc
  rw [← generic_prefix' t hr h hn]
  unfold Tape.generic
  rw [← hr.take_act (op_good_rat hf)]
  refine congrArg t.take (funext fun n => ?_)
  simp only [Square.evalLong, sqForward]
  rw [← Hom.comp_map, S.ev_send _ hf (by linarith), Hom.comp_map]
  congr 1
  rw [← Hom.comp_map, cab_ev_send_one S.toCabinet _ (sub_le_self _ hn)]

private theorem generic_map_le' {f : D.R} {T U : S.Sections} {c : ℝ}
    (hf : Op.Good D.n f) (h : S.Module T) (hc : Op.cost D.n f ≤ c)
    (k : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (t.act f).map (t.generic T) ≤ t.generic U := by
  rw [← generic_forward' t hr h hf hc]
  exact generic_mono' t hr ((sq_forward_le_iff S f c T U).mpr k)

private theorem sat_backward' {f : D.R} {c : ℝ} (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) (Y : t.Cut) :
    t.sat ((t.act f).comap Y) = sqBackward S f c (t.sat Y) := by
  apply le_antisymm
  · rw [← sq_forward_gc]
    refine le_sat_of_neutral' t (sq_module_forward (sat_module' t _) hf hc)
      (sq_neutral_forward (neutral_sat' t _) hf hc) ?_
    rw [generic_forward' t hr (sat_module' t _) hf hc, (t.act f).gc]
    exact generic_sat_le' t hr _
  · have hm := sq_module_backward (sat_module' t Y) hf hc
    refine le_sat_of_neutral' t hm (sq_neutral_backward (neutral_sat' t _) hf hc) ?_
    rw [← (t.act f).gc, ← generic_forward' t hr hm hf hc]
    exact (generic_mono' t hr ((sq_forward_gc ..).mpr le_rfl)).trans (generic_sat_le' t hr _)

private theorem sat_act' {f : D.R} (hf : Op.Good D.n f) {w w' : ℝ}
    (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w') := by
  rw [sat_backward' t hr hf (show Op.cost D.n f ≤ w' - w by linarith), sqBackward, add_sub_cancel w w']

private theorem act_scalar_bijective' {f : D.R} (hf : Op.Rat D.n f)
    (hsc : OpScalar f) (hne : f ≠ 0) : Bijective (t.act f) := by
  obtain ⟨g, hg, -, l, r⟩ := script_inverse_scalar D hf hsc hne
  refine hom_bijective_of_comp (g := t.act g) ?_ ?_
  · change t.act g * t.act f = 1
    rw [← hr.act_mul hg hf, l, hr.act_one]
  · change t.act f * t.act g = 1
    rw [← hr.act_mul hf hg, r, hr.act_one]

private theorem stable_generic_good' {T : S.Sections} {f : D.R}
    (h : S.Module T) (hf : Op.Good D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) :=
  generic_map_le' t hr hf h le_rfl (fun _ => h hf hsc le_rfl)

private theorem stable_generic' {T : S.Sections} {f : D.R}
    (h : S.Module T) (hf : Op.Rat D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) := by
  obtain ⟨x, hx, hg, hgf⟩ := id hf
  have ine : (Op.scalar x : D.R) ≠ 0 := op_scalar_ne_zero hx
  have hgsc : OpScalar (Op.scalar x : D.R) := ⟨_, rfl⟩
  have hinj := (act_scalar_bijective' t hr (op_good_rat hg) hgsc ine).1
  have s := stable_generic_good' t hr h hgf (script_scalar_mul hgsc hsc)
  rw [Tape.Stable, hr.act_mul (op_good_rat hg) hf, hom_mul_map] at s
  have hst : (t.act (Op.scalar x)).map (t.generic T) = t.generic T := by
    have hle := stable_generic_good' t hr h hg hgsc
    apply eq_of_len_eq hle
    rw [Hom.len_map_of_injective hinj]
  have u := (t.act (Op.scalar x)).comap_mono (s.trans hst.symm.le)
  rwa [Hom.comap_map_of_injective hinj, Hom.comap_map_of_injective hinj] at u

private theorem stable_scalar' {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f)
    {X : t.Cut} (hX : t.Adm X) : t.Stable f X := by
  refine closure_minimal ?_ (hom_isClosed_stable (t.act f)) hX
  intro Y hY
  rw [← generic_sat' t hr hY]
  exact stable_generic' t hr (sat_module' t _) hf hsc

private theorem comap_sat_scalar' {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
    (hne : f ≠ 0) {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w := by
  refine le_antisymm ?_ (((S.send f w w').gc _ _).mp (sat_module' t Y hf hsc hw))
  rw [← sat_act' t hr hf hw]
  refine le_sat_of_neutral' t (sat_module' t _) (neutral_sat' t _) ?_ w
  have hinj := (act_scalar_bijective' t hr (op_good_rat hf) hsc hne).1
  have hst : (t.act f).map (t.generic (t.sat ((t.act f).comap Y))) =
      t.generic (t.sat ((t.act f).comap Y)) := by
    have hle := stable_generic_good' t hr (sat_module' t ((t.act f).comap Y)) hf hsc
    apply eq_of_len_eq hle
    rw [Hom.len_map_of_injective hinj]
  rw [← hst, (t.act f).gc]
  exact generic_sat_le' t hr _

private theorem len_sample_le' (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) {T : S.Sections}
    (h : S.Module T) : len (sqSample S q d T) ≤ d * len (t.generic T) := by
  refine rank_iSup_le (sq_mod_mono_low q d h) (fun w => (slope_generic' t hr h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (sq_mod_mono_low q d h (show w ≤ v + d by linarith))).trans ?_
  rw [sq_len_low S q hd T rfl]
  exact sub_le_sub_left (len_mono (((S.send (scriptPow D q d) v (v + d)).gc _ _).mp
    (sq_mod_pow h q hd le_rfl))) _

private theorem len_low_sat' (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (X : t.Cut) (v : ℝ) :
    len ((sqLow S q d (v + d)).map (t.sat X (v + d))) =
      len (t.sat X (v + d)) - len (t.sat X v) := by
  rw [sq_len_low S q hd _ rfl]
  have hc := comap_sat_scalar' t hr (f := scriptPow D q d) (op_good_qpow q hd).1
    (script_scalar_pow D q d) (script_pow_ne_zero D q d) (script_wc_pow q hd (show v + d ≤ v + d from le_rfl)) X
  rw [hc]

private theorem len_sample_sat' (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (X : t.Cut) :
    len (sqSample S q d (t.sat X)) = d * len (t.generic (t.sat X)) := by
  refine (len_sample_le' t hr q hd (sat_module' t X)).antisymm
    ((slope_generic' t hr (sat_module' t X)).upper hd (.of_forall fun v => ?_))
  rw [add_comm (len _), ← sub_le_iff_le_add, ← len_low_sat' t hr q hd]
  exact len_mono (sq_low_le_sample ..)

private theorem generic_testLow' (q : Nat.Primes) {T : S.Sections} (h : S.Module T) :
    t.generic (sqTestLow S q T) = t.generic T :=
  (rank_eq (generic_mono' t hr (sq_le_testLow S q T))
    (len_generic_le' t hr (sq_module_testLow q h) fun _ hw =>
      (len_mono (sq_testLow_le S q T _)).trans (len_sample_le' t hr q hw h))).symm

private theorem testLow_sat' (q : Nat.Primes) (X : t.Cut) :
    sqTestLow S q (t.sat X) = t.sat X := by
  refine le_antisymm (le_sat_of_neutral' t (sq_module_testLow q (sat_module' t X))
    (sq_neutral_testLow q (neutral_sat' t X)) ?_) (sq_le_testLow S q _)
  rw [generic_testLow' t hr q (sat_module' t X)]
  exact generic_sat_le' t hr _

private theorem le_sat_iff_generic' {T : S.Sections} (h : S.Module T) (X : t.Cut) :
    T ≤ t.sat X ↔ t.generic T ≤ t.generic (t.sat X) := by
  refine ⟨fun H => generic_mono' t hr H, fun H => ?_⟩
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← testLow_sat' t hr q X, sq_le_testLow_iff]
  intro d
  rcases le_total d 0 with hd | hd
  · rw [cab_bot_V S.toCabinet hd (sqSample S q d T)]
    exact bot_le
  refine (sq_sample_mono S q d (show T ≤ T ⊔ t.sat X from le_sup_left)).trans
    (rank_eq (sq_sample_mono S q d le_sup_right)
      ((len_sample_le' t hr q hd (sq_module_sup h (sat_module' t X))).trans ?_)).ge
  rw [generic_sup' t hr, sup_eq_right.mpr H, len_sample_sat' t hr q hd]

end TapeSatProof

end Conjectures.Bsd.ShaAvTapeP457Saturation

/-- Main theorem for `L-bsd-sha-av-tape-p457-saturation` (`BlockTape2Saturation`). -/
theorem Conjectures.Bsd.ShaAvTapeP457Saturation : Conjectures.Bsd.ShaAvTapeV1.BlockTape2Saturation :=
  ⟨fun {_D} _S t hr =>
    { generic_inf := Conjectures.Bsd.ShaAvTapeP457Saturation.generic_inf' t hr
      generic_sup := Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sup' t hr
      len_le_generic := fun h _ hw => Conjectures.Bsd.ShaAvTapeP457Saturation.len_le_generic' t hr h hw
      tendsto_generic := fun h => (Conjectures.Bsd.ShaAvTapeP457Saturation.slope_generic' t hr h).tendsto
      module_sat := Conjectures.Bsd.ShaAvTapeP457Saturation.sat_module' t
      deg_sat := Conjectures.Bsd.ShaAvTapeP457Saturation.neutral_sat' t
      sat_inf := Conjectures.Bsd.ShaAvTapeP457Saturation.sat_inf' t hr
      generic_sat_le := Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sat_le' t hr
      generic_sat := fun hX => Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sat' t hr hX
      le_sat := fun h hn k => Conjectures.Bsd.ShaAvTapeP457Saturation.le_sat_of_neutral' t h hn k
      le_sat_of_small := fun h hX k =>
        (Conjectures.Bsd.ShaAvTapeP457Saturation.le_sat_iff_generic' t hr h _).mpr (k.trans_eq (Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sat' t hr hX).symm)
      sat_act := fun hf _ _ hw Y => Conjectures.Bsd.ShaAvTapeP457Saturation.sat_act' t hr hf hw Y
      comap_sat_scalar := fun hf hsc hne _ _ hw Y => Conjectures.Bsd.ShaAvTapeP457Saturation.comap_sat_scalar' t hr hf hsc hne hw Y
      stable_scalar := fun hf hsc _ hX => Conjectures.Bsd.ShaAvTapeP457Saturation.stable_scalar' t hr hf hsc hX
      generic_map_le := fun hf _ _ h _ hc k => Conjectures.Bsd.ShaAvTapeP457Saturation.generic_map_le' t hr hf h hc k }⟩
