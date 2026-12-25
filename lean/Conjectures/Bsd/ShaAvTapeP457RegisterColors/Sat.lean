import Conjectures.Bsd.ShaAvTapeP457RegisterColors.SendLow

/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# Modules, generic cuts, saturation, sampling, recovery, and defects

Pure-germ port of:
  - `OAI.NumberTheory.ShaFiniteness.Tape.Module`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Section`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Generic`
  - `OAI.NumberTheory.ShaFiniteness.Tape.SatAction`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Sample`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Recovery`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Defect`
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457RegColors

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeV1
open OAI.NumberTheory.ShaFiniteness.Tape

/-! ## `Square` module / neutral / initial-segment lemmas -/

section SquareMod

variable {D : Script} {S : Square D} {T U : S.Sections} {v w : ℝ}

def SqNeutral (S : Square D) (T : S.Sections) : Prop := ∀ w, (S.V w).Neutral (T w)

theorem sq_module_top (S : Square D) : S.Module ⊤ := fun _ _ _ _ _ _ => le_top
theorem sq_module_bot (S : Square D) : S.Module ⊥ :=
  fun _ _ _ _ _ _ => (Stage.Obj.Hom.map_bot _).le
theorem sq_neutral_top (S : Square D) : SqNeutral S ⊤ := fun w => (S.neutral w).top
theorem sq_neutral_bot (S : Square D) : SqNeutral S ⊥ := fun w => wc_neutral_bot (S.V w)

theorem sq_module_inf (h : S.Module T) (k : S.Module U) : S.Module (T ⊓ U) := by
  intro f hf hsc v w hw
  rw [Pi.inf_apply, Pi.inf_apply]
  exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (k hf hsc hw))

theorem sq_module_sup (h : S.Module T) (k : S.Module U) : S.Module (T ⊔ U) := by
  intro f hf hsc v w hw
  rw [Pi.sup_apply, Pi.sup_apply, Stage.Obj.Hom.map_sup]
  exact sup_le_sup (h hf hsc hw) (k hf hsc hw)

theorem sq_neutral_inf (h : SqNeutral S T) (k : SqNeutral S U) : SqNeutral S (T ⊓ U) :=
  fun w => wc_semistable_inf (S.neutral w) (h w) (k w)

theorem sq_neutral_sup (h : SqNeutral S T) (k : SqNeutral S U) : SqNeutral S (T ⊔ U) :=
  fun w => wc_semistable_sup (S.neutral w) (h w) (k w)

theorem sq_module_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply, iSup_apply, Stage.Obj.Hom.map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

theorem sq_neutral_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, SqNeutral S (F i)) :
    SqNeutral S (⨆ i, F i) := by
  intro w
  rw [iSup_apply]
  exact wc_semistable_iSup (S.neutral w) fun i => h i w

theorem sq_module_one (h : S.Module T) (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h op_good_one ⟨1, op_scalar_one.symm⟩ (script_wc_one hw)

theorem sq_module_pow (h : S.Module T) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).map (T v) ≤ T w :=
  h (op_good_qpow q hd) ⟨_, rfl⟩ (script_wc_pow q hd hw)

theorem sq_module_len_mono (h : S.Module T) : Monotone (fun w => len (T w)) :=
  fun _ _ hw =>
    (Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinet hw) _).symm.trans_le
      (len_mono (sq_module_one h hw))

theorem sq_len_radix (S : Square D) (q : Nat.Primes) {v w u : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu : u = v + w) (U : (S.V v).obj.Cut) (V : (S.V w).obj.Cut) :
    len ((S.send 1 v u).map U ⊔ (S.send (scriptPow D q v) w u).map V) = len U + len V := by
  have a : v ≤ u := by simpa [hu]
  have b : w + v ≤ u := ((add_comm ..).trans hu.symm).le
  have l := len_val ((S.send 1 v u).map U) ((S.send (scriptPow D q v) w u).map V)
  rw [Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinet a),
    Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hv b),
    bot_unique (le_trans (inf_le_inf (Stage.Obj.Hom.map_le_range ..) (Stage.Obj.Hom.map_le_range ..))
      (S.radix q hv hw hu).le),
    Stage.Obj.Cut.len_bot, zero_add] at l
  exact l

theorem sq_module_len_add (h : S.Module T) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    len (T v) + len (T w) ≤ len (T (v + w)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have a : v ≤ v + w := by simpa
  have b : w + v ≤ v + w := (add_comm ..).le
  refine le_trans ?_ (len_mono (sup_le (sq_module_one h a) (sq_module_pow h q hv b)))
  exact (sq_len_radix S q hv hw rfl _ _).ge

/-! ## `Tape` basic cut & register helpers (`Tape/Section.lean`) -/

theorem tape_take_mono (t : Tape S) (hreg : RegisterOk t) : Monotone t.take :=
  fun _ _ h => sup_eq_right.mp ((hreg.take_sup ..).symm.trans (congrArg t.take (sup_eq_right.mpr h)))

theorem tape_generic_mono (t : Tape S) (hreg : RegisterOk t) : Monotone t.generic :=
  fun _ _ h => tape_take_mono t hreg fun _ => Stage.Obj.Hom.map_mono _ (h _)

theorem tape_generic_bot (t : Tape S) (hreg : RegisterOk t) : t.generic ⊥ = ⊥ := by
  unfold Tape.generic Square.evalLong
  have h : (fun n => (S.ev (S.long n) ((n : ℝ) + 1)).map ((⊥ : S.Sections) ((n : ℝ) + 1))) = ⊥ :=
    funext fun _ => Stage.Obj.Hom.map_bot _
  rw [h, hreg.take_bot]

theorem tape_act_scalar_bijective (t : Tape S) (hreg : RegisterOk t)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    Bijective (t.act f) := by
  obtain ⟨g, hg, -, l, r⟩ := script_inverse_scalar hf hsc hne
  refine hom_bijective_of_comp (g := t.act g) ?_ ?_
  · change t.act g * t.act f = 1
    rw [← hreg.act_mul hg hf, l, hreg.act_one]
  · change t.act f * t.act g = 1
    rw [← hreg.act_mul hf hg, r, hreg.act_one]

theorem tape_act_commute (t : Tape S) (hreg : RegisterOk t)
    {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) (h : Commute f g) :
    Commute (t.act f) (t.act g) := by
  rw [Commute, SemiconjBy, ← hreg.act_mul hf hg, h.eq, hreg.act_mul hg hf]

theorem tape_len_top (t : Tape S) (hreg : RegisterOk t) : len (⊤ : t.Cut) = 1 := by
  rw [len_top, hreg.total_cut]

theorem tape_len_le_one (t : Tape S) (hreg : RegisterOk t) (X : t.Cut) : len X ≤ 1 :=
  (len_mono le_top).trans_eq (tape_len_top t hreg)

theorem tape_le_sat_of_neutral (t : Tape S) {X : t.Cut} {T : S.Sections}
    (h : S.Module T) (hn : SqNeutral S T) (k : t.generic T ≤ X) : T ≤ t.sat X :=
  fun w => le_iSup_of_le T (le_iSup_of_le h (le_iSup_of_le hn (le_iSup_of_le k le_rfl)))

theorem tape_sat_mono (t : Tape S) : Monotone t.sat :=
  fun _ _ h w => iSup_le fun _ => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => tape_le_sat_of_neutral t hT hn (k.trans h) w

theorem tape_sat_top (t : Tape S) : t.sat ⊤ = ⊤ :=
  top_unique (tape_le_sat_of_neutral t (sq_module_top S) (sq_neutral_top S) le_top)

theorem tape_neutral_sat (t : Tape S) (X : t.Cut) : SqNeutral S (t.sat X) :=
  fun w => wc_semistable_iSup (S.neutral w) fun _ =>
    wc_semistable_iSup (S.neutral w) fun _ =>
      wc_semistable_iSup (S.neutral w) fun hn =>
        wc_semistable_iSup (S.neutral w) fun _ => hn w

theorem tape_sat_module (t : Tape S) (X : t.Cut) : S.Module (t.sat X) := by
  intro f hf hsc v w hw
  change (S.send f v w).map (⨆ T, ⨆ (_ : S.Module T), ⨆ (_ : SqNeutral S T), ⨆ (_ : t.generic T ≤ X), T v) ≤
    ⨆ T, ⨆ (_ : S.Module T), ⨆ (_ : SqNeutral S T), ⨆ (_ : t.generic T ≤ X), T w
  rw [Stage.Obj.Hom.map_iSup]
  refine iSup_mono fun T => ?_
  rw [Stage.Obj.Hom.map_iSup]
  refine iSup_mono fun hT => ?_
  rw [Stage.Obj.Hom.map_iSup]
  refine iSup_mono fun hn => ?_
  rw [Stage.Obj.Hom.map_iSup]
  exact iSup_mono fun _ => hT hf hsc hw

theorem tape_isClosed_stable (t : Tape S) (f : D.R) : IsClosed {X : t.Cut | t.Stable f X} :=
  Stage.Obj.Hom.isClosed_stable (t.act f)

/-! ## Generic cuts & saturation (`Tape/Generic.lean`) -/

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r : ℝ} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

theorem hom_map_inf_of_injective {C : Stage} {X Y : C.Obj} {f : Stage.Obj.Hom X Y}
    (hi : Injective f) (A B : X.Cut) : f.map (A ⊓ B) = f.map A ⊓ f.map B :=
  le_antisymm (le_inf (Stage.Obj.Hom.map_mono _ inf_le_left) (Stage.Obj.Hom.map_mono _ inf_le_right))
    fun _ ⟨h1, h2⟩ => by
      obtain ⟨a, ha, rfl⟩ := Stage.Obj.Hom.mem_map.mp h1
      obtain ⟨b, hb, hab⟩ := Stage.Obj.Hom.mem_map.mp h2
      have : b = a := hi hab
      subst this
      exact Stage.Obj.Hom.mem_map.mpr ⟨b, ⟨ha, hb⟩, rfl⟩

theorem tape_generic_inf (t : Tape S) (hreg : RegisterOk t) (U V : S.Sections) :
    t.generic (U ⊓ V) = t.generic U ⊓ t.generic V := by
  unfold Tape.generic
  rw [← hreg.take_inf]
  exact congrArg t.take (funext fun n => hom_map_inf_of_injective (sq_ev_long S n).1 _ _)

theorem tape_generic_sup (t : Tape S) (hreg : RegisterOk t) (U V : S.Sections) :
    t.generic (U ⊔ V) = t.generic U ⊔ t.generic V := by
  unfold Tape.generic
  rw [← hreg.take_sup]
  exact congrArg t.take (funext fun _ => Stage.Obj.Hom.map_sup ..)

theorem tape_len_generic_of_slope (t : Tape S) (hreg : RegisterOk t) {T : S.Sections} {r : ℝ}
    (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine hreg.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    fun n => ?_
  rw [Square.evalLong, Stage.Obj.Hom.len_map_of_injective (sq_ev_long S n).1]
  rfl

theorem tape_slope_generic (t : Tape S) (hreg : RegisterOk t) {T : S.Sections} (h : S.Module T) :
    Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r, hr⟩ := Slope.exists_superadditive (Stage.Obj.Cut.len_nonneg _) (sq_module_len_mono h)
    (fun _ _ => sq_module_len_add h) (fun _ hw => sq_V_len_le S hw _)
  rwa [tape_len_generic_of_slope t hreg hr]

theorem tape_len_le_generic (t : Tape S) (hreg : RegisterOk t) {T : S.Sections} (h : S.Module T)
    {w : ℝ} (hw : 0 ≤ w) : len (T w) ≤ w * len (t.generic T) :=
  (tape_slope_generic t hreg h).lower hw (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact sq_module_len_add h hx hw)

theorem tape_len_generic_le (t : Tape S) (hreg : RegisterOk t) {T : S.Sections} (h : S.Module T)
    {r : ℝ} (k : ∀ w, 0 ≤ w → len (T w) ≤ w * r) : len (t.generic T) ≤ r :=
  (tape_slope_generic t hreg h).le (Slope.linear _) ((eventually_ge_atTop 0).mono k)

theorem tape_generic_iSup (t : Tape S) (hreg : RegisterOk t)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {U : ι → S.Sections} (hm : Monotone U) (h : ∀ i, S.Module (U i)) :
    t.generic (⨆ i, U i) = ⨆ i, t.generic (U i) := by
  refine (rank_eq (iSup_le fun i => tape_generic_mono t hreg (le_iSup U i))
    (tape_len_generic_le t hreg (sq_module_iSup h) ?_)).symm
  intro w hw
  rw [iSup_apply]
  refine rank_iSup_le (fun _ _ e => hm e w) (fun i => (tape_len_le_generic t hreg (h i) hw).trans ?_)
  exact mul_le_mul_of_nonneg_left (len_mono (le_iSup (fun j => t.generic (U j)) i)) hw

theorem tape_generic_sat_le (t : Tape S) (hreg : RegisterOk t) (X : t.Cut) :
    t.generic (t.sat X) ≤ X := by
  let ι := {U : S.Sections // S.Module U ∧ SqNeutral S U ∧ t.generic U ≤ X}
  haveI : Nonempty ι := ⟨⊥, sq_module_bot S, sq_neutral_bot S, (tape_generic_bot t hreg).le.trans bot_le⟩
  haveI : IsDirectedOrder ι := by
    constructor
    intro U V
    refine ⟨⟨U.val ⊔ V.val, sq_module_sup U.property.1 V.property.1,
      sq_neutral_sup U.property.2.1 V.property.2.1, ?_⟩,
      le_sup_left (a := U.val), le_sup_right (b := V.val)⟩
    rw [tape_generic_sup t hreg]
    exact sup_le U.property.2.2 V.property.2.2
  have e : t.sat X ≤ ⨆ i : ι, i.val := fun w => by
    rw [iSup_apply]
    exact iSup_le fun U => iSup_le fun hm => iSup_le fun hn => iSup_le fun k =>
      le_iSup (fun i : ι => i.val w) ⟨U, hm, hn, k⟩
  refine (tape_generic_mono t hreg e).trans ?_
  rw [tape_generic_iSup t hreg (U := fun i : ι => i.val) (fun _ _ k => k) (fun i => i.property.1)]
  exact iSup_le fun i => i.property.2.2

theorem tape_generic_sat (t : Tape S) (hreg : RegisterOk t) {X : t.Cut} (hX : t.Small X) :
    t.generic (t.sat X) = X := by
  obtain ⟨c, h⟩ := hX
  refine rank_eq (tape_generic_sat_le t hreg X) ((Slope.affine _ c).le
    (tape_slope_generic t hreg (tape_sat_module t X)) (.of_forall fun w => ?_))
  exact sub_le_iff_le_add.mpr (h w)

/-! ## Saturation action & scalar stability (`Tape/SatAction.lean`) -/

def sqForward (S : Square D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f (w - c) w).map (T (w - c))

def sqBackward (S : Square D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f w (w + c)).comap (T (w + c))

theorem sq_forward_le_iff (S : Square D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c) := by
  constructor
  · intro h w; specialize h (w + c); rwa [sqForward, add_sub_cancel_right] at h
  · intro h w; specialize h (w - c); rwa [sub_add_cancel] at h

theorem sq_forward_gc (S : Square D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ T ≤ sqBackward S f c U := by
  rw [sq_forward_le_iff]
  exact forall_congr' fun _ => Stage.Obj.Hom.gc ..

theorem sq_neutral_forward {f : D.R} {c : ℝ} (h : SqNeutral S T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : SqNeutral S (sqForward S f c T) :=
  fun _ => wc_semistable_map (S.neutral _) (S.neutral _) (S.send_integral hf (by linarith)) (h _)

theorem sq_neutral_backward {f : D.R} {c : ℝ} (h : SqNeutral S T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : SqNeutral S (sqBackward S f c T) :=
  fun _ => wc_semistable_comap (S.neutral _) (S.neutral _) (S.send_integral hf (by linarith)) (h _)

theorem sq_module_forward {f : D.R} {c : ℝ} (h : S.Module T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : S.Module (sqForward S f c T) := by
  intro g hg hsc v w hw
  have h' : v - c + Op.cost D.n g ≤ w - c := by linarith
  unfold sqForward
  rw [← Stage.Obj.Hom.comp_map,
    cab_send_comm S.toCabinet hg hf (by obtain ⟨x, rfl⟩ := hsc; exact op_scalar_commute x f)
      hw (by linarith) (by linarith) h',
    Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ (h hg hsc h')

theorem sq_module_backward {f : D.R} {c : ℝ} (h : S.Module T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : S.Module (sqBackward S f c T) := by
  intro g hg hsc v w hw
  have h' : v + c + Op.cost D.n g ≤ w + c := by linarith
  unfold sqBackward
  rw [Stage.Obj.Hom.gc, ← Stage.Obj.Hom.comp_comap,
    cab_send_comm S.toCabinet hf hg (by obtain ⟨x, rfl⟩ := hsc; exact (op_scalar_commute x f).symm)
      (by linarith) hw h' (by linarith),
    Stage.Obj.Hom.comp_comap]
  exact Stage.Obj.Hom.comap_mono _ ((Stage.Obj.Hom.gc ..).mp (h hg hsc h'))

theorem tape_generic_prefix (t : Tape S) (hreg : RegisterOk t) (h : S.Module T)
    {c : ℝ} (hc : 0 ≤ c) : t.generic (sqForward S 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact tape_generic_mono t hreg fun _ => sq_module_one h (sub_le_self _ hc)
  · apply tape_len_generic_of_slope t hreg
    have e : (fun w => len (sqForward S 1 c T w)) = fun w => len (T (w - c)) :=
      funext fun _ => Stage.Obj.Hom.len_map_of_injective
        (cab_send_one_inj S.toCabinet (sub_le_self _ hc)) _
    rw [e]
    exact (tape_slope_generic t hreg h).shift c

theorem tape_generic_forward (t : Tape S) (hreg : RegisterOk t) (h : S.Module T)
    {f : D.R} {c : ℝ} (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    t.generic (sqForward S f c T) = (t.act f).map (t.generic T) := by
  have hn := (op_good_cost_nonneg hf).trans hc
  rw [← tape_generic_prefix t hreg h hn]
  unfold Tape.generic
  rw [← hreg.take_act (op_good_rat hf)]
  refine congrArg t.take (funext fun n => ?_)
  simp only [Square.evalLong, sqForward]
  rw [← Stage.Obj.Hom.comp_map, S.ev_send _ hf (by linarith), Stage.Obj.Hom.comp_map]
  congr 1
  rw [← Stage.Obj.Hom.comp_map, cab_ev_send_one S.toCabinet _ (sub_le_self _ hn)]

theorem tape_sat_backward (t : Tape S) (hreg : RegisterOk t) {f : D.R} {c : ℝ}
    (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) (Y : t.Cut) :
    t.sat ((t.act f).comap Y) = sqBackward S f c (t.sat Y) := by
  apply le_antisymm
  · rw [← sq_forward_gc]
    refine tape_le_sat_of_neutral t (sq_module_forward (tape_sat_module t _) hf hc)
      (sq_neutral_forward (tape_neutral_sat t _) hf hc) ?_
    rw [tape_generic_forward t hreg (tape_sat_module t _) hf hc, Stage.Obj.Hom.gc]
    exact tape_generic_sat_le t hreg _
  · have hm := sq_module_backward (tape_sat_module t Y) hf hc
    refine tape_le_sat_of_neutral t hm (sq_neutral_backward (tape_neutral_sat t Y) hf hc) ?_
    rw [← Stage.Obj.Hom.gc, ← tape_generic_forward t hreg hm hf hc]
    exact (tape_generic_mono t hreg ((sq_forward_gc ..).mpr le_rfl)).trans (tape_generic_sat_le t hreg _)

theorem tape_sat_act (t : Tape S) (hreg : RegisterOk t) {f : D.R} (hf : Op.Good D.n f)
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w') := by
  rw [tape_sat_backward t hreg hf (show _ ≤ w' - w by linarith), sqBackward, add_sub_cancel w w']

theorem tape_stable_generic_good (t : Tape S) (hreg : RegisterOk t) (h : S.Module T)
    {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) := by
  unfold Tape.Stable
  rw [← tape_generic_forward t hreg h hf le_rfl]
  exact tape_generic_mono t hreg ((sq_forward_le_iff ..).mpr (fun _ => h hf hsc le_rfl))

theorem tape_stable_generic (t : Tape S) (hreg : RegisterOk t) (h : S.Module T)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) := by
  obtain ⟨x, hx, hg, hgf⟩ := id hf
  have ine : (Op.scalar (S := D.S) (G := Gate) x : D.R) ≠ 0 := op_scalar_ne_zero hx
  have hgsc : OpScalar (Op.scalar (S := D.S) (G := Gate) x : D.R) := ⟨x, rfl⟩
  have hinj := (tape_act_scalar_bijective t hreg (op_good_rat hg) hgsc ine).1
  have s := tape_stable_generic_good t hreg h hgf (by
    obtain ⟨y, rfl⟩ := hsc; exact ⟨x * y, (op_scalar_mul x y).symm⟩)
  rw [Tape.Stable, hreg.act_mul (op_good_rat hg) hf, Stage.Obj.Hom.mul_map] at s
  have heq_map : (t.act (Op.scalar x)).map (t.generic T) = t.generic T :=
    eq_of_len_eq (tape_stable_generic_good t hreg h hg hgsc)
      (Stage.Obj.Hom.len_map_of_injective hinj _)
  have u := (t.act (Op.scalar x)).comap_mono (s.trans heq_map.ge)
  rwa [Stage.Obj.Hom.comap_map_of_injective hinj, Stage.Obj.Hom.comap_map_of_injective hinj] at u

theorem tape_stable_scalar (t : Tape S) (hreg : RegisterOk t)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) {X : t.Cut} (hX : t.Adm X) :
    t.Stable f X := by
  refine closure_minimal ?_ (tape_isClosed_stable t f) hX
  intro Y hY
  rw [← tape_generic_sat t hreg hY]
  exact tape_stable_generic t hreg (tape_sat_module t Y) hf hsc

theorem tape_comap_sat_scalar (t : Tape S) (hreg : RegisterOk t)
    {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) (hne : f ≠ 0)
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w := by
  refine le_antisymm ?_ ((Stage.Obj.Hom.gc ..).mp (tape_sat_module t Y hf hsc hw))
  rw [← tape_sat_act t hreg hf hw]
  refine tape_le_sat_of_neutral t (tape_sat_module t ((t.act f).comap Y))
    (tape_neutral_sat t ((t.act f).comap Y)) ?_ w
  have hinj := (tape_act_scalar_bijective t hreg (op_good_rat hf) hsc hne).1
  have heq_map : (t.act f).map (t.generic (t.sat ((t.act f).comap Y))) =
      t.generic (t.sat ((t.act f).comap Y)) :=
    eq_of_len_eq (tape_stable_generic_good t hreg (tape_sat_module t _) hf hsc)
      (Stage.Obj.Hom.len_map_of_injective hinj _)
  rw [← heq_map, Stage.Obj.Hom.gc]
  exact tape_generic_sat_le t hreg _

/-! ## Sampling & `len_sat_cheap` (`Tape/Sample.lean`, `Tape/Defect.lean`) -/

def sqSample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) : (S.V d).obj.Cut :=
  ⨆ w, (sqLow S q d w).map (T w)

theorem sq_low_le_sample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) (w : ℝ) :
    (sqLow S q d w).map (T w) ≤ sqSample S q d T :=
  le_iSup (fun v => (sqLow S q d v).map (T v)) w

theorem sq_module_mono_low (q : Nat.Primes) (d : ℝ) (h : S.Module T) :
    Monotone fun w => (sqLow S q d w).map (T w) := by
  intro v w hw
  dsimp only
  rw [← sq_low_prefix S q d hw, Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ (sq_module_one h hw)

theorem sq_len_low (S : Square D) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (T : S.Sections)
    {v w : ℝ} (hw : v + d = w) :
    len ((sqLow S q d w).map (T w)) =
      len (T w) - len ((S.send (scriptPow D q d) v w).comap (T w)) := by
  rw [Stage.Obj.Hom.len_map, gap_eq, sq_low_ker S q hd, show w - d = v by linarith, inf_comm,
    ← Stage.Obj.Hom.map_comap,
    Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd hw.le)]

theorem tape_len_sample_le (t : Tape S) (hreg : RegisterOk t) (q : Nat.Primes) {d : ℝ}
    (hd : 0 ≤ d) (h : S.Module T) :
    len (sqSample S q d T) ≤ d * len (t.generic T) := by
  refine rank_iSup_le (sq_module_mono_low q d h) (fun w => (tape_slope_generic t hreg h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (sq_module_mono_low q d h (show w ≤ v + d by linarith))).trans ?_
  rw [sq_len_low S q hd T rfl]
  exact sub_le_sub_left (len_mono ((Stage.Obj.Hom.gc ..).mp (sq_module_pow h q hd le_rfl))) _

theorem tape_len_sat_le (t : Tape S) (hreg : RegisterOk t) (X : t.Cut) {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) ≤ w * len X :=
  (tape_len_le_generic t hreg (tape_sat_module t X) hw).trans
    (mul_le_mul_of_nonneg_left (len_mono (tape_generic_sat_le t hreg X)) hw)

theorem tape_len_sat_cheap (t : Tape S) (hreg : RegisterOk t) {X : t.Cut} (hX : t.Cheap X)
    {w : ℝ} (hw : 0 ≤ w) : len (t.sat X w) = w * len X := by
  obtain ⟨⟨c, hc⟩, hht⟩ := hX
  have hle : w * len X - len (t.sat X w) ≤ 0 := by
    rw [← hht]
    exact le_ciSup ⟨c, Set.forall_mem_range.mpr fun u => by have := hc u; linarith⟩ w
  exact (tape_len_sat_le t hreg X hw).antisymm (by linarith)

theorem tape_small_adm (t : Tape S) {X : t.Cut} (hX : t.Small X) : t.Adm X := subset_closure hX

end SquareMod

end Conjectures.Bsd.ShaAvTapeP457RegColors
