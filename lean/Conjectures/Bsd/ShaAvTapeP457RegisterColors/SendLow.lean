import Conjectures.Bsd.ShaAvTapeP457RegisterColors.OpProps

/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# Sending sections between widths & low digit projections

Pure-germ port of:
  - `OAI.NumberTheory.ShaFiniteness.FoldedSq.Send`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Low`
  - `OAI.NumberTheory.ShaFiniteness.Tape.LowAct`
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

/-! ## `BAction` helpers -/

theorem baction_vert_one {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V) :
    P.vert 1 = Stage.Obj.id V := P.act_one

theorem baction_vert_add {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f + g) = P.vert f + P.vert g :=
  P.act_add (fun _ => hf) (fun _ => hg)

theorem baction_vert_mul {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f * g) = (P.vert f).comp (P.vert g) :=
  P.act_mul (fun _ => hf) (fun _ => hg)

theorem hom_bijective_of_comp {C : Stage} {X Y : C.Obj}
    {f : Stage.Obj.Hom X Y} {g : Stage.Obj.Hom Y X}
    (h1 : g.comp f = Stage.Obj.id X) (h2 : f.comp g = Stage.Obj.id Y) :
    Bijective f :=
  ⟨fun x y h => by
      have := congrArg g h
      rw [← Stage.Obj.Hom.comp_apply, ← Stage.Obj.Hom.comp_apply, h1] at this
      exact this,
   fun y => ⟨g y, by rw [← Stage.Obj.Hom.comp_apply, h2]; rfl⟩⟩

theorem hom_surjective_of_injective {C : Stage} [C.Full] {X Y : C.Obj}
    {f : Stage.Obj.Hom X Y} (hi : Injective f) (hv : X.vol = Y.vol) :
    Surjective f :=
  Stage.Obj.Hom.range_eq_top.mp (eq_of_len_eq le_top (by
    rw [← Stage.Obj.Hom.map_top, Stage.Obj.Hom.len_map_of_injective hi]
    exact (len_top (L := X.Cut)).trans (hv.trans (len_top (L := Y.Cut)).symm)))

theorem wc_semistable_mass {D : Script} {W : WC (scriptWt D)} {A : W.Bundle}
    (h : A.Semistable) : A.mass = 0 :=
  WC.Bundle.price_eq A h.top

theorem baction_vert_scalar_bijective {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    Bijective (P.vert f) := by
  obtain ⟨g, hg, -, l, r⟩ := script_inverse_scalar hf hsc hne
  refine hom_bijective_of_comp (g := P.vert g) ?_ ?_
  · rw [← baction_vert_mul P hg hf, l, baction_vert_one]
  · rw [← baction_vert_mul P hf hg, r, baction_vert_one]

theorem baction_vert_pow_bijective {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    (q : Nat.Primes) (d : ℝ) : Bijective (P.vert (scriptPow D q d)) :=
  baction_vert_scalar_bijective P (op_rat_qpow q d) ⟨_, rfl⟩ (scriptPow_ne_zero_eq q d)

theorem baction_vert_pow_commute {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f : D.R} (hf : Op.Rat D.n f) (q : Nat.Primes) (d : ℝ) :
    Commute (P.vert (scriptPow D q d)) (P.vert f) := by
  change (P.vert (scriptPow D q d)).comp (P.vert f) = (P.vert f).comp (P.vert (scriptPow D q d))
  rw [← baction_vert_mul P (op_rat_qpow q d) hf, ← baction_vert_mul P hf (op_rat_qpow q d),
    (scriptPow_commute_eq q d f).eq]

/-! ## `Stamp.long` width & `Cabinet` / `Square` send lemmas -/

theorem stamp_long_width (n : ℕ) : (Stamp.long n).width = (n : ℝ) + 1 := by
  unfold Stamp.width Stamp.long Band.ell
  simp only [div_one, Real.log_exp]
  ring

theorem cab_long_width {D : Script} (C : Cabinet D) (n : ℕ) :
    (C.long n).val.width = (n : ℝ) + 1 :=
  stamp_long_width n

theorem cab_exists_long {D : Script} (C : Cabinet D) (w : ℝ) :
    ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by rw [cab_long_width]; linarith⟩

theorem cab_ev_ext {D : Script} (C : Cabinet D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

theorem cab_ev_send_apply {D : Script} (C : Cabinet D) (s : C.menu) {f : D.R} {v w : ℝ}
    (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem cab_send_zero {D : Script} (C : Cabinet D) {v w : ℝ} (hw : v ≤ w) :
    C.send 0 v w = 0 :=
  Stage.Obj.Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s op_good_zero (by rwa [op_cost_zero, add_zero])]
    have hz : (C.slot s).vert 0 = 0 := by
      have h0 := baction_vert_add (C.slot s).toBAction op_rat_zero op_rat_zero
      rw [add_zero] at h0
      exact Stage.Obj.Hom.ext fun x => by
        have hx := DFunLike.congr_fun h0 x
        rw [Stage.Obj.Hom.add_apply] at hx
        exact (add_left_cancel ((add_zero _).trans hx)).symm
    rw [hz, Stage.Obj.Hom.zero_apply]
    exact (map_zero (C.ev s w)).symm

theorem cab_send_add {D : Script} (C : Cabinet D) {f g : D.R} {v w : ℝ}
    (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (h : v + Op.cost D.n f ≤ w) (k : v + Op.cost D.n g ≤ w) :
    C.send (f + g) v w = C.send f v w + C.send g v w :=
  Stage.Obj.Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_add hf hg) (script_wc_add hf hg h k),
      Stage.Obj.Hom.add_apply, map_add,
      cab_ev_send_apply C s hf h, cab_ev_send_apply C s hg k,
      baction_vert_add (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_mul {D : Script} (C : Cabinet D) {f g : D.R} {u v w : ℝ}
    (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Stage.Obj.Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg) (script_wc_mul hf hg hv hu),
      Stage.Obj.Hom.comp_apply,
      cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_comm {D : Script} (C : Cabinet D) {f g : D.R} {u v v' w : ℝ}
    (hf : Op.Good D.n f) (hg : Op.Good D.n g) (hc : Commute f g)
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v)
    (hv' : v' + Op.cost D.n g ≤ w) (hu' : u + Op.cost D.n f ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← cab_send_mul C hf hg hv hu, ← cab_send_mul C hg hf hv' hu', hc.eq]

theorem cab_send_inj_of {D : Script} (C : Cabinet D) {f : D.R} {v w : ℝ}
    (hf : Op.Good D.n f) (hi : ∀ s, Injective ((C.slot s).vert f))
    (hw : v + Op.cost D.n f ≤ w) : Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

theorem cab_send_pow_inj {D : Script} (C : Cabinet D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) : Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd)
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

theorem cab_ev_send_one {D : Script} (C : Cabinet D) (s : C.menu) {v w : ℝ} (hw : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s op_good_one (script_wc_one hw), baction_vert_one]
  rfl

theorem cab_send_one_inj {D : Script} (C : Cabinet D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C op_good_one
    (fun s => by rw [baction_vert_one]; exact injective_id) (script_wc_one hw)

theorem cab_send_one_self {D : Script} (C : Cabinet D) (w : ℝ) : C.send 1 w w = 1 :=
  Stage.Obj.Hom.ext fun x => cab_ev_ext C fun s =>
    DFunLike.congr_fun (cab_ev_send_one C s le_rfl) x

theorem cab_send_comp_one {D : Script} (C : Cabinet D) {f : D.R} {u v w : ℝ}
    (hf : Op.Good D.n f) (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf op_good_one hv (script_wc_one hu), mul_one]

theorem cab_one_comp_send {D : Script} (C : Cabinet D) {f : D.R} {u v w : ℝ}
    (hf : Op.Good D.n f) (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C op_good_one hf (script_wc_one hv) hu, one_mul]

theorem cab_send_one_trans {D : Script} (C : Cabinet D) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  cab_send_comp_one C op_good_one (script_wc_one hv) hu

theorem cab_ev_surjective_mono {D : Script} (C : Cabinet D) (s : C.menu) {v w : ℝ}
    (hw : v ≤ w) (h : Surjective (C.ev s v)) : Surjective (C.ev s w) := by
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨_, DFunLike.congr_fun (cab_ev_send_one C s hw) x⟩

theorem cab_subsingleton_V {D : Script} (C : Cabinet D) {w : ℝ} (hw : w ≤ 0) :
    Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2, Nat.prime_two⟩ le_rfl le_rfl (add_zero (0 : ℝ)).symm
  have hzpow : scriptPow D ⟨2, Nat.prime_two⟩ 0 = (1 : D.R) := scriptPow_zero_eq ⟨2, Nat.prime_two⟩
  rw [hzpow, cab_send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Stage.Obj.Cut.mem_bot.mp (by rw [← h]; exact Stage.Obj.Hom.mem_range.mpr ⟨x, rfl⟩)
  exact ⟨fun _ _ => cab_send_one_inj C hw ((z _).trans (z _).symm)⟩

theorem cab_bot_V {D : Script} (C : Cabinet D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) :
    U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Stage.Obj.Cut.mem_bot.mpr ((cab_subsingleton_V C hw).elim ..))

theorem cab_zero_len_V {D : Script} (C : Cabinet D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) :
    len U = 0 := by
  rw [cab_bot_V C hw U, Stage.Obj.Cut.len_bot]

theorem sq_V_vol_eq {D : Script} (S : Square D) {w : ℝ} (hw : 0 ≤ w) :
    (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem sq_V_len_le {D : Script} (S : Square D) {w : ℝ} (hw : 0 ≤ w) (U : (S.V w).obj.Cut) :
    len U ≤ w :=
  U.len_le_vol.trans_eq (sq_V_vol_eq S hw)

theorem sq_ev_bijective {D : Script} (S : Square D) (s : S.menu) :
    Bijective (S.ev s s.val.width) :=
  ⟨S.inj s le_rfl, hom_surjective_of_injective (S.inj s le_rfl)
    ((sq_V_vol_eq S (mul_pos s.val.t_pos s.val.toBand.ell_pos).le).trans (S.slot_vol s).symm)⟩

theorem sq_ev_surjective {D : Script} (S : Square D) (s : S.menu) {w : ℝ}
    (hw : s.val.width ≤ w) : Surjective (S.ev s w) :=
  cab_ev_surjective_mono S.toCabinet s hw (sq_ev_bijective S s).2

theorem sq_ev_long {D : Script} (S : Square D) (n : ℕ) :
    Bijective (S.ev (S.long n) ((n : ℝ) + 1)) := by
  have h := sq_ev_bijective S (S.long n)
  rwa [cab_long_width] at h

theorem sq_radix_sup {D : Script} (S : Square D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (scriptPow D q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (scriptPow D q d) v w).range
  rw [S.radix q hd hv hw, Stage.Obj.Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [len_top, show total (S.V w).obj.Cut = (S.V w).obj.vol from rfl, sq_V_vol_eq S (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Stage.Obj.Hom.map_top, Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinet (by linarith)),
      len_top, show total (S.V d).obj.Cut = (S.V d).obj.vol from rfl, sq_V_vol_eq S hd]
  have b : len (S.send (scriptPow D q d) v w).range = v := by
    rw [← Stage.Obj.Hom.map_top, Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd (by linarith)),
      len_top, show total (S.V v).obj.Cut = (S.V v).obj.vol from rfl, sq_V_vol_eq S hv]
  linarith

/-! ## `Tape.Low`: front projection for a radix -/

theorem sq_split_two {D : Script} (S : Square D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (scriptPow D q d) (w - d) w b = x := by
  have e := sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Stage.Obj.Cut.mem_top
  rw [← e] at hx
  obtain ⟨_, ha, _, hb, h⟩ := Stage.Obj.Cut.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Stage.Obj.Hom.mem_range.mp ha
  obtain ⟨b, rfl⟩ := Stage.Obj.Hom.mem_range.mp hb
  exact ⟨a, b, h⟩

theorem sq_split_radix {D : Script} (S : Square D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ v ≤ d, v ≤ w ∧ ∃ a b, S.send 1 v w a + S.send (scriptPow D q d) (w - d) w b = x := by
  rcases le_total d w with h | h
  · exact ⟨_, le_rfl, h, sq_split_two S q hd h x⟩
  · exact ⟨w, h, le_rfl, x, 0, by rw [cab_send_one_self, map_zero, add_zero]; rfl⟩

theorem sq_eq_radix {D : Script} (S : Square D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : Stage.Obj.Hom (S.V w).obj Z}
    (l : ∀ v, v ≤ d → v ≤ w → f.comp (S.send 1 v w) = g.comp (S.send 1 v w))
    (r : ∀ v, v + d ≤ w →
      f.comp (S.send (scriptPow D q d) v w) = g.comp (S.send (scriptPow D q d) v w)) :
    f = g := by
  apply Stage.Obj.Hom.ext
  intro x
  obtain ⟨v, hv, hw, a, b, rfl⟩ := sq_split_radix S q hd x
  rw [map_add, map_add, ← Stage.Obj.Hom.comp_apply, l v hv hw,
    ← Stage.Obj.Hom.comp_apply f, r _ (sub_add_cancel _ _).le]
  rfl

theorem sq_low_long {D : Script} (S : Square D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (scriptPow D q d) (w - d) w) = 0 := by
  let F := (S.send 1 d w).comp (Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj) +
    (S.send (scriptPow D q d) (w - d) w).comp (Stage.Obj.snd (S.V d).obj (S.V (w - d)).obj)
  have hi : ((S.V d).prod (S.V (w - d))).Integral (S.V w) F :=
    wc_integral_add
      (wc_integral_comp (S.send_integral op_good_one (script_wc_one hw)) (wc_integral_fst ..))
      (wc_integral_comp (S.send_integral (op_good_qpow q hd)
        (script_wc_pow q hd (sub_add_cancel _ _).le)) (wc_integral_snd ..))
  have hs : Surjective F := fun x => by
    obtain ⟨a, b, h⟩ := sq_split_two S q hd hw x
    exact ⟨(a, b), h⟩
  have hj : Injective F := by
    have h := F.rank ⊤
    rw [Stage.Obj.Hom.map_top, Stage.Obj.Hom.range_eq_top.mpr hs, top_inf_eq,
      len_top, len_top,
      show total (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj).Cut =
        (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj).vol from rfl,
      Stage.Obj.vol_prod,
      show total (S.V w).obj.Cut = (S.V w).obj.vol from rfl,
      sq_V_vol_eq S hd, sq_V_vol_eq S (sub_nonneg.mpr hw), sq_V_vol_eq S (hd.trans hw)] at h
    exact Stage.Obj.Hom.ker_eq_bot.mp (len_eq_zero.mp (by linarith))
  let e : Stage.Obj.Iso (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj := ⟨F, hj, hs⟩
  refine ⟨(Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj).comp e.symm.hom,
    wc_integral_comp (wc_integral_fst ..) (wc_integral_inverse hi e.symm_apply_apply
      e.apply_symm_apply ?_), ?_, ?_⟩
  · rw [wc_semistable_mass (wc_semistable_prod (S.neutral d) (S.neutral (w - d))),
      wc_semistable_mass (S.neutral w)]
  · exact Stage.Obj.Hom.ext fun a => by
      have h : e (a, 0) = S.send 1 d w a := by
        change F (a, 0) = _
        rw [Stage.Obj.Hom.add_apply, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply]
        change S.send 1 d w a + S.send (scriptPow D q d) (w - d) w 0 = _
        rw [map_zero, add_zero]
      rw [Stage.Obj.Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)
  · exact Stage.Obj.Hom.ext fun b => by
      have h : e (0, b) = S.send (scriptPow D q d) (w - d) w b := by
        change F (0, b) = _
        rw [Stage.Obj.Hom.add_apply, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply]
        change S.send 1 d w 0 + S.send (scriptPow D q d) (w - d) w b = _
        rw [map_zero, zero_add]
      rw [Stage.Obj.Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)

theorem sq_exists_low {D : Script} (S : Square D) (q : Nat.Primes) (d w : ℝ) :
    ∃ p, (S.V w).Integral (S.V d) p ∧
      (∀ v, v ≤ d → v ≤ w → p.comp (S.send 1 v w) = S.send 1 v d) ∧
      (∀ v, v + d ≤ w → p.comp (S.send (scriptPow D q d) v w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := cab_subsingleton_V S.toCabinet h
    exact ⟨0, wc_integral_zero ..,
      fun _ _ _ => Stage.Obj.Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Stage.Obj.Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h | h
  · refine ⟨_, S.send_integral op_good_one (script_wc_one h),
      fun _ _ hv => cab_send_one_trans S.toCabinet hv h,
      fun v hv => Stage.Obj.Hom.ext fun x => ?_⟩
    rw [(cab_subsingleton_V S.toCabinet (show v ≤ 0 by linarith)).elim x 0, map_zero, map_zero]
  obtain ⟨p, hp, l, r⟩ := sq_low_long S q hd h
  refine ⟨p, hp, fun v hv _ => ?_, fun v hv => ?_⟩
  · rw [← cab_send_one_trans S.toCabinet hv h, ← Stage.Obj.Hom.assoc, l]; rfl
  · rw [← cab_send_comp_one S.toCabinet (op_good_qpow q hd)
      (script_wc_pow q hd (sub_add_cancel w d).le) (show v ≤ w - d by linarith),
      ← Stage.Obj.Hom.assoc, r, Stage.Obj.Hom.zero_comp]

def sqLow {D : Script} (S : Square D) (q : Nat.Primes) (d w : ℝ) :
    Stage.Obj.Hom (S.V w).obj (S.V d).obj :=
  (sq_exists_low S q d w).choose

theorem sq_low_integral {D : Script} (S : Square D) (q : Nat.Primes) (d w : ℝ) :
    (S.V w).Integral (S.V d) (sqLow S q d w) :=
  (sq_exists_low S q d w).choose_spec.1

theorem sq_low_left {D : Script} (S : Square D) (q : Nat.Primes) {d v w : ℝ}
    (hv : v ≤ d) (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = S.send 1 v d :=
  (sq_exists_low S q d w).choose_spec.2.1 _ hv hw

theorem sq_low_right {D : Script} (S : Square D) (q : Nat.Primes) {d v w : ℝ}
    (hw : v + d ≤ w) :
    (sqLow S q d w).comp (S.send (scriptPow D q d) v w) = 0 :=
  (sq_exists_low S q d w).choose_spec.2.2 _ hw

theorem sq_low_short {D : Script} (S : Square D) (q : Nat.Primes) {d w : ℝ} (hw : w ≤ d) :
    sqLow S q d w = S.send 1 w d := by
  have h := sq_low_left S q hw le_rfl
  rw [cab_send_one_self] at h
  exact (Stage.Obj.Hom.comp_id _).symm.trans h

theorem sq_low_self {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ) :
    sqLow S q d d = 1 := by
  rw [sq_low_short S q le_rfl, cab_send_one_self]

theorem sq_low_surjective {D : Script} (S : Square D) (q : Nat.Primes) {d w : ℝ} (hw : d ≤ w) :
    Surjective (sqLow S q d w) := by
  have h := sq_low_left S q le_rfl hw
  rw [cab_send_one_self] at h
  exact fun x => ⟨_, DFunLike.congr_fun h x⟩

theorem sq_low_prefix {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ) {v w : ℝ} (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = sqLow S q d v := by
  rcases le_total d 0 with h | hd
  · exact Stage.Obj.Hom.ext fun _ => (cab_subsingleton_V S.toCabinet h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Stage.Obj.Hom.assoc, cab_send_one_trans S.toCabinet hv hw,
      sq_low_left S q hu (hv.trans hw), sq_low_left S q hu hv]
  · rw [Stage.Obj.Hom.assoc, cab_one_comp_send S.toCabinet (op_good_qpow q hd) hw (script_wc_pow q hd hu),
      sq_low_right S q (hu.trans hw), sq_low_right S q hu]

theorem sq_low_ker {D : Script} (S : Square D) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (w : ℝ) :
    (sqLow S q d w).ker = (S.send (scriptPow D q d) (w - d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v, hv, hw, a, b, rfl⟩ := sq_split_radix S q hd x
    rw [Stage.Obj.Hom.mem_ker, map_add, ← Stage.Obj.Hom.comp_apply, sq_low_left S q hv hw,
      ← Stage.Obj.Hom.comp_apply (sqLow S q d w), sq_low_right S q (sub_add_cancel _ _).le,
      Stage.Obj.Hom.zero_apply, add_zero] at hx
    have : a = 0 := cab_send_one_inj S.toCabinet hv (hx.trans (map_zero _).symm)
    rw [this, map_zero, zero_add]
    exact Stage.Obj.Hom.mem_range.mpr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Stage.Obj.Hom.mem_range.mp hx
    exact Stage.Obj.Hom.mem_ker.mpr (DFunLike.congr_fun (sq_low_right S q (sub_add_cancel _ _).le) b)

/-! ## `Tape.LowAct`: vertical operators on low digits -/

def sqEmit {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ) (f : D.R) (w : ℝ) :
    Stage.Obj.Hom (S.V w).obj (S.V d).obj :=
  (sqLow S q d (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))

theorem sq_low_emit {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} {v w : ℝ} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = sqEmit S q d f v := by
  rw [sqEmit, ← sq_low_prefix S q d hw, Stage.Obj.Hom.assoc,
    cab_one_comp_send S.toCabinet hf hw le_rfl]

theorem sq_emit_prefix {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} {v w : ℝ} (hf : Op.Good D.n f) (hw : v ≤ w) :
    (sqEmit S q d f w).comp (S.send 1 v w) = sqEmit S q d f v := by
  rw [sqEmit, Stage.Obj.Hom.assoc, cab_send_comp_one S.toCabinet hf le_rfl hw,
    sq_low_emit S q d hf (by linarith)]

def sqLowAct {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ) (f : D.R) :
    Stage.Obj.Hom (S.V d).obj (S.V d).obj :=
  sqEmit S q d f d

theorem sq_low_send {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} {v w : ℝ} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = (sqLowAct S q d f).comp (sqLow S q d v) := by
  rcases le_total d 0 with h | hd
  · exact Stage.Obj.Hom.ext fun _ => (cab_subsingleton_V S.toCabinet h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [sq_low_emit S q d hf hw, sq_emit_prefix S q d hf hv, Stage.Obj.Hom.assoc,
      sq_low_left S q hu hv, sqLowAct, sq_emit_prefix S q d hf hu]
  · have hs : u + Op.cost D.n f + d ≤ w := by linarith
    rw [Stage.Obj.Hom.assoc (sqLowAct ..), sq_low_right S q hu, Stage.Obj.Hom.comp_zero,
      Stage.Obj.Hom.assoc,
      cab_send_comm S.toCabinet hf (op_good_qpow q hd) (scriptPow_commute_eq q d f).symm
        hw (script_wc_pow q hd hu) (script_wc_pow q hd hs) le_rfl,
      ← Stage.Obj.Hom.assoc, sq_low_right S q hs, Stage.Obj.Hom.zero_comp]

end Conjectures.Bsd.ShaAvTapeP457RegColors
