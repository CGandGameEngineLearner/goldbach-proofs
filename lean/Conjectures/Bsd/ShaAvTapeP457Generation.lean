import Conjectures.Bsd.ClosureShaAvTapeV1
import Conjectures.Bsd.ShaAvTapeP457Generation.LowBase
import Conjectures.Bsd.ShaAvTapeP457Generation.OpSplit

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Generation

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvTapeV1
open OAI.NumberTheory.ShaFiniteness.Tape (Slope)

section ModuleHelpers
open Stage.Obj
variable {D : Script} {S : Square D}

private theorem sq_module_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply, iSup_apply, hom_map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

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
  exact (sq_len_radix S q hv hw (rfl : v + w = v + w) (T v) (T w)).symm.le.trans
    (len_mono (sup_le h1 h2))

private theorem sq_map_le_gen (S : Square D) (T : S.Sections) (s : ℝ) {f : D.R}
    (hf : Op.Good D.n f) (hsc : OpScalar f) {w : ℝ} (hw : s + Op.cost D.n f ≤ w) :
    (S.send f s w).map (T s) ≤ S.gen T s w :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hsc (le_iSup_of_le hw le_rfl)))

private theorem sq_gen_le_iff (S : Square D) (T : S.Sections) (s w : ℝ) (U : (S.V w).obj.Cut) :
    S.gen T s w ≤ U ↔ ∀ {f : D.R}, Op.Good D.n f → OpScalar f → s + Op.cost D.n f ≤ w →
      (S.send f s w).map (T s) ≤ U :=
  ⟨fun H _ hf hsc hw => (sq_map_le_gen S T s hf hsc hw).trans H,
   fun H => iSup_le fun _ => iSup_le fun hf => iSup_le fun hsc => iSup_le fun hw => H hf hsc hw⟩

private theorem sq_module_gen (S : Square D) (T : S.Sections) (s : ℝ) : S.Module (S.gen T s) := by
  intro g hg hsc v w hw
  refine ((S.send g v w).gc _ _).mpr ?_
  rw [sq_gen_le_iff]
  intro f hf fsc hv
  refine ((S.send g v w).gc _ _).mp ?_
  rw [← Hom.comp_map, ← cab_send_mul S.toCabinet hg hf hw hv]
  exact sq_map_le_gen S T s (op_good_mul hg hf).1 (script_scalar_mul hsc fsc)
    (script_wc_mul hg hf hw hv)

private theorem sq_gen_le {T : S.Sections} (h : S.Module T) (s : ℝ) : S.gen T s ≤ T :=
  fun _ => (sq_gen_le_iff S T s _ _).mpr fun hf hsc hw => h hf hsc hw

private theorem sq_gen_self {T : S.Sections} (h : S.Module T) (s : ℝ) : S.gen T s s = T s := by
  apply le_antisymm (sq_gen_le h s s)
  have h1 := sq_map_le_gen S T s (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D)
    (script_wc_one (le_rfl : s ≤ s))
  rwa [cab_send_one_self, hom_one_map] at h1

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

end ModuleHelpers

section GenSplit
open Stage.Obj
variable {D : Script} (S : Square D) {s w d e : ℝ}

private theorem gen_pair (T : S.Sections) {p q : D.R}
    (hp : Op.Good D.n p) (hq : Op.Good D.n q) (sp : OpScalar p) (sq : OpScalar q)
    (wp : (s + d) + Op.cost D.n p ≤ w) (wq : (s + e) + Op.cost D.n q ≤ w)
    (hl : w ≤ s + d + e)
    (h : ∀ f : D.R, Op.Good D.n f → Op.cost D.n f ≤ d + e →
      ∃ g r : D.R, f = p * g + q * r ∧ Op.Good D.n g ∧ Op.Good D.n r ∧
        Op.cost D.n g ≤ d ∧ Op.cost D.n r ≤ e ∧
        (OpScalar f → OpScalar g) ∧ (OpScalar f → OpScalar r)) :
    S.gen T s w =
      (S.send p (s + d) w).map (S.gen T s (s + d)) ⊔
      (S.send q (s + e) w).map (S.gen T s (s + e)) := by
  refine le_antisymm ((sq_gen_le_iff S T s w _).mpr ?_)
    (sup_le (sq_module_gen S T s hp sp wp) (sq_module_gen S T s hq sq wq))
  intro f hf sc hw
  obtain ⟨g, r, hf', hg, hr, wg, wr, lg, lr⟩ := h f hf (by linarith)
  have sg : s + Op.cost D.n g ≤ s + d := by linarith
  have sr : s + Op.cost D.n r ≤ s + e := by linarith
  rw [hf',
    cab_send_add S.toCabinet (op_good_mul hp hg).1 (op_good_mul hq hr).1
      (script_wc_mul hp hg wp sg) (script_wc_mul hq hr wq sr),
    cab_send_mul S.toCabinet hp hg wp sg,
    cab_send_mul S.toCabinet hq hr wq sr]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
  rw [Hom.add_apply]
  have h1 : ((S.send p (s + d) w).comp (S.send g s (s + d))) x ∈
      (S.send p (s + d) w).map (S.gen T s (s + d)) :=
    Hom.mem_map.mpr ⟨(S.send g s (s + d)) x,
      sq_map_le_gen S T s hg (lg sc) sg (Hom.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  have h2 : ((S.send q (s + e) w).comp (S.send r s (s + e))) x ∈
      (S.send q (s + e) w).map (S.gen T s (s + e)) :=
    Hom.mem_map.mpr ⟨(S.send r s (s + e)) x,
      sq_map_le_gen S T s hr (lr sc) sr (Hom.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  let L := (S.send p (s + d) w).map (S.gen T s (s + d))
  let R := (S.send q (s + e) w).map (S.gen T s (s + e))
  exact (L ⊔ R).add_mem ((le_sup_left : L ≤ L ⊔ R) h1) ((le_sup_right : R ≤ L ⊔ R) h2)

private theorem gen_radix (T : S.Sections) (q : Nat.Primes) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : w = s + d + e) :
    S.gen T s w =
      (S.send 1 (s + d) w).map (S.gen T s (s + d)) ⊔
      (S.send (scriptPow D q d) (s + e) w).map (S.gen T s (s + e)) :=
  gen_pair S T (op_good_one (Fits.large D.S (n := D.n))).1 (op_good_qpow q hd).1
    (script_scalar_one D) (script_scalar_pow D q d)
    (script_wc_one (by linarith)) (script_wc_pow q hd (by linarith)) hw.le
    fun _ hf hc => by
      simpa only [one_mul] using op_good_radix hf q hd he hc

private theorem gen_pair_pow (T : S.Sections) {p q : Nat.Primes} (hp : p ≠ q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hw : w = s + d + e) :
    S.gen T s w =
      (S.send (scriptPow D q e) (s + d) w).map (S.gen T s (s + d)) ⊔
      (S.send (scriptPow D p d) (s + e) w).map (S.gen T s (s + e)) :=
  gen_pair S T (op_good_qpow q he).1 (op_good_qpow p hd).1
    (script_scalar_pow D q e) (script_scalar_pow D p d)
    (script_wc_pow q he hw.ge) (script_wc_pow p hd (by linarith)) hw.le
    fun _ hf hc => op_good_split hf hp hd he hc

private theorem gen_cover' {T : S.Sections} (hT : S.Module T) {p q : Nat.Primes} (hp : p ≠ q)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n + 1 : ℝ) * δ) :
    S.gen T s w ≤ ⨆ i : Fin (n + 1),
      (S.send (scriptPow D p (i.val * δ) * scriptPow D q ((n - (i.val : ℝ)) * δ)) (s + δ) w).map (T (s + δ)) := by
  induction n generalizing w with
  | zero =>
    have hw' : w = s + δ := by simpa using hw
    rw [hw']
    refine le_iSup_of_le 0 ?_
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, script_pow_zero, one_mul,
      cab_send_one_self, hom_one_map]
    exact sq_gen_le hT s (s + δ)
  | succ n ih =>
    have ww : w = s + δ + (n + 1 : ℝ) * δ := by rw [hw, Nat.cast_succ]; ring
    rw [gen_pair_pow S T hp hδ (by positivity) ww]
    apply sup_le
    · refine le_iSup_of_le 0 ?_
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, script_pow_zero, one_mul,
        Nat.cast_succ, sub_zero]
      exact Hom.map_mono _ (sq_gen_le hT s (s + δ))
    · refine (Hom.map_mono _ (ih rfl)).trans ?_
      rw [hom_map_iSup]
      refine iSup_le fun i => le_iSup_of_le i.succ ?_
      let a := (i.val : ℝ) * δ
      let b := ((n : ℝ) - (i.val : ℝ)) * δ
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)) hδ
      have hre : s + δ + Op.cost D.n (scriptPow D p a * scriptPow D q b) ≤ s + (n + 1 : ℝ) * δ := by
        have hh := (op_good_mul (S := D.S) (K := D.K) (G := Gate) (n := D.n) (op_good_qpow p ha).1 (op_good_qpow q hb).1).2
        rw [op_cost_qpow p ha, op_cost_qpow q hb] at hh
        rw [show s + (n + 1 : ℝ) * δ = s + δ + (a + b) by dsimp [a, b]; ring]
        exact (add_le_add_right hh _).trans_eq (by ring)
      have hc := cab_send_mul S.toCabinet (f := scriptPow D p δ) (g := scriptPow D p a * scriptPow D q b)
        (op_good_qpow p hδ).1 (op_good_mul (op_good_qpow p ha).1 (op_good_qpow q hb).1).1
        (script_wc_pow p hδ (show s + (n + 1 : ℝ) * δ + δ ≤ w by linarith)) hre
      rw [← Hom.comp_map, ← hc, ← mul_assoc, ← script_pow_add,
        show δ + a = (i.succ.val : ℝ) * δ by simp [a, add_mul, add_comm],
        show ((n + 1 : ℕ) - (i.succ.val : ℝ)) * δ = b by simp [b]]

end GenSplit

section OverlapHelpers
open Stage.Obj
variable {D : Script} (S : Square D) (q : Nat.Primes) {d v w s x y z : ℝ}

private theorem sqLow_pow_ker (hd : 0 ≤ d) (h : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).range ≤ (sqLow S q d w).ker := by
  rw [sqLow_ker S q hd,
    ← cab_send_comp_one S.toCabinet (f := scriptPow D q d) (op_good_qpow q hd).1
      (script_wc_pow q hd (show w - d + d ≤ w by linarith))
      (show v ≤ w - d by linarith)]
  rw [← Hom.map_top, Hom.comp_map]
  exact Hom.map_le_range ..

private theorem sq_overlap (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z)
    (U : (S.V x).obj.Cut) (V : (S.V y).obj.Cut) :
    (S.send 1 x z).map U ⊓ (S.send (scriptPow D q d) y z).map V =
      (S.send (scriptPow D q d) s z).map
        ((S.send (scriptPow D q d) s x).comap U ⊓ (S.send 1 s y).comap V) := by
  have hx : x ≤ z := by linarith
  have e := cab_one_comp_send S.toCabinet (f := scriptPow D q d) (op_good_qpow q hd).1 hx
    (script_wc_pow q hd hs.le)
  have h : (S.send 1 x z).map U ⊓ (S.send (scriptPow D q d) y z).map V ≤
      (S.send (scriptPow D q d) s z).range := by
    have hh : (S.send 1 x z).comap (sqLow S q d z).ker =
        (S.send (scriptPow D q d) s x).range := by
      have hk : (sqLow S q d x).ker = (S.send (scriptPow D q d) s x).range := by
        rw [sqLow_ker S q hd, show x - d = s by linarith]
      rw [← hk, ← sqLow_prefix S q d hx]
      rfl
    refine (inf_le_inf (Hom.map_le_range ..)
      ((Hom.map_le_range ..).trans (sqLow_pow_ker S q hd hz))).trans ?_
    rw [← Hom.map_comap, hh, ← Hom.map_top, ← Hom.comp_map, e, Hom.map_top]
  rw [← inf_eq_right.mpr h, ← Hom.map_comap, Hom.comap_inf]
  congr 1
  congr 1
  · rw [← e, Hom.comp_comap, Hom.comap_map_of_injective (cab_send_one_inj S.toCabinet hx)]
  · rw [← cab_send_comp_one S.toCabinet (f := scriptPow D q d) (op_good_qpow q hd).1
        (script_wc_pow q hd hz) hy,
      Hom.comp_comap, Hom.comap_map_of_injective (cab_send_pow_inj S.toCabinet q hd hz)]

private theorem sq_overlap_sections {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z) :
    (S.send 1 x z).map (T x) ⊓ (S.send (scriptPow D q d) y z).map (T y) =
      (S.send (scriptPow D q d) s z).map (T s) := by
  rw [sq_overlap S q hd hs hy hz, hp hy, inf_eq_right.mpr]
  exact ((S.send (scriptPow D q d) s x).gc _ _).mp (sq_mod_pow h q hd hs.le)

private theorem sq_len_overlap_sections {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z) :
    len ((S.send 1 x z).map (T x) ⊓ (S.send (scriptPow D q d) y z).map (T y)) =
      len (T s) := by
  rw [sq_overlap_sections S q h hp hd hs hy hz,
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd (by linarith))]

end OverlapHelpers

section GenerationProof
open Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S) (hr : RegisterOk t)
include hr

private theorem take_mono' : Monotone t.take :=
  fun _ _ h => inf_eq_left.mp (by rw [← hr.take_inf, inf_eq_left.mpr h])

private theorem generic_mono' : Monotone t.generic :=
  fun _ _ h => take_mono' t hr (fun _ => Hom.map_mono _ (h _))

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

private theorem generic_prefix' {T : S.Sections} {c : ℝ} (h : S.Module T) (hc : 0 ≤ c) :
    t.generic (sqForward S 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact generic_mono' t hr fun _ => sq_mod_one h (sub_le_self _ hc)
  · apply len_generic_of_slope' t hr
    have e : (fun w => len (sqForward S 1 c T w)) = fun w => len (T (w - c)) :=
      funext fun _ => Hom.len_map_of_injective (cab_send_one_inj S.toCabinet (sub_le_self _ hc)) _
    rw [e]
    exact (slope_generic' t hr h).shift c

private theorem span_mono' {T : S.Sections} (h : S.Module T) : Monotone (t.span T) := by
  intro u v huv
  obtain ⟨c, hc, rfl⟩ := exists_nonneg_add_of_le huv
  unfold Tape.span
  rw [← generic_prefix' t hr (sq_module_gen S T u) hc]
  refine generic_mono' t hr ((sq_forward_gc S 1 c (S.gen T u) (S.gen T (u + c))).mpr ?_)
  intro w
  refine (sq_gen_le_iff S T u w _).mpr fun {f} hf hsc hw => ?_
  unfold sqBackward
  refine ((S.send 1 w (w + c)).gc _ _).mp ?_
  rw [← Hom.comp_map, cab_one_comp_send S.toCabinet hf (by linarith) hw]
  have h1 : (S.send 1 u (u + c)).map (T u) ≤ T (u + c) := sq_mod_one h (by linarith)
  calc (S.send f u (w + c)).map (T u)
      = ((S.send f (u + c) (w + c)).comp (S.send 1 u (u + c))).map (T u) := by
          rw [cab_send_comp_one S.toCabinet hf (by linarith) (by linarith)]
    _ = (S.send f (u + c) (w + c)).map ((S.send 1 u (u + c)).map (T u)) := Hom.comp_map ..
    _ ≤ (S.send f (u + c) (w + c)).map (T (u + c)) := Hom.map_mono _ h1
    _ ≤ S.gen T (u + c) (w + c) := sq_map_le_gen S T (u + c) hf hsc (by linarith)

omit hr in
private theorem gen_overlap {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (q : Nat.Primes) {s d w : ℝ} (hd : 0 ≤ d) (hw : s ≤ w) :
    (S.send 1 (s + d) (w + d)).map (S.gen T s (s + d)) ⊓
      (S.send (scriptPow D q d) w (w + d)).map (S.gen T s w) =
    (S.send (scriptPow D q d) s (w + d)).map (T s) := by
  rw [sq_overlap S q hd rfl hw le_rfl]
  congr 1
  apply le_antisymm
  · exact inf_le_right.trans ((Hom.comap_mono _ (sq_gen_le h s w)).trans_eq (hp hw))
  · rw [le_inf_iff, ← Hom.gc, ← Hom.gc]
    exact ⟨sq_map_le_gen S T s (op_good_qpow q hd).1 (script_scalar_pow D q d)
        (script_wc_pow q hd le_rfl),
      sq_map_le_gen S T s (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D)
        (script_wc_one hw)⟩

omit hr in
private theorem len_gen_add {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    {s d w : ℝ} (hd : 0 ≤ d) (hw : s ≤ w) :
    len (T s) + len (S.gen T s (w + d)) = len (S.gen T s (s + d)) + len (S.gen T s w) := by
  obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hw
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have l := len_val ((S.send 1 (s + d) (s + e + d)).map (S.gen T s (s + d)))
    ((S.send (scriptPow D q d) (s + e) (s + e + d)).map (S.gen T s (s + e)))
  have hw' : s + d ≤ s + e + d := add_le_add_left hw d
  rw [gen_overlap h hp q hd hw,
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd hw'),
    ← gen_radix S T q hd he (show s + e + d = s + d + e by ring),
    Hom.len_map_of_injective (cab_send_one_inj S.toCabinet hw'),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd le_rfl)] at l
  exact l

private theorem len_gen' {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    {s w : ℝ} (hw : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s) := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hw
  rw [add_sub_cancel_left, ← sub_eq_iff_eq_add']
  have k := slope_generic' t hr (sq_module_gen S T s)
  apply le_antisymm
  · exact k.lower hd ((eventually_ge_atTop s).mono fun x hx => by
      linarith [len_gen_add h hp hd hx])
  · exact k.upper hd ((eventually_ge_atTop s).mono fun x hx => by
      linarith [len_gen_add h hp hd hx])

private theorem len_support' {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (s w : ℝ) :
    len (T s) + (w - s) * len (t.span T s) ≤ len (T w) := by
  rcases le_total s w with hw | hw
  · rw [← len_gen' t hr h hp hw]
    exact len_mono (sq_gen_le h s w)
  let d := s - w
  have hd : 0 ≤ d := sub_nonneg.mpr hw
  have hs' : s ≤ s + d := by linarith
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have l := len_val ((S.send 1 s (s + d)).map (T s))
    ((S.send (scriptPow D q d) s (s + d)).map (T s))
  rw [sq_len_overlap_sections S q h hp hd (add_sub_cancel w s) hw le_rfl,
    Hom.len_map_of_injective (cab_send_one_inj S.toCabinet hs'),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd le_rfl)] at l
  have m := len_mono (sup_le
    (sq_map_le_gen S T s (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D)
      (script_wc_one hs'))
    (sq_map_le_gen S T s (op_good_qpow q hd).1 (script_scalar_pow D q d)
      (script_wc_pow q hd le_rfl)))
  rw [len_gen' t hr h hp hs'] at m
  dsimp only [d] at l m
  change len (T w) + len ((S.send 1 s (s + (s - w))).map (T s) ⊔ (S.send (Op.qpow D.n q (s - w)) s (s + (s - w))).map (T s)) = _ at l
  linarith

end GenerationProof

theorem generationProof : Conjectures.Bsd.ShaAvTapeV1.BlockTape3Generation :=
  ⟨fun {_D} S t hr _ =>
    { module_gen := sq_module_gen S
      gen_le := fun h s => sq_gen_le h s
      gen_self := fun h s => sq_gen_self h s
      len_gen := fun h hp _ _ hw => len_gen' t hr h hp hw
      len_support := fun h hp s w => len_support' t hr h hp s w
      span_mono := fun h => span_mono' t hr h
      gen_cover := fun h _ _ hp _ _ _ hd n hw => gen_cover' S h hp hd n hw }⟩

end Conjectures.Bsd.ShaAvTapeP457Generation

/-- Main theorem for `L-bsd-sha-av-tape-p457-generation` (`BlockTape3Generation`). -/
theorem Conjectures.Bsd.ShaAvTapeP457Generation :
    Conjectures.Bsd.ShaAvTapeV1.BlockTape3Generation :=
  Conjectures.Bsd.ShaAvTapeP457Generation.generationProof
