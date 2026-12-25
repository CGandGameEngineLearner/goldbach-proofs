import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpBase

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2

/-! ## Rank-lattice and Stage helpers -/

theorem rank_eq {L : Type*} [RankLat L] {X Y : L} (h : X ≤ Y) (k : len Y ≤ len X) : X = Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r : ℝ} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

section StageHelpers
open Stage Stage.Obj
variable {C : Stage} {X Y Z : C.Obj}

theorem hom_bijective_of_comp {f : Hom X Y} {g : Hom Y X}
    (hl : g.comp f = X.id) (hr : f.comp g = Y.id) : Bijective f :=
  ⟨fun a b h => by
      have := congrArg g h
      change (g.comp f) a = (g.comp f) b at this
      rw [hl] at this; exact this,
   fun y => ⟨g y, by change (f.comp g) y = y; rw [hr]; rfl⟩⟩

theorem hom_surjective_of_injective [C.Full] {f : Hom X Y} (hi : Injective f)
    (hv : X.vol = Y.vol) : Surjective f := by
  rw [← Hom.range_eq_top]
  apply eq_of_len_eq le_top
  rw [Stage.Obj.len_top, ← Hom.map_top, Hom.len_map_of_injective hi, Stage.Obj.len_top, hv]

theorem hom_map_iSup [C.Full] {ι : Sort*} (f : Hom X Y) (U : ι → X.Cut) :
    f.map (⨆ i, U i) = ⨆ i, f.map (U i) :=
  f.gc.l_iSup

theorem hom_comap_iInf [C.Full] {ι : Sort*} (f : Hom X Y) (V : ι → Y.Cut) :
    f.comap (⨅ i, V i) = ⨅ i, f.comap (V i) :=
  f.gc.u_iInf

theorem hom_map_inf_of_injective {f : Hom X Y} (hi : Injective f) (U V : X.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right))
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Hom.mem_map.mp hy.1
  obtain ⟨v, hv, e⟩ := Hom.mem_map.mp hy.2
  exact Hom.mem_map.mpr ⟨u, ⟨hu, (hi e) ▸ hv⟩, rfl⟩

theorem hom_isClosed_stable [C.Full] {X : C.Obj} (f : Hom X X) :
    IsClosed {U : X.Cut | f.map U ≤ U} := by
  have e : {U : X.Cut | f.map U ≤ U} = {U : X.Cut | AR.gap (f.map U) U ≤ 0} :=
    Set.ext fun U => by simp [AR.gap_eq_zero.symm, le_antisymm_iff, AR.gap_nonneg]
  rw [e]
  have hcont : Continuous (fun U : X.Cut => AR.gap (f.map U) U) := by
    have : (fun U : X.Cut => AR.gap (f.map U) U) = fun U => len (f.map U) - len (f.map U ⊓ U) :=
      funext fun U => AR.gap_eq (f.map U) U
    rw [this]
    exact (continuous_len.comp f.continuous_map).sub
      (continuous_len.comp (continuous_inf.comp (f.continuous_map.prodMk continuous_id)))
  exact isClosed_le hcont continuous_const

theorem hom_comp_add (f : Hom Y Z) (g h : Hom X Y) :
    f.comp (g + h) = f.comp g + f.comp h :=
  Hom.ext fun x => map_add f (g x) (h x)

theorem hom_comp_zero (f : Hom Y Z) : f.comp (0 : Hom X Y) = 0 :=
  Hom.ext fun _ => map_zero f

theorem hom_zero_comp (f : Hom X Y) : (0 : Hom Y Z).comp f = 0 :=
  Hom.ext fun _ => rfl

theorem hom_one_map (U : X.Cut) : (1 : Hom X X).map U = U := by
  apply Cut.ext; intro x; rw [Hom.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem hom_mul_map (f g : Hom X X) (U : X.Cut) : (f * g).map U = f.map (g.map U) :=
  Hom.comp_map f g U

theorem wc_neutral_iSup {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {ι : Sort*} {F : ι → A.obj.Cut}
    (h : ∀ i, A.Neutral (F i)) : A.Neutral (⨆ i, F i) := by
  have hcl := wc_isClosed_neutral ha
  have hfin : ∀ s : Finset (PLift ι), A.Neutral (s.sup (fun i => F i.down)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact WC.Bundle.deg_bot A
    | insert a s ha' ih =>
      rw [Finset.sup_insert]
      exact wc_neutral_sup ha (h a.down) ih
  have htend : Tendsto (fun s : Finset (PLift ι) => s.sup (fun i => F i.down))
      atTop (𝓝 (⨆ i : PLift ι, F i.down)) := by
    have : (⨆ s : Finset (PLift ι), s.sup (fun i => F i.down)) = ⨆ i : PLift ι, F i.down :=
      le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup (fun j : PLift ι => F j.down) i)
        (iSup_le fun i => le_iSup_of_le ({i} : Finset (PLift ι)) (by simp))
    rw [← this]
    exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
  have hmem := hcl.mem_of_tendsto htend (.of_forall hfin)
  simpa [iSup_plift_down] using hmem

end StageHelpers

/-! ## Sending sections in a Square (from SendSection) -/

section SendHelpers
open Stage.Obj
variable {D : Script}

theorem cab_exists_long (C : Cabinet D) (w : ℝ) : ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by
    have hpos : (0 : ℝ) < (Stamp.long n).toBand.ell := (Stamp.long n).toBand.ell_pos
    change w ≤ (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1)
    rw [div_one, Real.log_exp]
    linarith⟩

theorem cab_ev_ext (C : Cabinet D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

theorem cab_ev_send_apply (C : Cabinet D) (s : C.menu) {f : D.R}
    (hf : Op.Good D.n f) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem cab_send_add (C : Cabinet D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {v w : ℝ} (h : v + Op.cost D.n f ≤ w) (k : v + Op.cost D.n g ≤ w) :
    C.send (f + g) v w = C.send f v w + C.send g v w :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_add hf hg).1 (script_wc_add hf hg h k),
      Hom.add_apply, map_add, cab_ev_send_apply C s hf h, cab_ev_send_apply C s hg k,
      baction_vert_add (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_mul (C : Cabinet D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg).1 (script_wc_mul hf hg hv hu),
      Hom.comp_apply, cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_comm (C : Cabinet D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hc : Commute f g) {u v v' w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v)
    (hv' : v' + Op.cost D.n g ≤ w) (hu' : u + Op.cost D.n f ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← cab_send_mul C hf hg hv hu, ← cab_send_mul C hg hf hv' hu', hc.eq]

theorem cab_send_inj_of (C : Cabinet D) {f : D.R} (hf : Op.Good D.n f)
    (hi : ∀ s, Injective ((C.slot s).vert f)) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

theorem cab_send_pow_inj (C : Cabinet D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd).1
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

theorem cab_ev_send_one (C : Cabinet D) (s : C.menu) {v w : ℝ} (hw : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw),
    baction_vert_one (C.slot s).toBAction]
  rfl

theorem cab_send_one_inj (C : Cabinet D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C (op_good_one (Fits.large D.S (n := D.n))).1
    (fun s => by rw [baction_vert_one (C.slot s).toBAction]; exact injective_id)
    (script_wc_one hw)

theorem cab_send_one_self (C : Cabinet D) (w : ℝ) : C.send 1 w w = 1 :=
  Hom.ext fun x => cab_ev_ext C fun s => DFunLike.congr_fun (cab_ev_send_one C s le_rfl) x

theorem cab_send_comp_one (C : Cabinet D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf (op_good_one (Fits.large D.S (n := D.n))).1 hv (script_wc_one hu), mul_one]

theorem cab_one_comp_send (C : Cabinet D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C (op_good_one (Fits.large D.S (n := D.n))).1 hf (script_wc_one hv) hu, one_mul]

theorem cab_send_one_trans (C : Cabinet D) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  cab_send_comp_one C (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hv) hu

theorem cab_subsingleton_V (C : Cabinet D) {w : ℝ} (hw : w ≤ 0) : Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2, Nat.prime_two⟩ le_rfl le_rfl (add_zero (0 : ℝ)).symm
  rw [show scriptPow D ⟨2, Nat.prime_two⟩ 0 = 1 from script_pow_zero D _, cab_send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Cut.mem_bot.mp (by rw [← h]; exact Hom.mem_range.mpr ⟨x, rfl⟩)
  exact ⟨fun _ _ => cab_send_one_inj C hw ((z _).trans (z _).symm)⟩

theorem cab_bot_V (C : Cabinet D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) : U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Cut.mem_bot.mpr ((cab_subsingleton_V C hw).elim ..))

theorem sq_V_vol_eq (S : Square D) {w : ℝ} (hw : 0 ≤ w) : (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem sq_V_len_le (S : Square D) {w : ℝ} (hw : 0 ≤ w) (U : (S.V w).obj.Cut) : len U ≤ w :=
  U.len_le_vol.trans_eq (sq_V_vol_eq S hw)

theorem sq_ev_long (S : Square D) (n : ℕ) : Bijective (S.ev (S.long n) ((n : ℝ) + 1)) := by
  have hw : (S.long n).val.width = (n : ℝ) + 1 := by
    change (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1) = (n : ℝ) + 1
    rw [div_one, Real.log_exp]; ring
  have hi : Injective (S.ev (S.long n) ((n : ℝ) + 1)) := S.inj (S.long n) hw.ge
  exact ⟨hi, hom_surjective_of_injective hi ((sq_V_vol_eq S (by positivity)).trans (hw.symm.trans (S.slot_vol _).symm))⟩

theorem sq_radix_sup (S : Square D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (scriptPow D q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (scriptPow D q d) v w).range
  rw [S.radix q hd hv hw, Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [Stage.Obj.len_top, sq_V_vol_eq S (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_one_inj S.toCabinet (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hd]
  have b : len (S.send (scriptPow D q d) v w).range = v := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hv]
  linarith

end SendHelpers

/-! ## Prefix projection and low-digit action (from Tape.{Low, LowAct}) -/

section LowHelpers
open Stage.Obj
variable {D : Script} (S : Square D) (q : Nat.Primes) {d v w : ℝ}

private theorem sq_split_two (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (scriptPow D q d) (w - d) w b = x := by
  have e := sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Cut.mem_top
  rw [← e] at hx
  obtain ⟨_, ha, _, hb, h⟩ := Cut.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Hom.mem_range.mp ha
  obtain ⟨b, rfl⟩ := Hom.mem_range.mp hb
  exact ⟨a, b, h⟩

theorem sq_split_radix (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ u ≤ d, u ≤ w ∧ ∃ a b, S.send 1 u w a + S.send (scriptPow D q d) (w - d) w b = x := by
  rcases le_total d w with h | h
  · exact ⟨_, le_rfl, h, sq_split_two S q hd h x⟩
  · exact ⟨w, h, le_rfl, x, 0, by rw [cab_send_one_self, map_zero, add_zero]; rfl⟩

theorem sq_eq_radix (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : Hom (S.V w).obj Z}
    (l : ∀ u, u ≤ d → u ≤ w → f.comp (S.send 1 u w) = g.comp (S.send 1 u w))
    (r : ∀ u, u + d ≤ w →
      f.comp (S.send (scriptPow D q d) u w) = g.comp (S.send (scriptPow D q d) u w)) :
    f = g := by
  apply Hom.ext; intro x
  obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
  rw [map_add, map_add, ← Hom.comp_apply, l u hu hw,
    ← Hom.comp_apply f, r _ (sub_add_cancel _ _).le]
  rfl

private theorem sq_low_long (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (scriptPow D q d) (w - d) w) = 0 := by
  let F : Hom (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj :=
    (S.send 1 d w).comp (Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj) +
    (S.send (scriptPow D q d) (w - d) w).comp (Stage.Obj.snd (S.V d).obj (S.V (w - d)).obj)
  have h1 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw))
    (WC.Bundle.integral_fst (S.V d) (S.V (w - d)))
  have h2 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_qpow q hd).1 (script_wc_pow q hd (sub_add_cancel _ _).le))
    (WC.Bundle.integral_snd (S.V d) (S.V (w - d)))
  have hi : ((S.V d).prod (S.V (w - d))).Integral (S.V w) F := by
    have hadd := WC.Bundle.Fee.add h1 h2
    have h0 : (0 : ℝ) + 0 + (0 + 0) = 0 := by norm_num
    change ((S.V d).prod (S.V (w - d))).Fee (S.V w) F 0
    rw [← h0]; exact hadd
  have hs : Surjective F := fun x => by
    obtain ⟨a, b, h⟩ := sq_split_two S q hd hw x
    exact ⟨(a, b), h⟩
  have hj : Injective F := by
    have h := F.len_map ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hs, AR.gap_eq, top_inf_eq, Stage.Obj.len_top, Stage.Obj.len_top,
      Stage.Obj.vol_prod, sq_V_vol_eq S hd, sq_V_vol_eq S (sub_nonneg.mpr hw),
      sq_V_vol_eq S (hd.trans hw)] at h
    exact Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith)).symm
  let e : Stage.Obj.Iso (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj := ⟨F, hj, hs⟩
  have hss_prod := wc_semistable_prod (S.neutral d) (S.neutral (w - d))
  have hinv := wc_fee_integral_inverse hss_prod (S.neutral w) hi
    e.symm_apply_apply e.apply_symm_apply
  refine ⟨(Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj).comp e.symm.hom, ?_, ?_, ?_⟩
  · have hc := WC.Bundle.Fee.comp (WC.Bundle.integral_fst (S.V d) (S.V (w - d))) hinv
    have h0 : (0 : ℝ) + 0 = 0 := by norm_num
    change (S.V w).Fee (S.V d) _ 0
    rw [← h0]; exact hc
  · exact Hom.ext fun a => by
      have h : e (a, 0) = S.send 1 d w a := by
        change S.send 1 d w a + S.send (scriptPow D q d) (w - d) w 0 = _
        rw [map_zero, add_zero]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (a, 0))
  · exact Hom.ext fun b => by
      have h : e (0, b) = S.send (scriptPow D q d) (w - d) w b := by
        change S.send 1 d w 0 + S.send (scriptPow D q d) (w - d) w b = _
        rw [map_zero, zero_add]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (0, b))

theorem sq_exists_low (d w : ℝ) : ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
    (∀ u, u ≤ d → u ≤ w → p.comp (S.send 1 u w) = S.send 1 u d) ∧
    (∀ u, u + d ≤ w → p.comp (S.send (scriptPow D q d) u w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := cab_subsingleton_V S.toCabinet h
    exact ⟨0, WC.Bundle.integral_zero .., fun _ _ _ => Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h | h
  · refine ⟨S.send 1 w d, S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one h),
      fun _ _ hv => cab_send_one_trans S.toCabinet hv h, fun u hu => Hom.ext fun x => ?_⟩
    rw [(cab_subsingleton_V S.toCabinet (show u ≤ 0 by linarith)).elim x 0, map_zero, map_zero]
  obtain ⟨p, hp, l, r⟩ := sq_low_long S q hd h
  refine ⟨p, hp, fun u hu _ => ?_, fun u hu => ?_⟩
  · rw [← cab_send_one_trans S.toCabinet hu h, ← Hom.assoc, l]; rfl
  · rw [← cab_send_comp_one S.toCabinet (f := scriptPow D q d) (op_good_qpow q hd).1
      (script_wc_pow q hd (sub_add_cancel w d).le) (show u ≤ w - d by linarith),
      ← Hom.assoc, r, hom_zero_comp]

def sqLow (d w : ℝ) : Hom (S.V w).obj (S.V d).obj := (sq_exists_low S q d w).choose

theorem sqLow_integral (d w : ℝ) : (S.V w).Integral (S.V d) (sqLow S q d w) :=
  (sq_exists_low S q d w).choose_spec.1

theorem sqLow_left {u : ℝ} (hv : u ≤ d) (hw : u ≤ w) :
    (sqLow S q d w).comp (S.send 1 u w) = S.send 1 u d :=
  (sq_exists_low S q d w).choose_spec.2.1 u hv hw

theorem sqLow_right {u : ℝ} (hw : u + d ≤ w) :
    (sqLow S q d w).comp (S.send (scriptPow D q d) u w) = 0 :=
  (sq_exists_low S q d w).choose_spec.2.2 u hw

theorem sqLow_short (hw : w ≤ d) : sqLow S q d w = S.send 1 w d := by
  rw [← sqLow_left S q hw le_rfl, cab_send_one_self]; rfl

theorem sqLow_self (d : ℝ) : sqLow S q d d = 1 := by
  rw [sqLow_short S q le_rfl, cab_send_one_self]

theorem sqLow_prefix (d : ℝ) (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = sqLow S q d v := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinet h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Hom.assoc, cab_send_one_trans S.toCabinet hv hw, sqLow_left S q hu (hv.trans hw),
      sqLow_left S q hu hv]
  · rw [Hom.assoc, cab_one_comp_send S.toCabinet (f := scriptPow D q d) (op_good_qpow q hd).1 hw (script_wc_pow q hd hu),
      sqLow_right S q (by linarith), sqLow_right S q hu]

theorem sqLow_ker (hd : 0 ≤ d) (w : ℝ) :
    (sqLow S q d w).ker = (S.send (scriptPow D q d) (w - d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
    rw [Hom.mem_ker, map_add, ← Hom.comp_apply, sqLow_left S q hu hw,
      ← Hom.comp_apply (sqLow S q d w), sqLow_right S q (sub_add_cancel _ _).le,
      Hom.zero_apply, add_zero] at hx
    have : a = 0 := cab_send_one_inj S.toCabinet hu (hx.trans (map_zero _).symm)
    rw [this, map_zero, zero_add]
    exact Hom.mem_range.mpr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Hom.mem_range.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun (sqLow_right S q (sub_add_cancel _ _).le) b)

def sqEmit (d : ℝ) (f : D.R) (w : ℝ) : Hom (S.V w).obj (S.V d).obj :=
  (sqLow S q d (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))

theorem sqLow_emit (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = sqEmit S q d f v := by
  rw [sqEmit, ← sqLow_prefix S q d hw, Hom.assoc, cab_one_comp_send S.toCabinet hf hw le_rfl]

theorem sqEmit_prefix (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v ≤ w) :
    (sqEmit S q d f w).comp (S.send 1 v w) = sqEmit S q d f v := by
  rw [sqEmit, Hom.assoc, cab_send_comp_one S.toCabinet hf le_rfl hw,
    sqLow_emit S q d hf (by linarith)]

def sqLowAct (d : ℝ) (f : D.R) : Hom (S.V d).obj (S.V d).obj := sqEmit S q d f d

theorem sqLow_send (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = (sqLowAct S q d f).comp (sqLow S q d v) := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinet h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [sqLow_emit S q d hf hw, sqEmit_prefix S q d hf hv, Hom.assoc, sqLow_left S q hu hv,
      sqLowAct, sqEmit_prefix S q d hf hu]
  · have hs : u + Op.cost D.n f + d ≤ w := by linarith
    rw [Hom.assoc (sqLowAct S q d f), sqLow_right S q hu, hom_comp_zero, Hom.assoc,
      cab_send_comm S.toCabinet hf (g := scriptPow D q d) (op_good_qpow q hd).1
        (script_scalar_commute (script_scalar_pow D q d) f).symm hw
        (script_wc_pow q hd hu) (script_wc_pow q hd hs) le_rfl,
      ← Hom.assoc, sqLow_right S q hs, hom_zero_comp]

end LowHelpers

end Conjectures.Bsd.ShaAvTapeP457SolProfHn
