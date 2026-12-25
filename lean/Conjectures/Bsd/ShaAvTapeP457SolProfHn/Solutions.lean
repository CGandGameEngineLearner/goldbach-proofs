import Conjectures.Bsd.ShaAvTapeP457SolProfHn.VertTower
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.GateProps

/-!
Port of `Tape/{Loss, LossCompare, OnLat, OnSol, Growth, Perturb, NeutralProof}`
for `L-bsd-sha-av-tape-p457-sol-prof-hn` (`SolutionsOk` + `Trend` growth/continuity).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvTapeV1
open Conjectures.Bsd.ShaAvImpossibleV1.Tape (subPart)

/-! ## Loss identities and degree comparison (`Tape/{Loss, LossCompare}`) -/

section LossSection
open Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

private def moveCost {K : Type} [Field K] {L : Type*} (m : Move K L) : ℝ :=
  VPlaceWeight m.v.2 * m.d

private theorem moveCost_nonneg {K : Type} [Field K] [NumberField K] {L : Type*} (m : Move K L) :
    0 ≤ moveCost m := mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg

private def histCost {K : Type} [Field K] {L : Type*} : History K L → ℝ
  | [] => 0
  | m :: B => moveCost m + histCost B

private theorem histCost_nonneg {K : Type} [Field K] [NumberField K] {L : Type*}
    (B : History K L) : 0 ≤ histCost B := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih => exact add_nonneg (moveCost_nonneg m) ih

theorem t_step_eq_move (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    t.step v X d L = subPart (t.red v X) L (L.down d) := rfl

theorem t_lat_cons (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) [Decidable (m.v = v)] :
    t.lat (m :: B) v =
      if m.v = v then subPart (t.red v m.X) (t.lat B v) ((t.lat B v).down m.d) else t.lat B v := by
  by_cases h : m.v = v <;> simp [Tape.lat, h, t_step_eq_move]

theorem t_lat_cons_self (m : Move D.K t.Cut) (B : t.Hist) :
    t.lat (m :: B) m.v = subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d) := by
  classical
  rw [t_lat_cons, ite_eq_left rfl]

theorem t_lat_cons_of_ne {m : Move D.K t.Cut} {v : AllVPlace D.K} (h : m.v ≠ v) (B : t.Hist) :
    t.lat (m :: B) v = t.lat B v := by
  classical
  rw [t_lat_cons, ite_eq_right h]

theorem t_lat_eq_zero {A : t.Hist} {v : AllVPlace D.K} (h : A.At (· ≠ v)) :
    t.lat A v = 0 := by
  induction A with
  | nil => rfl
  | cons m A ih => rw [t_lat_cons_of_ne t (h m (by simp)), ih (fun _ hm => h _ (by simp [hm]))]

theorem t_lat_cons_le (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical
  rw [t_lat_cons]
  split
  · exact sub_part_le _ ((t.lat B v).down_le m.nonneg)
  · exact le_rfl

theorem t_lat_nonpos (B : t.Hist) (v : AllVPlace D.K) : t.lat B v ≤ 0 := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih => exact (t_lat_cons_le t m B v).trans ih

theorem t_lat_eventually (B : t.Hist) : ∀ᶠ v in cofinite, t.lat B v = 0 := by
  induction B with
  | nil => exact .of_forall fun _ => rfl
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v] with v hv hne
    rw [t_lat_cons_of_ne t hne.symm, hv]

theorem t_wloss_support_finite (B : t.Hist) (X : t.Cut) :
    HasFiniteSupport (fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X) :=
  (eventually_cofinite (p := fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X = 0)).mp (by
    filter_upwards [t_lat_eventually t B] with v hv
    rw [Tape.loss, hv, Sub.idx_self, mul_zero])

theorem t_idx_support_finite (A B : t.Hist) (X : t.Cut) :
    HasFiniteSupport (fun v : AllVPlace D.K =>
      VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v)) := by
  apply (eventually_cofinite (p := fun v : AllVPlace D.K =>
    VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) = 0)).mp
  filter_upwards [t_lat_eventually t A, t_lat_eventually t B] with v h k
  rw [h, k, Sub.idx_self, mul_zero]

theorem t_deg_sub (A B : t.Hist) (X : t.Cut) :
    t.deg A X - t.deg B X =
      ∑ᶠ v : AllVPlace D.K, VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) := by
  rw [Tape.deg, Tape.deg, sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (t_wloss_support_finite t ..) (t_wloss_support_finite t ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub, Tape.loss, Tape.loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v)]
  ring

theorem t_deg_mono {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) (X : t.Cut) :
    t.deg A X ≤ t.deg B X := by
  rw [← sub_nonneg, t_deg_sub]
  exact finsum_nonneg fun v => mul_nonneg (VPlaceWeight_pos v.2).le (Sub.idx_nonneg _ (h v))

theorem t_deg_diff_mono {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v)
    {X Y : t.Cut} (k : ∀ v, t.red v X ≤ t.red v Y) :
    t.deg B X - t.deg A X ≤ t.deg B Y - t.deg A Y := by
  rw [t_deg_sub, t_deg_sub, ← sub_nonneg,
    ← finsum_sub_distrib (t_idx_support_finite t ..) (t_idx_support_finite t ..)]
  exact finsum_nonneg fun v => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Sub.idx_mono (k v) (h v)) (VPlaceWeight_pos v.2).le)

theorem t_deg_cons (m : Move D.K t.Cut) (B : t.Hist) (X : t.Cut) :
    t.deg (m :: B) X = t.deg B X -
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v)
        (subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d)) := by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, t_deg_sub, finsum_eq_single _ m.v, t_lat_cons_self]
  intro v hv
  rw [t_lat_cons_of_ne t hv.symm, Sub.idx_self, mul_zero]

theorem t_deg_cons_rank {m : Move D.K t.Cut} {X : t.Cut}
    (h : t.red m.v m.X ≤ t.red m.v X) (B : t.Hist) :
    t.deg (m :: B) X = t.deg B X -
      moveCost m * ((t.red m.v X).rank - (t.red m.v m.X).rank) := by
  rw [t_deg_cons, sub_idx_move h m.nonneg, moveCost]
  ring

private theorem s_len_top (hr : RegisterOk t) : len (⊤ : t.Cut) = 1 := by
  rw [← hr.take_top]
  refine hr.len_take _ ?_
  have e : ∀ n : ℕ, len ((⊤ : S.LongSeq) n) / ((n : ℝ) + 1) = 1 := fun n => by
    have hw : (S.long n).val.width = (n : ℝ) + 1 := by
      change (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1) = (n : ℝ) + 1
      rw [div_one, Real.log_exp]; ring
    change len (⊤ : (S.slot (S.long n)).obj.Cut) / ((n : ℝ) + 1) = 1
    rw [Stage.Obj.len_top, S.slot_vol, hw, div_self (by positivity)]
  simp only [e]
  exact tendsto_const_nhds

theorem t_deg_cons_top' (ch : TapeCharts t) (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) {m : Move D.K t.Cut} (hm : t.Adm m.X) (B : t.Hist) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - moveCost m * (1 - len m.X) := by
  have hv := t_verticalOk t ch hr hsat hlow
  have htop := t_cheap_top' t hr hsat
  rw [t_deg_cons_rank t (hv.red_mono m.v hm (subset_closure (s := {Z | t.Small Z}) htop.1) le_top) B,
    hv.rank_red m.v (subset_closure (s := {Z | t.Small Z}) htop.1), hv.rank_red m.v hm, s_len_top t hr]

end LossSection

/-! ## Local operator action and constrained sections (`Tape/{OnLat, OnSol}`) -/

section OnLatOnSol
open Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S) (ch : TapeCharts t)
include ch

def tDepthOp (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (d : ℝ) :=
  (ch.op v f).win (ch_op_sends t ch v hf) ((ch_op_sends t ch v hf).down d)

theorem t_depth_win (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (d : ℝ)
    (x : (S.V d).obj) :
    tDepthOp t ch v hf d (tWin t ch v d x) = tWin t ch v d (sqLowAct S v.1 d f x) :=
  congrArg (fun g => g x) (t_op_win t ch v hf d)

theorem t_depth_cls (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) (d : ℝ)
    (x : (tBase t v).sg) :
    tDepthOp t ch v hf d ((tBase t v).cls ((tBase t v).down d) x) =
      (tBase t v).cls ((tBase t v).down d) ⟨_, ch_op_sends t ch v hf x.property⟩ :=
  Tower.Hom.win_cls ..

theorem t_op_sends_down (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) {d : ℝ}
    (h : Op.DivAt D.n (VPlaceRep v.2) d f) :
    (ch.op v f).Sends (tBase t v) ((tBase t v).down d) := by
  intro x hx
  apply ((tBase t v).cls_eq_zero _ ⟨_, ch_op_sends t ch v hf hx⟩).mp
  rw [← t_depth_cls t ch v hf d ⟨x, hx⟩]
  obtain ⟨y, k⟩ := tWin_surjective t ch v d ((tBase t v).cls _ ⟨x, hx⟩)
  rw [← k, t_depth_win, ← Hom.mem_ker, tWin_ker, Hom.mem_ker,
    ← Stage.Obj.Hom.mul_apply, sq_spot_zero S v.2 hf h]
  rfl

omit ch in
private theorem hist_instCut_id {K : Type} [Field K] {L : Type*} (B : History K L) :
    B.instCut id = B := by
  induction B with
  | nil => rfl
  | cons m B ih => simp [History.instCut]

theorem t_sends_lat_down (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f) {d : ℝ}
    (hd : (ch.op v f).Sends (tBase t v) ((tBase t v).down d))
    {B : t.Hist} {F : t.Cut → t.Cut}
    (hB : B.On (fun X => t.Adm X → t.Adm (F X) ∧ (t.act f).map X ≤ F X)) :
    (ch.op v f).Sends (t.lat B v) ((t.lat (B.instCut F) v).down d) := by
  classical
  induction B with
  | nil => exact hd
  | cons m B ih =>
    simp only [History.instCut, List.map_cons, t_lat_cons]
    specialize ih (fun _ hm => hB _ (by simp [hm]))
    split
    · rw [← sub_move_down]
      exact hom_carries_move (t_op_carries t ch hr hsat hlow v hf (hB m (by simp))) _ ih
    · exact ih

theorem t_sends_lat (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f)
    {B : t.Hist} {F : t.Cut → t.Cut}
    (hB : B.On (fun X => t.Adm X → t.Adm (F X) ∧ (t.act f).map X ≤ F X)) :
    (ch.op v f).Sends (t.lat B v) (t.lat (B.instCut F) v) := by
  rw [← Lat.down_zero (t.lat (B.instCut F) v)]
  exact t_sends_lat_down t ch hr hsat hlow v hf
    (by rw [Lat.down_zero]; exact ch_op_sends t ch v hf) hB

theorem t_sends_lat_scalar (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f)
    (hsc : OpScalar f) (B : t.Hist) :
    (ch.op v f).Sends (t.lat B v) (t.lat B v) := by
  simpa only [hist_instCut_id] using t_sends_lat t ch hr hsat hlow v hf (B := B) (F := id)
    (fun _ _ h => ⟨h, hsat.stable_scalar (op_good_rat hf) hsc h⟩)

theorem t_sends_lat_shift (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) {f : D.R} (hf : Op.Good D.n f)
    (hsc : OpScalar f) (B : t.Hist) {d : ℝ} (h : Op.DivAt D.n (VPlaceRep v.2) d f) :
    (ch.op v f).Sends (t.lat B v) ((t.lat B v).down d) := by
  simpa only [hist_instCut_id] using t_sends_lat_down t ch hr hsat hlow v hf (t_op_sends_down t ch v hf h)
    (B := B) (F := id) (fun _ _ k => ⟨k, hsat.stable_scalar (op_good_rat hf) hsc k⟩)

theorem t_reflects_pow (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (v : AllVPlace D.K) (B : t.Hist)
    {q : Nat.Primes} (hq : v.1 ≠ q) {d : ℝ} (hd : 0 ≤ d)
    (x : (tBase t v).sg) (h : ch.op v (scriptPow D q d) x ∈ t.lat B v) :
    x.val ∈ t.lat B v := by
  obtain ⟨e, he⟩ := ((tBase t v).ev_down_le (t.lat B v)).exists
  obtain ⟨g, hg, hsc, hg'⟩ := sq_low_pow_inverse S hq e hd
  have hf : Op.Good D.n (scriptPow D q d) :=
    (op_good_qpow (S := D.S) (K := D.K) (G := Gate) (n := D.n) q hd).1
  have i : LeftInverse (tDepthOp t ch v hg e) (tDepthOp t ch v hf e) := by
    intro z
    obtain ⟨y, rfl⟩ := tWin_surjective t ch v e z
    rw [t_depth_win, t_depth_win, ← Stage.Obj.Hom.mul_apply, ← sqLowAct_mul S v.1 e hg hf,
      (script_scalar_commute hsc _).eq, hg', Stage.Obj.Hom.one_apply]
  have k := (i ((tBase t v).cls ((tBase t v).down e) x)).symm
  rw [t_depth_cls, t_depth_cls, Lat.cls_eq_cls] at k
  have hk : x.val - ch.op v g (ch.op v (scriptPow D q d) x) ∈ t.lat B v := he k
  simpa using (t.lat B v).add_mem hk (t_sends_lat_scalar t ch hr hsat hlow v hg hsc B h)

def tTests (B : t.Hist) (w : ℝ) (s : Finset (AllVPlace D.K)) : (S.V w).obj.Cut :=
  s.inf fun v => (tProbe t ch v (t.lat B v) w).ker

theorem t_mem_tests (B : t.Hist) (w : ℝ) (x : (S.V w).obj) (s : Finset (AllVPlace D.K)) :
    x ∈ tTests t ch B w s ↔ ∀ v ∈ s, t.put v w x ∈ t.lat B v := by
  classical
  unfold tTests
  induction s using Finset.induction_on with
  | empty => simp [Cut.mem_top]
  | insert _ _ _ ih =>
    rw [Finset.inf_insert, Cut.mem_inf, t_mem_probe_ker, ih, Finset.forall_mem_insert]

theorem t_mem_tests_all {B : t.Hist} {s : Finset (AllVPlace D.K)}
    (hs : ∀ v ∉ s, t.lat B v = 0) (w : ℝ) (x : (S.V w).obj) :
    x ∈ tTests t ch B w s ↔ ∀ v, t.put v w x ∈ t.lat B v := by
  rw [t_mem_tests]
  refine ⟨fun h v => ?_, fun h v _ => h v⟩
  by_cases e : v ∈ s
  · exact h v e
  · rw [hs v e]; exact ch.put_mem v w x

theorem t_sol_tests {B : t.Hist} {s : Finset (AllVPlace D.K)}
    (hs : ∀ v ∉ s, t.lat B v = 0) (w : ℝ) :
    t.sol B w = tTests t ch B w s :=
  le_antisymm (sSup_le fun _ h x hx => (t_mem_tests_all t ch hs w x).mpr (h x hx))
    (le_sSup fun x => (t_mem_tests_all t ch hs w x).mp)

theorem t_mem_sol {B : t.Hist} {w : ℝ} {x : (S.V w).obj} :
    x ∈ t.sol B w ↔ ∀ v, t.put v w x ∈ t.lat B v := by
  let s : Finset (AllVPlace D.K) := (mem_cofinite.mp (t_lat_eventually t B)).toFinset
  have hs : ∀ v ∉ s, t.lat B v = 0 := fun _ hv => by simpa [s] using hv
  rw [t_sol_tests t ch hs, t_mem_tests_all t ch hs]

theorem t_sol_le_of_lat_le {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) :
    t.sol A ≤ t.sol B :=
  fun _ _ hx => (t_mem_sol t ch).mpr fun v => h v ((t_mem_sol t ch).mp hx v)

theorem t_sol_nil' : t.sol [] = ⊤ :=
  top_unique fun w x _ => (t_mem_sol t ch).mpr fun v => ch.put_mem v w x

theorem t_prefixClosed_sol' (B : t.Hist) : S.PrefixClosed (t.sol B) := by
  intro w w' hw
  apply Cut.ext; intro x
  simp only [Hom.mem_comap, t_mem_sol t ch, ch_put_prefix t ch _ hw]

theorem t_sol_anti' (m : Move D.K t.Cut) (B : t.Hist) : t.sol (m :: B) ≤ t.sol B :=
  t_sol_le_of_lat_le t ch (t_lat_cons_le t m B)

theorem t_sol_sends {A B : t.Hist} {f : D.R} (hf : Op.Good D.n f)
    (h : ∀ v, (ch.op v f).Sends (t.lat A v) (t.lat B v))
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol A w) ≤ t.sol B w' := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
  refine (t_mem_sol t ch).mpr fun v => ?_
  rw [ch_put_send t ch v hf hw]
  exact h v ((t_mem_sol t ch).mp hx v)

theorem t_sol_cons' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) {m : Move D.K t.Cut} (h : t.Small m.X) (B : t.Hist) :
    t.sec B m.X ≤ t.sol (m :: B) := by
  rintro w x ⟨hx, kx⟩
  refine (t_mem_sol t ch).mpr fun v => ?_
  have hv := (t_mem_sol t ch).mp hx v
  by_cases e : m.v = v
  · subst v
    rw [t_lat_cons_self]
    exact sub_mem_part_of_mem hv (t_put_sat t ch hr hsat hlow m.v h kx)
  rwa [t_lat_cons_of_ne t e]

theorem t_module_sol' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (B : t.Hist) : S.Module (t.sol B) :=
  fun _ hf hsc _ _ => t_sol_sends t ch hf (fun v => t_sends_lat_scalar t ch hr hsat hlow v hf hsc B)

theorem t_sol_shift' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (m : Move D.K t.Cut) (B : t.Hist)
    {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
    (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w' := by
  refine t_sol_sends t ch hf (fun v => ?_) hw
  by_cases e : m.v = v
  · subst v
    rw [t_lat_cons_self]
    intro x hx
    exact sub_le_part _ _ _ (t_sends_lat_shift t ch hr hsat hlow m.v hf hsc B hdiv hx)
  rw [t_lat_cons_of_ne t e]
  exact t_sends_lat_scalar t ch hr hsat hlow v hf hsc B

theorem t_sol_act' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) {f : D.R} (hf : Op.Good D.n f)
    {B : t.Hist} (hB : B.On (t.Stable f)) {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol B w' := by
  refine t_sol_sends t ch hf (fun v => ?_) hw
  simpa only [hist_instCut_id] using t_sends_lat t ch hr hsat hlow v hf (F := id)
    (fun _ hm h => ⟨h, hB _ hm⟩)

theorem t_comap_sol_block' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) {q : Nat.Primes} {B : t.Hist}
    (hq : B.At (fun v => v.1 ≠ q)) {d w w' : ℝ} (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (S.send (scriptPow D q d) w w').comap (t.sol B w') = t.sol B w := by
  have hf : Op.Good D.n (scriptPow D q d) :=
    (op_good_qpow (S := D.S) (K := D.K) (G := Gate) (n := D.n) q hd).1
  have hw' : w + Op.cost D.n (scriptPow D q d) ≤ w' :=
    (add_le_add_right (op_good_qpow (S := D.S) (K := D.K) (G := Gate) (n := D.n) q hd).2 _).trans hw
  refine le_antisymm ?_ (((S.send (scriptPow D q d) w w').gc ..).mp
    (t_module_sol' t ch hr hsat hlow B hf (script_scalar_pow D q d) hw'))
  intro x hx
  refine (t_mem_sol t ch).mpr fun v => ?_
  by_cases e : v.1 = q
  · rw [t_lat_eq_zero t (fun _ hm k => hq _ hm (k ▸ e))]
    exact ch.put_mem v w x
  have k := (t_mem_sol t ch).mp (Hom.mem_comap.mp hx) v
  rw [ch_put_send t ch v hf hw'] at k
  exact t_reflects_pow t ch hr hsat hlow v B e hd (tInlay t ch v w x) k

theorem t_sol_gate_le (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (g : Gate) (B : t.Hist) (w : ℝ) :
    (S.send (Op.gate g) w w).map (t.sol B w) ≤
      t.sol (B.instCut (t.act (Op.gate g)).map) w := by
  have hf : Op.Good D.n (Op.gate g) := (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g).1
  have hmaps : Set.MapsTo (t.act (Op.gate g)).map {X | t.Small X} {X | t.Small X} :=
    fun _ => t_small_map' t hr hsat hf
  exact t_sol_sends t ch hf (fun v => t_sends_lat t ch hr hsat hlow v hf
    (fun _ _ k => ⟨hmaps.closure (t.act (Op.gate g)).continuous_map k, le_rfl⟩))
    (by have := (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g).2; linarith)

theorem t_sol_gate' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (g : Gate) (B : t.Hist) (w : ℝ) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w) := by
  refine le_antisymm ?_ (t_sol_gate_le t ch hr hsat hlow g B w)
  have h := (S.send (Op.gate g) w w).map_mono
    (t_sol_gate_le t ch hr hsat hlow g⁻¹ (B.instCut (t.act (Op.gate g)).map) w)
  have hcg := (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g).2
  have hcgi := (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g⁻¹).2
  rw [← Hom.comp_map,
    ← cab_send_mul S.toCabinet (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g).1
      (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g⁻¹).1 (by linarith) (by linarith),
    show Op.gate g * Op.gate g⁻¹ = (1 : D.R) from by rw [← op_gate_mul, mul_inv_cancel, op_gate_one],
    cab_send_one_self, hom_one_map,
    show (B.instCut (t.act (Op.gate g)).map).instCut (t.act (Op.gate g⁻¹)).map =
      B.instCut ((t.act (Op.gate g⁻¹)).map ∘ (t.act (Op.gate g)).map) from by
        induction B <;> simp [History.instCut]] at h
  have e : (t.act (Op.gate g⁻¹)).map ∘ (t.act (Op.gate g)).map = (fun X => X) := by
    funext X
    rw [Function.comp_apply, ← hom_mul_map,
      ← hr.act_mul (op_good_rat (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g⁻¹).1)
        (op_good_rat (op_good_gate (S := D.S) (K := D.K) (Fits.large D.S (n := D.n)) g).1),
      show Op.gate g⁻¹ * Op.gate g = (1 : D.R) from by rw [← op_gate_mul, inv_mul_cancel, op_gate_one],
      hr.act_one, hom_one_map]
  rwa [e, show B.instCut (fun X => X) = B from by induction B <;> simp [History.instCut]] at h

/-! ## Asymptotic growth, perturbation, and neutrality (`Growth`, `Perturb`, `NeutralProof`) -/

omit ch in
private theorem t_separation {v u : AllVPlace D.K} (h : v ≠ u) (d : ℝ) :
    ∃ f : D.R, Op.Good D.n f ∧ OpScalar f ∧
      sqSpot S v.2 d * sqLowAct S v.1 d f = sqSpot S v.2 d ∧
      sqSpot S u.2 d * sqLowAct S u.1 d f = 0 := by
  obtain ⟨p, v⟩ := v
  obtain ⟨q, u⟩ := u
  dsimp only
  by_cases e : p = q
  · subst q
    exact ⟨_, script_spotGood v d, script_spotScalar v d, sq_spot_sq S v d,
      sq_spot_zero S u (script_spotGood v d) (script_spotElse d (by rintro rfl; exact h rfl))⟩
  · obtain ⟨f, hf, hsc, hv, hu⟩ := sq_low_separate S e d d
    exact ⟨f, hf, hsc, by rw [hv, mul_one], by rw [hu, mul_zero]⟩

def tObs (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (B : t.Hist) (v : AllVPlace D.K) : SqObserve S where
  obj := (tBase t v).window (t.lat B v)
  e := tProbe t ch v (t.lat B v)
  pre hw := tProbe_prefix t ch v (t.lat B v) hw
  mod := by
    intro f hf hsc a b hb
    rw [(S.send f a b).gc]
    intro x hx
    rw [t_mem_probe_ker] at hx
    rw [Hom.mem_comap, t_mem_probe_ker, ch_put_send t ch v hf hb]
    exact t_sends_lat_scalar t ch hr hsat hlow v hf hsc B hx

theorem t_obs_separates (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (B : t.Hist) {v u : AllVPlace D.K} (h : v ≠ u) :
    (tObs t ch hr hsat hlow B v).Separates (tObs t ch hr hsat hlow B u) := by
  obtain ⟨d, hv, hu⟩ := (((tBase t v).ev_down_le (t.lat B v)).and
    ((tBase t u).ev_down_le (t.lat B u))).exists
  obtain ⟨f, hf, hsc, k, l⟩ := t_separation h d
  refine SqObserve.separates_scalar _ _ hf hsc (fun a b hb => ?_) (fun a b hb => ?_)
  · change (tProbe ..).comp _ = tProbe ..
    apply Stage.Obj.Hom.ext; intro x
    rw [Stage.Obj.Hom.comp_apply, ← t_trim_probe t ch v hv, ← t_trim_probe t ch v hv,
      tProbe_base, tProbe_base]
    simp only [Stage.Obj.Hom.comp_apply]
    congr 1
    have eq_win : ∀ y z, tWin t ch v d y = tWin t ch v d z ↔
        sqSpot S v.2 d y = sqSpot S v.2 d z := fun y z => by
      rw [← sub_eq_zero, ← map_sub, ← Hom.mem_ker, tWin_ker, Hom.mem_ker, map_sub, sub_eq_zero]
    rw [eq_win, ← Stage.Obj.Hom.comp_apply (sqLow ..), sqLow_send _ _ _ hf hb, Stage.Obj.Hom.comp_apply,
      ← Stage.Obj.Hom.mul_apply, k]
  · change (tProbe ..).comp _ = 0
    apply Stage.Obj.Hom.ext; intro x
    rw [Stage.Obj.Hom.comp_apply, ← t_trim_probe t ch u hu, tProbe_base]
    simp only [Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.zero_apply]
    rw [← map_zero (Lat.trim (le_refl (tBase t u)) hu)]
    congr 1
    rw [← Hom.mem_ker, tWin_ker, Hom.mem_ker, ← Stage.Obj.Hom.comp_apply (sqLow ..),
      sqLow_send _ _ _ hf hb, Stage.Obj.Hom.comp_apply, ← Stage.Obj.Hom.mul_apply, l, Stage.Obj.Hom.zero_apply]

theorem t_obs_tests (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (B : t.Hist) (s : Finset (AllVPlace D.K)) (w : ℝ) :
    SqObserve.tests (tObs t ch hr hsat hlow B) ⊥ s w = tTests t ch B w s := by
  classical
  unfold tTests
  induction s using Finset.induction_on with
  | empty => rw [SqObserve.tests_empty, Finset.inf_empty]; rfl
  | insert _ _ _ ih =>
    rw [SqObserve.tests_insert, Pi.inf_apply, ih, Finset.inf_insert]
    rfl

theorem t_image_probe (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (v : AllVPlace D.K) (L : (t.vert v).Lat) {X : t.Cut} (hX : t.Small X) :
    (⨆ w, (tProbe t ch v L w).map (t.sat X w)) = (t.red v X).cut (tBase t v) L := by
  have hrec : ∀ q' a Y, t.read q' a Y = t_readFn t q' a Y := fun _ _ _ => by
    simp only [Tape.read, t_readFn, sqSample, hlow]
  obtain ⟨d, hd, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tBase t v).ev_down_le L)).exists
  have k : (Lat.trim le_rfl h).map ((t.red v X).cut (tBase t v) ((tBase t v).down d)) =
      (t.red v X).cut (tBase t v) L :=
    (t.red v X).rigid.cut_right _
  rw [← k, t_cut_red t ch hr hsat hlow v (subset_closure (s := {Z | t.Small Z}) hX) hd, hrec,
    t_read_eq_sample t hr hsat v.1 d hX, sqSample, hom_map_iSup, hom_map_iSup]
  refine iSup_congr fun w => ?_
  rw [← t_trim_probe t ch v h, tProbe_base, Hom.comp_map, Hom.comp_map]

theorem t_len_obs_image (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (B : t.Hist) {X : t.Cut} (hX : t.Small X) (v : AllVPlace D.K) :
    len ((tObs t ch hr hsat hlow B v).image (t.sat X)) = VPlaceWeight v.2 * t.loss B v X := by
  change len (⨆ w, (tProbe t ch v (t.lat B v) w).map (t.sat X w)) = _
  rw [t_image_probe t ch hr hsat hlow v _ hX, Tape.loss,
    Sub.idx_of_le _ (t_lat_nonpos t _ _)]
  exact (mul_div_cancel₀ _ (VPlaceWeight_pos v.2).ne').symm

theorem t_sec_growth' (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (B : t.Hist) {X : t.Cut} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)) := by
  let s : Finset (AllVPlace D.K) := (mem_cofinite.mp (t_lat_eventually t B)).toFinset
  have hs : ∀ v ∉ s, t.lat B v = 0 := fun _ hv => by simpa [s] using hv
  have k := SqObserve.tendsto_tests (tObs t ch hr hsat hlow B) (hsat.module_sat X) s
    (fun _ _ _ _ h => t_obs_separates t ch hr hsat hlow B h) ⊥
  simp only [t_obs_tests t ch hr hsat hlow, Pi.bot_apply, gap_eq, inf_bot_eq,
    Cut.len_bot, sub_zero, t_len_obs_image t ch hr hsat hlow B hX] at k
  rw [Tape.deg, finsum_eq_sum_of_support_subset _ (s := s)]
  · refine ((t_tendsto_defect t hr hsat hX).neg.sub k).congr fun w => ?_
    rw [Tape.sec, t_sol_tests t ch hs, inf_comm]
    unfold tDefect tDeficit
    ring
  · intro v hv
    by_contra h
    apply hv
    change VPlaceWeight v.2 * t.loss B v X = 0
    rw [Tape.loss, hs v h, Sub.idx_self, mul_zero]

theorem t_sol_growth' (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    (B : t.Hist) : Tendsto (fun w => len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)) := by
  have hs : t.sec B ⊤ = t.sol B := funext fun w => by
    rw [Tape.sec, t_sat_top t hsat, Pi.top_apply, inf_top_eq]
  simpa only [s_len_top t hr, hs, mul_one] using
    t_sec_growth' t ch hr hsat hlow B (t_cheap_top' t hr hsat).1

def tNear (A B : t.Hist) (r : ℝ) : Prop :=
  ∃ C, (∀ v, t.lat C v ≤ t.lat A v) ∧ (∀ v, t.lat C v ≤ t.lat B v) ∧
    (t.deg A ⊤ - t.deg C ⊤) + (t.deg B ⊤ - t.deg C ⊤) ≤ r

theorem t_near_sol (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    {A B : t.Hist} {r : ℝ} (h : tNear t A B r) (w : ℝ) :
    dist (t.sol A w) (t.sol B w) ≤ r := by
  have dist_le {U V : t.Hist} (huv : ∀ v, t.lat U v ≤ t.lat V v) :
      dist (t.sol U w) (t.sol V w) ≤ t.deg V ⊤ - t.deg U ⊤ := by
    apply ge_of_tendsto ((t_sol_growth' t ch hr hsat hlow V).sub (t_sol_growth' t ch hr hsat hlow U))
    filter_upwards [eventually_ge_atTop w] with s hs
    rw [← t_prefixClosed_sol' t ch U hs, ← t_prefixClosed_sol' t ch V hs,
      sub_sub_sub_cancel_right, ← dist_rank_of_le (t_sol_le_of_lat_le t ch huv s)]
    exact Hom.dist_comap_le ..
  obtain ⟨C, a, b, k⟩ := h
  exact (dist_triangle_left _ _ (t.sol C w)).trans ((add_le_add (dist_le a) (dist_le b)).trans k)

theorem t_near_deg (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    {A B : t.Hist} {r : ℝ} (h : tNear t A B r) (X : t.Cut) :
    |t.deg A X - t.deg B X| ≤ r := by
  have hle_top (v : AllVPlace D.K) : t.red v X ≤ t.red v ⊤ := by
    by_cases ha : t.Adm X
    · exact t_red_mono' t ch hr hsat hlow v ha (subset_closure (s := {Z | t.Small Z}) (t_cheap_top' t hr hsat).1) le_top
    · rw [Tape.red, ite_eq_right ha]; exact bot_le
  obtain ⟨C, a, b, k⟩ := h
  have d := add_le_add (t_deg_diff_mono t a hle_top) (t_deg_diff_mono t b hle_top)
  exact abs_le.mpr (by constructor <;> linarith [t_deg_mono t a X, t_deg_mono t b X])

theorem t_near_cons (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    {A B : t.Hist} {r : ℝ} (h : tNear t A B r)
    (m : Move D.K t.Cut) {X Y : t.Cut} (hX : t.Adm X) (hY : t.Adm Y) :
    tNear t ({m with X := X} :: A) ({m with X := Y} :: B) (moveCost m * dist X Y + r) := by
  obtain ⟨C, a, b, k⟩ := h
  obtain ⟨x, hx, lx, -⟩ := t_read_seq t hr hsat hX
  obtain ⟨y, hy, ly, -⟩ := t_read_seq t hr hsat hY
  have had : t.Adm (X ⊓ Y) :=
    isClosed_closure.mem_of_tendsto ((continuous_inf.tendsto (X, Y)).comp (lx.prodMk_nhds ly))
      (Eventually.of_forall fun n => (subset_closure (s := {Z | t.Small Z}) (t_small_inf' t hr hsat (hx n) (hy n))))
  have mono_c {U V : t.Hist} (huv : ∀ v, t.lat U v ≤ t.lat V v) {P Q : t.Cut}
      (hP : t.Adm P) (hQ : t.Adm Q) (hpq : P ≤ Q) (v : AllVPlace D.K) :
      t.lat ({m with X := P} :: U) v ≤ t.lat ({m with X := Q} :: V) v := by
    classical
    simp only [t_lat_cons]
    split
    · exact sub_part_mono (t_red_mono' t ch hr hsat hlow v hP hQ hpq) (huv v)
        (Lat.down_mono m.d (huv v))
    · exact huv v
  refine ⟨_, mono_c a had hX inf_le_left, mono_c b had hY inf_le_right, ?_⟩
  rw [t_deg_cons_top' t ch hr hsat hlow hX, t_deg_cons_top' t ch hr hsat hlow had,
    t_deg_cons_top' t ch hr hsat hlow hY, dist_eq_d1, d1, gap_eq, gap_eq, inf_comm Y X]
  dsimp only [moveCost]
  linarith

theorem t_close_history' (hr : RegisterOk t) (hsat : SaturationOk t) (hlow : t.digit = sqLow S)
    {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε) := by
  have near_inst {C : t.Hist} (hC : C.On t.Adm) {δ : ℝ} {f : t.Cut → t.Cut}
      (hf : C.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ)) :
      tNear t (C.instCut f) C (histCost C * δ) := by
    induction C with
    | nil => exact ⟨[], fun _ => le_rfl, fun _ => le_rfl, by simp [History.instCut, histCost]⟩
    | cons m C ih =>
      simp only [History.instCut, List.map_cons, histCost, add_mul]
      have hn := t_near_cons t ch hr hsat hlow
        (ih (fun _ hm => hC _ (by simp [hm])) (fun _ hm => hf _ (by simp [hm])))
        m (hf m (by simp)).1 (hC m (by simp))
      exact let ⟨K, a, b, l⟩ := hn
        ⟨K, a, b, l.trans (add_le_add
          (mul_le_mul_of_nonneg_left (hf m (by simp)).2.le (moveCost_nonneg m)) le_rfl)⟩
  have h : 0 < histCost B + 1 := add_pos_of_nonneg_of_pos (histCost_nonneg B) zero_lt_one
  refine ⟨ε / (histCost B + 1), div_pos hε h, fun f hf => ?_⟩
  have k : histCost B * (ε / (histCost B + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ h]
    linarith
  have n := near_inst hB hf
  exact ⟨fun w => (t_near_sol t ch hr hsat hlow n w).trans_lt k,
    fun X => (t_near_deg t ch hr hsat hlow n X).trans_lt k⟩

theorem t_neutral_cons_small (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) {B : t.Hist} (ih : ∀ w, (S.V w).deg (t.sol B w) = 0)
    {m : Move D.K t.Cut} (hm : t.Small m.X) :
    ∀ w, (S.V w).deg (t.sol (m :: B) w) = 0 := by
  obtain ⟨f, hne, hsc, hf, hc, hdiv⟩ := op_small_scalar (S := D.S) (G := Gate) (n := D.n) (VPlaceRep m.v.2) m.nonneg
  rw [vplace_mk_rep] at hc
  let bridge : S.Sections :=
    fun w => t.sec B m.X w ⊔ (S.send f (w - moveCost m) w).map (t.sol B (w - moveCost m))
  have wc (w : ℝ) : w - moveCost m + Op.cost D.n f ≤ w := by
    dsimp only [moveCost]; linarith
  have hle : bridge ≤ t.sol (m :: B) := fun w =>
    sup_le (t_sol_cons' t ch hr hsat hlow hm B w)
      (t_sol_shift' t ch hr hsat hlow m B hf hsc hdiv (wc w))
  have hlen (w : ℝ) : len (bridge w) =
      len (t.sol B (w - moveCost m)) + len (t.sec B m.X w) - len (t.sec B m.X (w - moveCost m)) := by
    have e : t.sol B (w - moveCost m) ⊓ (S.send f (w - moveCost m) w).comap (t.sec B m.X w) =
        t.sec B m.X (w - moveCost m) := by
      rw [Tape.sec, Hom.comap_inf, hsat.comap_sat_scalar hf hsc hne (wc w), ← inf_assoc,
        inf_eq_left.mpr (((S.send f (w - moveCost m) w).gc ..).mp
          (t_module_sol' t ch hr hsat hlow B hf hsc (wc w)))]
      rfl
    rw [show bridge w = (S.send f (w - moveCost m) w).map (t.sol B (w - moveCost m)) ⊔ t.sec B m.X w
      from sup_comm _ _, ← e, ← Hom.len_grade (S.send f (w - moveCost m) w)]
    ring
  have hdist : Tendsto (fun w => dist (bridge w) (t.sol (m :: B) w)) atTop (𝓝 0) := by
    have h1 := t_sol_growth' t ch hr hsat hlow B
    have h2 := t_sec_growth' t ch hr hsat hlow B hm
    have h3 : Tendsto (fun w => len (t.sol (m :: B) w) - w) atTop
        (𝓝 (t.deg B ⊤ - moveCost m * (1 - len m.X))) :=
      t_deg_cons_top' t ch hr hsat hlow (subset_closure (s := {Z | t.Small Z}) hm) B ▸ t_sol_growth' t ch hr hsat hlow (m :: B)
    have ht : Tendsto (fun w => w - moveCost m) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have ht' := (((h3.sub (h1.comp ht)).sub h2).add (h2.comp ht)).add_const
      (moveCost m * (1 - len m.X))
    rw [show t.deg B ⊤ - moveCost m * (1 - len m.X) - t.deg B ⊤ - t.deg B m.X + t.deg B m.X +
      moveCost m * (1 - len m.X) = 0 by ring] at ht'
    refine ht'.congr fun w => ?_
    rw [dist_rank_of_le (hle w), hlen w]
    simp only [Function.comp_apply]
    ring
  intro w
  have htend : Tendsto (fun u => (S.send 1 w u).comap (bridge u)) atTop (𝓝 (t.sol (m :: B) w)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hdist)
    filter_upwards [eventually_ge_atTop w] with u hu
    rw [← t_prefixClosed_sol' t ch (m :: B) hu]
    exact Hom.dist_comap_le ..
  apply (wc_isClosed_neutral (S.neutral w)).mem_of_tendsto htend
  filter_upwards [eventually_ge_atTop w] with u hu
  exact wc_neutral_comap (S.neutral w) (S.neutral u)
    (S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hu))
    (wc_neutral_sup (S.neutral u) (wc_neutral_inf (S.neutral u) (ih u) (hsat.deg_sat m.X u))
      (wc_neutral_map (S.neutral _) (S.neutral u) (S.send_integral hf (wc u)) (ih _)))

theorem t_neutral_sol' (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) (B : t.Hist) : ∀ w, (S.V w).deg (t.sol B w) = 0 := by
  induction B with
  | nil => rw [t_sol_nil' t ch]; exact fun w => (S.neutral w).top
  | cons m B ih =>
    by_cases h : t.Adm m.X
    · obtain ⟨x, hx, lx, -⟩ := t_read_seq t hr hsat h
      intro w
      have l : Tendsto (fun n => t.sol ({m with X := x n} :: B) w)
          atTop (𝓝 (t.sol (m :: B) w)) := by
        have hnear (n : ℕ) : tNear t ({m with X := x n} :: B) (m :: B) (moveCost m * dist (x n) m.X + 0) :=
          t_near_cons t ch hr hsat hlow (r := 0) ⟨B, fun _ => le_rfl, fun _ => le_rfl, by simp⟩
            m (subset_closure (s := {Z | t.Small Z}) (hx n)) h
        have hlim : Tendsto (fun n => moveCost m * dist (x n) m.X + 0) atTop (𝓝 0) := by
          have hd : Tendsto (fun n => dist (x n) m.X) atTop (𝓝 0) :=
            tendsto_iff_dist_tendsto_zero.mp lx
          simpa using (hd.const_mul (moveCost m)).add_const 0
        exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
          (fun n => t_near_sol t ch hr hsat hlow (hnear n) w) hlim)
      exact (wc_isClosed_neutral (S.neutral w)).mem_of_tendsto l
        (Eventually.of_forall fun n =>
          t_neutral_cons_small t ch hr hsat hlow ih (m := {m with X := x n}) (hx n) w)
    · have hb := (t_cheap_bot' t).1
      have hv := t_verticalOk t ch hr hsat hlow
      have e (v : AllVPlace D.K) : t.red v m.X = t.red v ⊥ := by
        rw [Tape.red, ite_eq_right h]
        exact sub_eq_of_rank bot_le (by rw [hv.rank_red v (subset_closure (s := {Z | t.Small Z}) hb), Sub.rank_bot, Cut.len_bot])
      have k (v : AllVPlace D.K) : t.lat (m :: B) v = t.lat ({m with X := ⊥} :: B) v := by
        classical
        simp only [t_lat_cons, e]
      rw [le_antisymm (t_sol_le_of_lat_le t ch fun v => (k v).le)
        (t_sol_le_of_lat_le t ch fun v => (k v).ge)]
      exact t_neutral_cons_small t ch hr hsat hlow ih (m := {m with X := ⊥}) hb

theorem t_solutionsOk (hr : RegisterOk t) (hsat : SaturationOk t)
    (hlow : t.digit = sqLow S) : SolutionsOk t where
  sol_nil := t_sol_nil' t ch
  deg_sol := t_neutral_sol' t ch hr hsat hlow
  module_sol := t_module_sol' t ch hr hsat hlow
  prefixClosed_sol := t_prefixClosed_sol' t ch
  sol_act := t_sol_act' t ch hr hsat hlow
  sol_gate := t_sol_gate' t ch hr hsat hlow
  comap_sol_block := t_comap_sol_block' t ch hr hsat hlow
  sol_anti := t_sol_anti' t ch
  sol_cons := t_sol_cons' t ch hr hsat hlow
  sol_shift := t_sol_shift' t ch hr hsat hlow

end OnLatOnSol

end Conjectures.Bsd.ShaAvTapeP457SolProfHn
