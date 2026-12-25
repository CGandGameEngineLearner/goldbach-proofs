import Conjectures.Bsd.ShaAvTapeP457SolProfHn.SpotBase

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
open Conjectures.Bsd.ShaAvTapeV1
open OAI.NumberTheory.ShaFiniteness.Tape (Slope)

/-! ## Modules, sections, and sampling -/

section ModulesAndSampling
open Stage.Obj
variable {D : Script} {S : Square D}

def sqNeutral (S : Square D) (T : S.Sections) : Prop :=
  ∀ w, (S.V w).Neutral (T w)

theorem sq_module_inf {T U : S.Sections} (h : S.Module T) (k : S.Module U) :
    S.Module (T ⊓ U) := by
  intro f hf hsc v w hw
  rw [Pi.inf_apply, Pi.inf_apply]
  exact le_inf ((Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Hom.map_mono _ inf_le_right).trans (k hf hsc hw))

theorem sq_module_iInf {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨅ i, F i) := by
  intro f hf hsc v w hw
  rw [iInf_apply, iInf_apply]
  refine le_iInf fun i => ?_
  exact (Hom.map_mono _ (iInf_le (fun j => F j v) i)).trans (h i hf hsc hw)

theorem sq_mod_one {T : S.Sections} (h : S.Module T) {v w : ℝ} (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D) (script_wc_one hw)

theorem sq_mod_pow {T : S.Sections} (h : S.Module T) (q : Nat.Primes)
    {d v w : ℝ} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).map (T v) ≤ T w :=
  h (op_good_qpow (n := D.n) q hd).1 (script_scalar_pow D q d) (script_wc_pow q hd hw)

theorem sq_mod_len_mono {T : S.Sections} (h : S.Module T) :
    Monotone (fun w => len (T w)) := by
  intro v w hw
  dsimp only
  rw [← Hom.len_map_of_injective (cab_send_one_inj S.toCabinet hw)]
  exact len_mono (sq_mod_one h hw)

theorem sq_mod_len_add {T : S.Sections} (h : S.Module T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    len (T a) + len (T b) ≤ len (T (a + b)) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h1 : (S.send 1 b (a + b)).map (T b) ≤ T (a + b) := sq_mod_one h (by linarith)
  have h2 : (S.send (scriptPow D p b) a (a + b)).map (T a) ≤ T (a + b) :=
    sq_mod_pow h p hb le_rfl
  have hl := AR.len_val ((S.send 1 b (a + b)).map (T b))
    ((S.send (scriptPow D p b) a (a + b)).map (T a))
  rw [Hom.len_map_of_injective (cab_send_one_inj S.toCabinet (by linarith)),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet p hb le_rfl),
    bot_unique (le_trans (inf_le_inf (Hom.map_le_range ..) (Hom.map_le_range ..))
      (S.radix p hb ha (add_comm a b)).le),
    Cut.len_bot, zero_add] at hl
  have hle := hl.symm.le.trans (len_mono (sup_le h1 h2))
  linarith

def sqSample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) :
    (S.V d).obj.Cut :=
  ⨆ w, (sqLow S q d w).map (T w)

theorem sq_low_le_sample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) (w : ℝ) :
    (sqLow S q d w).map (T w) ≤ sqSample S q d T :=
  le_iSup (fun v => (sqLow S q d v).map (T v)) w

theorem sq_le_sample (S : Square D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) :
    T d ≤ sqSample S q d T := by
  have := sq_low_le_sample S q d T d
  rwa [sqLow_self, hom_one_map] at this

theorem sq_sample_mono (S : Square D) (q : Nat.Primes) (d : ℝ) :
    Monotone (sqSample S q d) :=
  fun _ _ h => iSup_mono fun w => Hom.map_mono _ (h w)

theorem sq_lowAct_sample (S : Square D) (q : Nat.Primes) (d : ℝ)
    {T U : S.Sections} {f : D.R} {c : ℝ} (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c)
    (h : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (sqLowAct S q d f).map (sqSample S q d T) ≤ sqSample S q d U := by
  rw [sqSample, hom_map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map, ← sqLow_send S q d hf (show w + Op.cost D.n f ≤ w + c by linarith),
    Hom.comp_map]
  exact (Hom.map_mono _ (h w)).trans (sq_low_le_sample ..)

theorem sq_mod_stable_sample {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    {f : D.R} (h : S.Module T) (hf : Op.Good D.n f) (hsc : OpScalar f) :
    (sqLowAct S q d f).map (sqSample S q d T) ≤ sqSample S q d T :=
  sq_lowAct_sample S q d hf le_rfl (fun _ => h hf hsc le_rfl)

theorem sq_neutral_sample {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    (h : sqNeutral S T) : (S.V d).Neutral (sqSample S q d T) :=
  wc_neutral_iSup (S.neutral d) fun w =>
    wc_neutral_map (S.neutral w) (S.neutral d) (sqLow_integral S q d w) (h w)

theorem sq_mod_mono_low {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    (h : S.Module T) : Monotone (fun w => (sqLow S q d w).map (T w)) := by
  intro v w hw; dsimp only
  rw [← sqLow_prefix S q d hw, Hom.comp_map]
  exact Hom.map_mono _ (sq_mod_one h hw)

theorem sq_low_sample (S : Square D) (q : Nat.Primes) {a d : ℝ} (ha : a ≤ d) (T : S.Sections) :
    (sqLow S q a d).map (sqSample S q d T) = sqSample S q a T := by
  rw [sqSample, hom_map_iSup, sqSample]
  exact iSup_congr fun w => by rw [← Hom.comp_map, sqLow_low S q ha]

theorem sq_len_low (S : Square D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (T : S.Sections) (hw : v + d = w) :
    len ((sqLow S q d w).map (T w)) =
      len (T w) - len ((S.send (scriptPow D q d) v w).comap (T w)) := by
  rw [Hom.len_map, AR.gap_eq, sqLow_ker S q hd, show w - d = v by linarith, inf_comm,
    ← Hom.map_comap, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinet q hd hw.le)]

theorem sq_module_top (S : Square D) : S.Module ⊤ := fun _ _ _ _ _ _ => le_top

end ModulesAndSampling

/-! ## Observations and simultaneous test exhaustion -/

section ObserveSec
open Stage.Obj
variable {D : Script} (S : Square D)

structure SqObserve where
  obj : S.W.C.Obj
  e (w : ℝ) : Hom (S.V w).obj obj
  pre {v w : ℝ} (h : v ≤ w) : (e w).comp (S.send 1 v w) = e v
  mod : S.Module (fun w => (e w).ker)

namespace SqObserve
variable {S} (A B : SqObserve S)

def image (T : S.Sections) : A.obj.Cut := ⨆ w, (A.e w).map (T w)
def test (X : A.obj.Cut) : S.Sections := fun w => (A.e w).comap X

theorem image_mono : Monotone A.image :=
  fun _ _ h => iSup_mono fun w => Hom.map_mono _ (h w)

theorem le_image (T : S.Sections) (w : ℝ) : (A.e w).map (T w) ≤ A.image T :=
  le_iSup (fun v => (A.e v).map (T v)) w

theorem test_mono : Monotone A.test := fun _ _ h _ => Hom.comap_mono _ h

def Separates : Prop := ∀ T, S.Module T → A.image (T ⊓ B.test ⊥) = A.image T

theorem separates_scalar {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
    (ha : ∀ v w, v + Op.cost D.n f ≤ w → (A.e w).comp (S.send f v w) = A.e v)
    (hb : ∀ v w, v + Op.cost D.n f ≤ w → (B.e w).comp (S.send f v w) = 0) :
    A.Separates B := by
  intro T hT
  refine le_antisymm (A.image_mono inf_le_left) (iSup_le fun v => ?_)
  rw [← ha v _ le_rfl, Hom.comp_map]
  refine (Hom.map_mono _ ?_).trans (A.le_image _ _)
  refine le_inf (hT hf hsc le_rfl) (((B.e _).gc ..).mp ?_)
  rw [← Hom.comp_map, hb _ _ le_rfl]
  simp [Hom.zero_map]

variable {ι : Type*} (P : ι → SqObserve S)

def tests (X : ∀ i, (P i).obj.Cut) (s : Finset ι) : S.Sections :=
  ⨅ i ∈ s, (P i).test (X i)

theorem module_tests_bot (s : Finset ι) : S.Module (tests P ⊥ s) :=
  sq_module_iInf fun i => sq_module_iInf fun _ => (P i).mod

theorem tests_mono (s : Finset ι) {X Y : ∀ i, (P i).obj.Cut} (h : X ≤ Y) :
    tests P X s ≤ tests P Y s :=
  iInf_mono fun i => iInf_mono fun _ => (P i).test_mono (h i)

theorem tests_empty (X : ∀ i, (P i).obj.Cut) : tests P X ∅ = ⊤ := by simp [tests]

theorem tests_insert [DecidableEq ι] (X : ∀ i, (P i).obj.Cut) (i : ι) (s : Finset ι) :
    tests P X (insert i s) = (P i).test (X i) ⊓ tests P X s := by
  apply eq_of_forall_le_iff; intro Y
  simp [tests, or_imp, forall_and]

theorem le_tests (X : ∀ i, (P i).obj.Cut) (s : Finset ι) (w : ℝ) (Y : (S.V w).obj.Cut) :
    Y ≤ tests P X s w ↔ ∀ i ∈ s, ((P i).e w).map Y ≤ X i := by
  simp only [tests, iInf_apply, le_iInf_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => ((P _).e w).gc _ _ |> Iff.symm

variable {T : S.Sections}

theorem tendsto_image (h : S.Module T) :
    Tendsto (fun w => (A.e w).map (T w)) atTop (𝓝 (A.image T)) := by
  refine tendsto_atTop_iSup fun v w hw => ?_
  rw [← A.pre hw, Hom.comp_map]
  exact Hom.map_mono _ (sq_mod_one h hw)

theorem image_tests_bot (h : S.Module T) (s : Finset ι) (ha : ∀ i ∈ s, A.Separates (P i)) :
    A.image (T ⊓ tests P ⊥ s) = A.image T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [tests_empty, inf_top_eq]
  | insert i s _ ih =>
    rw [tests_insert, Pi.bot_apply, inf_comm ((P i).test _), ← inf_assoc,
      (ha i (by simp)) _ (sq_module_inf h (module_tests_bot P s))]
    exact ih fun j hj => ha _ (Finset.mem_insert_of_mem hj)

private theorem sq_tendsto_gap {L : Type*} [RankLat L] {ι : Type*} {l : Filter ι}
    {A B : ι → L} {a b : L} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => gap (A i) (B i)) l (𝓝 (gap a b)) := by
  have hs : Tendsto (fun i => len (A i ⊔ B i) - len (B i)) l (𝓝 (len (a ⊔ b) - len b)) :=
    (continuous_len.continuousAt.tendsto.comp ((continuous_sup.tendsto (a, b)).comp (hA.prodMk_nhds hB))).sub
      (continuous_len.continuousAt.tendsto.comp hB)
  rw [gap_eq_sup]
  exact hs.congr fun i => (gap_eq_sup (A i) (B i)).symm

private theorem tendsto_step (h : S.Module T) (s : Finset ι)
    (ha : ∀ i ∈ s, A.Separates (P i)) (X : ∀ i, (P i).obj.Cut) (Y : A.obj.Cut) :
    Tendsto (fun w => gap ((A.e w).map (T w ⊓ tests P X s w)) Y)
      atTop (𝓝 (gap (A.image T) Y)) := by
  have hm : S.Module (T ⊓ tests P ⊥ s) := sq_module_inf h (module_tests_bot P s)
  have l' := A.tendsto_image (T := T ⊓ tests P ⊥ s) hm
  rw [A.image_tests_bot P h s ha] at l'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (sq_tendsto_gap l' tendsto_const_nhds)
    (sq_tendsto_gap (A.tendsto_image h) tendsto_const_nhds)
    (fun w => gap_mono_left (Hom.map_mono _ (inf_le_inf le_rfl (tests_mono P s bot_le w))) Y)
    (fun w => gap_mono_left (Hom.map_mono _ inf_le_left) Y)

theorem tendsto_tests (h : S.Module T) (s : Finset ι)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).Separates (P j)) (X : ∀ i, (P i).obj.Cut) :
    Tendsto (fun w => gap (T w) (tests P X s w)) atTop
      (𝓝 (∑ i ∈ s, gap ((P i).image T) (X i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tests_empty, gap_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tests_insert]
    have e := ih fun _ h₁ _ h₂ =>
      hp _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂)
    have l := (P i).tendsto_step P h s (fun j hj =>
      hp _ (by simp) _ (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)) X (X i)
    refine (l.add e).congr fun w => ?_
    rw [Hom.gap_map, Pi.inf_apply, test, gap_eq, gap_eq, gap_eq, inf_assoc,
      inf_comm (tests P X s w)]
    ring

end SqObserve

def sqLowObs (S : Square D) (q : Nat.Primes) (d : ℝ) : SqObserve S where
  obj := (S.V d).obj
  e := sqLow S q d
  pre := sqLow_prefix S q d
  mod := by
    intro f hf _ v w hw x hx
    obtain ⟨y, hy, rfl⟩ := Hom.mem_map.mp hx
    rw [Hom.mem_ker, ← Hom.comp_apply, sqLow_send S q d hf hw, Hom.comp_apply,
      Hom.mem_ker.mp hy, map_zero]

theorem sq_lowObs_separates (S : Square D) {p q : Nat.Primes} (hp : p ≠ q) (d e : ℝ) :
    (sqLowObs S p d).Separates (sqLowObs S q e) := by
  obtain ⟨g, hg, hs, l, r⟩ := sq_low_separate S hp d e
  refine SqObserve.separates_scalar _ _ hg hs (fun _ _ hw => ?_) (fun _ _ hw => ?_)
  · change (sqLow S p d _).comp _ = _
    rw [sqLow_send S p d hg hw, l]; rfl
  · change (sqLow S q e _).comp _ = _
    rw [sqLow_send S q e hg hw, r, hom_zero_comp]; rfl

end ObserveSec

/-! ## Slope, sampling rank, defect, readout limit, spot rank, and rebate -/

section TapeDigits
open Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S) (hr : RegisterOk t) (hsat : SaturationOk t)

include hr in
private theorem t_take_mono : Monotone t.take :=
  fun _ _ h => inf_eq_left.mp (by rw [← hr.take_inf, inf_eq_left.mpr h])

include hr in
private theorem t_len_top : len (⊤ : t.Cut) = 1 := by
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

include hr in
private theorem t_len_le_one (X : t.Cut) : len X ≤ 1 :=
  (len_mono le_top).trans_eq (t_len_top t hr)

include hsat in
private theorem t_sat_mono : Monotone t.sat := by
  intro X Y h
  exact inf_eq_left.mp ((hsat.sat_inf X Y).symm.trans (by rw [inf_eq_left.mpr h]))

include hsat in
theorem t_sat_top : t.sat ⊤ = ⊤ :=
  le_antisymm le_top (hsat.le_sat (sq_module_top S) (fun w => (S.neutral w).top) le_top)

include hr in
private theorem t_len_generic_of_slope {T : S.Sections} {r : ℝ}
    (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine hr.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    (fun n => ?_)
  rw [Square.evalLong, Hom.len_map_of_injective (sq_ev_long S n).1]
  rfl

include hr in
private theorem t_slope_generic {T : S.Sections} (h : S.Module T) :
    Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r, hr'⟩ := Slope.exists_superadditive (Cut.len_nonneg _) (sq_mod_len_mono h)
    (fun _ _ => sq_mod_len_add h) (fun _ hw => sq_V_len_le S hw _)
  rwa [t_len_generic_of_slope t hr hr']

include hr in
private theorem t_len_sample_le (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) {T : S.Sections}
    (h : S.Module T) : len (sqSample S q d T) ≤ d * len (t.generic T) := by
  refine rank_iSup_le (sq_mod_mono_low q d h) (fun w => (t_slope_generic t hr h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (sq_mod_mono_low q d h (show w ≤ v + d by linarith))).trans ?_
  rw [sq_len_low S q hd T rfl]
  exact sub_le_sub_left (len_mono (((S.send (scriptPow D q d) v (v + d)).gc _ _).mp
    (sq_mod_pow h q hd le_rfl))) _

include hsat in
private theorem t_len_low_sat (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (X : t.Cut) (v : ℝ) :
    len ((sqLow S q d (v + d)).map (t.sat X (v + d))) =
      len (t.sat X (v + d)) - len (t.sat X v) := by
  rw [sq_len_low S q hd _ rfl]
  have hc := hsat.comap_sat_scalar (f := scriptPow D q d) (op_good_qpow q hd).1
    (script_scalar_pow D q d) (script_pow_ne_zero D q d)
    (script_wc_pow q hd (show v + d ≤ v + d from le_rfl)) X
  rw [hc]

include hr hsat in
private theorem t_len_sample_sat (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (X : t.Cut) :
    len (sqSample S q d (t.sat X)) = d * len (t.generic (t.sat X)) := by
  refine (t_len_sample_le t hr q hd (hsat.module_sat X)).antisymm
    ((t_slope_generic t hr (hsat.module_sat X)).upper hd (.of_forall fun v => ?_))
  rw [add_comm (len _), ← sub_le_iff_le_add, ← t_len_low_sat t hsat q hd]
  exact len_mono (sq_low_le_sample ..)

include hsat in
private theorem t_len_sat_le {X : t.Cut} {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) ≤ w * len X :=
  (hsat.len_le_generic (hsat.module_sat X) hw).trans
    (mul_le_mul_of_nonneg_left (len_mono (hsat.generic_sat_le X)) hw)

include hr hsat in
theorem t_len_sat_increment {a b : ℝ} (hab : a ≤ b) (X : t.Cut) :
    len (t.sat X b) ≤ len (t.sat X a) + (b - a) * len X := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hc : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 := t_len_low_sat t hsat q hc X a
  rw [show a + (b - a) = b by ring] at h1
  have h2 := (len_mono (sq_low_le_sample S q (b - a) (t.sat X) b)).trans_eq
    (t_len_sample_sat t hr hsat q hc X)
  have h3 := mul_le_mul_of_nonneg_left (len_mono (hsat.generic_sat_le X)) hc
  linarith

include hsat in
private theorem t_map_sat_le {f : D.R} (hf : Op.Good D.n f) {w w' : ℝ}
    (hw : w + Op.cost D.n f ≤ w') {X Y : t.Cut} (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sat X w) ≤ t.sat Y w' := by
  rw [(S.send f w w').gc, ← hsat.sat_act hf hw Y]
  exact t_sat_mono t hsat (((t.act f).gc ..).mp h) w

private theorem t_small_defect_le {X : t.Cut} (hX : t.Small X) (w : ℝ) :
    w * len X - len (t.sat X w) ≤ t.ht X :=
  le_ciSup (f := fun v => v * len X - len (t.sat X v)) (by
    obtain ⟨c, hc⟩ := hX
    exact ⟨c, by rintro _ ⟨v, rfl⟩; linarith [hc v]⟩) w

private theorem t_ht_nonneg {X : t.Cut} (hX : t.Small X) : 0 ≤ t.ht X :=
  (show (0 : ℝ) = 0 * len X - len (t.sat X 0) from by
    rw [zero_mul, cab_bot_V S.toCabinet le_rfl (t.sat X 0), Cut.len_bot, sub_zero]).trans_le
    (t_small_defect_le t hX 0)

private def t_defect (X : t.Cut) (w : ℝ) : ℝ := w * len X - len (t.sat X w)

include hr hsat in
private theorem t_defect_mono (X : t.Cut) : Monotone (t_defect t X) := by
  intro a b hab
  unfold t_defect
  linarith [t_len_sat_increment t hr hsat hab X]

include hsat in
private theorem t_defect_nonneg (X : t.Cut) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ t_defect t X w :=
  sub_nonneg.mpr (t_len_sat_le t hsat hw)

private theorem t_bound_iff (X : t.Cut) (r : ℝ) :
    t.Small X ∧ t.ht X ≤ r ↔ ∀ w, t_defect t X w ≤ r :=
  ⟨fun h w => (t_small_defect_le t h.1 w).trans h.2,
   fun h => ⟨⟨r, fun w => by have := h w; unfold t_defect at this; linarith⟩, ciSup_le h⟩⟩

include hr hsat in
private theorem t_bound_eventually {X : t.Cut} {r : ℝ}
    (h : ∀ᶠ w in atTop, t_defect t X w ≤ r) : t.Small X ∧ t.ht X ≤ r := by
  refine (t_bound_iff t X r).mpr fun w => ?_
  obtain ⟨v, hv, h'⟩ := ((eventually_ge_atTop w).and h).exists
  exact (t_defect_mono t hr hsat X hv).trans h'

include hr hsat in
private theorem t_small_eventually {X : t.Cut} {r : ℝ}
    (h : ∀ᶠ w in atTop, t_defect t X w ≤ r) : t.Small X :=
  (t_bound_eventually t hr hsat h).1

include hsat in
private theorem t_len_sat_cheap {X : t.Cut} (hX : t.Cheap X) {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) = w * len X := by
  have h1 := t_len_sat_le t hsat (X := X) hw
  have h2 := t_small_defect_le t hX.1 w
  rw [hX.2] at h2
  linarith

private theorem t_grade_deficit (f : D.R) (X Y : t.Cut) (w c : ℝ)
    (hk : t.sat (X ⊓ (t.act f).comap Y) w =
      t.sat X w ⊓ (S.send f w (w + c)).comap (t.sat Y (w + c)))
    (hi : (S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c) ≤
      t.sat ((t.act f).map X ⊔ Y) (w + c)) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t_defect t K w + t_defect t I (w + c) +
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c)) =
      t_defect t X w + t_defect t Y (w + c) + c * (len I - len Y) := by
  have e := (t.act f).gap_map X Y
  have k := (S.send f w (w + c)).gap_map (t.sat X w) (t.sat Y (w + c))
  rw [gap_eq_sup, gap_eq] at e k
  dsimp only [t_defect]
  rw [hk, gap_eq, inf_eq_right.mpr hi]
  linear_combination w * e - k

include hr hsat in
private theorem t_grade_bound {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (hX : t.Small X) (hY : t.Small Y) (w : ℝ) :
    let c := Op.cost D.n f
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t_defect t K w + t_defect t I (w + c) +
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c))
      ≤ t.ht X + t.ht Y + c := by
  intro c K I
  rw [show t_defect t K w + t_defect t I (w + c) +
        gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c)) =
      t_defect t (X ⊓ (t.act f).comap Y) w + t_defect t ((t.act f).map X ⊔ Y) (w + Op.cost D.n f) +
        gap (t.sat ((t.act f).map X ⊔ Y) (w + Op.cost D.n f))
          ((S.send f w (w + Op.cost D.n f)).map (t.sat X w) ⊔ t.sat Y (w + Op.cost D.n f)) from rfl]
  rw [t_grade_deficit t f X Y w (Op.cost D.n f)
    (by rw [hsat.sat_inf, Pi.inf_apply, hsat.sat_act hf le_rfl])
    (sup_le (t_map_sat_le t hsat hf le_rfl le_sup_left) (t_sat_mono t hsat le_sup_right _))]
  have hc := op_cost_nonneg (Fits.large D.S (n := D.n)) hf
  have hlen1 := t_len_le_one t hr ((t.act f).map X ⊔ Y)
  have h1 := t_small_defect_le t hX w
  have h2 := t_small_defect_le t hY (w + Op.cost D.n f)
  have h3 : Op.cost D.n f * (len ((t.act f).map X ⊔ Y) - len Y) ≤ Op.cost D.n f :=
    mul_le_of_le_one_right hc ((sub_le_self _ (Cut.len_nonneg _)).trans hlen1)
  dsimp only [t_defect, c] at h1 h2 ⊢
  linarith

include hr hsat in
private theorem t_grade_parts {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (hX : t.Small X) (hY : t.Small Y) {w : ℝ} (hw : 0 ≤ w) :
    let c := Op.cost D.n f
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    let r := t.ht X + t.ht Y + c
    t_defect t K w ≤ r ∧ t_defect t I w ≤ r ∧
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c)) ≤ r := by
  intro c K I r
  have g := t_grade_bound t hr hsat hf hX hY w
  have hc := op_cost_nonneg (Fits.large D.S (n := D.n)) hf
  have hw' : w ≤ w + c := le_add_of_nonneg_right hc
  have hK := t_defect_nonneg t hsat K hw
  have hI := t_defect_nonneg t hsat I (hw.trans hw')
  have hmono := t_defect_mono t hr hsat I hw'
  exact ⟨by linarith [gap_nonneg (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c))],
         by linarith [gap_nonneg (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c))],
         by linarith⟩

include hr hsat in
private theorem t_small_grade {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (hX : t.Small X) (hY : t.Small Y) :
    t.Small (X ⊓ (t.act f).comap Y) ∧ t.Small ((t.act f).map X ⊔ Y) :=
  ⟨t_small_eventually t hr hsat ((eventually_ge_atTop 0).mono fun _ hw => (t_grade_parts t hr hsat hf hX hY hw).1),
   t_small_eventually t hr hsat ((eventually_ge_atTop 0).mono fun _ hw => (t_grade_parts t hr hsat hf hX hY hw).2.1)⟩

/-! ### Readout limit (from Tape.ReadLimit) -/

include hr hsat in
theorem t_len_sample_sat_small (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Small X) :
    len (sqSample S q d (t.sat X)) = max d 0 * len X := by
  rcases le_total 0 d with hd | hd
  · rw [t_len_sample_sat t hr hsat q hd, hsat.generic_sat h, max_eq_left hd]
  · rw [cab_bot_V S.toCabinet hd (sqSample S q d (t.sat X)), Cut.len_bot, max_eq_right hd, zero_mul]

include hr hsat in
theorem t_gap_lowAct_sample (q : Nat.Primes) (d : ℝ) {f : D.R} (hf : Op.Good D.n f)
    {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) :
    gap ((sqLowAct S q d f).map (sqSample S q d (t.sat X))) (sqSample S q d (t.sat Y)) ≤
      max d 0 * gap ((t.act f).map X) Y := by
  rw [gap_eq_sup, gap_eq_sup, mul_sub,
    ← t_len_sample_sat_small t hr hsat q d (t_small_grade t hr hsat hf h k).2,
    ← t_len_sample_sat_small t hr hsat q d k]
  refine sub_le_sub_right (len_mono (sup_le ?_ ?_)) _
  · exact sq_lowAct_sample S q d hf le_rfl (fun _ => t_map_sat_le t hsat hf le_rfl le_sup_left)
  · exact sq_sample_mono S q d (t_sat_mono t hsat le_sup_right)

include hr hsat in
theorem t_sample_lip (q : Nat.Primes) (d : ℝ) :
    LipschitzOnWith ⟨max d 0, le_max_right ..⟩
      (fun X => sqSample S q d (t.sat X)) {X | t.Small X} := by
  refine .of_dist_le_mul fun _ h _ k => ?_
  rw [dist_eq_d1, dist_eq_d1]
  have h1 := t_gap_lowAct_sample t hr hsat q d (op_good_one (Fits.large D.S (n := D.n))).1 h k
  have h2 := t_gap_lowAct_sample t hr hsat q d (op_good_one (Fits.large D.S (n := D.n))).1 k h
  rw [sqLowAct_one, hr.act_one, hom_one_map, hom_one_map] at h1 h2
  dsimp only [d1]; exact (add_le_add h1 h2).trans_eq (by rw [← mul_add]; rfl)

def t_readFn (q : Nat.Primes) (d : ℝ) (X : t.Cut) : (S.V d).obj.Cut :=
  limUnder (𝓝[{Y | t.Small Y}] X) (fun Y => sqSample S q d (t.sat Y))

include hr hsat in
theorem t_tendsto_sample (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Adm X) :
    Tendsto (fun Y => sqSample S q d (t.sat Y)) (𝓝[{Y | t.Small Y}] X) (𝓝 (t_readFn t q d X)) := by
  have _ : (𝓝[{Y | t.Small Y}] X).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have hc : Cauchy (𝓝[{Y | t.Small Y}] X) :=
    cauchy_iff_exists_le_nhds.mpr ⟨X, nhdsWithin_le_nhds⟩
  exact (hc.map_of_le (t_sample_lip t hr hsat q d).uniformContinuousOn inf_le_right).le_nhds_lim

include hr hsat in
theorem t_read_eq_sample (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Small X) :
    t_readFn t q d X = sqSample S q d (t.sat X) := by
  have _ : (𝓝[{Y | t.Small Y}] X).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure h)
  exact ((t_sample_lip t hr hsat q d).continuousOn X h).tendsto.limUnder_eq

include hr hsat in
theorem t_read_seq {X : t.Cut} (h : t.Adm X) :
    ∃ x : ℕ → t.Cut, (∀ n, t.Small (x n)) ∧ Tendsto x atTop (𝓝 X) ∧
      ∀ p a, Tendsto (fun n => sqSample S p a (t.sat (x n))) atTop (𝓝 (t_readFn t p a X)) := by
  obtain ⟨x, hx, l⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨x, hx, l, fun _ _ => (t_tendsto_sample t hr hsat _ _ h).comp
    (tendsto_nhdsWithin_iff.mpr ⟨l, .of_forall hx⟩)⟩

include hr hsat in
theorem t_neutral_read' (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Adm X) :
    (S.V d).Neutral (t_readFn t q d X) := by
  obtain ⟨x, _, _, l⟩ := t_read_seq t hr hsat h
  exact (wc_isClosed_neutral (S.neutral d)).mem_of_tendsto (l q d)
    (.of_forall fun _ => sq_neutral_sample q d (hsat.deg_sat _))

include hr hsat in
theorem t_len_read_any (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Adm X) :
    len (t_readFn t q d X) = max d 0 * len X := by
  obtain ⟨x, hx, e, l⟩ := t_read_seq t hr hsat h
  exact tendsto_nhds_unique_of_eventuallyEq
    (continuous_len.continuousAt.tendsto.comp (l q d))
    ((continuous_len.continuousAt.tendsto.comp e).const_mul _)
    (.of_forall fun n => t_len_sample_sat_small t hr hsat q d (hx n))

include hr hsat in
theorem t_gap_lowAct_read (q : Nat.Primes) (d : ℝ) {f : D.R} (hf : Op.Good D.n f)
    {X Y : t.Cut} (h : t.Adm X) (k : t.Adm Y) :
    gap ((sqLowAct S q d f).map (t_readFn t q d X)) (t_readFn t q d Y) ≤
      max d 0 * gap ((t.act f).map X) Y := by
  obtain ⟨x, hx, e, l⟩ := t_read_seq t hr hsat h
  obtain ⟨y, hy, g, m⟩ := t_read_seq t hr hsat k
  exact le_of_tendsto_of_tendsto'
    (SqObserve.sq_tendsto_gap (((sqLowAct S q d f).continuous_map.tendsto _).comp (l q d)) (m q d))
    ((SqObserve.sq_tendsto_gap (((t.act f).continuous_map.tendsto _).comp e) g).const_mul _)
    (fun n => t_gap_lowAct_sample t hr hsat q d hf (hx n) (hy n))

include hr hsat in
theorem t_lowAct_read (q : Nat.Primes) (d : ℝ) {f : D.R} (hf : Op.Good D.n f)
    {X Y : t.Cut} (h : t.Adm X) (k : t.Adm Y) (l : (t.act f).map X ≤ Y) :
    (sqLowAct S q d f).map (t_readFn t q d X) ≤ t_readFn t q d Y := by
  have e := t_gap_lowAct_read t hr hsat q d hf h k
  rw [gap_eq_zero.mpr l, mul_zero] at e
  exact gap_eq_zero.mp (e.antisymm (gap_nonneg ..))

include hr hsat in
theorem t_read_mono' (q : Nat.Primes) (d : ℝ) {X Y : t.Cut}
    (h : t.Adm X) (k : t.Adm Y) (l : X ≤ Y) :
    t_readFn t q d X ≤ t_readFn t q d Y := by
  have := t_lowAct_read t hr hsat q d (op_good_one (Fits.large D.S (n := D.n))).1 h k
    (by rwa [hr.act_one, hom_one_map])
  rwa [sqLowAct_one, hom_one_map] at this

include hr hsat in
theorem t_low_sat_le_read (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    (sqLow S q d w).map (t.sat X w) ≤ t_readFn t q d X := by
  rw [t_read_eq_sample t hr hsat q d h]
  exact sq_low_le_sample ..

include hr hsat in
theorem t_read_cheap' (q : Nat.Primes) (d : ℝ) {X : t.Cut} (h : t.Cheap X) :
    t_readFn t q d X = t.sat X d := by
  rcases le_total 0 d with hd | hd
  · rw [t_read_eq_sample t hr hsat q d h.1]
    refine (eq_of_len_eq (sq_le_sample S q d _) ?_).symm
    rw [t_len_sat_cheap t hsat h hd, t_len_sample_sat_small t hr hsat q d h.1, max_eq_left hd]
  · exact (cab_bot_V S.toCabinet hd _).trans (cab_bot_V S.toCabinet hd _).symm

/-! ### Spot rank (from Tape.SpotRank) -/

private theorem cab_send_scalar_inj {D : Script} (C : Cabinet D) {f : D.R}
    (hf : Op.Good D.n f) (hsc : OpScalar f) (hne : f ≠ 0) {v w : ℝ}
    (hw : v + Op.cost D.n f ≤ w) : Injective (C.send f v w) := by
  have hr := op_good_rat hf
  obtain ⟨g, hg, _, hgf, _⟩ := script_inverse_scalar D hr hsc hne
  refine cab_send_inj_of C hf (fun s => ?_) hw
  have h1 : ((C.slot s).toBAction.vert g).comp ((C.slot s).toBAction.vert f) =
      (C.slot s).obj.id := by
    rw [← baction_vert_mul _ hg hr, hgf, baction_vert_one]
  exact Function.LeftInverse.injective (g := (C.slot s).toBAction.vert g) fun x =>
    DFunLike.congr_fun h1 x

theorem sq_len_spot_sample_le {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ} (hd : 0 ≤ d)
    {T : S.Sections} (hm : S.Module T) {r : ℝ}
    (hi : ∀ a b : ℝ, a ≤ b → len (T b) ≤ len (T a) + (b - a) * r) :
    len ((sqSpot S v d).map (sqSample S p d T)) ≤ VPlaceWeight v * d * r := by
  obtain ⟨f, hne, hsc, hf, hc, hv⟩ := op_small_scalar (S := D.S) (G := Gate) (n := D.n) (VPlaceRep v) hd
  rw [vplace_mk_rep] at hc
  rw [sqSample, hom_map_iSup]
  refine rank_iSup_le (fun _ _ h => Hom.map_mono _ (sq_mod_mono_low p d hm h)) (fun w => ?_)
  let u := w - VPlaceWeight v * d
  have hu : u + Op.cost D.n f ≤ w := by dsimp [u]; linarith
  have k : ((sqSpot S v d).comp (sqLow S p d w)).comp (S.send f u w) = 0 := by
    rw [Hom.assoc, sqLow_send S p d hf hu, ← Hom.assoc]
    change (sqSpot S v d * sqLowAct S p d f).comp _ = _
    rw [sq_spot_zero S v hf hv, hom_zero_comp]
  have le : (S.send f u w).map (T u) ≤
      T w ⊓ ((sqSpot S v d).comp (sqLow S p d w)).ker := by
    refine le_inf (hm hf hsc hu) ?_
    intro x hx
    obtain ⟨y, _, rfl⟩ := Hom.mem_map.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun k y)
  have l := len_mono le
  rw [Hom.len_map_of_injective (cab_send_scalar_inj S.toCabinet hf hsc hne hu)] at l
  have e := hi u w (by linarith [op_cost_nonneg (Fits.large D.S (n := D.n)) hf])
  rw [show w - u = VPlaceWeight v * d by dsimp [u]; ring] at e
  rw [← Hom.comp_map, Hom.len_map, AR.gap_eq]
  exact (sub_le_sub_left l _).trans (by linarith)

theorem sq_len_spot_sample {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ} (hd : 0 ≤ d)
    {T : S.Sections} (hm : S.Module T) {r : ℝ}
    (hi : ∀ a b : ℝ, a ≤ b → len (T b) ≤ len (T a) + (b - a) * r)
    (he : len (sqSample S p d T) = d * r) :
    len ((sqSpot S v d).map (sqSample S p d T)) = VPlaceWeight v * d * r := by
  refine (Finset.sum_eq_sum_iff_of_le (fun z (_ : z ∈ Finset.univ) =>
    sq_len_spot_sample_le z hd hm hi)).mp ?_ v (Finset.mem_univ v)
  rw [← (sq_ortho_spot S p d).len_eq_sum (sq_sum_spot S p d)
      (fun z => sq_mod_stable_sample p d hm (script_spotGood z d) (script_spotScalar z d)),
    he, ← Finset.sum_mul, ← Finset.sum_mul, vplace_sum_weight, one_mul]

include hr hsat in
theorem t_len_spot_sample {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ} (hd : 0 ≤ d)
    {X : t.Cut} (h : t.Small X) :
    len ((sqSpot S v d).map (sqSample S p d (t.sat X))) = VPlaceWeight v * d * len X :=
  sq_len_spot_sample v hd (hsat.module_sat X) (fun _ _ k => t_len_sat_increment t hr hsat k _)
    (by rw [t_len_sample_sat_small t hr hsat p d h, max_eq_left hd])

include hr hsat in
theorem t_len_spot_read {p : Nat.Primes} (v : VPlace D.K p) {d : ℝ} (hd : 0 ≤ d)
    {X : t.Cut} (h : t.Adm X) :
    len ((sqSpot S v d).map (t_readFn t p d X)) = VPlaceWeight v * d * len X := by
  obtain ⟨x, hx, e, l⟩ := t_read_seq t hr hsat h
  exact tendsto_nhds_unique_of_eventuallyEq
    (continuous_len.continuousAt.tendsto.comp (((sqSpot S v d).continuous_map.tendsto _).comp (l p d)))
    ((continuous_len.continuousAt.tendsto.comp e).const_mul _)
    (.of_forall fun n => t_len_spot_sample t hr hsat v hd (hx n))

/-! ### Vertical rebate (from Tape.DigitRebate) -/

include hr hsat in
theorem t_rebate (s : Finset Nat.Primes) {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (hX : t.Small X) (hY : t.Small Y) (d : Nat.Primes → ℝ) :
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, gap (t_readFn t q (d q) I)
        ((sqLowAct S q (d q) f).map (t_readFn t q (d q) X) ⊔ t_readFn t q (d q) Y))
      ≤ t.ht X + t.ht Y + Op.cost D.n f := by
  intro I
  let P q := sqLowObs S q (d q)
  let U q := (sqLowAct S q (d q) f).map (t_readFn t q (d q) X) ⊔ t_readFn t q (d q) Y
  have eqI q : t_readFn t q (d q) I = (P q).image (t.sat I) :=
    t_read_eq_sample t hr hsat q (d q) (t_small_grade t hr hsat hf hX hY).2
  simp only [eqI]
  refine le_of_tendsto ((SqObserve.tendsto_tests P (hsat.module_sat I) s (fun _ _ _ _ h =>
    sq_lowObs_separates S h _ _) U).comp
    (tendsto_atTop_add_const_right (f := fun x => x) _ (Op.cost D.n f) tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop 0] with w hw
  refine le_trans ?_ (t_grade_parts t hr hsat hf hX hY hw).2.2
  dsimp only [Function.comp_apply]
  refine gap_anti_right _ ?_
  refine (SqObserve.le_tests P U s (w + Op.cost D.n f) _).mpr ?_
  intro q _
  change (sqLow S q (d q) _).map _ ≤ U q
  rw [Hom.map_sup, ← Hom.comp_map, sqLow_send S q (d q) hf le_rfl, Hom.comp_map]
  exact sup_le_sup (Hom.map_mono _ (t_low_sat_le_read t hr hsat q (d q) hX _))
    (t_low_sat_le_read t hr hsat q (d q) hY _)

def tDeficit (T : t.Cut → S.Sections) (X : t.Cut) (w : ℝ) : ℝ := w * len X - len (T X w)
abbrev tDefect (X : t.Cut) (w : ℝ) : ℝ := tDeficit t t.sat X w

include hr hsat in
theorem t_tendsto_defect {X : t.Cut} (hX : t.Small X) : Tendsto (tDefect t X) atTop (𝓝 (t.ht X)) :=
  tendsto_atTop_ciSup (t_defect_mono t hr hsat X) ⟨_, Set.forall_mem_range.mpr (t_small_defect_le t hX)⟩

theorem t_cheap_of_defect {X : t.Cut} (h : ∀ w, t_defect t X w ≤ 0) : t.Cheap X := by
  obtain ⟨m, k⟩ := (t_bound_iff t X 0).mpr h
  exact ⟨m, k.antisymm (t_ht_nonneg t m)⟩

include hr hsat in
theorem t_cheap_top' : t.Cheap ⊤ := by
  have hb := t_bound_eventually t hr hsat (X := ⊤) (r := 0) (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
    rw [t_defect, t_len_top t hr, t_sat_top t hsat, Pi.top_apply, mul_one, Stage.Obj.len_top]
    exact sub_nonpos.mpr (sq_V_vol_eq S hw).ge)
  exact ⟨hb.1, hb.2.antisymm (t_ht_nonneg t hb.1)⟩

theorem t_cheap_bot' : t.Cheap ⊥ :=
  t_cheap_of_defect t fun w => by
    simp only [t_defect, Cut.len_bot, mul_zero, sub_nonpos]
    exact Cut.len_nonneg _

include hr hsat in
theorem t_small_map' {f : D.R} (hf : Op.Good D.n f) {X : t.Cut} (h : t.Small X) :
    t.Small ((t.act f).map X) := by
  simpa using (t_small_grade t hr hsat hf h (t_cheap_bot' t).1).2

include hr hsat in
theorem t_small_inf' {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) := by
  have := (t_small_grade t hr hsat (op_good_one (Fits.large D.S (n := D.n))).1 h k).1
  simpa [hr.act_one, Hom.one_comap] using this

include hr hsat in
theorem t_cheap_sup' {X Y : t.Cut} (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊔ Y) := by
  have hb := t_bound_eventually t hr hsat (X := X ⊔ Y) (r := 0) (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
    have gp := (t_grade_parts t hr hsat (op_good_one (Fits.large D.S (n := D.n))).1 h.1 k.1 hw).2.1
    simpa [hr.act_one, hom_one_map, h.2, k.2, (op_good_one (Fits.large D.S (n := D.n))).2] using gp)
  exact ⟨hb.1, hb.2.antisymm (t_ht_nonneg t hb.1)⟩

include hr hsat in
theorem t_sat_sup_cheap {X Y : t.Cut} (h : t.Cheap X) (k : t.Cheap Y) :
    t.sat (X ⊔ Y) = t.sat X ⊔ t.sat Y := by
  funext w
  rcases le_total w 0 with hw | hw
  · exact (cab_bot_V S.toCabinet hw _).trans (cab_bot_V S.toCabinet hw _).symm
  have g := (t_grade_parts t hr hsat (op_good_one (Fits.large D.S (n := D.n))).1 h.1 k.1 hw).2.2
  rw [hr.act_one, (op_good_one (Fits.large D.S (n := D.n))).2, add_zero, cab_send_one_self] at g
  simp only [hom_one_map, h.2, k.2, add_zero] at g
  exact le_antisymm (gap_eq_zero.mp (le_antisymm g (gap_nonneg ..)))
    (sup_le (t_sat_mono t hsat le_sup_left _) (t_sat_mono t hsat le_sup_right _))

include hr hsat in
theorem t_read_sup_cheap' (q : Nat.Primes) (d : ℝ) {X Y : t.Cut} (h : t.Cheap X) (k : t.Cheap Y) :
    t_readFn t q d (X ⊔ Y) = t_readFn t q d X ⊔ t_readFn t q d Y := by
  rw [t_read_cheap' t hr hsat q d (t_cheap_sup' t hr hsat h k),
    t_read_cheap' t hr hsat q d h, t_read_cheap' t hr hsat q d k,
    t_sat_sup_cheap t hr hsat h k]
  rfl

end TapeDigits

end Conjectures.Bsd.ShaAvTapeP457SolProfHn
