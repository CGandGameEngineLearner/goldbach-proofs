import Conjectures.Bsd.ShaAvTapeP457SolProfHn.DelayAndLoss

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Defect` + `Profile` + `HNProof` layer for
`L-bsd-sha-av-tape-p457-sol-prof-hn` (`Prof` + `HN` half, PC #1).

Directly produces:
- `profiles_of_trend : ProfilesOk t`
- `hn_of_trend : HNOk t`
- `defect_cheap_top`, `defect_cheap_bot`, `defect_small_map`, `defect_small_comap`,
  `defect_small_sup`, `defect_small_inf`, `defect_grade_bound`, `defect_small_eventually`

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Tape/{Defect,Profile,HNProof}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeV1

/-! ## Part 1: Minimal `Op` / `Square` calculus bundle for `Prof` + `HN` -/

/-- Exact `Op` facts needed by `Defect`, `Perturb`, and `HNProof`. -/
structure OpFacts (D : Script) : Prop where
  good_one : Op.Good D.n (1 : D.R)
  cost_one : Op.cost D.n (1 : D.R) = 0
  scalar_one : OpScalar (1 : D.R)
  one_ne_zero : (1 : D.R) ≠ 0
  cost_nonneg {f : D.R} : Op.Good D.n f → 0 ≤ Op.cost D.n f
  good_rat {f : D.R} : Op.Good D.n f → Op.Rat D.n f
  rat_mul {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → Op.Rat D.n (f * g)
  good_qpow (q : Nat.Primes) {d : ℝ} : 0 ≤ d → Op.Good D.n (scriptPow D q d)
  cost_qpow (q : Nat.Primes) {d : ℝ} : 0 ≤ d → Op.cost D.n (scriptPow D q d) = d
  rat_qpow (q : Nat.Primes) (d : ℝ) : Op.Rat D.n (scriptPow D q d)
  radix {f : D.R} (hf : Op.Good D.n f) (p : Nat.Primes) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost D.n f ≤ d + e) :
    ∃ a b : D.R, f = a + scriptPow D p d * b ∧
      Op.Good D.n a ∧ Op.Good D.n b ∧
      Op.cost D.n a ≤ d ∧ Op.cost D.n b ≤ e ∧
      (Op.Pure f → Op.Pure a) ∧ (Op.Pure f → Op.Pure b)

/-- Minimal `Square` facts needed by `Defect` & `HNProof`. -/
structure SqFacts {D : Script} (S : Square D) : Prop where
  send_one_self (w : ℝ) : S.send 1 w w = 1
  len_sat_increment {t : Tape S} (hreg : RegisterOk t) (hsat : SaturationOk t)
    {a b : ℝ} (h : a ≤ b) (X : t.Cut) :
    len (t.sat X b) ≤ len (t.sat X a) + (b - a) * len X

/-! ## Part 2: Finite-height defects & lattice closure (`Tape/Defect.lean`) -/

section DefectLayer

variable {D : Script} {S : Square D} (t : Tape S)

def deficit (T : t.Cut → S.Sections) (X : t.Cut) (w : ℝ) : ℝ :=
  w * len X - len (T X w)

theorem small_defect_le {X : t.Cut} (h : t.Small X) (w : ℝ) :
    w * len X - len (t.sat X w) ≤ t.ht X := by
  obtain ⟨r, hr⟩ := h
  refine le_ciSup (f := fun v => v * len X - len (t.sat X v)) ?_ w
  exact ⟨r, by rintro _ ⟨v, rfl⟩; linarith [hr v]⟩

theorem small_ht_nonneg {X : t.Cut} (h : t.Small X) (h0 : len (t.sat X 0) = 0) :
    0 ≤ t.ht X := by
  simpa [h0] using small_defect_le t h 0

theorem bound_iff (X : t.Cut) (r : ℝ) :
    t.Small X ∧ t.ht X ≤ r ↔ ∀ w, deficit t t.sat X w ≤ r :=
  ⟨fun h w => (small_defect_le t h.1 w).trans h.2,
   fun h => ⟨⟨r, fun w => by have := h w; unfold deficit at this; linarith⟩, ciSup_le h⟩⟩

theorem cheap_of_defect {X : t.Cut} (h0 : len (t.sat X 0) = 0)
    (h : ∀ w, deficit t t.sat X w ≤ 0) : t.Cheap X := by
  obtain ⟨m, k⟩ := (bound_iff t X 0).mpr h
  exact ⟨m, k.antisymm (small_ht_nonneg t m h0)⟩

theorem grade_deficit (T : t.Cut → S.Sections) (f : D.R) (X Y : t.Cut) (w c : ℝ)
    (hk : T (X ⊓ (t.act f).comap Y) w =
      T X w ⊓ (S.send f w (w + c)).comap (T Y (w + c)))
    (hi : (S.send f w (w + c)).map (T X w) ⊔ T Y (w + c) ≤ T ((t.act f).map X ⊔ Y) (w + c)) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    deficit t T K w + deficit t T I (w + c) +
      gap (T I (w + c)) ((S.send f w (w + c)).map (T X w) ⊔ T Y (w + c)) =
      deficit t T X w + deficit t T Y (w + c) + c * (len I - len Y) := by
  have e := (t.act f).gap_map X Y
  have k := (S.send f w (w + c)).gap_map (T X w) (T Y (w + c))
  rw [gap_eq_sup, gap_eq] at e k
  dsimp only [deficit]
  rw [hk, gap_eq, inf_eq_right.mpr hi]
  linear_combination w * e - k

theorem sat_mono_of_reg : Monotone t.sat :=
  fun _ _ h _ => iSup_le fun T => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le hn (le_iSup_of_le (k.trans h) le_rfl)))

theorem sat_top_of_reg : t.sat ⊤ = ⊤ := by
  funext _
  refine top_unique (le_iSup_of_le ⊤ (le_iSup_of_le (fun _ _ _ _ _ _ => le_top)
    (le_iSup_of_le (fun w => (S.neutral w).top) (le_iSup_of_le le_top le_rfl))))

theorem map_sat_le_of_sat (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {w w' : ℝ}
    (hw : w + Op.cost D.n f ≤ w') {X Y : t.Cut} (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sat X w) ≤ t.sat Y w' := by
  rw [(S.send f w w').gc, ← hsat.sat_act hf hw]
  exact sat_mono_of_reg t (((t.act f).gc ..).mp h) w

theorem defect_mono (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (X : t.Cut) : Monotone (deficit t t.sat X) := by
  intro a b h
  unfold deficit
  linarith [hsq.len_sat_increment hreg hsat h X]

theorem len_sat_le_of_sat (hsat : SaturationOk t) (X : t.Cut) {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) ≤ w * len X :=
  (hsat.len_le_generic (hsat.module_sat X) hw).trans
    (mul_le_mul_of_nonneg_left (len_mono (hsat.generic_sat_le X)) hw)

theorem defect_nonneg (hsat : SaturationOk t) (X : t.Cut) {w : ℝ} (h : 0 ≤ w) :
    0 ≤ deficit t t.sat X w :=
  sub_nonneg.mpr (len_sat_le_of_sat t hsat X h)

theorem bound_eventually (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {X : t.Cut} {r : ℝ} (h : ∀ᶠ w in atTop, deficit t t.sat X w ≤ r) :
    t.Small X ∧ t.ht X ≤ r := by
  refine (bound_iff t X r).mpr fun w => ?_
  obtain ⟨v, hv, hw⟩ := ((eventually_ge_atTop w).and h).exists
  exact (defect_mono t hsq hreg hsat X hv).trans hw

theorem small_eventually (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {X : t.Cut} {r : ℝ} (h : ∀ᶠ w in atTop, deficit t t.sat X w ≤ r) : t.Small X :=
  (bound_eventually t hsq hreg hsat h).1

theorem cheap_eventually (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {X : t.Cut} (h0 : len (t.sat X 0) = 0)
    (h : ∀ᶠ w in atTop, deficit t t.sat X w ≤ 0) : t.Cheap X :=
  cheap_of_defect t h0 ((bound_iff t X 0).mp (bound_eventually t hsq hreg hsat h))

theorem defect_cheap_top (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t) :
    t.Cheap ⊤ := by
  have h0 : len (t.sat ⊤ 0) = 0 :=
    le_antisymm (by simpa using len_sat_le_of_sat t hsat ⊤ le_rfl) (Stage.Obj.Cut.len_nonneg _)
  apply cheap_eventually t hsq hreg hsat h0
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [deficit, len_top, hreg.total_cut, sat_top_of_reg t, Pi.top_apply, mul_one, len_top,
    show total (S.V w).obj.Cut = (S.V w).obj.vol from rfl, S.V_vol w, max_eq_left hw, sub_self]

theorem defect_cheap_bot (_hsq : SqFacts S) (_hreg : RegisterOk t) (hsat : SaturationOk t) :
    t.Cheap ⊥ := by
  have h0 : len (t.sat ⊥ 0) = 0 :=
    le_antisymm (by simpa [Stage.Obj.Cut.len_bot] using len_sat_le_of_sat t hsat ⊥ le_rfl)
      (Stage.Obj.Cut.len_nonneg _)
  refine cheap_of_defect t h0 fun w => ?_
  simp only [deficit, Stage.Obj.Cut.len_bot, mul_zero, sub_nonpos]
  exact Stage.Obj.Cut.len_nonneg _

theorem defect_grade_bound (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) (w : ℝ) :
    let c := Op.cost D.n f
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    deficit t t.sat K w + deficit t t.sat I (w + c) +
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c))
      ≤ t.ht X + t.ht Y + c := by
  intro c K I
  rw [grade_deficit t t.sat f X Y w (Op.cost D.n f)
    (by rw [hsat.sat_inf, Pi.inf_apply, hsat.sat_act hf le_rfl])
    (sup_le (map_sat_le_of_sat t hsat hf le_rfl le_sup_left)
      (sat_mono_of_reg t le_sup_right _))]
  refine add_le_add (add_le_add (small_defect_le t h _) (small_defect_le t k _)) ?_
  exact mul_le_of_le_one_right (hop.cost_nonneg hf)
    ((sub_le_self _ (Stage.Obj.Cut.len_nonneg _)).trans
      ((len_mono le_top).trans_eq (by rw [len_top, hreg.total_cut])))

theorem defect_grade_parts (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (h : t.Small X) (k : t.Small Y) {w : ℝ} (hw : 0 ≤ w) :
    let c := Op.cost D.n f
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    let r := t.ht X + t.ht Y + c
    deficit t t.sat K w ≤ r ∧ deficit t t.sat I w ≤ r ∧
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c)) ≤ r := by
  intro c K I r
  have g := defect_grade_bound t hop hreg hsat hf h k w
  have hw' : w ≤ w + c := le_add_of_nonneg_right (hop.cost_nonneg hf)
  have hK := defect_nonneg t hsat K hw
  have hI := defect_nonneg t hsat I (hw.trans hw')
  exact ⟨((le_add_of_nonneg_right hI).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g,
    (defect_mono t hsq hreg hsat I hw').trans
      (((le_add_of_nonneg_left hK).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g),
    (le_add_of_nonneg_left (add_nonneg hK hI)).trans g⟩

theorem defect_small_grade (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (h : t.Small X) (k : t.Small Y) :
    t.Small (X ⊓ (t.act f).comap Y) ∧ t.Small ((t.act f).map X ⊔ Y) :=
  ⟨small_eventually t hsq hreg hsat
      ((eventually_ge_atTop 0).mono fun _ hw => (defect_grade_parts t hop hsq hreg hsat hf h k hw).1),
   small_eventually t hsq hreg hsat
      ((eventually_ge_atTop 0).mono fun _ hw => (defect_grade_parts t hop hsq hreg hsat hf h k hw).2.1)⟩

theorem defect_small_map (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X : t.Cut} (h : t.Small X) :
    t.Small ((t.act f).map X) := by
  simpa using (defect_small_grade t hop hsq hreg hsat hf h (defect_cheap_bot t hsq hreg hsat).1).2

theorem defect_small_comap (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X : t.Cut} (h : t.Small X) :
    t.Small ((t.act f).comap X) := by
  simpa using (defect_small_grade t hop hsq hreg hsat hf (defect_cheap_top t hsq hreg hsat).1 h).1

theorem defect_small_sup (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) : t.Small (X ⊔ Y) := by
  have := (defect_small_grade t hop hsq hreg hsat hop.good_one h k).2
  rwa [hreg.act_one, Stage.Obj.Hom.one_map] at this

theorem defect_small_inf (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) := by
  have := (defect_small_grade t hop hsq hreg hsat hop.good_one h k).1
  rwa [hreg.act_one, Stage.Obj.Hom.one_comap] at this

end DefectLayer

/-! ## Part 3: `ProfilesOk` and `HNOk` (`Tape/HNProof.lean`) -/

section ProfilesAndHN

variable {D : Script} {S : Square D} (t : Tape S)

theorem tape_module_sec (hsat : SaturationOk t) (hsol : SolutionsOk t)
    (B : t.Hist) (X : t.Cut) : S.Module (t.sec B X) :=
  fun f hf hsc v w hw => by
    rw [Tape.sec, Tape.sec]
    exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (hsol.module_sol B hf hsc hw))
      ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (hsat.module_sat X hf hsc hw))

theorem tape_prefixClosed_sat (hop : OpFacts D) (hsat : SaturationOk t) (X : t.Cut) :
    S.PrefixClosed (t.sat X) :=
  fun _ _ hw => hsat.comap_sat_scalar hop.good_one hop.scalar_one hop.one_ne_zero
    (by rwa [hop.cost_one, add_zero]) X

theorem tape_prefixClosed_sec (hop : OpFacts D) (hsat : SaturationOk t) (hsol : SolutionsOk t)
    (B : t.Hist) (X : t.Cut) : S.PrefixClosed (t.sec B X) :=
  fun _ _ hw => by
    rw [Tape.sec, Tape.sec, Stage.Obj.Hom.comap_inf, hsol.prefixClosed_sol B hw,
      tape_prefixClosed_sat t hop hsat X hw]

theorem tape_sec_kernel (hsat : SaturationOk t) (hsol : SolutionsOk t)
    {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (X Y : t.Cut) :
    t.sec B (X ⊓ (t.act f).comap Y) w =
      t.sec B X w ⊓ (S.send f w w').comap (t.sec B Y w') := by
  have h := ((S.send f w w').gc ..).mp (hsol.sol_act hf hB hw)
  rw [Tape.sec, Tape.sec, Tape.sec, hsat.sat_inf, Pi.inf_apply, hsat.sat_act hf hw,
    Stage.Obj.Hom.comap_inf, inf_inf_inf_comm, inf_eq_left.mpr h]

theorem tape_map_sec_le (hsat : SaturationOk t) (hsol : SolutionsOk t)
    {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') {X Y : t.Cut} (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sec B X w) ≤ t.sec B Y w' :=
  le_inf (((S.send f w w').map_mono inf_le_left).trans (hsol.sol_act hf hB hw))
    (((S.send f w w').map_mono inf_le_right).trans (map_sat_le_of_sat t hsat hf hw h))

theorem tape_len_sec_le (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (B : t.Hist) (X : t.Cut) {a b : ℝ} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X := by
  have hgen_mono : Monotone t.generic := fun _ _ hle => by
    have htake_mono : Monotone t.take :=
      fun _ _ h' => inf_eq_left.mp (by rw [← hreg.take_inf, inf_eq_left.mpr h'])
    exact htake_mono fun _ => Stage.Obj.Hom.map_mono _ (hle _)
  have h : t.span (t.sec B X) b ≤ X :=
    (hgen_mono ((hgen.gen_le (tape_module_sec t hsat hsol B X) b).trans
      (fun _ => inf_le_right))).trans (hsat.generic_sat_le X)
  have hsup := hgen.len_support (tape_module_sec t hsat hsol B X)
    (tape_prefixClosed_sec t hop hsat hsol B X) b a
  have hm := mul_le_mul_of_nonneg_left (len_mono h) (sub_nonneg.mpr hab)
  linarith

theorem tape_deg_grade (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
    {X Y : t.Cut} (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + Op.cost D.n f * (len I - len Y) := by
  obtain ⟨hk, hi⟩ := defect_small_grade t hop hsq hreg hsat hf hX hY
  have ha : Tendsto (fun w => w + Op.cost D.n f) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine le_of_tendsto_of_tendsto'
    ((sec_growth' B hX).add ((sec_growth' B hY).comp ha))
    (((sec_growth' B hk).add ((sec_growth' B hi).comp ha)).add_const _) fun w => ?_
  have h := (le_add_of_nonneg_right (gap_nonneg ..)).trans_eq
    (grade_deficit t (t.sec B) f X Y w (Op.cost D.n f)
      (tape_sec_kernel t hsat hsol hf hB le_rfl X Y)
      (sup_le (tape_map_sec_le t hsat hsol hf hB le_rfl le_sup_left)
        (fun _ hu => ⟨hu.1, sat_mono_of_reg t le_sup_right _ hu.2⟩)))
  dsimp only [Function.comp_apply]
  unfold deficit at h
  linear_combination h

theorem profiles_of_trend (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))) :
    ProfilesOk t where
  len_sec_le B _ _ := tape_len_sec_le t hop hreg hsat hgen hsol B _
  sec_growth := sec_growth'
  cheap_top := defect_cheap_top t hsq hreg hsat
  cheap_bot := defect_cheap_bot t hsq hreg hsat
  small_map hf _ := defect_small_map t hop hsq hreg hsat hf
  small_comap hf _ := defect_small_comap t hop hsq hreg hsat hf
  deg_grade hf _ hB _ _ := tape_deg_grade t hop hsq hreg hsat hsol sec_growth' hf hB

theorem tape_le_len_sec (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    t.deg B X + w * len X ≤ len (t.sec B X w) := by
  rw [← le_sub_iff_add_le]
  apply le_of_tendsto (sec_growth' B h)
  filter_upwards [eventually_ge_atTop w] with v hv
  linarith [tape_len_sec_le t hop hreg hsat hgen hsol B X hv]

theorem tape_le_len_sol (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    t.deg B X + w * len X ≤ len (t.sol B w) :=
  (tape_le_len_sec t hop hreg hsat hgen hsol sec_growth' B h w).trans (len_mono inf_le_left)

theorem tape_le_deg_of_growth (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {B : t.Hist} {X : t.Cut} {r : ℝ}
    (h : ∀ᶠ w in atTop, r + w * len X ≤ len (t.sec B X w)) :
    t.Small X ∧ r ≤ t.deg B X := by
  have hx : t.Small X := small_eventually t hsq hreg hsat (r := -r) (h.mono fun w hw => by
    have hle : len (t.sec B X w) ≤ len (t.sat X w) := len_mono inf_le_right
    have h1 : r + w * len X ≤ len (t.sat X w) := hw.trans hle
    exact (sub_le_iff_le_add.mpr (by linarith : w * len X ≤ -r + len (t.sat X w))))
  exact ⟨hx, ge_of_tendsto (sec_growth' B hx) (h.mono fun _ hw => le_sub_iff_add_le.mpr hw)⟩

theorem tape_closed_delay (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) : IsClosed {z : t.Cut × ℝ | t.Small z.1 ∧ z.2 ≤ t.deg B z.1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u z h k
  refine tape_le_deg_of_growth t hsq hreg hsat sec_growth' (.of_forall fun w => ?_)
  rw [← zero_add (len (t.sec B z.1 w))]
  have hk_len : Tendsto (fun i => len (u i).1) atTop (𝓝 (len z.1)) :=
    continuous_len.continuousAt.tendsto.comp k.fst_nhds
  exact le_of_tendsto_of_tendsto' (k.snd_nhds.add (hk_len.const_mul w))
    ((tape_tendsto_sec_gap t hreg hsat B w k.fst_nhds).add_const _)
    (fun i => ((add_le_add_left (h i).2 _).trans
        (tape_le_len_sec t hop hreg hsat hgen hsol sec_growth' B (h i).1 w)).trans
      (sub_le_iff_le_add.mp (sub_le_gap ..)))

theorem tape_opt_span (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) (s : ℝ) : t.Opt B s (t.span (t.sol B) s) := by
  have hneut_gen : ∀ u, (S.V u).deg (S.gen (t.sol B) s u) = 0 := fun u => by
    have hss := S.neutral u
    have hclosed : IsClosed {Y : (S.V u).obj.Cut | (S.V u).deg Y = 0} := by
      have heq : {Y : (S.V u).obj.Cut | (S.V u).deg Y = 0} = {Y | (0 : WithBot ℝ) ≤ (S.V u).deg Y} :=
        Set.ext fun Y => ⟨fun h => h.ge, fun h => le_antisymm (hss.le Y) h⟩
      rw [heq]; exact WC.Sound.usc (S.V u) 0
    have h_atom : ∀ (f : D.R) (hf : Op.Good D.n f) (_ : OpScalar f) (hw : s + Op.cost D.n f ≤ u),
        (S.V u).deg ((S.send f s u).map (t.sol B s)) = 0 := fun f hf _ hw =>
      wc_ss_map (S.neutral s) (S.neutral u) (S.send_integral hf hw) (hsol.deg_sol B s)
    let ι := {f : D.R // Op.Good D.n f ∧ OpScalar f ∧ s + Op.cost D.n f ≤ u}
    have hfin : ∀ (A : Finset ι), (S.V u).deg (A.sup fun i => (S.send i.1 s u).map (t.sol B s)) = 0 := by
      classical
      intro A
      induction A using Finset.induction_on with
      | empty => simpa [Finset.sup_empty] using WC.Sound.deg_bot (S.V u)
      | insert i A _ ih =>
        rw [Finset.sup_insert]
        exact wc_ss_sup hss (h_atom i.1 i.2.1 i.2.2.1 i.2.2.2) ih
    have heq : S.gen (t.sol B) s u =
        ⨆ A : Finset ι, A.sup fun i => (S.send i.1 s u).map (t.sol B s) :=
      le_antisymm
        (iSup_le fun f => iSup_le fun hf => iSup_le fun hsc => iSup_le fun hw => by
          have hmem : (⟨f, hf, hsc, hw⟩ : ι) ∈ ({⟨f, hf, hsc, hw⟩} : Finset ι) :=
            Finset.mem_singleton_self _
          exact (Finset.le_sup (f := fun i : ι => (S.send i.1 s u).map (t.sol B s)) hmem).trans
            (le_iSup (fun A : Finset ι => A.sup fun i => (S.send i.1 s u).map (t.sol B s)) _))
        (iSup_le fun A => Finset.sup_le fun i _ =>
          le_iSup_of_le i.1 (le_iSup_of_le i.2.1 (le_iSup_of_le i.2.2.1 (le_iSup_of_le i.2.2.2 le_rfl))))
    rw [heq]
    exact hclosed.mem_of_tendsto (tendsto_atTop_iSup fun _ _ hle => Finset.sup_mono hle)
      (Eventually.of_forall hfin)
  have h : S.gen (t.sol B) s ≤ t.sec B (t.span (t.sol B) s) :=
    fun w => le_inf (hgen.gen_le (hsol.module_sol B) s w)
      (hsat.le_sat (hgen.module_gen _ _) hneut_gen le_rfl w)
  obtain ⟨hx, hx'⟩ := tape_le_deg_of_growth t hsq hreg hsat sec_growth'
    (r := len (t.sol B s) - s * len (t.span (t.sol B) s))
    ((eventually_ge_atTop s).mono fun w hw => le_trans (by
      rw [hgen.len_gen (hsol.module_sol B) (hsol.prefixClosed_sol B) hw]
      exact le_of_eq (by ring)) (len_mono (h w)))
  exact ⟨hx, (tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B hx s).antisymm
    (sub_le_iff_le_add.mp hx')⟩

theorem tape_delay_good (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) : (t.delay B).Good where
  sup := defect_small_sup t hop hsq hreg hsat
  inf := defect_small_inf t hop hsq hreg hsat
  super h k := by
    have hb : B.On (t.Stable 1) := fun _ _ => by
      simp [Tape.Stable, hreg.act_one, Stage.Obj.Hom.one_map]
    have hg := tape_deg_grade t hop hsq hreg hsat hsol sec_growth' hop.good_one hb h k
    simpa [Tape.delay, hreg.act_one, Stage.Obj.Hom.one_map, Stage.Obj.Hom.one_comap, hop.cost_one] using hg
  closed := tape_closed_delay t hop hsq hreg hsat hgen hsol sec_growth' B
  bound h := tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B h
  attain s := ⟨_, tape_opt_span t hop hsq hreg hsat hgen hsol sec_growth' B s⟩

theorem tape_propagate (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {f : D.R} {B : t.Hist} {s w : ℝ}
    (hf : Op.Good D.n f) (hB : B.On (t.Stable f)) (hw : Op.cost D.n f ≤ w - s) :
    (t.act f).map (t.hn B s) ≤ t.hn B w := by
  have hd := tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth' B
  have hs : t.Opt B s (t.hn B s) := delay_opt_leader hd s
  have hu : t.Opt B w (t.hn B w) := delay_opt_leader hd w
  obtain ⟨hk, hi⟩ := defect_small_grade t hop hsq hreg hsat hf hs.1 hu.1
  apply le_sup_left.trans
  apply delay_le_leader
  refine ⟨hi, (tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B hi w).antisymm ?_⟩
  have e := (t.act f).gap_map (t.hn B s) (t.hn B w)
  have g := mul_le_mul_of_nonneg_right hw (gap_nonneg ((t.act f).map (t.hn B s)) (t.hn B w))
  rw [gap_eq_sup] at e g
  rw [gap_eq] at e
  linear_combination tape_deg_grade t hop hsq hreg hsat hsol sec_growth' hf hB hs.1 hu.1 +
    g + tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B hk s - hs.2 - hu.2 - s * e

theorem tape_propagate_pure (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {B : t.Hist} {s w : ℝ} {f : D.R}
    (hB : B.On t.Sp) (hw : s < w) (hf : Op.Good D.n f) (hp : Op.Pure f) :
    (t.act f).map (t.hn B s) ≤ t.hn B w := by
  have h := sub_pos.mpr hw
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Op.cost D.n f ≤ n * (w - s) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Op.cost D.n f / (w - s))
    exact ⟨n, (div_le_iff₀ h).mp hn.le⟩
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    exact tape_propagate t hop hsq hreg hsat hgen hsol sec_growth' hf
      (fun _ hm => hB _ hm hf hp) (hn.trans h.le)
  | succ n ih =>
    let q : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] at hn
    obtain ⟨a, b, e, ha, hb, hca, hcb, hla, hlb⟩ :=
      hop.radix hf q h.le (mul_nonneg n.cast_nonneg h.le) hn
    have hr : Op.Rat D.n (scriptPow D q (w - s)) := hop.rat_qpow q (w - s)
    rw [e, hreg.act_add (hop.good_rat ha) (hop.rat_mul hr (hop.good_rat hb)),
      hreg.act_mul hr (hop.good_rat hb)]
    have hadd_le : ∀ {f1 f2 : Stage.Obj.Hom t.Reg t.Reg} {U V : t.Cut},
        f1.map U ≤ V → f2.map U ≤ V → (f1 + f2).map U ≤ V := by
      intro f1 f2 U V h1 h2 y hy
      obtain ⟨x, hx, rfl⟩ := Stage.Obj.Hom.mem_map.mp hy
      exact add_mem (h1 (f1.map_mem hx)) (h2 (f2.map_mem hx))
    refine hadd_le (tape_propagate t hop hsq hreg hsat hgen hsol sec_growth' ha
      (fun _ hm => hB _ hm ha (hla hp)) hca) ?_
    rw [Stage.Obj.Hom.mul_map]
    have hu : t.Opt B w (t.hn B w) :=
      delay_opt_leader (tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth' B) w
    exact (Stage.Obj.Hom.map_mono _ (ih hb (hlb hp) hcb)).trans
      (hsat.stable_scalar hr ⟨_, rfl⟩ (subset_closure hu.1))

theorem hn_of_trend (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (close_history' : ∀ {B : t.Hist}, B.On t.Adm → ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ f : t.Cut → t.Cut,
        B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
          (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
          (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)) : HNOk t where
  delay_good := tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth'
  opt_span := tape_opt_span t hop hsq hreg hsat hgen hsol sec_growth'
  sp_hn {B} hB s _ hf hp :=
    ge_of_tendsto (delay_right (tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth' B) s)
      (eventually_mem_nhdsWithin.mono fun _ hw =>
        tape_propagate_pure t hop hsq hreg hsat hgen hsol sec_growth' hB hw hf hp)
  stable_hn hf hz _ hB s :=
    tape_propagate t hop hsq hreg hsat hgen hsol sec_growth' hf hB (by linarith)
  close_history := close_history'

end ProfilesAndHN

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod
