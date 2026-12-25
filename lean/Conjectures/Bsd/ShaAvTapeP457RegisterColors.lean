import Conjectures.Bsd.ShaAvTapeP457RegisterColors.Sat

/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# `Conjectures.Bsd.ShaAvTapeP457RegisterColors`

Complete proof of `Conjectures.Bsd.ShaAvTapeV1.BlockTape1RegisterColors`
(`L-bsd-sha-av-tape-p457-register-colors`).

Ports:
  - `OAI.NumberTheory.ShaFiniteness.Direct.{Blocks,Ortho,Project}` (public wrapper)
  - `OAI.NumberTheory.ShaFiniteness.Tape.Register.{Construction,Pile,Train,Band,Palette,Color}`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Chroma`
  - Uses `StagePortal.theory : StagePortalTheory` from `ClosureShaAvImpossibleV1`.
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

/-! ## Public `RBlocks` wrapper (mirrors `Core.lean`'s `Blocks`) -/

structure RBlocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace RBlocks

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : RBlocks L ι)

def glue (A : ι → L) : L := ⨆ i, b.block i ⊓ A i
def Split (A : L) : Prop := b.glue (fun _ => A) = A

theorem len_iSup {A : ι → L} (h : ∀ i, A i ≤ b.block i) :
    len (⨆ i, A i) = ∑ i, len (A i) := by
  have hb : arRedundancy Finset.univ b.block = 0 := by
    unfold arRedundancy
    have hs : Finset.univ.sup b.block = ⊤ := by
      rw [Finset.sup_eq_iSup]
      simpa only [Finset.mem_univ, iSup_pos] using b.cover
    rw [hs, b.mass, len_top, sub_self]
  have ha : arRedundancy Finset.univ A = 0 :=
    le_antisymm ((arRedundancy_mono (fun i _ => h i)).trans_eq hb) (arRedundancy_nonneg ..)
  symm
  simpa [arRedundancy, sub_eq_zero, Finset.sup_eq_iSup] using ha

theorem len_glue (A : ι → L) : len (b.glue A) = ∑ i, len (b.block i ⊓ A i) :=
  b.len_iSup (fun _ => inf_le_left)

theorem iSup_inf {A B : ι → L} (ha : ∀ i, A i ≤ b.block i) (hb : ∀ i, B i ≤ b.block i) :
    (⨆ i, A i) ⊓ (⨆ i, B i) = ⨆ i, A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i))
  have hs : (⨆ i, A i) ⊔ (⨆ i, B i) = ⨆ i, A i ⊔ B i := by rw [iSup_sup_eq]
  have h := len_val (⨆ i, A i) (⨆ i, B i)
  rw [hs, b.len_iSup (fun i => sup_le (ha i) (hb i)), b.len_iSup ha, b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i, len (A i ⊔ B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

theorem glue_le {A : ι → L} {X : L} (h : ∀ i, b.block i ⊓ A i ≤ X) : b.glue A ≤ X :=
  iSup_le h

def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

theorem block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

theorem mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr; intro i
  by_cases h : i ∈ s <;> simp [h]

theorem mask_empty : b.mask ∅ = ⊥ := by simp [mask]
theorem mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]
theorem mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

theorem mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (iSup₂_le fun _ h => b.block_le_mask (Or.inl h))
      (iSup₂_le fun _ h => b.block_le_mask (Or.inr h)))

theorem mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue]
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [hi, hj]

theorem block_compl {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) : IsCompl (b.block i) (b.mask {i}ᶜ) := by
  rw [← b.mask_singleton i]
  exact IsCompl.of_eq
    (by rw [← b.mask_inter, Set.inter_compl_self, b.mask_empty])
    (by rw [← b.mask_union, Set.union_compl_self, b.mask_univ])

def proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) : Stage.Obj.Hom X X :=
  (b.block i).incl.comp
    ((cutAlong (b.block_compl i)).symm.hom.comp (b.mask {i}ᶜ).proj)

theorem proj_mem {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) (x : X) : b.proj i x ∈ b.block i :=
  (b.block i).incl_mem _

theorem proj_on {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) {x : X} {i : ι} (h : x ∈ b.block i) : b.proj i x = x :=
  congrArg (b.block i).incl ((cutAlong (b.block_compl i)).symm_apply_apply ⟨x, h⟩)

theorem proj_off {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) {x : X} {i j : ι} (h : x ∈ b.block i) (hne : i ≠ j) :
    b.proj j x = 0 := by
  have hm : x ∈ b.mask {j}ᶜ := b.block_le_mask (show i ∈ ({j} : Set ι)ᶜ from hne) h
  rw [proj, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply,
    (Stage.Obj.Cut.proj_eq_zero _ _).mpr hm, map_zero, map_zero]

theorem range_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) : (b.proj i).range = b.block i :=
  le_antisymm
    (fun _ hx => let ⟨y, hy⟩ := Stage.Obj.Hom.mem_range.mp hx; hy ▸ b.proj_mem i y)
    (fun x hx => Stage.Obj.Hom.mem_range.mpr ⟨x, b.proj_on hx⟩)

theorem proj_mul_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : RBlocks X.Cut ι) (i j : ι) :
    b.proj i * b.proj j = if i = j then b.proj i else 0 := by
  split_ifs with h
  · subst h; exact Stage.Obj.Hom.ext fun _ => b.proj_on (b.proj_mem i _)
  · exact Stage.Obj.Hom.ext fun _ => b.proj_off (b.proj_mem j _) (Ne.symm h)

theorem hom_ext {C : Stage} [C.Full] {X Y : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) {f g : Stage.Obj.Hom X Y}
    (h : ∀ i, ∀ x ∈ b.block i, f x = g x) : f = g := by
  have k : ⊤ ≤ (f - g).ker := by
    rw [← b.cover]
    exact iSup_le fun i x hx => Stage.Obj.Hom.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))
  exact Stage.Obj.Hom.ext fun _ => sub_eq_zero.mp (Stage.Obj.Hom.mem_ker.mp (k Stage.Obj.Cut.mem_top))

theorem sum_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) : ∑ i, b.proj i = 1 :=
  b.hom_ext fun i x hx => by
    rw [Stage.Obj.Hom.sum_apply, Fintype.sum_eq_single i, b.proj_on hx]
    · rfl
    · exact fun j h => b.proj_off hx h.symm

theorem commute_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (τ : ι → ι) (hτ : Function.Injective τ) {f : Stage.Obj.Hom X X}
    (h : ∀ i, f.map (b.block i) ≤ b.block (τ i)) (i : ι) :
    f * b.proj i = b.proj (τ i) * f :=
  b.hom_ext fun j x hx => by
    have hy := h j (f.map_mem hx)
    change f (b.proj i x) = b.proj (τ i) (f x)
    rcases eq_or_ne j i with rfl | hne
    · rw [b.proj_on hx, b.proj_on hy]
    · rw [b.proj_off hx hne, b.proj_off hy (hτ.ne hne), map_zero]

end RBlocks

/-! ## Trivial `Tower` for `RegisterColors` (unconstrained by `RegisterOk` / `ColorsOk`) -/

def trivialTower {H : Stage} (u : ℝ) (hu : 0 < u) (Z : H.Obj) [Subsingleton Z] :
    Tower (H.trivialMotion u hu) where
  α := PUnit.{2}
  suf _ := ⊤
  run _ := AddMonoidHom.id _
  anti _ _ _ _ _ := trivial
  cover _ := ⟨0, trivial⟩
  sep _ _ := Subsingleton.elim ..
  complete _ _ := ⟨PUnit.unit, fun _ => trivial⟩
  run_zero _ := rfl
  run_add _ _ _ := rfl
  run_mem _ := fun _ => trivial
  bar _ _ := Z
  see _ _ := 0
  surj _ _ y := ⟨0, Subsingleton.elim ..⟩
  see_eq_zero _ := by simp
  trim_ex _ _ := ⟨0, fun _ => rfl⟩
  slide_ex _ _ _ := ⟨0, Stage.Obj.Hom.isHom 0, fun _ => rfl⟩

/-! ## Register Builder (`Tape/Register/Construction.lean`) -/

def tapeScale : ScoreScale ℕ :=
  { ScoreScale.seq (Ultrafilter.of atTop) with
    wt := fun n => (n + 1 : ℝ)⁻¹
    pos := fun _ => by positivity }

theorem tapeScale_free : tapeScale.Free := Ultrafilter.of_le _

theorem tapeScale_reads {x : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun n => x n / (n + 1 : ℝ)) atTop (𝓝 r)) : tapeScale.Reads x r :=
  (h.mono_left tapeScale_free).congr fun _ => by
    simp [tapeScale, ScoreScale.seq, ScoreScale.total, div_eq_inv_mul]

abbrev tapeRolls {D : Script} (S : Square D) : ObFam (fun _ : ℕ => S.W.C) :=
  fun n => (S.slot (S.long n)).obj

theorem tapeUnit {D : Script} (S : Square D) :
    tapeScale.Reads (fun n => (tapeRolls S n).vol) 1 :=
  tapeScale_reads (tendsto_const_nhds.congr fun n => by
    rw [S.slot_vol, cab_long_width, div_self (by positivity)])

theorem build_register {D : Script} (S : Square D) :
    ∃ t : Tape S, RegisterOk t := by
  let _ : StagePortalTheory := StagePortal.theory
  obtain ⟨C, _, _, hC, ⟨P⟩⟩ := StagePortalTheory.create tapeScale (fun _ => S.W.C)
  obtain ⟨R, ⟨l⟩⟩ := P.has (X := tapeRolls S) (tapeUnit S).bound
  have _ : C.Full := hC tapeScale_free
  let op (f : D.R) (n : ℕ) := (S.slot (S.long n)).vert f
  have _ : Subsingleton (S.V 0).obj := cab_subsingleton_V S.toCabinet le_rfl
  let vert (v : AllVPlace D.K) : Tower (S.vertMotion v) :=
    trivialTower (VPlaceWeight v.2) (VPlaceWeight_pos v.2) (S.V 0).obj
  let put (v : AllVPlace D.K) (w : ℝ) : (S.V w).obj →+ vert v := 0
  let t : Tape S := ⟨C, R, l.cut, fun f => l.map l (op f), vert, put, sqLow S, sqLowAct S⟩
  refine ⟨t, ?_⟩
  refine {
    total_cut := l.reads_vol.unique (tapeUnit S)
    act_one := (congrArg (l.map l) (funext fun _ => baction_vert_one _)).trans l.map_id
    act_add := fun h k => (congrArg (l.map l)
      (funext fun _ => baction_vert_add _ h k)).trans (l.map_add l _ _)
    act_mul := fun h k => (congrArg (l.map l)
      (funext fun _ => baction_vert_mul _ h k)).trans (l.map_comp l l _ _)
    len_act_range := ?_
    take_bot := l.cut_bot
    take_top := l.cut_top
    take_inf := l.cut_inf
    take_sup := l.cut_sup
    len_take := fun X _ h => (l.reads_len X).unique (tapeScale_reads h)
    take_act := fun _ _ => l.cut_map l _ _ }
  intro f hf hp
  change len (l.map l (op f)).range = _
  rw [← l.cut_range]
  apply (l.reads_len _).unique
  simpa only [one_mul] using ((tapeUnit S).mul_const (Op.rank f)).congr fun n =>
    ((S.full (S.long n)).rank_vert hp hf).symm

/-! ## Finite trains (`Tape/Register/Pile.lean`) -/

section Trains

variable {D : Script} {S : Square D} (q : Nat.Primes) (p : ℝ) (s : S.menu) {d d' : ℝ}

def pile (U : (S.V d).obj.Cut) : ℕ → (S.slot s).obj.Cut
  | 0 => ⊥
  | k + 1 => (S.ev s d).map U ⊔ ((S.slot s).vert (scriptPow D q p)).map (pile U k)

theorem pile_mono (U : (S.V d).obj.Cut) : Monotone (pile q p s U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact sup_le_sup_left (Stage.Obj.Hom.map_mono _ ih) _

theorem pile_bot (d : ℝ) (n : ℕ) : pile q p s (d := d) ⊥ n = ⊥ := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [pile, ih, Stage.Obj.Hom.map_bot]

theorem pile_sup (U V : (S.V d).obj.Cut) (n : ℕ) :
    pile q p s (U ⊔ V) n = pile q p s U n ⊔ pile q p s V n := by
  induction n with
  | zero => simp [pile]
  | succ n ih => simp only [pile, ih, Stage.Obj.Hom.map_sup]; ac_rfl

theorem pile_send (U : (S.V d).obj.Cut) {f : D.R} (hf : Op.Good D.n f)
    (hw : d + Op.cost D.n f ≤ d') (n : ℕ) :
    pile q p s ((S.send f d d').map U) n =
      ((S.slot s).vert f).map (pile q p s U n) := by
  have c : Commute ((S.slot s).vert (scriptPow D q p)) ((S.slot s).vert f) :=
    baction_vert_pow_commute (C := S.W.C) (S.slot s).toBAction (op_good_rat hf) q p
  induction n with
  | zero => simp [pile, Stage.Obj.Hom.map_bot]
  | succ n ih =>
    rw [pile, pile, ih, ← Stage.Obj.Hom.comp_map, S.ev_send s hf hw, Stage.Obj.Hom.comp_map,
      ← Stage.Obj.Hom.mul_map, c.eq, Stage.Obj.Hom.mul_map, Stage.Obj.Hom.map_sup]

theorem pile_model {p : ℝ} (hp : 0 ≤ p) (hd : d ≤ p) {U : (S.V d).obj.Cut}
    {T : S.Sections} (hT : S.Module T) (hU : U ≤ T d) (n : ℕ) :
    ∃ V ≤ T (n * p), (S.ev s _).map V = pile q p s U n ∧ len V = n * len U := by
  induction n with
  | zero => exact ⟨⊥, bot_le, Stage.Obj.Hom.map_bot _, by simp [Stage.Obj.Cut.len_bot]⟩
  | succ n ih =>
    obtain ⟨V, hV, e, l⟩ := ih
    have hn : 0 ≤ (n : ℝ) * p := by positivity
    let w : ℝ := (n.succ : ℝ) * p
    have hw : w = p + n * p := by dsimp [w]; push_cast; ring
    have a : p ≤ w := by rw [hw]; simpa
    have b : (n : ℝ) * p + p ≤ w := by rw [hw, add_comm]
    refine ⟨(S.send 1 p w).map ((S.send 1 d p).map U) ⊔
      (S.send (scriptPow D q p) _ w).map V, ?_, ?_, ?_⟩
    · exact sup_le ((Stage.Obj.Hom.map_mono _ ((Stage.Obj.Hom.map_mono _ hU).trans
        (sq_module_one hT hd))).trans (sq_module_one hT a))
        ((Stage.Obj.Hom.map_mono _ hV).trans (sq_module_pow hT q hp b))
    · rw [Stage.Obj.Hom.map_sup, ← Stage.Obj.Hom.comp_map, cab_ev_send_one S.toCabinet s a,
        ← Stage.Obj.Hom.comp_map, cab_ev_send_one S.toCabinet s hd,
        ← Stage.Obj.Hom.comp_map, S.ev_send s (op_good_qpow q hp) (script_wc_pow q hp b),
        Stage.Obj.Hom.comp_map, e, pile]
    · rw [sq_len_radix S q hp hn hw,
        Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinet hd), l]
      push_cast; ring

end Trains

/-! ## Periodic trains, bands, palette, and coloring (`Tape/Register/{Train,Band,Palette,Color}.lean`) -/

section RegisterColor

variable {D : Script} {S : Square D} (t : Tape S) (hreg : RegisterOk t)
variable (q : Nat.Primes) (p : ℝ) {d d' : ℝ}
include hreg

def train (U : (S.V d).obj.Cut) : t.Cut :=
  t.take fun n => pile q p (S.long n) U ⌊(n + 1 : ℝ) / p⌋₊

omit hreg in
theorem train_def (U : (S.V d).obj.Cut) :
    train t q p U = t.take fun n => pile q p (S.long n) U ⌊(n + 1 : ℝ) / p⌋₊ := rfl

theorem train_sup (U V : (S.V d).obj.Cut) :
    train t q p (U ⊔ V) = train t q p U ⊔ train t q p V := by
  simp_rw [train, pile_sup]
  exact hreg.take_sup ..

theorem train_bot (d : ℝ) : train t q p (d := d) ⊥ = ⊥ := by
  simp_rw [train, pile_bot]
  exact hreg.take_bot

theorem train_mono : Monotone (train t q p (d := d)) :=
  fun U V h => sup_eq_right.mp ((train_sup t hreg q p U V).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem train_send (U : (S.V d).obj.Cut) {f : D.R} (hf : Op.Good D.n f)
    (hw : d + Op.cost D.n f ≤ d') :
    train t q p ((S.send f d d').map U) = (t.act f).map (train t q p U) := by
  simp_rw [train, pile_send q p _ U hf hw]
  exact hreg.take_act (op_good_rat hf) _

omit t hreg in
theorem long_tends : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem take_constant (U : (S.V d).obj.Cut) :
    t.take (fun n => (S.ev (S.long n) d).map U) = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [Stage.Obj.Cut.len_bot]
  symm; apply hreg.len_take
  refine (tendsto_const_nhds.div_atTop long_tends (a := len U)).congr' ?_
  filter_upwards [long_tends.eventually (eventually_ge_atTop d)] with n hn
  rw [Stage.Obj.Hom.len_map_of_injective (S.inj _ (by rwa [cab_long_width]))]

theorem len_act_pow (X : t.Cut) :
    len ((t.act (scriptPow D q p)).map X) = len X :=
  Stage.Obj.Hom.len_map_of_injective (tape_act_scalar_bijective t hreg (op_rat_qpow q p)
    ⟨_, rfl⟩ (scriptPow_ne_zero_eq q p)).1 X

theorem train_shift (U : (S.V d).obj.Cut) :
    (t.act (scriptPow D q p)).map (train t q p U) = train t q p U := by
  symm
  refine eq_of_len_eq ?_ (len_act_pow t hreg q p _).symm
  rw [← bot_sup_eq ((t.act _).map _), ← take_constant t hreg U, train,
    ← hreg.take_act (op_rat_qpow q p), ← hreg.take_sup]
  exact tape_take_mono t hreg fun n => pile_mono q p (S.long n) U (Nat.le_succ _)

omit t hreg in
theorem train_fit {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ↑⌊(n + 1 : ℝ) / p⌋₊ * p ≤ n + 1 :=
  (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))

theorem train_le_generic {p : ℝ} (hp : 0 < p) (hd : d ≤ p) {U : (S.V d).obj.Cut}
    {T : S.Sections} (hT : S.Module T) (hU : U ≤ T d) :
    train t q p U ≤ t.generic T := by
  refine tape_take_mono t hreg fun n => ?_
  obtain ⟨V, hV, e, -⟩ := pile_model q (S.long n) hp.le hd hT hU ⌊(n + 1 : ℝ) / p⌋₊
  rw [← e, ← cab_ev_send_one S.toCabinet _ (train_fit hp n), Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ ((Stage.Obj.Hom.map_mono _ hV).trans (sq_module_one hT (train_fit hp n)))

theorem len_train {p : ℝ} (hp : 0 < p) (hd : d ≤ p) (U : (S.V d).obj.Cut) :
    len (train t q p U) = len U / p := by
  apply hreg.len_take
  have h := (tendsto_nat_floor_div_atTop.comp
    (long_tends.atTop_div_const hp)).mul_const (len U / p)
  rw [one_mul] at h
  refine h.congr fun n => ?_
  obtain ⟨V, -, e, l⟩ := pile_model q (S.long n) hp.le hd
    (U := U) (sq_module_top S) le_top ⌊(n + 1 : ℝ) / p⌋₊
  rw [← e, Stage.Obj.Hom.len_map_of_injective (S.inj _ (by rw [cab_long_width]; exact train_fit hp n)),
    l, Function.comp_apply]
  field_simp

def band (a d : ℝ) : t.Cut :=
  (t.act (scriptPow D q a)).map (train t q p (d := d) ⊤)

theorem band_period (a d : ℝ) : band t q p (a + p) d = band t q p a d := by
  rw [band, scriptPow_add_eq, hreg.act_mul (op_rat_qpow ..) (op_rat_qpow ..),
    Stage.Obj.Hom.mul_map, train_shift t hreg]
  rfl

theorem band_shift (a b d : ℝ) :
    (t.act (scriptPow D q b)).map (band t q p a d) = band t q p (a + b) d := by
  rw [band, ← Stage.Obj.Hom.mul_map, ← hreg.act_mul (op_rat_qpow ..) (op_rat_qpow ..),
    ← scriptPow_add_eq, add_comm b]
  rfl

theorem band_spread (a : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : d + Op.cost D.n f ≤ d') :
    (t.act f).map (band t q p a d) ≤ band t q p a d' := by
  rw [band, ← Stage.Obj.Hom.mul_map,
    (tape_act_commute t hreg (op_good_rat hf) (op_rat_qpow ..) (scriptPow_commute_eq q a f).symm).eq,
    Stage.Obj.Hom.mul_map, ← train_send t hreg q p _ hf hw]
  exact Stage.Obj.Hom.map_mono _ (train_mono t hreg q p le_top)

theorem band_zero (a : ℝ) : band t q p a 0 = ⊥ := by
  rw [band, cab_bot_V S.toCabinet le_rfl ⊤, train_bot t hreg, Stage.Obj.Hom.map_bot]

theorem band_split (a : ℝ) (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    band t q p a (d + d') = band t q p a d ⊔ band t q p (a + d) d' := by
  rw [band, ← sq_radix_sup S q hd hd' rfl, train_sup t hreg, Stage.Obj.Hom.map_sup,
    ← Stage.Obj.Hom.map_top, ← Stage.Obj.Hom.map_top,
    train_send t hreg q p _ op_good_one (script_wc_one (by simpa)), hreg.act_one,
    Stage.Obj.Hom.one_map,
    train_send t hreg q p _ (op_good_qpow q hd) (script_wc_pow q hd (add_comm ..).le),
    ← Stage.Obj.Hom.mul_map, ← hreg.act_mul (op_rat_qpow ..) (op_rat_qpow ..), ← scriptPow_add_eq]
  rfl

theorem band_bound {a : ℝ} (hd : 0 ≤ d) {k : ℕ} {X : t.Cut}
    (h : ∀ i : ℕ, i < k → band t q p (a + i * d) d ≤ X) :
    band t q p a (k * d) ≤ X := by
  induction k with
  | zero => simp [band_zero t hreg]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, band_split t hreg q p _ (by positivity) hd]
    exact sup_le (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

theorem len_band {p : ℝ} (a : ℝ) (hp : 0 < p) (h : d ≤ p) (hd : 0 ≤ d) :
    len (band t q p a d) = d / p := by
  rw [band, len_act_pow t hreg, len_train t hreg q hp h, len_top]
  exact congrArg (· / p) (sq_V_vol_eq S hd)

theorem band_full {p : ℝ} (a : ℝ) (hp : 0 < p) : band t q p a p = ⊤ :=
  eq_of_len_eq le_top (((len_band t hreg q a hp le_rfl hp.le).trans
    (div_self hp.ne')).trans hreg.total_cut.symm)

theorem band_inf_cheap {p : ℝ} (a : ℝ) (hp : 0 < p) (h : d ≤ p) (hd : 0 ≤ d)
    {X : t.Cut} (hX : t.Cheap X) :
    len (band t q p a d) * len X ≤ len (band t q p a d ⊓ X) := by
  have sub := (train_le_generic t hreg q hp h (tape_sat_module t X) le_rfl).trans
    (tape_generic_sat_le t hreg X)
  have e : (t.act (scriptPow D q a)).map (train t q p (t.sat X d)) ≤ band t q p a d ⊓ X :=
    le_inf (Stage.Obj.Hom.map_mono _ (train_mono t hreg q p le_top))
      ((Stage.Obj.Hom.map_mono _ sub).trans
        (tape_stable_scalar t hreg (op_rat_qpow ..) ⟨_, rfl⟩ (tape_small_adm t hX.1)))
  simpa only [len_act_pow t hreg, len_train t hreg q hp h, tape_len_sat_cheap t hreg hX hd,
    len_band t hreg q a hp h hd, div_mul_eq_mul_div] using len_mono e

omit t hreg in
theorem cell_fits {w : ℝ} (hw : 0 < w) (m : ℕ) [NeZero m] : w ≤ m * w :=
  le_mul_of_one_le_left hw.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))

theorem len_cell {w : ℝ} (hw : 0 < w) (m : ℕ) [NeZero m] (a : ℝ) :
    len (band t q (m * w) a w) = 1 / (m : ℝ) := by
  rw [len_band t hreg q a (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le]
  field_simp

def palette {w : ℝ} (hw : 0 < w) (m : ℕ) [NeZero m] : RBlocks t.Cut (Fin m) where
  block i := band t q (m * w) (i.val * w) w
  cover := by
    apply top_unique
    refine (band_full t hreg q 0 (p := m * w) (hw.trans_le (cell_fits hw m))).ge.trans ?_
    apply band_bound t hreg _ _ hw.le
    intro i hi
    rw [zero_add]
    exact le_iSup (fun i : Fin m => band t q (m * w) (i.val * w) w) ⟨i, hi⟩
  mass := by
    simp [len_cell t hreg q hw m, hreg.total_cut,
      (show (m : ℝ) ≠ 0 by exact_mod_cast NeZero.ne m)]

theorem palette_split {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] {X : t.Cut} (hX : t.Cheap X) :
    (palette t hreg q hw m).Split X := by
  let b := palette t hreg q hw m
  apply rank_eq (b.glue_le fun _ => inf_le_right)
  rw [b.len_glue]
  have h : len X = ∑ i, len (b.block i) * len X := by
    rw [← Finset.sum_mul, b.mass, hreg.total_cut, one_mul]
  exact h.le.trans (Finset.sum_le_sum fun _ _ =>
    band_inf_cheap t hreg q _ (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le hX)

theorem band_cell {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] (n : ℕ) :
    band t q (m * w) (n * w) w = (palette t hreg q hw m).block (Fin.ofNat m n) := by
  have e : Function.Periodic (fun n : ℕ => band t q (m * w) (n * w) w) m := fun n => by
    beta_reduce
    rw [Nat.cast_add, add_mul, band_period t hreg]
  exact (e.map_mod_nat n).symm

theorem palette_shift {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] (i : Fin m) :
    (t.act (scriptPow D q w)).map ((palette t hreg q hw m).block i) =
      (palette t hreg q hw m).block (i + Fin.ofNat m 1) := by
  have h : i + Fin.ofNat m 1 = Fin.ofNat m (i.val + 1) := Fin.ext (Nat.add_mod_mod ..)
  rw [h, ← band_cell t hreg q hw, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact band_shift t hreg q (m * w) (i.val * w) w w

theorem palette_speed {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] {f : D.R}
    (hf : Op.Good D.n f) {k : ℕ} (hc : Op.cost D.n f ≤ k * w) (i : Fin m) {X : t.Cut}
    (h : ∀ a : ℕ, a ≤ k → (palette t hreg q hw m).block (Fin.ofNat m (i.val + a)) ≤ X) :
    (t.act f).map ((palette t hreg q hw m).block i) ≤ X := by
  have h' : w + Op.cost D.n f ≤ k.succ * w := by rw [Nat.cast_succ]; linarith
  refine (band_spread t hreg q (m * w) _ hf h').trans (band_bound t hreg q (m * w) hw.le ?_)
  intro a ha
  rw [← add_mul, ← Nat.cast_add, band_cell t hreg q hw]
  exact h a (Nat.le_of_lt_succ ha)

theorem colors_of_reg : ColorsOk t where
  exists_color q {w m} hw hm := by
    let _ : NeZero m := ⟨hm.ne'⟩
    let b := palette t hreg q hw m
    refine ⟨{ proj := b.proj
              ortho := b.proj_mul_proj
              sum := b.sum_proj
              rank := fun i => ?_
              cheap := fun i X h => by
                have hsp : b.Split X := palette_split t hreg q hw h
                intro y hy
                obtain ⟨x, hx, rfl⟩ := Stage.Obj.Hom.mem_map.mp hy
                rw [← hsp] at hx
                have himg : (b.proj i).map (b.glue (fun _ => X)) ≤ b.block i ⊓ X := by
                  unfold RBlocks.glue
                  rw [Stage.Obj.Hom.map_iSup]
                  refine iSup_le fun j => ?_
                  by_cases hij : j = i
                  · subst hij
                    intro z hz
                    obtain ⟨u, hu, rfl⟩ := Stage.Obj.Hom.mem_map.mp hz
                    rw [b.proj_on hu.1]
                    exact hu
                  · intro z hz
                    obtain ⟨u, hu, rfl⟩ := Stage.Obj.Hom.mem_map.mp hz
                    rw [b.proj_off hu.1 hij]
                    exact zero_mem _
                exact (himg ((b.proj i).map_mem hx)).2
              commute := fun i f hf hc =>
                b.commute_proj id Function.injective_id
                  (fun _ => band_spread t hreg q _ _ hf (by simpa)) i
              shift := fun i j h => by
                have e : j = i + Fin.ofNat m 1 := Fin.ext (h.trans (Nat.add_mod_mod ..).symm)
                rw [e]
                exact b.commute_proj (· + Fin.ofNat m 1) (add_left_injective _)
                  (fun k => (palette_shift t hreg q hw k).le) i
              speed := fun {f k} hf hc i j h => by
                have sub : (t.act f).map (b.block i) ≤ (b.proj j).ker := by
                  refine palette_speed t hreg q hw hf hc i fun a ha x hx =>
                    Stage.Obj.Hom.mem_ker.mpr (b.proj_off hx ?_)
                  exact fun he => h a ha (congrArg Fin.val he.symm)
                exact Stage.Obj.Hom.ext fun x =>
                  Stage.Obj.Hom.mem_ker.mp (sub ((t.act f).map_mem (b.proj_mem i x))) }⟩
    rw [b.range_proj]
    exact len_cell t hreg q hw m _

end RegisterColor

end Conjectures.Bsd.ShaAvTapeP457RegColors

/-- Final target theorem for `L-bsd-sha-av-tape-p457-register-colors`. -/
theorem Conjectures.Bsd.ShaAvTapeP457RegisterColors :
    Conjectures.Bsd.ShaAvTapeV1.BlockTape1RegisterColors :=
  ⟨fun S => by
    obtain ⟨t, hreg⟩ := Conjectures.Bsd.ShaAvTapeP457RegColors.build_register S
    exact ⟨t, hreg, Conjectures.Bsd.ShaAvTapeP457RegColors.colors_of_reg t hreg⟩⟩
