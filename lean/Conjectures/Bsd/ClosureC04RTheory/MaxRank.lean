import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureC04RTheory.EngineAndPNT
import Conjectures.Bsd.ClosureC04RTheory.RightNeutral
import Conjectures.Bsd.ClosureC04RTheory.KernelBalanced
import Conjectures.Bsd.ClosureC04RTheory.TestTransport
import Conjectures.Bsd.ClosureC04RTheory.BalancedSub

/-!
Unconditional proof of `Conjectures.Bsd.C04RTheoryCompat.SlotTheory` (providing
`MaxEval F` for every `F.WeakRF P`).

Adapted from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/C04/Slot/{MaxRank,Pay,Cross,Cost,Window}.lean` and
`C03/Loc/Loss/{CRT,Defect,Sum}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.C04RTheoryMaxRank

open Filter Topology Set
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box Band)
open Conjectures.Bsd.SeedC07 (logPrime pWeight pWeight_pos)
open Conjectures.Bsd.C04RTheoryCompat
open Conjectures.Bsd.C04RTheoryEngine
open RNeutral Conjectures.Bsd.C04RTheoryKB BStage BSub
open Sheet.Map.Total

variable {W : Coh}

private theorem iso_comp_inv {C : Sheet} {f : C.Arr} (hi : f.Iso) : Arr.comp f f.inv = f.tgt.id :=
  Conjectures.Bsd.C04RTheoryCompat.comp_into hi.1 rfl (by rw [Ob.im_id, hi.2])

private theorem logPrime_pos' (p : Nat.Primes) : 0 < logPrime p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private theorem eq_of_le_of_len_eq {D : Sheet} [D.Length] [D.Ranked] {U V : D.Cut}
    (h : U ≤ V) (he : len U = len V) : U = V := by
  by_contra hne
  exact (Sheet.Ranked.strict (lt_of_le_of_ne h hne)).ne he

private theorem len_sup_add_len_inf' {D : Sheet} [D.Length] (U V : D.Cut) :
    len (U ⊔ V) + len (U ⊓ V) = len U + len V := by
  have h : len (U ⊓ V) + len (U ⊔ V) = len U + len V := (Sheet.Length.charge D).val U V
  linarith

private theorem tor_charge_le {A : W.C.Ob} (ht : W.Tor A) {U V : W.C.Cut}
    (hUV : U ≤ V) (hVA : V ≤ A.full) : W.charge U ≤ W.charge V := by
  have h0 (Z : W.C.Cut) (hZ : Z ≤ A.full) : W.η.cut Z = ⊥ :=
    cut_eq_bot_of_len (le_antisymm
      ((len_mono (cut_le_full W.η (all A) hZ)).trans_eq ht) (Cut.len_nonneg _))
  exact chargeLeOfCut W hUV hVA (by rw [h0 V hVA, h0 U (hUV.trans hVA)])

private theorem degL [W.Here] {T A : W.C.Ob} (h : W.Tor T) (a : W.Bundle A) :
    W.d (T * A) = W.d T * W.r A := by
  have hi := braidI T A
  have he : (Tensor.braid T A).im = (A * T).full := by
    have := hi.2; change _ = (Tensor.braid T A).tgt.full at this
    rwa [(Tensor.braid_on T A).tgt] at this
  have h1 := chargeMapMono W.charge hi.1 le_rfl
  change W.charge (Tensor.braid T A).im = W.charge (Tensor.braid T A).src.full at h1
  rw [he, (Tensor.braid_on T A).src] at h1
  change W.d (A * T) = W.d (T * A) at h1
  rw [← h1, degR h a, mul_comm]

private theorem torL [W.Here] {T : W.C.Ob} (h : W.Tor T) (A : W.C.Ob) :
    W.Tor (T * A) := by
  change W.r (T * A) = 0
  rw [rank_mul, show W.r T = 0 from h, zero_mul]

private theorem reg_bot' {A : W.C.Ob} (ha : W.Bundle A) : W.Reg A ⊥ :=
  ⟨⟨ha, bot_le⟩, ⊥, bot_le, cut_bot W.η⟩

private theorem reg_full' {A : W.C.Ob} (ha : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  ⟨⟨ha, le_rfl⟩, A.full, le_rfl, cut_full W.η (all A)⟩

private theorem reg_ker' {A : W.C.Ob} {f : W.C.Arr} (ha : W.Bundle A) (hs : f.src = A) :
    W.Reg A (W.η.arr f).ker :=
  ⟨⟨ha, (Arr.ker_le_full _).trans_eq (by rw [(arr_on W.η f).src, hs])⟩,
   f.ker, (Arr.ker_le_full _).trans_eq (congrArg Ob.full hs), cutKer W.η f⟩

private theorem reg_inf' {A : W.C.Ob} {X Y : W.G.Cut} (hx : W.Reg A X) (hy : W.Reg A Y) :
    W.Reg A (X ⊓ Y) := by
  obtain ⟨U, hU, rfl⟩ := hx.lift
  obtain ⟨V, hV, rfl⟩ := hy.lift
  exact ⟨⟨hx.bundle, inf_le_left.trans hx.le⟩,
    U ⊓ V, inf_le_left.trans hU, cut_inf W.η (all A) hU hV⟩

private theorem reg_comap' {A B : W.C.Ob} {f : W.C.Arr} {Y : W.G.Cut}
    (ha : W.Bundle A) (hf : f.On A B) (hy : W.Reg B Y) :
    W.Reg A ((W.η.arr f).comap Y) := by
  obtain ⟨V, hV, rfl⟩ := hy.lift
  exact ⟨⟨ha, (Arr.comap_le_full _ _).trans_eq (by rw [(arr_on W.η f).src, hf.src])⟩,
    f.comap V, (Arr.comap_le_full _ _).trans_eq (congrArg Ob.full hf.src),
    cut_comap W.η f V (all _) (all _) (hf.tgt ▸ hV)⟩

private theorem reg_map' {A B : W.C.Ob} {f : W.C.Arr} {X : W.G.Cut}
    (hb : W.Bundle B) (hf : f.On A B) (hx : W.Reg A X) :
    W.Reg B ((W.η.arr f).map X) := by
  obtain ⟨U, hU, rfl⟩ := hx.lift
  exact ⟨⟨hb, (Arr.map_le_full _ _).trans_eq (by rw [(arr_on W.η f).tgt, hf.tgt])⟩,
    f.map U, (Arr.map_le_full _ _).trans_eq (congrArg Ob.full hf.tgt),
    cut_map W.η f U (all _) (all _) (hf.src ▸ hU)⟩

private def cutLoss (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y) + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y

private lemma subdivide_Ioc (n : ℕ) {a b : ℝ} (hab : a < b) (hstep : b - a ≤ n * 0.54) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → Band),
      Band.Partition a b g ∧ ∀ j, a ≤ (g j).lo := by
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hstep; linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδpos : 0 < (b - a) / n := div_pos hdiff hnpos
  have hδle : (b - a) / n ≤ 0.54 := (div_le_iff₀ hnpos).mpr (by linarith)
  let g (k : Fin n) : Band := Band.ofEll (a + k.val * ((b - a) / n)) ((b - a) / n) hδpos hδle
  refine ⟨Fin n, inferInstance, g, ⟨?_, ?_⟩, fun k => ?_⟩
  · intro i j hij
    rw [Band.Disj]
    rcases lt_or_gt_of_ne hij with h | h
    · left; change a + (i.val : ℝ) * _ + _ ≤ a + (j.val : ℝ) * _
      have : (i.val + 1 : ℝ) ≤ j.val := by exact_mod_cast h
      nlinarith
    · right; change a + (j.val : ℝ) * _ + _ ≤ a + (i.val : ℝ) * _
      have : (j.val + 1 : ℝ) ≤ i.val := by exact_mod_cast h
      nlinarith
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i y hy => ?_) ?_
    · unfold Band.oc at hy
      have hi1 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hi2 : (i.val + 1 : ℝ) ≤ n := by exact_mod_cast i.isLt
      have hmul : (n : ℝ) * ((b - a) / n) = b - a := mul_div_cancel₀ _ hnpos.ne'
      change a + i.val * ((b - a) / n) < y ∧ y ≤ a + i.val * ((b - a) / n) + (b - a) / n at hy
      exact ⟨by nlinarith, by nlinarith⟩
    · intro y hy
      let k_nat := ⌈(y - a) / ((b - a) / n)⌉₊ - 1
      have hpos_div : 0 < (y - a) / ((b - a) / n) := div_pos (sub_pos.mpr hy.1) hδpos
      have hceil_pos : 0 < ⌈(y - a) / ((b - a) / n)⌉₊ := Nat.ceil_pos.mpr hpos_div
      have hceil_le : ⌈(y - a) / ((b - a) / n)⌉₊ ≤ n :=
        Nat.ceil_le.mpr <| by
          rw [div_le_iff₀ hδpos, mul_div_cancel₀ _ hnpos.ne']; linarith [hy.2]
      let k : Fin n := ⟨k_nat, by omega⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      unfold Band.oc
      change a + k_nat * ((b - a) / n) < y ∧ y ≤ a + k_nat * ((b - a) / n) + (b - a) / n
      have hcast : (k_nat : ℝ) + 1 = (⌈(y - a) / ((b - a) / n)⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hceil_pos
      have h1 : (k_nat : ℝ) < (y - a) / ((b - a) / n) := by
        have := Nat.ceil_lt_add_one hpos_div.le; linarith
      have h2 : (y - a) / ((b - a) / n) ≤ (k_nat : ℝ) + 1 := by
        rw [hcast]; exact Nat.le_ceil _
      rw [lt_div_iff₀ hδpos] at h1
      rw [div_le_iff₀ hδpos] at h2
      constructor <;> linarith
  · change a ≤ a + k.val * ((b - a) / n)
    have : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    nlinarith

private theorem extendB (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Box.Period p B.h X ∧ ∃ i, X i = B := by
  have hl : B.hi < B.lo + logPrime p := by
    have := B.band.ell_lt_logPrime p; unfold Band.ell at this; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.lo + logPrime p - B.hi) / 0.54)
  obtain ⟨κ, instκ, g, pg, qg⟩ :=
    subdivide_Ioc n hl ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.54)).mp hn).le
  let X : Option κ → Box := fun
    | none => B
    | some j => ⟨g j, B.h, B.h_nonneg⟩
  refine ⟨Option κ, inferInstance, X, ⟨⟨B.lo, ?_, ?_⟩, fun i => by cases i <;> rfl⟩, none, rfl⟩
  · rintro (i | i) (j | j) ne
    · exact absurd rfl ne
    · exact Or.inl (qg j)
    · exact Or.inr (qg i)
    · exact pg.disj (fun e => ne (congrArg some e))
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_ | j, hx⟩
      · exact ⟨hx.1, hx.2.trans hl.le⟩
      · have : x ∈ Set.Ioc B.hi (B.lo + logPrime p) := by
          rw [← pg.union_oc]; exact Set.mem_iUnion.mpr ⟨j, hx⟩
        exact ⟨B.lo_lt_hi.trans this.1, this.2⟩
    · intro hx
      by_cases hle : x ≤ B.hi
      · exact ⟨none, hx.1, hle⟩
      · have : x ∈ ⋃ j, (g j).oc := by rw [pg.union_oc]; exact ⟨lt_of_not_ge hle, hx.2⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp this; exact ⟨some j, hj⟩

private theorem periodMass {p : Nat.Primes} {h : ℝ} {ι : Type} [Fintype ι] {A : ι → Box}
    (part : Box.Period p h A) : ∑ i, (A i).mass = h * logPrime p := by
  obtain ⟨a, hdisj_b, hunion_b⟩ := part.exists_part
  simp_rw [Box.mass, part.thick, ← Finset.mul_sum]
  congr 1
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset ι))
      (fun i j => Disjoint (A i).band.oc (A j).band.oc) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hdisj_b hij with h1 | h1
    · linarith [hxi.2, hxj.1]
    · linarith [hxj.2, hxi.1]
  have hvol : MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset ι), (A i).band.oc) =
      ∑ i : ι, MeasureTheory.volume (A i).band.oc :=
    MeasureTheory.measure_biUnion_finset hdisj (fun i _ => measurableSet_Ioc)
  have hunion : (⋃ i ∈ (Finset.univ : Finset ι), (A i).band.oc) = Set.Ioc a (a + logPrime p) := by
    simpa using hunion_b
  rw [hunion, Real.volume_Ioc] at hvol
  simp_rw [Band.oc, Real.volume_Ioc] at hvol
  have hsum : ENNReal.ofReal (logPrime p) = ENNReal.ofReal (∑ i : ι, (A i).ell) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (A i).ell_pos.le)]
    simp only [Band.ell]
    simpa [add_sub_cancel_left] using hvol
  exact ((ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => (A i).ell_pos.le)
    (logPrime_pos' p).le).mp hsum.symm)

private theorem eta_zero_arr (X Y : W.C.Ob) :
    W.η.arr (X.zero Y) = (W.η.ob X).zero (W.η.ob Y) := by
  have hadd := W.η.arr_add' (X.zero Y) (X.zero Y) ⟨rfl, rfl⟩ (all _) (all _)
  have h00 : X.zero Y + X.zero Y = X.zero Y :=
    Arr.ext (by rw [Arr.src_add]) (by rw [Arr.tgt_add])
      fun x => by rw [Arr.add_apply ⟨rfl, rfl⟩, Ob.zero_apply, add_zero]
  rw [h00] at hadd
  exact Arr.ext (W.η.src_arr _) (W.η.tgt_arr _) fun x => by
    have := congrArg (fun a : W.G.Arr => a.run x) hadd
    rw [Arr.add_apply ⟨by rw [W.η.src_arr], by rw [W.η.tgt_arr]⟩] at this
    exact (add_eq_left.mp this.symm).trans (Ob.zero_apply ..).symm

private theorem map_zero_arr {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd] (X Y : C.Ob) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  have hadd := F.arr_add' (X.zero Y) (X.zero Y) ⟨rfl, rfl⟩ (all _) (all _)
  have h00 : X.zero Y + X.zero Y = X.zero Y :=
    Arr.ext (by rw [Arr.src_add]) (by rw [Arr.tgt_add])
      fun x => by rw [Arr.add_apply ⟨rfl, rfl⟩, Ob.zero_apply, add_zero]
  rw [h00] at hadd
  exact Arr.ext (F.src_arr _) (F.tgt_arr _) fun x => by
    have := congrArg (fun a : D.Arr => a.run x) hadd
    rw [Arr.add_apply ⟨by rw [F.src_arr], by rw [F.tgt_arr]⟩] at this
    exact (add_eq_left.mp this.symm).trans (Ob.zero_apply ..).symm

private theorem stack_lift_on {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι) (X : C.Ob)
    (a : ι → C.Arr) : (s.lift X a).On X s.total :=
  ⟨rfl, rfl⟩

private theorem stack_pr_ext {C : Sheet} {ι : Type} [Fintype ι] (s : C.Stack ι) {X : C.Ob}
    {f g : C.Arr} (hf : f.On X s.total) (hg : g.On X s.total)
    (h : ∀ i, Arr.comp (s.pr i) f = Arr.comp (s.pr i) g) : f = g := by
  refine Arr.ext (hf.src.trans hg.src.symm) (hf.tgt.trans hg.tgt.symm) fun x => ?_
  have hx : f.run x ∈ s.total.full := by
    have h1 := congrArg (fun a : C.Arr => a.run x) (Arr.id_comp hf.tgt)
    rw [Arr.comp_apply] at h1; rw [← h1]; exact Ob.id_mem s.total _
  have hgx : g.run x ∈ s.total.full := by
    have h1 := congrArg (fun a : C.Arr => a.run x) (Arr.id_comp hg.tgt)
    rw [Arr.comp_apply] at h1; rw [← h1]; exact Ob.id_mem s.total _
  have ef := congrArg (fun a : C.Arr => a.run (f.run x)) s.sum_inc_pr
  change (s.total.sumAll s.total _).run (f.run x) = C.pr s.total (f.run x) at ef
  rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i)), C.pr_self s.total hx] at ef
  have eg := congrArg (fun a : C.Arr => a.run (g.run x)) s.sum_inc_pr
  change (s.total.sumAll s.total _).run (g.run x) = C.pr s.total (g.run x) at eg
  rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i)), C.pr_self s.total hgx] at eg
  rw [← ef, ← eg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Arr.comp_apply, Arr.comp_apply, ← Arr.comp_apply (s.pr i), ← Arr.comp_apply (s.pr i), h i]

private def stackMap {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd]
    {ι : Type} [Fintype ι] (s : C.Stack ι) : D.Stack ι where
  part i := F.ob (s.part i)
  total := F.ob s.total
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := ⟨by rw [F.src_arr, (s.inc_on i).src], by rw [F.tgt_arr, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [F.src_arr, (s.pr_on i).src], by rw [F.tgt_arr, (s.pr_on i).tgt]⟩
  pr_inc i := by
    rw [← F.arr_comp' _ _ ((s.inc_on i).tgt.trans (s.pr_on i).src.symm) (all _) (all _) (all _),
      s.pr_inc i, F.arr_id' _ (all _)]
  pr_inc_ne hij := by
    rw [← F.arr_comp' _ _ ((s.inc_on _).tgt.trans (s.pr_on _).src.symm) (all _) (all _) (all _),
      s.pr_inc_ne hij]
    exact map_zero_arr F _ _
  sum_inc_pr := by
    classical
    let a (i : ι) : C.Arr := Arr.comp (s.inc i) (s.pr i)
    let b (i : ι) : D.Arr := Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i))
    have ha (i : ι) : (a i).On s.total s.total := (s.inc_on i).comp (s.pr_on i)
    have hb (i : ι) : (b i).On (F.ob s.total) (F.ob s.total) :=
      ⟨by rw [Arr.src_comp, F.src_arr, (s.pr_on i).src],
       by rw [Arr.tgt_comp, F.tgt_arr, (s.inc_on i).tgt]⟩
    have hba (i : ι) : b i = F.arr (a i) :=
      (F.arr_comp' _ _ ((s.pr_on i).tgt.trans (s.inc_on i).src.symm) (all _) (all _) (all _)).symm
    have hfin (I : Finset ι) :
        (F.ob s.total).sumAll (F.ob s.total) (fun i => if i ∈ I then b i else (F.ob s.total).zero (F.ob s.total)) =
        F.arr (s.total.sumAll s.total (fun i => if i ∈ I then a i else s.total.zero s.total)) := by
      have haI (i : ι) : (if i ∈ I then a i else s.total.zero s.total).On s.total s.total := by
        split_ifs; exact ha i; exact ⟨rfl, rfl⟩
      have hbI (i : ι) : (if i ∈ I then b i else (F.ob s.total).zero (F.ob s.total)).On (F.ob s.total) (F.ob s.total) := by
        split_ifs; exact hb i; exact ⟨rfl, rfl⟩
      induction I using Finset.induction_on with
      | empty =>
        have h1 : (F.ob s.total).sumAll (F.ob s.total) (fun _ : ι => (F.ob s.total).zero (F.ob s.total)) =
            (F.ob s.total).zero (F.ob s.total) := by
          refine Arr.ext (by rfl) (by rfl) fun x => ?_
          rw [Ob.sumAll_apply (X := F.ob s.total) (Y := F.ob s.total) (f := fun _ : ι => (F.ob s.total).zero (F.ob s.total)) (fun _ => ⟨rfl, rfl⟩)]
          simp [Ob.zero_apply]
        have h2 : s.total.sumAll s.total (fun _ : ι => s.total.zero s.total) = s.total.zero s.total := by
          refine Arr.ext (by rfl) (by rfl) fun x => ?_
          rw [Ob.sumAll_apply (X := s.total) (Y := s.total) (f := fun _ : ι => s.total.zero s.total) (fun _ => ⟨rfl, rfl⟩)]
          simp [Ob.zero_apply]
        simp only [Finset.notMem_empty, ↓reduceIte, h1, h2]
        exact (map_zero_arr F _ _).symm
      | @insert i I hi ih =>
        have haS (j : ι) : (if j ∈ I then a j else s.total.zero s.total).On s.total s.total := by
          split_ifs; exact ha j; exact ⟨rfl, rfl⟩
        have hbS (j : ι) : (if j ∈ I then b j else (F.ob s.total).zero (F.ob s.total)).On (F.ob s.total) (F.ob s.total) := by
          split_ifs; exact hb j; exact ⟨rfl, rfl⟩
        have hsplit_a : s.total.sumAll s.total (fun j => if j ∈ insert i I then a j else s.total.zero s.total) =
            a i + s.total.sumAll s.total (fun j => if j ∈ I then a j else s.total.zero s.total) := by
          apply Arr.ext (by rw [Arr.src_add, (ha i).src]; rfl)
            (by rw [Arr.tgt_add, (ha i).tgt]; rfl)
          intro x
          rw [Ob.sumAll_apply haI, Arr.add_apply ⟨(ha i).src, (ha i).tgt⟩, Ob.sumAll_apply haS]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => (if j ∈ I then a j else s.total.zero s.total).run x) (Finset.mem_univ i)]
          simp only [Finset.mem_insert_self, ↓reduceIte, hi, Ob.zero_apply, zero_add]
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hne]
        have hsplit_b : (F.ob s.total).sumAll (F.ob s.total) (fun j => if j ∈ insert i I then b j else (F.ob s.total).zero (F.ob s.total)) =
            b i + (F.ob s.total).sumAll (F.ob s.total) (fun j => if j ∈ I then b j else (F.ob s.total).zero (F.ob s.total)) := by
          apply Arr.ext (by rw [Arr.src_add, (hb i).src]; rfl)
            (by rw [Arr.tgt_add, (hb i).tgt]; rfl)
          intro x
          rw [Ob.sumAll_apply hbI, Arr.add_apply ⟨(hb i).src, (hb i).tgt⟩, Ob.sumAll_apply hbS]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => (if j ∈ I then b j else (F.ob s.total).zero (F.ob s.total)).run x) (Finset.mem_univ i)]
          simp only [Finset.mem_insert_self, ↓reduceIte, hi, Ob.zero_apply, zero_add]
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hne]
        rw [hsplit_b, hsplit_a, F.arr_add' _ _ ⟨(ha i).src, (ha i).tgt⟩ (all _) (all _), ← hba i, ← ih haS hbS]
    have hU := hfin Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte] at hU
    rw [show (F.ob s.total).sumAll (F.ob s.total) (fun i => Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i))) =
      F.arr (s.total.sumAll s.total fun i => Arr.comp (s.inc i) (s.pr i)) from hU,
      s.sum_inc_pr, F.arr_id' _ (all _)]

/-! ## 1. Stack, saturation, and finite-sum CRT defect bound -/

private theorem stackRank [W.Here] {ι : Type} [Fintype ι] (s : W.C.Stack ι) :
    W.r s.total = ∑ i, W.r (s.part i) := by
  classical
  let V (i : ι) : W.G.Cut := W.η.cut (s.inc i).im
  have allV : (W.η.ob s.total).full = Finset.univ.sup V := by
    rw [← cut_full W.η (all s.total)]
    refine le_antisymm ?_ (Finset.sup_le fun i _ => ?_)
    · have hle : s.total.full ≤ Finset.univ.sup (fun i => (s.inc i).im) :=
        spanInc s fun i => Finset.le_sup (f := fun i => (s.inc i).im) (Finset.mem_univ i)
      refine (cut_mono W.η hle).trans ?_
      have hsup (I : Finset ι) : W.η.cut (I.sup fun i => (s.inc i).im) = I.sup V := by
        induction I using Finset.induction_on with
        | empty => exact cut_bot W.η
        | @insert i I _ ih => rw [Finset.sup_insert, Finset.sup_insert, C04RTheoryCompat.cut_sup W.η, ih]
      exact (hsup Finset.univ).le
    · exact C04RTheoryCompat.cut_mono W.η ((s.inc i).im_le_full.trans (congrArg Ob.full (s.inc_on i).tgt).le)
  have hval (I : Finset ι) : len (I.sup V) = ∑ i ∈ I, W.r (s.part i) := by
    induction I using Finset.induction_on with
    | empty => simp [Sheet.Cut.len_bot]
    | @insert i I hi ih =>
      have hker : I.sup V ≤ (W.η.arr (s.pr i)).ker := by
        refine Finset.sup_le fun j hj => ?_
        have ne : i ≠ j := fun e => hi (e ▸ hj)
        have h1 : (W.η.arr (s.pr i)).map (V j) = ⊥ := by
          unfold V
          rw [cutIm, ← Arr.im_comp,
            ← W.η.arr_comp' _ _ ((s.inc_on j).tgt.trans (s.pr_on i).src.symm) (all _) (all _) (all _),
            s.pr_inc_ne ne, eta_zero_arr]
          exact bot_unique fun x hx => by
            obtain ⟨_, _, rfl⟩ := (memMap _ _ _).mp hx; exact (memBot _).mpr (Ob.zero_apply ..)
        have hle : V j ≤ (W.η.arr (s.pr i)).src.full := by
          rw [(arr_on W.η _).src, (s.pr_on i).src]; unfold V; rw [cutIm]
          exact (Arr.im_le_full _).trans (by rw [(arr_on W.η _).tgt, (s.inc_on j).tgt])
        exact (Arr.map_eq_bot_iff hle).mp h1
      have dis : V i ⊓ I.sup V = ⊥ := by
        refine bot_unique fun x hx => (memBot x).mpr ?_
        obtain ⟨y, hy, hyx⟩ := (memMap _ _ _).mp (by
          have h1 := ((memInf _ _ _).mp hx).1; unfold V at h1; rwa [cutIm] at h1)
        have hz := ((memKer _ _).mp (hker ((memInf _ _ _).mp hx).2)).2
        rw [← hyx, ← Arr.comp_apply,
          ← W.η.arr_comp' _ _ ((s.inc_on i).tgt.trans (s.pr_on i).src.symm) (all _) (all _) (all _),
          s.pr_inc, W.η.arr_id' _ (all _)] at hz
        rw [(arr_on W.η _).src, (s.inc_on i).src] at hy
        have zy := (W.G.pr_self (W.η.ob (s.part i)) hy).symm.trans hz
        rw [← hyx, zy, map_zero]
      have hlen_i : len (V i) = W.r (s.part i) := by
        unfold V; rw [cutIm]
        exact (arrMono W.η (incMono s i)).len_eq.trans
          (by rw [(arr_on W.η _).src, (s.inc_on i).src]; rfl)
      have hmod := len_sup_add_len_inf' (V i) (I.sup V)
      rw [dis, Sheet.Cut.len_bot, add_zero, hlen_i, ih] at hmod
      rw [Finset.sup_insert, Finset.sum_insert hi, hmod]
  change len (W.η.ob s.total).full = _
  rw [allV, hval]

private theorem mono_of_eta_mono [W.Here] {A : W.C.Ob} {f : W.C.Arr}
    (hs : f.src = A) (ha : W.Bundle A) (hm : (W.η.arr f).Mono) : f.Mono :=
  (W.bundle_iff A).mp ha (hs ▸ f.ker_le_full) (by rw [cutKer, hm])

private theorem sat_eq_of_eq [W.Here] {A : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut}
    (hx : W.Reg A X) (hs : W.Saturated A U) (he : W.η.cut U = X) :
    W.sat A X = U :=
  le_antisymm (leOfSaturated W hs (sat_spec hx).1.le ((sat_spec hx).2.trans he.symm).le)
    (leOfSaturated W (sat_spec hx).1 hs.le (he.trans (sat_spec hx).2.symm).le)

private theorem sat_inf_ker [W.Here] {A B : W.C.Ob} {f : W.C.Arr}
    (hf : f.On A B) (ha : W.Bundle A) (hb : W.Bundle B)
    {X : W.G.Cut} (hx : W.Reg A X) :
    W.sat A (X ⊓ (W.η.arr f).ker) = W.sat A X ⊓ f.ker := by
  have hk_reg : W.Reg A (W.η.arr f).ker :=
    ⟨⟨ha, by rw [← hf.src, ← (arr_on W.η f).src]; exact Arr.ker_le_full _⟩,
     f.ker, hf.src ▸ f.ker_le_full, cutKer W.η f⟩
  have hsk : W.sat A (W.η.arr f).ker = f.ker := (sat_kernel ha (hf.tgt ▸ hb) hf.src).1
  have hsat_k : W.Saturated A f.ker := hsk ▸ (sat_spec hk_reg).1
  have hsat_inf : W.Saturated A (W.sat A X ⊓ f.ker) := by
    refine ⟨inf_le_left.trans (sat_spec hx).1.le, ?_⟩
    rw [W.bundle_iff]
    intro Z hZ hη
    let p := A.proj (W.sat A X ⊓ f.ker)
    have hps : p.src = A := Ob.src_proj ..
    have hpk : p.ker = W.sat A X ⊓ f.ker := Ob.ker_proj (inf_le_left.trans (sat_spec hx).1.le)
    let U := p.comap Z
    have hUA : U ≤ A.full := hps ▸ p.comap_le_full Z
    have hZU : p.map U = Z := (Ob.epi_proj ..).map_comap hZ
    have hUη : W.η.cut U = X ⊓ (W.η.arr f).ker := by
      have h := rho_map W.η p U (hps ▸ hUA)
      have hker_le_U : W.sat A X ⊓ f.ker ≤ U := hpk ▸ ker_le_comap p Z
      rw [hZU, hη, Sheet.Cut.len_bot, zero_add, hpk,
        inf_eq_right.mpr hker_le_U, cut_inf W.η (all A) (sat_spec hx).1.le (hf.src ▸ f.ker_le_full),
        (sat_spec hx).2, cutKer] at h
      exact (eq_of_le_of_len_eq (by
        have hle := C04RTheoryCompat.cut_mono W.η hker_le_U
        rw [cut_inf W.η (all A) (sat_spec hx).1.le (hf.src ▸ f.ker_le_full),
          (sat_spec hx).2, cutKer] at hle
        exact hle) h).symm
    have hU1 : U ≤ W.sat A X :=
      leOfSaturated W (sat_spec hx).1 hUA ((hUη.trans_le inf_le_left).trans_eq (sat_spec hx).2.symm)
    have hU2 : U ≤ f.ker :=
      leOfSaturated W hsat_k hUA ((hUη.trans_le inf_le_right).trans_eq (cutKer W.η f).symm)
    rw [← hZU]
    exact bot_unique ((p.map_mono (le_inf hU1 hU2)).trans (hpk ▸ p.map_ker.le))
  exact sat_eq_of_eq (reg_inf' hx hk_reg) hsat_inf (by
    rw [cut_inf W.η (all A) (sat_spec hx).1.le (hf.src ▸ f.ker_le_full),
      (sat_spec hx).2, cutKer])

private theorem sat_comap_eq [W.Here] {A B : W.C.Ob} {f : W.C.Arr}
    (hf : f.On A B) (ha : W.Bundle A) {Y : W.G.Cut} (hy : W.Reg B Y) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) := by
  have hsat : W.Saturated A (f.comap (W.sat B Y)) := by
    refine ⟨hf.src ▸ f.comap_le_full _, ?_⟩
    rw [W.bundle_iff]
    intro Z hZ hη
    let p := A.proj (f.comap (W.sat B Y))
    have hpk : p.ker = f.comap (W.sat B Y) := Ob.ker_proj (hf.src ▸ f.comap_le_full _)
    let U := p.comap Z
    have hUA : U ≤ A.full := (Ob.src_proj A (f.comap (W.sat B Y))) ▸ p.comap_le_full Z
    have hZU : p.map U = Z := (Ob.epi_proj ..).map_comap hZ
    have hU_le : W.η.cut (f.map U) ≤ Y := by
      have h1 := cut_map W.η f U (all _) (all _) (hf.src ▸ hUA)
      have hr := rho_map W.η p U ((Ob.src_proj A (f.comap (W.sat B Y))) ▸ hUA)
      have hker_le_U : f.comap (W.sat B Y) ≤ U := hpk ▸ ker_le_comap p Z
      rw [hZU, hη, Sheet.Cut.len_bot, zero_add, hpk, inf_eq_right.mpr hker_le_U,
        cut_comap W.η f _ (all _) (all _) (hf.tgt ▸ (sat_spec hy).1.le), (sat_spec hy).2] at hr
      have hηU : W.η.cut U = (W.η.arr f).comap Y :=
        (eq_of_le_of_len_eq (by
          have := C04RTheoryCompat.cut_mono W.η hker_le_U
          rwa [cut_comap W.η f _ (all _) (all _) (hf.tgt ▸ (sat_spec hy).1.le),
            (sat_spec hy).2] at this) hr).symm
      rw [h1, hηU, Arr.map_comap]; exact inf_le_right
    have hfU : f.map U ≤ W.sat B Y :=
      leOfSaturated W (sat_spec hy).1 (hf.tgt ▸ f.map_le_full U) (hU_le.trans_eq (sat_spec hy).2.symm)
    have hU_in : U ≤ f.comap (W.sat B Y) :=
      (Arr.map_le_iff_le_comap (f := f) (U := U) (hf.src ▸ hUA)).mp hfU
    rw [← hZU]
    exact bot_unique ((p.map_mono hU_in).trans (hpk ▸ p.map_ker.le))
  have hη : W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
    rw [cut_comap W.η f _ (all _) (all _) (hf.tgt ▸ (sat_spec hy).1.le), (sat_spec hy).2]
  exact sat_eq_of_eq (reg_comap' ha hf hy) hsat hη

private theorem sum_gap_map_le [W.Here] {ι : Type*} {A : W.C.Ob}
    (s : Finset ι) (f : ι → W.C.Arr) (X Y K : W.C.Cut)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hX : X ≤ A.full) (hK : K ≤ X)
    (he : W.η.cut K = W.η.cut X)
    (hmap : ∀ i ∈ s, (f i).map K ≤ (f i).map Y) :
    ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y)
      ≤ W.charge X - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (chargeLeOfCut W hK hX he.ge)
  | @insert i s hi ih =>
    let X' := X ⊓ (f i).comap ((f i).map Y)
    have hi₁ := Finset.mem_insert_self i s
    have hIX : X ≤ (f i).src.full := (hf i hi₁).symm ▸ hX
    have hK' : K ≤ X' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIX)).mp (hmap i hi₁))
    have h' : X' ≤ X := inf_le_left
    have he' : W.η.cut K = W.η.cut X' :=
      le_antisymm (cut_mono W.η hK') ((cut_mono W.η h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map X = (f j).map X' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : X ⊓ (f i).ker ≤ X' := inf_le_inf_left _ ((f i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) X hX, Arr.map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih X'
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, W.charge.gap_map (f i) hIX]
    change W.charge X - W.charge X' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge X) (W.charge X') (W.charge K)]
    refine add_le_add le_rfl (le_trans ?_ hsum)
    exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [hsame j hj])

private theorem coprime_crt [W.Here] {p q : Nat.Primes} (hne : p ≠ q)
    {hp hq : ℝ} (hpn : 0 ≤ hp) (hqn : 0 ≤ hq)
    {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) (ha : W.Bundle A) :
    U ⊓ ((W.place p).reduce hp A).ker ⊔ U ⊓ ((W.place q).reduce hq A).ker = U := by
  have hc : (W.place p).power hp 1 ⊔ (W.place q).power hq 1 = (1 : W.C.Ob).full :=
    W.coprime (by simp [hne] : (some p : Option Nat.Primes) ≠ some q) hpn hqn
  have hker (r : W.Place) {d : ℝ} (hd : 0 ≤ d) :
      (r.reduce d A).ker = r.power d 1 * A.full := by
    have h1 : (r.reduce d A).ker = r.power d A := redKer r hd ha
    have h2 : r.power d A = (W.incl (r.line (-d)) 1).im * A.full := by
      change (W.incl (r.line (-d)) 1 * A.id).im = _
      exact im_right (W.incl (r.line (-d)) 1) A
    have h3 : r.power d 1 = (W.incl (r.line (-d)) 1).im := by
      change (W.incl (r.line (-d)) 1 * (1 : W.C.Ob).id).im = _
      rw [im_right, Sheet.Rectangle.full_one, mul_one]
    rw [h1, h2, h3]
  have hle_pow (r : W.Place) {d : ℝ} (hd : 0 ≤ d) : r.power d 1 * U ≤ U := by
    have h1 : r.power d 1 ≤ (1 : W.C.Ob).full := by
      change (W.incl (r.line (-d)) 1 * (1 : W.C.Ob).id).im ≤ _
      have ht := (incl_spec (below_tape r hd)).1.tgt
      exact (Arr.im_le_full _).trans_eq (by rw [Tensor.tgt_mul, Ob.tgt_id, ht, mul_one])
    calc r.power d 1 * U ≤ (1 : W.C.Ob).full * U := mul_le_mul_cut h1 le_rfl
      _ = U := by rw [Sheet.Rectangle.full_one, one_mul]
  have hpart (r : W.Place) {d : ℝ} (hd : 0 ≤ d) :
      r.power d 1 * U ≤ U ⊓ (r.reduce d A).ker := by
    rw [hker r hd]
    exact le_inf (hle_pow r hd) (mul_le_mul_cut le_rfl hu)
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  calc U = (1 : W.C.Ob).full * U := by rw [Sheet.Rectangle.full_one, one_mul]
    _ = ((W.place p).power hp 1 ⊔ (W.place q).power hq 1) * U := by rw [hc]
    _ = (W.place p).power hp 1 * U ⊔ (W.place q).power hq 1 * U := Sheet.Rectangle.sup_mul ..
    _ ≤ U ⊓ ((W.place p).reduce hp A).ker ⊔ U ⊓ ((W.place q).reduce hq A).ker :=
        sup_le_sup (hpart (W.place p) hpn) (hpart (W.place q) hqn)

private theorem spec_eq_map_reduce [W.Here] (v : W.Place) {d : ℝ} (hd : 0 ≤ d)
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Reg A X) :
    v.spec d A X = (v.reduce d A).map (W.sat A X) := by
  rw [v.spec_reg hd hx]
  have hmap := Sheet.Rectangle.map_mul (f := v.tapeProj d) (g := A.id)
    (U := (1 : W.C.Ob).full) (V := W.sat A X)
    (by rw [show (v.tapeProj d).src = 1 from Ob.src_proj ..])
    (by rw [Ob.src_id]; exact (sat_spec hx).1.le)
  rw [Ob.map_id, inf_comm (W.sat A X) A.full, inf_eq_right.mpr (sat_spec hx).1.le,
    show (1 : W.C.Ob).full * W.sat A X = W.sat A X by rw [Sheet.Rectangle.full_one, one_mul],
    show (v.tapeProj d).map (1 : W.C.Ob).full = (v.tape d).full from by
      have : (v.tapeProj d).im = (v.tape d).full := Ob.epi_proj ..
      simpa [Arr.im, show (v.tapeProj d).src = 1 from Ob.src_proj ..] using this] at hmap
  exact hmap.symm

private theorem sum_pay_le_cutLoss [W.Here] {A B : W.C.Ob} {f : W.C.Arr}
    (hf : f.On A B) (ha : W.Bundle A) (hb : W.Bundle B)
    {X : W.G.Cut} (hx : W.Reg A X)
    (s : Finset Nat.Primes) (d : Nat.Primes → ℝ) (hd : ∀ p ∈ s, 0 ≤ d p) :
    ∑ p ∈ s, (d p * len ((W.η.arr f).map X) -
      W.charge (((W.place p).redArr (d p) f).map ((W.place p).spec (d p) A X))) ≤
      cutLoss W f X ⊥ := by
  let Y := (W.η.arr f).map X
  have hy : W.Reg B Y := reg_map' hb hf hx
  let I := f.map (W.sat A X)
  have hI_le : I ≤ B.full := hf.tgt ▸ f.map_le_full _
  have hI_η : W.η.cut I = Y := by
    have hs : W.sat A X ≤ f.src.full := hf.src ▸ (sat_spec hx).1.le
    rw [show I = f.map (W.sat A X) from rfl, cut_map W.η f _ (all _) (all _) hs, (sat_spec hx).2]
  have hI_sat : I ≤ W.sat B Y :=
    leOfSaturated W (sat_spec hy).1 hI_le (hI_η.trans (sat_spec hy).2.symm).le
  have hmap_eq (p : Nat.Primes) (hp : p ∈ s) :
      ((W.place p).reduce (d p) B).map I =
        ((W.place p).redArr (d p) f).map ((W.place p).spec (d p) A X) := by
    have hsq : ((W.place p).reduce (d p) B).comp f =
        ((W.place p).redArr (d p) f).comp ((W.place p).reduce (d p) A) := by
      have := redSq (W.place p) (d p) f
      rwa [hf.src, hf.tgt] at this
    rw [show I = f.map (W.sat A X) from rfl, ← Arr.map_comp, hsq, Arr.map_comp,
      ← spec_eq_map_reduce (W.place p) (hd p hp) hx]
  have hcutLoss : cutLoss W f X ⊥ = W.charge (W.sat B Y) - W.charge I := by
    have hs : W.sat A X ≤ f.src.full := hf.src ▸ (sat_spec hx).1.le
    have hq := W.charge.map f hs
    rw [cutLoss, hf.src, hf.tgt, Arr.comap_bot, sup_bot_eq,
      Coh.deg, Coh.deg, Coh.deg, Coh.deg,
      show W.sat B ⊥ = ⊥ from (W.bundle_iff B).mp hb (sat_spec (reg_bot' hb)).1.le (sat_spec (reg_bot' hb)).2,
      W.charge.zero, sub_zero, sat_inf_ker hf ha hb hx]
    linarith [hq]
  rw [hcutLoss]
  have hgap := sum_gap_map_le s (fun p => (W.place p).reduce (d p) B) (W.sat B Y) I I
    (fun p _ => by
      rw [Coh.Place.reduce, Sheet.Tensor.src_mul,
        show ((W.place p).tapeProj (d p)).src = 1 from Ob.src_proj .., one_mul, Ob.src_id])
    (fun p hp q hq hne J hJ => coprime_crt hne (hd p hp) (hd q hq) hJ hb)
    (sat_spec hy).1.le hI_sat (hI_η.trans (sat_spec hy).2.symm)
    (fun p _ => le_rfl)
  have hsum_eq : ∑ p ∈ s, (d p * len ((W.η.arr f).map X) -
      W.charge (((W.place p).redArr (d p) f).map ((W.place p).spec (d p) A X))) =
      ∑ p ∈ s, W.charge.gap (((W.place p).reduce (d p) B).map (W.sat B Y))
        (((W.place p).reduce (d p) B).map I) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsp := (W.extended (some p)).charge_spec (hd p hp) ⟨hb, hy.le⟩
    rw [W.place_weight, one_mul] at hsp
    change d p * len Y - _ = _
    rw [← hsp, spec_eq_map_reduce (W.place p) (hd p hp) hy, ← hmap_eq p hp]
    unfold Sheet.Charge.gap
    rw [inf_of_le_right (((W.place p).reduce (d p) B).map_mono hI_sat)]
  exact hsum_eq.trans_le hgap

/-! ## 2. Crossing existence, thin-cut bound, and `MaxEval` -/

private theorem epi_eval_period [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {p : Nat.Primes} (hp : p ∈ P) (B : Box) :
    (W.η.arr (F.eval B (B.h * logPrime p))).Epi := by
  let u := B.h * logPrime p
  obtain ⟨ι, ins, X, per, i, rfl⟩ := extendB B p
  have h1 : (F.joint X u * ((W.place p).tape 1).id).Iso := swapI (h.period hp per 1 zero_le_one)
  have hsrcB : W.Bundle (F.T u) := h.tape.bundle u
  have htgtB : W.Bundle (F.slots X u).total := by
    let _ := Fintype.ofFinite ι
    rw [W.bundle_iff]
    intro U hU hη
    refine bot_unique fun x hx => (memBot x).mpr ?_
    have hpr (j : ι) : ((F.slots X u).pr j).run x = 0 := by
      have hle : ((F.slots X u).pr j).map U ≤ (F.S (X j) u).full :=
        (((F.slots X u).pr j).map_le_full U).trans
          (congrArg Ob.full ((F.slots X u).pr_on j).tgt).le
      have h0 : W.η.cut (((F.slots X u).pr j).map U) = ⊥ := by
        rw [cut_map W.η ((F.slots X u).pr j) U (all _) (all _)
          (by rw [((F.slots X u).pr_on j).src]; exact hU), hη, Arr.map_bot]
      have hbot := (W.bundle_iff _).mp (h.bundle_S (X j) u) hle h0
      exact (memBot _).mp (hbot ▸ (memMap _ _ _).mpr ⟨x, hx, rfl⟩)
    have e := congrArg (fun a : W.C.Arr => a.run x) (F.slots X u).sum_inc_pr
    change ((F.slots X u).total.sumAll (F.slots X u).total _).run x = W.C.pr (F.slots X u).total x at e
    rw [Ob.sumAll_apply (fun j => ((F.slots X u).inc_on j).comp ((F.slots X u).pr_on j)),
      W.C.pr_self _ (hU hx)] at e
    rw [← e]
    exact Finset.sum_eq_zero fun j _ => by rw [Arr.comp_apply, hpr j, map_zero]
  let v := W.place p
  have hv := W.extended (some p)
  have hvw : v.weight = 1 := W.place_weight (some p)
  have hmap := hv.map_spec zero_le_one ⟨hsrcB, le_rfl⟩ ⟨htgtB, (Arr.im_le_full _).trans_eq (by rw [(arr_on W.η _).tgt, (F.joint_on X u).tgt])⟩ (F.joint_on X u)
    (show (W.η.arr (F.joint X u)).map (W.η.ob (F.T u)).full ≤ _ by
      have hs : (W.η.ob (F.T u)).full = (W.η.arr (F.joint X u)).src.full := by
        rw [(arr_on W.η _).src, (F.joint_on X u).src]
      rw [hs]; exact le_rfl)
  have hsf : v.spec 1 (F.T u) (W.η.ob (F.T u)).full = (v.red 1 (F.T u)).full := by
    rw [v.spec_reg zero_le_one (reg_full' hsrcB)]
    have hsat_f : W.sat (F.T u) (W.η.ob (F.T u)).full = (F.T u).full :=
      le_antisymm (sat_spec (reg_full' hsrcB)).1.le (by
        have hq := (sat_spec (reg_full' hsrcB)).1.bundle
        have h0 : W.η.cut (((F.T u).proj (W.sat (F.T u) (W.η.ob (F.T u)).full)).im) = ⊥ := by
          rw [cutIm]
          have hepi_q : (W.η.arr ((F.T u).proj (W.sat (F.T u) (W.η.ob (F.T u)).full))).Epi :=
            epiGen (Ob.epi_proj (F.T u) _)
          rw [show (W.η.arr ((F.T u).proj (W.sat (F.T u) (W.η.ob (F.T u)).full))).im = _ from hepi_q,
            (arr_on W.η _).tgt, Ob.tgt_proj, ← cut_full W.η (all _)]
          have hr := rankQuot W (F.T u) (sat_spec (reg_full' hsrcB)).1.le
          rw [(sat_spec (reg_full' hsrcB)).2] at hr
          exact cut_eq_bot_of_len (by
            change len (W.η.cut _) = 0; rw [cut_full W.η (all _)]
            change W.r ((F.T u).quot _) = 0
            have hr' : W.r ((F.T u).quot (W.sat (F.T u) (W.η.ob (F.T u)).full)) + W.r (F.T u) = W.r (F.T u) := hr
            linarith)
        have hle_k := (Arr.map_eq_bot_iff (by rw [Ob.src_proj])).mp
          ((W.bundle_iff _).mp hq (Arr.im_le_full _) h0)
        rwa [Ob.src_proj, Ob.ker_proj (sat_spec (reg_full' hsrcB)).1.le] at hle_k)
    rw [hsat_f]; exact (Sheet.Rectangle.full_mul (v.tape 1) (F.T u)).symm
  rw [hsf] at hmap
  have him : (v.redArr 1 (F.joint X u)).im = (v.red 1 (F.slots X u).total).full := by
    have := (swapI h1).2
    change (v.redArr 1 (F.joint X u)).im = (v.redArr 1 (F.joint X u)).tgt.full at this
    rwa [Coh.Place.redArr, Tensor.tgt_mul, Ob.tgt_id, (F.joint_on X u).tgt] at this
  have hsrc_r : (v.redArr 1 (F.joint X u)).src = v.red 1 (F.T u) := by
    rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, (F.joint_on X u).src]; rfl
  have hY_le : (W.η.arr (F.joint X u)).im ≤ (W.η.ob (F.slots X u).total).full :=
    (Arr.im_le_full _).trans_eq (by rw [(arr_on W.η _).tgt, (F.joint_on X u).tgt])
  have hfull_le : (v.red 1 (F.slots X u).total).full ≤
      v.spec 1 (F.slots X u).total (W.η.arr (F.joint X u)).im := by
    rw [← him]
    change (v.redArr 1 (F.joint X u)).map (v.redArr 1 (F.joint X u)).src.full ≤ _
    rw [hsrc_r]; exact hmap
  have hchg := tor_charge_le (torL (tape_r v zero_le_one) (F.slots X u).total) hfull_le
    (hv.spec_le zero_le_one ⟨htgtB, hY_le⟩)
  rw [hv.charge_spec zero_le_one ⟨htgtB, hY_le⟩, hvw, one_mul, one_mul,
    show W.charge (v.red 1 (F.slots X u).total).full = W.r (F.slots X u).total by
      change W.d (v.tape 1 * (F.slots X u).total) = W.r (F.slots X u).total
      rw [Coh.Place.tape, degL (tape_r v zero_le_one) htgtB, tape_d v zero_le_one, hvw, one_mul, one_mul]] at hchg
  have hj_epi : (W.η.arr (F.joint X u)).Epi :=
    eq_of_le_of_len_eq (Arr.im_le_full _)
      (le_antisymm (len_mono (Arr.im_le_full _))
        (by rw [(arr_on W.η _).tgt, (F.joint_on X u).tgt]; exact hchg))
  have hpr : Arr.comp ((F.slots X u).pr i) (F.joint X u) = F.eval (X i) u :=
    project (F.slots X u) _ (fun j => h.toRFLaws.valid.eval (X j) u) i
  rw [← hpr, W.η.arr_comp' _ _ ((F.joint_on X u).tgt.trans ((F.slots X u).pr_on i).src.symm)
    (all _) (all _) (all _)]
  exact (epiGen (Arr.epi_of_right_inv (g := (F.slots X u).inc i)
    (((F.slots X u).pr_inc i).trans (congrArg Ob.id ((F.slots X u).pr_on i).tgt.symm)))).comp
    hj_epi (by rw [(arr_on W.η (F.joint X u)).tgt, (arr_on W.η ((F.slots X u).pr i)).src,
      (F.joint_on X u).tgt, ((F.slots X u).pr_on i).src])

private theorem deg_S_le_of_epi [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {B : Box} {u : ℝ} (he : (W.η.arr (F.eval B u)).Epi)
    {X : W.G.Cut} (hx : W.Reg (F.S B u) X) :
    W.deg (F.S B u) X ≤ W.d (F.S B u) := by
  let f := F.eval B u
  have hf := h.toRFLaws.valid.eval B u
  have hT := h.tape.neutral u
  have hS := h.bundle_S B u
  let Z := W.sat (F.S B u) X
  let q := (F.S B u).proj Z
  have hq_ker : q.ker = Z := Ob.ker_proj (sat_spec hx).1.le
  have hq_epi : q.Epi := Ob.epi_proj ..
  have hcomp_on : (q.comp f).On (F.T u) ((F.S B u).quot Z) :=
    ⟨by rw [Arr.src_comp, hf.src], by rw [Arr.tgt_comp, Ob.tgt_proj]⟩
  have hcomp_epi : (W.η.arr (q.comp f)).Epi := by
    rw [W.η.arr_comp' _ _ (hf.tgt.trans (Ob.src_proj ..).symm) (all _) (all _) (all _)]
    exact (epiGen hq_epi).comp he ((arr_on W.η _).tgt.trans (by rw [(arr_on W.η _).src, hf.tgt, Ob.src_proj]))
  have hker_le := chargeNonpos W hT (hcomp_on.src ▸ (q.comp f).ker_le_full)
  have hmap := chargeKerAdd W.charge (q.comp f)
  rw [hcomp_on.src, show W.charge (F.T u).full = W.d (F.tape.obj u) from rfl, hT.eq] at hmap
  have him_le : W.charge (q.comp f).im ≤ W.d ((F.S B u).quot Z) :=
    chargeLeOfCut W (hcomp_on.tgt ▸ (q.comp f).im_le_full) le_rfl (by
      rw [cutIm, hcomp_epi, (arr_on W.η _).tgt, hcomp_on.tgt, cut_full W.η (all _)])
  have hdq : W.d ((F.S B u).quot Z) = W.d (F.S B u) - W.deg (F.S B u) X := by
    change W.charge.obj ((F.S B u).quot Z) = W.charge (F.S B u).full - W.charge Z
    exact W.charge.obj_quot _ _ (sat_spec hx).1.le
  linarith [hker_le, hmap, him_le, hdq]

private theorem thin_cut [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {w : ℝ} (hw : 0 < w) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ A : Box, A.h < h₀ →
      ∀ Y, W.Reg (F.S A w) Y →
      W.deg (F.S A w) Y ≤ A.nuLo * (w * len Y + C * A.mass * (A.ell + A.allowance)) := by
  obtain ⟨p, hp⟩ := P.exists_mem
  obtain ⟨K, hK⟩ := h.bound
  let K' := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hK' : ∀ (B : Box) (u : ℝ), W.d (F.S B u) ≤ F.ρ * B.vol * (u + K' * B.allowance) := fun B u =>
    (hK B u).trans (mul_le_mul_of_nonneg_left
      (by have := mul_le_mul_of_nonneg_right (le_max_left K 1) B.allowance_nonneg; linarith)
      (mul_nonneg (nonnegR F) B.vol_nonneg))
  have lp := logPrime_pos' p
  have nn := nonnegR F
  let M := max w (logPrime p + K')
  have wM : w ≤ M := le_max_left ..
  have lM : logPrime p + K' ≤ M := le_max_right ..
  refine ⟨w / logPrime p, by positivity, 2 * F.ρ * M, fun A ha Y hy => ?_⟩
  have hu : A.h * logPrime p ≤ w := ((lt_div_iff₀ lp).mp ha).le
  let u := A.h * logPrime p
  let v := W.place p
  have hvw : v.weight = 1 := W.place_weight (some p)
  have s := h.sharp A hp hu
  let H := A.highDepth p (w - u)
  have hH_eq : H = w * A.nuHi := by unfold H Box.highDepth; dsimp [u]; ring
  let X' := (W.η.arr ((F.slot A).rad p u w)).comap Y
  have hX' : W.Reg (F.S A u) X' := reg_comap' (h.bundle_S A u) ((h.toRFLaws.valid.slot A).rad p u w) hy
  have hdeg_step : W.deg (F.S A w) Y - W.deg (F.S A u) X' ≤ w * A.nuHi * len Y := by
    let f := (F.slot A).rad p u w
    have hf := s.on
    have hsat_eq := sat_comap_eq hf s.source hy
    have hfmono : f.Mono := mono_of_eta_mono hf.src s.source s.generic.1
    have hpow_le : W.sat (F.S A w) Y ⊓ v.power H (F.S A w) ≤ f.map (W.sat (F.S A u) X') := by
      intro x hx
      obtain ⟨hxY, hxP⟩ := (memInf _ _ _).mp hx
      obtain ⟨y, hy_mem, rfl⟩ := (memMap _ _ _).mp (s.upper hxP)
      have hy_in : y ∈ f.comap (W.sat (F.S A w) Y) := (memComap _ _ _).mpr ⟨hy_mem, hxY⟩
      exact (memMap _ _ _).mpr ⟨y, hsat_eq ▸ hy_in, rfl⟩
    let qB := v.tapeProj H * (F.S A w).id
    have hqB_ker : qB.ker = v.power H (F.S A w) := redKer v s.hi_nonneg s.target
    have hqB_src : qB.src = F.S A w := by
      rw [Sheet.Tensor.src_mul, show (v.tapeProj H).src = 1 from Ob.src_proj .., one_mul, Ob.src_id]
    have hmap_q := W.charge.map qB (hqB_src ▸ (sat_spec hy).1.le)
    rw [hqB_ker, hqB_src, show qB = v.reduce H (F.S A w) from rfl,
      ← spec_eq_map_reduce v s.hi_nonneg hy,
      (W.extended (some p)).charge_spec s.hi_nonneg ⟨s.target, hy.le⟩, hvw, one_mul] at hmap_q
    have hchg_le : W.charge (W.sat (F.S A w) Y ⊓ v.power H (F.S A w)) ≤ W.charge (W.sat (F.S A u) X') := by
      have hm2 := chargeMapMono W.charge hfmono (hf.src ▸ (sat_spec hX').1.le)
      have hsub_le : W.charge (W.sat (F.S A w) Y ⊓ v.power H (F.S A w)) ≤
          W.charge (f.map (W.sat (F.S A u) X')) := by
        have hη_pow : W.η.cut (W.sat (F.S A w) Y ⊓ v.power H (F.S A w)) = Y := by
          have hrs := rho_map W.η qB (W.sat (F.S A w) Y) (hqB_src ▸ (sat_spec hy).1.le)
          have hr_tgt : W.r (v.red H (F.S A w)) = 0 := torL (tape_r v s.hi_nonneg) (F.S A w)
          have hzero : len (W.η.cut (qB.map (W.sat (F.S A w) Y))) = 0 := by
            have := len_mono (C04RTheoryCompat.cut_mono W.η (qB.map_le_full (W.sat (F.S A w) Y)))
            have htg : qB.tgt = v.red H (F.S A w) := by rw [Sheet.Tensor.tgt_mul, Ob.tgt_id]; rfl
            rw [htg, cut_full W.η (all _)] at this
            change _ ≤ W.r (v.red H (F.S A w)) at this
            linarith [this, hr_tgt, (W.η.cut (qB.map (W.sat (F.S A w) Y))).len_nonneg]
          rw [hzero, zero_add, hqB_ker, (sat_spec hy).2] at hrs
          exact eq_of_le_of_len_eq (by
            have := C04RTheoryCompat.cut_mono W.η (inf_le_left (a := W.sat (F.S A w) Y) (b := v.power H (F.S A w)))
            rwa [(sat_spec hy).2] at this) hrs
        have hη_fm : W.η.cut (f.map (W.sat (F.S A u) X')) = Y := by
          rw [cut_map W.η f _ (all _) (all _) (hf.src ▸ (sat_spec hX').1.le), (sat_spec hX').2,
            s.generic.2.map_comap (by rw [(arr_on W.η f).tgt, hf.tgt]; exact hy.le)]
        exact chargeLeOfCut W hpow_le (hf.tgt ▸ f.map_le_full _) (hη_fm.trans hη_pow.symm).le
      rw [hf.src] at hm2
      exact hsub_le.trans_eq hm2
    change W.charge (W.sat (F.S A w) Y) - W.charge (W.sat (F.S A u) X') ≤ _
    change H * len Y + _ = _ at hmap_q
    rw [hH_eq] at hmap_q hchg_le
    linarith [hmap_q, hchg_le]
  have hdeg_u := deg_S_le_of_epi h (epi_eval_period h hp A) hX'
  have hdeg_bd := hK' A u
  have hnuHi : A.nuHi ≤ A.nuLo * (1 + 2 * A.ell) := by
    rw [Band.nuHi, Band.nuLo, show A.hi = A.lo + A.ell by simp [Band.ell], Real.exp_add]
    have h1 : Real.exp A.ell ≤ 1 + 2 * A.ell := by
      have := Real.exp_le_two_add_div_two_sub (x := A.ell) (by linarith [A.ell_pos]) (by linarith [A.ell_le])
      have h2 : (2 + A.ell) / (2 - A.ell) ≤ 1 + 2 * A.ell := by
        rw [div_le_iff₀ (by linarith [A.ell_le])]; nlinarith [A.ell_pos, A.ell_le]
      exact this.trans h2
    exact mul_le_mul_of_nonneg_left h1 A.nuLo_pos.le
  have hvol : A.vol ≤ 2 * A.nuLo * A.mass := by
    unfold Box.vol Box.mass Band.dNu
    have : A.nuHi - A.nuLo ≤ 2 * A.nuLo * A.ell := by linarith [hnuHi]
    nlinarith [A.h_nonneg]
  have hy_len : len Y ≤ F.ρ * A.mass := by
    rw [← h.rank_S A w]; exact len_mono hy.le
  have yn := Y.len_nonneg
  have an := A.allowance_nonneg
  have he : u + K' * A.allowance ≤ A.allowance * M := by
    have := A.h_le_allowance
    calc A.h * logPrime p + K' * A.allowance
        ≤ A.allowance * logPrime p + K' * A.allowance := by gcongr
      _ = A.allowance * (logPrime p + K') := by ring
      _ ≤ A.allowance * M := by gcongr
  calc W.deg (F.S A w) Y
      ≤ W.d (F.S A u) + w * A.nuHi * len Y := by linarith [hdeg_step, hdeg_u]
    _ ≤ F.ρ * (2 * A.nuLo * A.mass) * (A.allowance * M) + w * (A.nuLo * (1 + 2 * A.ell)) * len Y := by
        apply add_le_add
        · exact hdeg_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hvol nn) he
            (add_nonneg (mul_nonneg A.h_nonneg lp.le) (mul_nonneg hK'pos.le an))
            (mul_nonneg nn (mul_nonneg (mul_nonneg (by norm_num) A.nuLo_pos.le) A.mass_nonneg)))
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnuHi hw.le) yn
    _ = A.nuLo * (w * len Y + 2 * A.ell * w * len Y + 2 * F.ρ * A.mass * A.allowance * M) := by ring
    _ ≤ A.nuLo * (w * len Y + 2 * A.ell * M * (F.ρ * A.mass) + 2 * F.ρ * A.mass * A.allowance * M) := by
        refine mul_le_mul_of_nonneg_left ?_ A.nuLo_pos.le
        have h1 : 2 * A.ell * w * len Y ≤ 2 * A.ell * M * (F.ρ * A.mass) := by
          have := mul_le_mul wM hy_len yn (hw.le.trans wM)
          nlinarith [A.ell_pos]
        linarith
    _ = A.nuLo * (w * len Y + 2 * F.ρ * M * A.mass * (A.ell + A.allowance)) := by ring

private theorem exists_cross_ker [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) {B A : Box}
    (hc : Box.Cross p d B A) {w : ℝ}
    (hw_ev : ∀ᶠ u in atTop, ((W.place p).redArr d (F.eval B u)).ker ≤
      ((W.place p).redArr d (F.eval A u)).ker) :
    ∃ m : W.C.Arr,
      m.On ((W.place p).red d (F.S B w)) ((W.place p).red d (F.S A w)) ∧
      Arr.comp m ((W.place p).redArr d (F.eval B w)) = (W.place p).redArr d (F.eval A w) := by
  let v := W.place p
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have hB_epi_ev : ∀ᶠ u in atTop, (v.redArr d (F.eval B u)).Epi := by
    let u0 := B.h * logPrime p
    obtain ⟨ι, ins, X, per, i, hi_eq⟩ := extendB B p
    filter_upwards [eventually_ge_atTop u0] with u hu
    let T := v.tape d
    have h0 : (F.joint X u0 * T.id).Epi := swapE (h.period hp per d hd).2
    have hpr : Arr.comp ((F.slots X u0).pr i) (F.joint X u0) = F.eval B u0 := by
      have hp' := project (F.slots X u0) (F.T u0) (fun j => h.toRFLaws.valid.eval (X j) u0) i
      exact hp'.trans (congrArg (fun A => F.eval A u0) hi_eq)
    have hpe : ((F.slots X u0).pr i).Epi := Arr.epi_of_right_inv (g := (F.slots X u0).inc i)
      (((F.slots X u0).pr_inc i).trans (congrArg Ob.id ((F.slots X u0).pr_on i).tgt.symm))
    have he0 : (F.eval B u0 * T.id).Epi := by
      have := (RightExact.epi T hpe).comp h0
        ((onR (F.joint_on X u0) T).tgt.trans (onR ((F.slots X u0).pr_on i) T).src.symm)
      rwa [← rcomp ((F.joint_on X u0).tgt.trans ((F.slots X u0).pr_on i).src.symm), hpr] at this
    have hru := (swapE (h.other B hp hq hne.symm hu d hd).2).comp he0
      ((onR (h.toRFLaws.valid.eval B u0) T).tgt.trans
        (onR ((h.toRFLaws.valid.slot B).rad q u0 u) T).src.symm)
    rw [← rcomp ((h.toRFLaws.valid.eval B u0).tgt.trans
        ((h.toRFLaws.valid.slot B).rad q u0 u).src.symm),
      ← (h.eval_hom B).rad q u0 u,
      rcomp ((h.toRFLaws.valid.tape.rad q u0 u).tgt.trans
        (h.toRFLaws.valid.eval B u).src.symm)] at hru
    exact swapE hru.of_comp
  obtain ⟨u, hu_ge, hku, heB⟩ := ((eventually_ge_atTop w).and (hw_ev.and hB_epi_ev)).exists
  let eBu := v.redArr d (F.eval B u)
  let eAu := v.redArr d (F.eval A u)
  let m0 := eAu.outOf eBu
  have hm0_comp : Arr.comp m0 eBu = eAu :=
    outOf_comp heB (by
      dsimp [eBu, eAu]
      rw [Coh.Place.redArr, Coh.Place.redArr, Tensor.src_mul, Tensor.src_mul,
        (h.toRFLaws.valid.eval B u).src, (h.toRFLaws.valid.eval A u).src]) hku
  have hsqB : (v.redArr d ((F.slot B).rad q w u)).Iso := h.other B hp hq hne.symm hu_ge d hd
  have hsqA : (v.redArr d ((F.slot A).rad q w u)).Iso := h.other A hp hq hne.symm hu_ge d hd
  let m := Arr.comp (v.redArr d ((F.slot A).rad q w u)).inv
    (Arr.comp m0 (v.redArr d ((F.slot B).rad q w u)))
  have hon_red (J : Box) (u' : ℝ) : (v.redArr d (F.eval J u')).On (v.red d (F.T u')) (v.red d (F.S J u')) :=
    ⟨by rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, (h.toRFLaws.valid.eval J u').src]; rfl,
     by rw [Coh.Place.redArr, Tensor.tgt_mul, Ob.tgt_id, (h.toRFLaws.valid.eval J u').tgt]; rfl⟩
  have hrad_red (J : Box) :
      (v.redArr d ((F.slot J).rad q w u)).On (v.red d (F.S J w)) (v.red d (F.S J u)) :=
    ⟨by rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, ((h.toRFLaws.valid.slot J).rad q w u).src]; rfl,
     by rw [Coh.Place.redArr, Tensor.tgt_mul, Ob.tgt_id, ((h.toRFLaws.valid.slot J).rad q w u).tgt]; rfl⟩
  have hred_comp {a b : W.C.Arr} (hab : a.tgt = b.src) :
      v.redArr d (Arr.comp b a) = Arr.comp (v.redArr d b) (v.redArr d a) := by
    unfold Coh.Place.redArr
    rw [← Tensor.comp_mul_comp (show (v.tape d).id.tgt = (v.tape d).id.src from rfl) hab,
      Arr.id_comp (Ob.tgt_id _)]
  refine ⟨m, ?_, ?_⟩
  · refine ⟨by rw [Arr.src_comp, Arr.src_comp, (hrad_red B).src],
            by rw [Arr.tgt_comp, Arr.tgt_inv, (hrad_red A).src]⟩
  · have hm0_src : m0.src = v.red d (F.S B u) := by
      rw [Arr.src_outOf, (hon_red B u).tgt]
    have h1 : Arr.comp (v.redArr d ((F.slot B).rad q w u)) (v.redArr d (F.eval B w)) =
        Arr.comp eBu (v.redArr d (F.tape.rad q w u)) := by
      rw [← hred_comp ((h.toRFLaws.valid.eval B w).tgt.trans ((h.toRFLaws.valid.slot B).rad q w u).src.symm),
        ← hred_comp ((h.toRFLaws.valid.tape.rad q w u).tgt.trans (h.toRFLaws.valid.eval B u).src.symm),
        (h.eval_hom B).rad q w u]
    have h2 : Arr.comp (v.redArr d ((F.slot A).rad q w u)) (v.redArr d (F.eval A w)) =
        Arr.comp eAu (v.redArr d (F.tape.rad q w u)) := by
      rw [← hred_comp ((h.toRFLaws.valid.eval A w).tgt.trans ((h.toRFLaws.valid.slot A).rad q w u).src.symm),
        ← hred_comp ((h.toRFLaws.valid.tape.rad q w u).tgt.trans (h.toRFLaws.valid.eval A u).src.symm),
        (h.eval_hom A).rad q w u]
    apply hsqA.1.cancel
      (by rw [Arr.tgt_comp, Arr.tgt_comp, Arr.tgt_inv, (hrad_red A).src])
      (by rw [(hon_red A w).tgt, (hrad_red A).src])
    rw [← Arr.comp_assoc, show Arr.comp (v.redArr d ((F.slot A).rad q w u)) m =
        Arr.comp m0 (v.redArr d ((F.slot B).rad q w u)) from by
          dsimp [m]
          rw [← Arr.comp_assoc, iso_comp_inv hsqA, (hrad_red A).tgt,
            Arr.id_comp (by rw [Arr.tgt_comp, Arr.tgt_outOf, (hon_red A u).tgt])],
      Arr.comp_assoc, h1, ← Arr.comp_assoc, hm0_comp, ← h2]

private theorem crossing_of_cross [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) {B A : Box}
    (hc : Box.Cross p d B A) :
    ∀ᶠ w in atTop, ((W.place p).redArr d (F.eval B w)).ker ≤
      ((W.place p).redArr d (F.eval A w)).ker := by
  rcases hc.factor with hle | ⟨C, hCB, hal⟩
  · refine Eventually.of_forall fun w => ?_
    have hcomp := congrArg ((W.place p).redArr d) (h.res_eval hle w)
    have hred_c : (W.place p).redArr d (Arr.comp (F.res B A w) (F.eval B w)) =
        Arr.comp ((W.place p).redArr d (F.res B A w)) ((W.place p).redArr d (F.eval B w)) := by
      unfold Coh.Place.redArr
      rw [← Tensor.comp_mul_comp (show ((W.place p).tape d).id.tgt = _ from rfl)
        ((h.toRFLaws.valid.eval B w).tgt.trans (h.toRFLaws.valid.res B A w).src.symm),
        Arr.id_comp (Ob.tgt_id _)]
    rw [hred_c] at hcomp
    rw [← hcomp]; exact Arr.ker_le_ker_comp ..
  · filter_upwards [h.crossing hp hd hal] with w hw
    have hcomp := congrArg ((W.place p).redArr d) (h.res_eval hCB w)
    have hred_c : (W.place p).redArr d (Arr.comp (F.res B C w) (F.eval B w)) =
        Arr.comp ((W.place p).redArr d (F.res B C w)) ((W.place p).redArr d (F.eval B w)) := by
      unfold Coh.Place.redArr
      rw [← Tensor.comp_mul_comp (show ((W.place p).tape d).id.tgt = _ from rfl)
        ((h.toRFLaws.valid.eval B w).tgt.trans (h.toRFLaws.valid.res B C w).src.symm),
        Arr.id_comp (Ob.tgt_id _)]
    rw [hred_c] at hcomp
    exact (hcomp ▸ Arr.ker_le_ker_comp ..).trans hw

private theorem bunStack [W.Here] {ι : Type} [Finite ι] (s : W.C.Stack ι)
    (hb : ∀ i, W.Bundle (s.part i)) : W.Bundle s.total := by
  let _ := Fintype.ofFinite ι
  rw [W.bundle_iff]
  intro U hU hη
  refine bot_unique fun x hx => (memBot x).mpr ?_
  have hpr (i : ι) : (s.pr i).run x = 0 := by
    have hle : (s.pr i).map U ≤ (s.part i).full :=
      ((s.pr i).map_le_full U).trans (congrArg Ob.full (s.pr_on i).tgt).le
    have h0 : W.η.cut ((s.pr i).map U) = ⊥ := by
      rw [cut_map W.η (s.pr i) U (all _) (all _) (by rw [(s.pr_on i).src]; exact hU), hη, Arr.map_bot]
    exact (memBot _).mp ((W.bundle_iff _).mp (hb i) hle h0 ▸ (memMap _ _ _).mpr ⟨x, hx, rfl⟩)
  have e := congrArg (fun a : W.C.Arr => a.run x) s.sum_inc_pr
  change (s.total.sumAll s.total _).run x = W.C.pr s.total x at e
  rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i)), W.C.pr_self s.total (hU hx)] at e
  rw [← e]
  exact Finset.sum_eq_zero fun i _ => by rw [Arr.comp_apply, hpr i, map_zero]

private theorem mono_of_red_iso [W.Here] {p : Nat.Primes} {A B : W.C.Ob} {f : W.C.Arr}
    (hf : f.On A B) (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : ((W.place p).redArr 1 f).Iso) : (W.η.arr f).Mono := by
  let v := W.place p
  have hv := W.extended (some p)
  have hX : W.Host A (W.η.arr f).ker :=
    ⟨ha, (Arr.ker_le_full _).trans_eq (by rw [(arr_on W.η f).src, hf.src])⟩
  have hker_eq := hv.map_spec zero_le_one hX ⟨hb, bot_le⟩ hf
    (show (W.η.arr f).map (W.η.arr f).ker ≤ ⊥ by rw [Arr.map_ker])
  have hsb : v.spec 1 B ⊥ = ⊥ := by
    rw [v.spec_reg zero_le_one (reg_bot' hb),
      (W.bundle_iff B).mp hb (sat_spec (reg_bot' hb)).1.le (sat_spec (reg_bot' hb)).2,
      Sheet.Rectangle.mul_bot]
  rw [hsb, le_bot_iff] at hker_eq
  have hle_sp : v.spec 1 A (W.η.arr f).ker ≤ (v.redArr 1 f).src.full := by
    rw [Coh.Place.redArr, Tensor.src_mul, hf.src]; exact hv.spec_le zero_le_one hX
  have hsp0 : v.spec 1 A (W.η.arr f).ker = ⊥ :=
    bot_unique (((Arr.map_eq_bot_iff hle_sp).mp hker_eq).trans hi.1.le)
  have hchg := hv.charge_spec zero_le_one hX
  rw [hsp0, W.charge.zero, W.place_weight, one_mul, one_mul] at hchg
  exact cut_eq_bot_of_len hchg.symm

private theorem span_val_of_weakRF [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    (w : ℝ) {κ : Type} [Fintype κ] (C : κ → Box) :
    (OrderDual.ofDual (Finset.univ.sup fun i : κ =>
      (OrderDual.toDual (⟨F.evalKer (C i) w,
        (reg_ker' (h.tape.bundle w) (h.toRFLaws.valid.eval (C i) w).src).le⟩ :
        Set.Iic (W.η.ob (F.T w)).full)))).val = (W.η.arr (F.joint C w)).ker := by
  let pkt (A : Box) : OrderDual (Set.Iic (W.η.ob (F.T w)).full) :=
    OrderDual.toDual ⟨F.evalKer A w, (reg_ker' (h.tape.bundle w) (h.toRFLaws.valid.eval A w).src).le⟩
  let y := Finset.univ.sup fun i => pkt (C i)
  have hiff (U : W.G.Cut) :
      U ≤ (W.η.arr (F.joint C w)).ker ↔
        U ≤ (W.η.ob (F.T w)).full ∧ ∀ i, U ≤ F.evalKer (C i) w := by
    constructor
    · intro hU
      refine ⟨hU.trans ((Arr.ker_le_full _).trans
        (by rw [(arr_on W.η _).src, (F.joint_on C w).src])), fun i => ?_⟩
      have hpr : Arr.comp ((F.slots C w).pr i) (F.joint C w) = F.eval (C i) w :=
        project (F.slots C w) _ (fun j => h.toRFLaws.valid.eval (C j) w) i
      unfold Table.evalKer
      rw [← hpr, W.η.arr_comp' _ _ ((F.joint_on C w).tgt.trans ((F.slots C w).pr_on i).src.symm)
        (all _) (all _) (all _)]
      exact hU.trans (Arr.ker_le_ker_comp ..)
    · rintro ⟨hU, hall⟩ x hx
      have hxf : x ∈ (W.η.arr (F.joint C w)).src.full := by
        have := hU hx; rwa [(arr_on W.η _).src, (F.joint_on C w).src]
      refine (memKer _ _).mpr ⟨hxf, ?_⟩
      let st := stackMap W.η (F.slots C w)
      have hev_on (j : κ) : (W.η.arr (F.eval (C j) w)).On (W.η.ob (F.T w)) (st.part j) :=
        ⟨(arr_on W.η _).src.trans (congrArg W.η.ob (h.toRFLaws.valid.eval (C j) w).src),
         (arr_on W.η _).tgt.trans (congrArg W.η.ob (h.toRFLaws.valid.eval (C j) w).tgt)⟩
      have heq_j : W.η.arr (F.joint C w) =
          st.lift (W.η.ob (F.T w)) (fun i => W.η.arr (F.eval (C i) w)) := by
        apply stack_pr_ext st
          ⟨(arr_on W.η _).src.trans (congrArg W.η.ob (F.joint_on C w).src),
           (arr_on W.η _).tgt.trans (congrArg W.η.ob (F.joint_on C w).tgt)⟩
          (stack_lift_on st _ _)
        intro i
        have hpr : Arr.comp ((F.slots C w).pr i) (F.joint C w) = F.eval (C i) w :=
          project (F.slots C w) _ (fun j => h.toRFLaws.valid.eval (C j) w) i
        change Arr.comp (W.η.arr ((F.slots C w).pr i)) (W.η.arr (F.joint C w)) = _
        rw [← W.η.arr_comp' _ _ ((F.joint_on C w).tgt.trans ((F.slots C w).pr_on i).src.symm)
            (all _) (all _) (all _), hpr, project st _ hev_on i]
      rw [heq_j]
      change (st.lift (W.η.ob (F.T w)) _).run x = 0
      unfold Sheet.Stack.lift
      rw [Ob.sumAll_apply (fun i => (st.inc_on i).comp (hev_on i))]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Arr.comp_apply, ((memKer _ _).mp (hall i hx)).2, map_zero]
  refine le_antisymm ?_ ?_
  · exact (hiff _).mpr ⟨(OrderDual.ofDual y).property, fun i =>
      show pkt (C i) ≤ y from Finset.le_sup (f := fun j => pkt (C j)) (Finset.mem_univ i)⟩
  · have hsub := (hiff _).mp le_rfl
    exact show y ≤ OrderDual.toDual ⟨_, hsub.1⟩ from Finset.sup_le fun i _ => hsub.2 i

private theorem paid_window_step [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {w : ℝ} (hw : 0 < w) {ι' : Type} [Fintype ι'] (C : ι' → Box) :
    let Y := (W.η.arr (F.joint C w)).ker
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ K₀ K₁ : ℝ, ∀ A : Box, A.h < h₀ →
      ∀ (s : Finset Nat.Primes) (H : Nat.Primes → ℝ),
        (∀ p ∈ s, ∃ i, Match (pPlaces P) p A () (C i) () ∧ H p = (C i).h) →
        len ((W.η.arr (F.eval A w)).map Y) * A.nuLo *
            ∑ p ∈ s, (H p - A.h) * (pPlaces P).price p ≤
          K₁ + A.nuLo * (w * len ((W.η.arr (F.eval A w)).map Y) +
            K₀ * A.mass * (A.ell + A.allowance)) := by
  classical
  intro Y
  have hy : W.Reg (F.T w) Y := reg_ker' (h.tape.bundle w) (F.joint_on C w).src
  obtain ⟨h₀, hh₀, K₀, hthin⟩ := thin_cut h hw
  refine ⟨h₀, hh₀, K₀, -W.deg (F.T w) Y, fun A hA s H hm => ?_⟩
  let d (p : Nat.Primes) : ℝ := A.nuLo * pWeight p * (H p - A.h)
  have hd_nn (p : Nat.Primes) (hp : p ∈ s) : 0 ≤ d p := by
    obtain ⟨i, hmi, hHi⟩ := hm p hp
    exact mul_nonneg (mul_nonneg A.nuLo_pos.le (pWeight_pos p).le)
      (sub_nonneg.mpr (hHi ▸ hmi.2.1.le))
  let sG := s.filter (fun p => p ∈ P)
  have hsum_le : ∑ p ∈ sG, d p * len ((W.η.arr (F.eval A w)).map Y) ≤
      cutLoss W (F.eval A w) Y ⊥ := by
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (sum_pay_le_cutLoss (h.toRFLaws.valid.eval A w) (h.tape.bundle w) (h.bundle_S A w) hy sG d
        (fun p hp => hd_nn p (Finset.mem_filter.mp hp).1))
    have hgood : p ∈ P := (Finset.mem_filter.mp hp).2
    have hps : p ∈ s := (Finset.mem_filter.mp hp).1
    obtain ⟨i, hmi, hHi⟩ := hm p hps
    have hc : Box.Cross p (d p) (C i) A := by
      refine ⟨-1, ?_, fun _ => ?_⟩
      · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        exact ⟨hmi.1, hmi.2.1.le⟩
      · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        have hv_le : (A.band.translate (-logPrime p)).nuLo ≤ A.nuLo :=
          Real.exp_le_exp.mpr (by simp [(logPrime_pos' p).le])
        dsimp only [d]
        rw [min_eq_right hv_le, hHi, pWeight, Band.nuLo_translate, Real.exp_neg, logPrime,
          Real.exp_log (by exact_mod_cast p.property.pos)]
        ring_nf; exact le_rfl
    obtain ⟨mp, _, hmp_ev⟩ := exists_cross_ker h hgood (hd_nn p hps) hc
      (crossing_of_cross h hgood (hd_nn p hps) hc)
    have hker_i : Y ≤ (W.η.arr (F.eval (C i) w)).ker := by
      have hpr : Arr.comp ((F.slots C w).pr i) (F.joint C w) = F.eval (C i) w :=
        project (F.slots C w) _ (fun j => h.toRFLaws.valid.eval (C j) w) i
      dsimp only [Y]
      rw [← hpr, W.η.arr_comp' _ _ ((F.joint_on C w).tgt.trans ((F.slots C w).pr_on i).src.symm)
        (all _) (all _) (all _)]
      exact Arr.ker_le_ker_comp ..
    have hzero_map : (W.η.arr (F.eval (C i) w)).map Y = ⊥ :=
      (Arr.map_eq_bot_iff (hy.le.trans (by
        rw [(arr_on W.η _).src, (h.toRFLaws.valid.eval (C i) w).src]))).mpr hker_i
    have hvan_C := (W.extended (some p)).map_spec (hd_nn p hps) hy.toHost ⟨h.bundle_S (C i) w, bot_le⟩
      (h.toRFLaws.valid.eval (C i) w) hzero_map.le
    have hsbC : (W.place p).spec (d p) (F.S (C i) w) ⊥ = ⊥ := by
      rw [(W.place p).spec_reg (hd_nn p hps) (reg_bot' (h.bundle_S (C i) w)),
        (W.bundle_iff _).mp (h.bundle_S (C i) w) (sat_spec (reg_bot' (h.bundle_S (C i) w))).1.le
          (sat_spec (reg_bot' (h.bundle_S (C i) w))).2, Sheet.Rectangle.mul_bot]
    rw [hsbC, le_bot_iff] at hvan_C
    have hvan_A : ((W.place p).redArr (d p) (F.eval A w)).map ((W.place p).spec (d p) (F.T w) Y) = ⊥ := by
      rw [← hmp_ev, Arr.map_comp, hvan_C, Arr.map_bot]
    rw [hvan_A, W.charge.zero, sub_zero]
  have hcl : cutLoss W (F.eval A w) Y ⊥ ≤
      -W.deg (F.T w) Y + W.deg (F.S A w) ((W.η.arr (F.eval A w)).map Y) := by
    rw [cutLoss, (h.toRFLaws.valid.eval A w).src, (h.toRFLaws.valid.eval A w).tgt,
      Arr.comap_bot, sup_bot_eq]
    simp only [Coh.deg]
    rw [show W.sat (F.S A w) ⊥ = ⊥ from
        (W.bundle_iff _).mp (h.bundle_S A w) (sat_spec (reg_bot' (h.bundle_S A w))).1.le
          (sat_spec (reg_bot' (h.bundle_S A w))).2,
      W.charge.zero, sub_zero]
    have hk : W.deg (F.T w) (Y ⊓ F.evalKer A w) ≤ 0 :=
      chargeNonpos W (h.tape.neutral w)
        (sat_spec (reg_inf' hy (reg_ker' (h.tape.bundle w) (h.toRFLaws.valid.eval A w).src))).1.le
    change W.deg (F.T w) (Y ⊓ F.evalKer A w) + _ - _ ≤ _
    linarith
  have hthin_A := hthin A hA _ (reg_map' (h.bundle_S A w) (h.toRFLaws.valid.eval A w) hy)
  calc len ((W.η.arr (F.eval A w)).map Y) * A.nuLo * ∑ p ∈ s, (H p - A.h) * (pPlaces P).price p
      = ∑ p ∈ s, (A.nuLo * (pPlaces P).price p * (H p - A.h)) * len ((W.η.arr (F.eval A w)).map Y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p ∈ sG, d p * len ((W.η.arr (F.eval A w)).map Y) := by
        rw [show sG = s.filter (fun p => p ∈ P) from rfl, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hgood : p ∈ P <;> simp [pPlaces, hgood, d]
    _ ≤ -W.deg (F.T w) Y + A.nuLo * (w * len ((W.η.arr (F.eval A w)).map Y) +
          K₀ * A.mass * (A.ell + A.allowance)) := by
        linarith [hsum_le, hcl, hthin_A]

private theorem paid_period_step [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    {w : ℝ} (hw : 0 < w) (r : ℝ) :
    ∃ Q : ℝ, r ≤ Q ∧ ∀ (x : ℝ) {κ : Type} [Fintype κ] (f : κ → Band),
      Band.Partition x (x + Q) f →
      F.ρ * (Fintype.card Unit * w) ≤
        len (W.η.arr (F.joint (fun i : κ => (f i).box (w / Q)) w)) := by
  have hbad : {q : Nat.Primes | q ∉ P}.Finite := P.eventually_mem
  let M := max ⌈Real.exp r⌉₊ (1 + hbad.toFinset.sup Subtype.val)
  obtain ⟨pn, hgeM, hprime⟩ := Nat.exists_infinite_primes M
  let p : Nat.Primes := ⟨pn, hprime⟩
  have hp : p ∈ P := by
    by_contra hn
    have hle : p.val ≤ hbad.toFinset.sup Subtype.val :=
      Finset.le_sup (f := Subtype.val) (hbad.mem_toFinset.mpr hn)
    have h1 : 1 + hbad.toFinset.sup Subtype.val ≤ p.val := (le_max_right ..).trans hgeM
    omega
  have hge : r ≤ logPrime p := by
    unfold logPrime
    rw [Real.le_log_iff_exp_le (by exact_mod_cast p.property.pos)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left ..).trans hgeM)
  refine ⟨logPrime p, hge, fun x κ _ f part => ?_⟩
  let C (i : κ) := (f i).box (w / logPrime p)
  have hp_pos := logPrime_pos' p
  have hper : Box.Period p (w / logPrime p) C :=
    ⟨⟨x, part⟩, fun _ => max_eq_left (div_nonneg hw.le hp_pos.le)⟩
  have htmp := h.period hp hper 1 zero_le_one
  rw [div_mul_cancel₀ _ hp_pos.ne'] at htmp
  have hmono : (W.η.arr (F.joint C w)).Mono :=
    mono_of_red_iso (F.joint_on C w) (h.tape.bundle w)
      (bunStack (F.slots C w) fun j => h.bundle_S (C j) w) htmp
  have hlen := (W.η.arr (F.joint C w)).len_add_ker
  rw [show (W.η.arr (F.joint C w)).ker = ⊥ from hmono, Sheet.Cut.len_bot, add_zero,
    (arr_on W.η _).src, (F.joint_on C w).src] at hlen
  change F.ρ * (Fintype.card Unit * w) ≤ len (W.η.arr (F.joint C w))
  rw [hlen]
  change F.ρ * (Fintype.card Unit * w) ≤ W.r (F.T w)
  rw [h.tape.rank w, Conjectures.Bsd.SeedC03.Sheet.Table.tape_mult, max_eq_left hw.le,
    Fintype.card_unit, Nat.cast_one, one_mul]

private lemma sup_prod_unit {α κ : Type*} [Fintype κ] [SemilatticeSup α] [OrderBot α]
    (g : κ → α) :
    (Finset.univ.sup fun q : κ × Unit => g q.1) = Finset.univ.sup g :=
  le_antisymm
    (Finset.sup_le fun q _ => Finset.le_sup (f := g) (Finset.mem_univ q.1))
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun q : κ × Unit => g q.1) (Finset.mem_univ (i, ())))

private theorem joint_len_of_weakRF [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
    (w : ℝ) {ι : Type} [Fintype ι] {B : ι → Box}
    (disj : Pairwise fun i j => (B i).band.Disj (B j).band) :
    len (W.η.arr (F.joint B w)) = F.ρ * min (max w 0) (∑ i, (B i).mass) := by
  rcases le_or_gt w 0 with hw | hw
  · have hi := (W.η.arr (F.joint B w)).len_le_src
    rw [(arr_on W.η (F.joint B w)).src, (F.joint_on B w).src] at hi
    change len (W.η.arr (F.joint B w)) ≤ W.r (F.T w) at hi
    rw [h.tape.rank w, max_eq_right hw, mul_zero] at hi
    rw [max_eq_right hw, min_eq_left (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _), mul_zero]
    exact le_antisymm hi (Cut.len_nonneg _)
  · rw [max_eq_left hw.le]
    let L := OrderDual (Set.Iic (W.η.ob (F.T w)).full)
    let val (x : L) : W.G.Cut := (OrderDual.ofDual x).val
    let size (x : L) : ℝ := W.r (F.T w) - len (val x)
    let pkt (A : Box) (_ : Unit) : L :=
      OrderDual.toDual ⟨F.evalKer A w, (reg_ker' (h.tape.bundle w) (h.toRFLaws.valid.eval A w).src).le⟩
    have hgain (x y : L) : size (x ⊔ y) - size y = gap (val y) (val x) := by
      change (W.r (F.T w) - len (val x ⊓ val y)) - (W.r (F.T w) - len (val y)) =
        len (val y) - len (val y ⊓ val x)
      rw [inf_comm]; ring
    have hspan_val {κ : Type} [Fintype κ] (C : κ → Box) :
        val (Finset.univ.sup fun i => pkt (C i) ()) = (W.η.arr (F.joint C w)).ker :=
      span_val_of_weakRF h w C
    have hspan_size {κ : Type} [Fintype κ] (C : κ → Box) :
        size (Finset.univ.sup fun i => pkt (C i) ()) = len (W.η.arr (F.joint C w)) := by
      dsimp only [size]; rw [hspan_val C]
      have hlen_j := (W.η.arr (F.joint C w)).len_add_ker
      rw [(arr_on W.η _).src, (F.joint_on C w).src] at hlen_j
      change len (W.η.arr (F.joint C w)) + len (W.η.arr (F.joint C w)).ker =
        len (W.η.ob (F.T w)).full at hlen_j
      change len (W.η.ob (F.T w)).full - len (W.η.arr (F.joint C w)).ker = _
      linarith
    have hpaid : Paid (pPlaces P) F.ρ w size pkt := by
      refine ⟨nonnegR F, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [size]; change W.r (F.T w) - len (W.η.ob (F.T w)).full = 0; exact sub_self _
      · intro x y hxy; dsimp only [size]; exact sub_le_sub_left (len_mono hxy) _
      · intro x y z hxy
        rw [hgain z y, hgain z x]
        have h1 := len_sup_add_len_inf' (val y) (val z)
        have h2 := len_sup_add_len_inf' (val x) (val z)
        have hsup : len (val y ⊔ val z) ≤ len (val x ⊔ val z) := len_mono (sup_le_sup hxy le_rfl)
        unfold gap; linarith
      · intro x; dsimp only [size]
        rw [h.tape.rank w, Conjectures.Bsd.SeedC03.Sheet.Table.tape_mult, max_eq_left hw.le,
          Fintype.card_unit, Nat.cast_one, one_mul]
        linarith [(val x).len_nonneg]
      · intro A _
        let f := W.η.arr (F.eval A w)
        have hlen := f.len_add_ker
        have hon := h.toRFLaws.valid.eval A w
        rw [(arr_on W.η _).src, hon.src] at hlen
        change len f.im + len f.ker = len (W.η.ob (F.T w)).full at hlen
        dsimp only [size]
        have hk_eq : val (pkt A ()) = f.ker := rfl
        rw [hk_eq, show W.r (F.T w) - len f.ker = len f.im by
          change len (W.η.ob (F.T w)).full - _ = _; linarith, ← h.rank_S A w]
        exact len_mono (f.im_le_full.trans (by rw [(arr_on W.η _).tgt, hon.tgt]))
      · intro r
        obtain ⟨Q, hQ, hstep⟩ := paid_period_step h hw r
        refine ⟨Q, hQ, fun x κ _ f part => ?_⟩
        rw [sup_prod_unit (fun i : κ => pkt ((f i).box (w / Q)) ()),
          hspan_size (fun i : κ => (f i).box (w / Q))]
        exact hstep x f part
      · intro ι' _ C _
        let Y := Finset.univ.sup fun i : ι' => pkt (C i) ()
        obtain ⟨h₀, hh₀, K₀, K₁, hstep⟩ := paid_window_step h hw C
        refine ⟨h₀, hh₀, K₀, K₁, fun A _ hA s H hm => ?_⟩
        have hgain_eq : size (pkt A () ⊔ Y) - size Y =
            len ((W.η.arr (F.eval A w)).map (val Y)) := by
          have hy_le : val Y ≤ (W.η.arr (F.eval A w)).src.full :=
            (OrderDual.ofDual Y).property.trans_eq (by
              rw [(arr_on W.η _).src, (h.toRFLaws.valid.eval A w).src])
          rw [hgain, gap, inf_comm, ← (W.η.arr (F.eval A w)).len_map_add hy_le]
          have hk_eq : val (pkt A ()) = (W.η.arr (F.eval A w)).ker := rfl
          rw [hk_eq, inf_comm (val Y)]; ring
        dsimp only
        rw [hgain_eq, hspan_val C]
        exact hstep A hA s H hm
    have hfull := paid_full (windows_pPlaces P) hpaid B (fun _ => ()) (fun _ _ ne _ => disj ne)
    rw [hspan_size B, Fintype.card_unit, Nat.cast_one, one_mul] at hfull
    exact hfull

theorem provideSlotTheory : SlotTheory where
  maxEval {W} _ {P} {F} h := by
    have hj_epi {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
        (disj : Pairwise fun i j => (B i).band.Disj (B j).band)
        (mass : ∑ i, (B i).mass ≤ w) : (W.η.arr (F.joint B w)).Epi := by
      refine eq_of_le_of_len_eq (Arr.im_le_full _) ?_
      have := joint_len_of_weakRF h w disj
      rw [min_eq_right (mass.trans (le_max_left ..))] at this
      have hrk : len (W.η.arr (F.joint B w)).tgt.full = F.ρ * ∑ i, (B i).mass := by
        rw [(arr_on W.η _).tgt, (F.joint_on B w).tgt]
        change W.r (F.slots B w).total = _
        rw [stackRank]
        change ∑ i, W.r (F.S (B i) w) = _
        rw [Finset.sum_congr rfl fun i _ => h.rank_S (B i) w, ← Finset.mul_sum]
      exact this.trans hrk.symm
    have hj_mono {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
        (disj : Pairwise fun i j => (B i).band.Disj (B j).band)
        (mass : w ≤ ∑ i, (B i).mass) : (W.η.arr (F.joint B w)).Mono := by
      have := joint_len_of_weakRF h w disj
      rw [min_eq_left (max_le mass (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _))] at this
      have hsrc : len (W.η.arr (F.joint B w)).src.full = F.ρ * max w 0 := by
        rw [(arr_on W.η _).src, (F.joint_on B w).src]; exact h.tape.rank w
      have hker := (W.η.arr (F.joint B w)).len_add_ker
      change len (W.η.arr (F.joint B w)) + len (W.η.arr (F.joint B w)).ker =
        len (W.η.arr (F.joint B w)).src.full at hker
      exact cut_eq_bot_of_len (by linarith [(W.η.arr (F.joint B w)).ker.len_nonneg])
    refine ⟨hj_epi, hj_mono, ?_, ?_⟩
    · intro B w hw
      have he := hj_epi (B := fun _ : Unit => B) (by simp [Pairwise]) (by simpa using hw)
      have hpr : Arr.comp ((F.slots (fun _ : Unit => B) w).pr ()) (F.joint (fun _ : Unit => B) w) =
          F.eval B w :=
        project (F.slots (fun _ : Unit => B) w) _ (fun _ => h.toRFLaws.valid.eval B w) ()
      rw [← hpr, W.η.arr_comp' ((F.slots (fun _ : Unit => B) w).pr ()) (F.joint (fun _ : Unit => B) w)
        ((F.joint_on (fun _ : Unit => B) w).tgt.trans ((F.slots (fun _ : Unit => B) w).pr_on ()).src.symm)
        (all _) (all _) (all _)]
      exact (epiGen (Arr.epi_of_right_inv (g := (F.slots (fun _ : Unit => B) w).inc ())
        (((F.slots (fun _ : Unit => B) w).pr_inc ()).trans
          (congrArg Ob.id ((F.slots (fun _ : Unit => B) w).pr_on ()).tgt.symm)))).comp
        he (by rw [(arr_on W.η (F.joint (fun _ : Unit => B) w)).tgt,
          (arr_on W.η ((F.slots (fun _ : Unit => B) w).pr ())).src,
          (F.joint_on (fun _ : Unit => B) w).tgt, ((F.slots (fun _ : Unit => B) w).pr_on ()).src])
    · intro B w hw
      have hm := hj_mono (B := fun _ : Unit => B) (by simp [Pairwise]) (by simpa using hw)
      have hker_le : (W.η.arr (F.eval B w)).ker ≤ (W.η.arr (F.joint (fun _ : Unit => B) w)).ker := by
        intro x hx
        have hx' := (memKer _ _).mp hx
        refine (memKer _ _).mpr ⟨by
          have h1 := hx'.1
          rwa [(arr_on W.η (F.eval B w)).src, (h.toRFLaws.valid.eval B w).src,
            ← (F.joint_on (fun _ : Unit => B) w).src,
            ← (arr_on W.η (F.joint (fun _ : Unit => B) w)).src] at h1, ?_⟩
        have hinc : F.joint (fun _ : Unit => B) w =
            Arr.comp ((F.slots (fun _ : Unit => B) w).inc ()) (F.eval B w) := by
          refine Arr.ext (by
            rw [(F.joint_on (fun _ : Unit => B) w).src, Arr.src_comp,
              (h.toRFLaws.valid.eval B w).src])
            (by
            rw [(F.joint_on (fun _ : Unit => B) w).tgt, Arr.tgt_comp,
              ((F.slots (fun _ : Unit => B) w).inc_on ()).tgt]) fun z => ?_
          unfold Table.joint Sheet.Stack.lift
          rw [Ob.sumAll_apply (fun _ : Unit => ((F.slots (fun _ : Unit => B) w).inc_on ()).comp
            (h.toRFLaws.valid.eval B w)), Fintype.sum_unique]
        rw [hinc, W.η.arr_comp' ((F.slots (fun _ : Unit => B) w).inc ()) (F.eval B w)
          ((h.toRFLaws.valid.eval B w).tgt.trans ((F.slots (fun _ : Unit => B) w).inc_on ()).src.symm)
          (all _) (all _) (all _), Arr.comp_apply, hx'.2, map_zero]
      exact le_bot_iff.mp (hker_le.trans (show (W.η.arr _).ker = ⊥ from hm).le)

end Conjectures.Bsd.C04RTheoryMaxRank
