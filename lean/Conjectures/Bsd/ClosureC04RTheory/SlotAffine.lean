import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureC04RTheory.EngineAndPNT
import Conjectures.Bsd.ClosureC04RTheory.RightNeutral
import Conjectures.Bsd.ClosureC04RTheory.KernelBalanced
import Conjectures.Bsd.ClosureC04RTheory.TestTransport
import Conjectures.Bsd.ClosureC04RTheory.BalancedSub

/-!
Unconditional proof of `Conjectures.Bsd.C04RTheoryCompat.SlotAffine`.

Adapted from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/C04/Slot/{Flow,Split,Period,PeriodGeneric,SharpLoss}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.C04RTheorySlotAffine

open Filter Topology Set
open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box Band)
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.C04RTheoryCompat
open RNeutral Conjectures.Bsd.C04RTheoryKB BStage BSub
open Sheet.Map.Total

private theorem iso_comp_inv {C : Sheet} {f : C.Arr} (hf : f.Iso) :
    Arr.comp f f.inv = f.tgt.id :=
  Conjectures.Bsd.C04RTheoryCompat.comp_into hf.1 rfl (by rw [Ob.im_id, hf.2])

private theorem iso_inv_comp {C : Sheet} {f : C.Arr} (hf : f.Iso) :
    Arr.comp f.inv f = f.src.id :=
  hf.1.cancel (by rw [Arr.tgt_comp, Arr.tgt_inv]) (Ob.tgt_id _)
    (by rw [← Arr.comp_assoc, iso_comp_inv hf, Arr.id_comp rfl, Arr.comp_id rfl])

private theorem iso_inv_iso {C : Sheet} {f : C.Arr} (hf : f.Iso) : f.inv.Iso :=
  ⟨Arr.mono_of_left_inv (g := f) (by rw [iso_comp_inv hf, Arr.src_inv]),
   Arr.epi_of_right_inv (g := f) (by rw [iso_inv_comp hf, Arr.tgt_inv])⟩

private theorem eq_of_le_of_len_eq {D : Sheet} [D.Length] [D.Ranked] {U V : D.Cut}
    (h : U ≤ V) (he : len U = len V) : U = V := by
  by_contra hne
  exact (Sheet.Ranked.strict (lt_of_le_of_ne h hne)).ne he

private theorem len_sup_add_len_inf' {D : Sheet} [D.Length] (U V : D.Cut) :
    len (U ⊔ V) + len (U ⊓ V) = len U + len V := by
  have h : len (U ⊓ V) + len (U ⊔ V) = len U + len V := (Sheet.Length.charge D).val U V
  linarith

private theorem tor_charge_le {W : Coh} {A : W.C.Ob} (ht : W.Tor A) {U V : W.C.Cut}
    (hUV : U ≤ V) (hVA : V ≤ A.full) : W.charge U ≤ W.charge V := by
  have h0 (Z : W.C.Cut) (hZ : Z ≤ A.full) : W.η.cut Z = ⊥ :=
    cut_eq_bot_of_len (le_antisymm
      ((len_mono (cut_le_full W.η (all A) hZ)).trans_eq ht) (Cut.len_nonneg _))
  exact chargeLeOfCut W hUV hVA (by rw [h0 V hVA, h0 U (hUV.trans hVA)])

private theorem below_trans {W : Coh} {A B C : W.C.Ob}
    (h1 : W.Below A B) (h2 : W.Below B C) : W.Below A C := by
  obtain ⟨f, hf, hηf⟩ := h1.lift
  obtain ⟨g, hg, hηg⟩ := h2.lift
  refine ⟨⟨h1.left, h2.right, ⟨rfl, ?_⟩, ⟨g.comp f, hg.comp hf, ?_⟩⟩⟩
  · exact h1.on.tgt.trans h2.on.tgt
  · rw [W.η.arr_comp' _ _ (hf.tgt.trans hg.src.symm) (all _) (all _) (all _), hηf, hηg]
    exact Arr.id_comp h1.on.tgt

private theorem arr_zero_map {C : Sheet} (X Y : C.Ob) (U : C.Cut) :
    (X.zero Y).map U = ⊥ :=
  bot_unique fun x hx => by
    obtain ⟨_, _, rfl⟩ := (memMap _ _ _).mp hx; exact (memBot _).mpr rfl

private theorem eta_arr_sub {W : Coh} {f g : W.C.Arr}
    (hs : f.src = g.src) (ht : f.tgt = g.tgt) :
    W.η.arr (f - g) = W.η.arr f - W.η.arr g := by
  have hp1 : (f - g).Par g := ⟨by rw [Arr.src_sub, hs], by rw [Arr.tgt_sub, ht]⟩
  have hp2 : f.Par g := ⟨hs, ht⟩
  have hadd := W.η.arr_add' (f - g) g hp1 (all _) (all _)
  have hfg : f - g + g = f :=
    Arr.ext (by rw [Arr.src_add, Arr.src_sub]) (by rw [Arr.tgt_add, Arr.tgt_sub])
      fun x => by rw [Arr.add_apply hp1, Arr.sub_apply hp2, sub_add_cancel]
  rw [hfg] at hadd
  exact Arr.ext (by rw [Arr.src_sub, W.η.src_arr, W.η.src_arr, Arr.src_sub])
    (by rw [Arr.tgt_sub, W.η.tgt_arr, W.η.tgt_arr, Arr.tgt_sub])
    fun x => by
      have hp3 : (W.η.arr f).Par (W.η.arr g) :=
        ⟨by rw [W.η.src_arr, W.η.src_arr, hs], by rw [W.η.tgt_arr, W.η.tgt_arr, ht]⟩
      have hp4 : (W.η.arr (f - g)).Par (W.η.arr g) :=
        ⟨by rw [W.η.src_arr, W.η.src_arr, Arr.src_sub, hs],
         by rw [W.η.tgt_arr, W.η.tgt_arr, Arr.tgt_sub, ht]⟩
      have := congrArg (fun a : W.G.Arr => a.run x) hadd
      rw [Arr.add_apply hp4] at this
      rw [Arr.sub_apply hp3]
      exact eq_sub_of_add_eq this.symm

private theorem eta_zero_arr {W : Coh} (X Y : W.C.Ob) :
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

private theorem reg_bot' {W : Coh} {A : W.C.Ob} (ha : W.Bundle A) : W.Reg A ⊥ :=
  ⟨⟨ha, bot_le⟩, ⊥, bot_le, cut_bot W.η⟩

private theorem reg_full' {W : Coh} {A : W.C.Ob} (ha : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  ⟨⟨ha, le_rfl⟩, A.full, le_rfl, cut_full W.η (all A)⟩

private theorem degL {W : Coh} [W.Here] {T A : W.C.Ob} (h : W.Tor T) (a : W.Bundle A) :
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

private theorem torL {W : Coh} [W.Here] {T : W.C.Ob} (h : W.Tor T) (A : W.C.Ob) :
    W.Tor (T * A) := by
  change W.r (T * A) = 0
  rw [rank_mul, show W.r T = 0 from h, zero_mul]

private theorem part_lo_ge {a b : ℝ} {ι : Type*} {f : ι → Band} (p : Band.Partition a b f)
    (i : ι) : a ≤ (f i).lo := by
  have hsub : (f i).oc ⊆ Set.Ioc a b := by
    rw [← p.union_oc]; exact Set.subset_iUnion (fun j => (f j).oc) i
  exact ((Set.Ioc_subset_Ioc_iff (f i).lo_lt_hi).mp hsub).2

private theorem part_hi_le {a b : ℝ} {ι : Type*} {f : ι → Band} (p : Band.Partition a b f)
    (i : ι) : (f i).hi ≤ b := by
  have hsub : (f i).oc ⊆ Set.Ioc a b := by
    rw [← p.union_oc]; exact Set.subset_iUnion (fun j => (f j).oc) i
  exact (hsub ⟨(f i).lo_lt_hi, le_rfl⟩).2

private theorem part_sum_ell {a b : ℝ} (hab : a ≤ b) {ι : Type*} [Fintype ι] {f : ι → Band}
    (p : Band.Partition a b f) : ∑ i, (f i).ell = b - a := by
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => Disjoint (f i).oc (f j).oc) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases p.disj hij with h | h
    · linarith [hxi.2, hxj.1]
    · linarith [hxj.2, hxi.1]
  have hvol : MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset ι), (f i).oc) =
      ∑ i : ι, MeasureTheory.volume (f i).oc :=
    MeasureTheory.measure_biUnion_finset hdisj (fun i _ => measurableSet_Ioc)
  have hunion : (⋃ i ∈ (Finset.univ : Finset ι), (f i).oc) = Set.Ioc a b := by
    simpa using p.union_oc
  rw [hunion, Real.volume_Ioc] at hvol
  simp_rw [Band.oc, Real.volume_Ioc] at hvol
  have hsum : ENNReal.ofReal (b - a) = ENNReal.ofReal (∑ i : ι, (f i).ell) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (f i).ell_pos.le)]
    exact hvol
  exact ((ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => (f i).ell_pos.le)
    (sub_nonneg.mpr hab)).mp hsum.symm)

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

private def stackDiag {C : Sheet} {ι : Type} [Fintype ι] (s t : C.Stack ι) (f : ι → C.Arr) : C.Arr :=
  t.lift s.total (fun i => Arr.comp (f i) (s.pr i))

private theorem stackDiag_on {C : Sheet} {ι : Type} [Fintype ι] (s t : C.Stack ι) (f : ι → C.Arr) :
    (stackDiag s t f).On s.total t.total :=
  stack_lift_on t s.total _

private theorem stackDiag_inc {C : Sheet} {ι : Type} [Fintype ι] (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, (f i).On (s.part i) (t.part i)) (i : ι) :
    Arr.comp (stackDiag s t f) (s.inc i) = Arr.comp (t.inc i) (f i) := by
  apply stack_pr_ext t ((stackDiag_on s t f).comp (s.inc_on i)) ((t.inc_on i).comp (hf i))
  intro j
  rw [← Arr.comp_assoc, show Arr.comp (t.pr j) (stackDiag s t f) = Arr.comp (f j) (s.pr j) from
      project t s.total (fun k => (hf k).comp (s.pr_on k)) j,
    Arr.comp_assoc, ← Arr.comp_assoc (t.pr j)]
  by_cases h : j = i
  · subst h
    rw [s.pr_inc, t.pr_inc, Arr.comp_id (hf j).src, Arr.id_comp (hf j).tgt]
  · rw [s.pr_inc_ne h, t.pr_inc_ne h]
    apply Arr.ext (by rw [Arr.src_comp]; exact (hf i).src.symm)
      (by rw [Arr.tgt_comp]; exact (hf j).tgt)
    intro x; simp [Arr.comp_apply, Ob.zero_apply]

private theorem stackDiag_lift {C : Sheet} {ι : Type} [Fintype ι] {X : C.Ob}
    (s t : C.Stack ι) {a f : ι → C.Arr}
    (ha : ∀ i, (a i).On X (s.part i)) (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    Arr.comp (stackDiag s t f) (s.lift X a) = t.lift X (fun i => Arr.comp (f i) (a i)) := by
  apply stack_pr_ext t ((stackDiag_on s t f).comp (stack_lift_on s X a)) (stack_lift_on t X _)
  intro i
  rw [← Arr.comp_assoc, show Arr.comp (t.pr i) (stackDiag s t f) = Arr.comp (f i) (s.pr i) from
      project t s.total (fun k => (hf k).comp (s.pr_on k)) i,
    project t X (fun k => (hf k).comp (ha k)) i, Arr.comp_assoc,
    project s X ha i]

private theorem stackLift_comp {C : Sheet} {ι : Type} [Fintype ι] {X Y : C.Ob}
    (s : C.Stack ι) {g : C.Arr} (hg : g.On X Y) {a : ι → C.Arr}
    (ha : ∀ i, (a i).On Y (s.part i)) :
    Arr.comp (s.lift Y a) g = s.lift X (fun i => Arr.comp (a i) g) := by
  apply stack_pr_ext s ((stack_lift_on s Y a).comp hg) (stack_lift_on s X _)
  intro i
  rw [← Arr.comp_assoc, project s _ ha i, project s _ (fun k => (ha k).comp hg) i]

/-! ## 1. Affine functions (`HasRate`) -/

def HasRate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ u v, f v - f u = s * (v - u)

namespace HasRate
variable {f g : ℝ → ℝ} {s t : ℝ}

private theorem eq_zero_add (hf : HasRate f s) (x : ℝ) : f x = s * x + f 0 := by
  linarith [hf 0 x]

theorem eq_of_le (hf : HasRate f s) (hg : HasRate g t) (h : ∀ x, f x ≤ g x) : s = t := by
  by_contra ne
  let x := (g 0 - f 0 + 1) / (s - t)
  have hx : x * (s - t) = g 0 - f 0 + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  linarith [hx, h x, hf.eq_zero_add x, hg.eq_zero_add x]

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {s : ι → ℝ} (A : Finset ι)
    (h : ∀ i ∈ A, HasRate (f i) (s i)) :
    HasRate (fun x ↦ ∑ i ∈ A, f i x) (∑ i ∈ A, s i) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi x y

private theorem linear_le (G : ℝ →+ ℝ) (mono : Monotone G) (x : ℝ) :
    G x ≤ G 1 * x := by
  have bound (y : ℝ) : G y ≤ G 1 * (y + 1) := calc
    G y ≤ G (⌈y⌉ • (1 : ℝ)) := mono (by simpa using Int.le_ceil y)
    _ = G 1 * ⌈y⌉ := by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    _ ≤ G 1 * (y + 1) := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one y).le
      (by simpa using mono zero_le_one)
  by_contra! c
  obtain ⟨n, hn⟩ := Archimedean.arch (G 1 + 1) (sub_pos.mpr c)
  have h := bound (n • x)
  rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  rw [nsmul_eq_mul] at hn
  linarith [h, hn]

theorem of_incr (mon : Monotone f)
    (inc : ∀ d, 0 ≤ d → ∀ x y, f (x + d) - f x = f (y + d) - f y) :
    HasRate f (f 1 - f 0) := by
  have all (d x y : ℝ) : f (x + d) - f x = f (y + d) - f y := by
    rcases le_total 0 d with h | h
    · exact inc d h x y
    · have := inc (-d) (by linarith) (x + d) (y + d)
      rw [add_neg_cancel_right, add_neg_cancel_right] at this
      linarith
  let G : ℝ →+ ℝ :=
    { toFun := fun x ↦ f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y ↦ by have := all y x 0; rw [zero_add] at this; linarith }
  have m : Monotone G := fun _ _ h ↦ sub_le_sub_right (mon h) _
  intro x y
  have e : f y - f x = G (y - x) := by rw [map_sub]; simp [G]
  rw [e]; change _ = G 1 * _
  refine le_antisymm (linear_le G m _) ?_
  simpa only [map_neg, mul_neg, neg_le_neg_iff] using linear_le G m (-(y - x))

end HasRate

/-! ## 2. Stack & reduction helpers -/

variable {W : Coh}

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
    have hbot := (W.bundle_iff _).mp (hb i) hle h0
    exact (memBot _).mp (hbot ▸ (memMap _ _ _).mpr ⟨x, hx, rfl⟩)
  have e := congrArg (fun a : W.C.Arr => a.run x) s.sum_inc_pr
  change (s.total.sumAll s.total _).run x = W.C.pr s.total x at e
  rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i)), W.C.pr_self s.total (hU hx)] at e
  rw [← e]
  exact Finset.sum_eq_zero fun i _ => by rw [Arr.comp_apply, hpr i, map_zero]

private theorem stackDeg [W.Here] {ι : Type} [Fintype ι] (s : W.C.Stack ι) :
    W.d s.total = ∑ i, W.d (s.part i) :=
  stackDegree s W.charge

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
    | empty => exact Cut.len_bot
    | @insert i I hi ih =>
      have hker : I.sup V ≤ (W.η.arr (s.pr i)).ker := by
        refine Finset.sup_le fun j hj => ?_
        have ne : i ≠ j := fun e => hi (e ▸ hj)
        have h1 : (W.η.arr (s.pr i)).map (V j) = ⊥ := by
          unfold V
          rw [cutIm, ← Arr.im_comp,
            ← W.η.arr_comp' _ _ ((s.inc_on j).tgt.trans (s.pr_on i).src.symm) (all _) (all _) (all _),
            s.pr_inc_ne ne, eta_zero_arr]
          exact arr_zero_map ..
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

private theorem genericOfRed [W.Here] {p : Nat.Primes} {A B : W.C.Ob} {f : W.C.Arr}
    (hf : f.On A B) (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (((W.place p).tape 1).id * f).Iso) : (W.η.arr f).Iso := by
  let v := W.place p
  have hv := W.extended (some p)
  have hvw : v.weight = 1 := W.place_weight (some p)
  have hmono : (W.η.arr f).Mono := by
    let X := (W.η.arr f).ker
    have hX : W.Host A X := ⟨ha, by rw [← hf.src, ← (arr_on W.η f).src]; exact Arr.ker_le_full _⟩
    have hmap := hv.map_spec zero_le_one hX ⟨hb, bot_le⟩ hf
      (show (W.η.arr f).map X ≤ ⊥ by rw [Arr.map_ker])
    have hsb : v.spec 1 B ⊥ = ⊥ := by
      rw [v.spec_reg zero_le_one (reg_bot' hb)]
      have : W.sat B ⊥ = ⊥ := (W.bundle_iff B).mp hb (sat_spec (reg_bot' hb)).1.le (sat_spec (reg_bot' hb)).2
      rw [this, Sheet.Rectangle.mul_bot]
    rw [hsb, le_bot_iff] at hmap
    have hspec0 : v.spec 1 A X = ⊥ := by
      have hle : v.spec 1 A X ≤ (v.redArr 1 f).src.full := by
        rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, hf.src]
        exact hv.spec_le zero_le_one hX
      exact bot_unique ((Arr.map_eq_bot_iff hle).mp hmap |>.trans hi.1.le)
    have hchg := hv.charge_spec zero_le_one hX
    rw [hspec0, W.charge.zero, hvw, one_mul, one_mul] at hchg
    exact cut_eq_bot_of_len hchg.symm
  have hepi : (W.η.arr f).Epi := by
    let Y := (W.η.arr f).im
    have hY : W.Host B Y := ⟨hb, by rw [← hf.tgt, ← (arr_on W.η f).tgt]; exact Arr.im_le_full _⟩
    have hmap := hv.map_spec zero_le_one ⟨ha, le_rfl⟩ hY hf
      (show (W.η.arr f).map (W.η.ob A).full ≤ Y by rw [← hf.src, ← (arr_on W.η f).src]; exact le_rfl)
    have hsf : v.spec 1 A (W.η.ob A).full = (v.red 1 A).full := by
      rw [v.spec_reg zero_le_one (reg_full' ha)]
      have hsat_f : W.sat A (W.η.ob A).full = A.full :=
        le_antisymm (sat_spec (reg_full' ha)).1.le (by
          have hq := (sat_spec (reg_full' ha)).1.bundle
          have h0 : W.η.cut ((A.proj (W.sat A (W.η.ob A).full)).im) = ⊥ := by
            rw [cutIm]
            have hepi_q : (W.η.arr (A.proj (W.sat A (W.η.ob A).full))).Epi :=
              epiGen (Ob.epi_proj A _)
            rw [show (W.η.arr (A.proj (W.sat A (W.η.ob A).full))).im = _ from hepi_q,
              (arr_on W.η _).tgt, Ob.tgt_proj, ← cut_full W.η (all _)]
            have hr := rankQuot W A (sat_spec (reg_full' ha)).1.le
            rw [(sat_spec (reg_full' ha)).2] at hr
            exact cut_eq_bot_of_len (by
              change len (W.η.cut _) = 0; rw [cut_full W.η (all _)]
              change W.r (A.quot _) = 0
              have hr' : W.r (A.quot (W.sat A (W.η.ob A).full)) + W.r A = W.r A := hr
              linarith)
          have hle_k := (Arr.map_eq_bot_iff (by rw [Ob.src_proj])).mp
            ((W.bundle_iff _).mp hq (Arr.im_le_full _) h0)
          rwa [Ob.src_proj, Ob.ker_proj (sat_spec (reg_full' ha)).1.le] at hle_k)
      rw [hsat_f]; exact (Sheet.Rectangle.full_mul (v.tape 1) A).symm
    rw [hsf] at hmap
    have him : (v.redArr 1 f).im = (v.red 1 B).full := by
      have : (v.redArr 1 f).im = (v.redArr 1 f).tgt.full := hi.2
      rwa [Coh.Place.redArr, Tensor.tgt_mul, Ob.tgt_id, hf.tgt] at this
    have him_le : (v.red 1 B).full ≤ v.spec 1 B Y := by
      rw [← him]
      have hsrc_r : (v.redArr 1 f).src = v.red 1 A := by
        rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, hf.src]; rfl
      change (v.redArr 1 f).map (v.redArr 1 f).src.full ≤ v.spec 1 B Y
      rw [hsrc_r]
      exact hmap
    have hchg := tor_charge_le (torL (tape_r v zero_le_one) B) him_le (hv.spec_le zero_le_one hY)
    rw [hv.charge_spec zero_le_one hY, hvw, one_mul, one_mul,
      show W.charge (v.red 1 B).full = W.r B by
        change W.d (v.tape 1 * B) = W.r B
        rw [Coh.Place.tape, degL (tape_r v zero_le_one) hb, tape_d v zero_le_one, hvw, one_mul, one_mul]] at hchg
    have heq_len : len (W.η.arr f).im = len (W.η.arr f).tgt.full :=
      le_antisymm (len_mono (Arr.im_le_full _))
        (by rw [(arr_on W.η f).tgt, hf.tgt]; exact hchg)
    exact eq_of_le_of_len_eq (Arr.im_le_full _) heq_len
  exact ⟨hmono, hepi⟩

private theorem charge_power [W.Here] {p : Nat.Primes} {d : ℝ} (hd : 0 ≤ d)
    {B : W.C.Ob} (hb : W.Bundle B) :
    W.charge ((W.place p).power d B) = W.d B - d * W.r B := by
  let v := W.place p
  let q := v.tapeProj d * B.id
  have hsrc : q.src = B := by
    change ((v.tapeProj d) * B.id).src = B
    rw [Sheet.Tensor.src_mul, show (v.tapeProj d).src = 1 from Ob.src_proj ..,
      one_mul, Ob.src_id]
  have htgt : q.tgt = v.red d B := by
    change ((v.tapeProj d) * B.id).tgt = v.tape d * B
    rw [Sheet.Tensor.tgt_mul, Ob.tgt_id]; rfl
  have hepi : q.im = (v.red d B).full := by
    have := Sheet.RightExact.epi B (Ob.epi_proj (1 : W.C.Ob) (W.incl (v.line (-d)) 1).im)
    change q.im = q.tgt.full at this
    rwa [htgt] at this
  have hker : q.ker = v.power d B := redKer v hd hb
  have hm := chargeKerAdd W.charge q
  rw [hepi, hker, hsrc] at hm
  have hdr : W.charge (v.red d B).full = d * W.r B := by
    change W.d (v.tape d * B) = d * W.r B
    rw [Coh.Place.tape, degL (tape_r v hd) hb, tape_d v hd, W.place_weight, one_mul]
  change W.charge (v.power d B) = W.charge B.full - d * W.r B
  linarith [hm, hdr]

private theorem eta_cut_power [W.Here] {p : Nat.Primes} {d : ℝ} (hd : 0 ≤ d)
    {B : W.C.Ob} (hb : W.Bundle B) :
    W.η.cut ((W.place p).power d B) = (W.η.ob B).full := by
  let v := W.place p
  let q := v.tapeProj d * B.id
  have hsrc : q.src = B := by
    change ((v.tapeProj d) * B.id).src = B
    rw [Sheet.Tensor.src_mul, show (v.tapeProj d).src = 1 from Ob.src_proj ..,
      one_mul, Ob.src_id]
  have htgt : q.tgt = v.red d B := by
    change ((v.tapeProj d) * B.id).tgt = v.tape d * B
    rw [Sheet.Tensor.tgt_mul, Ob.tgt_id]; rfl
  have hrs := rankSplit W q
  have hr_tgt : W.r (v.red d B) = 0 := torL (tape_r v hd) B
  have hker : q.ker = v.power d B := redKer v hd hb
  have him : q.im = (v.red d B).full := by
    have := Sheet.RightExact.epi B (Ob.epi_proj (1 : W.C.Ob) (W.incl (v.line (-d)) 1).im)
    change q.im = q.tgt.full at this
    rwa [htgt] at this
  rw [hker, him, cut_full W.η (all _), Ob.len_full] at hrs
  change W.r (v.red d B) + len (W.η.cut (v.power d B)) = W.r q.src at hrs
  rw [hr_tgt, zero_add, hsrc] at hrs
  have hle : W.η.cut (v.power d B) ≤ (W.η.ob B).full := by
    have hpow : v.power d B ≤ B.full := by rw [← hker, ← hsrc]; exact q.ker_le_full
    exact cut_le_full W.η (all B) hpow
  exact eq_of_le_of_len_eq hle hrs

private theorem mono_of_eta_mono [W.Here] {A : W.C.Ob} {f : W.C.Arr}
    (hs : f.src = A) (ha : W.Bundle A) (hm : (W.η.arr f).Mono) : f.Mono :=
  (W.bundle_iff A).mp ha (hs ▸ f.ker_le_full) (by rw [cutKer, hm])

private theorem d_im_of_isogeny [W.Here] {A B : W.C.Ob} {f : W.C.Arr}
    (s : W.Isogeny A B f) : W.charge f.im = W.d A := by
  have hm : f.Mono := mono_of_eta_mono s.on.src s.source s.generic.1
  have h1 := chargeKerAdd W.charge f
  rw [show f.ker = ⊥ from hm, W.charge.zero, add_zero, s.on.src] at h1
  exact h1

private theorem sharp_d_mem [W.Here] {p : Nat.Primes} {A B : W.C.Ob} {f : W.C.Arr}
    {lo hi : ℝ} (s : (W.place p).Sharp A B f lo hi) :
    W.d B - W.d A ∈ Set.Icc (lo * W.r A) (hi * W.r A) := by
  have hdim : W.charge f.im = W.d A := d_im_of_isogeny s.toIsogeny
  have hreq : W.r A = W.r B := by
    have := s.generic.rk_eq
    rw [(arr_on W.η f).src, (arr_on W.η f).tgt, s.on.src, s.on.tgt] at this
    exact this
  have hηim : W.η.cut f.im = (W.η.ob B).full := by
    rw [cutIm, s.generic.2, (arr_on W.η f).tgt, s.on.tgt]
  have hle_im : f.im ≤ B.full := s.on.tgt ▸ f.im_le_full
  have hle_pow (d : ℝ) (hd : 0 ≤ d) : (W.place p).power d B ≤ B.full := by
    rw [← redKer (W.place p) hd s.target]
    have hsrc : ((W.place p).tapeProj d * B.id).src = B := by
      rw [Sheet.Tensor.src_mul, show ((W.place p).tapeProj d).src = 1 from Ob.src_proj ..,
        one_mul, Ob.src_id]
    exact (Arr.ker_le_full _).trans (congrArg Ob.full hsrc).le
  have hchg_lo : W.charge f.im ≤ W.charge ((W.place p).power lo B) :=
    chargeLeOfCut W s.lower (hle_pow lo s.nonneg)
      (by rw [eta_cut_power s.nonneg s.target, hηim])
  have hchg_hi : W.charge ((W.place p).power hi B) ≤ W.charge f.im :=
    chargeLeOfCut W s.upper hle_im
      (by rw [hηim, eta_cut_power s.hi_nonneg s.target])
  have hcp_lo := charge_power (p := p) s.nonneg s.target
  have hcp_hi := charge_power (p := p) s.hi_nonneg s.target
  rw [← hreq] at hcp_lo hcp_hi
  exact ⟨by linarith, by linarith⟩

private theorem red_ker_charge [W.Here] {p : Nat.Primes} {A B : W.C.Ob} {f : W.C.Arr}
    {lo hi : ℝ} (s : (W.place p).Sharp A B f lo hi) :
    W.charge ((W.place p).redArr hi f).ker = W.d B - W.d A := by
  let v := W.place p
  have hh := s.hi_nonneg
  let qA := v.tapeProj hi * A.id
  let qB := v.tapeProj hi * B.id
  have hsq : qB.comp f = (v.redArr hi f).comp qA := by
    have := redSq v hi f
    rwa [s.on.src, s.on.tgt] at this
  have hqA_src : qA.src = A := by
    rw [Sheet.Tensor.src_mul, show (v.tapeProj hi).src = 1 from Ob.src_proj ..,
      one_mul, Ob.src_id]
  have hqB_src : qB.src = B := by
    rw [Sheet.Tensor.src_mul, show (v.tapeProj hi).src = 1 from Ob.src_proj ..,
      one_mul, Ob.src_id]
  have hqA_tgt : qA.tgt = v.red hi A := by
    rw [Sheet.Tensor.tgt_mul, Ob.tgt_id]; rfl
  have hqA_ker : qA.ker = v.power hi A := redKer v hh s.source
  have hqB_ker : qB.ker = v.power hi B := redKer v hh s.target
  have hqA_epi : qA.im = (v.red hi A).full := by
    have := Sheet.RightExact.epi A (Ob.epi_proj (1 : W.C.Ob) (W.incl (v.line (-hi)) 1).im)
    change qA.im = qA.tgt.full at this
    rwa [hqA_tgt] at this
  have him_red : (v.redArr hi f).im = qB.map f.im := by
    change ((v.redArr hi f).map (v.redArr hi f).src.full) = qB.map (f.map f.src.full)
    have h1 : (v.redArr hi f).src.full = qA.map qA.src.full := by
      change (v.redArr hi f).src.full = qA.im
      rw [hqA_epi, Coh.Place.redArr, Sheet.Tensor.src_mul, Ob.src_id, s.on.src]; rfl
    rw [h1, ← Arr.map_comp, ← hsq, Arr.map_comp, hqA_src, s.on.src]
  have hmap_im := W.charge.map qB (show f.im ≤ qB.src.full by rw [hqB_src, ← s.on.tgt]; exact f.im_le_full)
  rw [hqB_ker, inf_eq_right.mpr s.upper, ← him_red, d_im_of_isogeny s.toIsogeny,
    charge_power hh s.target] at hmap_im
  have hreq : W.r A = W.r B := by
    have := s.generic.rk_eq
    rw [(arr_on W.η f).src, (arr_on W.η f).tgt, s.on.src, s.on.tgt] at this
    exact this
  have hk := chargeKerAdd W.charge (v.redArr hi f)
  have hrf_src : (v.redArr hi f).src = v.red hi A := by
    rw [Coh.Place.redArr, Sheet.Tensor.src_mul, Ob.src_id, s.on.src]; rfl
  rw [hrf_src] at hk
  have hdr : W.charge (v.red hi A).full = hi * W.r A := by
    change W.d (v.tape hi * A) = hi * W.r A
    rw [Coh.Place.tape, degL (tape_r v hh) s.source, tape_d v hh, W.place_weight, one_mul]
  rw [← hreq] at hmap_im
  linarith [hmap_im, hk, hdr]

private theorem d_square [W.Here] {p : Nat.Primes}
    {A₁ B₁ A₂ B₂ : W.C.Ob} {f₁ f₂ i j : W.C.Arr}
    {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (s₁ : (W.place p).Sharp A₁ B₁ f₁ lo₁ hi₁)
    (s₂ : (W.place p).Sharp A₂ B₂ f₂ lo₂ hi₂)
    (hi_on : i.On A₁ A₂) (hj_on : j.On B₁ B₂)
    (ri : (W.place p).redArr (max hi₁ hi₂) i |>.Iso)
    (rj : (W.place p).redArr (max hi₁ hi₂) j |>.Iso)
    (sq : j.comp f₁ = f₂.comp i) :
    W.d B₁ - W.d A₁ = W.d B₂ - W.d A₂ := by
  let v := W.place p
  let H := max hi₁ hi₂
  have up {A B : W.C.Ob} {f : W.C.Arr} {lo hi : ℝ}
      (s : v.Sharp A B f lo hi) (hle : hi ≤ H) : v.Sharp A B f lo H := by
    refine ⟨s.toIsogeny, s.nonneg, s.le.trans hle, s.lower, ?_⟩
    refine le_trans ?_ s.upper
    have h1 : W.Below (v.line (-H)) (v.line (-hi)) := v.mono (by linarith)
    have h2 : W.Below (v.line (-hi)) 1 := by
      have := v.mono (show -hi ≤ 0 by linarith [s.hi_nonneg]); rwa [v.zero] at this
    have hc : Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))) =
        W.incl (v.line (-H)) 1 := by
      have hcomp := incl_spec (below_trans h1 h2)
      have hI₁ := incl_spec h1
      have hI₂ := incl_spec h2
      have heq_η : W.η.arr (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi)))) =
          W.η.arr (W.incl (v.line (-H)) 1) := by
        rw [W.η.arr_comp' _ _ (hI₁.1.tgt.trans hI₂.1.src.symm) (all _) (all _) (all _),
          hI₁.2, hI₂.2, hcomp.2, Arr.id_comp h1.on.tgt]
      have hd_on : (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))) -
          W.incl (v.line (-H)) 1).On (v.line (-H)) 1 :=
        ⟨by rw [Arr.src_sub, Arr.src_comp, hI₁.1.src], by rw [Arr.tgt_sub, Arr.tgt_comp, hI₂.1.tgt]⟩
      have h0 : W.η.arr (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))) -
          W.incl (v.line (-H)) 1) = (W.η.ob (v.line (-H))).zero (W.η.ob 1) := by
        rw [eta_arr_sub (by rw [Arr.src_comp, hI₁.1.src, hcomp.1.src])
          (by rw [Arr.tgt_comp, hI₂.1.tgt, hcomp.1.tgt]), heq_η]
        exact Arr.ext (by rw [Arr.src_sub, W.η.src_arr, hcomp.1.src]; rfl)
          (by rw [Arr.tgt_sub, W.η.tgt_arr, hcomp.1.tgt]; rfl)
          fun x => by rw [Arr.sub_apply ⟨rfl, rfl⟩, sub_self, Ob.zero_apply]
      have hker0 : (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))) -
          W.incl (v.line (-H)) 1).ker = (v.line (-H)).full := by
        have hsrc_le : (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))) -
            W.incl (v.line (-H)) 1).src = v.line (-H) := hd_on.src
        have hle_s : (v.line (-H)).full ≤ (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))) -
            W.incl (v.line (-H)) 1).src.full := by rw [hsrc_le]
        have := (W.bundle_iff (1 : W.C.Ob)).mp W.bundle_one
          (hd_on.tgt ▸ Arr.map_le_full _ (v.line (-H)).full)
          (by rw [cut_map W.η _ _ (all _) (all _) hle_s, h0, arr_zero_map])
        exact le_antisymm ((Arr.ker_le_full _).trans_eq (congrArg Ob.full hsrc_le))
          ((Arr.map_eq_bot_iff hle_s).mp this)
      exact Arr.ext (by rw [Arr.src_comp, hI₁.1.src, hcomp.1.src])
        (by rw [Arr.tgt_comp, hI₂.1.tgt, hcomp.1.tgt]) fun x => by
          have hp_d : (Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi)))).Par
              (W.incl (v.line (-H)) 1) :=
            ⟨by rw [Arr.src_comp, hI₁.1.src, hcomp.1.src],
             by rw [Arr.tgt_comp, hI₂.1.tgt, hcomp.1.tgt]⟩
          have hx : (v.line (-H)).id.run x ∈ (v.line (-H)).full := (v.line (-H)).id_mem x
          have hz := ((memKer _ _).mp (hker0.symm ▸ hx)).2
          rw [Arr.sub_apply hp_d] at hz
          have heq_id := sub_eq_zero.mp hz
          have h1' := congrArg (fun a : W.C.Arr => a.run x)
            (Arr.comp_id (f := Arr.comp (W.incl (v.line (-hi)) 1) (W.incl (v.line (-H)) (v.line (-hi))))
              (by rw [Arr.src_comp, hI₁.1.src]))
          have h2' := congrArg (fun a : W.C.Arr => a.run x)
            (Arr.comp_id (f := W.incl (v.line (-H)) 1) hcomp.1.src)
          rw [Arr.comp_apply] at h1' h2'
          rw [← h1', ← h2', heq_id]
    unfold Coh.Place.power Coh.Place.incoming
    rw [im_right, im_right]
    apply mul_le_mul_cut _ le_rfl
    rw [← hc]
    exact Arr.im_comp_le_im ..
  have s₁' := up s₁ (le_max_left ..)
  have s₂' := up s₂ (le_max_right ..)
  rw [← red_ker_charge s₁', ← red_ker_charge s₂']
  have hsqR : (v.redArr H j).comp (v.redArr H f₁) = (v.redArr H f₂).comp (v.redArr H i) := by
    unfold Coh.Place.redArr
    rw [← Tensor.comp_mul_comp (show (v.tape H).id.tgt = (v.tape H).id.src from rfl)
        (s₁.on.tgt.trans hj_on.src.symm),
      ← Tensor.comp_mul_comp (show (v.tape H).id.tgt = (v.tape H).id.src from rfl)
        (hi_on.tgt.trans s₂.on.src.symm), sq]
  have hker_eq : (v.redArr H i).map (v.redArr H f₁).ker = (v.redArr H f₂).ker := by
    have h1 := rj.1.ker_comp (show (v.redArr H f₁).tgt = (v.redArr H j).src by
      unfold Coh.Place.redArr; rw [Tensor.tgt_mul, Tensor.src_mul, Ob.tgt_id, Ob.src_id, s₁.on.tgt, hj_on.src])
    rw [hsqR, Arr.ker_comp (show (v.redArr H i).tgt = (v.redArr H f₂).src by
      unfold Coh.Place.redArr; rw [Tensor.tgt_mul, Tensor.src_mul, Ob.tgt_id, Ob.src_id, hi_on.tgt, s₂.on.src])] at h1
    rw [← h1]
    exact ri.2.map_comap (by
      unfold Coh.Place.redArr
      have h2 : ((v.tape H).id * f₂).src = ((v.tape H).id * i).tgt := by
        rw [Tensor.src_mul, Tensor.tgt_mul, Ob.src_id, Ob.tgt_id, s₂.on.src, hi_on.tgt]
      exact (Arr.ker_le_full _).trans_eq (congrArg Ob.full h2))
  rw [← hker_eq]
  have hle_ker : (v.redArr H f₁).ker ≤ (v.redArr H i).src.full := by
    have h2 : (v.redArr H f₁).src = (v.redArr H i).src := by
      unfold Coh.Place.redArr; rw [Tensor.src_mul, Tensor.src_mul, s₁.on.src, hi_on.src]
    exact (Arr.ker_le_full _).trans_eq (congrArg Ob.full h2)
  exact (chargeMapMono W.charge ri.1 hle_ker).symm

/-! ## 3. Speed of a sharp slot and band subdivision -/

private theorem slot_hasRate [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P) (B : Box) :
    HasRate (fun u ↦ W.d (F.S B u)) (W.d (F.S B 1) - W.d (F.S B 0)) := by
  obtain ⟨p, hp, q, hq, hne⟩ := P.exists_pair
  have hmono : Monotone fun u ↦ W.d (F.S B u) := by
    intro u v huv
    have s := h.sharp B hp huv
    have := (sharp_d_mem s).1
    have hnn : 0 ≤ B.lowDepth p (v - u) * W.r (F.S B u) :=
      mul_nonneg (B.lowDepth_nonneg p _) (Cut.len_nonneg _)
    linarith
  refine HasRate.of_incr hmono ?_
  intro d hd u v
  have hsym (a b : ℝ) (hab : a ≤ b) :
      W.d (F.S B (a + d)) - W.d (F.S B a) = W.d (F.S B (b + d)) - W.d (F.S B b) := by
    have s₁ := h.sharp B hp (le_add_of_nonneg_right (a := a) hd)
    have s₂ := h.sharp B hp (le_add_of_nonneg_right (a := b) hd)
    have hsq := (h.slot_laws B).rad_comm p q (u := a) (v := a + d) (v' := b) (w := b + d) (by ring)
    have Hnn : 0 ≤ max (B.highDepth p d) (B.highDepth p d) := by
      have := B.highDepth_nonneg p hd; exact le_max_of_le_left this
    rw [show a + d - a = d by ring] at s₁
    rw [show b + d - b = d by ring] at s₂
    exact d_square s₁ s₂ ((h.valid.slot B).rad q a b) ((h.valid.slot B).rad q (a + d) (b + d))
      (h.other B hp hq hne hab _ (B.highDepth_nonneg p hd |> fun x => le_max_of_le_left x))
      (h.other B hp hq hne (by linarith) _ (B.highDepth_nonneg p hd |> fun x => le_max_of_le_left x))
      hsq
  rcases le_total u v with huv | huv
  · exact hsym u v huv
  · exact (hsym v u huv).symm

private theorem slot_speed_mem [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P) (B : Box) :
    let sp := W.d (F.S B 1) - W.d (F.S B 0)
    sp ∈ Set.Icc (B.nuLo * (F.ρ * B.mass)) (B.nuHi * (F.ρ * B.mass)) := by
  intro sp
  obtain ⟨p, hp⟩ := P.exists_mem
  have hr := slot_hasRate h B
  have hmem (t : ℝ) (ht : 0 ≤ t) :
      sp * t ∈ Set.Icc (B.lowDepth p t * (F.ρ * B.mass)) (B.highDepth p t * (F.ρ * B.mass)) := by
    have s := h.sharp B hp (show (0 : ℝ) ≤ t from ht)
    have := sharp_d_mem s
    rw [hr 0 t, sub_zero, h.rank_S B 0] at this
    exact this
  have le_of_lin {a b c : ℝ} (hc : ∀ t : ℝ, 0 ≤ t → (a - b) * t ≤ c) : a ≤ b := by
    by_contra! hn
    obtain ⟨n, hn⟩ := Archimedean.arch (c + 1) (sub_pos.mpr hn)
    rw [nsmul_eq_mul, mul_comm] at hn
    linarith [hn, hc n (Nat.cast_nonneg _)]
  constructor
  · refine le_of_lin (c := B.h * logPrime p * B.nuLo * (F.ρ * B.mass)) fun t ht => ?_
    have h1 : (t - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p t := B.sub_le_lowDepth p
    have hnn : 0 ≤ F.ρ * B.mass := mul_nonneg (nonnegR F) B.mass_nonneg
    linarith [(hmem t ht).1, mul_le_mul_of_nonneg_right h1 hnn]
  · refine le_of_lin (c := B.h * logPrime p * B.nuHi * (F.ρ * B.mass)) fun t ht => ?_
    have h2 := (hmem t ht).2
    rw [Box.highDepth] at h2
    linarith

private theorem d_le_slots_of_split [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P)
    {B : Box} {ι : Type} [Fintype ι] {A : ι → Box} (part : B.Split A) (u : ℝ) :
    W.d (F.S B u) ≤ ∑ i, W.d (F.S (A i) u) := by
  obtain ⟨p, hp, q, hq, hne⟩ := P.exists_pair
  have hl : B.hi < B.lo + logPrime p := by
    have := B.band.ell_lt_logPrime p; unfold Band.ell at this; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.lo + logPrime p - B.hi) / 0.54)
  obtain ⟨κ, instκ, g, pg, qg⟩ :=
    subdivide_Ioc n hl ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.54)).mp hn).le
  let Y : κ → Box := fun j => ⟨g j, B.h, B.h_nonneg⟩
  let allB : ι ⊕ κ → Box := Sum.elim A Y
  have hper : Box.Period p B.h allB := by
    refine ⟨⟨B.lo, ?_, ?_⟩, fun i => by cases i with | inl i => exact part.thick i | inr _ => rfl⟩
    · rintro (i | i) (j | j) ne
      · exact part.part.disj (fun e => ne (congrArg Sum.inl e))
      · exact Or.inl ((part_hi_le part.part i).trans (qg j))
      · exact Or.inr ((part_hi_le part.part j).trans (qg i))
      · exact pg.disj (fun e => ne (congrArg Sum.inr e))
    · ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨i | j, hx⟩
        · exact ⟨(part_lo_ge part.part i).trans_lt hx.1, (hx.2.trans (part_hi_le part.part i)).trans hl.le⟩
        · have : x ∈ Set.Ioc B.hi (B.lo + logPrime p) := by rw [← pg.union_oc]; exact Set.mem_iUnion.mpr ⟨j, hx⟩
          exact ⟨B.lo_lt_hi.trans this.1, this.2⟩
      · intro hx
        by_cases hle : x ≤ B.hi
        · have : x ∈ ⋃ i, (A i).band.oc := by rw [part.part.union_oc]; exact ⟨hx.1, hle⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this; exact ⟨Sum.inl i, hi⟩
        · have : x ∈ ⋃ j, (Y j).band.oc := by rw [pg.union_oc]; exact ⟨lt_of_not_ge hle, hx.2⟩
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp this; exact ⟨Sum.inr j, hj⟩
  have hepi_tail (w : ℝ) (hw : B.h * logPrime p ≤ w) :
      (W.η.arr (F.jointRes B A w)).Epi := by
    let v := W.place p
    have hv : v.Extended := W.extended (some p)
    have hvw : v.weight = 1 := W.place_weight (some p)
    have hred_epi_of_per (d : ℝ) (hd : 0 ≤ d) : (v.redArr d (F.jointRes B A w)).Epi := by
      let T := v.tape d
      have hvRF := h.toRFLaws.valid
      have h0 : (F.joint allB (B.h * logPrime p) * T.id).Epi := swapE (h.period hp hper d hd).2
      let u0 := B.h * logPrime p
      have hrad_iso : ∀ i : ι ⊕ κ, ((F.slot (allB i)).rad q u0 w * T.id).Iso :=
        fun i => swapI (h.other (allB i) hp hq hne hw d hd)
      -- Diag of isos on the stack is epi
      have hdiag_on := stackDiag_on (F.slots allB u0) (F.slots allB w)
        (fun i => (F.slot (allB i)).rad q u0 w)
      have hdiag_epi : (stackDiag (F.slots allB u0) (F.slots allB w)
          (fun i => (F.slot (allB i)).rad q u0 w) * T.id).Epi := by
        let stU := tens (F.slots allB u0) T
        let stW := tens (F.slots allB w) T
        have heq_diag : stackDiag (F.slots allB u0) (F.slots allB w)
            (fun i => (F.slot (allB i)).rad q u0 w) * T.id =
            stackDiag stU stW (fun i => (F.slot (allB i)).rad q u0 w * T.id) := by
          apply total_ext stU
          · exact onR hdiag_on T
          · exact stackDiag_on stU stW _
          · intro i
            unfold stU stW
            change (stackDiag (F.slots allB u0) (F.slots allB w) _ * T.id).comp
              ((F.slots allB u0).inc i * T.id) = _
            rw [← rcomp (((F.slots allB u0).inc_on i).tgt.trans hdiag_on.src.symm),
              stackDiag_inc _ _ (fun j => (hvRF.slot (allB j)).rad q u0 w) i,
              stackDiag_inc _ _ (fun j => onR ((hvRF.slot (allB j)).rad q u0 w) T) i,
              rcomp (((hvRF.slot (allB i)).rad q u0 w).tgt.trans ((F.slots allB w).inc_on i).src.symm)]
            rfl
        rw [heq_diag]
        have hinv_on : (stackDiag stW stU (fun i => ((F.slot (allB i)).rad q u0 w * T.id).inv)).On
            stW.total stU.total := stackDiag_on stW stU _
        refine Arr.epi_of_right_inv (g := stackDiag stW stU
          (fun i => ((F.slot (allB i)).rad q u0 w * T.id).inv)) ?_
        apply total_ext stW
        · exact (stackDiag_on stU stW _).comp hinv_on
        · exact ⟨Ob.src_id _, Ob.tgt_id _⟩
        · intro i
          rw [Arr.comp_assoc,
            stackDiag_inc _ _ (fun j => ⟨(Arr.src_inv _).trans (onR ((hvRF.slot (allB j)).rad q u0 w) T).tgt,
              (Arr.tgt_inv _).trans (onR ((hvRF.slot (allB j)).rad q u0 w) T).src⟩) i,
            ← Arr.comp_assoc, stackDiag_inc _ _ (fun j => onR ((hvRF.slot (allB j)).rad q u0 w) T) i,
            Arr.comp_assoc, iso_comp_inv (hrad_iso i),
            (onR ((hvRF.slot (allB i)).rad q u0 w) T).tgt,
            (stackDiag_on stU stW _).tgt,
            Arr.comp_id (show (stW.inc i).src = (F.slot (allB i)).obj w * T from (stW.inc_on i).src),
            Arr.id_comp (stW.inc_on i).tgt]
      have hcomm : Arr.comp (stackDiag (F.slots allB u0) (F.slots allB w)
          (fun i => (F.slot (allB i)).rad q u0 w)) (F.joint allB u0) =
          Arr.comp (F.joint allB w) (F.tape.rad q u0 w) := by
        unfold Table.joint
        rw [stackDiag_lift (F.slots allB u0) (F.slots allB w)
            (fun i => hvRF.eval (allB i) u0) (fun i => (hvRF.slot (allB i)).rad q u0 w),
          stackLift_comp (F.slots allB w) (hvRF.tape.rad q u0 w) (fun i => hvRF.eval (allB i) w)]
        exact congrArg _ (funext fun i => ((h.eval_hom (allB i)).rad q u0 w).symm)
      have hjw_epi : (F.joint allB w * T.id).Epi := by
        have hcomp := hdiag_epi.comp h0
          ((onR (F.joint_on allB u0) T).tgt.trans (onR hdiag_on T).src.symm)
        rw [← rcomp ((F.joint_on allB u0).tgt.trans hdiag_on.src.symm), hcomm,
          rcomp ((hvRF.tape.rad q u0 w).tgt.trans (F.joint_on allB w).src.symm)] at hcomp
        exact hcomp.of_comp
      -- Project from allB = ι ⊕ κ to A = ι
      let projA := (F.slots A w).lift (F.slots allB w).total (fun i => (F.slots allB w).pr (Sum.inl i))
      have hpa_on : projA.On (F.slots allB w).total (F.slots A w).total := stack_lift_on (F.slots A w) _ _
      have hpa_epi : projA.Epi := by
        let incA := (F.slots allB w).lift (F.slots A w).total
          (fun k => match k with
            | Sum.inl i => (F.slots A w).pr i
            | Sum.inr j => (F.slots A w).total.zero (F.S (Y j) w))
        have hinc_on : ∀ k, (match k with
            | Sum.inl i => (F.slots A w).pr i
            | Sum.inr j => (F.slots A w).total.zero (F.S (Y j) w)).On (F.slots A w).total ((F.slots allB w).part k) := by
          rintro (i | j)
          · exact (F.slots A w).pr_on i
          · exact ⟨rfl, rfl⟩
        refine Arr.epi_of_right_inv (g := incA) ?_
        apply stack_pr_ext (F.slots A w) (hpa_on.comp (stack_lift_on (F.slots allB w) _ _)) ⟨Ob.src_id _, Ob.tgt_id _⟩
        intro i
        rw [← Arr.comp_assoc,
          show Arr.comp ((F.slots A w).pr i) projA = (F.slots allB w).pr (Sum.inl i) from
            project (F.slots A w) _ (fun k => (F.slots allB w).pr_on (Sum.inl k)) i,
          show Arr.comp ((F.slots allB w).pr (Sum.inl i)) incA = (F.slots A w).pr i from
            project (F.slots allB w) _ hinc_on (Sum.inl i),
          Arr.comp_id ((F.slots A w).pr_on i).src]
      have hja_eq : projA.comp (F.joint allB w) = F.joint A w := by
        apply stack_pr_ext (F.slots A w) (hpa_on.comp (F.joint_on allB w)) (F.joint_on A w)
        intro i
        rw [← Arr.comp_assoc,
          show Arr.comp ((F.slots A w).pr i) projA = (F.slots allB w).pr (Sum.inl i) from
            project (F.slots A w) _ (fun k => (F.slots allB w).pr_on (Sum.inl k)) i,
          show Arr.comp ((F.slots allB w).pr (Sum.inl i)) (F.joint allB w) = F.eval (A i) w from
            project (F.slots allB w) _ (fun k => hvRF.eval (allB k) w) (Sum.inl i),
          show Arr.comp ((F.slots A w).pr i) (F.joint A w) = F.eval (A i) w from
            project (F.slots A w) _ (fun k => hvRF.eval (A k) w) i]
      have hja_epi : (F.joint A w * T.id).Epi := by
        have := (RightExact.epi T hpa_epi).comp hjw_epi
          ((onR (F.joint_on allB w) T).tgt.trans (onR hpa_on T).src.symm)
        rwa [← rcomp ((F.joint_on allB w).tgt.trans hpa_on.src.symm), hja_eq] at this
      have hres_eq : (F.jointRes B A w).comp (F.eval B w) = F.joint A w := by
        apply stack_pr_ext (F.slots A w) ((F.jointRes_on B A w).comp (hvRF.eval B w)) (F.joint_on A w)
        intro i
        rw [← Arr.comp_assoc,
          show Arr.comp ((F.slots A w).pr i) (F.jointRes B A w) = F.res B (A i) w from
            project (F.slots A w) _ (fun k => hvRF.res B (A k) w) i,
          h.res_eval ⟨⟨part_lo_ge part.part i, part_hi_le part.part i⟩, (part.thick i).le⟩ w,
          show Arr.comp ((F.slots A w).pr i) (F.joint A w) = F.eval (A i) w from
            project (F.slots A w) _ (fun k => hvRF.eval (A k) w) i]
      rw [← hres_eq, rcomp ((hvRF.eval B w).tgt.trans (F.jointRes_on B A w).src.symm)] at hja_epi
      exact swapE hja_epi.of_comp
    -- Deduce generic epi from `redArr 1` epi using `W.extended`
    have h1 := hred_epi_of_per 1 zero_le_one
    have hon := F.jointRes_on B A w
    have hsrcB : W.Bundle (F.S B w) := h.bundle_S B w
    have htgtB : W.Bundle (F.slots A w).total := by
      have : ∀ i, W.Bundle (F.S (A i) w) := fun i => h.bundle_S (A i) w
      exact bunStack (F.slots A w) this
    have him_le : (v.redArr 1 (F.jointRes B A w)).im ≤
        v.spec 1 (F.slots A w).total (W.η.arr (F.jointRes B A w)).im := by
      have hY_le : (W.η.arr (F.jointRes B A w)).im ≤ (W.η.ob (F.slots A w).total).full :=
        (Arr.im_le_full _).trans_eq (by rw [(arr_on W.η _).tgt, hon.tgt])
      have hmap := hv.map_spec zero_le_one
        ⟨hsrcB, le_rfl⟩ ⟨htgtB, hY_le⟩ hon
        (show (W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full ≤ _ by
          have hs_eq : (W.η.ob (F.S B w)).full = (W.η.arr (F.jointRes B A w)).src.full := by
            rw [(arr_on W.η _).src, hon.src]
          rw [hs_eq]; exact le_rfl)
      have hsf : v.spec 1 (F.S B w) (W.η.ob (F.S B w)).full = (v.red 1 (F.S B w)).full := by
        rw [v.spec_reg zero_le_one (reg_full' hsrcB)]
        have hsat_f : W.sat (F.S B w) (W.η.ob (F.S B w)).full = (F.S B w).full :=
          le_antisymm (sat_spec (reg_full' hsrcB)).1.le (by
            have hq := (sat_spec (reg_full' hsrcB)).1.bundle
            have h0 : W.η.cut (((F.S B w).proj (W.sat (F.S B w) (W.η.ob (F.S B w)).full)).im) = ⊥ := by
              rw [cutIm]
              have hepi_q : (W.η.arr ((F.S B w).proj (W.sat (F.S B w) (W.η.ob (F.S B w)).full))).Epi :=
                epiGen (Ob.epi_proj (F.S B w) _)
              rw [show (W.η.arr ((F.S B w).proj (W.sat (F.S B w) (W.η.ob (F.S B w)).full))).im = _ from hepi_q,
                (arr_on W.η _).tgt, Ob.tgt_proj, ← cut_full W.η (all _)]
              have hr := rankQuot W (F.S B w) (sat_spec (reg_full' hsrcB)).1.le
              rw [(sat_spec (reg_full' hsrcB)).2] at hr
              exact cut_eq_bot_of_len (by
                change len (W.η.cut _) = 0; rw [cut_full W.η (all _)]
                change W.r ((F.S B w).quot _) = 0
                have hr' : W.r ((F.S B w).quot (W.sat (F.S B w) (W.η.ob (F.S B w)).full)) + W.r (F.S B w) = W.r (F.S B w) := hr
                linarith)
            have hle_k := (Arr.map_eq_bot_iff (by rw [Ob.src_proj])).mp
              ((W.bundle_iff _).mp hq (Arr.im_le_full _) h0)
            rwa [Ob.src_proj, Ob.ker_proj (sat_spec (reg_full' hsrcB)).1.le] at hle_k)
        rw [hsat_f]; exact (Sheet.Rectangle.full_mul (v.tape 1) (F.S B w)).symm
      rw [hsf] at hmap
      have hsrc_r : (v.redArr 1 (F.jointRes B A w)).src = v.red 1 (F.S B w) := by
        rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, hon.src]; rfl
      change (v.redArr 1 (F.jointRes B A w)).map (v.redArr 1 (F.jointRes B A w)).src.full ≤ _
      rw [hsrc_r]; exact hmap
    have heq_im : (v.redArr 1 (F.jointRes B A w)).im = (v.red 1 (F.slots A w).total).full := by
      have htgt_r : (v.redArr 1 (F.jointRes B A w)).tgt = v.red 1 (F.slots A w).total := by
        rw [Coh.Place.redArr, Tensor.tgt_mul, Ob.tgt_id, hon.tgt]; rfl
      exact h1.trans (congrArg Ob.full htgt_r)
    have hY_le : (W.η.arr (F.jointRes B A w)).im ≤ (W.η.ob (F.slots A w).total).full :=
      (Arr.im_le_full _).trans_eq (by rw [(arr_on W.η _).tgt, hon.tgt])
    have hchg := tor_charge_le (torL (tape_r v zero_le_one) (F.slots A w).total)
      (heq_im ▸ him_le) (hv.spec_le zero_le_one ⟨htgtB, hY_le⟩)
    rw [hv.charge_spec zero_le_one ⟨htgtB, hY_le⟩, hvw, one_mul, one_mul,
      show W.charge (v.red 1 (F.slots A w).total).full = W.r (F.slots A w).total by
        change W.d (v.tape 1 * (F.slots A w).total) = W.r (F.slots A w).total
        rw [Coh.Place.tape, degL (tape_r v zero_le_one) htgtB, tape_d v zero_le_one, hvw, one_mul, one_mul]] at hchg
    exact eq_of_le_of_len_eq (Arr.im_le_full _)
      (le_antisymm (len_mono (Arr.im_le_full _))
        (by rw [(arr_on W.η _).tgt, hon.tgt]; exact hchg))
  -- Pull back to u ≤ w
  let w := max u (B.h * logPrime p)
  have huw : u ≤ w := le_max_left ..
  have hrad_epi_u : (W.η.arr (F.jointRes B A u)).Epi := by
    have hsq : Arr.comp (stackDiag (F.slots A u) (F.slots A w) (fun i => (F.slot (A i)).rad q u w))
        (F.jointRes B A u) = Arr.comp (F.jointRes B A w) ((F.slot B).rad q u w) := by
      unfold Table.jointRes
      rw [stackDiag_lift (F.slots A u) (F.slots A w)
          (fun i => h.toRFLaws.valid.res B (A i) u) (fun i => (h.toRFLaws.valid.slot (A i)).rad q u w),
        stackLift_comp (F.slots A w) ((h.toRFLaws.valid.slot B).rad q u w)
          (fun i => h.toRFLaws.valid.res B (A i) w)]
      exact congrArg _ (funext fun i => ((h.res_hom B (A i)).rad q u w).symm)
    have hmono_diag : (W.η.arr (stackDiag (F.slots A u) (F.slots A w)
        (fun i => (F.slot (A i)).rad q u w))).Iso := by
      have hvRF := h.toRFLaws.valid
      have hdiag_iso : (((W.place p).tape 1).id * (stackDiag (F.slots A u) (F.slots A w)
          (fun i => (F.slot (A i)).rad q u w))).Iso := by
        have hrad_iso (i : ι) := h.other (A i) hp hq hne huw 1 zero_le_one
        exact swapI (by
          let T := (W.place p).tape 1
          let stU := tens (F.slots A u) T
          let stW := tens (F.slots A w) T
          have hdg := stackDiag_on (F.slots A u) (F.slots A w) (fun i => (F.slot (A i)).rad q u w)
          have hinv_d : (stackDiag stW stU (fun i => ((F.slot (A i)).rad q u w * T.id).inv)).On
              stW.total stU.total := stackDiag_on stW stU _
          have heq_d : stackDiag (F.slots A u) (F.slots A w) (fun i => (F.slot (A i)).rad q u w) * T.id =
              stackDiag stU stW (fun i => (F.slot (A i)).rad q u w * T.id) := by
            apply total_ext stU (onR hdg T) (stackDiag_on stU stW _)
            intro i
            unfold stU stW
            change (stackDiag (F.slots A u) (F.slots A w) _ * T.id).comp
              ((F.slots A u).inc i * T.id) = _
            rw [← rcomp (((F.slots A u).inc_on i).tgt.trans hdg.src.symm),
              stackDiag_inc _ _ (fun j => (hvRF.slot (A j)).rad q u w) i,
              stackDiag_inc _ _ (fun j => onR ((hvRF.slot (A j)).rad q u w) T) i,
              rcomp (((hvRF.slot (A i)).rad q u w).tgt.trans ((F.slots A w).inc_on i).src.symm)]
            rfl
          rw [heq_d]
          refine ⟨Arr.mono_of_left_inv (g := stackDiag stW stU (fun i => ((F.slot (A i)).rad q u w * T.id).inv)) ?_,
                  Arr.epi_of_right_inv (g := stackDiag stW stU (fun i => ((F.slot (A i)).rad q u w * T.id).inv)) ?_⟩
          · apply total_ext stU (hinv_d.comp (stackDiag_on stU stW _)) ⟨Ob.src_id _, Ob.tgt_id _⟩
            intro i
            rw [Arr.comp_assoc, stackDiag_inc _ _ (fun j => onR ((hvRF.slot (A j)).rad q u w) T) i,
              ← Arr.comp_assoc,
              stackDiag_inc _ _ (fun j => ⟨(Arr.src_inv _).trans (onR ((hvRF.slot (A j)).rad q u w) T).tgt,
                (Arr.tgt_inv _).trans (onR ((hvRF.slot (A j)).rad q u w) T).src⟩) i,
              Arr.comp_assoc, iso_inv_comp (swapI (hrad_iso i)),
              (onR ((hvRF.slot (A i)).rad q u w) T).src,
              Arr.comp_id (show (stU.inc i).src = (F.slot (A i)).obj u * T from (stU.inc_on i).src),
              Arr.id_comp (stU.inc_on i).tgt]
          · apply total_ext stW ((stackDiag_on stU stW _).comp hinv_d) ⟨Ob.src_id _, Ob.tgt_id _⟩
            intro i
            rw [Arr.comp_assoc,
              stackDiag_inc _ _ (fun j => ⟨(Arr.src_inv _).trans (onR ((hvRF.slot (A j)).rad q u w) T).tgt,
                (Arr.tgt_inv _).trans (onR ((hvRF.slot (A j)).rad q u w) T).src⟩) i,
              ← Arr.comp_assoc, stackDiag_inc _ _ (fun j => onR ((hvRF.slot (A j)).rad q u w) T) i,
              Arr.comp_assoc, iso_comp_inv (swapI (hrad_iso i)),
              (onR ((hvRF.slot (A i)).rad q u w) T).tgt,
              Arr.comp_id (show (stW.inc i).src = (F.slot (A i)).obj w * T from (stW.inc_on i).src),
              Arr.id_comp (stW.inc_on i).tgt])
      exact genericOfRed (by exact stackDiag_on ..) (bunStack _ fun i => h.bundle_S (A i) u)
        (bunStack _ fun i => h.bundle_S (A i) w) hdiag_iso
    have hB_iso : (W.η.arr ((F.slot B).rad q u w)).Iso :=
      genericOfRed ((h.toRFLaws.valid.slot B).rad q u w) (h.bundle_S B u) (h.bundle_S B w)
        (h.other B hp hq hne huw 1 zero_le_one)
    have hc := congrArg W.η.arr hsq
    rw [W.η.arr_comp' _ _ ((F.jointRes_on B A u).tgt.trans (stackDiag_on ..).src.symm) (all _) (all _) (all _),
        W.η.arr_comp' _ _ (((h.toRFLaws.valid.slot B).rad q u w).tgt.trans (F.jointRes_on B A w).src.symm)
          (all _) (all _) (all _)] at hc
    have hepi := (hepi_tail w (le_max_right ..)).comp hB_iso.2
      ((arr_on W.η _).tgt.trans (by rw [(arr_on W.η _).src, ((h.toRFLaws.valid.slot B).rad q u w).tgt, (F.jointRes_on B A w).src]))
    rw [← hc] at hepi
    have hinv_e := (iso_inv_iso hmono_diag).2.comp hepi
      (by rw [Arr.tgt_comp, Arr.src_inv])
    have h1 := iso_inv_comp hmono_diag
    rw [← Arr.comp_assoc, h1, Arr.id_comp (by rw [(arr_on W.η _).tgt, (arr_on W.η _).src, (F.jointRes_on B A u).tgt, (stackDiag_on ..).src])] at hinv_e
    exact hinv_e
  have hsum_mass : ∑ i, (A i).mass = B.mass := by
    simp_rw [Box.mass, part.thick, ← Finset.mul_sum]
    congr 1; exact part_sum_ell B.lo_lt_hi.le part.part
  have hrk_eq : W.r (F.S B u) = W.r (F.slots A u).total := by
    rw [h.rank_S, stackRank (F.slots A u)]
    change F.ρ * B.mass = ∑ i, W.r (F.S (A i) u)
    rw [Finset.sum_congr rfl fun i _ => h.rank_S (A i) u, ← Finset.mul_sum, hsum_mass]
  have hiso_u : (W.η.arr (F.jointRes B A u)).Iso :=
    hrad_epi_u.iso_of_le (by
      rw [(arr_on W.η _).src, (arr_on W.η _).tgt, (F.jointRes_on B A u).src, (F.jointRes_on B A u).tgt]
      exact hrk_eq.le)
  have hdim_u := d_im_of_isogeny ⟨h.bundle_S B u, bunStack _ fun i => h.bundle_S (A i) u,
    F.jointRes_on B A u, hiso_u⟩
  have hd_le : W.d (F.S B u) ≤ W.d (F.slots A u).total := by
    rw [← hdim_u]
    exact chargeLeOfCut W ((F.jointRes_on B A u).tgt ▸ (F.jointRes B A u).im_le_full) le_rfl (by
      rw [cutIm, hiso_u.2, (arr_on W.η _).tgt, (F.jointRes_on B A u).tgt, cut_full W.η (all _)])
  exact hd_le.trans_eq (stackDeg (F.slots A u))

private lemma band_subdivision_uniform (I : Band) {n : ℕ} (hn : 0 < n) :
    ∃ (g : Fin n → Band), I.Subdivision g ∧
      ∀ k : Fin n, (g k).ell = I.ell / n ∧ (g k).lo = I.lo + k.val * (I.ell / n) ∧
        (g k).hi = I.lo + (k.val + 1) * (I.ell / n) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδpos : 0 < I.ell / n := div_pos I.ell_pos hnpos
  have hδle : I.ell / n ≤ 0.54 := (div_le_self I.ell_pos.le (by exact_mod_cast hn)).trans I.ell_le
  let g (k : Fin n) : Band := Band.ofEll (I.lo + k.val * (I.ell / n)) (I.ell / n) hδpos hδle
  refine ⟨g, ⟨?_, ?_⟩, fun k => ⟨Band.ell_ofEll .., rfl, by simp [g, add_mul, add_assoc]⟩⟩
  · intro i j hij
    rw [Band.Disj]
    rcases lt_or_gt_of_ne hij with h | h
    · left; change I.lo + (i.val : ℝ) * _ + _ ≤ I.lo + (j.val : ℝ) * _
      have : (i.val + 1 : ℝ) ≤ j.val := by exact_mod_cast h
      nlinarith
    · right; change I.lo + (j.val : ℝ) * _ + _ ≤ I.lo + (i.val : ℝ) * _
      have : (j.val + 1 : ℝ) ≤ i.val := by exact_mod_cast h
      nlinarith
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i y hy => ?_) ?_
    · unfold Band.oc at hy
      have hi1 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hi2 : (i.val + 1 : ℝ) ≤ n := by exact_mod_cast i.isLt
      have hmul : (n : ℝ) * (I.ell / n) = I.ell := mul_div_cancel₀ _ hnpos.ne'
      change I.lo + i.val * (I.ell / n) < y ∧ y ≤ I.lo + i.val * (I.ell / n) + I.ell / n at hy
      exact ⟨by nlinarith, by change y ≤ I.hi; simp only [Band.ell] at hy hmul; nlinarith⟩
    · intro y hy
      let k_nat := ⌈(y - I.lo) / (I.ell / n)⌉₊ - 1
      have hpos_div : 0 < (y - I.lo) / (I.ell / n) := div_pos (sub_pos.mpr hy.1) hδpos
      have hceil_pos : 0 < ⌈(y - I.lo) / (I.ell / n)⌉₊ := Nat.ceil_pos.mpr hpos_div
      have hceil_le : ⌈(y - I.lo) / (I.ell / n)⌉₊ ≤ n :=
        Nat.ceil_le.mpr <| by
          rw [div_le_iff₀ hδpos, mul_div_cancel₀ _ hnpos.ne']
          change y - I.lo ≤ I.hi - I.lo; linarith [hy.2]
      let k : Fin n := ⟨k_nat, by omega⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      unfold Band.oc
      change I.lo + k_nat * (I.ell / n) < y ∧ y ≤ I.lo + k_nat * (I.ell / n) + I.ell / n
      have hcast : (k_nat : ℝ) + 1 = (⌈(y - I.lo) / (I.ell / n)⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hceil_pos
      have h1 : (k_nat : ℝ) < (y - I.lo) / (I.ell / n) := by
        have := Nat.ceil_lt_add_one hpos_div.le; linarith
      have h2 : (y - I.lo) / (I.ell / n) ≤ (k_nat : ℝ) + 1 := by
        rw [hcast]; exact Nat.le_ceil _
      rw [lt_div_iff₀ hδpos] at h1
      rw [div_le_iff₀ hδpos] at h2
      constructor <;> linarith

private lemma band_dNu_lt_nuHi_mul_ell (I : Band) : I.dNu < I.nuHi * I.ell := by
  have h := Real.add_one_lt_exp (show -I.ell ≠ 0 by linarith [I.ell_pos])
  have h2 : I.nuLo = I.nuHi * Real.exp (-I.ell) := by
    rw [Band.nuLo, Band.nuHi, ← Real.exp_add]; congr 1; simp [Band.ell]
  have hm := mul_lt_mul_of_pos_left h I.nuHi_pos
  rw [← h2] at hm
  unfold Band.dNu; linarith

private theorem slot_speed_eq [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P) (B : Box) :
    W.d (F.S B 1) - W.d (F.S B 0) = F.ρ * B.vol := by
  set sp := W.d (F.S B 1) - W.d (F.S B 0)
  have hsplit (n : ℕ) (hn : 0 < n) :
      ∃ g : Fin n → Band, B.band.Subdivision g ∧
        (∀ k : Fin n, (g k).ell = B.ell / n ∧ (g k).lo = B.lo + k.val * (B.ell / n) ∧
          (g k).hi = B.lo + (k.val + 1) * (B.ell / n)) ∧
        sp = ∑ k : Fin n, (W.d (F.S (B.withBand (g k)) 1) - W.d (F.S (B.withBand (g k)) 0)) := by
    obtain ⟨g, pg, hinfo⟩ := band_subdivision_uniform B.band hn
    let A k := B.withBand (g k)
    have hsp : B.Split A := ⟨pg, fun _ => rfl⟩
    refine ⟨g, pg, hinfo, ?_⟩
    exact (slot_hasRate h B).eq_of_le
      (HasRate.sum Finset.univ fun k _ => slot_hasRate h (A k))
      fun u => d_le_slots_of_split h hsp u
  have hsum_dNu {n : ℕ} (hn : 0 < n) {g : Fin n → Band}
      (hinfo : ∀ k : Fin n, (g k).ell = B.ell / n ∧ (g k).lo = B.lo + k.val * (B.ell / n) ∧
        (g k).hi = B.lo + (k.val + 1) * (B.ell / n)) :
      ∑ k : Fin n, (g k).dNu = B.dNu := by
    let f (m : ℕ) : ℝ := Real.exp (B.lo + m * (B.ell / n))
    have hterm (k : Fin n) : (g k).dNu = f (k.val + 1) - f k.val := by
      unfold Band.dNu Band.nuHi Band.nuLo
      rw [(hinfo k).2.2, (hinfo k).2.1]
      dsimp [f]; push_cast; rfl
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun m => f (m + 1) - f m) n, Finset.sum_range_sub]
    dsimp [f, Band.dNu, Band.nuHi, Band.nuLo]
    rw [Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    congr 2; simp [Band.ell]
  have habs_le (n : ℕ) (hn : 0 < n) : |sp - F.ρ * B.vol| ≤ F.ρ * B.h * B.dNu * (B.ell / n) := by
    obtain ⟨g, _, hinfo, hsp⟩ := hsplit n hn
    have hlen (k : Fin n) := (hinfo k).1
    let c := F.ρ * B.h
    have hc : 0 ≤ c := mul_nonneg (nonnegR F) B.h_nonneg
    have hlo_k (k : Fin n) : c * ((g k).nuLo * (g k).ell) ≤
        W.d (F.S (B.withBand (g k)) 1) - W.d (F.S (B.withBand (g k)) 0) := by
      have := (slot_speed_mem h (B.withBand (g k))).1
      change (g k).nuLo * (F.ρ * (B.h * (g k).ell)) ≤ _ at this
      linarith
    have hhi_k (k : Fin n) :
        W.d (F.S (B.withBand (g k)) 1) - W.d (F.S (B.withBand (g k)) 0) ≤
        c * ((g k).nuHi * (g k).ell) := by
      have := (slot_speed_mem h (B.withBand (g k))).2
      change _ ≤ (g k).nuHi * (F.ρ * (B.h * (g k).ell)) at this
      linarith
    have hsum_lo : c * ∑ k : Fin n, (g k).nuLo * (g k).ell ≤ sp := by
      rw [hsp, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hlo_k k
    have hsum_hi : sp ≤ c * ∑ k : Fin n, (g k).nuHi * (g k).ell := by
      rw [hsp, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hhi_k k
    have hd_lo : c * ∑ k : Fin n, (g k).nuLo * (g k).ell ≤ F.ρ * B.vol := by
      rw [show F.ρ * B.vol = c * B.dNu by unfold Box.vol; dsimp [c]; ring, ← hsum_dNu hn hinfo]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => (g k).nuLo_mul_ell_lt_dNu.le) hc
    have hd_hi : F.ρ * B.vol ≤ c * ∑ k : Fin n, (g k).nuHi * (g k).ell := by
      rw [show F.ρ * B.vol = c * B.dNu by unfold Box.vol; dsimp [c]; ring, ← hsum_dNu hn hinfo]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => (band_dNu_lt_nuHi_mul_ell (g k)).le) hc
    have hdiff : c * ∑ k : Fin n, (g k).nuHi * (g k).ell - c * ∑ k : Fin n, (g k).nuLo * (g k).ell =
        c * B.dNu * (B.ell / n) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have : ∀ k : Fin n, (g k).nuHi * (g k).ell - (g k).nuLo * (g k).ell = (g k).dNu * (B.ell / n) := by
        intro k; rw [hlen k]; unfold Band.dNu; ring
      simp_rw [this, ← Finset.sum_mul, hsum_dNu hn hinfo]; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hzero : |sp - F.ρ * B.vol| ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (F.ρ * B.h * B.dNu * B.ell / |sp - F.ρ * B.vol|)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by
      subst h0; norm_num at hn
      have : 0 ≤ F.ρ * B.h * B.dNu * B.ell / |sp - F.ρ * B.vol| := by
        have := nonnegR F; have := B.h_nonneg; have := B.dNu_pos.le; have := B.ell_pos.le; positivity
      linarith
    have h1 := habs_le n hn_pos
    have h2 : F.ρ * B.h * B.dNu * (B.ell / n) < |sp - F.ρ * B.vol| := by
      rw [show F.ρ * B.h * B.dNu * (B.ell / n) = (F.ρ * B.h * B.dNu * B.ell) / n by ring]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have := (div_lt_iff₀ hpos).mp hn
      linarith
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

theorem provideSlotAffine : SlotAffine where
  slope {W} _ {P} {F} h B u v := by
    rw [slot_hasRate h B u v, slot_speed_eq h B]

end Conjectures.Bsd.C04RTheorySlotAffine
