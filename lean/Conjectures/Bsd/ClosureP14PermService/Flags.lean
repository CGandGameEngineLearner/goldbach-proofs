import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext2
import Conjectures.Bsd.ClosureExportRadcomCatStackB
import Conjectures.Bsd.ClosureExportRadcomC03ext5e

noncomputable section

/- Construct flags on products and direct sums, and control their widths under transport. -/

section P14FlagProducts

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L : Type*} [RankLat L] {a b : L}

instance : ValLat (Iic a) where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance : RankLat (Iic a) where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := isClosed_Iic.completeSpace_coe

lemma len_Iic (x : Iic a) : len x = len (x : L) := rfl
lemma gap_Iic (x y : Iic a) : gap x y = gap (x : L) y := rfl
lemma total_Iic : total (Iic a) = len a := rfl

lemma interval_len_val (a x y : L) :
    len (x ⊓ y) - len a + (len (x ⊔ y) - len a) = len x - len a + (len y - len a) := by
  rw [sub_add_sub_comm, len_val, ← sub_add_sub_comm]

instance : ValLat (Ici a) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := interval_len_val a x y

instance : ValLat (Icc a b) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := interval_len_val a x y

lemma len_Ici (x : Ici a) : len x = len (x : L) - len a := rfl
lemma len_Icc (x : Icc a b) : len x = len (x : L) - len a := rfl

lemma gap_Ici (x y : Ici a) : gap x y = gap (x : L) y :=
  sub_sub_sub_cancel_right ..
lemma gap_Icc (x y : Icc a b) : gap x y = gap (x : L) y :=
  sub_sub_sub_cancel_right ..

instance : RankLat (Ici a) :=
  letI : CompleteSpace (Ici a) := isClosed_Ici.completeSpace_coe
  RankLat.of (Ici a) (sub_self _) fun x y => by
    rw [Subtype.dist_eq, dist_eq_d1, d1, d1, gap_Ici, gap_Ici]

instance [Fact (a ≤ b)] : RankLat (Icc a b) where
  len_bot := sub_self _
  dist_eq_d1 x y := by rw [Subtype.dist_eq, dist_eq_d1, d1, d1, gap_Icc, gap_Icc]
  strict := ⟨fun _ _ h => (sub_lt_sub_iff_right _).mpr (strictMono_len (L := L) h)⟩
  complete := isClosed_Icc.completeSpace_coe

lemma total_Ici : total (Ici a) = total L - len a := rfl
lemma total_Icc [Fact (a ≤ b)] : total (Icc a b) = len b - len a := rfl

end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {ι : Type*}

def WProd (L : ι → Type*) (_w : ι → {r : ℝ // 0 < r}) : Type _ := ∀ i, L i

namespace WProd

variable {L : ι → Type*} {w : ι → {r : ℝ // 0 < r}}

def mk (f : ∀ i, L i) : WProd L w := f

@[simp] lemma mk_apply (f : ∀ i, L i) (i : ι) : (mk f : WProd L w) i = f i := rfl

lemma ext {x y : WProd L w} (h : ∀ i, x i = y i) : x = y :=
  congrArg mk (funext h)

variable [∀ i, RankLat (L i)]

instance : CompleteLattice (WProd L w) :=
  inferInstanceAs (CompleteLattice (∀ i, L i))

lemma le_iff (x y : WProd L w) : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

@[simp] lemma bot_apply (i : ι) : (⊥ : WProd L w) i = ⊥ := rfl
@[simp] lemma top_apply (i : ι) : (⊤ : WProd L w) i = ⊤ := rfl

@[simp] lemma inf_apply (x y : WProd L w) (i : ι) : (x ⊓ y) i = x i ⊓ y i := rfl
@[simp] lemma sup_apply (x y : WProd L w) (i : ι) : (x ⊔ y) i = x i ⊔ y i := rfl

variable [Fintype ι]

instance : ValLat (WProd L w) where
  len x := ∑ i, (w i).1 * len (x i)
  len_mono _ _ h := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (len_mono (h i)) (w i).2.le
  len_val x y := by
    simp only [inf_apply, sup_apply, ← Finset.sum_add_distrib, ← mul_add, len_val]

lemma len_eq (x : WProd L w) : len x = ∑ i, (w i).1 * len (x i) := rfl

lemma gap_eq (x y : WProd L w) :
    gap x y = ∑ i, (w i).1 * gap (x i) (y i) := by
  simp [gap, len_eq, mul_sub, Finset.sum_sub_distrib]

instance : Strict (WProd L w) where
  strictMono_len := by
    intro x y h
    rw [len_eq, len_eq]
    have : ∃ i, ¬ y i ≤ x i := not_forall.mp h.not_ge
    obtain ⟨i,hi⟩ := this
    exact Finset.sum_lt_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (len_mono (h.le j)) (w j).2.le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (strictMono_len (lt_of_le_not_ge (h.le i) hi)) (w i).2⟩

instance : MetricSpace (WProd L w) := rankMetric _

lemma dist_eq (x y : WProd L w) :
    dist x y = ∑ i, (w i).1 * dist (x i) (y i) := by
  change d1 x y = _
  simp only [dist_eq_d1, d1, gap_eq, mul_add, Finset.sum_add_distrib]

lemma uniformContinuous_apply (i : ι) :
    UniformContinuous (fun x : WProd L w => x i) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨_, mul_pos (w i).2 hε, ?_⟩
  intro x y h
  rw [dist_eq] at h
  exact (mul_lt_mul_iff_right₀ (w i).2).mp ((Finset.single_le_sum (fun j _ =>
    mul_nonneg (w j).2.le (dist_nonneg (x := x j) (y := y j))) (Finset.mem_univ i)).trans_lt h)

lemma tendsto_iff {α : Type*} {f : α → WProd L w} {p : Filter α} {x : WProd L w} :
    Tendsto f p (𝓝 x) ↔ ∀ i, Tendsto (fun a => f a i) p (𝓝 (x i)) := by
  refine ⟨fun h i => ((uniformContinuous_apply i).continuous.tendsto _).comp h, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (w i).1)

instance : RankLat (WProd L w) where
  len_bot := by simp [len_eq]
  dist_eq_d1 _ _ := rfl
  strict := inferInstance
  complete := by
    constructor
    intro p hp
    have := hp.1
    choose x h using fun i => cauchy_iff_exists_le_nhds.mp
      (hp.map (uniformContinuous_apply i))
    exact ⟨mk x, tendsto_id'.mp (tendsto_iff.mpr h)⟩

lemma total_eq : total (WProd L w) = ∑ i, (w i).1 * total (L i) := rfl

end WProd
end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Blocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace Blocks
variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]
variable (b : Blocks L ι)

def glue (A : ι → L) : L := ⨆ i, b.block i ⊓ A i

def Split (A : L) : Prop := b.glue (fun _ => A) = A

lemma len_iSup {A : ι → L} (h : ∀ i, A i ≤ b.block i) :
    len (⨆ i, A i) = ∑ i, len (A i) := by
  have hb : redundancy Finset.univ b.block = 0 := by
    simp [redundancy, Finset.sup_eq_iSup, b.mass, b.cover]
  have ha : redundancy Finset.univ A = 0 :=
    le_antisymm ((redundancy_mono (fun i _ => h i)).trans_eq hb) (redundancy_nonneg ..)
  symm
  simpa [redundancy, sub_eq_zero, Finset.sup_eq_iSup] using ha

lemma len_glue (A : ι → L) : len (b.glue A) = ∑ i, len (b.block i ⊓ A i) :=
  b.len_iSup (fun _ => inf_le_left)

lemma iSup_inf {A B : ι → L} (ha : ∀ i, A i ≤ b.block i) (hb : ∀ i, B i ≤ b.block i) :
    (⨆ i, A i) ⊓ (⨆ i, B i) = ⨆ i, A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le (fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i)))
  have hs : (⨆ i, A i) ⊔ (⨆ i, B i) = ⨆ i, A i ⊔ B i := by rw [iSup_sup_eq]
  have h := len_val (⨆ i, A i) (⨆ i, B i)
  rw [hs, b.len_iSup (fun i => sup_le (ha i) (hb i)), b.len_iSup ha, b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i, len (A i ⊔ B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

@[simp] lemma block_inf_glue (A : ι → L) (i : ι) :
    b.block i ⊓ b.glue A = b.block i ⊓ A i := by
  classical
  let B (j : ι) := if j = i then b.block j else ⊥
  have hj (j : ι) : B j ≤ b.block j := by dsimp [B]; split <;> simp
  have hi : B i = b.block i := ite_eq_left rfl
  have hs : (⨆ j, B j) = b.block i := by
    refine le_antisymm (iSup_le fun j => ?_) (le_trans hi.symm.le (le_iSup _ i))
    by_cases j = i <;> simp [B, *]
  unfold glue
  conv_lhs => lhs; rw [← hs]
  rw [b.iSup_inf hj (by exact fun _ => inf_le_left)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · by_cases j = i <;> simp [B, *]
  · simp [hi]

lemma glue_le_iff {A : ι → L} {X : L} :
    b.glue A ≤ X ↔ ∀ i, b.block i ⊓ A i ≤ b.block i ⊓ X := by simp [glue]

lemma glue_le {A : ι → L} {X : L} (h : ∀ i, b.block i ⊓ A i ≤ X) : b.glue A ≤ X := iSup_le h

lemma glue_le_glue {A B : ι → L} (h : ∀ i, b.block i ⊓ A i ≤ b.block i ⊓ B i) :
    b.glue A ≤ b.glue B :=
  b.glue_le_iff.mpr fun i => by simpa using h i

lemma mono_glue : Monotone b.glue := fun _ _ h => b.glue_le_glue fun i => inf_le_inf_left _ (h i)

lemma split_glue (A : ι → L) : b.Split (b.glue A) := by
  change (⨆ i, b.block i ⊓ b.glue A) = _
  simp only [block_inf_glue]; rfl

lemma split_of_le {A : L} {i : ι} (h : A ≤ b.block i) : b.Split A := by
  refine le_antisymm (b.glue_le fun _ => inf_le_right) ?_
  unfold glue
  exact le_iSup_of_le i (le_inf h le_rfl)

@[simp] lemma split_bot : b.Split ⊥ := by simp [Split, glue]
@[simp] lemma split_top : b.Split ⊤ := by simp [Split, glue, b.cover]
@[simp] lemma split_block (i : ι) : b.Split (b.block i) := b.split_of_le le_rfl

lemma glue_inf (A B : ι → L) :
    b.glue A ⊓ b.glue B = b.glue (fun i => A i ⊓ B i) := by
  unfold glue
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  dsimp; ac_rfl

namespace Split
variable {b} {X Y : L}

lemma le_iff (hx : b.Split X) : X ≤ Y ↔ ∀ i, b.block i ⊓ X ≤ b.block i ⊓ Y := by
  conv_lhs => rw [← hx]
  exact b.glue_le_iff

lemma ext (hx : b.Split X) (hy : b.Split Y) (h : ∀ i, b.block i ⊓ X = b.block i ⊓ Y) : X = Y :=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma len_eq (hx : b.Split X) : len X = ∑ i, len (b.block i ⊓ X) :=
  (congrArg len hx).symm.trans (b.len_glue _)

lemma inf (hx : b.Split X) (hy : b.Split Y) : b.Split (X ⊓ Y) := by
  rw [← hx, ← hy, glue_inf]; apply split_glue

lemma sup (hx : b.Split X) (hy : b.Split Y) : b.Split (X ⊔ Y) :=
  le_antisymm (b.glue_le fun _ => inf_le_right)
    (sup_le (hx.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_left)
      (hy.le_iff.mpr fun i => by rw [block_inf_glue]; gcongr; exact le_sup_right))

lemma iSup {α : Sort*} {f : α → L} (h : ∀ j, b.Split (f j)) : b.Split (⨆ j, f j) :=
  le_antisymm (b.glue_le fun _ => inf_le_right) (iSup_le fun j =>
    (h j).le_iff.mpr fun i => by rw [block_inf_glue]; exact inf_le_inf_left _ (le_iSup _ _))

lemma block_inf_iSup {α : Sort*} {f : α → L} (h : ∀ j, b.Split (f j)) (i : ι) :
    b.block i ⊓ (⨆ j, f j) = ⨆ j, b.block i ⊓ f j := by
  have hle : (⨆ j, f j) ≤ b.glue fun i => ⨆ j, b.block i ⊓ f j :=
    iSup_le fun j => (h j).le_iff.mpr fun i => by
      rw [block_inf_glue]; exact le_inf inf_le_left (le_iSup_of_le j le_rfl)
  apply le_antisymm
  · refine (inf_le_inf_left _ hle).trans ?_
    rw [block_inf_glue]; exact inf_le_right
  · exact iSup_le fun j => inf_le_inf_left _ (le_iSup _ j)

lemma block_inf_sup (hx : b.Split X) (hy : b.Split Y) (i : ι) :
    b.block i ⊓ (X ⊔ Y) = b.block i ⊓ X ⊔ b.block i ⊓ Y := by
  have h : ∀ j : Bool, b.Split (cond j X Y) := by rintro (_|_) <;> assumption
  simpa [iSup_bool_eq] using block_inf_iSup h i

lemma gap_eq (hx : b.Split X) (hy : b.Split Y) :
    gap X Y = ∑ i, gap (b.block i ⊓ X) (b.block i ⊓ Y) := by
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_eq, hx.len_eq, (hx.inf hy).len_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_eq]; ac_rfl

end Split

lemma split_iff_len (A : L) : b.Split A ↔ len A = ∑ i, len (b.block i ⊓ A) := by
  refine ⟨Split.len_eq, fun h => ?_⟩
  exact eq_of_len_eq (b.glue_le fun _ => inf_le_right) ((b.len_glue _).trans h.symm)

lemma isClosed_split : IsClosed {A | b.Split A} := by
  simp_rw [split_iff_len]
  apply isClosed_eq continuous_len
  exact continuous_finsetSum _ fun i _ => continuous_len.comp (continuous_const.inf continuous_id)

def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

lemma block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

lemma mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr
  intro i
  by_cases h : i ∈ s <;> simp [h]

@[simp] lemma mask_empty : b.mask ∅ = ⊥ := by simp [mask]
@[simp] lemma mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]

lemma split_mask (s : Set ι) : b.Split (b.mask s) := by classical rw [mask_eq_glue]; apply split_glue

lemma block_inf_mask (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    b.block i ⊓ b.mask s = if i ∈ s then b.block i else ⊥ := by
  classical
  rw [mask_eq_glue, block_inf_glue]
  by_cases i ∈ s <;> simp [*]

@[simp] lemma mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

lemma mono_mask : Monotone b.mask := fun _ _ h => iSup₂_le fun _ hi => b.block_le_mask (h hi)

lemma mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (b.mono_mask Set.subset_union_left) (b.mono_mask Set.subset_union_right))

lemma mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue_inf]
  congr; funext i
  by_cases i ∈ s <;> by_cases i ∈ t <;> simp [*]

lemma len_mask (s : Set ι) [DecidablePred (· ∈ s)] :
    len (b.mask s) = ∑ i, if i ∈ s then len (b.block i) else 0 := by
  rw [(b.split_mask _).len_eq]
  simp [block_inf_mask, apply_ite len]

lemma mask_inf_split {A : L} (h : b.Split A) (s : Set ι) :
    b.mask s ⊓ A = ⨆ i ∈ s, b.block i ⊓ A := by
  classical
  rw [mask_eq_glue, ← h, glue_inf, h]
  unfold glue
  exact iSup_congr fun i => by by_cases i ∈ s <;> simp [*]

variable {κ : Type*} [Fintype κ]

def coarsen (p : ι → κ) : Blocks L κ where
  block k := b.mask {i | p i = k}
  cover := top_unique (b.cover.ge.trans (iSup_le fun i =>
    le_iSup_of_le (p i) (b.block_le_mask (show p i = p i from rfl))))
  mass := by
    classical
    simp_rw [len_mask]
    rw [Finset.sum_comm]
    simpa using b.mass

@[simp] theorem coarsen_block (p : ι → κ) (k : κ) :
    (b.coarsen p).block k = b.mask {i | p i = k} := rfl

lemma Split.coarsen {b : Blocks L ι} {A : L} (h : b.Split A) (p : ι → κ) :
    (b.coarsen p).Split A := by
  refine le_antisymm ((b.coarsen p).glue_le fun _ => inf_le_right) ?_
  refine h.ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (p i) (inf_le_inf_right _ (b.block_le_mask (show p i = p i from rfl)))

lemma mask_coarsen (p : ι → κ) (s : Set κ) :
    (b.coarsen p).mask s = b.mask (p ⁻¹' s) := by
  apply le_antisymm
  · refine iSup₂_le fun k hk => b.mono_mask ?_
    rintro i (hi : p i = k)
    show p i ∈ s
    exact hi.symm ▸ hk
  · refine iSup₂_le fun i hi => le_trans ?_ ((b.coarsen p).block_le_mask hi)
    exact b.block_le_mask (show p i = p i from rfl)

def joint (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) : Blocks L (ι × κ) where
  block ij := b.block ij.1 ⊓ c.block ij.2
  cover := top_unique (c.cover.ge.trans (iSup_le fun j => (h j).ge.trans
    (b.glue_le fun i => le_iSup_of_le (i,j) le_rfl)))
  mass := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← c.mass]
    exact Finset.sum_congr rfl fun j _ => (h j).len_eq.symm

lemma split_comm (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) (i : ι) :
    c.Split (b.block i) := by
  rw [Split, glue]
  simpa [c.cover, inf_comm] using (Split.block_inf_iSup h i).symm

@[simp] theorem joint_block (c : Blocks L κ) (h : ∀ j, b.Split (c.block j)) (ij : ι × κ) :
    (b.joint c h).block ij = b.block ij.1 ⊓ c.block ij.2 := rfl

lemma split_joint {c : Blocks L κ} {A : L} (h : ∀ j, b.Split (c.block j))
    (hb : b.Split A) (hc : c.Split A) : (b.joint c h).Split A := by
  refine le_antisymm ((b.joint c h).glue_le fun _ => inf_le_right) ?_
  refine hc.ge.trans (c.glue_le fun j => ?_)
  refine ((h j).inf hb).ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (i,j) (inf_assoc ..).ge

section Grade
variable [LinearOrder ι]

def grade (A : L) : L := b.glue fun i => b.mask (Set.Iio i) ⊔ A

lemma split_grade (A : L) : b.Split (b.grade A) := b.split_glue _

lemma block_inf_grade (i : ι) (A : L) :
    b.block i ⊓ b.grade A = b.block i ⊓ (b.mask (Set.Iio i) ⊔ A) :=
  b.block_inf_glue _ _

lemma mono_grade : Monotone b.grade :=
  fun _ _ h => b.mono_glue fun _ => sup_le_sup_left h _

lemma Split.grade {b : Blocks L ι} {A : L} (h : b.Split A) : b.grade A = A := by
  apply (b.split_grade A).ext h
  intro i
  rw [block_inf_grade, (b.split_mask _).block_inf_sup h, block_inf_mask]
  simp

lemma sum_prefix_diff (f : Set ι → ℝ) :
    ∑ i, (f (Set.Iic i) - f (Set.Iio i)) = f Set.univ - f ∅ := by
  suffices ∀ (s : Finset ι), IsLowerSet (s : Set ι) →
      ∑ i ∈ s, (f (Set.Iic i) - f (Set.Iio i)) = f s - f ∅ by
    simpa using this Finset.univ (by simp [IsLowerSet])
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro h
    have hic : Set.Iic a = (insert a s : Finset ι) := by
      apply Set.Subset.antisymm
      · exact fun _ hi => h hi (Finset.mem_insert_self ..)
      · rintro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hlt i hi).le
    have hio : Set.Iio a = (s : Set ι) := by
      apply Set.Subset.antisymm
      · rintro i (hi : i < a)
        exact (Finset.mem_insert.mp (hic.le hi.le)).resolve_left hi.ne
      · exact fun i hi => hlt i hi
    rw [Finset.sum_insert (fun ha => (hlt a ha).false), ih (by rw [← hio]; exact isLowerSet_Iio _),
      hic, hio]
    ring

lemma mask_Iic (i : ι) : b.mask (Set.Iic i) = b.block i ⊔ b.mask (Set.Iio i) := by
  rw [← b.mask_singleton i, ← b.mask_union]
  congr
  ext
  simp [le_iff_eq_or_lt]

lemma len_grade (A : L) : len (b.grade A) = len A := by
  have h (i : ι) :
      len (b.block i ⊓ (b.mask (Set.Iio i) ⊔ A)) =
        len (b.block i) - (len (b.mask (Set.Iic i) ⊔ A) - len (b.mask (Set.Iio i) ⊔ A)) := by
    rw [mask_Iic, sup_assoc]
    linarith [len_val (b.block i) (b.mask (Set.Iio i) ⊔ A)]
  rw [grade, len_glue]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, b.mass, sum_prefix_diff (fun s => len (b.mask s ⊔ A))]
  simp

lemma gap_grade (A B : L) : gap (b.grade A) (b.grade B) ≤ gap A B := by
  rw [gap_eq, gap_eq, len_grade, ← b.len_grade (A ⊓ B)]
  exact sub_le_sub_left (len_mono (le_inf (b.mono_grade inf_le_left) (b.mono_grade inf_le_right))) _
end Grade
end Blocks
end Conjectures.Bsd.SeedC03.ShaFiniteness

end P14FlagProducts

section P14FlagMix

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory

universe u
variable {L : Type u} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

section
variable [FTh L]

def Fits (x : F L) : Prop := ∀ t, b.Split (cut x t)

def mix (x : ι → F L) : F L :=
  assemble (F L) (fun t => b.glue fun i => cut (x i) t)

def flag (s : ι → ℝ) : F L := b.mix fun i => anchor (s i)

def add (x : F L) (s : ι → ℝ) : F L := b.mix fun i => shift x (s i)

def grF [LinearOrder ι] (x : F L) : F L := pushF b.grade x
end

lemma gap_glue (A C : ι → L) :
    gap (b.glue A) (b.glue C) ≤ ∑ i, gap (A i) (C i) := by
  rw [(b.split_glue A).gap_eq (b.split_glue C)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [block_inf_glue, block_inf_glue]
  exact gap_inf_left_le _ _ _

lemma dist_glue (A C : ι → L) :
    dist (b.glue A) (b.glue C) ≤ ∑ i, dist (A i) (C i) := by
  simp_rw [dist_eq_d1, d1_eq, Finset.sum_add_distrib]
  exact add_le_add (b.gap_glue ..) (b.gap_glue ..)

lemma continuous_glue : Continuous b.glue := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => b.dist_glue y x) ?_
  have hc : Continuous fun y : ι → L => ∑ i, dist (y i) (x i) := by fun_prop
  simpa using hc.tendsto x

private lemma abs_tail (f : ℝ → L) (t : ℝ) :
    |tailLen f t| = dist (f t) (if t ≤ 0 then ⊤ else ⊥) := by
  unfold tailLen; split
  · rw [dist_top, abs_of_nonpos (sub_nonpos.mpr (len_le_total _))]
    ring
  · rw [sub_zero, dist_bot, abs_of_nonneg (len_nonneg _)]

variable [FTh L]

lemma cut_mix (x : ι → F L) (t : ℝ) :
    cut (b.mix x) t = b.glue fun i => cut (x i) t := by
  refine congrFun (cut_assemble ⟨fun _ _ h => b.mono_glue fun i => antitone_cut _ h,
    fun t => b.continuous_glue.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr fun i => cut_left (x i) t), ?_⟩) t
  refine (integrable_finsetSum Finset.univ fun i _ => (isFil_cut (x i)).tail.abs).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable (show Continuous (fun t : ℝ => 1 + |t|) from continuous_const.add continuous_id.abs) |>.mul ?_
    have anti : Antitone fun t => len (b.glue fun i => cut (x i) t) :=
      fun _ _ h => len_mono (b.mono_glue fun i => antitone_cut _ h)
    exact anti.measurable.aestronglyMeasurable.sub
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro v
    have h : b.glue (fun _ => if v ≤ 0 then ⊤ else ⊥) = if v ≤ 0 then ⊤ else ⊥ := by
      by_cases v ≤ 0
      · simpa [*] using show b.glue _ = _ from b.split_top
      · simpa [*] using show b.glue _ = _ from b.split_bot
    simp_rw [Real.norm_eq_abs, abs_mul, abs_tail, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_lhs => rw [← h]
    apply dist_glue

lemma fits_mix (x : ι → F L) : b.Fits (b.mix x) := by
  intro t; rw [cut_mix]; apply split_glue

lemma fits_flag (s : ι → ℝ) : b.Fits (b.flag s) := b.fits_mix _

lemma fits_add (x : F L) (s : ι → ℝ) : b.Fits (b.add x s) := b.fits_mix _

lemma cut_flag (s : ι → ℝ) (t : ℝ) : cut (b.flag s) t = b.mask {i | t ≤ s i} := by
  classical
  simp [flag, cut_mix, cut_anchor, mask_eq_glue]

lemma cut_add (x : F L) (s : ι → ℝ) (t : ℝ) :
    cut (b.add x s) t = b.glue fun i => cut x (t - s i) := by
  simp [add, cut_mix, cut_shift]

@[simp] lemma fits_anchor (t : ℝ) : b.Fits (anchor t) := by
  intro _; rw [cut_anchor]; split <;> simp

@[simp] lemma fits_zero : b.Fits 0 := by
  intro _; rw [cut_zero]; split <;> simp

lemma Fits.mix_const {b : Blocks L ι} {x} (hx : b.Fits x) : b.mix (fun _ => x) = x :=
  cut_ext fun t => (cut_mix ..).trans (hx t)

lemma Fits.ext {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i t, b.block i ⊓ cut x t = b.block i ⊓ cut y t) : x = y :=
  cut_ext fun t => (hx t).ext (hy t) fun i => h i t

lemma Fits.shift {b : Blocks L ι} {x} (hx : b.Fits x) (s : ℝ) : b.Fits (shift x s) := by
  intro t; rw [cut_shift]; apply hx

lemma mono_mix : Monotone b.mix := by
  intro x y h; apply le_iff_cut.mpr
  intro t; rw [cut_mix, cut_mix]
  exact b.mono_glue fun i => cut_mono (h i) _

lemma mix_mix (x : ι → ι → F L) :
    b.mix (fun i => b.mix (x i)) = b.mix fun i => x i i := by
  apply (b.fits_mix _).ext (b.fits_mix _)
  intro _ _; simp [cut_mix]

lemma shift_mix (x : ι → F L) (s : ℝ) :
    shift (b.mix x) s = b.mix (fun i => shift (x i) s) := by
  apply cut_ext; intro _; simp [cut_shift, cut_mix]

lemma add_mix (x : ι → F L) (s : ι → ℝ) :
    b.add (b.mix x) s = b.mix fun i => shift (x i) (s i) := by
  simp [add, shift_mix, mix_mix]

lemma add_add (x : F L) (s t : ι → ℝ) : b.add (b.add x s) t = b.add x (s+t) := by
  unfold add; simp [shift_mix, mix_mix, shift_shift]

lemma Fits.add_zero {b : Blocks L ι} {x} (hx : b.Fits x) : b.add x 0 = x := by
  simp [add, hx.mix_const]

lemma mix_cap {x : ι → F L} {s t : ℝ} (h : ∀ i, InCap s t (x i)) : InCap s t (b.mix x) :=
  ⟨(b.fits_anchor _).mix_const.ge.trans (b.mono_mix fun i => (h i).1),
   (b.mono_mix (fun i => (h i).2)).trans (b.fits_anchor _).mix_const.le⟩

end Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set (Iic)

universe u
variable {L : Type u} [RankLat L]

def meetSub (a x : L) : Iic a := ⟨a ⊓ x, inf_le_left⟩

@[simp] lemma val_meetSub (a x : L) : (meetSub a x : L) = a ⊓ x := rfl

lemma push_meetSub (a : L) : Push 1 (meetSub a) where
  nonneg := zero_le_one
  bot := Subtype.ext (inf_bot_eq _)
  top := Subtype.ext (inf_top_eq _)
  gap_le x y := by rw [one_mul]; exact gap_inf_left_le ..

variable [FlagTheory.{u}]

def restr (a : L) (x : F L) : F (Iic a) := pushF (meetSub a) x

lemma cut_restr (a : L) (x : F L) (t : ℝ) : cut (restr a x) t = meetSub a (cut x t) :=
  (push_meetSub a).cut_push (Y := F (Iic a)) x t

lemma coe_cut_restr (a : L) (x : F L) (t : ℝ) : (cut (restr a x) t).val = a ⊓ cut x t := by
  rw [cut_restr]; rfl

lemma monotone_restr (a : L) : Monotone (restr a) :=
  (push_meetSub a).push_mono

@[simp] lemma restr_zero (a : L) : restr a 0 = 0 :=
  (push_meetSub a).push_zero

@[simp] lemma restr_anchor (a : L) (t : ℝ) : restr a (anchor t) = anchor t :=
  (push_meetSub a).push_anchor t

@[simp] lemma restr_shift (a : L) (x : F L) (t : ℝ) :
    restr a (shift x t) = shift (restr a x) t :=
  (push_meetSub a).push_shift x t

@[simp] lemma restr_dil (a : L) (x : F L) (t : ℝ) :
    restr a (dil t x) = dil t (restr a x) :=
  (push_meetSub a).push_dil t x

@[simp] lemma restr_clip (a : L) (x : F L) (s t : ℝ) :
    restr a (clip x s t) = clip (restr a x) s t :=
  (push_meetSub a).push_clip x s t

lemma dist_restr_le (a : L) (x y : F L) : dist (restr a x) (restr a y) ≤ dist x y := by
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  simpa only [restr, pushF, one_mul] using (push_meetSub a).dist_push_sq_le (Y := F (Iic a)) x y

lemma continuous_restr (a : L) : Continuous (restr a) :=
  (push_meetSub a).continuous_push

end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.WProd

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
variable {w : ι → {r : ℝ // 0 < r}}

lemma push_eval (i : ι) : Push (w i).1⁻¹ (fun U : WProd L w => U i) where
  nonneg := inv_nonneg.mpr (w i).2.le
  bot := rfl
  top := rfl
  gap_le U V := by
    rw [le_inv_mul_iff₀ (w i).2, gap_eq]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le (gap_nonneg ..))
      (Finset.mem_univ i)

lemma tailLen_eq (x : ℝ → WProd L w) (t : ℝ) :
    tailLen x t = ∑ i, (w i).1 * tailLen (fun u => x u i) t := by
  simp only [tailLen, len_eq, total_eq, mul_sub, Finset.sum_sub_distrib]
  split <;> simp

lemma isFil_iff (x : ℝ → WProd L w) : IsFil x ↔ ∀ i, IsFil fun t => x t i := by
  refine ⟨fun h i => (push_eval i).isFil h, fun h =>
    ⟨fun _ _ e i => (h i).anti e,
     fun t => tendsto_iff.mpr fun i => (h i).left t, ?_⟩⟩
  simp_rw [tailLen_eq, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  simpa only [mul_left_comm (w i).1] using (h i).tail.const_mul (w i).1

variable [∀ i, FTh (L i)] [FTh (WProd L w)]

def get (x : F (WProd L w)) (i : ι) : F (L i) := pushF (fun U => U i) x

def join (x : ∀ i, F (L i)) : F (WProd L w) :=
  assemble _ fun t => mk fun i => cut (x i) t

lemma cut_get (x : F (WProd L w)) (i : ι) (t : ℝ) :
    cut (get x i) t = cut x t i :=
  (push_eval (w := w) (L := L) i).cut_push (X := F (WProd L w)) (Y := F (L i)) x t

lemma cut_join (x : ∀ i, F (L i)) (t : ℝ) :
    cut (join (w := w) x) t = mk fun i => cut (x i) t :=
  congrFun (cut_assemble ((isFil_iff _).mpr fun i => isFil_cut (x i))) t

@[simp] lemma get_join (x : ∀ i, F (L i)) : get (join (w := w) x) = x :=
  funext fun i => cut_ext fun t => by rw [cut_get, cut_join, mk_apply]

@[simp] lemma join_get (x : F (WProd L w)) : join (get x) = x := by
  apply cut_ext
  intro t
  rw [cut_join]
  apply WProd.ext
  exact fun i => cut_get x i t

variable (x y : F (WProd L w))

lemma le_get_iff : x ≤ y ↔ ∀ i, get x i ≤ get y i := by
  simp only [le_iff_cut, cut_get]
  exact forall_comm

lemma get_ext {x y : F (WProd L w)} (h : ∀ i, get x i = get y i) : x = y := by
  rw [← join_get x, ← join_get y, funext h]

def getIso : F (WProd L w) ≃o (∀ i, F (L i)) where
  toFun := get
  invFun := join
  left_inv := join_get
  right_inv := get_join
  map_rel_iff' := (le_get_iff ..).symm

@[simp] lemma get_zero (i : ι) : get (0 : F (WProd L w)) i = 0 :=
  (push_eval (w := w) (L := L) i).push_zero (X := F (WProd L w)) (Y := F (L i))
@[simp] lemma get_shift (s : ℝ) (i : ι) :
    get (shift x s) i = shift (get x i) s :=
  (push_eval (w := w) (L := L) i).push_shift (X := F (WProd L w)) (Y := F (L i)) ..
@[simp] lemma get_dil (s : ℝ) (i : ι) :
    get (dil s x) i = dil s (get x i) :=
  (push_eval (w := w) (L := L) i).push_dil (X := F (WProd L w)) (Y := F (L i)) ..

@[simp] lemma get_inf (i : ι) : get (x ⊓ y) i = get x i ⊓ get y i :=
  congrFun (getIso.map_inf x y) i
@[simp] lemma get_sup (i : ι) : get (x ⊔ y) i = get x i ⊔ get y i :=
  congrFun (getIso.map_sup x y) i

lemma len_get : len x = ∑ i, (w i).1 * len (get x i) := by
  rw [len_eq_cut]
  have : tailLen (cut x) = fun t => ∑ i, (w i).1 * tailLen (cut (get x i)) t := by
    ext t
    rw [tailLen_eq]
    simp only [tailLen, cut_get]
    rfl
  rw [this, integral_finsetSum _ fun i _ => (integrable_tail _).const_mul _]
  simp only [integral_const_mul, ← len_eq_cut]

lemma gap_get : gap x y = ∑ i, (w i).1 * gap (get x i) (get y i) := by
  rw [gap, len_get, len_get (x ⊓ y)]
  simp only [get_inf, gap, mul_sub, Finset.sum_sub_distrib]

lemma call_get (s : ℝ) :
    call x y s = ∑ i, (w i).1 * call (get x i) (get y i) s := by
  rw [call, gap_get]
  simp only [get_shift, call]

lemma displ_get :
    displ x y = ∑ i, ENNReal.ofReal (w i).1 • displ (get x i) (get y i) := by
  refine displ_unique (integrable_finsetSum_measure.mpr fun i _ =>
    (displ_int ..).smul_measure ENNReal.ofReal_ne_top) fun s => ?_
  rw [call_get, strike, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      ← strike, displ_call]
  · intro i _
    exact (((displ_int ..).sub (integrable_const s)).sup
      (integrable_const 0)).smul_measure ENNReal.ofReal_ne_top

lemma dist_sq_get : dist x y ^ 2 = ∑ i, (w i).1 * dist (get x i) (get y i) ^ 2 := by
  rw [← displ_second (bt_tight x) (bt_tight y), displ_get, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      displ_second (bt_tight _) (bt_tight _)]
  · exact fun i _ => (displ_sq ..).smul_measure ENNReal.ofReal_ne_top

lemma size_sq_get : size x ^ 2 = ∑ i, (w i).1 * size (get x i) ^ 2 := by
  simpa only [size, get_zero] using dist_sq_get x 0

lemma pair_get : pair x y = ∑ i, (w i).1 * pair (get x i) (get y i) := by
  rw [pair, dist_sq_get, size_sq_get x, size_sq_get y]
  simp only [pair, ← mul_div_assoc, mul_add, mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma chord_eq (t : I) :
    chord x y t = join fun i => chord (get x i) (get y i) t := by
  symm
  apply eq_chord <;> rw [← sq_le_sq₀ dist_nonneg (mul_nonneg _ dist_nonneg)] <;>
    try exact t.2.1
  all_goals try exact sub_nonneg.mpr t.2.2
  all_goals
    rw [dist_sq_get, mul_pow, dist_sq_get x y, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [get_join]
  · rw [dist_chord_left, mul_pow, mul_left_comm]
  · rw [dist_chord_right, mul_pow, mul_left_comm]

@[simp] lemma get_chord (t : I) (i : ι) :
    get (chord x y t) i = chord (get x i) (get y i) t := by rw [chord_eq, get_join]

@[simp] lemma get_cadd (i : ι) :
    get (cadd x y) i = cadd (get x i) (get y i) := by simp [cadd_eq]

lemma continuous_get : Continuous (get (L := L) (w := w)) :=
  continuous_pi fun i => (push_eval (L := L) (w := w) i).continuous_push
    (X := F (WProd L w)) (Y := F (L i))

lemma continuous_join : Continuous (join (L := L) (w := w)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous fun y => dist (join (w := w) y) (join x) ^ 2 := by
    simp_rw [dist_sq_get, get_join]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).dist continuous_const).pow 2)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using (h.sqrt.tendsto x)

end Conjectures.Bsd.SeedC03.ShaFiniteness.WProd

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set (Iic)
open scoped unitInterval

universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
variable (b : Blocks L ι)

abbrev Product := WProd (fun i => Iic (b.block i)) fun _ => ⟨1, one_pos⟩

def assembleCut (A : b.Product) : L := ⨆ i, (A i : L)

lemma assembleCut_eq_glue (A : b.Product) : b.assembleCut A = b.glue fun i => A i :=
  iSup_congr fun i => (inf_eq_right.mpr (A i).property).symm

lemma split_assembleCut (A : b.Product) : b.Split (b.assembleCut A) := by
  rw [assembleCut_eq_glue]
  apply split_glue

lemma block_inf_assembleCut (i : ι) (A : b.Product) : b.block i ⊓ b.assembleCut A = A i := by
  rw [assembleCut_eq_glue, block_inf_glue]
  exact inf_eq_right.mpr (A i).property

lemma embed_assembleCut : Embed 1 b.assembleCut where
  nonneg := zero_le_one
  top := b.cover
  mono _ _ h := iSup_mono fun i => h i
  len_eq A := by
    rw [assembleCut, b.len_iSup fun i => (A i).property, WProd.len_eq]
    simp [len_Iic]
  inf A B := (b.iSup_inf (fun i => (A i).property) (fun i => (B i).property)).symm

variable [FlagTheory.{u}]

def incl (x : F b.Product) : F L := pushF b.assembleCut x

lemma cut_incl (x : F b.Product) (t : ℝ) :
    cut (b.incl x) t = b.assembleCut (cut x t) :=
  b.embed_assembleCut.toPush.cut_push x t

lemma fits_incl (x : F b.Product) : b.Fits (b.incl x) := by
  intro t
  rw [cut_incl]
  apply split_assembleCut

lemma isometry_incl : Isometry b.incl := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  exact (b.embed_assembleCut.dist_push_sq x y).trans (one_mul _)

@[simp] lemma restr_incl (i : ι) (x : F b.Product) :
    restr (b.block i) (b.incl x) = WProd.get x i := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_incl, block_inf_assembleCut, WProd.cut_get]

@[simp] lemma restr_mix (x : ι → F L) (i : ι) :
    restr (b.block i) (b.mix x) = restr (b.block i) (x i) := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_mix, block_inf_glue, coe_cut_restr]

@[simp] lemma restr_add (x : F L) (s : ι → ℝ) (i : ι) :
    restr (b.block i) (b.add x s) = shift (restr (b.block i) x) (s i) := by
  simp [add]

@[simp] lemma restr_flag (s : ι → ℝ) (i : ι) :
    restr (b.block i) (b.flag s) = anchor (s i) := by
  simp [flag]

lemma Fits.le_iff {b : Blocks L ι} {x y} (hx : b.Fits x) :
    x ≤ y ↔ ∀ i, restr (b.block i) x ≤ restr (b.block i) y := by
  refine ⟨fun h i => monotone_restr _ h, fun h => le_iff_cut.mpr fun t =>
    (hx t).le_iff.mpr fun i => ?_⟩
  rw [← coe_cut_restr, ← coe_cut_restr]
  exact cut_mono (h i) t

lemma Fits.ext_restr {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i, restr (b.block i) x = restr (b.block i) y) : x = y :=
  le_antisymm (hx.le_iff.mpr fun i => (h i).le) (hy.le_iff.mpr fun i => (h i).ge)

lemma incl_join (x : ι → F L) :
    b.incl (WProd.join fun i => restr (b.block i) (x i)) = b.mix x :=
  (b.fits_incl _).ext_restr (b.fits_mix _) fun i => by simp

lemma Fits.exists_incl {b : Blocks L ι} {x} (hx : b.Fits x) :
    ∃ x', b.incl x' = x :=
  ⟨_, (b.incl_join _).trans hx.mix_const⟩

lemma continuous_mix : Continuous b.mix := by
  rw [← funext b.incl_join]
  refine b.isometry_incl.continuous.comp (WProd.continuous_join.comp ?_)
  exact continuous_pi fun i => (continuous_restr _).comp (continuous_apply i)

lemma isClosed_fits : IsClosed {x | b.Fits x} := by
  have : {x | b.Fits x} = Set.range b.incl :=
    Set.Subset.antisymm (fun _ h => Fits.exists_incl h) (by rintro _ ⟨_, rfl⟩; apply fits_incl)
  rw [this]
  exact b.isometry_incl.isClosedEmbedding.isClosed_range

section
variable {b} {x y : F L}

lemma Fits.len_eq (hx : b.Fits x) :
    len x = ∑ i, len (restr (b.block i) x) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.len_push x).trans (one_mul _)).trans ?_
  simpa using WProd.len_get x

lemma Fits.size_sq (hx : b.Fits x) :
    size x ^ 2 = ∑ i, size (restr (b.block i) x) ^ 2 := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.size_push_sq x).trans (one_mul _)).trans ?_
  simpa using WProd.size_sq_get x

lemma Fits.gap_eq (hx : b.Fits x) (hy : b.Fits y) :
    gap x y = ∑ i, gap (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.gap_push x y).trans (one_mul _)).trans ?_
  simpa using WProd.gap_get x y

lemma Fits.pair_eq (hx : b.Fits x) (hy : b.Fits y) :
    pair x y = ∑ i, pair (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.pair_push x y).trans (one_mul _)).trans ?_
  simpa using WProd.pair_get x y

lemma Fits.dist_sq (hx : b.Fits x) (hy : b.Fits y) :
    dist x y ^ 2 = ∑ i, dist (restr (b.block i) x) (restr (b.block i) y) ^ 2 := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.dist_push_sq x y).trans (one_mul _)).trans ?_
  simpa using WProd.dist_sq_get x y

lemma Fits.d1_eq (hx : b.Fits x) (hy : b.Fits y) :
    d1 x y = ∑ i, d1 (restr (b.block i) x) (restr (b.block i) y) := by
  simp_rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1_eq, hx.gap_eq hy, hy.gap_eq hx, Finset.sum_add_distrib]

lemma Fits.inf (hx : b.Fits x) (hy : b.Fits y) : b.Fits (x ⊓ y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊓ y) = b.incl x ⊓ b.incl y from
    b.embed_assembleCut.push_inf x y]
  apply fits_incl

lemma Fits.restr_inf (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (x ⊓ y) = restr (b.block i) x ⊓ restr (b.block i) y := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊓ y) = b.incl x ⊓ b.incl y from
    b.embed_assembleCut.push_inf x y]
  simp

lemma Fits.sup (hx : b.Fits x) (hy : b.Fits y) : b.Fits (x ⊔ y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊔ y) = b.incl x ⊔ b.incl y from
    b.embed_assembleCut.push_sup x y]
  apply fits_incl

lemma Fits.restr_sup (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (x ⊔ y) = restr (b.block i) x ⊔ restr (b.block i) y := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (x ⊔ y) = b.incl x ⊔ b.incl y from
    b.embed_assembleCut.push_sup x y]
  simp

lemma Fits.cadd (hx : b.Fits x) (hy : b.Fits y) : b.Fits (cadd x y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (cadd x y) = cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  apply fits_incl

lemma Fits.restr_cadd (hx : b.Fits x) (hy : b.Fits y) (i : ι) :
    restr (b.block i) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (restr (b.block i) x) (restr (b.block i) y) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  simp

lemma Fits.chord (hx : b.Fits x) (hy : b.Fits y) (t : I) : b.Fits (chord x y t) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (chord x y t) = chord (b.incl x) (b.incl y) t from
    b.embed_assembleCut.push_chord x y t]
  apply fits_incl

lemma Fits.restr_chord (hx : b.Fits x) (hy : b.Fits y) (t : I) (i : ι) :
    restr (b.block i) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (restr (b.block i) x) (restr (b.block i) y) t := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  obtain ⟨y, rfl⟩ := hy.exists_incl
  rw [← show b.incl (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (b.incl x) (b.incl y) t from
    b.embed_assembleCut.push_chord x y t]
  simp

lemma Fits.dil (hx : b.Fits x) (s : ℝ) : b.Fits (dil s x) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  rw [← show b.incl (dil s x) = dil s (b.incl x) from
    b.embed_assembleCut.toPush.push_dil s x]
  apply fits_incl

lemma Fits.clip (hx : b.Fits x) (s t : ℝ) : b.Fits (clip x s t) := by
  obtain ⟨x, rfl⟩ := hx.exists_incl
  rw [← show b.incl (clip x s t) = clip (b.incl x) s t from
    b.embed_assembleCut.toPush.push_clip x s t]
  apply fits_incl

end

lemma Split.fits_indic {b : Blocks L ι} {A} (h : b.Split A) : b.Fits (indic A) := by
  intro t
  rw [indic, cut_ind]
  split_ifs <;> simp [h]

lemma mix_cadd {x y : ι → F L} (hx : ∀ i, b.Fits (x i)) (hy : ∀ i, b.Fits (y i)) :
    b.mix (fun i => cadd (x i) (y i)) = cadd (b.mix x) (b.mix y) := by
  refine (b.fits_mix _).ext_restr ((b.fits_mix _).cadd (b.fits_mix _)) fun i => ?_
  simp only [(b.fits_mix _).restr_cadd (b.fits_mix _), restr_mix, (hx i).restr_cadd (hy i)]

section
variable {x y : F L} {b}

lemma Fits.add_eq_cadd (hx : b.Fits x) (s : ι → ℝ) :
    b.add x s = Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x (b.flag s) := by
  simpa [add, hx.mix_const, flag] using b.mix_cadd (fun _ => hx) (fun i => b.fits_anchor (s i))

lemma Fits.cadd_add_right (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x (b.add y s) = b.add (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) s := by
  refine (hx.cadd (b.fits_add _ _)).ext_restr (b.fits_add _ _) fun i => ?_
  rw [hx.restr_cadd (b.fits_add _ _), restr_add, restr_add, hx.restr_cadd hy, cadd_shift_right]

lemma Fits.dist_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    dist (b.add x s) (b.add y s) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [(b.fits_add _ _).dist_sq (b.fits_add _ _), hx.dist_sq hy]
  simp

lemma Fits.gap_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    gap (b.add x s) (b.add y s) = gap x y := by
  rw [(b.fits_add _ _).gap_eq (b.fits_add _ _), hx.gap_eq hy]
  simp

lemma Fits.d1_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    d1 (b.add x s) (b.add y s) = d1 x y := by
  rw [(b.fits_add _ _).d1_eq (b.fits_add _ _), hx.d1_eq hy]
  simp

lemma Fits.pair_add (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    pair (b.add x s) y = pair x y + pair (b.flag s) y := by
  rw [(b.fits_add _ _).pair_eq hy, hx.pair_eq hy, (b.fits_flag _).pair_eq hy]
  simp [pair_shift_left, Finset.sum_add_distrib]

end

lemma zero_add_eq_flag (s : ι → ℝ) : b.add 0 s = b.flag s := by
  rw [b.fits_zero.add_eq_cadd]
  simp

lemma add_anchor (t : ℝ) (s : ι → ℝ) : b.add (anchor t) s = shift (b.flag s) t := by
  rw [(b.fits_anchor _).add_eq_cadd, anchor_cadd]

lemma mono_add (s : ι → ℝ) : Monotone (fun x => b.add x s) :=
  fun _ _ h => b.mono_mix fun _ => shift_mono _ h

lemma mono_flag : Monotone b.flag :=
  fun _ _ h => b.mono_mix fun i => anchor_mono (h i)

lemma add_shift (x : F L) (t : ℝ) (s : ι → ℝ) :
    b.add (shift x t) s = shift (b.add x s) t := by
  simp [add, shift_shift, shift_mix, add_comm]

lemma size_flag_sq (s : ι → ℝ) :
    size (b.flag s) ^ 2 = ∑ i, len (b.block i) * s i ^ 2 := by
  rw [(b.fits_flag _).size_sq]
  simp [size_sq_anchor, rate_F, total_Iic]

end Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks

end P14FlagMix

section P14Widths

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

def width (x : F L) (s : ι → ℝ) : ℝ :=
  -pair x (b.flag s) - pair x (b.flag (-s))

end Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

variable {κ : Type*} [Fintype κ]

theorem flag_coarsen (p : ι → κ) (s : κ → ℝ) :
    (b.coarsen p).flag s = b.flag (s ∘ p) :=
  cut_ext fun _ => by rw [cut_flag, cut_flag, mask_coarsen]; rfl

theorem flag_reindex (e : ι ≃ κ) (s : ι → ℝ) :
    (b.coarsen e).flag (s ∘ e.symm) = b.flag s := by
  rw [flag_coarsen]
  exact congrArg _ (by ext; simp)

theorem block_reindex (e : ι ≃ κ) (i : ι) :
    (b.coarsen e).block (e i) = b.block i := by
  change b.mask {j | e j = e i} = _
  simp

theorem flag_const (a : ℝ) : b.flag (fun _ => a) = anchor a :=
  (b.fits_anchor _).mix_const

@[simp] theorem flag_zero : b.flag 0 = 0 :=
  (b.flag_const 0).trans (by simp)

theorem flag_add (s r : ι → ℝ) :
    b.flag (s + r) = cadd (b.flag s) (b.flag r) := by
  let e := Fintype.equivFin ι
  rw [← b.flag_reindex e, ← b.flag_reindex e s, ← b.flag_reindex e r, flag, flag, flag,
    ← mix_cadd]
  · simp only [cadd_anchor, shift_anchor, Function.comp_apply, Pi.add_apply]
  · exact fun _ => fits_anchor _ _
  · exact fun _ => fits_anchor _ _

theorem flag_smul {a : ℝ} (ha : 0 ≤ a) (s : ι → ℝ) :
    b.flag (a • s) = dil a (b.flag s) := by
  obtain rfl | ha := ha.eq_or_lt
  · simp
  · exact cut_ext fun t => by
      rw [cut_dil ha, cut_flag, cut_flag]
      simp [div_le_iff₀ ha, mul_comm a]

theorem size_sq_flag (s : ι → ℝ) :
    size (b.flag s) ^ 2 = ∑ i, len (b.block i) * s i ^ 2 := by
  let e := Fintype.equivFin ι
  rw [← b.flag_reindex e, size_flag_sq, ← e.sum_comp]
  simp

theorem size_flag (s : ι → ℝ) :
    size (b.flag s) = Real.sqrt (∑ i, len (b.block i) * s i ^ 2) := by
  rw [← size_sq_flag, Real.sqrt_sq (size_nonneg _)]

@[simp] theorem size_flag_neg (s : ι → ℝ) : size (b.flag (-s)) = size (b.flag s) := by
  simp [size_flag]

theorem dist_flag (s r : ι → ℝ) : dist (b.flag s) (b.flag r) = size (b.flag (s - r)) := by
  simpa only [← flag_add, sub_add_cancel] using dist_cadd_right (b.flag (s - r)) (b.flag r)

theorem width_coarsen (p : ι → κ) (x : F L) (s : κ → ℝ) :
    (b.coarsen p).width x s = b.width x (s ∘ p) := by
  rw [width, flag_coarsen, flag_coarsen]; rfl

@[simp] theorem width_zero (x : F L) : b.width x 0 = 0 := by simp [width]

@[simp] theorem width_neg (x : F L) (s : ι → ℝ) : b.width x (-s) = b.width x s := by
  rw [width, width, neg_neg]; ring

theorem width_add_le (x : F L) (s r : ι → ℝ) :
    b.width x (s + r) ≤ b.width x s + b.width x r := by
  unfold width
  rw [flag_add, neg_add, flag_add]
  simp_rw [pair_comm x]
  linarith [pair_cadd (b.flag s) (b.flag r) x, pair_cadd (b.flag (-s)) (b.flag (-r)) x]

theorem width_nonneg (x : F L) (s : ι → ℝ) : 0 ≤ b.width x s := by
  have h := b.width_add_le x s (-s)
  rw [add_neg_cancel, width_zero, width_neg] at h
  linarith

theorem width_smul (x : F L) (a : ℝ) (s : ι → ℝ) :
    b.width x (a • s) = |a| * b.width x s := by
  rw [show b.width x (a • s) = b.width x (|a| • s) by
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h, neg_smul, width_neg]]
  rw [width, width, ← smul_neg, flag_smul _ (abs_nonneg a), flag_smul _ (abs_nonneg a),
    pair_dil_right (abs_nonneg a), pair_dil_right (abs_nonneg a)]
  ring

theorem width_sub (x : F L) (s r : ι → ℝ) :
    |b.width x s - b.width x r| ≤ b.width x (s - r) := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    simpa only [sub_add_cancel] using b.width_add_le x (s - r) r
  · rw [sub_le_iff_le_add, ← b.width_neg x (s - r), neg_sub]
    simpa only [sub_add_cancel] using b.width_add_le x (r - s) s

theorem width_dist (x y : F L) (s : ι → ℝ) :
    |b.width x s - b.width y s| ≤ 2 * dist x y * size (b.flag s) := by
  have h := abs_le.mp (abs_pair_sub_left x y (b.flag (-s)))
  rw [size_flag_neg] at h
  unfold width
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (abs_pair_sub_left x y (b.flag s))]

theorem width_le (x : F L) (s : ι → ℝ) :
    b.width x s ≤ 2 * size x * size (b.flag s) := by
  have h := (abs_le.mp (abs_pair_le x (b.flag (-s)))).1
  rw [size_flag_neg] at h
  unfold width
  linarith [(abs_le.mp (abs_pair_le x (b.flag s))).1]

end Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks

namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem InCap.size_le_sqrt {X : Type*} [WBT X] {x : X} {a : ℝ}
    (h : InCap (-a) a x) : size x ≤ a * Real.sqrt (rate X) := by
  have H := pair_mono_diff h.1 h.2
  rw [pair_self, pair_comm (anchor _) x, pair_anchor, pair_anchor, pair_anchor,
    len_anchor] at H
  apply le_of_sq_le_sq
  · rw [mul_pow, Real.sq_sqrt rate_nonneg]
    linarith
  · rcases (rate_nonneg (X := X)).eq_or_lt with h' | h'
    · simp [← h']
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    have ha := len_mono (h.1.trans h.2)
    rw [len_anchor, len_anchor] at ha
    linarith [le_of_mul_le_mul_left ha h']

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open MeasureTheory
open scoped Classical

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)
variable (x : F L) (c d : ι → ℝ)

theorem flag_inf : b.flag (c ⊓ d) = b.flag c ⊓ b.flag d :=
  cut_ext fun t => by
    rw [cut_inf, cut_flag, cut_flag, cut_flag, ← mask_inter]
    congr 1
    ext; simp

theorem flag_sup : b.flag (c ⊔ d) = b.flag c ⊔ b.flag d :=
  cut_ext fun t => by
    rw [cut_sup, cut_flag, cut_flag, cut_flag, ← mask_union]
    congr 1
    ext; simp

theorem width_submodular :
    b.width x (c ⊓ d) + b.width x (c ⊔ d) ≤ b.width x c + b.width x d := by
  unfold width
  rw [neg_inf, neg_sup, flag_inf, flag_inf, flag_sup, flag_sup]
  simp_rw [pair_comm x]
  linarith [pair_supermod (b.flag c) (b.flag d) x,
    pair_supermod (b.flag (-c)) (b.flag (-d)) x]

theorem flag_add_const (a : ℝ) : b.flag (fun i => c i + a) = shift (b.flag c) a := by
  rw [← cadd_anchor, ← b.flag_const, ← flag_add]
  rfl

theorem width_add_const (a : ℝ) : b.width x (fun i => c i + a) = b.width x c := by
  rw [width, flag_add_const, show -(fun i => c i + a) = fun i => (-c) i + -a by
    funext i; simp [add_comm],
    flag_add_const, pair_shift_right, pair_shift_right, width]
  ring

theorem width_submodular_left (y : F L) :
    b.width (x ⊓ y) c + b.width (x ⊔ y) c ≤ b.width x c + b.width y c := by
  unfold width
  linarith [pair_supermod x y (b.flag c), pair_supermod x y (b.flag (-c))]

theorem len_flag_neg : len (b.flag (-c)) = -len (b.flag c) := by
  have h := congrArg len (b.flag_add c (-c))
  simp [len_cadd] at h
  linarith

private theorem layer_sub (t : ℝ) :
    -layer (fun U => pair (ind U) (b.flag c)) x t -
      layer (fun U => pair (ind U) (b.flag (-c))) x t =
    b.width (indic (cut x t)) c := by
  simp only [layer, ind_top, pair_comm (anchor _), pair_anchor, len_flag_neg, width, indic]
  split <;> ring

theorem integrable_width :
    Integrable (fun t => b.width (indic (cut x t)) c) volume := by
  simp_rw [← layer_sub]
  exact (integrable_layer_pair ..).neg.sub (integrable_layer_pair ..)

theorem integral_width : ∫ t, b.width (indic (cut x t)) c = b.width x c := by
  simp_rw [← layer_sub]
  rw [integral_sub, integral_neg,
    integral_layer_pair, integral_layer_pair, width]
  · exact (integrable_layer_pair ..).neg
  · exact integrable_layer_pair ..

theorem flag_indicator (A : Set ι) : b.flag (A.indicator 1) = indic (b.mask A) :=
  cut_ext fun t => by
    rw [cut_flag, indic, cut_ind]
    split
    · rename_i h
      rw [← b.mask_univ]
      congr 1
      ext i; by_cases i ∈ A <;> simp [*, h.trans zero_le_one]
    split
    · congr 1
      ext i; by_cases i ∈ A <;> simp [*]
    · rw [← b.mask_empty]
      congr 1
      ext i; by_cases i ∈ A <;> simp [*]

theorem width_indicator (U : L) (A : Set ι) :
    b.width (indic U) (A.indicator 1) =
      len U - (len (U ⊓ b.mask A) + len (U ⊓ b.mask Aᶜ)) := by
  rw [width, flag_indicator, show -(A.indicator 1 : ι → ℝ) = fun i =>
    Aᶜ.indicator 1 i + -1 by funext i; by_cases i ∈ A <;> simp [*],
    flag_add_const, pair_shift_right, flag_indicator]
  simp only [indic, pair_ind, len_ind]
  ring

theorem width_sum_le {κ : Type*} (s : Finset κ) (p : κ → ι → ℝ) :
    b.width x (∑ i ∈ s, p i) ≤ ∑ i ∈ s, b.width x (p i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (b.width_add_le ..).trans (by gcongr)

theorem width_le_sum :
    b.width x c ≤ ∑ i, |c i| * b.width x (({i} : Set ι).indicator 1) := by
  conv_lhs =>
    rw [show c = ∑ i, c i • (({i} : Set ι).indicator 1 : ι → ℝ) by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]]
  simp_rw [← width_smul]
  exact b.width_sum_le ..

theorem width_of_split (h : ∀ t, b.Split (cut x t)) : b.width x c = 0 := by
  have z (A : Set ι) : b.width x (A.indicator 1) = 0 := by
    rw [← b.integral_width]
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [width_indicator, Pi.zero_apply, sub_eq_zero]
    have k := ((h t).coarsen (fun i => decide (i ∈ A))).len_eq
    simpa [Fintype.sum_bool, inf_comm _ (cut x t)] using! k
  exact le_antisymm ((b.width_le_sum x c).trans (by simp_rw [z]; simp)) (b.width_nonneg ..)

end Conjectures.Bsd.SeedC03.ShaFiniteness.Blocks

end P14Widths

section P14PushFlags

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped unitInterval ENNReal
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {f : L → M} {c d : ℝ}

namespace Push
variable (p : Push c f)
include p

lemma cut_pushF (x : F L) (t : ℝ) : cut (pushF f x) t = f (cut x t) :=
  p.cut_push (X := F L) (Y := F M) x t

lemma pushF_mono : Monotone (pushF f) :=
  p.push_mono (X := F L) (Y := F M)

lemma pushF_zero : pushF f 0 = 0 :=
  p.push_zero (X := F L) (Y := F M)

lemma pushF_shift (x : F L) (s : ℝ) : pushF f (shift x s) = shift (pushF f x) s :=
  p.push_shift (X := F L) (Y := F M) x s

lemma pushF_anchor (s : ℝ) : pushF f (anchor s) = anchor s :=
  p.push_anchor (X := F L) (Y := F M) s

lemma pushF_indic (U : L) : pushF f (indic U) = indic (f U) :=
  p.push_ind (X := F L) (Y := F M) U

lemma pushF_dil (s : ℝ) (x : F L) : pushF f (dil s x) = dil s (pushF f x) :=
  p.push_dil (X := F L) (Y := F M) s x

lemma pushF_clip (x : F L) (a b : ℝ) : pushF f (clip x a b) = clip (pushF f x) a b :=
  p.push_clip (X := F L) (Y := F M) x a b

lemma gap_pushF_le (x y : F L) : gap (pushF f x) (pushF f y) ≤ c * gap x y :=
  p.gap_push_le (X := F L) (Y := F M) x y

lemma d1_pushF_le (x y : F L) : d1 (pushF f x) (pushF f y) ≤ c * d1 x y :=
  p.d1_push_le (X := F L) (Y := F M) x y

lemma call_pushF_le (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s ≤ c * call x y s :=
  p.call_push_le (X := F L) (Y := F M) x y s

lemma dist_pushF_sq_le (x y : F L) : dist (pushF f x) (pushF f y) ^ 2 ≤ c * dist x y ^ 2 :=
  p.dist_push_sq_le (X := F L) (Y := F M) x y

lemma size_pushF_sq_le (x : F L) : size (pushF f x) ^ 2 ≤ c * size x ^ 2 :=
  p.size_push_sq_le (X := F L) (Y := F M) x

lemma lipschitz_pushF : LipschitzWith (Real.sqrt c).toNNReal (pushF f) :=
  p.lipschitz_push (X := F L) (Y := F M)

lemma continuous_pushF : Continuous (pushF f) :=
  p.continuous_push (X := F L) (Y := F M)

lemma pushF_comp {g : M → N} (q : Push d g) (x : F L) :
    pushF (g ∘ f) x = pushF g (pushF f x) :=
  p.push_comp (X := F L) (Y := F M) (Z := F N) q x

lemma pushF_chord {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) h t

lemma pushF_cadd {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) h

end Push

namespace Grade
variable (p : Grade c f)
include p

lemma marginal_pushF (x : F L) :
    displ 0 (pushF f x) = ENNReal.ofReal c • displ 0 x :=
  p.marginal_push (X := F L) (Y := F M) x

lemma len_pushF (x : F L) : len (pushF f x) = c * len x :=
  p.len_push (X := F L) (Y := F M) x

lemma size_pushF_sq (x : F L) : size (pushF f x) ^ 2 = c * size x ^ 2 :=
  p.size_push_sq (X := F L) (Y := F M) x

lemma le_pair_pushF (x y : F L) :
    c * pair x y ≤ pair (pushF f x) (pushF f y) :=
  p.le_pair_push (X := F L) (Y := F M) x y

lemma displ_pushF_of_dist {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push_of_dist (X := F L) (Y := F M) h

end Grade

namespace Embed
variable (p : Embed c f)
include p

lemma gap_pushF (x y : F L) :
    gap (pushF f x) (pushF f y) = c * gap x y :=
  p.gap_push (X := F L) (Y := F M) x y

lemma call_pushF (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s = c * call x y s :=
  p.call_push (X := F L) (Y := F M) x y s

lemma displ_pushF (x y : F L) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push (X := F L) (Y := F M) x y

lemma dist_pushF_sq (x y : F L) :
    dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2 :=
  p.dist_push_sq (X := F L) (Y := F M) x y

lemma pair_pushF (x y : F L) :
    pair (pushF f x) (pushF f y) = c * pair x y :=
  p.pair_push (X := F L) (Y := F M) x y

lemma pushF_chord (x y : F L) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) x y t

lemma pushF_cadd (x y : F L) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) x y

lemma pushF_inf (x y : F L) :
    pushF f (x ⊓ y) = pushF f x ⊓ pushF f y :=
  p.push_inf (X := F L) (Y := F M) x y

lemma pushF_sup (x y : F L) :
    pushF f (x ⊔ y) = pushF f x ⊔ pushF f y :=
  p.push_sup (X := F L) (Y := F M) x y

end Embed

namespace RIso
variable (e : RIso L M)

lemma isometry_pushF : Isometry (pushF e) :=
  e.isometry_push (X := F L) (Y := F M)

lemma symm_pushF_pushF (x : F L) : pushF e.symm (pushF e x) = x :=
  e.symm_push_push (X := F L) (Y := F M) x

lemma pushF_symm_pushF (y : F M) : pushF e (pushF e.symm y) = y :=
  e.push_symm_push (X := F L) (Y := F M) y

end RIso

lemma pushF_id (x : F L) : pushF id x = x := push_id x

lemma Push.pushF_congr {g : L → M} (p : Push c f) (q : Push d g) {x y : F L}
    (h : ∀ t, f (cut x t) = g (cut y t)) : pushF f x = pushF g y :=
  cut_ext fun t => by rw [p.cut_pushF, q.cut_pushF, h]

lemma Simple.pushF {x : F L} (hx : Simple x) (p : Push c f) : Simple (pushF f x) :=
  hx.push p

lemma Levels.Supports.pushF {g : Levels} {x : F L}
    (hx : g.Supports x) (p : Push c f) : g.Supports (pushF f x) :=
  hx.push p

lemma Push.pushF_round (p : Push c f) (g : Levels) (x : F L) :
    pushF f (g.round x) = g.round (pushF f x) :=
  p.push_round (Y := F M) g x

variable {X : Type*} [Flags X]

def canonical (x : X) : F (Obj X) := push (X := X) id x

theorem cut_canonical (x : X) (t : ℝ) : cut (canonical x) t = cut x t :=
  Push.id.cut_push (X := X) (Y := F (Obj X)) x t

def canonicalEquiv (X : Type*) [Flags X] : X ≃o F (Obj X) where
  toFun := canonical
  invFun := push id
  left_inv := fun x => cut_ext fun t =>
    (Push.id.cut_push (X := F (Obj X)) (Y := X) (canonical x) t).trans (cut_canonical x t)
  right_inv := fun y => cut_ext fun t =>
    (cut_canonical (push (X := F (Obj X)) id y : X) t).trans
      (Push.id.cut_push (X := F (Obj X)) (Y := X) y t)
  map_rel_iff' := fun {x y} => by
    change canonical x ≤ canonical y ↔ _
    rw [le_iff_cut, le_iff_cut]
    simp only [cut_canonical]

theorem canonical_surjective : Function.Surjective (canonical (X := X)) :=
  (canonicalEquiv X).surjective

theorem canonical_injective : Function.Injective (canonical (X := X)) :=
  (canonicalEquiv X).injective

theorem isometry_canonical : Isometry (canonical (X := X)) :=
  RIso.isometry_push (X := X) (Y := F (Obj X)) (RIso.refl _)

theorem canonical_le_canonical {x y : X} : canonical x ≤ canonical y ↔ x ≤ y :=
  (canonicalEquiv X).le_iff_le

theorem canonical_zero :
    canonical (0 : X) = 0 :=
  Push.id.push_zero (X := X) (Y := F (Obj X))

theorem canonical_anchor (s : ℝ) :
    canonical (anchor s : X) = anchor s :=
  Push.id.push_anchor (X := X) (Y := F (Obj X)) s

theorem canonical_shift (x : X) (s : ℝ) :
    canonical (shift x s) = shift (canonical x) s :=
  Push.id.push_shift (X := X) (Y := F (Obj X)) x s

theorem canonical_clip (x : X) (a b : ℝ) :
    canonical (clip x a b) = clip (canonical x) a b :=
  Push.id.push_clip (X := X) (Y := F (Obj X)) x a b

theorem canonical_dil (s : ℝ) (x : X) :
    canonical (dil s x) = dil s (canonical x) :=
  Push.id.push_dil (X := X) (Y := F (Obj X)) s x

theorem canonical_ind (U : Obj X) :
    canonical (ind U : X) = indic U :=
  Push.id.push_ind (X := X) (Y := F (Obj X)) U

theorem canonical_inf (x y : X) :
    canonical (x ⊓ y) = canonical x ⊓ canonical y :=
  Embed.id.push_inf (X := X) (Y := F (Obj X)) x y

theorem canonical_sup (x y : X) :
    canonical (x ⊔ y) = canonical x ⊔ canonical y :=
  Embed.id.push_sup (X := X) (Y := F (Obj X)) x y

theorem canonical_cadd (x y : X) :
    canonical (cadd x y) = cadd (canonical x) (canonical y) :=
  Embed.id.push_cadd (X := X) (Y := F (Obj X)) x y

theorem canonical_chord (x y : X) (t : I) :
    canonical (chord x y t) = chord (canonical x) (canonical y) t :=
  Embed.id.push_chord (X := X) (Y := F (Obj X)) x y t

theorem gap_canonical (x y : X) :
    gap (canonical x) (canonical y) = gap x y :=
  (Embed.id.gap_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem pair_canonical (x y : X) :
    pair (canonical x) (canonical y) = pair x y :=
  (Embed.id.pair_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem len_canonical (x : X) :
    len (canonical x) = len x :=
  (Embed.id.toGrade.len_push (X := X) (Y := F (Obj X)) x).trans (one_mul _)

theorem displ_canonical (x y : X) :
    displ (canonical x) (canonical y) = displ x y := by
  simpa only [canonical, ENNReal.ofReal_one, one_smul] using
    Embed.id.displ_push (X := X) (Y := F (Obj X)) x y

theorem simple_canonical {x : X} : Simple (canonical x) ↔ Simple x := by
  unfold Simple
  rw [funext (cut_canonical x)]

end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {X : C.Ob}

theorem Cut.rate_flag (U : C.Cut) : rate U.Flag = len U := rate_F (Set.Iic U)

theorem Ob.rate_flag (X : C.Ob) : rate X.Flag = X.rk := X.full.rate_flag

theorem atCut_zero (t : ℝ) : (0 : U.Flag).atCut t = if t ≤ 0 then U else ⊥ := by
  rw [F.atCut, cut_zero]; split <;> rfl

theorem atCut_anchor (a t : ℝ) :
    (anchor a : U.Flag).atCut t = if t ≤ a then U else ⊥ := by
  rw [F.atCut, cut_anchor]; split <;> rfl

theorem atCut_indic (A : Set.Iic U) (t : ℝ) :
    (indic A).atCut t = if t ≤ 0 then U else if t ≤ 1 then (A : C.Cut) else ⊥ := by
  rw [F.atCut, indic, cut_ind]
  split
  · rfl
  · split <;> rfl

theorem atCut_shift (x : U.Flag) (s t : ℝ) :
    (shift x s).atCut t = x.atCut (t - s) :=
  congrArg Subtype.val (cut_shift ..)

theorem atCut_clip (x : U.Flag) (a b t : ℝ) :
    (clip x a b).atCut t = if t ≤ a then U else if t ≤ b then x.atCut t else ⊥ := by
  rw [F.atCut, cut_clip]
  split
  · rfl
  · split <;> rfl

theorem atCut_dil {a : ℝ} (ha : 0 < a) (x : U.Flag) (t : ℝ) :
    (dil a x).atCut t = x.atCut (t / a) :=
  congrArg Subtype.val (cut_dil ha ..)

theorem atCut_inf (x y : U.Flag) (t : ℝ) :
    (x ⊓ y).atCut t = x.atCut t ⊓ y.atCut t :=
  congrArg Subtype.val (cut_inf x y t)

theorem atCut_sup (x y : U.Flag) (t : ℝ) :
    (x ⊔ y).atCut t = x.atCut t ⊔ y.atCut t :=
  congrArg Subtype.val (cut_sup x y t)

theorem Cut.ofCuts_eq {g : ℝ → C.Cut} {x : U.Flag} (h : ∀ t, g t = x.atCut t) :
    U.ofCuts g = x := by
  rw [funext h, ofCuts_atCut]

theorem Ob.ofCuts_eq {g : ℝ → C.Cut} {x : X.Flag} (h : ∀ t, g t = x.atCut t) :
    X.ofCuts g = x := Cut.ofCuts_eq h

theorem simple_iff_atCut {x : U.Flag} :
    Simple x ↔ (Set.range x.atCut).Finite := by
  have h : Set.range x.atCut = Subtype.val '' (Set.range (cut x) : Set (Set.Iic U)) :=
    Set.range_comp _ _
  rw [h, Set.finite_image_iff Subtype.val_injective.injOn]
  rfl

theorem atCut_pushF {M : Type*} [RankLat M] {f : M → Set.Iic U} {c : ℝ}
    (h : Push c f) (x : F M) (t : ℝ) :
    (pushF f x).atCut t = f (cut x t) :=
  congrArg Subtype.val (h.cut_pushF x t)

end Conjectures.Bsd.SeedC03.Sheet

end P14PushFlags

section P14Via

namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}

open scoped unitInterval

structure Via (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f U = V
  gap_f {A B} : A ≤ U → B ≤ U → Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap (f A) (f B) ≤ c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap A B
  eq (x) : F x = V.ofCuts fun t => f (x.atCut t)

structure ViaGrade (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends Via c f F where
  len_f {A} : A ≤ U → Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (f A) = c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len A

structure ViaEmbed (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends ViaGrade c f F where
  inf_f {A B} : A ≤ U → B ≤ U → f (A ⊓ B) = f A ⊓ f B

variable {c : ℝ} {f : C.Cut → D.Cut} {F : U.Flag → V.Flag}

namespace Via

variable (h : Via c f F)
include h

theorem mono_f {A B} (ab : A ≤ B) (b : B ≤ U) : f A ≤ f B := by
  have k := h.gap_f (ab.trans b) b
  rw [gap_eq_zero.mpr ab, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

theorem le {A} (a : A ≤ U) : f A ≤ V :=
  (h.mono_f a le_rfl).trans h.top.le

def cutMap (A : Set.Iic U) : Set.Iic V :=
  ⟨f A, h.le A.2⟩

theorem push : Push c h.cutMap where
  nonneg := h.nonneg
  bot := Subtype.ext h.bot
  top := Subtype.ext h.top
  gap_le A B := h.gap_f A.2 B.2

theorem function_eq : F = pushF h.cutMap :=
  funext fun x => (h.eq x).trans <| Cut.ofCuts_eq fun t => by
    rw [atCut_pushF h.push]; rfl

theorem cut (x : U.Flag) (t : ℝ) : (F x).atCut t = f (x.atCut t) := by
  rw [h.function_eq, atCut_pushF h.push]
  rfl

theorem map_mono : Monotone F := by
  rw [h.function_eq]
  apply h.push.pushF_mono

theorem map_zero : F 0 = 0 := by
  rw [h.function_eq]
  apply h.push.pushF_zero

theorem map_shift (x : U.Flag) (s : ℝ) : F (shift x s) = shift (F x) s := by
  rw [h.function_eq]
  apply h.push.pushF_shift

theorem map_anchor (s : ℝ) : F (anchor s) = anchor s := by
  rw [h.function_eq]
  apply h.push.pushF_anchor

theorem map_dil (s : ℝ) (x : U.Flag) : F (dil s x) = dil s (F x) := by
  rw [h.function_eq]
  apply h.push.pushF_dil

theorem map_clip (x : U.Flag) (a b : ℝ) : F (clip x a b) = clip (F x) a b := by
  rw [h.function_eq]
  apply h.push.pushF_clip

theorem gap_map_le (x y : U.Flag) : gap (F x) (F y) ≤ c * gap x y := by
  rw [h.function_eq]
  apply h.push.gap_pushF_le

theorem d1_map_le (x y : U.Flag) : d1 (F x) (F y) ≤ c * d1 x y := by
  rw [h.function_eq]
  apply h.push.d1_pushF_le

theorem call_map_le (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s ≤ c * call x y s := by
  rw [h.function_eq]
  apply h.push.call_pushF_le

theorem dist_map_sq_le (x y : U.Flag) : dist (F x) (F y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.push.dist_pushF_sq_le

theorem size_map_sq_le (x : U.Flag) : size (F x) ^ 2 ≤ c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.push.size_pushF_sq_le

theorem lipschitz_map : LipschitzWith (Real.sqrt c).toNNReal F := by
  rw [h.function_eq]
  apply h.push.lipschitz_pushF

theorem continuous_map : Continuous F := by
  rw [h.function_eq]
  apply h.push.continuous_pushF

theorem map_chord {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_chord e

theorem map_cadd {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_cadd e

theorem simple {x : U.Flag} (hx : Simple x) : Simple (F x) := by
  rw [h.function_eq]; exact hx.pushF h.push

theorem inCap {x : U.Flag} {a b : ℝ} (hx : InCap a b x) : InCap a b (F x) :=
  ⟨(h.map_anchor _).symm.le.trans (h.map_mono hx.1),
    (h.map_mono hx.2).trans (h.map_anchor _).le⟩

theorem map_indic {A : Set.Iic U} {B : Set.Iic V} (he : f A = B) :
    F (indic A) = indic B := by
  rw [h.function_eq, h.push.pushF_indic]
  exact congrArg indic (Subtype.ext he)

end Via

namespace ViaGrade

variable (h : ViaGrade c f F)
include h

theorem grade : Grade c h.cutMap where
  nonneg := h.nonneg
  top := h.push.top
  mono := fun _ B e => h.mono_f e B.2
  len_eq A := h.len_f A.2

theorem marginal_map (x : U.Flag) :
    displ 0 (F x) = ENNReal.ofReal c • displ 0 x := by
  rw [h.function_eq]
  apply h.grade.marginal_pushF

theorem len_map (x : U.Flag) : len (F x) = c * len x := by
  rw [h.function_eq]
  apply h.grade.len_pushF

theorem size_map_sq (x : U.Flag) : size (F x) ^ 2 = c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.grade.size_pushF_sq

theorem le_pair_map (x y : U.Flag) :
    c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x y ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (F x) (F y) := by
  rw [h.function_eq]
  apply h.grade.le_pair_pushF

theorem displ_map_of_dist {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq] at e ⊢
  apply h.grade.displ_pushF_of_dist e

end ViaGrade

namespace ViaEmbed

variable (h : ViaEmbed c f F)
include h

theorem embed : Embed c h.cutMap where
  toGrade := h.grade
  inf A B := Subtype.ext (h.inf_f A.2 B.2)

theorem gap_map (x y : U.Flag) :
    gap (F x) (F y) = c * gap x y := by
  rw [h.function_eq]
  apply h.embed.gap_pushF

theorem call_map (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s = c * call x y s := by
  rw [h.function_eq]
  apply h.embed.call_pushF

theorem displ_map (x y : U.Flag) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq]
  apply h.embed.displ_pushF

theorem dist_map_sq (x y : U.Flag) :
    dist (F x) (F y) ^ 2 = c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.embed.dist_pushF_sq

theorem pair_map (x y : U.Flag) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (F x) (F y) = c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair x y := by
  rw [h.function_eq]
  apply h.embed.pair_pushF

theorem map_chord (x y : U.Flag) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq]
  apply h.embed.pushF_chord

theorem map_cadd (x y : U.Flag) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq]
  apply h.embed.pushF_cadd

theorem map_inf (x y : U.Flag) :
    F (x ⊓ y) = F x ⊓ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_inf

theorem map_sup (x y : U.Flag) :
    F (x ⊔ y) = F x ⊔ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_sup

end ViaEmbed

theorem Via.dist_map_le (h : Via 1 f F) (x y : U.Flag) : dist (F x) (F y) ≤ dist x y :=
  le_of_sq_le_sq (by simpa only [one_mul] using h.dist_map_sq_le x y) dist_nonneg

theorem ViaEmbed.dist_map (h : ViaEmbed 1 f F) (x y : U.Flag) : dist (F x) (F y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((h.dist_map_sq x y).trans (one_mul _))

theorem ViaEmbed.isometry (h : ViaEmbed 1 f F) : Isometry F :=
  Isometry.of_dist_eq h.dist_map

variable {E : Sheet} [E.Length] [E.Complete] {W : E.Cut}
variable {d : ℝ} {g : D.Cut → E.Cut} {G : V.Flag → W.Flag}

theorem Via.comp (hg : Via d g G) (hf : Via c f F) :
    Via (d * c) (g ∘ f) (G ∘ F) where
  nonneg := mul_nonneg hg.nonneg hf.nonneg
  bot := (congrArg g hf.bot).trans hg.bot
  top := (congrArg g hf.top).trans hg.top
  gap_f a b := by
    rw [mul_assoc]
    exact (hg.gap_f (hf.le a) (hf.le b)).trans
      (mul_le_mul_of_nonneg_left (hf.gap_f a b) hg.nonneg)
  eq x := Eq.symm (Cut.ofCuts_eq fun t => by
    rw [Function.comp_apply, Function.comp_apply, hg.cut, hf.cut])

theorem ViaGrade.comp (hg : ViaGrade d g G) (hf : ViaGrade c f F) :
    ViaGrade (d * c) (g ∘ f) (G ∘ F) where
  toVia := hg.toVia.comp hf.toVia
  len_f a := by rw [Function.comp_apply, hg.len_f (hf.le a), hf.len_f a, mul_assoc]

theorem ViaEmbed.comp (hg : ViaEmbed d g G) (hf : ViaEmbed c f F) :
    ViaEmbed (d * c) (g ∘ f) (G ∘ F) where
  toViaGrade := hg.toViaGrade.comp hf.toViaGrade
  inf_f a b := (congrArg g (hf.inf_f a b)).trans (hg.inf_f (hf.le a) (hf.le b))

theorem viaEmbed_id (U : C.Cut) : ViaEmbed 1 id (id : U.Flag → U.Flag) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_f _ _ := by simp
  eq x := (Cut.ofCuts_atCut x).symm
  len_f _ := by simp
  inf_f _ _ := rfl

theorem Ob.Flag.via_rebase {X Y : C.Ob} (e : X = Y) :
    ViaEmbed 1 (fun t => t) (fun x : X.Flag => x.rebase Y) := by
  subst Y
  have h : (fun x : X.Flag => x.rebase X) = (fun t => t) :=
    funext fun x => Cut.ofCuts_atCut x
  rw [h]
  exact viaEmbed_id _

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {X Y Z : C.Ob} {f g : C.Arr}

theorem Epi.via (e : f.Epi) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    Via 1 f.map (f.pushFlag Y : X.Flag → Y.Flag) where
  nonneg := zero_le_one
  bot := map_bot _
  top := (map_full h.src).trans (e.trans (congrArg Ob.full h.tgt))
  gap_f _ _ := by rw [one_mul]; exact gap_map_le ..
  eq _ := rfl

theorem Mono.via (m : f.Mono) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    Via 1 f.comap (f.pullFlag X : Y.Flag → X.Flag) where
  nonneg := zero_le_one
  bot := m
  top := (comap_full h.tgt).trans (congrArg Ob.full h.src)
  gap_f _ _ := by rw [one_mul]; exact gap_comap_le ..
  eq _ := rfl

theorem Iso.via (i : f.Iso) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    ViaEmbed 1 f.map (f.pushFlag Y : X.Flag → Y.Flag) where
  toVia := i.epi.via h
  len_f ha := by rw [one_mul]; apply i.mono.len_map; rwa [h.src]
  inf_f _ _ := i.mono.map_inf ..

theorem Iso.via_pull (i : f.Iso) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    ViaEmbed 1 f.comap (f.pullFlag X : Y.Flag → X.Flag) where
  toVia := i.mono.via h
  len_f ha := by
    rw [one_mul, i.mono.len_comap, show f.im = Y.full from i.epi.trans
      (congrArg Ob.full h.tgt), inf_eq_right.mpr ha]
  inf_f _ _ := comap_inf ..

theorem Iso.pullFlag_pushFlag (i : f.Iso) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (x : X.Flag) :
    f.pullFlag X (f.pushFlag Y x) = x :=
  atCut_ext fun t => by
    rw [(i.via_pull h).cut, (i.via h).cut]
    exact i.mono.comap_map (by rw [h.src]; exact x.atCut_le t)

theorem Iso.pushFlag_pullFlag (i : f.Iso) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (x : Y.Flag) :
    f.pushFlag Y (f.pullFlag X x) = x :=
  atCut_ext fun t => by
    rw [(i.via h).cut, (i.via_pull h).cut]
    exact i.epi.map_comap (by rw [h.tgt]; exact x.atCut_le t)

@[simp] theorem pushFlag_id (x : X.Flag) : X.id.pushFlag X x = x :=
  Ob.ofCuts_eq fun t => by rw [Ob.map_id, inf_eq_left.mpr (x.atCut_le t)]

@[simp] theorem pullFlag_id (x : X.Flag) : X.id.pullFlag X x = x :=
  Ob.ofCuts_eq fun t => by rw [Ob.comap_id, inf_eq_left.mpr (x.atCut_le t)]

theorem pushFlag_comp (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (e : f.Epi) (x : X.Flag) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).pushFlag Z x = g.pushFlag Z (f.pushFlag Y x) := by
  rw [pushFlag, pushFlag]
  apply congrArg
  funext t
  rw [map_comp, (e.via hf).cut]

theorem pullFlag_comp (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (hg : (Conjectures.Bsd.SeedC03.Sheet.Arr.On g Y Z)) (m : g.Mono) (x : Z.Flag) :
    ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp g f)).pullFlag X x = f.pullFlag X (g.pullFlag Y x) := by
  rw [pullFlag, pullFlag]
  apply congrArg
  funext t
  rw [comap_comp, (m.via hg).cut]
  exact hf.tgt.trans hg.src.symm

end Conjectures.Bsd.SeedC03.Sheet.Arr

end P14Via

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
ShaFiniteness/Flags/Interval.lean
ShaFiniteness/Flags/Product.lean
ShaFiniteness/Direct/Blocks.lean
ShaFiniteness/Direct/Mix.lean
ShaFiniteness/Direct/Restr.lean
ShaFiniteness/Flags/ProductFlag.lean
ShaFiniteness/Direct/Metric.lean
BSD/RADCOM/C05/Geom/Width.lean
BSD/RADCOM/C05/Geom/WidthBasic.lean
BSD/RADCOM/C05/Geom/WidthLaw.lean
BSD/RADCOM/C05/Geom/Push.lean
BSD/RADCOM/C05/Geom/AtCut.lean
BSD/RADCOM/C05/Geom/Via.lean
BSD/RADCOM/C05/Geom/ArrFlag.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
