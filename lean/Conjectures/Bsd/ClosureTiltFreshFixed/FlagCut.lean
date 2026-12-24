import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat

/-!
Flag geometry helpers for `Conjectures.Bsd.ClosureTiltFreshFixed`:
cylinder cuts, `len_tensorFlag`, `mul_le_tensorFlag`, `tensorFlag_shift`,
finite step grids `SGrid`, `len`/`pair` step formulas, and `dense_rFlag`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Geom

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH

section CutMul

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]

private lemma gap_eq_sup_sub {L : Type*} [ValLat L] (a b : L) :
    HeckeWeil.AR.gap a b = len (a ⊔ b) - len b := by
  have hv := len_val a b; unfold HeckeWeil.AR.gap; linarith

private lemma gap_mul_right {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ X.full) (hV : V ≤ X.full) :
    HeckeWeil.AR.gap (U * Y.full) (V * Y.full) = len Y.full * HeckeWeil.AR.gap U V := by
  rw [gap_eq_sup_sub, gap_eq_sup_sub, ← Rectangle.sup_mul,
    ProductLength.len_mul (sup_le hU hV) le_rfl, ProductLength.len_mul hV le_rfl]
  ring

private lemma gap_mul_left {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ Y.full) (hV : V ≤ Y.full) :
    HeckeWeil.AR.gap (X.full * U) (X.full * V) = len X.full * HeckeWeil.AR.gap U V := by
  rw [gap_eq_sup_sub, gap_eq_sup_sub, ← Rectangle.mul_sup,
    ProductLength.len_mul le_rfl (sup_le hU hV), ProductLength.len_mul le_rfl hV]
  ring

private lemma d1_mul_right {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ X.full) (hV : V ≤ X.full) :
    d1 (U * Y.full) (V * Y.full) = len Y.full * d1 U V := by
  unfold d1; rw [gap_mul_right hU hV, gap_mul_right hV hU]; ring

private lemma d1_mul_left {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ Y.full) (hV : V ≤ Y.full) :
    d1 (X.full * U) (X.full * V) = len X.full * d1 U V := by
  unfold d1; rw [gap_mul_left hU hV, gap_mul_left hV hU]; ring

variable [C.Complete]

theorem isFil_lFlag (X Y : C.Ob) (x : X.Flag) :
    IsFil (fun t => (X * Y).full.bound (atCut x t * Y.full)) := by
  have hle : ∀ t, atCut x t * Y.full ≤ (X * Y).full := fun t => by
    rw [Rectangle.full_mul]; exact mul_mono_left (atCut_le x t)
  have hval : ∀ t, ((X * Y).full.bound (atCut x t * Y.full) : C.Cut) = atCut x t * Y.full :=
    fun t => inf_eq_left.mpr (hle t)
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    change ((X * Y).full.bound (atCut x t * Y.full) : C.Cut) ≤
      ((X * Y).full.bound (atCut x s * Y.full) : C.Cut)
    rw [hval, hval]; exact mul_mono_left (atCut_antitone x hst)
  · intro t
    have hcont : Continuous (fun u : Set.Iic X.full =>
        (X * Y).full.bound ((u : C.Cut) * Y.full)) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨len Y.full, Cut.len_nonneg _⟩) fun u v => ?_).continuous
      change dist ((X * Y).full.bound ((u : C.Cut) * Y.full) : C.Cut)
          ((X * Y).full.bound ((v : C.Cut) * Y.full) : C.Cut) ≤
        len Y.full * dist (u : C.Cut) (v : C.Cut)
      have hu : (u : C.Cut) * Y.full ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_left u.2
      have hv : (v : C.Cut) * Y.full ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_left v.2
      rw [show ((X * Y).full.bound ((u : C.Cut) * Y.full) : C.Cut) = (u : C.Cut) * Y.full from inf_eq_left.mpr hu,
          show ((X * Y).full.bound ((v : C.Cut) * Y.full) : C.Cut) = (v : C.Cut) * Y.full from inf_eq_left.mpr hv,
          Cut.dist_eq, Cut.dist_eq, d1_mul_right u.2 v.2]
    exact (hcont.continuousAt.continuousWithinAt).comp ((isFil_cut x).left t) (mapsTo_univ _ _)
  · have htot : total (Set.Iic (X * Y).full) = len Y.full * total (Set.Iic X.full) := by
      change len (X * Y).full = len Y.full * len X.full
      rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl, mul_comm]
    have hEq : (fun t => (1 + |t|) * tailLen (fun s => (X * Y).full.bound (atCut x s * Y.full)) t) =
        fun t => len Y.full * ((1 + |t|) * tailLen (cut x) t) := by
      funext t; unfold tailLen
      change (1 + |t|) * (len (((X * Y).full.bound (atCut x t * Y.full) : C.Cut)) -
          if t ≤ 0 then total (Set.Iic (X * Y).full) else 0) =
        len Y.full * ((1 + |t|) * (len (atCut x t) - if t ≤ 0 then total (Set.Iic X.full) else 0))
      rw [hval, ProductLength.len_mul (atCut_le x t) le_rfl, htot]; split_ifs <;> ring
    rw [hEq]; exact (isFil_cut x).tail.const_mul _

theorem isFil_rFlag (X Y : C.Ob) (y : Y.Flag) :
    IsFil (fun t => (X * Y).full.bound (X.full * atCut y t)) := by
  have hle : ∀ t, X.full * atCut y t ≤ (X * Y).full := fun t => by
    rw [Rectangle.full_mul]; exact mul_mono_right (atCut_le y t)
  have hval : ∀ t, ((X * Y).full.bound (X.full * atCut y t) : C.Cut) = X.full * atCut y t :=
    fun t => inf_eq_left.mpr (hle t)
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    change ((X * Y).full.bound (X.full * atCut y t) : C.Cut) ≤
      ((X * Y).full.bound (X.full * atCut y s) : C.Cut)
    rw [hval, hval]; exact mul_mono_right (atCut_antitone y hst)
  · intro t
    have hcont : Continuous (fun u : Set.Iic Y.full =>
        (X * Y).full.bound (X.full * (u : C.Cut))) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨len X.full, Cut.len_nonneg _⟩) fun u v => ?_).continuous
      change dist ((X * Y).full.bound (X.full * (u : C.Cut)) : C.Cut)
          ((X * Y).full.bound (X.full * (v : C.Cut)) : C.Cut) ≤
        len X.full * dist (u : C.Cut) (v : C.Cut)
      have hu : X.full * (u : C.Cut) ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_right u.2
      have hv : X.full * (v : C.Cut) ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_right v.2
      rw [show ((X * Y).full.bound (X.full * (u : C.Cut)) : C.Cut) = X.full * (u : C.Cut) from inf_eq_left.mpr hu,
          show ((X * Y).full.bound (X.full * (v : C.Cut)) : C.Cut) = X.full * (v : C.Cut) from inf_eq_left.mpr hv,
          Cut.dist_eq, Cut.dist_eq, d1_mul_left u.2 v.2]
    exact (hcont.continuousAt.continuousWithinAt).comp ((isFil_cut y).left t) (mapsTo_univ _ _)
  · have htot : total (Set.Iic (X * Y).full) = len X.full * total (Set.Iic Y.full) := by
      change len (X * Y).full = len X.full * len Y.full
      rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
    have hEq : (fun t => (1 + |t|) * tailLen (fun s => (X * Y).full.bound (X.full * atCut y s)) t) =
        fun t => len X.full * ((1 + |t|) * tailLen (cut y) t) := by
      funext t; unfold tailLen
      change (1 + |t|) * (len (((X * Y).full.bound (X.full * atCut y t) : C.Cut)) -
          if t ≤ 0 then total (Set.Iic (X * Y).full) else 0) =
        len X.full * ((1 + |t|) * (len (atCut y t) - if t ≤ 0 then total (Set.Iic Y.full) else 0))
      rw [hval, ProductLength.len_mul le_rfl (atCut_le y t), htot]; split_ifs <;> ring
    rw [hEq]; exact (isFil_cut y).tail.const_mul _

theorem cut_lFlag (X Y : C.Ob) (x : X.Flag) (t : ℝ) :
    cut (X.lFlag Y x) t = (X * Y).full.bound (atCut x t * Y.full) := by
  exact congrFun (cut_assemble (isFil_lFlag X Y x)) t

theorem cut_rFlag (X Y : C.Ob) (y : Y.Flag) (t : ℝ) :
    cut (X.rFlag Y y) t = (X * Y).full.bound (X.full * atCut y t) := by
  exact congrFun (cut_assemble (isFil_rFlag X Y y)) t

theorem atCut_lFlag (X Y : C.Ob) (x : X.Flag) (t : ℝ) :
    (X.lFlag Y x).atCut t = x.atCut t * Y.full := by
  rw [show (X.lFlag Y x).atCut t = (cut (X.lFlag Y x) t).1 from rfl, cut_lFlag]
  exact inf_eq_left.mpr (by rw [Rectangle.full_mul]; exact mul_mono_left (atCut_le x t))

theorem atCut_rFlag (X Y : C.Ob) (y : Y.Flag) (t : ℝ) :
    (X.rFlag Y y).atCut t = X.full * y.atCut t := by
  rw [show (X.rFlag Y y).atCut t = (cut (X.rFlag Y y) t).1 from rfl, cut_rFlag]
  exact inf_eq_left.mpr (by rw [Rectangle.full_mul]; exact mul_mono_right (atCut_le y t))

theorem len_lFlag (X Y : C.Ob) (x : X.Flag) : len (X.lFlag Y x) = Y.rk * len x := by
  rw [len_eq_cut, len_eq_cut, ← integral_const_mul]
  congr 1; funext t; unfold tailLen
  have htot : total (Set.Iic (X * Y).full) = len Y.full * total (Set.Iic X.full) := by
    change len (X * Y).full = len Y.full * len X.full
    rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl, mul_comm]
  change len ((X.lFlag Y x).atCut t) - (if t ≤ 0 then total (Set.Iic (X * Y).full) else 0) =
    len Y.full * (len (x.atCut t) - if t ≤ 0 then total (Set.Iic X.full) else 0)
  rw [atCut_lFlag, ProductLength.len_mul (atCut_le x t) le_rfl, htot]
  split_ifs <;> ring

theorem len_rFlag (X Y : C.Ob) (y : Y.Flag) : len (X.rFlag Y y) = X.rk * len y := by
  rw [len_eq_cut, len_eq_cut, ← integral_const_mul]
  congr 1; funext t; unfold tailLen
  have htot : total (Set.Iic (X * Y).full) = len X.full * total (Set.Iic Y.full) := by
    change len (X * Y).full = len X.full * len Y.full
    rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
  change len ((X.rFlag Y y).atCut t) - (if t ≤ 0 then total (Set.Iic (X * Y).full) else 0) =
    len X.full * (len (y.atCut t) - if t ≤ 0 then total (Set.Iic Y.full) else 0)
  rw [atCut_rFlag, ProductLength.len_mul le_rfl (atCut_le y t), htot]
  split_ifs <;> ring

theorem len_tensorFlag (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) :
    len (X.tensorFlag Y x y) = Y.rk * len x + X.rk * len y := by
  rw [Ob.tensorFlag, len_cadd, len_lFlag, len_rFlag]

theorem lFlag_shift (X Y : C.Ob) (x : X.Flag) (a : ℝ) :
    X.lFlag Y (shift x a) = shift (X.lFlag Y x) a := by
  apply atCut_ext; intro t
  rw [atCut_lFlag, show (shift x a).atCut t = x.atCut (t - a) from congrArg Subtype.val (cut_shift x a t),
    show (shift (X.lFlag Y x) a).atCut t = (X.lFlag Y x).atCut (t - a) from congrArg Subtype.val (cut_shift _ a t),
    atCut_lFlag]

theorem rFlag_shift (X Y : C.Ob) (y : Y.Flag) (b : ℝ) :
    X.rFlag Y (shift y b) = shift (X.rFlag Y y) b := by
  apply atCut_ext; intro t
  rw [atCut_rFlag, show (shift y b).atCut t = y.atCut (t - b) from congrArg Subtype.val (cut_shift y b t),
    show (shift (X.rFlag Y y) b).atCut t = (X.rFlag Y y).atCut (t - b) from congrArg Subtype.val (cut_shift _ b t),
    atCut_rFlag]

theorem tensorFlag_shift (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) (a b : ℝ) :
    X.tensorFlag Y (shift x a) (shift y b) = shift (X.tensorFlag Y x y) (a + b) := by
  rw [Ob.tensorFlag, lFlag_shift, rFlag_shift, cadd_shift_left, cadd_shift_right,
    shift_shift, add_comm, Ob.tensorFlag]

private lemma seen_le_iff_loc {Z : Type*} [Flags Z] [CutTheory Z] {S : Set Z}
    {μ : Measure (Z → ℝ)} {c : ℝ} (h : ScoreLaw S μ c) (hs : MaxFlat S)
    {U V : Obj Z} (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · apply inf_eq_left.mp
    apply eq_of_len_eq inf_le_left
    apply mul_left_cancel₀ hc
    rw [← h.measure_seen (hs.patch.inf_mem hu hv), ← h.measure_seen hu]
    apply measureReal_congr
    refine (h.seen_inf hu hv).trans ?_
    filter_upwards [hle] with ω hω
    exact ⟨fun hw => (Set.mem_inter_iff _ _ _).mp hw |>.1,
      fun hw => (Set.mem_inter_iff _ _ _).mpr ⟨hw, hω hw⟩⟩
  · have e := h.seen_inf hu hv
    rw [inf_eq_left.mpr hle] at e
    filter_upwards [e] with ω hω hw
    exact ((Set.mem_inter_iff _ _ _).mp (hω.mp hw)).2

theorem inf_le_cut_cadd_loc {Z : Type*} [Flags Z] [CutTheory Z] [ScoreTheory Z]
    (x y : Z) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy b
  apply (seen_le_iff_loc h hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _) one_ne_zero).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b,
    h.seen_cut hz (a + b), h.ae_cadd hx hy] with ω hi ha hb hzz hc hw
  have h1 : ω ∈ seen (cut x a) ∩ seen (cut y b) := hi.mp hw
  exact hzz.mpr ((add_le_add (ha.mp h1.1) (hb.mp h1.2)).trans_eq hc.symm)

theorem mul_le_tensorFlag (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) (s t : ℝ) :
    x.atCut s * y.atCut t ≤ (X.tensorFlag Y x y).atCut (s + t) := by
  have h : (X.lFlag Y x).atCut s ⊓ (X.rFlag Y y).atCut t ≤
      (X.tensorFlag Y x y).atCut (s + t) :=
    inf_le_cut_cadd_loc (X.lFlag Y x) (X.rFlag Y y) s t
  rw [atCut_lFlag, atCut_rFlag] at h
  exact (le_inf (mul_mono_right (atCut_le y t)) (mul_mono_left (atCut_le x s))).trans h

end CutMul

section SimpleGrid

/-- Strictly increasing grid starting at `0` supporting a flag `x` with `anchor 0 ≤ x`. -/
structure SGrid {X : Type*} [Flags X] (x : X) where
  n : ℕ
  val : Fin (n + 1) → ℝ
  strictMono : StrictMono val
  zero_eq : val 0 = 0
  hi_bot : ∀ t, val (Fin.last n) < t → cut x t = ⊥
  const : ∀ (i : Fin n) {t : ℝ}, val i.castSucc < t → t ≤ val i.succ →
    cut x t = cut x (val i.succ)

namespace SGrid

variable {X : Type*} [Flags X] [CutTheory X] {x : X}

lemma nonneg (g : SGrid x) (i : Fin (g.n + 1)) : 0 ≤ g.val i :=
  g.zero_eq ▸ g.strictMono.monotone (Fin.zero_le i)

lemma jump_pos (g : SGrid x) (i : Fin g.n) : 0 < g.val i.succ - g.val i.castSucc :=
  sub_pos.mpr (g.strictMono i.castSucc_lt_succ)

lemma cut_eq_top_of_le (g : SGrid x) (h0 : anchor 0 ≤ x) {t : ℝ} (ht : t ≤ 0) :
    cut x t = ⊤ :=
  (top_le_iff.mp ((anchor_le_iff.mp h0) ▸ antitone_cut x ht))

lemma exists_of_simple_nonneg (hx : Simple x) (h0 : anchor 0 ≤ x) :
    ∃ g : SGrid x, True := by
  classical
  obtain ⟨a, b, _, hb⟩ := hx.capped
  let b' := max 0 b
  have hx_bot : ∀ t, b' < t → cut x t = ⊥ := fun t ht =>
    le_anchor_iff.mp hb t ((le_max_right 0 b).trans_lt ht)
  have hfin : (range (cut x)).Finite := hx
  have hpts_fin : ∃ S : Finset ℝ, (0 : ℝ) ∈ S ∧ b' ∈ S ∧
      ∀ t ∈ Ioc 0 b', ∃ s ∈ S, t ≤ s ∧ cut x t = cut x s := by
    let A (c : Obj X) := {t : ℝ | t ≤ b' ∧ cut x t = c}
    let f (c : Obj X) : ℝ := if (A c).Nonempty then sSup (A c) else 0
    have hfin' := hfin
    let S : Finset ℝ := ({0, b'} : Finset ℝ) ∪ (hfin'.toFinset.image f)
    refine ⟨S, by simp [S], by simp [S], ?_⟩
    intro t ht
    let c := cut x t
    have hne : (A c).Nonempty := ⟨t, ht.2, rfl⟩
    have hbdd : BddAbove (A c) := ⟨b', fun _ hu => hu.1⟩
    have hfc_eq : f c = sSup (A c) := by dsimp [f]; rw [ite_eq_left hne]
    have hmem : f c ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image, Finite.mem_toFinset]
      right; exact ⟨c, mem_range_self t, rfl⟩
    have ht_le : t ≤ f c := hfc_eq ▸ le_csSup hbdd ⟨ht.2, rfl⟩
    have hfc_le : f c ≤ b' := hfc_eq ▸ csSup_le hne fun _ hu => hu.1
    have hcut_fc : cut x (f c) = c := by
      obtain ⟨u, _, hu_lim, hu_mem⟩ := exists_seq_tendsto_sSup hne hbdd
      have hle_u : ∀ k, u k ≤ sSup (A c) := fun k => le_csSup hbdd (hu_mem k)
      have hlim_within : Tendsto u atTop (𝓝[Iic (sSup (A c))] (sSup (A c))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall hle_u)
      have hcut_lim : Tendsto (fun k => cut x (u k)) atTop (𝓝 (cut x (sSup (A c)))) :=
        ((isFil_cut x).left (sSup (A c))).tendsto.comp hlim_within
      have hconst_lim : Tendsto (fun k => cut x (u k)) atTop (𝓝 c) :=
        tendsto_const_nhds.congr fun k => ((hu_mem k).2).symm
      rw [hfc_eq]; exact tendsto_nhds_unique hcut_lim hconst_lim
    exact ⟨f c, hmem, ht_le, hcut_fc.symm⟩
  obtain ⟨S, hS0, hSb, hSspec⟩ := hpts_fin
  let S' : Finset ℝ := S.filter (fun t => 0 ≤ t ∧ t ≤ b')
  have hS'0 : (0 : ℝ) ∈ S' := Finset.mem_filter.mpr ⟨hS0, le_rfl, le_max_left 0 b⟩
  have hS'b : b' ∈ S' := Finset.mem_filter.mpr ⟨hSb, le_max_left 0 b, le_rfl⟩
  let L := S'.sort (· ≤ ·)
  have hL_len : 0 < L.length := List.length_pos_of_mem ((Finset.mem_sort _).mpr hS'0)
  let n := L.length - 1
  have hn : L.length = n + 1 := (Nat.sub_add_cancel hL_len).symm
  let val : Fin (n + 1) → ℝ := fun i => L[i.val]'(by omega)
  have hmono : StrictMono val := by
    have hsorted := Finset.pairwise_sort S' (· ≤ ·)
    have hnd := Finset.sort_nodup S' (r := (· ≤ ·))
    intro i j hij
    have hiL : i.val < (S'.sort (· ≤ ·)).length := by change i.val < L.length; rw [hn]; exact i.isLt
    have hjL : j.val < (S'.sort (· ≤ ·)).length := by change j.val < L.length; rw [hn]; exact j.isLt
    have hle : val i ≤ val j := List.pairwise_iff_get.mp hsorted ⟨i.val, hiL⟩ ⟨j.val, hjL⟩ hij
    have hne : val i ≠ val j := fun he => by
      have hinj := List.nodup_iff_injective_get.mp hnd (a₁ := ⟨i.val, hiL⟩) (a₂ := ⟨j.val, hjL⟩) he
      exact hij.ne (Fin.ext (Fin.mk.inj hinj))
    exact hle.lt_of_ne hne
  have hmem_val : ∀ i, val i ∈ S' := fun i =>
    (Finset.mem_sort _).mp (List.getElem_mem _)
  have hval_mem : ∀ r ∈ S', ∃ i, val i = r := fun r hr => by
    obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hr)
    exact ⟨⟨k, hn ▸ hk⟩, hkr⟩
  have h0_eq : val 0 = 0 := by
    obtain ⟨i, hi⟩ := hval_mem 0 hS'0
    exact le_antisymm ((hmono.monotone (Fin.zero_le i)).trans_eq hi)
      (Finset.mem_filter.mp (hmem_val 0)).2.1
  have hlast_eq : val (Fin.last n) = b' := by
    obtain ⟨i, hi⟩ := hval_mem b' hS'b
    exact le_antisymm (Finset.mem_filter.mp (hmem_val _)).2.2
      (hi.symm.trans_le (hmono.monotone (Fin.le_last i)))
  refine ⟨⟨n, val, hmono, h0_eq, fun t ht => hx_bot t (hlast_eq ▸ ht), ?_⟩, trivial⟩
  intro i t hlo hhi
  apply le_antisymm
  · have ht_pos : 0 < t := (h0_eq ▸ hmono.monotone (Fin.zero_le i.castSucc)).trans_lt hlo
    have ht_le_b : t ≤ b' := hhi.trans (hlast_eq ▸ hmono.monotone (Fin.le_last i.succ))
    obtain ⟨s, hs, hts, hcs⟩ := hSspec t ⟨ht_pos, ht_le_b⟩
    by_cases hsb : s ≤ b'
    · have hs' : s ∈ S' := Finset.mem_filter.mpr ⟨hs, ht_pos.le.trans hts, hsb⟩
      obtain ⟨j, hj⟩ := hval_mem s hs'
      have hij : i.castSucc < j := by
        by_contra hle; push Not at hle
        exact hlo.not_ge (hts.trans (hj ▸ hmono.monotone hle))
      have hsucc_le : i.succ ≤ j := hij
      rw [hcs, ← hj]; exact antitone_cut x (hmono.monotone hsucc_le)
    · rw [hcs, hx_bot s (lt_of_not_ge hsb)]; exact bot_le
  · exact antitone_cut x hhi

lemma exists_refine (g : SGrid x) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t) :
    ∃ g' : SGrid x, (∀ i, ∃ j, g'.val j = g.val i) ∧ (∀ t ∈ T, ∃ j, g'.val j = t) := by
  classical
  let S : Finset ℝ := (Finset.univ.image g.val) ∪ T
  have hS0 : (0 : ℝ) ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, g.zero_eq⟩)
  let L := S.sort (· ≤ ·)
  have hL_len : 0 < L.length := List.length_pos_of_mem ((Finset.mem_sort _).mpr hS0)
  let n := L.length - 1
  have hn : L.length = n + 1 := (Nat.sub_add_cancel hL_len).symm
  let val : Fin (n + 1) → ℝ := fun i => L[i.val]'(by omega)
  have hmono : StrictMono val := by
    have hsorted := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (r := (· ≤ ·))
    intro i j hij
    have hiL : i.val < (S.sort (· ≤ ·)).length := by change i.val < L.length; rw [hn]; exact i.isLt
    have hjL : j.val < (S.sort (· ≤ ·)).length := by change j.val < L.length; rw [hn]; exact j.isLt
    have hle : val i ≤ val j := List.pairwise_iff_get.mp hsorted ⟨i.val, hiL⟩ ⟨j.val, hjL⟩ hij
    have hne : val i ≠ val j := fun he => by
      have hinj := List.nodup_iff_injective_get.mp hnd (a₁ := ⟨i.val, hiL⟩) (a₂ := ⟨j.val, hjL⟩) he
      exact hij.ne (Fin.ext (Fin.mk.inj hinj))
    exact hle.lt_of_ne hne
  have hmem_val : ∀ i, val i ∈ S := fun i => (Finset.mem_sort _).mp (List.getElem_mem _)
  have hval_mem : ∀ r ∈ S, ∃ i, val i = r := fun r hr => by
    obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hr)
    exact ⟨⟨k, hn ▸ hk⟩, hkr⟩
  have h0_eq : val 0 = 0 := by
    obtain ⟨i, hi⟩ := hval_mem 0 hS0
    have hnn : 0 ≤ val 0 := by
      rcases Finset.mem_union.mp (hmem_val 0) with h | h
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hk ▸ g.nonneg k
      · exact hT _ h
    exact le_antisymm ((hmono.monotone (Fin.zero_le i)).trans_eq hi) hnn
  have hlast_ge : g.val (Fin.last g.n) ≤ val (Fin.last n) := by
    obtain ⟨j, hj⟩ := hval_mem (g.val (Fin.last g.n))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact hj.symm.trans_le (hmono.monotone (Fin.le_last j))
  refine ⟨⟨n, val, hmono, h0_eq, fun t ht => g.hi_bot t (hlast_ge.trans_lt ht), ?_⟩,
    fun i => hval_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
    fun t ht => hval_mem _ (Finset.mem_union_right _ ht)⟩
  intro i t hlo hhi
  by_cases hgt : g.val (Fin.last g.n) < t
  · have hgt' : g.val (Fin.last g.n) < val i.succ := hgt.trans_le hhi
    rw [g.hi_bot t hgt, g.hi_bot _ hgt']
  · push Not at hgt
    have ht_pos : 0 < t := (h0_eq ▸ hmono.monotone (Fin.zero_le i.castSucc)).trans_lt hlo
    have hex_k : ∃ k : Fin g.n, g.val k.castSucc < t ∧ t ≤ g.val k.succ := by
      let P : Fin (g.n + 1) → Prop := fun k => t ≤ g.val k
      have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
      let m := (Finset.univ.filter P).min' hne
      have hm_le : t ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; linarith
      let k : Fin g.n := ⟨m.val - 1, by omega⟩
      have hk_succ : k.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
      refine ⟨k, ?_, hk_succ ▸ hm_le⟩
      by_contra hle; push Not at hle
      have hmin : m ≤ k.castSucc := Finset.min'_le _ k.castSucc
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k.castSucc, show P k.castSucc from hle⟩)
      exact (hk_succ ▸ k.castSucc_lt_succ).not_ge hmin
    obtain ⟨k, hkl, hkr⟩ := hex_k
    obtain ⟨j, hj⟩ := hval_mem (g.val k.succ)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hi_le : i.succ ≤ j := by
      by_contra hlt; push Not at hlt
      have hji : j ≤ i.castSucc := Nat.le_of_lt_succ hlt
      have : val j ≤ val i.castSucc := hmono.monotone hji
      rw [hj] at this; linarith
    have hsucc_le : val i.succ ≤ g.val k.succ := hj ▸ hmono.monotone hi_le
    rw [g.const k hkl hkr, g.const k (hkl.trans_le hhi) hsucc_le]

lemma pair_ind_eq (g : SGrid x) (h0 : anchor 0 ≤ x) (U : Obj X) :
    pair x (ind U) = ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) * len (cut x (g.val i.succ) ⊓ U) := by
  rw [← integral_layer_pair]
  have hzero : ∀ t, t ∉ Ioc 0 (g.val (Fin.last g.n)) → layer (fun A => pair (ind A) (ind U)) x t = 0 := by
    intro t ht
    unfold layer
    by_cases ht0 : t ≤ 0
    · rw [if_pos ht0, g.cut_eq_top_of_le h0 ht0, sub_self]
    · have hgt : g.val (Fin.last g.n) < t := by
        by_contra hle; exact ht ⟨lt_of_not_ge ht0, not_lt.mp hle⟩
      rw [ite_eq_right ht0, g.hi_bot t hgt]; dsimp only
      rw [pair_ind, bot_inf_eq, len_bot_eq, sub_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [← intervalIntegral.integral_of_le (g.nonneg (Fin.last g.n))]
  have hsplit : ∀ k : ℕ, (hk : k ≤ g.n) →
      (∫ t in (0 : ℝ)..g.val ⟨k, by omega⟩, layer (fun A => pair (ind A) (ind U)) x t) =
        ∑ i : Fin g.n, if i.val < k then (g.val i.succ - g.val i.castSucc) * len (cut x (g.val i.succ) ⊓ U) else 0 := by
    intro k hk
    induction k with
    | zero =>
      rw [show g.val ⟨0, by omega⟩ = 0 from g.zero_eq, intervalIntegral.integral_same]; simp
    | succ k ih =>
      let i : Fin g.n := ⟨k, hk⟩
      have hlo : 0 ≤ g.val i.castSucc := g.nonneg _
      have hle : g.val i.castSucc ≤ g.val i.succ := (g.strictMono i.castSucc_lt_succ).le
      have hpiece : ∀ t ∈ Ioc (g.val i.castSucc) (g.val i.succ),
          layer (fun A => pair (ind A) (ind U)) x t = len (cut x (g.val i.succ) ⊓ U) := by
        intro t ht
        have ht_pos : ¬ t ≤ 0 := not_le.mpr (hlo.trans_lt ht.1)
        unfold layer
        rw [ite_eq_right ht_pos, g.const i ht.1 ht.2]; dsimp only
        rw [pair_ind, sub_zero]
      have hint1 : IntervalIntegrable (layer (fun A => pair (ind A) (ind U)) x) volume 0 (g.val i.castSucc) := by
        have hsub : IntegrableOn (layer (fun A => pair (ind A) (ind U)) x) (Ioc 0 (g.val i.castSucc)) volume := by
          have hs : Simple x := by
            let S : Set (Obj X) := {⊥, ⊤} ∪ (fun j : Fin (g.n + 1) => cut x (g.val j)) '' univ
            refine (((finite_singleton ⊤).insert ⊥).union
              ((Set.finite_univ (α := Fin (g.n + 1))).image (fun j => cut x (g.val j)))).subset ?_
            rintro _ ⟨s, rfl⟩
            by_cases hs0 : s ≤ 0
            · left; right; exact g.cut_eq_top_of_le h0 hs0
            · by_cases hs1 : g.val (Fin.last g.n) < s
              · left; left; exact g.hi_bot s hs1
              · right
                push Not at hs0 hs1
                let P : Fin (g.n + 1) → Prop := fun j => s ≤ g.val j
                have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩⟩
                let m := (Finset.univ.filter P).min' hne
                have hm_le : s ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
                have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; linarith
                let r : Fin g.n := ⟨m.val - 1, by omega⟩
                have hr_s : r.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
                have hrl : g.val r.castSucc < s := by
                  by_contra hc; push Not at hc
                  exact (hr_s ▸ r.castSucc_lt_succ).not_ge (Finset.min'_le _ r.castSucc
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ r.castSucc, show P r.castSucc from hc⟩))
                exact ⟨m, trivial, by rw [← hr_s, g.const r hrl (hr_s ▸ hm_le)]⟩
          refine (hs.integrableOn (fun A => len (A ⊓ U))).congr_fun (fun t ht => ?_) measurableSet_Ioc
          unfold layer; rw [ite_eq_right (not_le.mpr ht.1)]; dsimp only; rw [pair_ind, sub_zero]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).mpr hsub
      have hint2 : IntervalIntegrable (layer (fun A => pair (ind A) (ind U)) x) volume (g.val i.castSucc) (g.val i.succ) := by
        exact (intervalIntegrable_const (c := len (cut x (g.val i.succ) ⊓ U))).congr fun t ht => by
          rw [Set.uIoc_of_le hle] at ht; exact (hpiece t ht).symm
      have hi2 : (∫ t in g.val i.castSucc..g.val i.succ, layer (fun A => pair (ind A) (ind U)) x t) =
          (g.val i.succ - g.val i.castSucc) * len (cut x (g.val i.succ) ⊓ U) := by
        rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc hpiece,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle]
      rw [show (⟨k + 1, by omega⟩ : Fin (g.n + 1)) = i.succ from rfl,
          ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
          hi2, show i.castSucc = ⟨k, by omega⟩ from rfl, ih (Nat.le_of_succ_le hk)]
      have hsum_eq : ∑ j : Fin g.n, (if j.val < k + 1 then (g.val j.succ - g.val j.castSucc) * len (cut x (g.val j.succ) ⊓ U) else 0) =
          (∑ j : Fin g.n, if j.val < k then (g.val j.succ - g.val j.castSucc) * len (cut x (g.val j.succ) ⊓ U) else 0) +
          (g.val i.succ - g.val i.castSucc) * len (cut x (g.val i.succ) ⊓ U) := by
        have hsing : (g.val i.succ - g.val i.castSucc) * len (cut x (g.val i.succ) ⊓ U) =
            ∑ j : Fin g.n, if j = i then (g.val j.succ - g.val j.castSucc) * len (cut x (g.val j.succ) ⊓ U) else 0 := by
          simp
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j.val < k
        · have hne : j ≠ i := fun he => by rw [he] at h1; exact lt_irrefl k h1
          simp [h1, Nat.lt_succ_of_lt h1, hne]
        · by_cases h2 : j = i
          · subst h2; simp [i]
          · have h3 : ¬ j.val < k + 1 := by
              intro h; apply h2; apply Fin.ext; dsimp [i]; omega
            simp [h1, h2, h3]
      exact hsum_eq.symm
  have h := hsplit g.n le_rfl
  change (∫ t in (0 : ℝ)..g.val (Fin.last g.n), layer (fun A => pair (ind A) (ind U)) x t) = _ at h
  simpa using h

lemma len_eq (g : SGrid x) (h0 : anchor 0 ≤ x) :
    len x = ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) * len (cut x (g.val i.succ)) := by
  have h := g.pair_ind_eq h0 ⊤
  simp only [ind_top, pair_anchor, inf_top_eq] at h
  linarith

end SGrid

end SimpleGrid

end Conjectures.Bsd.TiltFresh.Geom
