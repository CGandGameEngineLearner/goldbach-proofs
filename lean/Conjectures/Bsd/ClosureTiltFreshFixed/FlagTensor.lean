import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceMod
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceWalk

/-!
Tensor product of simple rational flags (`atCut_tensorFlag_simple`,
`rFlag_tensor`, `exists_sum_sgrid`) and tensor multiplicativity `modAt_mul`
for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.PTensor

open MeasureTheory Set Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.Mod
open Conjectures.Bsd.TiltFresh.Walk
open scoped Classical

variable {W : Coh} [W.Strict] [W.Metric]

section TensorFlags

private lemma g_inf_mul_eq {X Y : W.G.Ob} {U V : W.G.Cut}
    (hU : U ≤ X.full) (hV : V ≤ Y.full) :
    (U * Y.full) ⊓ (X.full * V) = U * V := by
  have he := exchange_mono_flat (incl_on X U) (incl_mono X U)
    (Biexact.flat _) (Biexact.flat _) hV (Biexact.flat _)
  have h1 := map_mul_cut (f := X.incl U) (g := Y.id) (U := (X.incl U).src.full) (V := V) le_rfl hV
  rw [map_full (f := X.incl U) rfl, incl_im hU, map_id hV] at h1
  rw [incl_im hU] at he
  exact he.trans h1

private lemma seen_le_iff_t {Z : Type*} [Flags Z] [CutTheory Z] {S : Set Z}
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
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, hω hw⟩⟩
  · have e := h.seen_inf hu hv
    rw [inf_eq_left.mpr hle] at e
    filter_upwards [e] with ω hω hw
    exact (hω.mp hw).2

private lemma seen_sup_finset {Z : Type*} [Flags Z] [CutTheory Z] {S : Set Z}
    {μ : Measure (Z → ℝ)} {c : ℝ} (h : ScoreLaw S μ c) (hs : MaxFlat S)
    {α : Type*} (s : Finset α) (hsne : s.Nonempty) (f : α → Obj Z)
    (hf : ∀ a ∈ s, ind (f a) ∈ S) :
    ind (s.sup' hsne f) ∈ S ∧
    seen (s.sup' hsne f) =ᵐ[μ] (⋃ a ∈ s, seen (f a) : Set _) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hsne Finset.not_nonempty_empty
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨hmem_t, hseen_t⟩ := ih ht (fun b hb => hf b (Finset.mem_cons_of_mem hb))
      have hma : ind (f a) ∈ S := hf a (Finset.mem_cons_self _ _)
      refine ⟨by rw [Finset.sup'_cons ht]; exact hs.patch.sup_mem hma hmem_t, ?_⟩
      rw [Finset.sup'_cons ht]
      refine (h.seen_sup hma hmem_t).trans ?_
      filter_upwards [hseen_t] with ω hω
      simp only [Finset.mem_cons, mem_iUnion]
      constructor
      · rintro (haω | htω)
        · exact ⟨a, Or.inl rfl, haω⟩
        · obtain ⟨b, hbt, hbω⟩ := mem_iUnion₂.mp (hω.mp htω)
          exact ⟨b, Or.inr hbt, hbω⟩
      · rintro ⟨b, rfl | hbt, hbω⟩
        · exact Or.inl hbω
        · exact Or.inr (hω.mpr (mem_iUnion₂.mpr ⟨b, hbt, hbω⟩))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      refine ⟨by simpa using hf a (Finset.mem_cons_self _ _), ?_⟩
      simp

private lemma ae_mem_grid {Z : Type*} [Flags Z] [CutTheory Z] {S : Set Z}
    {μ : Measure (Z → ℝ)} {c : ℝ} (h : ScoreLaw S μ c)
    {x : Z} (hx : x ∈ S) (h0 : anchor 0 ≤ x) (g : SGrid x) :
    ∀ᵐ ω ∂μ, ∃ i : Fin (g.n + 1), ω x = g.val i := by
  have hge0 : ∀ᵐ ω ∂μ, 0 ≤ ω x := by
    have e1 := h.seen_cut hx 0
    rw [g.cut_eq_top_of_le h0 le_rfl] at e1
    filter_upwards [h.seen_top.symm.trans e1] with ω hω
    exact (by simpa using hω : (0 : ℝ) ≤ ω x)
  have hle_last : ∀ᵐ ω ∂μ, ω x ≤ g.val (Fin.last g.n) := by
    have hk : ∀ k : ℕ, ∀ᵐ ω ∂μ, ω x < g.val (Fin.last g.n) + 1 / (k + 1 : ℝ) := fun k => by
      have ht : g.val (Fin.last g.n) < g.val (Fin.last g.n) + 1 / (k + 1 : ℝ) :=
        lt_add_of_pos_right _ (by positivity)
      have e1 := h.seen_cut hx (g.val (Fin.last g.n) + 1 / (k + 1 : ℝ))
      rw [g.hi_bot _ ht] at e1
      filter_upwards [e1.symm.trans h.seen_bot] with ω hω
      by_contra hge; exact (hω.mp (not_lt.mp hge))
    filter_upwards [ae_all_iff.mpr hk] with ω hω
    by_contra hgt
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hgt))
    linarith [hω k]
  have hgap : ∀ i : Fin g.n, ∀ᵐ ω ∂μ, g.val i.castSucc < ω x → g.val i.succ ≤ ω x := fun i => by
    have hk : ∀ k : ℕ, ∀ᵐ ω ∂μ,
        g.val i.castSucc + (g.val i.succ - g.val i.castSucc) / (k + 1 : ℝ) ≤ ω x →
        g.val i.succ ≤ ω x := fun k => by
      let t := g.val i.castSucc + (g.val i.succ - g.val i.castSucc) / (k + 1 : ℝ)
      have hd : 0 < g.val i.succ - g.val i.castSucc := g.jump_pos i
      have hlo : g.val i.castSucc < t := lt_add_of_pos_right _ (div_pos hd (by positivity))
      have hhi : t ≤ g.val i.succ := by
        dsimp [t]
        have h1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : (g.val i.succ - g.val i.castSucc) / (k + 1 : ℝ) ≤ g.val i.succ - g.val i.castSucc :=
          div_le_self hd.le h1
        linarith
      filter_upwards [h.seen_cut hx t, h.seen_cut hx (g.val i.succ)] with ω h1 h2 htω
      rw [g.const i hlo hhi] at h1
      exact h2.mp (h1.mpr htω)
    filter_upwards [ae_all_iff.mpr hk] with ω hω hlt
    have hpos : 0 < (ω x - g.val i.castSucc) / (g.val i.succ - g.val i.castSucc) :=
      div_pos (sub_pos.mpr hlt) (g.jump_pos i)
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hpos
    apply hω k
    have hmul := (lt_div_iff₀ (g.jump_pos i)).mp hk'
    have hstep : (g.val i.succ - g.val i.castSucc) / (k + 1 : ℝ) < ω x - g.val i.castSucc := by
      rw [div_eq_mul_inv, mul_comm]; rwa [one_div] at hmul
    linarith
  filter_upwards [hge0, hle_last, ae_all_iff.mpr hgap] with ω h0ω hlω hgω
  let P : Fin (g.n + 1) → Prop := fun i => g.val i ≤ ω x
  have hne : (Finset.univ.filter P).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show g.val 0 ≤ ω x by rw [g.zero_eq]; exact h0ω⟩⟩
  let m := (Finset.univ.filter P).max' hne
  have hm_le : g.val m ≤ ω x := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  refine ⟨m, le_antisymm ?_ hm_le⟩
  by_cases hlast : m = Fin.last g.n
  · rw [hlast]; exact hlω
  · let i : Fin g.n := ⟨m.val, by
      have := m.isLt; have : m.val ≠ g.n := fun he => hlast (Fin.ext he); omega⟩
    have hi_c : i.castSucc = m := Fin.ext rfl
    by_contra hlt; push Not at hlt
    have hnext : g.val i.succ ≤ ω x := hgω i (hi_c ▸ hlt)
    exact (hi_c ▸ i.castSucc_lt_succ).not_ge
      (Finset.le_max' _ i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩))

theorem atCut_tensorFlag_simple (X Y : W.G.Ob) {x : X.Flag} {y : Y.Flag}
    (h0x : anchor 0 ≤ x) (h0y : anchor 0 ≤ y) (g : SGrid x) (h : SGrid y) (t : ℝ) :
    let P := (Finset.univ : Finset (Fin (g.n + 1) × Fin (h.n + 1))).filter
      (fun p => t ≤ g.val p.1 + h.val p.2)
    (∃ hp : P.Nonempty,
      (X.tensorFlag Y x y).atCut t =
        P.sup' hp (fun p => x.atCut (g.val p.1) * y.atCut (h.val p.2))) ∨
    (P = ∅ ∧ (X.tensorFlag Y x y).atCut t = ⊥) := by
  intro P
  let xl := X.lFlag Y x
  let yr := X.rFlag Y y
  let z := X.tensorFlag Y x y
  have h0xl : anchor 0 ≤ xl := anchor_le_iff.mpr (Subtype.ext (by
    change (X.lFlag Y x).atCut 0 = (X * Y).full
    rw [atCut_lFlag, show x.atCut 0 = X.full from congrArg Subtype.val (anchor_le_iff.mp h0x),
      Rectangle.full_mul]))
  have h0yr : anchor 0 ≤ yr := anchor_le_iff.mpr (Subtype.ext (by
    change (X.rFlag Y y).atCut 0 = (X * Y).full
    rw [atCut_rFlag, show y.atCut 0 = Y.full from congrArg Subtype.val (anchor_le_iff.mp h0y),
      Rectangle.full_mul]))
  let gxl : SGrid xl :=
    ⟨g.n, g.val, g.strictMono, g.zero_eq,
      fun s hs => Subtype.ext (by
        change (X.lFlag Y x).atCut s = ⊥
        rw [atCut_lFlag, show x.atCut s = ⊥ from congrArg Subtype.val (g.hi_bot s hs),
          Rectangle.bot_mul]),
      fun i s hlo hhi => Subtype.ext (by
        change (X.lFlag Y x).atCut s = (X.lFlag Y x).atCut (g.val i.succ)
        rw [atCut_lFlag, atCut_lFlag,
          show x.atCut s = x.atCut (g.val i.succ) from congrArg Subtype.val (g.const i hlo hhi)])⟩
  let hyr : SGrid yr :=
    ⟨h.n, h.val, h.strictMono, h.zero_eq,
      fun s hs => Subtype.ext (by
        change (X.rFlag Y y).atCut s = ⊥
        rw [atCut_rFlag, show y.atCut s = ⊥ from congrArg Subtype.val (h.hi_bot s hs),
          Rectangle.mul_bot]),
      fun i s hlo hhi => Subtype.ext (by
        change (X.rFlag Y y).atCut s = (X.rFlag Y y).atCut (h.val i.succ)
        rw [atCut_rFlag, atCut_rFlag,
          show y.atCut s = y.atCut (h.val i.succ) from congrArg Subtype.val (h.const i hlo hhi)])⟩
  obtain ⟨S, hs, hxl_mem, hyr_mem⟩ := exists_maxFlat_pair xl yr
  obtain ⟨μ, hμ⟩ := hs.scores
  have hz_mem : z ∈ S := hs.flat.cadd_mem hxl_mem hyr_mem
  have hprod_eq : ∀ p : Fin (g.n + 1) × Fin (h.n + 1),
      (cut xl (g.val p.1) ⊓ cut yr (h.val p.2) : Set.Iic (X * Y).full) =
        (X * Y).full.bound (x.atCut (g.val p.1) * y.atCut (h.val p.2)) := fun p =>
    Subtype.ext (by
      change (X.lFlag Y x).atCut (g.val p.1) ⊓ (X.rFlag Y y).atCut (h.val p.2) = _
      rw [atCut_lFlag, atCut_rFlag, g_inf_mul_eq (atCut_le x _) (atCut_le y _)]
      exact (inf_eq_left.mpr (mul_le_full_cut (atCut_le x _) (atCut_le y _))).symm)
  have hprod_mem : ∀ p : Fin (g.n + 1) × Fin (h.n + 1),
      ind (cut xl (g.val p.1) ⊓ cut yr (h.val p.2)) ∈ S := fun p =>
    hs.patch.inf_mem (hs.cut_mem hxl_mem (g.val p.1)) (hs.cut_mem hyr_mem (h.val p.2))
  by_cases hp : P.Nonempty
  · left; refine ⟨hp, ?_⟩
    let Usub := P.sup' hp (fun p => cut xl (g.val p.1) ⊓ cut yr (h.val p.2))
    have hbv : ∀ p : Fin (g.n + 1) × Fin (h.n + 1),
        ((X * Y).full.bound (x.atCut (g.val p.1) * y.atCut (h.val p.2))).1 =
          x.atCut (g.val p.1) * y.atCut (h.val p.2) := fun p =>
      inf_eq_left.mpr (mul_le_full_cut (atCut_le x _) (atCut_le y _))
    have hUval : Usub.1 =
        P.sup' hp (fun p => x.atCut (g.val p.1) * y.atCut (h.val p.2)) := by
      have aux : ∀ (Q : Finset (Fin (g.n + 1) × Fin (h.n + 1))) (hQ : Q.Nonempty),
          (Q.sup' hQ (fun p => cut xl (g.val p.1) ⊓ cut yr (h.val p.2))).1 =
            Q.sup' hQ (fun p => x.atCut (g.val p.1) * y.atCut (h.val p.2)) := by
        intro Q hQ
        induction Q using Finset.cons_induction with
        | empty => exact absurd hQ Finset.not_nonempty_empty
        | cons a s ha ih =>
          by_cases hsn : s.Nonempty
          · rw [Finset.sup'_cons hsn, Finset.sup'_cons hsn]
            change (cut xl (g.val a.1) ⊓ cut yr (h.val a.2)).1 ⊔ _ = _
            rw [congrArg Subtype.val (hprod_eq a), hbv a, ih hsn]
          · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
            subst hse
            have hs1 : ∀ {β} [SemilatticeSup β] (f : _ → β), (Finset.cons a ∅ ha).sup' hQ f = f a := by
              intro β _ f; exact le_antisymm (Finset.sup'_le _ _ fun b hb => by simp at hb; subst hb; exact le_rfl)
                (Finset.le_sup' f (by simp))
            rw [hs1, hs1, congrArg Subtype.val (hprod_eq a), hbv a]
      exact aux P hp
    rw [← hUval]
    apply congrArg Subtype.val
    refine le_antisymm ?_ ?_
    · obtain ⟨hUmem, hUseen⟩ := seen_sup_finset hμ hs P hp _ (fun p _ => hprod_mem p)
      have hle_ae : seen (cut z t) ≤ᵐ[μ] seen Usub := by
        have hpair_seen : ∀ p : Fin (g.n + 1) × Fin (h.n + 1),
            seen (cut xl (g.val p.1) ⊓ cut yr (h.val p.2)) =ᵐ[μ]
              ({ω | g.val p.1 ≤ ω xl ∧ h.val p.2 ≤ ω yr} : Set _) := fun p => by
          refine (hμ.seen_inf (hs.cut_mem hxl_mem _) (hs.cut_mem hyr_mem _)).trans ?_
          filter_upwards [hμ.seen_cut hxl_mem (g.val p.1), hμ.seen_cut hyr_mem (h.val p.2)] with ω h1 h2
          exact ⟨fun hw => ⟨h1.mp hw.1, h2.mp hw.2⟩, fun hw => ⟨h1.mpr hw.1, h2.mpr hw.2⟩⟩
        have hgx_ae : ∀ᵐ ω ∂μ, ∃ i : Fin (g.n + 1), ω xl = g.val i := ae_mem_grid hμ hxl_mem h0xl gxl
        have hhy_ae : ∀ᵐ ω ∂μ, ∃ j : Fin (h.n + 1), ω yr = h.val j := ae_mem_grid hμ hyr_mem h0yr hyr
        filter_upwards [hμ.seen_cut hz_mem t, hμ.ae_cadd hxl_mem hyr_mem,
          hgx_ae, hhy_ae, hUseen, ae_all_iff.mpr hpair_seen] with ω hzω hcω ⟨i, hi⟩ ⟨j, hj⟩ huω hpω
        intro hω
        have htz : t ≤ ω z := hzω.mp hω
        have hsum : t ≤ g.val i + h.val j := by
          change t ≤ ω (cadd xl yr) at htz; rw [hcω, hi, hj] at htz; exact htz
        have hmemP : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
        refine huω.mpr (mem_iUnion₂.mpr ⟨(i, j), hmemP, ?_⟩)
        exact (hpω (i, j)).mpr ⟨hi.ge, hj.ge⟩
      exact (seen_le_iff_t hμ hs (hs.cut_mem hz_mem t) hUmem one_ne_zero).mp hle_ae
    · refine Finset.sup'_le hp _ fun p hp_mem => ?_
      change (cut xl (g.val p.1) ⊓ cut yr (h.val p.2)).1 ≤ z.atCut t
      rw [congrArg Subtype.val (hprod_eq p), hbv p]
      exact (mul_le_tensorFlag X Y x y (g.val p.1) (h.val p.2)).trans
        (atCut_antitone z (Finset.mem_filter.mp hp_mem).2)
  · right; have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    refine ⟨hPe, ?_⟩
    have hle_ae : seen (cut z t) ≤ᵐ[μ] seen (⊥ : Set.Iic (X * Y).full) := by
      have hgx_ae : ∀ᵐ ω ∂μ, ∃ i : Fin (g.n + 1), ω xl = g.val i := ae_mem_grid hμ hxl_mem h0xl gxl
      have hhy_ae : ∀ᵐ ω ∂μ, ∃ j : Fin (h.n + 1), ω yr = h.val j := ae_mem_grid hμ hyr_mem h0yr hyr
      filter_upwards [hμ.seen_cut hz_mem t, hμ.ae_cadd hxl_mem hyr_mem,
        hgx_ae, hhy_ae, hμ.seen_bot]
        with ω hzω hcω ⟨i, hi⟩ ⟨j, hj⟩ hbω hω
      have htz : t ≤ ω z := hzω.mp hω
      change t ≤ ω (cadd xl yr) at htz; rw [hcω, hi, hj] at htz
      have hm : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htz⟩
      rw [hPe] at hm; exact (Finset.notMem_empty _ hm).elim
    have hbot_mem : ind (⊥ : Set.Iic (X * Y).full) ∈ S := by rw [ind_bot]; exact hs.flat.zero_mem
    have hle : cut z t ≤ (⊥ : Set.Iic (X * Y).full) :=
      (seen_le_iff_t hμ hs (hs.cut_mem hz_mem t) hbot_mem one_ne_zero).mp hle_ae
    exact le_bot_iff.mp (show z.atCut t ≤ ⊥ from hle)

theorem reg_tensorFlag_simple {A B : W.C.Ob} (hA : W.Bundle A) (hB : W.Bundle B)
    {x : (W.η.ob A).Flag} {y : (W.η.ob B).Flag}
    (h0x : anchor 0 ≤ x) (h0y : anchor 0 ≤ y) (g : SGrid x) (h : SGrid y)
    (hregx : ∀ i, W.Reg A (x.atCut (g.val i)))
    (hregy : ∀ j, W.Reg B (y.atCut (h.val j))) :
    ∀ t : ℝ, W.Reg (A * B) (((W.η.ob A).tensorFlag (W.η.ob B) x y).atCut t) := fun t => by
  have hmul : ∀ p : Fin (g.n + 1) × Fin (h.n + 1),
      W.Reg (A * B) (x.atCut (g.val p.1) * y.atCut (h.val p.2)) := fun p => by
    have hx := hregx p.1; have hy := hregy p.2
    refine reg_of_eq W (hA.mul hB) (mul_le_full_cut (reg_sat_le W hx) (reg_sat_le W hy)) ?_
    have hsat := reg_sat_mul W hA hB hx hy
    have hmul_im : W.sat A (x.atCut (g.val p.1)) * W.sat B (y.atCut (h.val p.2)) =
        (A.incl (W.sat A (x.atCut (g.val p.1))) * B.incl (W.sat B (y.atCut (h.val p.2)))).im := by
      rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
        map_mul_cut (f := A.incl _) (g := B.incl _) le_rfl le_rfl,
        show (A.incl (W.sat A (x.atCut (g.val p.1)))).src = A.sub (W.sat A (x.atCut (g.val p.1))) from rfl,
        show (B.incl (W.sat B (y.atCut (h.val p.2)))).src = B.sub (W.sat B (y.atCut (h.val p.2))) from rfl,
        map_incl_full (reg_sat_le W hx), map_incl_full (reg_sat_le W hy)]
    rw [hmul_im, map_cut_im W.η, map_arr_mul W.η, Arr.im, Tensor.src_mul, Rectangle.full_mul,
      map_mul_cut (f := W.η.arr (A.incl _)) (g := W.η.arr (B.incl _)) le_rfl le_rfl]
    change (W.η.arr (A.incl _)).im * (W.η.arr (B.incl _)).im = _
    rw [← map_cut_im W.η, ← map_cut_im W.η, incl_im (reg_sat_le W hx), incl_im (reg_sat_le W hy),
      reg_eta_sat W hx, reg_eta_sat W hy]
  rcases atCut_tensorFlag_simple (W.η.ob A) (W.η.ob B) h0x h0y g h t with ⟨hp, heq⟩ | ⟨_, heq⟩
  · rw [heq]
    exact Finset.sup'_induction hp _ (fun _ h1 _ h2 => reg_sup W h1 h2) (fun p _ => hmul p)
  · rw [heq]; exact reg_bot W (hA.mul hB)

theorem exists_sum_sgrid (X Y : W.G.Ob) {x : X.Flag} {y : Y.Flag}
    (h0x : anchor 0 ≤ x) (h0y : anchor 0 ≤ y) (g : SGrid x) (h : SGrid y) :
    ∃ c : SGrid (X.tensorFlag Y x y),
      c.val (Fin.last c.n) = g.val (Fin.last g.n) + h.val (Fin.last h.n) ∧
      ∀ i j, ∃ k, c.val k = g.val i + h.val j := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin (g.n + 1) × Fin (h.n + 1))).image
    (fun p => g.val p.1 + h.val p.2)
  have hS0 : (0 : ℝ) ∈ S :=
    Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by rw [g.zero_eq, h.zero_eq, add_zero]⟩
  have hSlast : g.val (Fin.last g.n) + h.val (Fin.last h.n) ∈ S :=
    Finset.mem_image.mpr ⟨(Fin.last g.n, Fin.last h.n), Finset.mem_univ _, rfl⟩
  let L := S.sort (· ≤ ·)
  have hL_len : 0 < L.length := List.length_pos_of_mem ((Finset.mem_sort _).mpr hS0)
  let n := L.length - 1
  have hn : L.length = n + 1 := (Nat.sub_add_cancel hL_len).symm
  let val : Fin (n + 1) → ℝ := fun k => L[k.val]'(by omega)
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
  have hmem_val : ∀ k, val k ∈ S := fun k => (Finset.mem_sort _).mp (List.getElem_mem _)
  have hval_mem : ∀ r ∈ S, ∃ k, val k = r := fun r hr => by
    obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hr)
    exact ⟨⟨k, hn ▸ hk⟩, hkr⟩
  have h0_eq : val 0 = 0 := by
    obtain ⟨k, hk⟩ := hval_mem 0 hS0
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hmem_val 0)
    exact le_antisymm ((hmono.monotone (Fin.zero_le k)).trans_eq hk)
      (hp ▸ add_nonneg (g.nonneg p.1) (h.nonneg p.2))
  have hlast_eq : val (Fin.last n) = g.val (Fin.last g.n) + h.val (Fin.last h.n) := by
    obtain ⟨k, hk⟩ := hval_mem _ hSlast
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hmem_val (Fin.last n))
    exact le_antisymm (hp ▸ add_le_add (g.strictMono.monotone (Fin.le_last p.1))
        (h.strictMono.monotone (Fin.le_last p.2)))
      (hk.symm.trans_le (hmono.monotone (Fin.le_last k)))
  have hconst_fn : ∀ (k : Fin n) {t : ℝ}, val k.castSucc < t → t ≤ val k.succ →
      (X.tensorFlag Y x y).atCut t = (X.tensorFlag Y x y).atCut (val k.succ) := by
    intro k t hlo hhi
    have hfilt_eq : Finset.univ.filter (fun p : Fin (g.n + 1) × Fin (h.n + 1) => t ≤ g.val p.1 + h.val p.2) =
        Finset.univ.filter (fun p : Fin (g.n + 1) × Fin (h.n + 1) => val k.succ ≤ g.val p.1 + h.val p.2) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hp => ?_, fun hp => hhi.trans hp⟩
      obtain ⟨j, hj⟩ := hval_mem (g.val p.1 + h.val p.2) (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
      have hkj : k.castSucc < j := by
        by_contra hc; push Not at hc
        exact hlo.not_ge (hp.trans (hj ▸ hmono.monotone hc))
      exact hj ▸ hmono.monotone (show k.succ ≤ j from hkj)
    rcases atCut_tensorFlag_simple X Y h0x h0y g h t with ⟨hp1, he1⟩ | ⟨he1, hc1⟩ <;>
    rcases atCut_tensorFlag_simple X Y h0x h0y g h (val k.succ) with ⟨hp2, he2⟩ | ⟨he2, hc2⟩
    · rw [he1, he2]; congr 1
    · rw [hfilt_eq, he2] at hp1; exact absurd hp1 Finset.not_nonempty_empty
    · rw [← hfilt_eq, he1] at hp2; exact absurd hp2 Finset.not_nonempty_empty
    · rw [hc1, hc2]
  have hhi_bot : ∀ t, val (Fin.last n) < t → (X.tensorFlag Y x y).atCut t = ⊥ := fun t ht => by
    have hPe : Finset.univ.filter (fun p : Fin (g.n + 1) × Fin (h.n + 1) => t ≤ g.val p.1 + h.val p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _; push Not
      exact (add_le_add (g.strictMono.monotone (Fin.le_last p.1))
        (h.strictMono.monotone (Fin.le_last p.2))).trans_lt (hlast_eq ▸ ht)
    rcases atCut_tensorFlag_simple X Y h0x h0y g h t with ⟨hp, _⟩ | ⟨_, hc⟩
    · rw [hPe] at hp; exact absurd hp Finset.not_nonempty_empty
    · exact hc
  exact ⟨⟨n, val, hmono, h0_eq, fun t ht => Subtype.ext (hhi_bot t ht),
      fun k _ hlo hhi => Subtype.ext (hconst_fn k hlo hhi)⟩,
    hlast_eq, fun i j => hval_mem _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)⟩

end TensorFlags

end Conjectures.Bsd.TiltFresh.PTensor
