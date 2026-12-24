import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore

noncomputable section
/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {C : Sheet} {V : Type*} [Sub V]

 
structure Sliced (D : Deg C.Cut V) (s : C.Slice) (E : Deg C.Cut V) : Prop where
  valid : s.Valid
  lo : D.Reg s.lo
  hi : D.Reg s.hi
  reg (x) : E.Reg x ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg {x} : E.Reg x → E.deg x = D.deg (s.pull x) - D.deg s.lo

noncomputable def slice (D : Deg C.Cut V) (s : C.Slice) : Deg C.Cut V where
  Reg x := x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg x := D.deg (s.pull x) - D.deg s.lo

lemma sliced_slice {D : Deg C.Cut V} {s : C.Slice} (hs : s.Valid)
    (hlo : D.Reg s.lo) (hhi : D.Reg s.hi) :
    D.Sliced s (D.slice s) :=
  ⟨hs, hlo, hhi, fun _ => .rfl, fun _ => rfl⟩

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {s : C.Slice} {x y : C.Cut}

namespace Sheet.Slice.Valid
variable [C.Length] (h : s.Valid)
include h

lemma gap_pull_sub (hx : x ≤ s.obj.full) (y : C.Cut) :
    gap (s.pull x) y - gap s.lo y = gap x (s.push y) := by
  have hly : y ⊓ s.pull x ≤ s.hi := inf_le_right.trans (s.pull_le_hi _)
  have e := h.len_push hly
  rw [h.push_inf (s.lo_le_pull x), h.push_pull hx, gap,
    inf_assoc, inf_eq_right.mpr (s.lo_le_pull x)] at e
  rw [gap, gap, gap, h.len_pull hx, inf_comm x, e, inf_comm y, inf_comm s.lo]
  ring

lemma loss_pull_sub {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    p.loss (s.pull x) - p.loss s.lo = (p.map s.push).loss x := by
  rw [Pens.loss_eq, Pens.loss_eq, Pens.loss_eq, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, h.gap_pull_sub hx]
  rfl

lemma loss_map_pull {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    (p.map s.pull).loss (s.pull x) = p.loss x := by
  simp [Pens.loss_eq, h.gap_pull hx]

end Sheet.Slice.Valid

namespace Deg.Sliced

section
variable {V : Type*} [Sub V] {D E : Deg C.Cut V}
variable (h : D.Sliced s E)
include h

lemma le (hx : E.Reg x) : x ≤ s.obj.full := ((h.reg _).mp hx).1

lemma pull (hx : E.Reg x) : D.Reg (s.pull x) := ((h.reg _).mp hx).2

lemma push (hy : D.Reg y) (hlo : s.lo ≤ y) (hhi : y ≤ s.hi) : E.Reg (s.push y) :=
  (h.reg _).mpr ⟨h.valid.push_le _, by rwa [h.valid.pull_push hlo hhi]⟩

lemma bot : E.Reg ⊥ := (h.reg _).mpr ⟨bot_le,h.lo⟩

lemma full : E.Reg s.obj.full :=
  (h.reg _).mpr ⟨le_rfl, by rw [h.valid.pull_full]; exact h.hi⟩

lemma deg_full : E.deg s.obj.full = D.deg s.hi - D.deg s.lo := by
  rw [h.deg h.full, h.valid.pull_full]

lemma same : E.Same (D.slice s) :=
  ⟨h.reg, fun hx => h.deg hx⟩

end

section Law
variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D E : Deg C.Cut V} (h : D.Sliced s E)
include h

omit [PartialOrder V] [IsOrderedAddMonoid V] in
lemma deg_bot : E.deg ⊥ = 0 := by rw [h.deg h.bot, Slice.pull_bot, sub_self]

lemma law_of_sort
    (inf : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊓ y))
    (sup : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊔ y))
    (supermod : ∀ {x y}, D.Reg x → D.Reg y →
      D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)) :
    E.Law := by
  have hi {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊓ y) :=
    (h.reg _).mpr ⟨inf_le_left.trans (h.le hx), h.valid.pull_inf x y ▸ inf (h.pull hx) (h.pull hy)⟩
  have hs {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊔ y) :=
    (h.reg _).mpr ⟨sup_le (h.le hx) (h.le hy), h.valid.pull_sup x y ▸ sup (h.pull hx) (h.pull hy)⟩
  refine ⟨hs, hi, h.bot, h.deg_bot, fun hx hy => ?_⟩
  rw [h.deg hx, h.deg hy, h.deg (hi hx hy), h.deg (hs hx hy),
    h.valid.pull_inf, h.valid.pull_sup, ← add_sub_add_comm,
    ← add_sub_add_comm]
  exact sub_le_sub (supermod (h.pull hx) (h.pull hy)) le_rfl

lemma law (hd : D.Law) : E.Law := h.law_of_sort hd.inf hd.sup hd.supermod

end Law

variable {D E : Deg C.Cut ℝ} (h : D.Sliced s E)
include h

lemma feasible (hd : D.Feasible) : E.Feasible where
  nonempty := ⟨_, h.bot⟩
  bdd := by
    obtain ⟨c, hc⟩ := hd.bdd
    refine ⟨c - D.deg s.lo, fun _ hx => ?_⟩
    rw [h.deg hx]
    exact sub_le_sub_right (hc (h.pull hx)) _
  host := ⟨_, fun _ hx => h.le hx⟩

variable [C.Length]

lemma weak (hd : D.RelativeLaw) : E.Weak where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  usc := by
    intro x hx c hc
    rw [h.deg hx, sub_lt_iff_lt_add] at hc
    filter_upwards [self_mem_nhdsWithin,
      (s.continuous_pull.continuousWithinAt.tendsto_nhdsWithin
        (show MapsTo s.pull {x | E.Reg x} {x | D.Reg x} from fun _ hx => h.pull hx)).eventually
        (hd.usc _ (h.pull hx) _ hc)]
      with y hy hy'
    rwa [h.deg hy, sub_lt_iff_lt_add]

section
variable [C.Ranked]

lemma good (hd : D.ClosedLaw) : E.Good where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  closed := by
    have hi : IsClosed {p : C.Cut × ℝ | p.1 ≤ s.obj.full} :=
      isClosed_le continuous_fst continuous_const
    have hc := hi.inter (hd.usc.preimage ((s.continuous_pull.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_const (y := D.deg s.lo)))))
    convert hc using 1
    ext ⟨x, t⟩
    change (E.Reg x ∧ t ≤ E.deg x) ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x) ∧ _
    rw [← and_assoc, ← h.reg]
    exact and_congr_right fun hx => by rw [h.deg hx, le_sub_iff_add_le]; rfl

lemma fullOn (hd : D.ClosedLaw) : E.FullOn s.obj.full where
  toGood := h.good hd
  top := h.full
  le := h.le

end

variable {ι : Type*} [Fintype ι]

lemma penalize (p : Pens ι C.Cut) :
    (D.penalize p).Sliced s (E.penalize (p.map s.push)) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize,
      h.deg hx, ← h.valid.loss_pull_sub (h.le hx)]
    abel

lemma penalize_pull (q : Pens ι C.Cut) :
    (D.penalize (q.map s.pull)).Sliced s (E.penalize q) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize, h.deg hx,
      h.valid.loss_map_pull (h.le hx), ← s.pull_bot,
      h.valid.loss_map_pull bot_le, Pens.loss_bot]
    abel

lemma shift (c : ℝ) : (D.shift c).Sliced s (E.shift c) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    simp only [Deg.shift, plus, h.deg hx, h.valid.len_pull (h.le hx)]
    ring

lemma score (hx : E.Reg x) (t : ℝ) :
    E.score t x = D.score t (s.pull x) - D.score t s.lo := by
  simp only [Deg.score, h.deg hx, h.valid.len_pull (h.le hx)]
  ring

private lemma cover_of {D' E' : Deg C.Cut ℝ}
    (push : ∀ x, D'.Reg x →
      D.Reg x ∧ x ∈ Icc s.lo s.hi ∧ E'.Reg (s.push x))
    (pull : ∀ y, E'.Reg y → E.Reg y ∧ D'.Reg (s.pull y))
    (dd : D'.deg = D.deg) (de : E'.deg = E.deg) (t : ℝ) :
    D'.ScoreCover E' s.push t t 1 (-D.score t s.lo) where
  pos := one_pos
  reg hx := (push _ hx).2.2
  onto {y} hy := ⟨_,(pull _ hy).2,h.valid.push_pull (h.le (pull _ hy).1)⟩
  score {x} hx := by
    have ⟨_, ⟨hl,hu⟩,hx⟩ := push x hx
    have e := h.score (pull _ hx).1 t
    rw [h.valid.pull_push hl hu] at e
    simpa [Deg.score, dd, de, sub_eq_add_neg] using e

lemma cover (t : ℝ) :
    (D.restrict (· ∈ Icc s.lo s.hi)).ScoreCover E s.push t t 1 (-D.score t s.lo) :=
  h.cover_of (D' := D.restrict (· ∈ Icc s.lo s.hi)) (E' := E)
    (fun _ hx => ⟨hx.1,hx.2,h.push hx.1 hx.2.1 hx.2.2⟩)
    (fun _ hy => ⟨hy,h.pull hy,s.lo_le_pull _,s.pull_le_hi _⟩)
    rfl rfl t

lemma cover_Icc {a : C.Cut} (ha : a ≤ s.obj.full) (b : C.Cut) (t : ℝ) :
    (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ScoreCover
      (E.restrict (· ∈ Icc a b)) s.push t t 1 (-D.score t s.lo) := by
  refine h.cover_of (D' := D.restrict (· ∈ Icc (s.pull a) (s.pull b)))
    (E' := E.restrict (· ∈ Icc a b))
    ?_ (fun _ hy => ⟨hy.1,h.pull hy.1,s.pull_mono hy.2.1,s.pull_mono hy.2.2⟩)
    rfl rfl t
  rintro x ⟨hx,hl,hu⟩
  have lx := (s.lo_le_pull _).trans hl
  have ux := hu.trans (s.pull_le_hi _)
  exact ⟨hx,⟨lx,ux⟩,h.push hx lx ux,
    (h.valid.push_pull ha).ge.trans (s.push_mono hl), (h.valid.push_le_iff ux).mpr hu⟩

lemma cover_le (b : C.Cut) (t : ℝ) :
    (D.restrict (· ∈ Icc s.lo (s.pull b))).ScoreCover
      (E.restrict (· ≤ b)) s.push t t 1 (-D.score t s.lo) := by
  simpa using h.cover_Icc bot_le b t

section
variable (hd : D.Feasible)
include hd

lemma H (t : ℝ) :
    E.H t =
      (D.restrict (· ∈ Icc s.lo s.hi)).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover t).H (hd.restrict ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)

lemma H_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).H t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover_le b t).H (hd.restrict ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)

lemma H_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).H t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover_Icc (h.le ha) b t).H (hd.restrict ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)

lemma P (p : Pens ι C.Cut) (t : ℝ) :
    E.P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H (hd.penalize _) (-t)

lemma P_pull (p : Pens ι C.Cut) (t : ℝ) :
    E.P p t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H (hd.penalize _) (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_le (hd.penalize _) b (-t)

lemma P_pull_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P p t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H_le (hd.penalize _) b (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_Icc (hd.penalize _) ha hab (-t)

lemma P_pull_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).P p t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H_Icc (hd.penalize _) ha hab (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

end

section
variable [C.Complete] (hd : D.ClosedLaw)
include hd

lemma hi_push (t : ℝ) :
    E.hi t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).hi t) :=
  (h.cover t).hi (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi (t : ℝ) :
    s.pull (E.hi t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).hi t := by
  rw [h.hi_push hd t]
  have h' : (D.restrict (· ∈ Icc s.lo s.hi)).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push l u

lemma lo_push (t : ℝ) :
    E.lo t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).lo t) :=
  (h.cover t).lo (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo (t : ℝ) :
    s.pull (E.lo t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).lo t := by
  rw [h.lo_push hd t]
  have h' : (D.restrict (· ∈ Icc s.lo s.hi)).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push l u

lemma hi_push_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).hi t =
      s.push ((D.restrict (· ∈ Icc s.lo (s.pull b))).hi t) :=
  (h.cover_le b t).hi (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi_le (b : C.Cut) (t : ℝ) :
    s.pull ((E.restrict (· ≤ b)).hi t) =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).hi t := by
  rw [h.hi_push_le hd b t]
  have h' : (D.restrict (· ∈ Icc s.lo (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push l (u.trans (s.pull_le_hi _))

lemma lo_push_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).lo t =
      s.push ((D.restrict (· ∈ Icc s.lo (s.pull b))).lo t) :=
  (h.cover_le b t).lo (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo_le (b : C.Cut) (t : ℝ) :
    s.pull ((E.restrict (· ≤ b)).lo t) =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).lo t := by
  rw [h.lo_push_le hd b t]
  have h' : (D.restrict (· ∈ Icc s.lo (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push l (u.trans (s.pull_le_hi _))

lemma hi_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).hi t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).hi t) :=
  (h.cover_Icc (h.le ha) b t).hi (hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).hi t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).hi t := by
  rw [h.hi_push_Icc hd ha hab t]
  have h' : (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push ((s.lo_le_pull _).trans l) (u.trans (s.pull_le_hi _))

lemma lo_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).lo t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t) :=
  (h.cover_Icc (h.le ha) b t).lo (hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).lo t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t := by
  rw [h.lo_push_Icc hd ha hab t]
  have h' : (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push ((s.lo_le_pull _).trans l) (u.trans (s.pull_le_hi _))

end
end Deg.Sliced
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Pin --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology NNReal

variable {L : Type*} [ValLat L] {D : Deg L ℝ} {x y : L} {t s c : ℝ}

lemma pinCost_of_host (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (t s : ℝ) :
    D.pinCost y t s = t * len y - D.H (-t) := by
  rw [pinCost, ← P_empty]
  exact congrArg (_ - ·) (D.P_loss_congr fun _ hx ↦ by simp [gap_of_le (hy hx)])

lemma pinCost_restrict_le (D : Deg L ℝ) (y : L) (t s : ℝ) :
    (D.restrict (· ≤ y)).pinCost y t s =
      t * len y - (D.restrict (· ≤ y)).H (-t) :=
  pinCost_of_host (D := D.restrict (· ≤ y)) (fun _ hx ↦ hx.2) _ _

lemma pinCost_shift (D : Deg L ℝ) (x : L) (c t s : ℝ) :
    (D.shift c).pinCost x t s = D.pinCost x (t+c) (s-c) - c * len x := by
  rw [pinCost, pinCost, P_shift, show t+c+(s-c) = t+s by ring]
  ring

lemma Same.pinCost_eq {E : Deg L ℝ} (h : D.Same E) :
    D.pinCost = E.pinCost := by
  funext x t s
  rw [pinCost, pinCost, h.P_eq]

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible)
include h

lemma le_pinCost_iff :
    c ≤ D.pinCost x t s ↔ ∀ y, D.Reg y →
      c ≤ -D.deg y + t * gap x y + s * gap y x := by
  simp only [pinCost, ← D.pinCost_pObj, le_sub_comm (a := c), h.P_le_iff]

lemma pinCost_lt_iff :
    D.pinCost x t s < c ↔ ∃ y, D.Reg y ∧ -D.deg y + t * gap x y + s * gap y x < c := by
  simp [← not_le, h.le_pinCost_iff]

lemma pinCost_le (x : L) (t s : ℝ) (hy : D.Reg y) :
    D.pinCost x t s ≤ -D.deg y + t * gap x y + s * gap y x :=
  h.le_pinCost_iff.mp le_rfl y hy

lemma pinCost_le_neg (hx : D.Reg x) (t s : ℝ) : D.pinCost x t s ≤ -D.deg x := by
  simpa using h.pinCost_le x t s hx

lemma pinCost_le_d1 (x : L) (t : ℝ) (hy : D.Reg y) :
    D.pinCost x t t ≤ -D.deg y + t * d1 x y := by
  rw [d1, mul_add, ← add_assoc]
  exact h.pinCost_le x t t hy

lemma le_pinCost_diag_iff :
    c ≤ D.pinCost x t t ↔ ∀ y, D.Reg y → c ≤ -D.deg y + t * d1 x y := by
  simp only [h.le_pinCost_iff, d1, mul_add, ← add_assoc]

lemma pinCost_nonneg (hn : ∀ y, D.Reg y → D.deg y ≤ 0) (x : L)
    (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ D.pinCost x t s :=
  h.le_pinCost_iff.mpr fun y hy ↦ add_nonneg
    (add_nonneg (neg_nonneg.mpr (hn y hy)) (mul_nonneg ht (gap_nonneg ..)))
    (mul_nonneg hs (gap_nonneg ..))

lemma pinCost_mono (x : L) {u v : ℝ} (ht : t ≤ u) (hs : s ≤ v) :
    D.pinCost x t s ≤ D.pinCost x u v :=
  h.le_pinCost_iff.mpr fun _ hy ↦ (h.pinCost_le x t s hy).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (gap_nonneg ..)))
    (mul_le_mul_of_nonneg_right hs (gap_nonneg ..)))

lemma monotone_pinCost (x : L) : Monotone (fun t ↦ D.pinCost x t t) :=
  fun _ _ hts ↦ h.pinCost_mono x hts hts

lemma pinCost_of_lower (hx : ∀ ⦃y⦄, D.Reg y → x ≤ y) (t s : ℝ) :
    D.pinCost x t s = -s * len x - D.H s := by
  apply eq_of_forall_le_iff
  intro c
  rw [h.le_pinCost_iff, le_sub_comm (c := D.H s), h.H_le_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  rw [gap_of_le (hx hy), gap_of_ge (hx hy), le_sub_comm (a := D.score _ _), score]
  ring_nf

lemma pinCost_bot (t s : ℝ) : D.pinCost ⊥ t s = -D.H s := by
  simp [h.pinCost_of_lower (x := ⊥) (fun _ _ ↦ bot_le), LenZero.len_bot]

lemma sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    D.pinCost x t s - D.pinCost y t s ≤ t * gap x y + s * gap y x := by
  have k : D.P (.single (t+s) y) t - D.P (.single (t+s) x) t ≤ (t+s) * gap y x := by
    simpa using h.P_change (q := Pens.single (t+s) y)
      ((Pens.single_nonneg (t+s) x).mpr ht) rfl t
  rw [pinCost, pinCost]
  linear_combination k - t * gap_sub_rev x y

lemma abs_sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    |D.pinCost x t s - D.pinCost y t s| ≤ max t s * d1 x y := by
  have aux (x y : L) : D.pinCost x t s - D.pinCost y t s ≤ max t s * d1 x y := by
    rw [d1, mul_add]
    exact (h.sub_pinCost_le ht x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (gap_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (gap_nonneg ..)))
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [d1_comm]; exact aux y x⟩

lemma abs_sub_pinCost_diag_le (ht : 0 ≤ t) (x y : L) :
    |D.pinCost x t t - D.pinCost y t t| ≤ t * d1 x y := by
  simpa using h.abs_sub_pinCost_le (add_nonneg ht ht) x y

lemma pinCost_le_restrict {r : L → Prop} (ne : ∃ x, D.Reg x ∧ r x) (x : L) (t s : ℝ) :
    D.pinCost x t s ≤ (D.restrict r).pinCost x t s :=
  sub_le_sub_left (h.P_restrict_le ne _ _) _

lemma concaveOn_pinCost (x : L) : ConcaveOn ℝ univ (Function.uncurry (D.pinCost x)) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨t, s⟩ _ ⟨u, v⟩ _ a b ha hb hab
  simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [h.le_pinCost_iff]
  intro y hy
  linear_combination a * h.pinCost_le x t s hy + b * h.pinCost_le x u v hy - D.deg y * hab

lemma concaveOn_pinCost_diag (x : L) : ConcaveOn ℝ univ (fun t ↦ D.pinCost x t t) :=
  ⟨convex_univ, fun t _ u _ _ _ ha hb hab ↦
    (h.concaveOn_pinCost x).2 (mem_univ (t, t)) (mem_univ (u, u)) ha hb hab⟩

variable [TopologicalSpace L] [ContinuousLen L] [ContinuousInf L] {α : Type*}

lemma continuous_pinCost' [TopologicalSpace α] {f : α → L} {g k : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun i ↦ D.pinCost (f i) (g i) (k i)) :=
  (hg.mul (continuous_len.comp hf)).sub (h.continuous_P' (Pens.continuous_single (hg.add hk) hf) hg)

lemma tendsto_pinCost_params {l : Filter α} {f : α → L} {g k : α → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 t)) (hk : Tendsto k l (𝓝 s)) :
    Tendsto (fun i ↦ D.pinCost (f i) (g i) (k i)) l (𝓝 (D.pinCost x t s)) := by
  have hlen : Tendsto (fun i ↦ len (f i)) l (𝓝 (len x)) :=
    (ContinuousLen.continuous_len.tendsto x).comp hf
  have hps : Tendsto (fun i ↦ Pens.single (g i + k i) (f i)) l (𝓝 (Pens.single (t + s) x)) :=
    ((Pens.continuous_single (L := L) continuous_fst continuous_snd).tendsto (t + s, x)).comp
      (by rw [nhds_prod_eq]; exact (hg.add hk).prodMk hf)
  exact (hg.mul hlen).sub (h.tendsto_P hps hg)

end Feasible

lemma Feasible.exists_le_pinCost (h : D.Feasible) {δ : ℝ} (hδ : 0 < δ)
    (near : ∀ y, D.Reg y → d1 y x < δ → c ≤ -D.deg y) :
    ∃ t : ℝ, c ≤ D.pinCost x t t := by
  obtain ⟨b, hb⟩ := h.bdd
  let t := max 0 ((c + b) / δ)
  have ht : 0 ≤ t := le_max_left ..
  have ht' : c + b ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right ..)
  refine ⟨t, h.le_pinCost_diag_iff.mpr fun y hy ↦ ?_⟩
  rw [d1_comm]
  rcases lt_or_ge (d1 y x) δ with hl | hl
  · exact (near y hy hl).trans (le_add_of_nonneg_right (mul_nonneg ht (d1_nonneg ..)))
  · linarith only [hb hy, ht', mul_le_mul_of_nonneg_left hl ht]

lemma Feasible.pinCost_scale_le (h : D.Feasible) (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) (t s : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    D.pinCost x (c*t) (c*s) ≤ c * D.pinCost x t s := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  rw [← div_le_iff₀' cp, h.le_pinCost_iff]
  intro y hy
  rw [div_le_iff₀' cp]
  apply (h.pinCost_le x _ _ hy).trans
  linear_combination mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr (hn y hy))

lemma Feasible.antitoneOn_pinCost_ratio (h : D.Feasible) (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) :
    AntitoneOn (fun t ↦ D.pinCost x t t / t) (Ioi 0) := by
  intro t ht s hs hts
  rw [mem_Ioi] at ht hs
  change _ / _ ≤ _ / _
  rw [div_le_iff₀' hs, ← mul_div_assoc, ← div_mul_eq_mul_div]
  simpa [div_mul_cancel₀ _ ht.ne'] using
    h.pinCost_scale_le hn x t t ((one_le_div ht).mpr hts)

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
  [PseudoMetricSpace L] [DistRank L] {D : Deg L ℝ} {x : L}

variable {α : Type*} {l : Filter α} {t s : α → ℝ}

lemma Feasible.eventually_le_pinCost_of_near (h : D.Feasible) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y < -c)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    ∀ᶠ i in l, c ≤ D.pinCost x (t i) (s i) := by
  obtain ⟨δ, hδ, hk⟩ := Metric.eventually_nhds_iff.mp hc
  obtain ⟨a, ha⟩ : ∃ a : ℝ, c ≤ D.pinCost x a a := h.exists_le_pinCost hδ fun y hy hxy =>
    by simpa using neg_le_neg (hk ((DistRank.eq y x).trans_lt hxy) hy).le
  filter_upwards [ht.eventually (eventually_ge_atTop a), hs.eventually (eventually_ge_atTop a)]
    with i ht hs
  exact ha.trans (h.pinCost_mono x ht hs)

lemma Feasible.tendsto_pinCost_of_usc (h : D.Feasible) (hx : D.Reg x)
    (hu : UpperSemicontinuousWithinAt D.deg {y | D.Reg y} x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    exact (h.eventually_le_pinCost_of_near (eventually_nhdsWithin_iff.mp
      (hu (-c) (by simpa using neg_lt_neg hc))) ht hs).mono fun _ => hbc.trans_le
  · exact fun b hb => Eventually.of_forall fun _ => (h.pinCost_le_neg hx _ _).trans_lt hb

lemma RelativeLaw.tendsto_pinCost (h : D.RelativeLaw) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost_of_usc hx (h.usc x hx) ht hs

lemma RelativeLaw.tendsto_pinCost_diag (h : D.RelativeLaw) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma Weak.tendsto_pinCost (h : D.Weak) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.feasible.tendsto_pinCost_of_usc hx (h.usc x hx) ht hs

lemma Weak.tendsto_pinCost_diag (h : D.Weak) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma ClosedLaw.tendsto_pinCost (h : D.ClosedLaw) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.relativeLaw.tendsto_pinCost hx ht hs

lemma ClosedLaw.tendsto_pinCost_diag (h : D.ClosedLaw) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma Good.tendsto_pinCost (h : D.Good) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.relativeLaw.tendsto_pinCost hx ht hs

lemma Good.tendsto_pinCost_diag (h : D.Good) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

namespace ClosedLaw
variable (h : D.ClosedLaw) {c : ℝ}
include h

lemma tendsto_pinCost_atTop (hx : ¬ D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l atTop :=
  tendsto_atTop.mpr fun _ =>
    h.eventually_le_pinCost_of_near (h.usc.eventually fun k => (hx k).elim) ht hs

lemma pinCost_diag_le_iff :
    (∀ t, 0 ≤ t → D.pinCost x t t ≤ c) ↔ D.Reg x ∧ -D.deg x ≤ c := by
  refine ⟨fun k => ?_, fun ⟨hx, hc⟩ _ _ => (h.pinCost_le_neg hx _ _).trans hc⟩
  have ke := (eventually_ge_atTop (0 : ℝ)).mono k
  by_cases hx : D.Reg x
  · exact ⟨hx, le_of_tendsto (h.tendsto_pinCost_diag hx) ke⟩
  · obtain ⟨_, hl, hg⟩ := (ke.and
      ((h.tendsto_pinCost_atTop hx tendsto_id tendsto_id).eventually (eventually_gt_atTop c))).exists
    exact (not_le_of_gt hg hl).elim

lemma tendsto_pinCost_iff [l.NeBot]
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 c) ↔
      D.Reg x ∧ -D.deg x = c := by
  constructor
  · intro k
    by_cases hx : D.Reg x
    · exact ⟨hx, tendsto_nhds_unique (h.tendsto_pinCost hx ht hs) k⟩
    · exact (not_tendsto_atTop_of_tendsto_nhds k (h.tendsto_pinCost_atTop hx ht hs)).elim
  · rintro ⟨hx, rfl⟩
    exact h.tendsto_pinCost hx ht hs

lemma tendsto_pinCost_diag_iff :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 c) ↔ D.Reg x ∧ -D.deg x = c :=
  h.tendsto_pinCost_iff tendsto_id tendsto_id

end ClosedLaw
end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Reindex --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L M ι κ : Type*}

namespace Pens
variable (p : Pens ι L)

lemma map_reindex (f : L → M) (g : κ → ι) :
    (p.reindex g).map f = (p.map f).reindex g := rfl

lemma scale_reindex (c : ℝ) (g : κ → ι) :
    (p.reindex g).scale c = (p.scale c).reindex g := rfl

end Pens

namespace Deg

variable [Fintype ι] [Fintype κ] (D : Deg L ℝ) (p : Pens ι L) [ValLat L]

@[simp] lemma penalize_reindex_equiv (e : κ ≃ ι) :
    D.penalize (p.reindex e) = D.penalize p := by
  simp [penalize]

@[simp] lemma pObj_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.pObj (p.reindex e) t = D.pObj p t := by
  ext
  simp [pObj]

@[simp] lemma POpt_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.POpt (p.reindex e) t = D.POpt p t := by
  ext
  simp [POpt]

variable [Nonempty L]

@[simp] lemma PHi_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.PHi (p.reindex e) t = D.PHi p t := by
  simp [PHi]

@[simp] lemma PLo_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.PLo (p.reindex e) t = D.PLo p t := by
  simp [PLo]

end Deg
end Conjectures.Bsd.SeedC03

end
