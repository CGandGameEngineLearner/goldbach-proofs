import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureExportHwCoreMega

/-
  The angle estimate comes from comparing the distance of a ray to the
  two bounding rays. We use finite distance differences before taking
  the limit. The background definitions are from OAI.NumberTheory.
  HeckeWeil.AR.Angle in openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
-/
noncomputable section
open Conjectures.Bsd.HwCoreMega.AR Filter
open scoped Topology Classical
namespace SpecializedCap
local instance rankObj {X : Type*} [Flags X] : RankLat (Obj X) :=
  Flags.rankLat (X := X)

local instance rankFlags {X : Type*} [Flags X] : RankLat (Flags.Obj X) :=
  Flags.rankLat (X := X)
section
variable {Y : Type*} [WBT Y]
theorem base0 : anchor (X := Y) 0 = 0 := Axis.shift_zero _
theorem cap_ge {s : ℝ} (hs : 0 ≤ s) : (0 : Y) ≤ anchor s := by
  rw [← base0 (Y := Y)]
  exact ShiftLat.monotone_shift 0 hs

theorem pair_zero (y : Y) : pair (0 : Y) y = 0 := by
  simp [pair, size, dist_comm]
theorem zero_pair (y : Y) : pair y 0 = 0 := by
  simp [pair, size]
theorem pair_self (y : Y) : pair y y = size y ^ 2 := by
  rw [pair, dist_self]
  ring

theorem pair_cap (t : ℝ) (y : Y) : pair (anchor t) y = t * len y := by
  unfold pair size anchor
  rw [Axial.dist_sq_shift, Axial.dist_sq_shift, dist_self, Axis.len_zero, dist_comm (0 : Y) y]
  ring
theorem cap_pair (t : ℝ) (y : Y) : pair y (anchor t) = t * len y := by
  rw [← pair_cap t y, pair, pair, dist_comm y (anchor t), add_comm (size y ^ 2)]

theorem inc {x y z w : Y} (h : x ≤ y) (k : z ≤ w) :
    pair y z - pair x z ≤ pair y w - pair x w := by
  have a := WBT.dist_sq_sort x y w z
  rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k, sup_eq_left.mpr k] at a
  unfold pair
  linarith only [a]

theorem inc_right {x y z : Y} (h : 0 ≤ x) (k : y ≤ z) : pair x y ≤ pair x z := by
  simpa only [pair_zero, sub_zero] using inc h k

theorem pair_le_len {x z : Y} {s : ℝ} (h : x ≤ anchor s) (k : 0 ≤ z) :
    pair x z ≤ s * len z := by
  have h' := inc h k
  rw [zero_pair, zero_pair, sub_self, pair_cap] at h'
  exact sub_nonneg.mp h'

theorem below {x z : Y} {s : ℝ} (h : x ≤ anchor s) (sq : size x ^ 2 = s * len x)
    (k : 0 ≤ z) (k' : z ≤ x) : pair x z = s * len z := by
  have h' := inc h k'
  rw [pair_cap, pair_cap, pair_self, sq, sub_self] at h'
  exact le_antisymm (pair_le_len h k) (sub_nonpos.mp h')

theorem agree {x y : Y} {s : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ anchor s)
    (e : len x = len y) : x = y := by
  have i := inc b a
  have j := inc b c
  rw [zero_pair, zero_pair, sub_self] at i
  rw [cap_pair, cap_pair, e, sub_self] at j
  apply dist_eq_zero.mp
  unfold pair at i j
  rw [dist_self, dist_comm y x] at i
  rw [dist_self] at j
  nlinarith only [i,j]
end

section
variable {X : Type*} [Flags X]
def D (U : Flags.Obj X) (t : ℝ) : X := dil t (Flags.ind U)

theorem cutD (U : Flags.Obj X) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    Flags.cut (D U t) v = if v ≤ 0 then ⊤ else if v ≤ t then U else ⊥ := by
  unfold D
  rcases ht.eq_or_lt with e|p
  · subst t
    rw [Cone.dil_nonpos le_rfl, Flags.cut_zero]
    split <;> simp_all
  rw [Flags.cut_dil p, Flags.cut_ind]
  simp only [zero_mul, div_le_iff₀ p, one_mul]

theorem cutAnchor (t v : ℝ) :
    Flags.cut (anchor (X := X) t) v = if v ≤ t then ⊤ else ⊥ := by
  simp only [anchor, Flags.cut_shift, Flags.cut_zero, sub_nonpos]

theorem Dbot {t : ℝ} (ht : 0 ≤ t) : D (⊥ : Flags.Obj X) t = 0 := by
  have e : ∀ v : ℝ, Flags.cut (D (⊥ : Flags.Obj X) t) v = Flags.cut 0 v := by
    intro v
    rw [cutD _ ht, Flags.cut_zero, ite_self]
  exact le_antisymm (Flags.le_iff_cut.mpr fun v => (e v).le)
    (Flags.le_iff_cut.mpr fun v => (e v).ge)

theorem Dtop {t : ℝ} (ht : 0 ≤ t) : D (⊤ : Flags.Obj X) t = anchor t := by
  have e : ∀ v : ℝ, Flags.cut (D (⊤ : Flags.Obj X) t) v = Flags.cut (anchor t) v := by
    intro v
    rw [cutD _ ht, cutAnchor]
    split_ifs <;> first | rfl | linarith
  exact le_antisymm (Flags.le_iff_cut.mpr fun v => (e v).le)
    (Flags.le_iff_cut.mpr fun v => (e v).ge)

theorem Dmono {U V : Flags.Obj X} (h : U ≤ V) (t : ℝ) : D U t ≤ D V t := by
  apply WBTCone.dil_mono
  apply Flags.le_iff_cut.mpr
  intro v
  rw [Flags.cut_ind, Flags.cut_ind]
  split_ifs <;> first | exact le_rfl | exact h

theorem Dtime (U : Flags.Obj X) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : D U s ≤ D U t := by
  apply Flags.le_iff_cut.mpr
  intro v
  rw [cutD _ hs, cutD _ (hs.trans h)]
  split_ifs <;> first | exact le_rfl | exact bot_le | linarith

theorem Dmove (U : Flags.Obj X) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    D U t ≤ shift (D U (t-s)) s := by
  apply Flags.le_iff_cut.mpr
  intro v
  rw [cutD _ (hs.trans h), Flags.cut_shift, cutD _ (sub_nonneg.mpr h)]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith

theorem ind_top : Flags.ind (⊤ : Flags.Obj X) = anchor 1 := by
  simpa only [D, Cone.dil_one] using (Dtop (X := X) zero_le_one)
theorem ind_bot : Flags.ind (⊥ : Flags.Obj X) = 0 := by
  simpa only [D, Cone.dil_one] using (Dbot (X := X) zero_le_one)


theorem sizeD (U : Flags.Obj X) {t : ℝ} (ht : 0 ≤ t) : size (D U t) = t * size (Flags.ind U) := by
  simpa only [D, size, Cone.dil_nonpos le_rfl, sub_zero, abs_of_nonneg ht]
    using Cone.dist_dil_self ht (le_refl (0 : ℝ)) (Flags.ind U)

variable [CutTheory X]

theorem lenD (U : Flags.Obj X) {t : ℝ} (ht : 0 ≤ t) : len (D U t) = t * len U := by
  rcases ht.eq_or_lt with e|p
  · subst t
    rw [D, Cone.dil_nonpos le_rfl, Axis.len_zero, zero_mul]
  have e : pair (D (⊤ : Flags.Obj X) t) (D U t) =
      t ^ 2 * pair (Flags.ind (⊤ : Flags.Obj X)) (Flags.ind U) := by
    rw [pair, pair, sizeD _ ht, sizeD _ ht, D, D, Cone.dist_dil ht]
    ring
  have lu : len (Flags.ind U) = len U := CutTheory.len_ind (X := X) U
  rw [Dtop ht, ind_top, pair_cap, pair_cap, lu, one_mul] at e
  apply mul_left_cancel₀ p.ne'
  rw [e, sq, mul_assoc]

theorem sqD (U : Flags.Obj X) {t : ℝ} (ht : 0 ≤ t) :
    size (D U t) ^ 2 = t * len (D U t) := by
  have e : size (Flags.ind U) ^ 2 = len U := CutTheory.size_sq_ind (X := X) U
  rw [sizeD _ ht, mul_pow, e, lenD _ ht, sq, mul_assoc]
end

section
variable {X Y : Type*} [Flags X] [WBT Y] {R : X → Y} (hr : OrderedSolar R)
include hr

theorem solar0 : R 0 = 0 := by
  have e := hr.size 0
  simpa only [size, dist_self, dist_eq_zero] using e

theorem capR (t : ℝ) : R (anchor t) = anchor t := by
  rw [anchor, hr.shift, solar0 hr, anchor]
theorem norm_shift (x : X) (t : ℝ) :
    2 * t * len (R x) + rate Y * t ^ 2 = 2 * t * len x + rate X * t ^ 2 := by
  have e := congrArg (fun a : ℝ => a ^ 2) (hr.size (shift x t))
  change size (R (shift x t)) ^ 2 = size (shift x t) ^ 2 at e
  rw [hr.shift, size, size, Axial.dist_sq_shift, Axial.dist_sq_shift,
    Axis.len_zero, Axis.len_zero, sub_zero, sub_zero] at e
  have w : dist (R x) 0 = dist x 0 := hr.size x
  rw [w] at e
  linarith only [e]

theorem rateR : rate Y = rate X := by
  have h := norm_shift hr 0 1
  rw [solar0 hr, Axis.len_zero, Axis.len_zero] at h
  simpa using h

theorem lenR (x : X) : len (R x) = len x := by
  have h := norm_shift hr x 1
  rw [rateR hr] at h
  linarith only [h]

theorem Dcap (U : Flags.Obj X) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ R (D U t) ∧ R (D U t) ≤ anchor t := by
  have a := hr.mono (Dmono (U := ⊥) (V := U) bot_le t)
  have b := hr.mono (Dmono (U := U) (V := ⊤) le_top t)
  rw [Dbot ht, solar0 hr] at a
  rw [Dtop ht, capR hr] at b
  exact ⟨a,b⟩


variable [CutTheory X]

theorem finite_below (U : Flags.Obj X) {r : ℝ} (p : 0 ≤ r) {z : Y} (k : 0 ≤ z)
    (h : z ≤ R (D U r)) : pair (R (D U r)) z = r * len z :=
  below (Dcap hr U p).2 (by rw [hr.size, lenR hr, sqD U p]) k h

theorem cut_inf (U : Flags.Obj X) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) :
    R (D U t) ⊓ anchor s = R (D U s) := by
  let z := R (D U t) ⊓ anchor s
  have b : R (D U s) ≤ z := le_inf (hr.mono (Dtime U hs st)) (Dcap hr U hs).2
  have a := (Dcap hr U hs).1
  have h := hs.trans st
  apply Eq.symm
  apply agree a b (show z ≤ anchor s from inf_le_right)
  rcases h.eq_or_lt with e|ht
  · have es : s = 0 := by linarith
    subst s
    have u : z ≤ 0 := le_trans inf_le_right (le_of_eq base0)
    exact congrArg len (le_antisymm b (u.trans a))
  have v := inc_right (Dcap hr U h).1 (show z ≤ anchor s from inf_le_right)
  rw [finite_below hr U h (a.trans b) (show z ≤ R (D U t) from inf_le_left),
    cap_pair, lenR hr, lenD U h] at v
  refine le_antisymm (len_mono b) ?_
  rw [lenR hr, lenD U hs]
  apply le_of_mul_le_mul_left _ ht
  exact v.trans_eq (by ring)

theorem cut_sup (U : Flags.Obj X) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) :
    R (D U t) ⊔ anchor s = shift (R (D U (t-s))) s := by
  have ht := hs.trans st
  have p := sub_nonneg.mpr st
  have low := (Dcap hr U ht).1
  have u := hr.mono (Dmove U hs st)
  rw [hr.shift] at u
  have v := ShiftLat.shift_mono s (Dcap hr U p).1
  have w := ShiftLat.shift_mono s (Dcap hr U p).2
  change shift (R (D U (t-s))) s ≤ shift (shift 0 (t-s)) s at w
  rw [Axis.shift_shift, sub_add_cancel] at w
  refine agree (low.trans le_sup_left) (sup_le u v) w ?_
  have eq := len_val (R (D U t)) (anchor s)
  rw [cut_inf hr U hs st, lenR hr, lenR hr] at eq
  rw [Axis.len_shift, lenR hr, lenD _ p]
  rw [anchor, Axis.len_shift, Axis.len_zero, lenD _ hs, lenD _ ht] at eq
  unfold anchor
  linarith only [eq]


theorem specR : IsSpec (specialize R) where
  rate := (rateR hr).trans (CutTheory.total_obj (X := X)).symm
  nonpos U _ ht := by rw [specialize, Cone.dil_nonpos ht, solar0 hr]
  mono h t := hr.mono (Dmono h t)
  bot t := by
    change R (D (⊥ : Flags.Obj X) t) = 0
    rcases le_total t 0 with h|h
    · rw [D, Cone.dil_nonpos h, solar0 hr]
    rw [Dbot h, solar0 hr]
  top ht := by
    change R (D (⊤ : Flags.Obj X) _) = _
    rw [Dtop ht, capR hr]
  len U t ht := (lenR hr (D U t)).trans (lenD U ht)
  inf_anchor U _ _ := cut_inf hr U
  sup_anchor U _ _ := cut_sup hr U
end

section
variable {Y : Type*} [WBT Y]
/-- Once the finite pairing is linear, the limit drops just the constant
    squared length of the reference point divided by twice the radius. -/
theorem read_ray {f : ℝ → Y} {z : Y} {a : ℝ}
    (h : ∀ᶠ r in atTop, pair (f r) z = r * a) : rayPair f z = a := by
  have l : Tendsto (fun r : ℝ => (size z ^ 2 / 2) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have k : Tendsto (fun r : ℝ => a - (size z ^ 2 / 2) / r) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub l
  unfold rayPair
  apply Tendsto.limUnder_eq
  apply k.congr'
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hp
  unfold pair at hr
  field_simp
  linarith only [hr]
end

section
variable {X Y : Type*} [Flags X] [CutTheory X] [WBT Y] {R : X → Y}
    (hr : OrderedSolar R)
include hr
theorem charge_low (U : Flags.Obj X) {t : ℝ} (p : 0 ≤ t) {z : Y} (k : 0 ≤ z)
    (h : z ≤ R (D U t)) : charge R (Flags.ind U) z = len z := by
  apply read_ray
  filter_upwards [eventually_ge_atTop t] with r tr
  exact finite_below hr U (p.trans tr) k (h.trans (hr.mono (Dtime U p tr)))

theorem charge_high (U : Flags.Obj X) {t : ℝ} (p : 0 ≤ t) {z : Y}
    (h : R (D U t) ≤ z) (k : z ≤ anchor t) : charge R (Flags.ind U) z = t * len U := by
  apply read_ray
  filter_upwards [eventually_ge_atTop t] with r tr
  have pos := (Dcap hr U (p.trans tr)).1
  have lo := inc_right pos h
  have hi := inc_right pos k
  rw [finite_below hr U (p.trans tr) (Dcap hr U p).1 (hr.mono (Dtime U p tr)),
    lenR hr, lenD _ p] at lo
  rw [cap_pair, lenR hr, lenD _ (p.trans tr)] at hi
  exact le_antisymm (hi.trans_eq (by ring)) lo

theorem defect_charge (U V : Flags.Obj X) {t : ℝ} (p : 0 ≤ t) :
    let z := R (D U t) ⊓ R (D V t)
    defect (specialize R) U V t =
      charge R (Flags.ind U) z + charge R (Flags.ind V) z -
      charge R (Flags.ind (U ⊓ V)) z - charge R (Flags.ind (U ⊔ V)) z := by
  let z := R (D U t) ⊓ R (D V t)
  have l : z ≤ R (D U t) := inf_le_left
  have r : z ≤ R (D V t) := inf_le_right
  have hi : z ≤ anchor t := l.trans (Dcap hr U p).2
  have lo : 0 ≤ z := le_inf (Dcap hr U p).1 (Dcap hr V p).1
  have a : R (D (U ⊓ V) t) ≤ z :=
    le_inf (hr.mono (Dmono inf_le_left t)) (hr.mono (Dmono inf_le_right t))
  have b : z ≤ R (D (U ⊔ V) t) := l.trans (hr.mono (Dmono le_sup_left t))
  dsimp only
  rw [charge_low hr U p lo l, charge_low hr V p lo r,
    charge_high hr _ p a hi, charge_low hr _ p lo b]
  change len z - t * len (U ⊓ V) = _
  ring
end


theorem rebalance {a b c d : WithTop ℝ} {p q u v : ℝ}
    (h : a + ↑(-p) + (b + ↑(-q)) ≤ c + ↑(-u) + (d + ↑(-v))) :
    a + b + ↑(u + v - p - q) ≤ c + d := by
  calc
    _ = (a + ↑(-p) + (b + ↑(-q))) + ↑(u + v) := by
      rw [show u + v - p - q = -p + -q + (u+v) by ring,
        WithTop.coe_add, WithTop.coe_add]
      ac_rfl
    _ ≤ (c + ↑(-u) + (d + ↑(-v))) + ↑(u + v) := add_le_add_left h _
    _ = c + d := by
      calc
        _ = c + d + (↑(-u) + ↑(-v) + (↑(u+v) : WithTop ℝ)) := by ac_rfl
        _ = _ := by
          rw [← WithTop.coe_add, ← WithTop.coe_add, show -u + -v + (u + v) = 0 by ring]
          simp

section
variable {ι : Type} {ν : ι → ℝ} {X : Type} [Flags X] [CutTheory X]
  {Y : ι → Type} [∀ i, WBT (Y i)] {R : ∀ i, X → Y i} {h : X → WithTop ℝ}

theorem angle_at (A : Arithmetic ν R h) (U V : Obj X) (s : Finset ι)
    (t : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ t i) :
    h (ind (U ⊓ V)) + h (ind (U ⊔ V)) +
      ↑(∑ i ∈ s, ν i * defect (specialize (R i)) U V (t i) : ℝ) ≤ h (ind U) + h (ind V) := by
  let z : ∀ i, Y i := fun i => R i (D U (t i)) ⊓ R i (D V (t i))
  have g := A.aug_submod s z (ind U) (ind V)
  rw [← CutTheory.ind_inf, ← CutTheory.ind_sup] at g
  unfold aug reward at g
  simp only [zero_pair, zero_add] at g
  have q := rebalance g
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at q
  refine le_trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr (Finset.sum_le_sum ?_))) q
  intro i hi
  have hr : OrderedSolar (R i) := ⟨A.solar i, A.mono i⟩
  have e : defect (specialize (R i)) U V (t i) =
      charge (R i) (ind U) (z i) + charge (R i) (ind V) (z i) -
      charge (R i) (ind (U ⊓ V)) (z i) - charge (R i) (ind (U ⊔ V)) (z i) :=
    defect_charge hr U V (hp i hi)
  rw [e, mul_sub, mul_sub, mul_add]
end

theorem angles (cuts : CutAPI.{0}) : AngleAPI.{0,0} where
  isSpec A i := by
    let := A.flags
    let := A.localBT
    let := cuts.cuts A.X
    exact specR (R := A.R i) ⟨A.arith.solar i, A.arith.mono i⟩
  ht_bot A := by
    let := A.flags
    let := A.localBT
    change A.h (Flags.ind (⊥ : Flags.Obj A.X)) = 0
    rw [ind_bot, ← base0 (Y := A.X)]
    exact A.arith.anchor 0
  ht_top A := by
    let := A.flags
    let := A.localBT
    change A.h (Flags.ind (⊤ : Flags.Obj A.X)) = 0
    rw [ind_top]
    exact A.arith.anchor 1
  angle A := by
    let := A.flags
    let := A.localBT
    let := cuts.cuts A.X
    exact angle_at A.arith


theorem recognized : RecognitionAPI.{0} where
  recognize _X _ L _ a :=
    ⟨{ Obj := L, rankLat := inferInstance, cut := a.toCut, ind := a.toInd
       isFil_cut := a.isFil, exists_cut := a.exists_cut, le_iff_cut := a.le_iff_cut
       len_eq_cut := a.len_eq_cut, cut_zero := a.cut_zero, cut_shift := a.cut_shift
       cut_dil := a.cut_dil, cut_ind := a.cut_ind }⟩

/- ExtendedAPI asks only for a register with the same indexing weights.
   No map, compatibility or nonzero size is required. -/
section
local instance vl : ValLat Unit where
  len := fun _ => 0
  len_mono _ _ _ := le_rfl
  len_val _ _ := rfl
local instance st : Strict Unit where
  strictMono_len := by intro a b h; exact (h.ne (Subsingleton.elim a b)).elim
local instance rl : RankLat Unit where
  len_bot := rfl
  dist_eq_d1 x y := by
    rw [Subsingleton.elim x y, dist_self]
    simp [d1, gap]
  strict := st
  complete := inferInstance

local instance wl : WindowLat Unit where
  shift := fun x _ => x
  rate := 0
  rate_nonneg := le_rfl
  shift_zero _ := rfl
  shift_shift _ _ _ := rfl
  len_zero := rfl
  len_shift _ _ := by simp
  shift_mono _ := monotone_id
  monotone_shift _ := monotone_const
  strict := st
  capped x := ⟨0,0,le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩

def trivialSpec : Unit → ℝ → Unit := fun _ _ => ()

theorem trivial_ok : IsSpec trivialSpec where
  rate := rfl
  nonpos _ _ _ := rfl
  mono _ _ := le_rfl
  bot _ := rfl
  top _ := rfl
  len _ _ _ := by change (0 : ℝ) = _ * 0; rw [mul_zero]
  inf_anchor _ _ _ _ _ := rfl
  sup_anchor _ _ _ _ _ := rfl

def smallRegister {ι : Type} (ν : ι → ℝ) : Register.{0,0} ν where
  L := Unit
  rankLat := rl
  X := fun _ => Unit
  windowLat := fun _ => wl
  ht := fun _ => 0
  ht_nonneg _ := le_rfl
  ht_bot := rfl
  ht_top := rfl
  spec := fun _ => trivialSpec
  isSpec := fun _ => trivial_ok
  angle := by
    intro x y s t _
    have e (r : ℝ) : defect trivialSpec x y r = 0 := by
      change (0 : ℝ) - r * 0 = 0
      ring
    simp only [e, mul_zero, Finset.sum_const_zero]
    simp
end

theorem extended : ExtendedAPI.{0,0} where
  exists_ext _ := ⟨smallRegister _⟩

end SpecializedCap
end

theorem Conjectures.Bsd.ClosureHwArAngleRegister : (Conjectures.Bsd.HwCoreMega.Targets.ArAngleAndExtendedTarget) := by
  intro cuts _
  exact ⟨SpecializedCap.angles cuts, SpecializedCap.recognized, SpecializedCap.extended⟩
