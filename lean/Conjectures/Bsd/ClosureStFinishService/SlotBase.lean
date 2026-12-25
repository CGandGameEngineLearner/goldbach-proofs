import Conjectures.Bsd.ClosureStFinishService.SlotCoh
import Conjectures.Bsd.ClosureStFinishService.SlotBox
import Conjectures.Bsd.ClosureStFinishService.PNT

/-
HasRate, TailSep/IsoRad, joint/period/cross/cost/window/pay, flows, stable cuts,
and exact slot speed (speed_slot, hasRate_slot).
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Slot/{Tail,Joint,Rank,Period,PeriodGeneric,Cross,Cost,Thin,Window,Pay,
FlowDefs,FlowCutDefs,FlowOps,Flow,Stable,Split}, C07/E/Bin.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.ClosureStFinishService.SlotAux

/-! ### Affine functions (HasRate) -/

def HasRate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ u v, f v - f u = s * (v - u)

namespace HasRate
variable {f g : ℝ → ℝ} {s t : ℝ}

theorem const (c : ℝ) : HasRate (fun _ => c) 0 := fun _ _ => by simp
theorem eq (hf : HasRate f s) (x : ℝ) : f x = s * x + f 0 := by linarith [hf 0 x]
theorem add (hf : HasRate f s) (hg : HasRate g t) : HasRate (fun x => f x + g x) (s + t) :=
  fun x y => by linarith [hf x y, hg x y]
theorem sub (hf : HasRate f s) (hg : HasRate g t) : HasRate (fun x => f x - g x) (s - t) :=
  fun x y => by linarith [hf x y, hg x y]
theorem cong (hf : HasRate f s) (e : ∀ x, f x = g x) : HasRate g s :=
  fun x y => by rw [← e, ← e, hf x y]

theorem eq_of_le (hf : HasRate f s) (hg : HasRate g t) (h : ∀ x, f x ≤ g x) : s = t := by
  by_contra ne
  let x := (g 0 - f 0 + 1) / (s - t)
  have : x * (s - t) = g 0 - f 0 + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  linarith [this, h x, hf.eq x, hg.eq x]

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {s : ι → ℝ} (A : Finset ι)
    (h : ∀ i ∈ A, HasRate (f i) (s i)) :
    HasRate (fun x => ∑ i ∈ A, f i x) (∑ i ∈ A, s i) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h i hi x y

private theorem linear_le (G : ℝ →+ ℝ) (mono : Monotone G) (x : ℝ) : G x ≤ G 1 * x := by
  have bound : ∀ y : ℝ, G y ≤ G 1 * (y + 1) := fun y => calc
    G y ≤ G (⌈y⌉ • 1) := mono (by simpa using Int.le_ceil y)
    _ = G 1 * ⌈y⌉ := by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    _ ≤ G 1 * (y + 1) := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one y).le
      (by simpa using mono zero_le_one)
  by_contra! c
  obtain ⟨n, hn⟩ := Archimedean.arch (G 1 + 1) (sub_pos.mpr c)
  have h := bound (n • x)
  rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  rw [nsmul_eq_mul] at hn
  linarith

theorem of_incr (mon : Monotone f)
    (inc : ∀ d, 0 ≤ d → ∀ x y, f (x + d) - f x = f (y + d) - f y) :
    HasRate f (f 1 - f 0) := by
  have all : ∀ d x y, f (x + d) - f x = f (y + d) - f y := fun d x y => by
    rcases le_total 0 d with h | h
    · exact inc d h x y
    · have := inc (-d) (by linarith) (x + d) (y + d)
      rw [add_neg_cancel_right, add_neg_cancel_right] at this
      linarith
  let G : ℝ →+ ℝ := {
    toFun := fun x => f x - f 0
    map_zero' := sub_self _
    map_add' := fun x y => by have := all y x 0; rw [zero_add] at this; linarith
  }
  have m : Monotone G := fun _ _ h => sub_le_sub_right (mon h) _
  intro x y
  have e : f y - f x = G (y - x) := by rw [map_sub]; simp [G]
  rw [e]; change _ = G 1 * _
  refine le_antisymm (linear_le G m _) ?_
  simpa only [map_neg, mul_neg, neg_le_neg_iff] using linear_le G m (-(y - x))

end HasRate

/-! ### Stack lift/ker/diag helpers and Table operations -/

section StackLift
variable {C D : Sheet} {ι : Type*} [Finite ι]

private theorem ob_sum_apply' (X Y : C.Ob) (t : Finset ι) (f : ι → C.Arr) (x : C.El) :
    X.sum Y t f x = ∑ i ∈ t, Y.id (f i (X.id x)) := by
  change (∑ i ∈ t, (Y.id.comp ((f i).comp X.id)).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

private theorem ob_sumAll_apply' [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by
  have heq : X.sumAll Y f = X.sum Y Finset.univ f := by
    unfold Ob.sumAll
    exact congrArg (fun s : Finset ι => X.sum Y s f) (Finset.ext fun i => by simp)
  rw [heq]; exact ob_sum_apply' X Y Finset.univ f x

private def stackPack (s : C.Stack ι) (x : ι → C.El) : C.El :=
  letI := Fintype.ofFinite ι
  ∑ i, s.inc i (x i)

private theorem stack_pack_mem (s : C.Stack ι) (x : ι → C.El) :
    stackPack s x ∈ s.total.full := by
  letI := Fintype.ofFinite ι
  exact s.total.full.sum_mem fun i _ => (s.inc_on i).tgt ▸ (s.inc i).apply_mem (x i)

private theorem stack_pr_pack_of_mem (s : C.Stack ι) {x : ι → C.El}
    (hx : ∀ i, x i ∈ (s.part i).full) (i : ι) :
    s.pr i (stackPack s x) = x i := by
  letI := Fintype.ofFinite ι
  unfold stackPack
  rw [map_sum (s.pr i).run, Finset.sum_eq_single i]
  · have h := congrArg (fun a : C.Arr => a (x i)) (s.pr_inc i)
    rw [Arr.comp_apply, Ob.id_apply (hx i)] at h; exact h
  · intro j _ hji
    have h := congrArg (fun a : C.Arr => a (x j)) (s.pr_inc_ne hji.symm)
    rwa [Arr.comp_apply, Ob.zero_apply] at h
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem stack_sum_inc_pr (s : C.Stack ι) {x : C.El} (hx : x ∈ s.total.full) :
    stackPack s (fun i => s.pr i x) = x := by
  letI := Fintype.ofFinite ι
  have h := congrArg (fun a : C.Arr => a x) s.sum_inc_pr
  rw [ob_sumAll_apply', Ob.id_apply hx] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  rw [Arr.comp_apply, Arr.id_apply_apply (s.inc_on i).tgt (s.pr i x)]

private theorem stack_el_ext (s : C.Stack ι) {x y : C.El}
    (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (h : ∀ i, s.pr i x = s.pr i y) : x = y := by
  rw [← stack_sum_inc_pr s hx, ← stack_sum_inc_pr s hy]
  unfold stackPack; congr 1; funext i; exact congrArg (s.inc i).run (h i)

private theorem stack_lift_on (s : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) :
    Arr.On (s.lift X f) X s.total := ⟨rfl, rfl⟩

private theorem stack_pr_lift (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) (i : ι) :
    Arr.comp (s.pr i) (s.lift X f) = f i := by
  letI := Fintype.ofFinite ι
  refine Arr.ext (by rw [Arr.src_comp, (stack_lift_on s X f).src, (hf i).src])
    (by rw [Arr.tgt_comp, (s.pr_on i).tgt, (hf i).tgt]) fun x => ?_
  rw [Arr.comp_apply]
  change s.pr i (X.sumAll s.total (fun j => Arr.comp (s.inc j) (f j)) x) = f i x
  rw [ob_sumAll_apply', map_sum (s.pr i).run, Finset.sum_eq_single i]
  · rw [Arr.id_apply_apply (by rw [Arr.tgt_comp, (s.inc_on i).tgt]), Arr.comp_apply,
        ← Arr.comp_apply (s.pr i), s.pr_inc i,
        Arr.id_apply_apply (hf i).tgt, Arr.apply_id (hf i).src]
  · intro j _ hji
    rw [Arr.id_apply_apply (by rw [Arr.tgt_comp, (s.inc_on j).tgt]), Arr.comp_apply,
        ← Arr.comp_apply (s.pr i), s.pr_inc_ne hji.symm, Ob.zero_apply]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem stack_pr_lift_apply (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i x := by
  rw [← Arr.comp_apply, stack_pr_lift s hf i]

private theorem stack_pr_ext (s : C.Stack ι) {X : C.Ob} {a b : C.Arr}
    (ha : Arr.On a X s.total) (hb : Arr.On b X s.total)
    (h : ∀ i, Arr.comp (s.pr i) a = Arr.comp (s.pr i) b) : a = b :=
  Arr.ext (ha.src.trans hb.src.symm) (ha.tgt.trans hb.tgt.symm) fun x =>
    stack_el_ext s (ha.tgt ▸ a.apply_mem x) (hb.tgt ▸ b.apply_mem x) fun i => by
      have := congrArg (fun u : C.Arr => u x) (h i)
      simpa only [Arr.comp_apply] using this

private theorem stack_lift_comp (s : C.Stack ι) {X Y : C.Ob} {a : C.Arr}
    (ha : Arr.On a Y X) {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    Arr.comp (s.lift X f) a = s.lift Y (fun i => Arr.comp (f i) a) :=
  stack_pr_ext s ((stack_lift_on s X f).comp ha) (stack_lift_on s Y _) fun i => by
    rw [← Arr.comp_assoc, stack_pr_lift s hf i,
        stack_pr_lift s (fun j => (hf j).comp ha) i]

private theorem stack_diag_on (s t : C.Stack ι) (f : ι → C.Arr) :
    Arr.On (s.diag t f) s.total t.total := ⟨rfl, rfl⟩

private theorem stack_diag_eq_lift (s t : C.Stack ι) (f : ι → C.Arr) :
    s.diag t f = t.lift s.total (fun i => Arr.comp (f i) (s.pr i)) := rfl

private theorem stack_diag_lift (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) {X : C.Ob} {g : ι → C.Arr}
    (hg : ∀ i, Arr.On (g i) X (s.part i)) :
    Arr.comp (s.diag t f) (s.lift X g) = t.lift X (fun i => Arr.comp (f i) (g i)) := by
  rw [stack_diag_eq_lift, stack_lift_comp t (stack_lift_on s X g) (fun i => (hf i).comp (s.pr_on i))]
  refine stack_pr_ext t (stack_lift_on t X _) (stack_lift_on t X _) fun i => ?_
  rw [stack_pr_lift t (fun j => ((hf j).comp (s.pr_on j)).comp (stack_lift_on s X g)) i,
      stack_pr_lift t (fun j => (hf j).comp (hg j)) i, Arr.comp_assoc, stack_pr_lift s hg i]

private theorem stack_epi_pr (s : C.Stack ι) (i : ι) : (s.pr i).Epi :=
  epi_of_right_inv (g := s.inc i) (by rw [s.pr_inc i, (s.pr_on i).tgt])

private theorem stack_iso_diag (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) (hi : ∀ i, (f i).Iso) :
    (s.diag t f).Iso := by
  have hm : (s.diag t f).Mono := le_bot_iff.mp fun x hx => by
    obtain ⟨hxm, hx0⟩ := Arr.mem_ker.mp hx
    rw [(stack_diag_on s t f).src] at hxm
    refine mem_cut_bot.mpr (stack_el_ext s hxm s.total.full.zero_mem fun i => ?_)
    have h1 : f i (s.pr i x) = 0 := by
      have := congrArg (t.pr i).run hx0
      rw [map_zero] at this
      have hp := stack_pr_lift_apply t (fun j => (hf j).comp (s.pr_on j)) i x
      rw [Arr.comp_apply] at hp
      exact hp.symm.trans this
    have hk : s.pr i x ∈ (f i).ker := Arr.mem_ker.mpr ⟨(hf i).src.symm ▸ (s.pr_on i).tgt ▸ (s.pr i).apply_mem x, h1⟩
    rw [map_zero]; exact mem_cut_bot.mp ((hi i).1.le hk)
  have he : (s.diag t f).Epi := le_antisymm ((stack_diag_on s t f).tgt ▸ (s.diag t f).im_le_full) fun y hy => by
    rw [(stack_diag_on s t f).tgt] at hy
    have hxi : ∀ i, (f i).inv (t.pr i y) ∈ (s.part i).full := fun i => by
      have hm := (f i).inv.apply_mem (t.pr i y)
      rwa [Arr.tgt_inv, (hf i).src] at hm
    let x := stackPack s (fun i => (f i).inv (t.pr i y))
    refine Arr.mem_im.mpr ⟨x, (stack_diag_on s t f).src.symm ▸ stack_pack_mem s _, ?_⟩
    refine stack_el_ext t ((stack_diag_on s t f).tgt ▸ (s.diag t f).apply_mem x) hy fun i => ?_
    rw [stack_diag_eq_lift, stack_pr_lift_apply t (fun j => (hf j).comp (s.pr_on j)) i x,
        Arr.comp_apply, stack_pr_pack_of_mem s hxi i, ← Arr.comp_apply, iso_comp_inv (hi i),
        Ob.id_apply ((hf i).tgt.symm ▸ (t.pr_on i).tgt ▸ (t.pr i).apply_mem y)]
  exact ⟨hm, he⟩

private theorem map_arr_sumAll (φ : C.Map D) [φ.Total] (X Y : C.Ob) (f : ι → C.Arr)
    (hf : ∀ i, Arr.On (f i) X Y) :
    φ.arr (X.sumAll Y f) = (φ.ob X).sumAll (φ.ob Y) (fun i => φ.arr (f i)) := by
  letI := Fintype.ofFinite ι
  have hsum : ∀ t : Finset ι,
      φ.arr (X.sum Y t f) = (φ.ob X).sum (φ.ob Y) t (fun i => φ.arr (f i)) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [show X.sum Y ∅ f = X.zero Y from Arr.ext rfl rfl fun x => by simp [ob_sum_apply', Ob.zero_apply],
          show (φ.ob X).sum (φ.ob Y) ∅ (fun i => φ.arr (f i)) = (φ.ob X).zero (φ.ob Y) from
            Arr.ext rfl rfl fun x => by simp [ob_sum_apply', Ob.zero_apply],
          arr_zeroT φ]
    | @insert a s ha ih =>
      have hp1 : (Arr.comp Y.id (Arr.comp (f a) X.id)).Par (X.sum Y s f) :=
        ⟨by rw [Arr.src_comp, Arr.src_comp, Ob.src_id]; rfl,
         by rw [Arr.tgt_comp, Ob.tgt_id]; rfl⟩
      have hp2 : (Arr.comp (φ.ob Y).id (Arr.comp (φ.arr (f a)) (φ.ob X).id)).Par
          ((φ.ob X).sum (φ.ob Y) s (fun i => φ.arr (f i))) :=
        ⟨by rw [Arr.src_comp, Arr.src_comp, Ob.src_id]; rfl,
         by rw [Arr.tgt_comp, Ob.tgt_id]; rfl⟩
      have h1 : X.sum Y (insert a s) f = Arr.comp Y.id (Arr.comp (f a) X.id) + X.sum Y s f :=
        Arr.ext rfl rfl fun x => by
          rw [ob_sum_apply', Finset.sum_insert ha, Arr.add_apply hp1, ob_sum_apply',
              Arr.comp_apply, Arr.comp_apply]
      have h2 : (φ.ob X).sum (φ.ob Y) (insert a s) (fun i => φ.arr (f i)) =
          Arr.comp (φ.ob Y).id (Arr.comp (φ.arr (f a)) (φ.ob X).id) +
            (φ.ob X).sum (φ.ob Y) s (fun i => φ.arr (f i)) :=
        Arr.ext rfl rfl fun x => by
          rw [ob_sum_apply', Finset.sum_insert ha, Arr.add_apply hp2, ob_sum_apply',
              Arr.comp_apply, Arr.comp_apply]
      rw [h1, h2, arr_addT φ hp1, ih,
          Arr.comp_id (hf a).src, Arr.id_comp (hf a).tgt,
          Arr.comp_id (by rw [φ.src_arr, (hf a).src]), Arr.id_comp (by rw [φ.tgt_arr, (hf a).tgt])]
  have he1 : X.sumAll Y f = X.sum Y Finset.univ f :=
    congrArg (fun u : Finset ι => X.sum Y u f) (Finset.ext fun i => by simp)
  have he2 : (φ.ob X).sumAll (φ.ob Y) (fun i => φ.arr (f i)) =
      (φ.ob X).sum (φ.ob Y) Finset.univ (fun i => φ.arr (f i)) :=
    congrArg (fun u : Finset ι => (φ.ob X).sum (φ.ob Y) u (fun i => φ.arr (f i))) (Finset.ext fun i => by simp)
  rw [he1, he2]; exact hsum Finset.univ

private def stackMapB (φ : C.Map D) [φ.Total] (s : C.Stack ι) : D.Stack ι where
  total := φ.ob s.total
  part i := φ.ob (s.part i)
  inc i := φ.arr (s.inc i)
  pr i := φ.arr (s.pr i)
  inc_on i := ⟨by rw [φ.src_arr, (s.inc_on i).src], by rw [φ.tgt_arr, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [φ.src_arr, (s.pr_on i).src], by rw [φ.tgt_arr, (s.pr_on i).tgt]⟩
  pr_inc i := by rw [← arr_compT φ ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc i, arr_idT φ]
  pr_inc_ne h := by rw [← arr_compT φ ((s.inc_on _).tgt.trans (s.pr_on _).src.symm), s.pr_inc_ne h, arr_zeroT φ]
  sum_inc_pr := by
    have := map_arr_sumAll φ s.total s.total (fun i => Arr.comp (s.inc i) (s.pr i))
      (fun i => (s.inc_on i).comp (s.pr_on i))
    rw [s.sum_inc_pr, arr_idT φ] at this
    refine (congrArg (fun u => (φ.ob s.total).sumAll (φ.ob s.total) u) (funext fun i =>
      (arr_compT φ ((s.pr_on i).tgt.trans (s.inc_on i).src.symm)).symm)).trans this.symm

private theorem isHom_comp_rad {X Y Z : C.Radial} {f g : ℝ → C.Arr}
    (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z (fun w => Arr.comp (g w) (f w)) :=
  Table.isHom_radial (fun w => (hg.on w).comp (hf.on w)) fun q u v => by
    calc Arr.comp (Arr.comp (g v) (f v)) (X.rad q u v)
        = Arr.comp (g v) (Arr.comp (f v) (X.rad q u v)) := Arr.comp_assoc _ _ _
      _ = Arr.comp (g v) (Arr.comp (Y.rad q u v) (f u)) := by rw [hf.rad q u v]
      _ = Arr.comp (Arr.comp (g v) (Y.rad q u v)) (f u) := (Arr.comp_assoc _ _ _).symm
      _ = Arr.comp (Arr.comp (Z.rad q u v) (g u)) (f u) := by rw [hg.rad q u v]
      _ = Arr.comp (Z.rad q u v) (Arr.comp (g u) (f u)) := Arr.comp_assoc _ _ _

private theorem epi_of_epi_comp' {g f : C.Arr} (h : (Arr.comp g f).Epi) : g.Epi :=
  le_antisymm g.im_le_full (by rw [← show (Arr.comp g f).tgt = g.tgt from rfl, ← h]; exact Arr.im_comp_le_im g f)

theorem stack_epi_lift_iff (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    (s.lift X f).Epi ↔
      ∀ y : ι → C.El, (∀ i, y i ∈ (s.part i).full) → ∃ x ∈ X.full, ∀ i, f i x = y i := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, e⟩ := Arr.mem_im.mp (h.symm ▸ stack_pack_mem s y)
    refine ⟨x, hx, fun i => ?_⟩
    rw [← stack_pr_lift_apply s hf i x, e, stack_pr_pack_of_mem s hy i]
  · intro h
    refine le_antisymm (s.lift X f).im_le_full fun y hy => ?_
    obtain ⟨x, hx, e⟩ := h (fun i => s.pr i y) fun i => (s.pr_on i).tgt ▸ (s.pr i).apply_mem y
    exact Arr.mem_im.mpr ⟨x, hx, stack_el_ext s ((stack_lift_on s X f).tgt ▸ (s.lift X f).apply_mem x) hy fun i => by
      rw [stack_pr_lift_apply s hf i x, e]⟩

theorem stack_ker_lift_iff (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) {U : C.Cut} :
    U ≤ (s.lift X f).ker ↔ U ≤ X.full ∧ ∀ i, U ≤ (f i).ker := by
  constructor
  · intro h
    refine ⟨h.trans ((stack_lift_on s X f).src ▸ (s.lift X f).ker_le_full), fun i => ?_⟩
    rw [← stack_pr_lift s hf i]
    exact h.trans (Arr.ker_le_ker_comp _ _)
  · rintro ⟨h, h'⟩ x hx
    refine Arr.mem_ker.mpr ⟨(stack_lift_on s X f).src.symm ▸ h hx, ?_⟩
    apply stack_el_ext s ((stack_lift_on s X f).tgt ▸ (s.lift X f).apply_mem x) s.total.full.zero_mem
    intro i
    rw [map_zero, stack_pr_lift_apply s hf i x]
    exact (Arr.mem_ker.mp (h' i hx)).2

theorem map_arr_liftT (φ : C.Map D) [φ.Total] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    φ.arr (s.lift X f) = (stackMapB φ s).lift (φ.ob X) (fun i => φ.arr (f i)) := by
  apply stack_pr_ext (stackMapB φ s) (X := φ.ob X)
    ⟨(φ.src_arr _).trans (congrArg φ.ob (stack_lift_on s X f).src),
     (φ.tgt_arr _).trans (congrArg φ.ob (stack_lift_on s X f).tgt)⟩
    (stack_lift_on (stackMapB φ s) _ _)
  intro i
  change Arr.comp (φ.arr (s.pr i)) (φ.arr (s.lift X f)) =
    Arr.comp ((stackMapB φ s).pr i) ((stackMapB φ s).lift (φ.ob X) (fun j => φ.arr (f j)))
  rw [← arr_compT φ ((stack_lift_on s X f).tgt.trans (s.pr_on i).src.symm),
      stack_pr_lift s hf i,
      stack_pr_lift (stackMapB φ s) (fun j => ⟨(φ.src_arr _).trans (congrArg φ.ob (hf j).src),
        (φ.tgt_arr _).trans (congrArg φ.ob (hf j).tgt)⟩) i]

theorem map_arr_diagT (φ : C.Map D) [φ.Total] (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) :
    φ.arr (s.diag t f) = (stackMapB φ s).diag (stackMapB φ t) (fun i => φ.arr (f i)) := by
  rw [stack_diag_eq_lift, map_arr_liftT φ t (fun i => (hf i).comp (s.pr_on i)),
      stack_diag_eq_lift]
  congr 1; funext i
  exact arr_compT φ ((s.pr_on i).tgt.trans (hf i).src.symm)

theorem stack_epi_arr_lift_iff (φ : C.Map D) [φ.Total] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    (φ.arr (s.lift X f)).Epi ↔
      ∀ y : ι → D.El, (∀ i, y i ∈ (φ.ob (s.part i)).full) →
        ∃ x ∈ (φ.ob X).full, ∀ i, φ.arr (f i) x = y i := by
  rw [map_arr_liftT φ s hf]
  exact stack_epi_lift_iff (stackMapB φ s) (fun i => ⟨(φ.src_arr _).trans (congrArg φ.ob (hf i).src),
    (φ.tgt_arr _).trans (congrArg φ.ob (hf i).tgt)⟩)

theorem stack_ker_arr_lift_iff (φ : C.Map D) [φ.Total] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) {U : D.Cut} :
    U ≤ (φ.arr (s.lift X f)).ker ↔ U ≤ (φ.ob X).full ∧ ∀ i, U ≤ (φ.arr (f i)).ker := by
  rw [map_arr_liftT φ s hf]
  exact stack_ker_lift_iff (stackMapB φ s) (fun i => ⟨(φ.src_arr _).trans (congrArg φ.ob (hf i).src),
    (φ.tgt_arr _).trans (congrArg φ.ob (hf i).tgt)⟩)

end StackLift

/-! ### TailSep and IsoRad -/

section RadialTail
variable {C : Sheet} {X Y Z : C.Radial} {f g : ℝ → C.Arr} {P : GoodSet}

def IsoRad (Y : C.Radial) (p : Nat.Primes) : Prop :=
  ∀ ⦃u v : ℝ⦄, u ≤ v → (Y.rad p u v).Iso

structure TailSep (Y : C.Radial) : Prop where
  valid : Y.Valid
  mono (u : ℝ) : ∃ᶠ v in atTop, ∃ p, (Y.rad p u v).Mono

theorem isoRad_tailSep {p : Nat.Primes} (hp : IsoRad Y p) (hy : Y.Valid) : TailSep Y :=
  ⟨hy, fun u => ((eventually_ge_atTop u).mono fun _ hv => ⟨p, (hp hv).1⟩).frequently⟩

theorem tailSep_ext (hy : TailSep Y) (hf : X.IsHom Y f) (hg : X.IsHom Y g)
    (h : f =ᶠ[atTop] g) : f = g := by
  funext u
  obtain ⟨v, ⟨p, hp⟩, he⟩ := ((hy.mono u).and_eventually h).exists
  have h1 : Arr.comp (Y.rad p u v) (f u) = Arr.comp (f v) (X.rad p u v) := (hf.rad p u v).symm
  have h2 : Arr.comp (Y.rad p u v) (g u) = Arr.comp (g v) (X.rad p u v) := (hg.rad p u v).symm
  exact mono_cancel_left hp ((hf.on u).tgt.trans (hy.valid.rad p u v).src.symm)
    ((hg.on u).tgt.trans (hy.valid.rad p u v).src.symm) (by rw [h1, h2, he])

theorem tailSep_ext_cancel (hy : TailSep Y) (hf : X.IsHom Y f) (hg : X.IsHom Y g)
    {k : ℝ → C.Arr} (hk : Z.IsHom X k)
    (he : ∀ᶠ w in atTop, (k w).Epi)
    (h : ∀ w, Arr.comp (f w) (k w) = Arr.comp (g w) (k w)) : f = g :=
  tailSep_ext hy hf hg (he.mono fun w epi =>
    epi_cancel_right epi ((hf.on w).src.trans (hk.on w).tgt.symm)
      ((hg.on w).src.trans (hk.on w).tgt.symm) (h w))

theorem isoRad_extend {p : Nat.Primes} (hp : IsoRad Y p)
    (hx : X.RadialLaws P) (hy : Y.RadialLaws P)
    (b : ℝ) (f : ℝ → C.Arr) (on : ∀ u, Arr.On (f u) (X.obj u) (Y.obj u))
    (comm : ∀ q, ∀ u ≥ b, ∀ v ≥ b,
      Arr.comp (f v) (X.rad q u v) = Arr.comp (Y.rad q u v) (f u)) :
    ∃ g, X.IsHom Y g ∧ ∀ u ≥ b, g u = f u := by
  have ex : ∀ u : ℝ, ∃ a, Arr.On a (X.obj u) (Y.obj u) ∧
      ∀ v ≥ b, u ≤ v → Arr.comp (Y.rad p u v) a = Arr.comp (f v) (X.rad p u v) := fun u => by
    let m := max u b
    have hum : u ≤ m := le_max_left _ _
    have hm := hp hum
    let a := Arr.comp (Y.rad p u m).inv (Arr.comp (f m) (X.rad p u m))
    refine ⟨a, ⟨by rw [Arr.src_comp, Arr.src_comp, (hx.valid.rad p u m).src],
                by rw [Arr.tgt_comp, Arr.tgt_inv, (hy.valid.rad p u m).src]⟩, ?_⟩
    intro v hb hu
    have hmv : m ≤ v := max_le hu hb
    calc Arr.comp (Y.rad p u v) a
        = Arr.comp (Arr.comp (Y.rad p m v) (Y.rad p u m)) a := by rw [hy.rad_comp p hum hmv]
      _ = Arr.comp (Y.rad p m v) (Arr.comp (Arr.comp (Y.rad p u m) (Y.rad p u m).inv) (Arr.comp (f m) (X.rad p u m))) := rfl
      _ = Arr.comp (Y.rad p m v) (Arr.comp (f m) (X.rad p u m)) := by
            rw [iso_comp_inv hm, Arr.id_comp (by rw [Arr.tgt_comp, (on m).tgt, (hy.valid.rad p u m).tgt])]
      _ = Arr.comp (Arr.comp (Y.rad p m v) (f m)) (X.rad p u m) := rfl
      _ = Arr.comp (Arr.comp (f v) (X.rad p m v)) (X.rad p u m) := by rw [← comm p m (le_max_right _ _) v hb]
      _ = Arr.comp (f v) (X.rad p u v) := by rw [Arr.comp_assoc, hx.rad_comp p hum hmv]
  choose g ong sq using ex
  refine ⟨g, Table.isHom_radial ong ?_, ?_⟩
  · intro q u v
    let s := max (max (b - u) (b - v)) 0
    have hs : 0 ≤ s := le_max_right _ _
    have hu : b ≤ u + s := sub_le_iff_le_add'.mp ((le_max_left _ _).trans (le_max_left _ _))
    have hv : b ≤ v + s := sub_le_iff_le_add'.mp ((le_max_right _ _).trans (le_max_left _ _))
    have hmp := hp (show v ≤ v + s from le_add_of_nonneg_right hs)
    apply mono_cancel_left hmp.1
      (by rw [Arr.tgt_comp, (ong v).tgt, (hy.valid.rad p v (v + s)).src])
      (by rw [Arr.tgt_comp, (hy.valid.rad q u v).tgt, (hy.valid.rad p v (v + s)).src])
    have diff : v - u = (v + s) - (u + s) := by ring
    calc Arr.comp (Y.rad p v (v + s)) (Arr.comp (g v) (X.rad q u v))
        = Arr.comp (Arr.comp (Y.rad p v (v + s)) (g v)) (X.rad q u v) := rfl
      _ = Arr.comp (Arr.comp (f (v + s)) (X.rad p v (v + s))) (X.rad q u v) := by
            rw [sq v _ hv (le_add_of_nonneg_right hs)]
      _ = Arr.comp (f (v + s)) (Arr.comp (X.rad p v (v + s)) (X.rad q u v)) := rfl
      _ = Arr.comp (f (v + s)) (Arr.comp (X.rad q (u + s) (v + s)) (X.rad p u (u + s))) := by
            rw [hx.rad_comm q p diff]
      _ = Arr.comp (Arr.comp (f (v + s)) (X.rad q (u + s) (v + s))) (X.rad p u (u + s)) := rfl
      _ = Arr.comp (Arr.comp (Y.rad q (u + s) (v + s)) (f (u + s))) (X.rad p u (u + s)) := by
            rw [comm q _ hu _ hv]
      _ = Arr.comp (Y.rad q (u + s) (v + s)) (Arr.comp (f (u + s)) (X.rad p u (u + s))) := rfl
      _ = Arr.comp (Y.rad q (u + s) (v + s)) (Arr.comp (Y.rad p u (u + s)) (g u)) := by
            rw [← sq u _ hu (le_add_of_nonneg_right hs)]
      _ = Arr.comp (Arr.comp (Y.rad q (u + s) (v + s)) (Y.rad p u (u + s))) (g u) := rfl
      _ = Arr.comp (Arr.comp (Y.rad p v (v + s)) (Y.rad q u v)) (g u) := by
            rw [← hy.rad_comm q p diff]
      _ = Arr.comp (Y.rad p v (v + s)) (Arr.comp (Y.rad q u v) (g u)) := rfl
  · intro u hu
    apply mono_cancel_left (hp (le_refl u)).1
      (by rw [(ong u).tgt, (hy.valid.rad p u u).src])
      (by rw [(on u).tgt, (hy.valid.rad p u u).src])
    rw [sq u u hu le_rfl, comm p u hu u hu]

theorem isoRad_factor {p : Nat.Primes} (hp : IsoRad Y p)
    (hx : X.RadialLaws P) (hy : Y.RadialLaws P) {k : ℝ → C.Arr}
    (hk : Z.IsHom X k) (hf : Z.IsHom Y f)
    (he : ∀ᶠ w in atTop, (k w).Epi)
    (hker : ∀ᶠ w in atTop, (k w).ker ≤ (f w).ker) :
    ∃ g, X.IsHom Y g ∧ ∀ w, Arr.comp (g w) (k w) = f w := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (he.and hker)
  let m : ℝ → C.Arr := fun w => (f w).outOf (k w)
  have on : ∀ w, Arr.On (m w) (X.obj w) (Y.obj w) := fun w =>
    ⟨by rw [Arr.src_outOf, (hk.on w).tgt], by rw [Arr.tgt_outOf, (hf.on w).tgt]⟩
  have out : ∀ w, b ≤ w → Arr.comp (m w) (k w) = f w := fun w hw =>
    outOf_comp (hb w hw).1 ((hf.on w).src.trans (hk.on w).src.symm) (hb w hw).2
  obtain ⟨g, hg, heq⟩ := isoRad_extend hp hx hy b m on (fun q u hu v hv => by
    apply epi_cancel_right (hb u hu).1
      (by rw [Arr.src_comp, (hx.valid.rad q u v).src, (hk.on u).tgt])
      (by rw [Arr.src_comp, (hk.on u).tgt, (on u).src])
    calc Arr.comp (Arr.comp (m v) (X.rad q u v)) (k u)
        = Arr.comp (m v) (Arr.comp (X.rad q u v) (k u)) := rfl
      _ = Arr.comp (m v) (Arr.comp (k v) (Z.rad q u v)) := by rw [← hk.rad q u v]
      _ = Arr.comp (Arr.comp (m v) (k v)) (Z.rad q u v) := rfl
      _ = Arr.comp (f v) (Z.rad q u v) := by rw [out v hv]
      _ = Arr.comp (Y.rad q u v) (f u) := hf.rad q u v
      _ = Arr.comp (Y.rad q u v) (Arr.comp (m u) (k u)) := by rw [← out u hu]
      _ = Arr.comp (Arr.comp (Y.rad q u v) (m u)) (k u) := rfl)
  refine ⟨g, hg, congrFun (tailSep_ext (isoRad_tailSep hp hy.valid) (isHom_comp_rad hg hk) hf ?_)⟩
  exact (eventually_ge_atTop b).mono fun w hw => show Arr.comp (g w) (k w) = f w by rw [heq w hw, out w hw]

theorem isHom_epi_of_tail (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    {p : Nat.Primes} (hxp : IsoRad X p) (hyp : IsoRad Y p)
    (he : ∀ᶠ w in atTop, (f w).Epi) (w : ℝ) : (f w).Epi := by
  obtain ⟨u, hu, he⟩ := ((eventually_ge_atTop w).and he).exists
  have h1 := epi_comp (iso_inv_iso (hyp hu)).2
    (epi_comp he (hxp hu).2 ((hx.rad p w u).tgt.trans (hf.on u).src.symm))
    (by rw [Arr.tgt_comp, (hf.on u).tgt, Arr.src_inv, (hy.rad p w u).tgt])
  rw [hf.rad, ← Arr.comp_assoc, iso_inv_comp (hyp hu),
      Arr.id_comp ((hf.on w).tgt.trans (hy.rad p w u).src.symm)] at h1
  exact h1

theorem isHom_epi_rad {m : ℝ → C.Arr} (hm : X.IsHom Y m) (hy : Y.Valid)
    {p : Nat.Primes} {u v : ℝ} (he : (m u).Epi) (hs : (Y.rad p u v).Epi) : (m v).Epi := by
  have hc := epi_comp hs he ((hm.on u).tgt.trans (hy.rad p u v).src.symm)
  rw [← hm.rad] at hc
  exact epi_of_epi_comp' hc

end RadialTail

/-! ### RF Joint, Rank, Period, Cross, Cost, Thin, Window, Pay -/

section RFBase
variable {W : Coh} {P : GoodSet} {F : W.C.RF} {ι : Type*} [Finite ι]

def slotsRadial (F : W.C.RF) (A : ι → Box) : W.C.Radial where
  obj w := (F.slots A w).total
  arr e := (F.slots A e.src).diag (F.slots A e.tgt) (fun i => (F.slot (A i)).arr e)

theorem valid_slotsRadial (F : W.C.RF) (A : ι → Box) : (slotsRadial F A).Valid :=
  fun _ => stack_diag_on _ _ _

theorem pr_joint (h : F.Valid) (A : ι → Box) (w : ℝ) (i : ι) :
    Arr.comp ((F.slots A w).pr i) (F.joint A w) = F.eval (A i) w :=
  stack_pr_lift (F.slots A w) (fun _ => h.eval _ _) i

theorem pr_jointRes (h : F.Valid) (B : Box) (A : ι → Box) (w : ℝ) (i : ι) :
    Arr.comp ((F.slots A w).pr i) (F.jointRes B A w) = F.res B (A i) w :=
  stack_pr_lift (F.slots A w) (fun _ => h.res _ _ _) i

theorem epi_arr_eval {D : Sheet} (h : F.Valid) (φ : W.C.Map D) [φ.Total]
    {A : ι → Box} {w : ℝ} (he : (φ.arr (F.joint A w)).Epi) (i : ι) :
    (φ.arr (F.eval (A i) w)).Epi := by
  have hmid : (φ.arr (F.joint A w)).tgt = (φ.arr ((F.slots A w).pr i)).src := by
    rw [φ.tgt_arr, (F.joint_on A w).tgt, φ.src_arr, ((F.slots A w).pr_on i).src]
  have h1 : (Arr.comp (φ.arr ((F.slots A w).pr i)) (φ.arr (F.joint A w))).Epi :=
    epi_comp (stack_epi_pr (stackMapB φ (F.slots A w)) i) he hmid
  rwa [← arr_compT φ ((F.joint_on A w).tgt.trans ((F.slots A w).pr_on i).src.symm),
       pr_joint h A w i] at h1

theorem epi_arr_joint_sub {D : Sheet} (h : F.Valid) (φ : W.C.Map D) [φ.Total]
    {κ : Type*} [Finite κ] {A : ι → Box} {w : ℝ}
    (he : (φ.arr (F.joint A w)).Epi) (j : κ → ι) (inj : Function.Injective j) :
    (φ.arr (F.joint (fun k => A (j k)) w)).Epi := by
  classical
  change (φ.arr ((F.slots A w).lift (F.T w) (fun i => F.eval (A i) w))).Epi at he
  change (φ.arr ((F.slots (fun k => A (j k)) w).lift (F.T w) (fun k => F.eval (A (j k)) w))).Epi
  rw [stack_epi_arr_lift_iff φ (F.slots A w) (fun _ => h.eval _ _)] at he
  rw [stack_epi_arr_lift_iff φ (F.slots (fun k => A (j k)) w) (fun _ => h.eval _ _)]
  intro y hy
  obtain ⟨x, hx, e⟩ := he (Function.extend j y (fun _ => 0)) (fun i => by
    by_cases hi : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [inj.extend_apply]; exact hy k
    · rw [Function.extend_apply' _ _ _ hi]; exact (φ.ob (F.S (A i) w)).full.zero_mem)
  exact ⟨x, hx, fun k => (e (j k)).trans (inj.extend_apply y (fun _ => 0) k)⟩

theorem ker_arr_joint_iff {D : Sheet} (h : F.Valid) (φ : W.C.Map D) [φ.Total]
    (A : ι → Box) (w : ℝ) (U : D.Cut) :
    U ≤ (φ.arr (F.joint A w)).ker ↔
      U ≤ (φ.ob (F.T w)).full ∧ ∀ i, U ≤ (φ.arr (F.eval (A i) w)).ker :=
  stack_ker_arr_lift_iff φ (F.slots A w) (fun _ => h.eval _ _)

theorem slots_isoRad {D : Sheet} (h : F.Valid) (φ : W.C.Map D) [φ.Total]
    (A : ι → Box) (p : Nat.Primes)
    (hp : ∀ i, IsoRad (φ.table (F.slot (A i))) p) :
    IsoRad (φ.table (slotsRadial F A)) p := by
  intro u v huv
  change (φ.arr ((F.slots A u).diag (F.slots A v) (fun i => (F.slot (A i)).rad p u v))).Iso
  rw [map_arr_diagT φ (F.slots A u) (F.slots A v) (fun i => (h.slot (A i)).rad p u v)]
  exact stack_iso_diag (stackMapB φ (F.slots A u)) (stackMapB φ (F.slots A v))
    (fun i => ⟨(φ.src_arr _).trans (congrArg φ.ob ((h.slot (A i)).rad p u v).src),
      (φ.tgt_arr _).trans (congrArg φ.ob ((h.slot (A i)).rad p u v).tgt)⟩)
    (fun i => hp i huv)

theorem joint_hom (h : F.RFLaws P) (A : ι → Box) :
    F.tape.IsHom (slotsRadial F A) (F.joint A) := by
  refine Table.isHom_radial (fun w => F.joint_on A w) fun p u v => ?_
  change Arr.comp (F.joint A v) (F.tape.rad p u v) =
    Arr.comp ((F.slots A u).diag (F.slots A v) (fun i => (F.slot (A i)).rad p u v)) (F.joint A u)
  rw [Table.joint, Table.joint,
      stack_lift_comp (F.slots A v) (h.valid.tape.rad p u v) (fun i => h.valid.eval (A i) v),
      stack_diag_lift (F.slots A u) (F.slots A v)
        (fun i => (h.valid.slot (A i)).rad p u v) (fun i => h.valid.eval (A i) u)]
  exact congrArg _ (funext fun i => (h.eval_hom (A i)).rad p u v)

theorem jointRes_hom (h : F.RFLaws P) (B : Box) (A : ι → Box) :
    (F.slot B).IsHom (slotsRadial F A) (F.jointRes B A) := by
  refine Table.isHom_radial (fun w => F.jointRes_on B A w) fun p u v => ?_
  change Arr.comp (F.jointRes B A v) ((F.slot B).rad p u v) =
    Arr.comp ((F.slots A u).diag (F.slots A v) (fun i => (F.slot (A i)).rad p u v)) (F.jointRes B A u)
  rw [Table.jointRes, Table.jointRes,
      stack_lift_comp (F.slots A v) ((h.valid.slot B).rad p u v) (fun i => h.valid.res B (A i) v),
      stack_diag_lift (F.slots A u) (F.slots A v)
        (fun i => (h.valid.slot (A i)).rad p u v) (fun i => h.valid.res B (A i) u)]
  exact congrArg _ (funext fun i => (h.res_hom B (A i)).rad p u v)

theorem jointRes_eval (h : F.RFLaws P) {B : Box} {A : ι → Box} (ha : ∀ i, A i ≤ B) (w : ℝ) :
    Arr.comp (F.jointRes B A w) (F.eval B w) = F.joint A w := by
  rw [Table.jointRes, Table.joint, stack_lift_comp (F.slots A w) (h.valid.eval B w) (fun i => h.valid.res B (A i) w)]
  exact congrArg _ (funext fun i => h.res_eval (ha i) w)

theorem isTape_mono_arr_rad [W.Strict] {X : W.C.Radial} (h : X.IsTape P) {D : Sheet} (φ : W.C.Map D) [φ.Total]
    {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    (φ.arr (X.rad p u v)).Mono := by
  have hex : ∃ g, Arr.On g (X.obj v) (X.obj u) ∧ Arr.comp g (X.rad p u v) = (X.obj u).id := by
    rcases le_total u 0 with hu' | hu'
    · refine ⟨(X.obj v).zero (X.obj u), ⟨rfl, rfl⟩, Arr.ext (by rw [Arr.src_comp, (h.valid.rad p u v).src, Ob.src_id]) rfl fun x => ?_⟩
      rw [Arr.zero_comp, Ob.zero_apply]
      have hz : X.obj u = 0 := bundle_eq_zero (h.bundle u) (by change W.r (X.obj u) = 0; rw [h.rank, max_eq_right hu', mul_zero])
      have hfull : (X.obj u).full = ⊥ := by rw [hz, Ob.full_zero]
      have hid := (X.obj u).id_mem x
      rw [hfull, mem_cut_bot] at hid
      exact hid.symm
    · obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
      obtain ⟨z, hz, rfl⟩ : ∃ z ≥ 0, v = u + z := ⟨v - u, sub_nonneg.mpr hu, by ring⟩
      let a := X.rad p u (u + z)
      let b := X.rad q z (u + z)
      have ha : Arr.On a (X.obj u) (X.obj (u + z)) := h.valid.rad p u (u + z)
      have hb : Arr.On b (X.obj z) (X.obj (u + z)) := h.valid.rad q z (u + z)
      have hiso : (a.copair b).Iso := h.two hp hq ne.symm hu' hz
      refine ⟨Arr.comp ((X.obj u).fst (X.obj z)) (a.copair b).inv,
        ⟨by rw [Arr.src_comp, Arr.src_inv, tgt_copair a b, ha.tgt], rfl⟩, ?_⟩
      have he : Arr.comp (a.copair b) ((X.obj u).inl (X.obj z)) = a := by
        apply Arr.ext (by rw [Arr.src_comp, Ob.src_inl, ha.src]) (by rw [Arr.tgt_comp, tgt_copair a b, ha.tgt])
        intro x
        rw [Arr.comp_apply, copair_apply (ha.tgt.trans hb.tgt.symm),
            ha.src, hb.src, fst_inl_apply, snd_inl_apply,
            map_zero, add_zero, Arr.apply_id ha.src]
      calc Arr.comp (Arr.comp ((X.obj u).fst (X.obj z)) (a.copair b).inv) a
          = Arr.comp (Arr.comp ((X.obj u).fst (X.obj z)) (a.copair b).inv)
              (Arr.comp (a.copair b) ((X.obj u).inl (X.obj z))) := congrArg _ he.symm
        _ = Arr.comp ((X.obj u).fst (X.obj z))
              (Arr.comp (Arr.comp (a.copair b).inv (a.copair b)) ((X.obj u).inl (X.obj z))) := rfl
        _ = Arr.comp ((X.obj u).fst (X.obj z)) ((X.obj u).inl (X.obj z)) := by
              rw [iso_inv_comp hiso, Arr.id_comp (by rw [Ob.tgt_inl, src_copair, ha.src, hb.src])]
        _ = (X.obj u).id := fst_comp_inl (X.obj u) (X.obj z)
  obtain ⟨g, hg, e⟩ := hex
  apply mono_of_left_inv (g := φ.arr g)
  rw [← arr_compT φ ((h.valid.rad p u v).tgt.trans hg.src.symm), e, arr_idT φ, φ.src_arr, (h.valid.rad p u v).src]

theorem baseRF_bundle_slots [W.Here] (h : F.BaseRF P) (A : ι → Box) (w : ℝ) :
    W.Bundle (F.slots A w).total := by
  cases nonempty_fintype ι
  exact (bundle_stack_iff (F.slots A w)).mpr fun i => h.bundle_S (A i) w

theorem baseRF_rank_slots [W.Here] {κ : Type*} [Fintype κ] (h : F.BaseRF P) (A : κ → Box) (w : ℝ) :
    W.r (F.slots A w).total = F.ρ * ∑ i, (A i).mass := by
  rw [r_stack, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h.rank_S (A i) w

theorem rf_ρ_nonneg (F : W.C.RF) : 0 ≤ F.ρ := r_nonneg W _

theorem weakRF_bound_pos [W.Here] (h : F.WeakRF P) : ∃ K > 0, F.Bound K := by
  obtain ⟨K, hK⟩ := h.bound
  refine ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), fun B w => ?_⟩
  exact (hK B w).trans (mul_le_mul_of_nonneg_left
    (by have := B.allowance_nonneg; nlinarith [le_max_left K 1])
    (mul_nonneg (rf_ρ_nonneg F) B.vol_nonneg))

theorem baseRF_defect_eq_loss [W.Here] (h : F.BaseRF P) {B : Box} {w : ℝ}
    (e : (W.η.arr (F.eval B w)).Epi) : F.defect B w = cohLoss W (F.eval B w) := by
  rw [cohLoss_of_eta_epi W (h.valid.eval B w) e, (h.tape.neutral w).eq, sub_zero, add_comm]
  rfl

theorem baseRF_deg_S_le [W.Here] (h : F.BaseRF P) {B : Box} {w : ℝ} {Y : W.G.Cut}
    (e : (W.η.arr (F.eval B w)).Epi) (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B w) := by
  have hc := cohCutLoss_nonneg W (h.valid.eval B w) (bundle_reg_full (h.tape.bundle w)) hy
  have hxy : (W.η.arr (F.eval B w)).map (W.η.ob (F.T w)).full = (W.η.ob (F.S B w)).full := by
    rw [Arr.map_full (by rw [W.η.src_arr, (h.valid.eval B w).src]), e, W.η.tgt_arr, (h.valid.eval B w).tgt]
  rw [cohCutLoss_eq W (h.valid.eval B w), inf_eq_right.mpr (by rw [← (h.valid.eval B w).src, ← W.η.src_arr]; exact (W.η.arr (F.eval B w)).comap_le_full Y),
      hxy, sup_eq_left.mpr hy.le, deg_full, deg_full, (h.tape.neutral w).eq] at hc
  have hn := (h.tape.neutral w).le (reg_comap hy (h.tape.bundle w) (h.valid.eval B w))
  linarith

end RFBase

/-! ### Left tensor functor helper -/

def tapeLeftMap {C : Sheet} [C.Tensor] (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := X * Y
  arr f := X.id * f
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := mul_add_arr _ p
  arr_comp' _ _ t _ _ _ := id_mul_comp _ t

instance {C : Sheet} [C.Tensor] (X : C.Ob) : (tapeLeftMap X).Total :=
  ⟨fun _ => trivial⟩

private theorem map_valid {C D : Sheet} (φ : C.Map D) [φ.Total] {X : C.Radial} (hx : X.Valid) :
    (φ.table X).Valid :=
  fun e => ⟨(φ.src_arr _).trans (congrArg φ.ob (hx e).src),
            (φ.tgt_arr _).trans (congrArg φ.ob (hx e).tgt)⟩

private theorem map_radialLaws {C D : Sheet} (φ : C.Map D) [φ.Total] {X : C.Radial} {P : GoodSet}
    (hx : X.RadialLaws P) : (φ.table X).RadialLaws P where
  valid := map_valid φ hx.valid
  rad_zero h := by
    change φ.arr (X.rad _ _ _) = ((φ.table X).obj _).zero ((φ.table X).obj _)
    rw [hx.rad_zero h]
    exact arr_zeroT φ _ _
  rad_self {p} hp u := by
    change φ.arr (X.rad p u u) = (φ.ob (X.obj u)).id
    rw [hx.rad_self hp u, arr_idT φ]
  rad_comp p {u v w} hu hv := by
    change Arr.comp (φ.arr (X.rad p v w)) (φ.arr (X.rad p u v)) = φ.arr (X.rad p u w)
    rw [← arr_compT φ ((hx.valid.rad p u v).tgt.trans (hx.valid.rad p v w).src.symm), hx.rad_comp p hu hv]
  rad_comm p q {u v v' w} diff := by
    change Arr.comp (φ.arr (X.rad q v w)) (φ.arr (X.rad p u v)) =
      Arr.comp (φ.arr (X.rad p v' w)) (φ.arr (X.rad q u v'))
    rw [← arr_compT φ ((hx.valid.rad p u v).tgt.trans (hx.valid.rad q v w).src.symm),
        ← arr_compT φ ((hx.valid.rad q u v').tgt.trans (hx.valid.rad p v' w).src.symm),
        hx.rad_comm p q diff]

private theorem map_isHom {C D : Sheet} (φ : C.Map D) [φ.Total] {X Y : C.Radial} {f : ℝ → C.Arr}
    (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid) :
    (φ.table X).IsHom (φ.table Y) (fun w => φ.arr (f w)) :=
  Table.isHom_radial
    (fun w => ⟨(φ.src_arr _).trans (congrArg φ.ob (hf.on w).src),
      (φ.tgt_arr _).trans (congrArg φ.ob (hf.on w).tgt)⟩)
    fun p u v => by
      change Arr.comp (φ.arr (f v)) (φ.arr (X.rad p u v)) =
        Arr.comp (φ.arr (Y.rad p u v)) (φ.arr (f u))
      rw [← arr_compT φ ((hx.rad p u v).tgt.trans (hf.on v).src.symm),
          ← arr_compT φ ((hf.on u).tgt.trans (hy.rad p u v).src.symm), hf.rad p u v]

/-! ### PeriodRF, Cross, SharpRF, WeakRF consequences -/

section PeriodSharpWeak
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {p : Nat.Primes} {d e : ℝ}
  {A B C : Box} {m m' : ℝ → W.C.Arr}

theorem isCross_hom (h : F.IsCross p d B A m) :
    ((tapeLeftMap ((W.place (some p)).tape d)).table (F.slot B)).IsHom
      ((tapeLeftMap ((W.place (some p)).tape d)).table (F.slot A)) m :=
  Table.isHom_radial h.on h.rad

theorem isCross_comp (h : F.IsCross p d B A m) (h' : F.IsCross p d C B m') :
    F.IsCross p d C A (fun w => Arr.comp (m w) (m' w)) where
  on w := (h.on w).comp (h'.on w)
  eval w := by
    rw [Arr.comp_assoc, h'.eval, h.eval]
  rad q u v := (isHom_comp_rad (isCross_hom h) (isCross_hom h')).rad q u v

theorem isCross_red (h : F.IsCross p d B A m) (hv : F.Valid) (he : 0 ≤ e) (le : e ≤ d) :
    F.IsCross p e B A (fun w => (W.place (some p)).redArr e (m w)) where
  on w := by
    have := redArr_on (W.place (some p)) (h.on w) (h := e)
    rwa [red_red_of_le (W.place (some p)) he le, red_red_of_le (W.place (some p)) he le] at this
  eval w := by
    have h1 := redArr_redArr_of_le (W.place (some p)) he le (F.eval B w)
    have h2 := redArr_redArr_of_le (W.place (some p)) he le (F.eval A w)
    have h3 := redArr_comp (W.place (some p)) e (g := m w) (f := (W.place (some p)).redArr d (F.eval B w))
      (by rw [tgt_redArr, (hv.eval B w).tgt, (h.on w).src])
    calc Arr.comp ((W.place (some p)).redArr e (m w)) ((W.place (some p)).redArr e (F.eval B w))
        = Arr.comp ((W.place (some p)).redArr e (m w)) ((W.place (some p)).redArr e ((W.place (some p)).redArr d (F.eval B w))) := by rw [h1]
      _ = (W.place (some p)).redArr e (Arr.comp (m w) ((W.place (some p)).redArr d (F.eval B w))) := h3.symm
      _ = (W.place (some p)).redArr e ((W.place (some p)).redArr d (F.eval A w)) := by rw [h.eval w]
      _ = (W.place (some p)).redArr e (F.eval A w) := h2
  rad q s t := by
    have h1 := redArr_redArr_of_le (W.place (some p)) he le ((F.slot B).rad q s t)
    have h2 := redArr_redArr_of_le (W.place (some p)) he le ((F.slot A).rad q s t)
    have h3 := redArr_comp (W.place (some p)) e (g := m t) (f := (W.place (some p)).redArr d ((F.slot B).rad q s t))
      (by rw [tgt_redArr, ((hv.slot B).rad q s t).tgt, (h.on t).src])
    have h4 := redArr_comp (W.place (some p)) e (g := (W.place (some p)).redArr d ((F.slot A).rad q s t)) (f := m s)
      (by rw [(h.on s).tgt, src_redArr, ((hv.slot A).rad q s t).src])
    calc Arr.comp ((W.place (some p)).redArr e (m t)) ((W.place (some p)).redArr e ((F.slot B).rad q s t))
        = Arr.comp ((W.place (some p)).redArr e (m t)) ((W.place (some p)).redArr e ((W.place (some p)).redArr d ((F.slot B).rad q s t))) := by rw [h1]
      _ = (W.place (some p)).redArr e (Arr.comp (m t) ((W.place (some p)).redArr d ((F.slot B).rad q s t))) := h3.symm
      _ = (W.place (some p)).redArr e (Arr.comp ((W.place (some p)).redArr d ((F.slot A).rad q s t)) (m s)) := by rw [h.rad q s t]
      _ = Arr.comp ((W.place (some p)).redArr e ((W.place (some p)).redArr d ((F.slot A).rad q s t))) ((W.place (some p)).redArr e (m s)) := h4
      _ = Arr.comp ((W.place (some p)).redArr e ((F.slot A).rad q s t)) ((W.place (some p)).redArr e (m s)) := by rw [h2]

theorem rfLaws_isCross_res (h : F.RFLaws P) (p : Nat.Primes) (d : ℝ) (a : A ≤ B) :
    F.IsCross p d B A (fun w => (W.place (some p)).redArr d (F.res B A w)) where
  on w := redArr_on (W.place (some p)) (h.valid.res B A w)
  eval w := by rw [← redArr_comp (W.place (some p)) d ((h.valid.eval B w).tgt.trans (h.valid.res B A w).src.symm), h.res_eval a]
  rad q s t := by
    rw [← redArr_comp (W.place (some p)) d (((h.valid.slot B).rad q s t).tgt.trans (h.valid.res B A t).src.symm),
        (h.res_hom B A).rad q s t,
        redArr_comp (W.place (some p)) d ((h.valid.res B A s).tgt.trans ((h.valid.slot A).rad q s t).src.symm)]

theorem periodRF_isoRad (h : F.PeriodRF P) (hp : p ∈ P) (B : Box)
    {q : Nat.Primes} (hq : q ∈ P) (hne : p ≠ q) {d : ℝ} (hd : 0 ≤ d) :
    IsoRad ((tapeLeftMap ((W.place (some p)).tape d)).table (F.slot B)) q :=
  fun _ _ hu => h.other B hp hq hne hu d hd

theorem periodRF_tailSep (h : F.PeriodRF P) (hp : p ∈ P) (B : Box) {d : ℝ} (hd : 0 ≤ d) :
    TailSep ((tapeLeftMap ((W.place (some p)).tape d)).table (F.slot B)) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  exact isoRad_tailSep (periodRF_isoRad h hp B hq ne.symm hd) (map_valid _ (h.valid.slot B))

theorem periodRF_localEpi_joint (h : F.PeriodRF P) (hp : p ∈ P) {t : ℝ} {ι : Type} [Finite ι]
    {A : ι → Box} (part : Box.Period p t A) {w : ℝ} (hw : t * logPrime p ≤ w) :
    (W.place (some p)).LocalEpi (F.joint A w) := by
  intro d hd
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  let R := tapeLeftMap ((W.place (some p)).tape d)
  have h1 := map_isHom R (joint_hom h.toRFLaws A) h.valid.tape (valid_slotsRadial F A)
  have hrad := slots_isoRad h.valid R A q (fun i => periodRF_isoRad h hp (A i) hq ne.symm hd) hw
  exact isHom_epi_rad h1 (map_valid R (valid_slotsRadial F A)) (h.period hp part d hd).2 hrad.2

theorem periodRF_localEpi_eval (h : F.PeriodRF P) (hp : p ∈ P) {B : Box} {w : ℝ}
    (hw : B.h * logPrime p ≤ w) : (W.place (some p)).LocalEpi (F.eval B w) := by
  obtain ⟨_, _, A, part, ⟨i, rfl⟩⟩ := box_exists_period_mem B p
  intro d hd
  exact epi_arr_eval h.valid (tapeLeftMap ((W.place (some p)).tape d))
    (periodRF_localEpi_joint h hp part hw d hd) i

theorem periodRF_eventually_epi_red_eval (h : F.PeriodRF P) (hp : p ∈ P) (B : Box)
    {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ w in atTop, ((W.place (some p)).redArr d (F.eval B w)).Epi :=
  (eventually_ge_atTop _).mono fun _ hw => periodRF_localEpi_eval h hp hw d hd

theorem periodRF_localEpi_res (h : F.PeriodRF P) (hp : p ∈ P) {B A : Box} (ha : A ≤ B) (w : ℝ) :
    (W.place (some p)).LocalEpi (F.res B A w) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  intro d hd
  let R := tapeLeftMap ((W.place (some p)).tape d)
  have vb := h.valid.slot B
  have va := h.valid.slot A
  refine isHom_epi_of_tail (map_isHom R (h.res_hom B A) vb va) (map_valid R vb) (map_valid R va)
    (periodRF_isoRad h hp B hq ne.symm hd) (periodRF_isoRad h hp A hq ne.symm hd) ?_ w
  refine (periodRF_eventually_epi_red_eval h hp A hd).mono fun u he => ?_
  have heq : Arr.comp (R.arr (F.res B A u)) (R.arr (F.eval B u)) = R.arr (F.eval A u) := by
    rw [← arr_compT R ((h.valid.eval B u).tgt.trans (h.valid.res B A u).src.symm), h.res_eval ha]
  exact epi_of_epi_comp' (show (Arr.comp (R.arr (F.res B A u)) (R.arr (F.eval B u))).Epi by rw [heq]; exact he)

theorem periodRF_isogeny_rad (h : F.PeriodRF P) (hp : p ∈ P) (B : Box) {u v : ℝ} (hu : u ≤ v) :
    Coh.Isogeny W (F.S B u) (F.S B v) ((F.slot B).rad p u v) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  exact localIso_isogeny (h.other B hq hp ne hu) ((h.valid.slot B).rad p u v)
    (h.bundle_S B u) (h.bundle_S B v)

theorem periodRF_iso_period (h : F.BaseRF P) (hp : p ∈ P) {t : ℝ} {ι : Type} [Finite ι]
    {A : ι → Box} (part : Box.Period p t A) :
    (W.η.arr (F.joint A (t * logPrime p))).Iso :=
  localIso_generic (h.period hp part) (F.joint_on A _) (h.bundle_T _) (baseRF_bundle_slots h A _)

theorem periodRF_cross_unique (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (hm : F.IsCross p d B A m) : F.cross p d B A = m := by
  have ex : ∃ m, F.IsCross p d B A m := ⟨m, hm⟩
  unfold Table.cross
  rw [dite_eq_left ex]
  refine tailSep_ext_cancel (periodRF_tailSep h hp A hd) (isCross_hom ex.choose_spec)
    (isCross_hom hm) (map_isHom (tapeLeftMap ((W.place (some p)).tape d)) (h.eval_hom B) h.valid.tape (h.valid.slot B))
    (periodRF_eventually_epi_red_eval h hp B hd)
    (fun w => (ex.choose_spec.eval w).trans (hm.eval w).symm)

theorem periodRF_cross_self (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d) (B : Box) (w : ℝ) :
    F.cross p d B B w = ((W.place (some p)).red d (F.S B w)).id := by
  have h1 := congrFun (periodRF_cross_unique h hp hd (rfLaws_isCross_res h.toRFLaws p d (le_refl B))) w
  rw [h1, h.res_self B w, redArr_id]

theorem weakRF_isCross (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d) (x : Box.Cross p d B A) :
    F.IsCross p d B A (F.cross p d B A) := by
  have ex : ∃ m, F.IsCross p d B A m := by
    rcases x.factor with le | ⟨C, le, a⟩
    · exact ⟨_, rfLaws_isCross_res h.toRFLaws p d le⟩
    · obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
      let R := tapeLeftMap ((W.place (some p)).tape d)
      obtain ⟨m, hm, ev⟩ := isoRad_factor (periodRF_isoRad h.toPeriodRF hp A hq ne.symm hd)
        (map_radialLaws R (h.slot_laws C)) (map_radialLaws R (h.slot_laws A))
        (map_isHom R (h.eval_hom C) h.valid.tape (h.valid.slot C))
        (map_isHom R (h.eval_hom A) h.valid.tape (h.valid.slot A))
        (periodRF_eventually_epi_red_eval h.toPeriodRF hp C hd)
        (h.crossing hp hd a)
      exact ⟨_, isCross_comp ⟨hm.on, ev, hm.rad⟩ (rfLaws_isCross_res h.toRFLaws p d le)⟩
  exact periodRF_cross_unique h.toPeriodRF hp hd ex.choose_spec ▸ ex.choose_spec

theorem weakRF_epi_cross (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (x : Box.Cross p d B A) (w : ℝ) : (F.cross p d B A w).Epi := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  have hx := weakRF_isCross h hp hd x
  let R := tapeLeftMap ((W.place (some p)).tape d)
  refine isHom_epi_of_tail (isCross_hom hx) (map_valid R (h.valid.slot B)) (map_valid R (h.valid.slot A))
    (periodRF_isoRad h.toPeriodRF hp B hq ne.symm hd)
    (periodRF_isoRad h.toPeriodRF hp A hq ne.symm hd) ?_ w
  exact (periodRF_eventually_epi_red_eval h.toPeriodRF hp A hd).mono fun u he =>
    epi_of_epi_comp' ((hx.eval u).symm ▸ he)

end PeriodSharpWeak

/-! ### PeriodRF shortfall bounds -/

section ShortfallBounds
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {p : Nat.Primes} {d u v : ℝ}

def LowerDepth (F : W.C.RF) (p : Nat.Primes) : Prop :=
  ∀ (B : Box) (u v : ℝ), u ≤ v →
    ((F.slot B).rad p u v).im ≤ (W.place (some p)).power (B.lowDepth p (v - u)) (F.S B v)

theorem lowerDepth_red_zero (l : LowerDepth F p) (h : F.Valid) {B : Box}
    (hu : u ≤ v) (hd : 0 ≤ d) (le : d ≤ B.lowDepth p (v - u)) :
    (W.place (some p)).redArr d ((F.slot B).rad p u v) =
      ((W.place (some p)).red d (F.S B u)).zero ((W.place (some p)).red d (F.S B v)) :=
  (redArr_zero_iff (W.place (some p)) d ((h.slot B).rad p u v)).mpr
    ((l B u v hu).trans (power_anti (W.place (some p)) hd le _))

theorem periodRF_sf_slide (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {x y : ℝ} (ux : u ≤ x) (eq : v - u = y - x) (A : Box) :
    placeShortfall (W.place (some p)) d ((F.slot A).rad p u v) =
      placeShortfall (W.place (some p)) d ((F.slot A).rad p x y) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  have vy : v ≤ y := by linarith
  exact (placeShortfall_eq_of_square ((h.valid.slot A).rad p u v) ((h.valid.slot A).rad p x y)
    ((h.valid.slot A).rad q u x) ((h.valid.slot A).rad q v y)
    ((h.slot_laws A).rad_comm p q eq)
    (h.other A hp hq ne.symm ux d hd).2 (h.other A hp hq ne.symm vy d hd)).symm

theorem periodRF_sf_tape (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    placeShortfall (W.place (some p)) d (F.tape.rad p u v) = F.ρ * (v - u) * d := by
  have hm := isTape_mono_arr_rad h.tape (tapeLeftMap ((W.place (some p)).tape d)) hp hv
  have hs : ((W.place (some p)).redArr d (F.tape.rad p u v)).src = (W.place (some p)).red d (F.T u) := by
    rw [src_redArr, (h.valid.tape.rad p u v).src]
  rw [placeShortfall_eq (W.place (some p)) (h.valid.tape.rad p u v).tgt,
      d_im W hs hm,
      d_red (W.place (some p)) hd (h.bundle_T u), d_red (W.place (some p)) hd (h.bundle_T v),
      W.place_weight, h.rank_T, h.rank_T, max_eq_left hu, max_eq_left (hu.trans hv)]
  ring

theorem periodRF_shortfall_thin (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (hv : u ≤ v) (l : LowerDepth F p) (B : Box) {s : ℝ} (step : v - u = s * logPrime p) :
    placeShortfall (W.place (some p)) d ((F.slot B).rad p u v) ≤ F.ρ * B.ell * s * d := by
  rcases le_total B.h s with hs | hs
  · refine (placeShortfall_bound (W.place (some p)) hd ((h.valid.slot B).rad p u v).tgt
      (h.bundle_S B v)).trans ?_
    rw [W.place_weight, h.rank_S, Box.mass]
    have hρ := rf_ρ_nonneg F
    have hell := B.ell_pos.le
    calc 1 * d * (F.ρ * (B.h * B.ell)) = F.ρ * B.ell * B.h * d := by ring
      _ ≤ F.ρ * B.ell * s * d := by gcongr
  · have hlim : Tendsto (fun t => (F.ρ * B.ell * t + F.ρ * logPrime p * (s - t)) * d)
        (𝓝[<] s) (𝓝 (F.ρ * B.ell * s * d)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have c : Continuous (fun t => (F.ρ * B.ell * t + F.ρ * logPrime p * (s - t)) * d) := by fun_prop
      simpa using c.tendsto s
    refine ge_of_tendsto hlim ?_
    obtain ⟨ι, _, A, part, ⟨i, rfl⟩, start⟩ := box_exists_period_start B p
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hgap : 0 < v - u - t * logPrime p := by
      rw [step, ← sub_mul]
      exact mul_pos (sub_pos.mpr ht) (SeedC04.logPrime_pos p)
    refine placeShortfall_le_of_small ((h.valid.slot (A i)).rad p u v) (h.bundle_S (A i) v)
      (mul_pos hgap (A i).band.nuLo_pos) (fun e he le => ?_) hd
    -- Sum bound via joint morphism
    obtain ⟨x, ux, hx, gx⟩ : ∃ x, u ≤ x ∧ 0 ≤ x ∧ (A i).h * logPrime p ≤ x :=
      ⟨max u (max 0 ((A i).h * logPrime p)), le_max_left _ _,
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    let y := v - u + x
    have eq : v - u = y - x := (add_sub_cancel_right _ _).symm
    have xy : x ≤ y := by linarith
    have jt := joint_hom h.toRFLaws A
    have hsum := placeShortfall_le (v := W.place (some p)) he
      (h.valid.tape.rad p x y) ((valid_slotsRadial F A).rad p x y)
      (jt.on x) (jt.on y) (jt.rad p x y)
      (periodRF_localEpi_joint h hp part (gx.trans xy) e he)
    rw [periodRF_sf_tape h hp he hx xy] at hsum
    have hdiag := placeShortfall_diag (v := W.place (some p)) (F.slots A x) (F.slots A y)
      (fun j => (h.valid.slot (A j)).rad p x y) e
    have hsum' : ∑ j, placeShortfall (W.place (some p)) e ((F.slot (A j)).rad p u v) ≤
        F.ρ * (v - u) * e := by
      calc ∑ j, placeShortfall (W.place (some p)) e ((F.slot (A j)).rad p u v)
          = ∑ j, placeShortfall (W.place (some p)) e ((F.slot (A j)).rad p x y) :=
            Finset.sum_congr rfl fun j _ => periodRF_sf_slide h hp he ux eq (A j)
        _ = placeShortfall (W.place (some p)) e ((F.slots A x).diag (F.slots A y) (fun j => (F.slot (A j)).rad p x y)) :=
            hdiag.symm
        _ ≤ F.ρ * (y - x) * e := hsum
        _ = F.ρ * (v - u) * e := by rw [eq]
    -- Lower bound per term
    have hlow : ∀ j, F.ρ * (A j).ell * t * e ≤
        placeShortfall (W.place (some p)) e ((F.slot (A j)).rad p u v) := fun j => by
      rcases le_total t 0 with t0 | t0
      · rw [placeShortfall_eq (W.place (some p)) ((h.valid.slot (A j)).rad p u v).tgt]
        refine le_trans (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (rf_ρ_nonneg F) (A j).ell_pos.le) t0) he) ?_
        rw [sub_nonneg]
        change W.charge _ ≤ W.charge _
        exact charge_strict_mono_le (tor_strict (tor_red (W.place (some p)) he _)) le_rfl
          (by rw [← ((h.valid.slot (A j)).rad p u v).tgt, ← tgt_redArr]; exact ((W.place (some p)).redArr e _).im_le_full)
      · let Aj := (A j).band.box t
        have th : Aj.h = t := max_eq_left t0
        have hle : Aj ≤ A j := ⟨le_rfl, th.le.trans ((show t < s from ht).le.trans (hs.trans (part.thick j).ge))⟩
        have hdep : e ≤ Aj.lowDepth p (v - u) := by
          rw [Box.lowDepth, th]
          exact (le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (start j)) hgap.le)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hge := placeShortfall_le (v := W.place (some p)) he
          ((h.valid.slot (A j)).rad p u v) ((h.valid.slot Aj).rad p u v)
          (h.valid.res (A j) Aj u) (h.valid.res (A j) Aj v) ((h.res_hom (A j) Aj).rad p u v)
          (periodRF_localEpi_res h hp hle v e he)
        rw [placeShortfall_eq (W.place (some p)) ((h.valid.slot Aj).rad p u v).tgt,
            lowerDepth_red_zero l h.valid hv he hdep, Ob.im_zero, W.charge.zero, sub_zero,
            d_red (W.place (some p)) he (h.bundle_S Aj v), W.place_weight, h.rank_S,
            Box.mass, th, band_box_eq] at hge
        linarith
    have hterm := Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hlow j)) (Finset.mem_univ i)
    obtain ⟨x0, hx0⟩ := part.exists_part
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        part_sum_ell hx0 (by linarith [SeedC04.logPrime_pos p])] at hterm
    rw [step] at hsum'
    linarith

end ShortfallBounds

/-! ### Flows, stable cuts, and exact slot speed -/

section FlowsAndSpeed
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {Q : Set Nat.Primes}

structure IsFlow (X : W.C.Radial) (Q : Set Nat.Primes) : Prop where
  valid : X.Valid
  two : Q.Nontrivial
  rad_self {p : Nat.Primes} (hp : p ∈ Q) (u : ℝ) : X.rad p u u = (X.obj u).id
  rad_comp {p : Nat.Primes} (hp : p ∈ Q) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    Arr.comp (X.rad p v w) (X.rad p u v) = X.rad p u w
  rad_comm {p q : Nat.Primes} (hp : p ∈ Q) (hq : q ∈ Q)
      {u v v' w : ℝ} (hu : u ≤ v) (hu' : u ≤ v') (h : v - u = w - v') :
    Arr.comp (X.rad q v w) (X.rad p u v) = Arr.comp (X.rad p v' w) (X.rad q u v')
  isSharp {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.place (some p)).IsSharp (X.obj u) (X.obj v) (X.rad p u v)

structure FlowsIn (X : W.C.Radial) (Q : Set Nat.Primes) (B : Box) : Prop extends IsFlow X Q where
  sharp {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.place (some p)).Sharp (X.obj u) (X.obj v) (X.rad p u v)
      (B.lowDepth p (v - u)) (B.highDepth p (v - u))

structure Stable (X : W.C.Radial) (Q : Set Nat.Primes) (x : ℝ → W.G.Cut) : Prop where
  reg (w : ℝ) : W.Reg (X.obj w) (x w)
  map_eq {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (hu : u ≤ v) :
    (W.η.arr (X.rad p u v)).map (x u) = x v

def radSpeed (X : W.C.Radial) : ℝ := W.d (X.obj 1) - W.d (X.obj 0)
def radRate (X : W.C.Radial) (x : ℝ → W.G.Cut) : ℝ :=
  W.deg (X.obj 1) (x 1) - W.deg (X.obj 0) (x 0)

def radPre (X : W.C.Radial) (x : ℝ → W.G.Cut) : W.C.Radial where
  obj w := cohPre W (X.obj w) (x w)
  arr e := cohPreMap W (X.arr e) (x e.src) (x e.tgt)

theorem isFlow_isogeny {X : W.C.Radial} (h : IsFlow X Q) {p : Nat.Primes} (hp : p ∈ Q)
    {u v : ℝ} (hu : u ≤ v) : Coh.Isogeny W (X.obj u) (X.obj v) (X.rad p u v) :=
  let ⟨_, _, hs⟩ := h.isSharp hp hu; hs.toIsogeny

theorem isFlow_bundle {X : W.C.Radial} (h : IsFlow X Q) (w : ℝ) : W.Bundle (X.obj w) :=
  let ⟨_, hp⟩ := h.two.nonempty; (isFlow_isogeny h hp (le_refl w)).source

theorem isFlow_hasRate {X : W.C.Radial} (h : IsFlow X Q) :
    HasRate (fun u => W.d (X.obj u)) (radSpeed X) := by
  have hmon : Monotone fun u => W.d (X.obj u) := by
    obtain ⟨p, hp⟩ := h.two.nonempty
    exact fun _ _ le => isogeny_d_le (isFlow_isogeny h hp le)
  refine HasRate.of_incr hmon fun d hd a b => ?_
  have incr : ∀ {u v : ℝ}, u ≤ v →
      W.d (X.obj (u + d)) - W.d (X.obj u) = W.d (X.obj (v + d)) - W.d (X.obj v) := by
    intro u v le
    obtain ⟨p, hp, q, hq, ne⟩ := h.two
    have su := le_add_of_nonneg_right (a := u) hd
    have sv := le_add_of_nonneg_right (a := v) hd
    exact isSharp_d_square (h.isSharp hp su) (h.isSharp hp sv)
      (h.valid.rad q u v) (h.valid.rad q (u + d) (v + d))
      (let ⟨_, _, s⟩ := h.isSharp hq le; sharp_localIso s (W.coprime (by simpa)))
      (let ⟨_, _, s⟩ := h.isSharp hq (by linarith); sharp_localIso s (W.coprime (by simpa)))
      (h.rad_comm hp hq su le (by ring))
  rcases le_total a b with le | le
  · exact incr le
  · exact (incr le).symm

theorem isFlow_pre {X : W.C.Radial} {x : ℝ → W.G.Cut} (h : IsFlow X Q) (s : Stable X Q x) :
    IsFlow (radPre X x) Q where
  valid := fun e => preMap_on (h.valid e) (x e.src) (x e.tgt)
  two := h.two
  rad_self {p} hp u := by
    change cohPreMap W (X.rad p u u) (x u) (x u) = (cohPre W (X.obj u) (x u)).id
    rw [h.rad_self hp u, preMap_id (s.reg u)]
  rad_comp {p} hp {u v w} hu hv := by
    change Arr.comp (cohPreMap W (X.rad p v w) _ _) (cohPreMap W (X.rad p u v) _ _) =
      cohPreMap W (X.rad p u w) _ _
    rw [← preMap_comp (h.valid.rad p u v) (h.valid.rad p v w) (s.reg u) (s.reg v) (s.reg w)
      (s.map_eq hp hu).le (s.map_eq hp hv).le, h.rad_comp hp hu hv]
  rad_comm {p q} hp hq {u v v' w} hu hu' diff := by
    change Arr.comp (cohPreMap W (X.rad q v w) _ _) (cohPreMap W (X.rad p u v) _ _) =
      Arr.comp (cohPreMap W (X.rad p v' w) _ _) (cohPreMap W (X.rad q u v') _ _)
    rw [← preMap_comp (h.valid.rad p u v) (h.valid.rad q v w) (s.reg u) (s.reg v) (s.reg w)
        (s.map_eq hp hu).le (s.map_eq hq (by linarith)).le,
        ← preMap_comp (h.valid.rad q u v') (h.valid.rad p v' w) (s.reg u) (s.reg v') (s.reg w)
        (s.map_eq hq hu').le (s.map_eq hp (by linarith)).le,
        h.rad_comm hp hq hu hu' diff]
  isSharp {p} hp {u v} hu := by
    obtain ⟨_, _, hs⟩ := h.isSharp hp hu
    exact (sharp_preMap hs (s.reg u) (s.map_eq hp hu)).isSharp

theorem flowsIn_pre {X : W.C.Radial} {x : ℝ → W.G.Cut} {B : Box}
    (h : FlowsIn X Q B) (s : Stable X Q x) : FlowsIn (radPre X x) Q B where
  toIsFlow := isFlow_pre h.toIsFlow s
  sharp hp u v hu := sharp_preMap (h.sharp hp hu) (s.reg u) (s.map_eq hp hu)

theorem isFlow_hasRate_deg {X : W.C.Radial} {x : ℝ → W.G.Cut}
    (h : IsFlow X Q) (s : Stable X Q x) :
    HasRate (fun w => W.deg (X.obj w) (x w)) (radRate X x) := by
  have he : radSpeed (radPre X x) = radRate X x := by
    simp only [radSpeed, radRate, radPre, reg_d_pre (s.reg _)]
  rw [← he]
  exact (isFlow_hasRate (isFlow_pre h s)).cong fun w => reg_d_pre (s.reg w)

theorem isFlow_len_eq {X : W.C.Radial} {x : ℝ → W.G.Cut}
    (h : IsFlow X Q) (s : Stable X Q x) (u v : ℝ) : len (x u) = len (x v) := by
  obtain ⟨p, hp⟩ := h.two.nonempty
  have eqr : ∀ {a b : ℝ}, a ≤ b → len (x a) = len (x b) := fun {a b} le => by
    rw [← reg_r_pre (s.reg a), ← reg_r_pre (s.reg b)]
    exact isogeny_r_eq (isFlow_isogeny (isFlow_pre h s) hp le)
  rcases le_total u v with le | le
  · exact eqr le
  · exact (eqr le).symm

theorem flowsIn_rate_mem {X : W.C.Radial} {x : ℝ → W.G.Cut} {B : Box}
    (h : FlowsIn X Q B) (s : Stable X Q x) (u : ℝ) :
    radRate X x ∈ Set.Icc (B.nuLo * len (x u)) (B.nuHi * len (x u)) := by
  have le_of_lin : ∀ {a b c : ℝ}, (∀ t : ℝ, 0 ≤ t → (a - b) * t ≤ c) → a ≤ b := fun {a b c} hf => by
    by_contra! hn
    obtain ⟨n, hn⟩ := Archimedean.arch (c + 1) (sub_pos.mpr hn)
    rw [nsmul_eq_mul, mul_comm] at hn
    linarith [hn, hf n (Nat.cast_nonneg n)]
  have hpre := flowsIn_pre h s
  obtain ⟨p, hp⟩ := hpre.two.nonempty
  have hbd : ∀ t : ℝ, 0 ≤ t → radRate X x * t ∈
      Set.Icc (B.lowDepth p t * len (x u)) (B.highDepth p t * len (x u)) := fun t ht => by
    have := sharp_d_mem (hpre.sharp hp (le_add_of_nonneg_right (a := u) ht))
    rw [W.place_weight, one_mul, one_mul, show (radPre X x).obj u = cohPre W (X.obj u) (x u) from rfl,
        reg_r_pre (s.reg u)] at this
    have hr := isFlow_hasRate_deg h.toIsFlow s u (u + t)
    rw [add_sub_cancel_left] at hr this
    rw [show (radPre X x).obj (u + t) = cohPre W (X.obj (u + t)) (x (u + t)) from rfl,
        reg_d_pre (s.reg (u + t)), reg_d_pre (s.reg u)] at this
    rwa [hr] at this
  have hl := Cut.len_nonneg (x u)
  constructor
  · refine le_of_lin (c := B.h * logPrime p * B.nuLo * len (x u)) fun t ht => ?_
    have h' : (t - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p t :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) B.nuLo_pos.le
    linarith [(hbd t ht).1, mul_le_mul_of_nonneg_right h' hl]
  · refine le_of_lin (c := B.h * logPrime p * B.nuHi * len (x u)) fun t ht => ?_
    have := (hbd t ht).2
    rw [Box.highDepth] at this
    linarith

theorem sharpRF_flowsIn (h : F.SharpRF P) (B : Box) : FlowsIn (F.slot B) P B where
  valid := h.valid.slot B
  two := P.exists_pair
  rad_self {p} hp u := (h.slot_laws B).rad_self hp u
  rad_comp {p} _ {u v w} hu hv := (h.slot_laws B).rad_comp p hu hv
  rad_comm {p q} _ _ {u v v' w} _ _ diff := (h.slot_laws B).rad_comm p q diff
  isSharp hp _ _ hu := (h.sharp B hp hu).isSharp
  sharp hp _ _ hu := h.sharp B hp hu

private theorem periodRF_localEpi_jointRes (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {ι : Type} [Finite ι] {B : Box} {A : ι → Box} (part : B.Split A) (w : ℝ) :
    (W.place (some p)).LocalEpi (F.jointRes B A w) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  obtain ⟨κ, _, X, hX, i0, hi0⟩ := box_exists_period_mem B p
  obtain ⟨x0, hx0⟩ := hX.exists_part
  let Y : κ → Box := X
  let Z : ι ⊕ {j : κ // j ≠ i0} → Box := Sum.elim A (fun j => Y j.val)
  have hY : Box.Period p B.h Z := by
    refine ⟨⟨x0, ?_⟩, fun k => ?_⟩
    · exact {
        disj := fun k1 k2 hne => by
          cases k1 with
          | inl i1 =>
            cases k2 with
            | inl i2 => exact part.part.disj (fun he => hne (congrArg Sum.inl he))
            | inr j2 =>
              have hd := hx0.disj j2.property.symm
              dsimp only at hd
              rw [hi0] at hd
              exact band_disj_mono_left hd (band_oc_subset_oc.mp (part_subset part.part i1))
          | inr j1 =>
            cases k2 with
            | inl i2 =>
              have hd := hx0.disj j1.property
              dsimp only at hd
              rw [hi0] at hd
              exact band_disj_mono_right hd (band_oc_subset_oc.mp (part_subset part.part i2))
            | inr j2 =>
              exact hx0.disj (fun he => hne (congrArg Sum.inr (Subtype.ext he)))
        union_oc := by
          ext t
          constructor
          · rintro ⟨_, ⟨k, rfl⟩, ht⟩
            cases k with
            | inl i =>
              exact hx0.union_oc ▸ Set.mem_iUnion.mpr ⟨i0, hi0.symm ▸ (part_subset part.part i ht)⟩
            | inr j => exact hx0.union_oc ▸ Set.mem_iUnion.mpr ⟨j.val, ht⟩
          · intro ht
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hx0.union_oc.symm ▸ ht)
            by_cases hji : j = i0
            · subst j; rw [hi0] at hj
              obtain ⟨i, hi⟩ := part_cover part.part hj
              exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
            · exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨j, hji⟩, hj⟩
      }
    · cases k with
      | inl i => exact part.thick i
      | inr j => exact hX.thick j.val
  have hle : ∀ i, A i ≤ B := fun i =>
    ⟨band_oc_subset_oc.mp (part_subset part.part i), (part.thick i).le⟩
  intro d hd
  let Rm := tapeLeftMap ((W.place (some p)).tape d)
  have vb := h.valid.slot B
  have va := valid_slotsRadial F A
  refine isHom_epi_of_tail (map_isHom Rm (jointRes_hom h.toRFLaws B A) vb va) (map_valid Rm vb) (map_valid Rm va)
    (periodRF_isoRad h hp B hq ne.symm hd)
    (slots_isoRad h.valid Rm A q (fun i => periodRF_isoRad h hp (A i) hq ne.symm hd)) ?_ w
  refine (eventually_ge_atTop (B.h * logPrime p)).mono fun u hu => ?_
  have heq : Arr.comp (Rm.arr (F.jointRes B A u)) (Rm.arr (F.eval B u)) = Rm.arr (F.joint A u) := by
    rw [← arr_compT Rm ((h.valid.eval B u).tgt.trans (F.jointRes_on B A u).src.symm),
        jointRes_eval h.toRFLaws hle u]
  exact epi_of_epi_comp' (show (Arr.comp (Rm.arr (F.jointRes B A u)) (Rm.arr (F.eval B u))).Epi by
    rw [heq]
    exact epi_arr_joint_sub h.valid Rm (periodRF_localEpi_joint h hp hY hu d hd) Sum.inl Sum.inl_injective)

private def stackBoxB {C : Sheet} {ι : Type*} [Fintype ι] (s : C.Stack ι) (U : ι → C.Cut) : C.Cut :=
  if h : (Finset.univ : Finset ι).Nonempty then
    s.total.full ⊓ Finset.univ.inf' h (fun i => (s.pr i).comap (U i))
  else
    s.total.full

private theorem stack_le_box_iff' {C : Sheet} [C.Ab] {ι : Type*} [Fintype ι] (s : C.Stack ι)
    {W : C.Cut} (hw : W ≤ s.total.full) {U : ι → C.Cut} :
    W ≤ stackBoxB s U ↔ ∀ i, (s.pr i).map W ≤ U i := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · simp only [stackBoxB, dite_eq_left h, le_inf_iff, hw, true_and, Finset.le_inf'_iff,
      Finset.mem_univ, forall_true_left]
    exact forall_congr' fun i => (arr_map_le_iff_le_comap (s.pr i) ((s.pr_on i).src.symm ▸ hw)).symm
  · simp only [stackBoxB, dite_eq_right h, hw, true_iff]
    intro i; exact (h ⟨i, Finset.mem_univ i⟩).elim

private theorem stack_box_eq_sup' {C : Sheet} [C.Ab] {ι : Type*} [Fintype ι] (s : C.Stack ι)
    {U : ι → C.Cut} (h : ∀ i, U i ≤ (s.part i).full) :
    stackBoxB s U = Finset.univ.sup (fun i => (s.inc i).map (U i)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hxt : x ∈ s.total.full := by unfold stackBoxB at hx; split_ifs at hx; exact hx.1; exact hx
    have hpr : ∀ i, s.pr i x ∈ U i := fun i => by
      have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [stackBoxB, dite_eq_left hne] at hx
      have hci : x ∈ (s.pr i).comap (U i) :=
        Finset.inf'_le (f := fun j => (s.pr j).comap (U j)) (Finset.mem_univ i) hx.2
      exact (Arr.mem_comap.mp hci).2
    rw [← stack_sum_inc_pr s hxt]
    exact (Finset.univ.sup (fun i => (s.inc i).map (U i))).sum_mem fun i _ =>
      Finset.le_sup (f := fun j => (s.inc j).map (U j)) (Finset.mem_univ i)
        (Arr.mem_map_of_mem (s.inc i) (hpr i))
  · refine Finset.sup_le fun i _ => (stack_le_box_iff' s ((s.inc_on i).tgt ▸ (s.inc i).map_le_full _)).mpr fun j => ?_
    rw [← Arr.map_comp]
    by_cases hji : j = i
    · subst j; rw [s.pr_inc i, Ob.map_id, inf_eq_left.mpr (h i)]
    · rw [s.pr_inc_ne hji]
      exact fun y hy => by
        obtain ⟨u, _, rfl⟩ := Arr.mem_map.mp hy
        rw [Ob.zero_apply]; exact (U j).zero_mem

private theorem stack_len_box' {C : Sheet} [C.Ab] [C.Length] {ι : Type*} [Fintype ι] (s : C.Stack ι)
    {U : ι → C.Cut} (h : ∀ i, U i ≤ (s.part i).full) :
    len (stackBoxB s U) = ∑ i, len (U i) := by
  rw [stack_box_eq_sup' s h]
  classical
  have hsum : ∀ t : Finset ι, len (t.sup (fun i => (s.inc i).map (U i))) = ∑ i ∈ t, len (U i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Cut.len_bot]
    | @insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hdisj : (s.inc a).map (U a) ⊓ t.sup (fun i => (s.inc i).map (U i)) = ⊥ := by
        refine le_bot_iff.mp fun x ⟨h1, h2⟩ => ?_
        have hpa0 : s.pr a x = 0 := by
          have hle : t.sup (fun i => (s.inc i).map (U i)) ≤ (s.pr a).ker :=
            Finset.sup_le fun j hj => by
              intro y hy
              obtain ⟨u, _, rfl⟩ := Arr.mem_map.mp hy
              refine Arr.mem_ker.mpr ⟨(s.pr_on a).src.symm ▸ (s.inc_on j).tgt ▸ (s.inc j).apply_mem u, ?_⟩
              have := congrArg (fun k : C.Arr => k u) (s.pr_inc_ne (fun he : a = j => ha (he.symm ▸ hj)))
              rwa [Arr.comp_apply, Ob.zero_apply] at this
          exact (Arr.mem_ker.mp (hle h2)).2
        obtain ⟨u, hu, rfl⟩ := Arr.mem_map.mp h1
        have := congrArg (fun k : C.Arr => k u) (s.pr_inc a)
        rw [Arr.comp_apply, Ob.id_apply (h a hu)] at this
        have hu0 : u = 0 := this.symm.trans hpa0
        rw [hu0, map_zero]; exact mem_cut_bot.mpr rfl
      have hm : (s.inc a).Mono := mono_of_left_inv (g := s.pr a) (by rw [s.pr_inc a, (s.inc_on a).src])
      have hl : len ((s.inc a).map (U a)) = len (U a) := by
        rw [Arr.len_map ((s.inc_on a).src.symm ▸ h a), gap, hm, inf_bot_eq, Cut.len_bot, sub_zero]
      have lv := len_val ((s.inc a).map (U a)) (t.sup (fun i => (s.inc i).map (U i)))
      rw [hdisj, Cut.len_bot, zero_add, hl, ih] at lv
      exact lv
  exact hsum Finset.univ

theorem sharpRF_speed_slot (h : F.SharpRF P) (B : Box) :
    radSpeed (F.slot B) = F.ρ * B.vol := by
  let f := sharpRF_flowsIn h B
  let sfull : Stable (F.slot B) P (fun w => (W.η.ob (F.S B w)).full) := {
    reg := fun w => bundle_reg_full (h.bundle_S B w)
    map_eq := fun hp u v le => by
      rw [Arr.map_full (by rw [W.η.src_arr, ((h.valid.slot B).rad _ u v).src]),
          (isFlow_isogeny f.toIsFlow hp le).generic.2, W.η.tgt_arr, ((h.valid.slot B).rad _ u v).tgt]
  }
  have hrate_full : radRate (F.slot B) (fun w => (W.η.ob (F.S B w)).full) = radSpeed (F.slot B) := by
    simp only [radRate, radSpeed, deg_full]
  rw [← hrate_full, Box.vol, ← mul_assoc]
  let c := F.ρ * B.h
  have hc : 0 ≤ c := mul_nonneg (rf_ρ_nonneg F) B.h_nonneg
  have hsand : ∀ {ι : Type} [Fintype ι] (g : ι → Band) (part : B.band.Subdivision g),
      radSpeed (F.slot B) ∈
        Set.Icc (c * ∑ i, (g i).nuLo * (g i).ell) (c * ∑ i, (g i).nuHi * (g i).ell) := by
    intro ι _ g part
    let A : ι → Box := fun i => B.withBand (g i)
    have sp : B.Split A := ⟨part, fun _ => rfl⟩
    have st : ∀ i, Stable (F.slot (A i)) P (fun w => (W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full) := fun i => {
      reg := fun w => reg_map (bundle_reg_full (h.bundle_S B w)) (h.bundle_S (A i) w) (h.valid.res B (A i) w)
      map_eq := fun hp u v le => by
        calc (W.η.arr ((F.slot (A i)).rad _ u v)).map ((W.η.arr (F.res B (A i) u)).map (W.η.ob (F.S B u)).full)
            = (W.η.arr (Arr.comp ((F.slot (A i)).rad _ u v) (F.res B (A i) u))).map (W.η.ob (F.S B u)).full := by
                rw [← Arr.map_comp, ← arr_compT W.η ((h.valid.res B (A i) u).tgt.trans ((h.valid.slot (A i)).rad _ u v).src.symm)]
          _ = (W.η.arr (Arr.comp (F.res B (A i) v) ((F.slot B).rad _ u v))).map (W.η.ob (F.S B u)).full := by
                rw [(h.res_hom B (A i)).rad]
          _ = (W.η.arr (F.res B (A i) v)).map ((W.η.arr ((F.slot B).rad _ u v)).map (W.η.ob (F.S B u)).full) := by
                rw [arr_compT W.η (((h.valid.slot B).rad _ u v).tgt.trans (h.valid.res B (A i) v).src.symm), Arr.map_comp]
          _ = (W.η.arr (F.res B (A i) v)).map (W.η.ob (F.S B v)).full := by rw [sfull.map_eq hp le]
    }
    -- Rate split
    have hsplit_rate : radSpeed (F.slot B) = ∑ i, radRate (F.slot (A i)) (fun w => (W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full) := by
      have hdeg : ∀ w, W.d (F.S B w) ≤ ∑ i, W.deg (F.S (A i) w) ((W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full) := fun w => by
        obtain ⟨_, hp0⟩ := P.exists_mem
        have hloc := periodRF_localEpi_jointRes h.toPeriodRF hp0 sp w
        have hiso : Coh.Isogeny W (F.S B w) (F.slots A w).total (F.jointRes B A w) :=
          ⟨h.bundle_S B w, baseRF_bundle_slots h.toBaseRF A w, F.jointRes_on B A w,
            localIso_generic (localEpi_localIso hloc (F.jointRes_on B A w) (h.bundle_S B w)
              (baseRF_bundle_slots h.toBaseRF A w) (by rw [h.rank_S, baseRF_rank_slots h.toBaseRF, box_split_sum_mass sp]))
              (F.jointRes_on B A w) (h.bundle_S B w) (baseRF_bundle_slots h.toBaseRF A w)⟩
        have hbox : (W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full =
            stackBoxB (stackMapB W.η (F.slots A w)) (fun i => (W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full) := by
          have hmap_le : (W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full ≤
              (stackMapB W.η (F.slots A w)).total.full := by
            have := (W.η.arr (F.jointRes B A w)).map_le_full (W.η.ob (F.S B w)).full
            rwa [W.η.tgt_arr, (F.jointRes_on B A w).tgt] at this
          have hle_box : (W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full ≤
              stackBoxB (stackMapB W.η (F.slots A w)) (fun i => (W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full) := by
            rw [stack_le_box_iff' (stackMapB W.η (F.slots A w)) hmap_le]
            intro i
            change (W.η.arr ((F.slots A w).pr i)).map _ ≤ _
            rw [← Arr.map_comp, ← arr_compT W.η ((F.jointRes_on B A w).tgt.trans ((F.slots A w).pr_on i).src.symm),
                pr_jointRes h.valid B A w i]
          have hfull_res : ∀ i, (W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full =
              (W.η.ob (F.S (A i) w)).full := fun i => by
            have hle_i : A i ≤ B := ⟨band_oc_subset_oc.mp (part_subset sp.part i), (sp.thick i).le⟩
            have hepi := localEpi_generic (periodRF_localEpi_res h.toPeriodRF hp0 hle_i w)
              (h.valid.res B (A i) w).tgt (h.bundle_S (A i) w)
            rw [Arr.map_full (by rw [W.η.src_arr, (h.valid.res B (A i) w).src]),
                epi_im_eq_tgt hepi, W.η.tgt_arr, (h.valid.res B (A i) w).tgt]
          have hlen_eq : len ((W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full) =
              len (stackBoxB (stackMapB W.η (F.slots A w)) (fun i => (W.η.arr (F.res B (A i) w)).map (W.η.ob (F.S B w)).full)) := by
            have hsrc : (W.η.arr (F.jointRes B A w)).src = W.η.ob (F.S B w) := by
              rw [W.η.src_arr, (F.jointRes_on B A w).src]
            rw [stack_len_box' (stackMapB W.η (F.slots A w)) (fun i => ((st i).reg w).le),
                ← hsrc, Arr.Mono.len_map hiso.generic.1 le_rfl, hsrc,
                show len (W.η.ob (F.S B w)).full = W.r (F.S B w) from rfl,
                h.rank_S, ← box_split_sum_mass sp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hfull_res i, show len (W.η.ob (F.S (A i) w)).full = W.r (F.S (A i) w) from rfl, h.rank_S]
          exact eq_of_len_eq hle_box hlen_eq
        have hle_deg : W.d (F.S B w) ≤ W.deg (F.slots A w).total ((W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full) := by
          have hd := isogeny_deg_map_diff hiso (bundle_reg_full (h.bundle_S B w))
          rw [deg_full] at hd
          have hc := cohCutLoss_nonneg W hiso.on (bundle_reg_full (h.bundle_S B w))
            (bundle_reg_bot (baseRF_bundle_slots h.toBaseRF A w))
          linarith
        calc W.d (F.S B w)
            ≤ W.deg (F.slots A w).total ((W.η.arr (F.jointRes B A w)).map (W.η.ob (F.S B w)).full) := hle_deg
          _ = W.deg (F.slots A w).total (stackBoxB (stackMapB W.η (F.slots A w)) _) := by rw [hbox]
          _ = _ := deg_stack_box (F.slots A w) _ (fun i => (st i).reg w)
      have hge := (isFlow_hasRate f.toIsFlow).eq_of_le
        (HasRate.sum Finset.univ fun i _ => isFlow_hasRate_deg (sharpRF_flowsIn h (A i)).toIsFlow (st i)) hdeg
      exact hge
    rw [hsplit_rate, Finset.mul_sum, Finset.mul_sum]
    have hlen_le : ∀ i, len ((W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full) ≤ c * (g i).ell := fun i => by
      refine (len_mono ((st i).reg 0).le).trans_eq ?_
      rw [show len (W.η.ob (F.S (A i) 0)).full = W.r (F.S (A i) 0) from rfl, h.rank_S, Box.mass]
      dsimp [c, A]; ring
    have hsum_ge : ∑ i, c * (g i).ell ≤ ∑ i, len ((W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full) := by
      obtain ⟨_, hp0⟩ := P.exists_mem
      have hloc := periodRF_localEpi_jointRes h.toPeriodRF hp0 sp 0
      have hiso : Coh.Isogeny W (F.S B 0) (F.slots A 0).total (F.jointRes B A 0) :=
        ⟨h.bundle_S B 0, baseRF_bundle_slots h.toBaseRF A 0, F.jointRes_on B A 0,
          localIso_generic (localEpi_localIso hloc (F.jointRes_on B A 0) (h.bundle_S B 0)
            (baseRF_bundle_slots h.toBaseRF A 0) (by rw [h.rank_S, baseRF_rank_slots h.toBaseRF, box_split_sum_mass sp]))
            (F.jointRes_on B A 0) (h.bundle_S B 0) (baseRF_bundle_slots h.toBaseRF A 0)⟩
      have hbox_le : (W.η.arr (F.jointRes B A 0)).map (W.η.ob (F.S B 0)).full ≤
          stackBoxB (stackMapB W.η (F.slots A 0)) (fun i => (W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full) := by
        have hmap_le0 : (W.η.arr (F.jointRes B A 0)).map (W.η.ob (F.S B 0)).full ≤
            (stackMapB W.η (F.slots A 0)).total.full := by
          have := (W.η.arr (F.jointRes B A 0)).map_le_full (W.η.ob (F.S B 0)).full
          rwa [W.η.tgt_arr, (F.jointRes_on B A 0).tgt] at this
        rw [stack_le_box_iff' (stackMapB W.η (F.slots A 0)) hmap_le0]
        intro i
        change (W.η.arr ((F.slots A 0).pr i)).map _ ≤ _
        rw [← Arr.map_comp, ← arr_compT W.η ((F.jointRes_on B A 0).tgt.trans ((F.slots A 0).pr_on i).src.symm),
            pr_jointRes h.valid B A 0 i]
      have hsrc0 : (W.η.arr (F.jointRes B A 0)).src = W.η.ob (F.S B 0) := by
        rw [W.η.src_arr, (F.jointRes_on B A 0).src]
      calc ∑ i, c * (g i).ell = c * ∑ i, (g i).ell := (Finset.mul_sum Finset.univ (fun i => (g i).ell) c).symm
        _ = c * B.ell := by rw [subdiv_sum_ell part]
        _ = W.r (F.S B 0) := by rw [h.rank_S, Box.mass]; dsimp [c]; ring
        _ = len ((W.η.arr (F.jointRes B A 0)).map (W.η.ob (F.S B 0)).full) := by
            rw [← hsrc0, Arr.Mono.len_map hiso.generic.1 le_rfl, hsrc0]; rfl
        _ ≤ len (stackBoxB (stackMapB W.η (F.slots A 0)) (fun i => (W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full)) :=
            len_mono hbox_le
        _ = ∑ i, len ((W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full) :=
            stack_len_box' (stackMapB W.η (F.slots A 0)) (fun i => ((st i).reg 0).le)
    have hsum_eq : ∑ i, len ((W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full) = ∑ i, c * (g i).ell :=
      le_antisymm (Finset.sum_le_sum fun i _ => hlen_le i) hsum_ge
    have hlen : ∀ i, len ((W.η.arr (F.res B (A i) 0)).map (W.η.ob (F.S B 0)).full) = c * (g i).ell :=
      fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => hlen_le j)).mp hsum_eq i (Finset.mem_univ i)
    constructor <;> refine Finset.sum_le_sum fun i _ => ?_
    · have ht := (flowsIn_rate_mem (sharpRF_flowsIn h (A i)) (st i) 0).1
      rw [hlen i] at ht
      change (g i).nuLo * (c * (g i).ell) ≤ _ at ht
      linarith
    · have ht := (flowsIn_rate_mem (sharpRF_flowsIn h (A i)) (st i) 0).2
      rw [hlen i] at ht
      change _ ≤ (g i).nuHi * (c * (g i).ell) at ht
      linarith
  exact le_antisymm
    (band_le_mul_dNu hc fun g part => by rw [hrate_full]; exact (hsand g part).2)
    (band_mul_dNu_le hc fun g part => by rw [hrate_full]; exact (hsand g part).1)

theorem sharpRF_hasRate_slot (h : F.SharpRF P) (B : Box) :
    HasRate (fun u => W.d (F.S B u)) (F.ρ * B.vol) := by
  rw [← sharpRF_speed_slot h B]
  exact isFlow_hasRate (sharpRF_flowsIn h B).toIsFlow

end FlowsAndSpeed

end Conjectures.Bsd.ClosureStFinishService.LocalAux
