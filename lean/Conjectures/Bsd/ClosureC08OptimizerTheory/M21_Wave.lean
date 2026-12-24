import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced
import Conjectures.Bsd.ClosureC08OptimizerTheory.M08_GeomPress
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST
import Conjectures.Bsd.ClosureC08OptimizerTheory.M10_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M11_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M12_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M13_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M14_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M15_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M16_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M17_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M18_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M19_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M20_Wave

/-!
Auto-ported bundle `M21_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Pens
lemma ext {ι L : Type*} {p q : Pens ι L} (h1 : p.w = q.w) (h2 : p.tgt = q.tgt) : p = q := by
  cases p; cases q; simp_all
end Conjectures.Bsd.SeedC03.Pens

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Focus --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Set

variable {W : Coh} [W.Core]
  {A B : W.C.Ob} {X Y H K M : W.G.Cut}

namespace Coh

private lemma tensor_cell (hK : W.Reg B K) (hM : W.Reg B M) (l : K ≤ M)
    (hA : W.Bundle A) (hx : X ≤ (Ob.full (W.η.ob A))) (N v : ℝ) :
    (W.D (W.cell B K M * A)).P (.single N ((Ob.full (W.η.ob (W.cell B K M))) * X)) v =
      ((W.D (B * A)).restrict (· ∈ Icc (K * (Ob.full (W.η.ob A))) (M * (Ob.full (W.η.ob A))))).P
        (.single N (W.cyl B A K X)) v -
      (W.D (B * A)).pObj (.single N (W.cyl B A K X)) v (K * (Ob.full (W.η.ob A))) := by
  have s := hK.slice hM l
  have t := s.mul hA.whole
  have b : (W.η.slice (W.slice B K M) * (W.η.ob A).whole).Valid := by
    rw [← eta_whole, ← s.eta_mul hA.whole]
    exact t.eta
  have lo : (W.η.slice (W.slice B K M) * (W.η.ob A).whole).lo = K * (Ob.full (W.η.ob A)) := by
    rw [s.eta.lo_mul_whole, hK.eta_lo_slice hM l]
  have push : (W.η.slice (W.slice B K M) * (W.η.ob A).whole).push (W.cyl B A K X) =
      (Ob.full (W.η.ob (W.cell B K M))) * X := by
    rw [cyl, Ob.cross, ← lo, sup_comm, b.push_sup_lo,
      show (Ob.full (W.η.ob (B))) = (W.η.slice (W.slice B K M)).host.full from rfl,
      s.eta.push_mul_any (W.η.ob A).valid_whole le_rfl hx,
      s.eta.push_full, Ob.push_whole, inf_eq_left.mpr hx]
    rfl
  have := t.P (.single N (W.cyl B A K X)) v
  rw [Pens.map_single, s.eta_mul hA.whole, eta_whole, push, lo,
    Slice.hi_mul, Ob.hi_whole, hK.eta_hi_slice hM l] at this
  exact this

private lemma bound_interval (hY : W.Reg A Y)
    (hK : W.Reg A K) (l : K ≤ M) (ly : Y ≤ M)
    {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}
    (hp : p.Nonneg) {b : ℝ} (hc : W.cap A K b ≤ 0) (t : ℝ) :
    (W.D A).pObj p b Y + t * gap Y K ≤
      ((W.D A).restrict (· ∈ Icc K M)).P p (b + t) -
      (W.D A).pObj p (b + t) K := by
  have f : ((W.D A).restrict (· ∈ Icc K M)).Feasible :=
    hY.bundle.good.feasible.restrict ⟨_,hK,le_rfl,l⟩
  have u := f.pObj_le_P p (b+t) (x := Y ⊔ K) ⟨hY.sup hK, le_sup_right, sup_le ly l⟩
  rw [Deg.pObj_restrict, Deg.pObj_add_width] at u
  have v : (W.D A).pObj p b (Y ⊓ K) ≤ 0 :=
    le_trans (sub_le_self _ (hp.loss_nonneg _)) (((hY.inf hK).le_cap inf_le_right b).trans hc)
  rw [gap_eq_sup, Deg.pObj_add_width]
  linear_combination hY.bundle.law.supermod_pObj hp b hY hK + v + u

private lemma bound_tensor [TensorPressureTheory]
    (hK : W.Reg B K) (hM : W.Reg B M) (l : K ≤ M)
    (hA : W.Neutral A) (hx : X ≤ (Ob.full (W.η.ob A))) (hY : W.Reg (B * A) Y) (ly : Y ≤ M * (Ob.full (W.η.ob A)))
    {m E d b : ℝ} (rk : len K = len M - m)
    (hd : (W.slope (W.cell B K M)).dev d ≤ E * m)
    (hb : 0 ≤ b) (hb' : b ≤ E)
    (hc : W.cap B K b ≤ 0) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    (W.D (B * A)).pObj (.single N (W.cyl B A K X)) b Y + t * gap Y (K * (Ob.full (W.η.ob A))) ≤
      m * ((W.D A).P (.single N X) (d + t) + 2 * E * W.r A) := by
  have hr := W.r_nonneg A
  have cap : W.cap (B * A) (K * (Ob.full (W.η.ob A))) b ≤ 0 := by
    rw [(hK.bundle.facts_mul_full hA.bundle hK.le).cap_neutral hA]
    exact mul_nonpos_of_nonneg_of_nonpos hr hc
  have hp (U : W.G.Cut) : (Pens.single N U).Nonneg := fun _ => hN
  apply (bound_interval hY (hK.mul hA.bundle.reg_full)
    (mul_le_mul_left l _) ly (hp _) cap t).trans
  rw [← tensor_cell hK hM l hA.bundle hx]
  have hm : W.r (W.cell B K M) = m := by
    rw [hK.r_cell hM l, rk, sub_sub_cancel]
  have m0 : 0 ≤ m := hm ▸ W.r_nonneg _
  have formula := (hK.cell hM l).P_full_mul hA.bundle (hp X) fun _ => hx
  have f := (abs_le.mp (formula.dev (b+t) d)).2
  rw [Pens.map_single, hm] at f
  have g : (W.D A).P (.single N X) (b+t+d) - (W.D A).P (.single N X) (d+t) ≤ E * W.r A := by
    refine hA.bundle.good.feasible.sub_P_le_of_pObj fun Z hZ => ?_
    have lZ : len Z ≤ W.r A := len_mono (show W.Reg A Z from hZ).le
    rw [Deg.pObj_sub_pObj, show b + t + d - (d + t) = b by ring]
    linear_combination b * lZ + W.r A * hb'
  linear_combination f + W.r A * hd + m * g

end Coh
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {W : Coh} [W.Core] {A : W.C.Ob} {M K X Y H : W.G.Cut}

namespace Kernel.GoodFocus

variable {G : QGroup} {R : Rotor W G} {T : Kernel W G}
  {F : Profile G} {z : Z G} {ε : ℝ}

section Upper
variable [TensorPressureTheory] [R.GainRules]

lemma upper (h : T.GoodFocus F z M ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ (Ob.full (W.η.ob A))) {N : ℝ} (hN : 0 ≤ N) (t : ℝ)
    (hY : W.Reg (T.obj * A) Y) (ly : Y ≤ M * (Ob.full (W.η.ob A))) :
    ((W.D (T.obj * A))).pObj (.single N (W.cyl T.obj A (T.ker F) X)) F.comass Y + t * gap Y ((M ⊓ (T.ker F)) * (Ob.full (W.η.ob A))) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * len M + t) + 2 * (ε * z.R) * W.r A) := by
  have k := h.mask.inf h.reg
  have hc : W.cap T.obj (M ⊓ (T.ker F)) F.comass ≤ 0 :=
    k.bundle.cap_le_iff.mpr fun _ hg l => hT.nonpos h.lsc hg (l.trans inf_le_right)
  have := Coh.bound_tensor k h.mask inf_le_left hA hx hY ly h.rank h.dev
    h.comass_pos.le h.comass_le hc hN t
  rw [Deg.pObj_single, gap_eq, Coh.cyl_inf_left h.mask.le h.reg.le hx, ← inf_assoc,
    inf_eq_left.mpr (show Y ≤ W.cyl T.obj A M X from ly.trans le_sup_left), ← gap_eq, ← Deg.pObj_single] at this
  exact this

lemma upper_full (h : T.GoodFocus F z (Ob.full (W.η.ob T.obj)) ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ (Ob.full (W.η.ob A))) {N : ℝ} (hN : 0 ≤ N) (t : ℝ)
    (hY : W.Reg (T.obj * A) Y) :
    ((W.D (T.obj * A))).pObj (.single N (W.cyl T.obj A (T.ker F) X)) F.comass Y + t * gap Y ((T.ker F) * (Ob.full (W.η.ob A))) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * T.width + t) + 2 * (ε * z.R) * W.r A) := by
  have ly := hY.le
  rw [W.η.ob_mulT, Ob.full_mul] at ly
  have := h.upper hT hA hx hN t hY ly
  rwa [inf_eq_right.mpr h.reg.le, show len (Ob.full (W.η.ob T.obj)) = T.width from hT.rank_eq] at this

lemma upper_zero (h : T.GoodFocus F z M ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ (Ob.full (W.η.ob A))) {N : ℝ} (hN : 0 ≤ N)
    (hY : W.Reg (T.obj * A) Y) (ly : Y ≤ M * (Ob.full (W.η.ob A))) :
    W.deg (T.obj * A) Y + F.comass * len Y - N * gap Y (W.cyl T.obj A (T.ker F) X) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * len M) + 2 * (ε * z.R) * W.r A) := by
  simpa only [Deg.pObj_single, zero_mul, add_zero] using! h.upper hT hA hx hN 0 hY ly

end Upper

section Lower

omit [W.Core] in
lemma len_kernel (h : T.GoodFocus F z (Ob.full (W.η.ob T.obj)) ε) (hT : T.Normal R) :
    len (T.ker F) = T.width - F.mass := by
  rw [← hT.rank_eq]
  exact (inf_eq_right.mpr h.reg.le) ▸ h.rank

 
lemma lower (h : T.GoodFocus F z (Ob.full (W.η.ob T.obj)) ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hH : W.Reg A H) :
    F.mass * (W.deg A H + z.R * T.width * len H - ε * z.R * ((1 + T.width) * W.r A)) ≤
      W.deg (T.obj * A) (W.cyl T.obj A (T.ker F) H) + F.comass * len (W.cyl T.obj A (T.ker F) H) := by
  have len_test : len (W.cyl T.obj A (T.ker F) H) =
      len (T.ker F) * W.r A + W.r T.obj * len H - len (T.ker F) * len H :=
    Ob.len_cross h.reg.le hH.le
  rw [h.reg.deg_cyl hH, len_test, hT.rank_eq, hT.neutral.eq, hA.eq]
  have v := h.objective
  rw [inf_eq_right.mpr h.reg.le] at v
  have lm := Cut.len_nonneg H
  have lr : 0 ≤ W.r A - len H := sub_nonneg.mpr (len_mono hH.le)
  have w0 := hT.width_nonneg
  have q := z.R_pos
  have m := h.mass_pos
  have e := m.trans_le h.mass_le
  linear_combination
    (W.r A - len H) * v + W.deg A H * h.len_kernel hT +
    T.width * len H * (abs_le.mp h.comass_close).1 +
    (ε * z.R * F.mass) * (lm + T.width * lr)

end Lower

section Compare

omit [W.Core] in
private lemma dist_sort {Z : W.G.Cut} (l : K ≤ Z) :
    dist Z (Y ⊔ K) = gap (Z ⊔ Y) K - gap (Z ⊓ Y) K := by
  change d1 _ _ = _
  rw [d1_eq_sub, gap_eq_sup, gap_eq_sup, sub_sub_sub_cancel_right,
    ← sup_assoc, ← inf_sup_assoc_of_le Y l]

 
lemma compare [TensorPressureTheory] [R.GainRules]
    (h : T.GoodFocus F z (Ob.full (W.η.ob T.obj)) ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ (Ob.full (W.η.ob A)))
    (hH : W.Reg A H) (l : H ≤ X)
    (hY : W.Clear (T.obj * A) Y)
    {C η N : ℝ} (lenY : len Y = C)
    (hC : W.deg A H + z.R * T.width * len H = z.R * C)
    (leak : gap Y (W.cyl T.obj A (T.ker F) X) ≤ F.mass * η)
    (hN : 0 ≤ N) (t : ℝ) :
    t * dist (W.cyl T.obj A (T.ker F) H) (Y ⊔ (T.ker F) * (Ob.full (W.η.ob A))) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * T.width + t) +
          (W.D A).P (.single N X) (z.R * T.width - t) -
          2 * z.R * C +
        ε * z.R * (C + (5 + T.width) * W.r A) + N * η) := by
  let p := Pens.single N (W.cyl T.obj A (T.ker F) X)
  have hp : p.Nonneg := fun _ => hN
  have lY : F.mass * (z.R * C - ε * z.R * C - N * η) ≤
      ((W.D (T.obj * A))).pObj p F.comass Y := by
    have c0 : 0 ≤ C := lenY ▸ Cut.len_nonneg _
    dsimp only [p]
    rw [Deg.pObj_single, Coh.D_deg, hY.eq, lenY]
    linear_combination N * leak + C * (abs_le.mp h.comass_close).1
  have lH : F.mass * (z.R * C - ε * z.R * ((1 + T.width) * W.r A)) ≤
      ((W.D (T.obj * A))).pObj p F.comass (W.cyl T.obj A (T.ker F) H) := by
    dsimp only [p]
    rw [Deg.pObj_single, gap_eq_zero.mpr (Coh.cyl_mono _ _ le_rfl l),
      mul_zero, sub_zero, ← hC]
    exact h.lower hT hA hH
  have a := h.reg.cyl hH
  have sort := a.bundle.law.supermod_pObj hp F.comass a hY.reg
  have u := h.upper_full hT hA hx hN t (a.sup hY.reg)
  have v := h.upper_full hT hA hx hN (-t) (a.inf hY.reg)
  rw [dist_sort (show (T.ker F) * (Ob.full (W.η.ob A)) ≤ W.cyl T.obj A (T.ker F) H from le_sup_left), sub_eq_add_neg _ t]
  dsimp only [p] at lH lY sort
  linear_combination sort + u + v + lH + lY

end Compare
end Kernel.GoodFocus
end Conjectures.Bsd.RadcomC08Spine

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Paid --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup}

def Allowed (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut)
    (P : Profile G) (y : Z G) (η : ℝ) : Prop :=
  0 ≤ η ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃z : Z G⦄ ⦃F : Profile G⦄ ⦃H : W.G.Cut⦄,
    F.ThinAt z δ → W.Visible A H → H ≤ R.action.tr A X z →
    R.Agree A F P H (R.action.tr A X y) η

inductive Paid (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut) :
    W.G.Cut → ℝ → Prop
  | full {p} : 0 ≤ p → T.Paid R A X (Ob.full (W.η.ob (T.obj * A))) p
  | meet {U V p q} : T.Paid R A X U p → T.Paid R A X V q → T.Paid R A X (U ⊓ V) (p + q)
  | test {P y η} : Allowed R A X P y η →
      T.Paid R A X (W.cyl T.obj A (T.ker P) (R.action.tr A X y)) (T.ρ * P.mass * η)

variable {T : Kernel W G} {R : Rotor W G} {A : W.C.Ob} {X H U : W.G.Cut} {p : ℝ}

lemma exists_allowed [R.ActionRules] (hX : R.action.Core A X) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → Allowed R A X P y η := by
  obtain ⟨δ,hδ,h⟩ := hX.exists_agree_thin η hη
  exact ⟨δ,hδ,fun _ _ ht => ⟨hη.le,δ,hδ,fun _ _ _ hf hv hl => h hv hl hf ht⟩⟩

lemma amplify_test [W.Strict] (B : W.C.Ob) (P : Profile G) :
    W.cyl (T.amplify B).obj A ((T.amplify B).ker P) X =
      (Ob.full (W.η.ob (B))) * W.cyl T.obj A (T.ker P) X := by
  rw [amplify_obj, amplify_ker, Coh.cyl, Coh.cyl, Ob.cross, Ob.cross, W.η.ob_mulT,
    Ob.full_mul, Cut.mul_sup_cut, mul_assoc, mul_assoc]

lemma amplify_top [W.Strict] (B : W.C.Ob) :
    (Ob.full (W.η.ob ((T.amplify B).obj * A))) = (Ob.full (W.η.ob (B))) * (Ob.full (W.η.ob (T.obj * A))) := by
  rw [amplify_obj, mul_assoc, W.η.ob_mulT, Ob.full_mul]

lemma Input.exists_normal [W.Strict] [W.Scaled] [R.KernelRules] (hT : T.Input R) :
    ∃ B : W.C.Ob, W.Neutral B ∧ 0 < W.r B ∧ (T.amplify B).Normal R := by
  obtain ⟨B,_,_,hB,-,r,-⟩ :=
    Coh.Scaled.exists_scale (W := W) T.ρ⁻¹ (inv_pos.mpr hT.ρ_pos)
  have hp : 0 < W.r B := by rw [r]; exact inv_pos.mpr hT.ρ_pos
  refine ⟨B,hB,hp,hT.amplify hB hp,?_⟩
  rw [amplify_ρ,r,inv_mul_cancel₀ hT.ρ_pos.ne']

namespace Paid

lemma nonneg (h : T.Paid R A X U p) (hT : T.Input R) : 0 ≤ p := by
  induction h with
  | full hp => exact hp
  | meet _ _ h k => exact add_nonneg h k
  | test a => exact mul_nonneg (mul_nonneg hT.ρ_pos.le (Profile.mass_nonneg _)) a.1

section

variable [W.Strict] [R.KernelRules] [R.action.Basic]

lemma core (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X) :
    R.action.Core (T.obj * A) U := by
  induction h with
  | full => exact ((hT.neutral.core_full _).mul hX).neutral.core_full _
  | meet _ _ h k => exact h.inf k
  | test => exact (hT.core _).cyl (hX.tr _)

lemma amplify (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X)
    (B : W.C.Ob) :
    (T.amplify B).Paid R A X ((Ob.full (W.η.ob (B))) * U) (W.r B * p) := by
  induction h with
  | full hp =>
    rw [← amplify_top]
    exact .full (mul_nonneg (W.r_nonneg _) hp)
  | meet u v h k =>
    rw [Cut.mul_inf_cut le_rfl (u.core hT hX).le (v.core hT hX).le, mul_add]
    exact h.meet k
  | test a =>
    rw [← amplify_test, ← mul_assoc, ← mul_assoc, ← amplify_ρ]
    exact .test a

end

variable {z : Z G}

private def Loss (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (z : Z G)
    (H U : W.G.Cut) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ F, T.GoodFocus F z (Ob.full (W.η.ob (T.obj))) ε →
    ∃ L, R.Gain T A F H U L ∧ L ≤ p + ε * C

variable [R.GainRules]

private lemma Loss.meet {V : W.G.Cut} {q : ℝ}
    (h : Loss T R A z H U p) (k : Loss T R A z H V q) : Loss T R A z H (U ⊓ V) (p + q) := by
  obtain ⟨C,c,h⟩ := h
  obtain ⟨D,d,k⟩ := k
  refine ⟨C + D, add_nonneg c d, ?_⟩
  filter_upwards [h,k] with ε h k
  intro F f
  obtain ⟨_,h,u⟩ := h F f
  obtain ⟨_,k,v⟩ := k F f
  exact ⟨_, h.inf k, by linear_combination u + v⟩

private lemma Loss.agree (hT : T.Normal R) {δ η : ℝ} {P : Profile G} {Y : W.G.Cut}
    (hδ : 0 < δ) (hη : 0 ≤ η)
    (h : ∀ ⦃F : Profile G⦄, F.ThinAt z δ → R.Agree A F P H Y η) :
    Loss T R A z H (W.cyl T.obj A (T.ker P) Y) (P.mass * η) := by
  have k : 0 ≤ (kappa G).real P.support := MeasureTheory.measureReal_nonneg
  refine ⟨_,mul_nonneg hη k, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)] with ε hε
  intro F f
  refine ⟨_,(h (f.thin.mono hε)).gain hT f.lsc, ?_⟩
  linear_combination η * (kappa G).real P.support * f.thin.height_le

private lemma loss (h : T.Paid R A X U p) (hT : T.Normal R)
    (hA : W.Neutral A) (hv : W.Visible A H) (l : H ≤ R.action.tr A X z) :
    Loss T R A z H U p := by
  induction h with
  | full hp =>
    exact ⟨0,le_rfl,Eventually.of_forall fun ε F _ =>
      ⟨_, hT.gain_full hA F H, by simpa using hp⟩⟩
  | meet _ _ h k => exact h.meet k
  | test a =>
    rcases a with ⟨hη,δ,hδ,h⟩
    rw [hT.unit, one_mul]
    exact Loss.agree hT hδ hη fun _ ht => h ht hv l

variable [W.Core] [R.FocusRules]

private lemma Loss.bound (hT : T.Normal R) (w : 0 < T.width)
    (hA : W.Neutral A) (hH : W.Reg A H) (hp : 0 ≤ p)
    (h : Loss T R A z H U p) :
    W.deg A H + z.R * T.width * len H ≤ z.R * (len U + p) := by
  obtain ⟨C,c,h⟩ := h
  let f := fun ε : ℝ =>
    (z.R + ε * z.R) * (len U + (p + ε * C)) + ε * z.R * ((1 + T.width) * W.r A)
  have t : Tendsto f (𝓝[>] 0) (𝓝 (z.R * (len U + p))) := by
    have cf : Continuous f := by fun_prop
    simpa [ContinuousWithinAt,f] using (cf.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ)))
  refine ge_of_tendsto t ?_
  filter_upwards [h, self_mem_nhdsWithin] with ε h (hε : 0 < ε)
  obtain ⟨F,hF⟩ := hT.exists_focus w z ε hε
  obtain ⟨L,g,l⟩ := h F hF
  apply le_of_mul_le_mul_left _ hF.mass_pos
  have co := hF.comass_pos
  have lu := U.len_nonneg
  dsimp only [f]
  linear_combination hF.lower hT hA hH + g.bound (hF.reg.cyl hH) le_rfl + F.comass * l +
    (len U + (p + ε * C)) * (abs_le.mp hF.comass_close).2

variable [R.ActionRules]

private lemma lower_normal (h : T.Paid R A X U p) (hT : T.Normal R)
    (hX : R.action.Core A X) (z : Z G) (M : Profile G) :
    W.cap A (R.action.tr A X z) (z.R * (T.width - M.mass)) / z.R ≤
      len (U ⊓ T.ker M * (Ob.full (W.η.ob (A)))) + p := by
  have q := z.R_pos
  have m := M.mass_nonneg
  have hp := h.nonneg hT.toInput
  have hA := hX.neutral
  refine (div_le_iff₀' q).mpr <| hA.bundle.cap_le_iff.mpr fun H hH l => ?_
  have lh := H.len_nonneg
  rcases le_or_gt T.width 0 with w|w
  · apply le_trans _ (mul_nonneg q.le (add_nonneg (Cut.len_nonneg _) hp))
    exact add_nonpos (hA.le hH) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos q.le (sub_nonpos.mpr (w.trans m))) lh)
  have k : Loss T R A z H (T.ker M * (Ob.full (W.η.ob (A)))) (M.mass * len H) := by
    rw [← Coh.cyl_bot_right]
    exact Loss.agree hT one_pos lh fun _ _ => (hA.core_bot _).agree_len hH.visible _ _
  linear_combination
    Loss.bound hT w hA hH (add_nonneg hp (mul_nonneg m lh))
      ((h.loss hT hA hH.visible l).meet k)

end Paid

lemma Input.amplify_mask [W.Strict] (hT : T.Input R) (B : W.C.Ob) (M : Profile G)
    (l : U ≤ (Ob.full (W.η.ob (T.obj * A)))) :
    ((Ob.full (W.η.ob (B))) * U) ⊓ (T.amplify B).ker M * (Ob.full (W.η.ob (A))) =
      (Ob.full (W.η.ob (B))) * (U ⊓ T.ker M * (Ob.full (W.η.ob (A)))) := by
  rw [amplify_ker, mul_assoc]
  rw [W.η.ob_mulT] at l
  exact (Cut.mul_inf_cut le_rfl l (Cut.mul_le_full (hT.ker_le M) le_rfl)).symm

variable [W.Core] [W.Scaled] [R.ActionRules] [R.KernelRules] [R.GainRules] [R.FocusRules]

lemma Paid.lower_mask (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X)
    (z : Z G) (M : Profile G) :
    T.ρ * (W.cap A (R.action.tr A X z) (z.R * (T.width - M.mass)) / z.R) ≤
      len (U ⊓ T.ker M * (Ob.full (W.η.ob (A)))) + p := by
  obtain ⟨B,-,r,hS⟩ := hT.exists_normal
  have k := (h.amplify hT hX B).lower_normal hS hX z M
  have l := (h.core hT hX).le
  rw [amplify_width,hT.amplify_mask B M l,
    Cut.len_mul le_rfl (inf_le_left.trans l)] at k
  apply le_of_mul_le_mul_left _ r
  rw [← mul_assoc, ← amplify_ρ, hS.unit, one_mul, mul_add]
  exact k

lemma Paid.lower (h : T.Paid R A X U p) (hT : T.Input R) (hX : R.action.Core A X)
    (z : Z G) :
    T.ρ * (W.cap A (R.action.tr A X z) (z.R * T.width) / z.R) - p ≤ len U := by
  have k := h.lower_mask hT hX z 0
  rw [Profile.mass_zero,sub_zero] at k
  exact (sub_le_iff_le_add.mpr k).trans (len_mono inf_le_left)

end Conjectures.Bsd.RadcomC08Spine.Kernel

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.GammaDefs --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup} (T : Kernel W G) (R : Rotor W G)

structure Pass (A : W.C.Ob) (X U : W.G.Cut) : Prop where
  le : U ≤ (W.η.ob (T.obj * A)).full
  leak (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap U (W.cyl T.obj A (T.ker P) (R.action.tr A X y)) ≤ T.ρ * P.mass * ε

 
def Γ (A : W.C.Ob) (X : W.G.Cut) : W.G.Cut :=
  have : Nonempty W.G.Cut := ⟨⊥⟩
  Classical.epsilon fun V => ∀ U, U ≤ V ↔ T.Pass R A X U

def masked (A : W.C.Ob) (X : W.G.Cut) (M : Profile G) : W.G.Cut :=
  T.Γ R A X ⊓ T.ker M * (W.η.ob A).full

theorem Γ_eq_of_greatest {A X V} (h : ∀ U, U ≤ V ↔ T.Pass R A X U) :
    T.Γ R A X = V := by
  have e : ∀ U, U ≤ T.Γ R A X ↔ T.Pass R A X U :=
    Classical.epsilon_spec (show ∃ V, ∀ U, U ≤ V ↔ T.Pass R A X U from ⟨V, h⟩)
  exact le_antisymm ((h _).mpr ((e _).mp le_rfl)) ((e _).mpr ((h _).mp le_rfl))

end Conjectures.Bsd.RadcomC08Spine.Kernel

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Pass --- -/
namespace Conjectures.Bsd.RadcomC08Spine.Kernel
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup}
  {R : Rotor W G} {T : Kernel W G} {A : W.C.Ob} {X U V : W.G.Cut}

namespace Pass

lemma bot (hT : T.Input R) : T.Pass R A X ⊥ where
  le := bot_le
  leak _ hε := ⟨1,one_pos,fun P _ _ => by
    rw [gap_of_le bot_le]
    exact mul_nonneg (mul_nonneg hT.ρ_pos.le P.mass_nonneg) hε.le⟩

lemma of_le (h : T.Pass R A X U) (l : V ≤ U) : T.Pass R A X V where
  le := l.trans h.le
  leak ε hε := by
    obtain ⟨δ,d,k⟩ := h.leak ε hε
    exact ⟨δ,d,fun _ _ t => (gap_mono_left l _).trans (k t)⟩

lemma amplify [W.Strict] (h : T.Pass R A X U) (B : W.C.Ob) :
    (T.amplify B).Pass R A X ((Ob.full (W.η.ob (B))) * U) where
  le := by rw [amplify_top]; exact mul_le_mul_right h.le _
  leak ε hε := by
    obtain ⟨δ,d,k⟩ := h.leak ε hε
    refine ⟨δ,d,fun P y t => ?_⟩
    rw [amplify_test, amplify_ρ, mul_assoc (W.r B), mul_assoc (W.r B)]
    exact (Cut.gap_mul_left_le ..).trans (mul_le_mul_of_nonneg_left (k t) (W.r_nonneg B))

section
variable [W.Strict] [R.KernelRules] [R.action.Basic]
  (h : T.Pass R A X U) (hT : T.Input R)
  (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
include h hT hX hU

lemma leak_tr (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Z G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap ((R.action.tr) (T.obj * A) U z) (W.cyl T.obj A (T.ker P) ((R.action.tr) A X y)) ≤
        T.ρ * P.mass * ε := by
  obtain ⟨δ,d,k⟩ := h.leak ε hε
  refine ⟨δ,d,fun z P y t => ?_⟩
  rw [← (hU.tr z).gap_tr ((hT.core P).cyl (hX.tr y)) z⁻¹, hU.tr_tr_inv,
    (hT.core P).tr_cyl (hX.tr y), hT.tr_ker, hX.tr_tr, ← Profile.mass_rt P z⁻¹]
  exact k (t.rt z⁻¹)

lemma tr (z : Z G) : T.Pass R A X ((R.action.tr) (T.obj * A) U z) where
  le := (hU.tr z).le
  leak ε hε := by
    obtain ⟨δ,d,k⟩ := h.leak_tr hT hX hU ε hε
    exact ⟨δ,d,k z⟩

end

variable [TensorPressureTheory] [W.Core] [R.GainRules]
  {z : Z G} {F : Profile G} {M : W.G.Cut} {ε N η : ℝ}

private lemma point (f : T.GoodFocus F z M ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hB : W.Neutral (T.obj * A)) (hx : X ≤ (Ob.full (W.η.ob (A))))
    (l : U ≤ M * (Ob.full (W.η.ob (A)))) (hN : 0 ≤ N)
    (leak : gap U (W.cyl T.obj A (T.ker F) X) ≤ F.mass * η) :
    F.mass * (z.R * len U) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * len M) + N * η +
        ε * z.R * (len U + 3 * W.r A)) +
      (1 + F.comass + N) * (2 * W.chargeDist (T.obj * A) U) := by
  obtain ⟨Y,hY,cost⟩ := hB.exists_dist_sub_deg_le U
  have m := f.mask.mul hA.bundle.reg_full
  have d := hB.le_deg_inf hY m
  rw [f.mask.deg_mul_full hA.bundle, hA.eq] at d
  have e : len U ≤ len (Y ⊓ (M * (Ob.full (W.η.ob (A))))) + dist U Y := by
    have : len (U ⊓ Y) ≤ len (Y ⊓ (M * (Ob.full (W.η.ob (A))))) :=
      len_mono (le_inf inf_le_right (inf_le_left.trans l))
    have k : len U - len (U ⊓ Y) ≤ dist U Y := gap_le_d1 U Y
    linear_combination this + k
  have g : gap (Y ⊓ (M * (Ob.full (W.η.ob (A))))) (W.cyl T.obj A (T.ker F) X) ≤ dist U Y + F.mass * η := by
    rw [dist_comm]
    exact (gap_mono_left inf_le_left _).trans <|
      (gap_triangle _ U _).trans (add_le_add (gap_le_d1 Y U) leak)
  have c := f.comass_pos
  have lu := U.len_nonneg
  have r := W.r_nonneg A
  linear_combination
    f.upper_zero hT hA hx hN (hY.inf m) inf_le_right +
    d + F.comass * e + N * g + W.r A * f.cost +
    len U * (abs_le.mp f.comass_close).1 +
    (1 + F.comass + N) * cost +
    dist_nonneg (x := U) (y := Y) +
    (F.comass + N) * hB.le hY

omit [TensorPressureTheory] in
private lemma trim {x y : ℝ} (c : ℝ) (h : ∀ᶠ ε in 𝓝[>] 0, x ≤ y + c * ε) : x ≤ y := by
  have t : Tendsto (fun ε => y + c * ε) (𝓝[>] 0) (𝓝 y) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (a := (0:ℝ))
      ((tendsto_id.const_mul c).const_add y))
  exact ge_of_tendsto t h

variable [R.KernelRules] [R.action.Basic]

private lemma bound (h : T.Pass R A X U) (hT : T.Normal R)
    (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
    (hM : R.action.Core T.obj M) (l : U ≤ M * (Ob.full (W.η.ob (A))))
    (focus : ∀ ε : ℝ, 0 < ε →
      ∃ F, ∀ᶠ n : ℝ in atTop, T.GoodFocus F z ((R.action.tr) T.obj M (Z.tau (-(n)))) ε) :
    len U ≤ W.cap A ((R.action.tr) A X z) (z.R * len M) / z.R := by
  refine (le_div_iff₀' z.R_pos).mpr <|
    ge_of_tendsto (hX.bundle.good.tendsto_P_single _ _) ?_
  filter_upwards [eventually_ge_atTop 0] with N hN
  apply trim N
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨δ,hδ,k⟩ := h.leak_tr hT.toInput hX hU η hη
  apply trim ((len U + 3 * W.r A) * z.R)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ)]
    with ε hε hεδ
  obtain ⟨F,f⟩ := focus ε hε
  rw [mul_right_comm (len U + _) z.R, mul_assoc, mul_comm (len U + _)]
  have m : 0 < F.mass := by obtain ⟨_,hf⟩ := f.exists; exact hf.mass_pos
  apply le_of_mul_le_mul_left _ m
  have lim := ((hU.cheap.comp Z.tendsto_tau_neg_early).tendsto.const_mul 2).const_mul
    (1 + F.comass + N)
  rw [mul_zero, mul_zero] at lim
  refine sub_nonpos.mp <| ge_of_tendsto lim ?_
  filter_upwards [f] with n hf
  rw [sub_le_iff_le_add']
  have e := hX.neutral.core_full R.action
  have ll := (hU.tr_le_tr (hM.mul e) (Z.tau (-(n)))).mpr l
  rw [hM.tr_mul e, hX.neutral.tr_full R.action] at ll
  have leak := k (Z.tau (-(n))) (hf.thin.mono hεδ)
  rw [hT.unit, one_mul] at leak
  have b := point hf hT hX.neutral hU.neutral (hX.tr z).le ll hN leak
  rw [hU.len_tr, hM.len_tr] at b
  exact b

section
variable (h : T.Pass R A X U) (hT : T.Normal R)
  (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
include h hT hX hU

private lemma bound' (hM : R.action.Core T.obj M) (l : U ≤ M * (Ob.full (W.η.ob (A))))
    {w : ℝ} (lenM : len M = max w 0)
    (focus : 0 < w → ∀ ε : ℝ, 0 < ε →
      ∃ F, ∀ᶠ n : ℝ in atTop, T.GoodFocus F z ((R.action.tr) T.obj M (Z.tau (-(n)))) ε) :
    len U ≤ W.cap A ((R.action.tr) A X z) (z.R * w) / z.R := by
  rcases le_or_gt w 0 with w0|w0
  · apply (len_mono l).trans
    rw [Cut.len_mul hM.le le_rfl, lenM, max_eq_right w0, zero_mul]
    exact div_nonneg (hX.bundle.cap_nonneg _ _) z.R_pos.le
  have k := h.bound hT hX hU hM l (focus w0)
  rwa [lenM, max_eq_left w0.le] at k

variable [R.FocusRules]

private lemma upper_normal (z : Z G) :
    len U ≤ W.cap A ((R.action.tr) A X z) (z.R * T.width) / z.R := by
  have l := hU.le
  rw [W.η.ob_mulT, Ob.full_mul] at l
  apply h.bound' hT hX hU (hT.neutral.core_full _) l
  · rw [max_eq_left hT.width_nonneg]; exact hT.rank_eq
  intro w ε hε
  obtain ⟨F,f⟩ := hT.exists_focus w z ε hε
  exact ⟨F, Eventually.of_forall fun n => by rwa [hT.neutral.tr_full R.action]⟩

private lemma upper_mask_normal [Scaling R.action] (Q : Profile G) (z : Z G) :
    len (U ⊓ T.ker Q * (Ob.full (W.η.ob (A)))) ≤
      W.cap A ((R.action.tr) A X z) (z.R * (T.width - Q.mass)) / z.R := by
  have closed : IsClosed {P : Profile G | len (U ⊓ T.ker P * (Ob.full (W.η.ob (A)))) ≤
      W.cap A ((R.action.tr) A X z) (z.R * (T.width - P.mass)) / z.R} :=
    isClosed_le (continuous_const.inf (hT.continuous_ker.mul continuous_const)).len
      (((hX.bundle.continuous_cap _).comp
        (continuous_const.mul (continuous_const.sub Profile.continuous_mass))).div_const _)
  refine closure_minimal ?_ closed (hT.dense Q)
  rintro P ⟨p,r⟩
  have hK := hT.core P
  have c := hU.inf (hK.mul (hX.neutral.core_full _))
  refine (h.of_le inf_le_left).bound' hT hX c hK inf_le_right (hT.len_eq P) ?_
  intro w ε hε
  simpa only [hT.tr_ker] using
    (hT.exists_focus_mask (sub_pos.mp w) p r z ε hε).imp (fun _ => And.right)
end

variable [W.Scaled] [R.FocusRules]
  (h : T.Pass R A X U) (hT : T.Input R)
  (hX : R.action.Core A X) (hU : R.action.Core (T.obj * A) U)
include h hT hX hU

lemma upper (z : Z G) :
    len U ≤ T.ρ * (W.cap A ((R.action.tr) A X z) (z.R * T.width) / z.R) := by
  obtain ⟨B,b,r,hS⟩ := hT.exists_normal
  have c : R.action.Core ((T.amplify B).obj * A) ((Ob.full (W.η.ob (B))) * U) := by
    rw [amplify_obj, mul_assoc]
    exact (b.core_full _).mul hU
  have u := (h.amplify B).upper_normal hS hX c z
  rw [Cut.len_mul le_rfl hU.le] at u
  apply le_of_mul_le_mul_left _ r
  rw [← mul_assoc, ← amplify_ρ, hS.unit, one_mul]
  exact u

lemma upper_mask [Scaling R.action] (P : Profile G) (z : Z G) :
    len (U ⊓ T.ker P * (Ob.full (W.η.ob (A)))) ≤
      T.ρ * (W.cap A ((R.action.tr) A X z) (z.R * (T.width - P.mass)) / z.R) := by
  obtain ⟨B,b,r,hS⟩ := hT.exists_normal
  have c : R.action.Core ((T.amplify B).obj * A) ((Ob.full (W.η.ob (B))) * U) := by
    rw [amplify_obj, mul_assoc]
    exact (b.core_full _).mul hU
  have u := (h.amplify B).upper_mask_normal hS hX c P z
  rw [hT.amplify_mask B P hU.le, Cut.len_mul le_rfl (inf_le_left.trans hU.le)] at u
  apply le_of_mul_le_mul_left _ r
  rw [← mul_assoc, ← amplify_ρ, hS.unit, one_mul]
  exact u

end Pass
end Conjectures.Bsd.RadcomC08Spine.Kernel

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.ScalingDefs --- -/
namespace Conjectures.Bsd.SeedC08.CoreAction
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

def trPens (A : W.C.Ob) {ι : Type*} (p : Pens ι W.G.Cut) (z : Z G) : Pens ι W.G.Cut :=
  (p.map fun x => Φ.tr A x z).scale z.R

class CapScaling : Prop where
  cap_tr {A X} (h : Φ.Core A X) (z : Z G) (t : ℝ) :
    W.cap A (Φ.tr A X z) (z.R * t) = z.R * W.cap A X t

 
class PScaling : Prop extends Φ.Basic, Scaling Φ where
  P_tr {A} (h : W.Neutral A)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    (W.D A).P (Φ.trPens A p z) (z.R * t) = z.R * (W.D A).P p t

variable {Φ}

theorem Core.cap_tr [Φ.CapScaling] {A X} (h : Φ.Core A X) (z : Z G) (t : ℝ) :
    W.cap A (Φ.tr A X z) (z.R * t) = z.R * W.cap A X t :=
  CapScaling.cap_tr h z t

end Conjectures.Bsd.SeedC08.CoreAction

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Scaling --- -/
namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G}
  {A : W.C.Ob} {a b x : W.G.Cut}
  {ι κ : Type*} {p : Pens ι W.G.Cut}

namespace CoreAction

section Penalties
variable (Φ A)

lemma w_trPens (p : Pens ι W.G.Cut) (z : Z G) (i : ι) :
    (Φ.trPens A p z).w i = z.R * p.w i := rfl

lemma tgt_trPens (p : Pens ι W.G.Cut) (z : Z G) (i : ι) :
    (Φ.trPens A p z).tgt i = Φ.tr A (p.tgt i) z := rfl

lemma trPens_reindex (p : Pens ι W.G.Cut) (f : κ → ι) (z : Z G) :
    Φ.trPens A (p.reindex f) z = (Φ.trPens A p z).reindex f := rfl

lemma trPens_empty (z : Z G) : Φ.trPens A .empty z = .empty := by
  rw [trPens, Pens.map_empty, Pens.scale_empty]

lemma trPens_single (w : ℝ) (x : W.G.Cut) (z : Z G) :
    Φ.trPens A (.single w x) z = .single (z.R * w) (Φ.tr A x z) := rfl

lemma trPens_append (p : Pens ι W.G.Cut) (q : Pens κ W.G.Cut) (z : Z G) :
    Φ.trPens A (p.append q) z = (Φ.trPens A p z).append (Φ.trPens A q z) := by
  rw [trPens, Pens.map_append, Pens.scale_append]
  rfl

lemma trPens_push (p : Pens ι W.G.Cut) (w : ℝ) (x : W.G.Cut) (z : Z G) :
    Φ.trPens A (p.push w x) z = (Φ.trPens A p z).push (z.R * w) (Φ.tr A x z) :=
  Φ.trPens_append A p (.single w x) z

lemma mass_trPens [Fintype ι] (p : Pens ι W.G.Cut) (z : Z G) :
    (Φ.trPens A p z).mass = z.R * p.mass := by
  simp [Pens.mass,w_trPens,Finset.mul_sum]

lemma nonneg_trPens (hp : p.Nonneg) (z : Z G) : (Φ.trPens A p z).Nonneg :=
  (hp.map _).scale z.R_pos.le

variable {A} [Φ.Basic]

lemma trPens_one (hc : ∀ i, Φ.Core A (p.tgt i)) : Φ.trPens A p 1 = p :=
  Pens.ext (funext fun _ => by rw [w_trPens,Z.R_one,one_mul])
    (funext fun i => (hc i).tr_one)

lemma trPens_eq_scale (hc : ∀ i, W.Clear A (p.tgt i)) (z : Z G) :
    Φ.trPens A p z = p.scale z.R :=
  Pens.ext rfl (funext fun i => (hc i).tr Φ z)

lemma trPens_trPens (hc : ∀ i, Φ.Core A (p.tgt i)) (z y : Z G) :
    Φ.trPens A (Φ.trPens A p z) y = Φ.trPens A p (z * y) :=
  Pens.ext
    (funext fun _ => by rw [w_trPens,w_trPens,w_trPens,Z.R_mul]; ring)
    (funext fun i => (hc i).tr_tr z y)

lemma trPens_trPens_inv (hc : ∀ i, Φ.Core A (p.tgt i)) (z : Z G) :
    Φ.trPens A (Φ.trPens A p z) z⁻¹ = p := by
  rw [Φ.trPens_trPens hc, mul_inv_cancel, Φ.trPens_one hc]

variable {Φ} [Fintype ι]

lemma Core.loss_tr (hx : Φ.Core A x) (hc : ∀ i, Φ.Core A (p.tgt i)) (z : Z G) :
    (Φ.trPens A p z).loss (Φ.tr A x z) = z.R * p.loss x := by
  simp_rw [Pens.loss_eq,w_trPens,tgt_trPens,hx.gap_tr (hc _),
    mul_assoc,Finset.mul_sum]

variable [Scaling Φ]

lemma Code.pObj_tr (hx : Φ.Code A x) (hc : ∀ i, Φ.Core A (p.tgt i)) (z : Z G) (t : ℝ) :
    (W.D A).pObj (Φ.trPens A p z) (z.R * t) (Φ.tr A x z) =
      z.R * (W.D A).pObj p t x := by
  simp [Deg.pObj,hx.deg_tr,hx.core.len_tr,hx.core.loss_tr hc]
  ring

lemma Code.score_tr (hx : Φ.Code A x) (z : Z G) (t : ℝ) :
    (W.D A).score (z.R * t) (Φ.tr A x z) = z.R * (W.D A).score t x := by
  simp [Deg.score,hx.deg_tr,hx.core.len_tr,mul_sub,mul_assoc]

end Penalties

lemma scaling_of_capScaling [W.Metric] (Φ : CoreAction W G) [Φ.Basic] [Φ.CapScaling] :
    Scaling Φ := by
  have H {A x} (h : Φ.Code A x) (z : Z G) :
      W.Reg A (Φ.tr A x z) ∧ W.deg A (Φ.tr A x z) = z.R * W.deg A x := by
    have t : Tendsto (fun u => z.R⁻¹ * u) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (inv_pos.mpr z.R_pos)).mpr tendsto_id
    apply h.bundle.tendsto_cap_sub_iff.mp
    have e := h.bundle.tendsto_cap_sub_iff.mpr ⟨h.reg,rfl⟩
    refine ((e.comp t).const_mul z.R).congr fun u => ?_
    dsimp only [Function.comp_apply]
    rw [mul_sub, ← h.core.cap_tr, mul_inv_cancel_left₀ z.R_pos.ne',
      ← mul_assoc, mul_inv_cancel_left₀ z.R_pos.ne', h.core.len_tr]
  exact ⟨fun h z => (H h z).1, fun h z => (H h z).2⟩

end CoreAction

variable [Fintype ι]

lemma Coh.Neutral.P_tr (Φ : CoreAction W G) [Φ.PScaling] (h : W.Neutral A)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (z : Z G) (t : ℝ) :
    (W.D A).P (Φ.trPens A p z) (z.R * t) = z.R * (W.D A).P p t := by
  have := CoreAction.PScaling.P_tr h (hp.reindex (Fintype.equivFin ι).symm)
    (fun _ => hc _) z t
  rwa [Φ.trPens_reindex, Deg.P_reindex_equiv, Deg.P_reindex_equiv] at this

namespace CoreAction.Code
variable [Φ.PScaling]

lemma clamped_tr (ha : Φ.Code A a) (hb : Φ.Code A b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (W.D A).clamped (Φ.trPens A p z) (z.R * t)
        (Φ.tr A a z) (Φ.tr A b z) (z.R * r) =
      z.R * (W.D A).clamped p t a b r := by
  rw [Deg.clamped, Deg.clamped, ← Φ.trPens_push, ← Φ.trPens_push,
    ← mul_add, Conjectures.Bsd.SeedC08.Coh.Neutral.P_tr Φ ha.neutral ((hp.push hr a).push hr b) ?_,
    ha.core.len_tr, mul_sub, mul_assoc]
  rintro ((i|_)|_)
  · exact hc i
  · exact ha
  · exact hb

variable [W.Metric]

lemma P_tr_Icc (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).P
        (Φ.trPens A p z) (z.R * t) =
      z.R * ((W.D A).restrict (· ∈ Icc a b)).P p t := by
  have hz := ha.bundle.good.tendsto_clamped (ha.tr z).reg (hb.tr z).reg
    ((ha.core.tr_le_tr hb.core z).mpr hab) (nonneg_trPens Φ A hp z) (z.R * t)
  refine tendsto_nhds_unique
    (hz.comp ((tendsto_const_mul_atTop_of_pos z.R_pos).mpr tendsto_id)) ?_
  refine ((ha.bundle.good.tendsto_clamped ha.reg hb.reg hab hp t).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact (ha.clamped_tr hb hp hc z t hr).symm

lemma P_tr_le (hb : Φ.Code A b) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ≤ Φ.tr A b z)).P (Φ.trPens A p z) (z.R * t) =
      z.R * ((W.D A).restrict (· ≤ b)).P p t := by
  simpa [hb.neutral.tr_bot Φ] using
    (hb.neutral.code_bot Φ).P_tr_Icc hb bot_le hp hc z t

lemma P_tr_ge (ha : Φ.Code A a) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (Φ.tr A a z ≤ ·)).P (Φ.trPens A p z) (z.R * t) =
      z.R * ((W.D A).restrict (a ≤ ·)).P p t := by
  have := ha.P_tr_Icc (ha.neutral.code_full Φ) ha.le hp hc z t
  rwa [ha.neutral.tr_full Φ, Coh.restrict_Icc_full, Coh.restrict_Icc_full] at this

lemma cap_tr (hx : Φ.Code A x) (z : Z G) (t : ℝ) :
    W.cap A (Φ.tr A x z) (z.R * t) = z.R * W.cap A x t := by
  simpa only [Coh.cap,Deg.cap_eq_P,Φ.trPens_empty] using
    hx.P_tr_le Pens.empty_nonneg (by simp) z t

lemma H_tr_Icc (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).H (z.R * t) =
      z.R * ((W.D A).restrict (· ∈ Icc a b)).H t := by
  simpa [Φ.trPens_empty] using
    ha.P_tr_Icc hb hab Pens.empty_nonneg (by simp) z (-t)

lemma H_tr_le (hb : Φ.Code A b) (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ≤ Φ.tr A b z)).H (z.R * t) =
      z.R * ((W.D A).restrict (· ≤ b)).H t := by
  simpa [Φ.trPens_empty] using hb.P_tr_le Pens.empty_nonneg (by simp) z (-t)

lemma H_tr_ge (ha : Φ.Code A a) (z : Z G) (t : ℝ) :
    ((W.D A).restrict (Φ.tr A a z ≤ ·)).H (z.R * t) =
      z.R * ((W.D A).restrict (a ≤ ·)).H t := by
  simpa [Φ.trPens_empty] using ha.P_tr_ge Pens.empty_nonneg (by simp) z (-t)

lemma popt_tr_Icc (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (hx : Φ.Code A x)
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).POpt
        (Φ.trPens A p z) (z.R * t) (Φ.tr A x z) ↔
      ((W.D A).restrict (· ∈ Icc a b)).POpt p t x := by
  rw [Deg.POpt, Deg.POpt, ha.P_tr_Icc hb hab hp hc]
  simp only [Deg.reg_restrict, Coh.D_Reg, mem_Icc,
    hx.reg, (hx.tr z).reg, ha.core.tr_le_tr hx.core, hx.core.tr_le_tr hb.core,
    Deg.pObj_restrict, hx.pObj_tr (fun i => (hc i).core),
    mul_right_inj' z.R_pos.ne']

lemma popt_tr_le (hb : Φ.Code A b)
    (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (hx : Φ.Code A x)
    (z : Z G) (t : ℝ) :
    ((W.D A).restrict (· ≤ Φ.tr A b z)).POpt (Φ.trPens A p z) (z.R * t) (Φ.tr A x z) ↔
      ((W.D A).restrict (· ≤ b)).POpt p t x := by
  simpa [hb.neutral.tr_bot Φ] using
    (hb.neutral.code_bot Φ).popt_tr_Icc hb bot_le hp hc hx z t

end CoreAction.Code
end Conjectures.Bsd.SeedC08

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Task --- -/
namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup}

namespace Rotor

 
structure Sections (R : Rotor W G) : Prop where
  le_Γ_iff {T : Kernel W G} {A : W.C.Ob} {X U : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    U ≤ T.Γ R A X ↔ T.Pass R A X U
  clear_Γ {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    W.Clear (T.obj * A) (T.Γ R A X)
  len_Γ {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    len (T.Γ R A X) = T.ρ * W.cap A X T.width
  len_masked {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (M : Profile G) :
    len (T.masked R A X M) = T.ρ * W.cap A X (T.width - M.mass)
  uniform_masked {A : W.C.Ob} {X : W.G.Cut}
    (hX : R.action.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃T : Kernel W G⦄, T.Input R →
        ∀ (M : Profile G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
          gap (T.masked R A X M) (W.cyl T.obj A (T.ker (M + P)) (R.action.tr A X y)) ≤
            T.ρ * P.mass * ε

 
structure SectionFun (R : Rotor W G) : Prop where
  Γ_mono {T : Kernel W G} {A : W.C.Ob} {X Y : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core A Y) (h : X ≤ Y) :
    T.Γ R A X ≤ T.Γ R A Y
  Γ_inf {T : Kernel W G} {A : W.C.Ob} {X Y : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (hY : R.action.Core A Y) :
    T.Γ R A (X ⊓ Y) = T.Γ R A X ⊓ T.Γ R A Y
  Γ_mul_full {T : Kernel W G} {A B : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (hB : W.Neutral B) :
    T.Γ R (A * B) (X * (W.η.ob B).full) = T.Γ R A X * (W.η.ob B).full
  Γ_clear {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : W.Clear A X) :
    T.Γ R A X = (W.η.ob T.obj).full * X
  Γ_comap {T : Kernel W G} {A B : W.C.Ob} {Y : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hA : W.Neutral A)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) :
    T.Γ R A (f.comap Y) = ((W.η.ob T.obj).id * f).comap (T.Γ R B Y)
  map_Γ_le {T : Kernel W G} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) (h : f.map X ≤ Y) :
    ((W.η.ob T.obj).id * f).map (T.Γ R A X) ≤ T.Γ R B Y
  Γ_amplify {T : Kernel W G} {A B : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hB : W.Neutral B) (hBr : 0 < W.r B) :
    (T.amplify B).Γ R A X = (W.η.ob B).full * T.Γ R A X
  map_kernel_Γ_le {T S : Kernel W G} {A : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : (Arr.On (f) (W.η.ob T.obj) (W.η.ob S.obj))) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → f.map (T.ker P) ≤ S.ker P) :
    (f * (W.η.ob A).id).map (T.Γ R A X) ≤ S.Γ R A X
  Γ_eq_kernel_comap {T S : Kernel W G} {A : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : (Arr.On (f) (W.η.ob T.obj) (W.η.ob S.obj))) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → T.ker P = f.comap (S.ker P)) :
    T.Γ R A X = (f * (W.η.ob A).id).comap (S.Γ R A X)

end Rotor
end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace C08

class SectionTheory : Prop where
  capScaling {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : R.action.CapScaling
  scaling {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : Scaling R.action
  sections {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : R.Sections
  sectionFun {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : R.SectionFun

abbrev OptimizerTheory : Prop := Conjectures.Bsd.RadcomC08Spine.OptimizerTheory

instance {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (R : Rotor W G) [R.Law] [HasTapes R] [h : SectionTheory] : R.action.CapScaling := h.capScaling R
instance {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (R : Rotor W G) [R.Law] [HasTapes R] [h : SectionTheory] : Scaling R.action := h.scaling R
instance {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (R : Rotor W G) [R.Law] [HasTapes R] [h : Conjectures.Bsd.RadcomC08Spine.OptimizerTheory] : Optimal R.action := h.optimal R

end C08
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup}
variable [C08.SectionTheory] [W.Core] [W.Scaled]
  {R : Rotor W G} [R.Law] [HasTapes R]
  {A B : W.C.Ob} {X Y U : W.G.Cut}

end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC08.CoreAction.Core
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup}
variable [C08.SectionTheory] [W.Core] [W.Scaled]
  {R : Rotor W G} [R.Law] [HasTapes R]
  {A B : W.C.Ob} {X Y U : W.G.Cut}

theorem uniform_masked (hX : R.action.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃T : Kernel W G⦄, T.Input R →
        ∀ (M : Profile G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
          gap (T.masked R A X M) (W.cyl T.obj A (T.ker (M + P)) (R.action.tr A X y)) ≤
            T.ρ * P.mass * ε :=
  (C08.SectionTheory.sections R).uniform_masked hX hε

end Conjectures.Bsd.SeedC08.CoreAction.Core

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup}
variable [C08.SectionTheory] [W.Core] [W.Scaled]
  {R : Rotor W G} [R.Law] [HasTapes R]
  {A B : W.C.Ob} {X Y U : W.G.Cut}

namespace Kernel.Input

variable {T S : Kernel W G} {f : W.G.Arr}

theorem le_Γ_iff (hT : T.Input R) (hX : R.action.Core A X) :
    U ≤ T.Γ R A X ↔ T.Pass R A X U :=
  (C08.SectionTheory.sections R).le_Γ_iff hT hX

theorem clear_Γ (hT : T.Input R) (hX : R.action.Core A X) :
    W.Clear (T.obj * A) (T.Γ R A X) :=
  (C08.SectionTheory.sections R).clear_Γ hT hX

theorem len_Γ (hT : T.Input R) (hX : R.action.Core A X) :
    len (T.Γ R A X) = T.ρ * W.cap A X T.width :=
  (C08.SectionTheory.sections R).len_Γ hT hX

theorem len_masked (hT : T.Input R) (hX : R.action.Core A X) (M : Profile G) :
    len (T.masked R A X M) = T.ρ * W.cap A X (T.width - M.mass) :=
  (C08.SectionTheory.sections R).len_masked hT hX M

theorem Γ_mono (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core A Y) (h : X ≤ Y) :
    T.Γ R A X ≤ T.Γ R A Y :=
  (C08.SectionTheory.sectionFun R).Γ_mono hT hX hY h

theorem Γ_inf (hT : T.Input R) (hX : R.action.Core A X) (hY : R.action.Core A Y) :
    T.Γ R A (X ⊓ Y) = T.Γ R A X ⊓ T.Γ R A Y :=
  (C08.SectionTheory.sectionFun R).Γ_inf hT hX hY

theorem Γ_mul_full (hT : T.Input R) (hX : R.action.Core A X) (hB : W.Neutral B) :
    T.Γ R (A * B) (X * (W.η.ob B).full) = T.Γ R A X * (W.η.ob B).full :=
  (C08.SectionTheory.sectionFun R).Γ_mul_full hT hX hB

theorem Γ_clear (hT : T.Input R) (hX : W.Clear A X) :
    T.Γ R A X = (W.η.ob T.obj).full * X :=
  (C08.SectionTheory.sectionFun R).Γ_clear hT hX

theorem Γ_comap (hT : T.Input R) (hA : W.Neutral A)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) :
    T.Γ R A (f.comap Y) = ((W.η.ob T.obj).id * f).comap (T.Γ R B Y) :=
  (C08.SectionTheory.sectionFun R).Γ_comap hT hA hY hf

theorem map_Γ_le (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) (h : f.map X ≤ Y) :
    ((W.η.ob T.obj).id * f).map (T.Γ R A X) ≤ T.Γ R B Y :=
  (C08.SectionTheory.sectionFun R).map_Γ_le hT hX hY hf h

theorem Γ_amplify (hT : T.Input R) (hX : R.action.Core A X)
    (hB : W.Neutral B) (hBr : 0 < W.r B) :
    (T.amplify B).Γ R A X = (W.η.ob B).full * T.Γ R A X :=
  (C08.SectionTheory.sectionFun R).Γ_amplify hT hX hB hBr

theorem map_kernel_Γ_le (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : (Arr.On (f) (W.η.ob T.obj) (W.η.ob S.obj))) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → f.map (T.ker P) ≤ S.ker P) :
    (f * (W.η.ob A).id).map (T.Γ R A X) ≤ S.Γ R A X :=
  (C08.SectionTheory.sectionFun R).map_kernel_Γ_le hT hS hX hf hδ hker

theorem Γ_eq_kernel_comap (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : (Arr.On (f) (W.η.ob T.obj) (W.η.ob S.obj))) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → T.ker P = f.comap (S.ker P)) :
    T.Γ R A X = (f * (W.η.ob A).id).comap (S.Γ R A X) :=
  (C08.SectionTheory.sectionFun R).Γ_eq_kernel_comap hT hS hX hf hδ hker

theorem pass_Γ (hT : T.Input R) (hX : R.action.Core A X) :
    T.Pass R A X (T.Γ R A X) :=
  (hT.le_Γ_iff hX).mp le_rfl

theorem Γ_le (hT : T.Input R) (hX : R.action.Core A X) :
    T.Γ R A X ≤ (W.η.ob (T.obj * A)).full :=
  (hT.pass_Γ hX).le

end Kernel.Input
end Conjectures.Bsd.RadcomC08Spine

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Construct --- -/
namespace Conjectures.Bsd.SeedC03.C08.Construct
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Kernel

variable [CoreTheory] [TensorPressureTheory]
  {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
  {R : Rotor W G} [R.Law]
  {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}

section Solve

variable (hT : T.Input R) (hX : R.action.Core A X)
include hT hX

omit [TensorPressureTheory] [W.Scaled] in
private lemma limit_core {U p} (h : Greedy.Limit (T.Paid R A X) U p) :
    R.action.Core (T.obj * A) U :=
  h.ind (P := fun u _ => R.action.Core (T.obj * A) u)
    ((R.action.isClosed_core _).preimage continuous_fst)
    (fun _ _ h => h.core hT hX)

private lemma setup (z : Z G) :
    Greedy.Setup (Ob.full (W.η.ob (T.obj * A))) (T.Paid R A X) (T.Pass R A X)
      (T.ρ * (W.cap A (R.action.tr A X z) (z.R * T.width) / z.R)) where
  full := .full
  meet := .meet
  le h := (h.core hT hX).le
  nonneg h := h.nonneg hT
  lower h := h.lower hT hX z
  pass_bot := .bot hT
  pass_le h := h.le
  upper h k := k.upper hT hX (limit_core hT hX h) z
  pass {u Y} k hk l hy f := by
    refine ⟨l,fun ε hε => ?_⟩
    let η := ε / (2 * k)
    have hη : 0 < η := by unfold η; positivity
    have e : η * (2 * k) = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨δ,d,h⟩ := exists_allowed hX hη
    obtain ⟨δ',d',h'⟩ := hy.leak η hη
    refine ⟨min δ δ', lt_min d d', fun P y t => ?_⟩
    rw [← e]
    linear_combination f (.test (h (t.mono (min_le_left ..)))) +
      k * h' (t.mono (min_le_right ..))

private lemma solve (z : Z G) :
    (∀ U, U ≤ T.Γ R A X ↔ T.Pass R A X U) ∧
    len (T.Γ R A X) = T.ρ * (W.cap A (R.action.tr A X z) (z.R * T.width) / z.R) ∧
    Greedy.Limit (T.Paid R A X) (T.Γ R A X) 0 ∧
    ∀ ⦃U p⦄, T.Paid R A X U p → gap (T.Γ R A X) U ≤ p := by
  obtain ⟨x,hx,great,len,lim,leak⟩ := (setup hT hX z).solve
  have e (U) : U ≤ x ↔ T.Pass R A X U := ⟨hx.of_le,great U⟩
  rw [T.Γ_eq_of_greatest R e]
  exact ⟨e,len,lim,leak⟩

private lemma pass : T.Pass R A X (T.Γ R A X) :=
  ((solve hT hX 1).1 _).mp le_rfl

private lemma core : R.action.Core (T.obj * A) (T.Γ R A X) :=
  limit_core hT hX (solve hT hX 1).2.2.1

private lemma clear : W.Clear (T.obj * A) (T.Γ R A X) :=
  (core hT hX).clear fun z => eq_of_len_eq
    (((solve hT hX 1).1 _).mpr ((pass hT hX).tr hT hX (core hT hX) z))
    ((core hT hX).len_tr z)

private lemma length : len (T.Γ R A X) = T.ρ * W.cap A X T.width := by
  simpa [hX.tr_one] using (solve hT hX 1).2.1

private lemma length_mask [Scaling R.action] (M : Profile G) :
    len (T.masked R A X M) = T.ρ * W.cap A X (T.width - M.mass) := by
  apply le_antisymm
  · simpa [hX.tr_one, masked] using
      (pass hT hX).upper_mask hT hX (core hT hX) M 1
  · let H := T.ρ * W.cap A X (T.width - M.mass)
    have k := (solve hT hX 1).2.2.1.ind
      (P := fun u p => H ≤ len (u ⊓ T.ker M * (Ob.full (W.η.ob (A)))) + p)
      (isClosed_le continuous_const
        ((continuous_fst.inf continuous_const).len.add continuous_snd))
      (fun _ _ h => by simpa [H,hX.tr_one] using h.lower_mask hT hX 1 M)
    rwa [add_zero] at k

end Solve

private lemma uniform (hX : R.action.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃T : Kernel W G⦄, T.Input R →
      ∀ (M : Profile G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
        gap (T.masked R A X M) (W.cyl T.obj A (T.ker (M + P)) (R.action.tr A X y)) ≤
          T.ρ * P.mass * ε := by
  obtain ⟨δ,d,h⟩ := exists_allowed hX hε
  refine ⟨δ,d,fun T hT M P y t => ?_⟩
  have c := (core hT hX).inf ((hT.core M).mul (hX.neutral.core_full _))
  have a := (hT.collapse M P).cyl (hX.tr y).collapse_tr
  refine a.gap_le c.visible (Eventually.of_forall fun n => ?_)
  have leak := (solve hT hX 1).2.2.2 (.test (h (t.rt (Z.tau (-n)))))
  rw [Profile.mass_rt] at leak
  rw [hX.tr_tr, Coh.cyl_inf_left (hT.ker_le _) (hT.ker_le _) (hX.tr _).le, masked,
    inf_comm (T.Γ R A X)]
  apply (gap_inf_le ..).trans
  rw [gap_of_le (show T.ker M * (Ob.full (W.η.ob (A))) ≤ W.cyl _ _ _ _ from le_sup_left), zero_add]
  exact leak

variable (R) [HasTapes R]

lemma capScaling : R.action.CapScaling where
  cap_tr hX z t := by
    rcases le_total t 0 with ht|ht
    · rw [hX.neutral.cap_nonpos _ (mul_nonpos_of_nonneg_of_nonpos z.R_pos.le ht),
        hX.neutral.cap_nonpos _ ht, mul_zero]
    have hT := R.tape_input t
    have e := (solve hT hX z).2.1
    rw [length hT hX, R.tape_width_of_nonneg ht, R.tape_ρ, one_mul, one_mul] at e
    rw [e, mul_div_cancel₀ _ z.R_pos.ne']

lemma scaling : Scaling R.action := by
  let := capScaling R
  exact R.action.scaling_of_capScaling

lemma sections : R.Sections := by
  let := scaling R
  exact {
    le_Γ_iff hT hX := (solve hT hX 1).1 _
    clear_Γ := clear
    len_Γ := length
    len_masked hT hX := length_mask hT hX
    uniform_masked := uniform }

end Conjectures.Bsd.SeedC03.C08.Construct

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.FocusTr --- -/
namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Metric] {G : QGroup}

namespace CoreAction.Code
variable {Φ : CoreAction W G} [Φ.PScaling] {A : W.C.Ob} {a b : W.G.Cut}

private lemma scale {S T : W.C.Ob} (hS : W.Bundle S) (hT : W.Bundle T)
    (z : Z G) (e : ∀ t, (W.D T).H (z.R * t) = z.R * (W.D S).H t) :
    W.slope T = (W.slope S).dilate z.R := by
  refine SLaw.call_ext fun t => ?_
  rw [← mul_inv_cancel_left₀ z.R_pos.ne' t, SLaw.call_dilate _ z.R_pos.le,
    hS.slope_call, hT.slope_call, e]

lemma slope_tr_cell (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b) (z : Z G) :
    W.slope (W.cell A (Φ.tr A a z) (Φ.tr A b z)) =
      (W.slope (W.cell A a b)).dilate z.R := by
  have l := (ha.core.tr_le_tr hb.core z).mpr hab
  refine scale (ha.reg.cell hb.reg hab) ((ha.tr z).reg.cell (hb.tr z).reg l) z fun t => ?_
  rw [(ha.tr z).reg.H_cell (hb.tr z).reg l, ha.reg.H_cell hb.reg hab,
    ha.H_tr_Icc hb hab, ha.score_tr, mul_sub]

lemma slope_tr_pre (ha : Φ.Code A a) (z : Z G) :
    W.slope (W.pre A (Φ.tr A a z)) =
      (W.slope (W.pre A a)).dilate z.R := by
  refine scale ha.reg.bundle_pre (ha.tr z).reg.bundle_pre z fun t => ?_
  rw [(ha.tr z).reg.H_pre, ha.reg.H_pre, ha.H_tr_le]

lemma slope_tr_post (ha : Φ.Code A a) (z : Z G) :
    W.slope (W.post A (Φ.tr A a z)) =
      (W.slope (W.post A a)).dilate z.R := by
  refine scale ha.reg.bundle_post (ha.tr z).reg.bundle_post z fun t => ?_
  rw [(ha.tr z).reg.H_post, ha.reg.H_post, ha.H_tr_ge, ha.score_tr, mul_sub]

end CoreAction.Code
end Conjectures.Bsd.SeedC08

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter

namespace Kernel.GoodFocus

variable {W : Coh} {G : QGroup} {A : W.C.Ob} {a b : W.G.Cut}
variable [W.Strict] [W.Metric] {R : Rotor W G} [R.KernelRules] [R.action.PScaling]
  {T : Kernel W G} {F : Profile G} {z : Z G} {M : W.G.Cut} {ε : ℝ}

lemma tr (h : T.GoodFocus F z M ε) (hT : T.Input R)
    (hM : R.action.Core T.obj M) (u : Z G) :
    T.GoodFocus (F.rt u) (z * u) (R.action.tr T.obj M u) ε := by
  have a : R.action.Code T.obj M := ⟨hM,h.mask⟩
  have b : R.action.Code T.obj (T.ker F) := ⟨hT.core F,h.reg⟩
  have c := a.inf b
  have hu := u.R_pos
  refine {
    lsc := h.lsc.rt u
    thin := h.thin.rt u
    mass_pos := by rw [Profile.mass_rt]; exact h.mass_pos
    mass_le := by rw [Profile.mass_rt]; exact h.mass_le
    comass_pos := by rw [Profile.comass_rt]; exact mul_pos hu h.comass_pos
    comass_le := ?_
    comass_close := ?_
    reg := by rw [← hT.tr_ker]; exact (b.tr u).reg
    mask := (a.tr u).reg
    rank := ?_
    cost := ?_
    objective := ?_
    dev := ?_ }

  · rw [Profile.comass_rt,Z.R_mul]
    linear_combination u.R * h.comass_le
  · rw [Profile.comass_rt,Z.R_mul,Profile.mass_rt,mul_comm z.R u.R,
      mul_assoc u.R, ← mul_sub, abs_mul, abs_of_pos hu]
    linear_combination u.R * h.comass_close
  · rw [← hT.tr_ker, ← hM.tr_inf b.core, c.core.len_tr, hM.len_tr, Profile.mass_rt]
    exact h.rank
  · rw [a.deg_tr, Z.R_mul, Profile.mass_rt]
    linear_combination u.R * h.cost
  · rw [← hT.tr_ker, ← hM.tr_inf b.core, c.core.len_tr, c.deg_tr, Z.R_mul,
      Profile.mass_rt, Profile.comass_rt]
    linear_combination u.R * h.objective
  · rw [← hT.tr_ker, ← hM.tr_inf b.core, c.slope_tr_cell a inf_le_left, hM.len_tr,
      Z.R_mul,mul_comm z.R u.R,mul_assoc u.R,SLaw.dev_dilate,abs_of_pos hu,Profile.mass_rt]
    linear_combination u.R * h.dev

lemma tr_full (h : T.GoodFocus F z (W.η.ob T.obj).full ε)
    (hT : T.Input R) (u : Z G) :
    T.GoodFocus (F.rt u) (z * u) (W.η.ob T.obj).full ε := by
  have := h.tr hT (hT.neutral.core_full _) u
  rwa [hT.neutral.tr_full R.action] at this

lemma tr_one (h : T.GoodFocus F 1 (W.η.ob T.obj).full ε)
    (hT : T.Input R) (u : Z G) :
    T.GoodFocus (F.rt u) u (W.η.ob T.obj).full ε := by
  simpa using h.tr_full hT u

end Kernel.GoodFocus
end Conjectures.Bsd.RadcomC08Spine

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Fun --- -/
namespace Conjectures.Bsd.SeedC03.C08
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Kernel
open Construct (sections)

variable [CoreTheory] [TensorPressureTheory]

section
variable {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
  {R : Rotor W G} [R.Law] [HasTapes R]
  {T S : Kernel W G} {A B : W.C.Ob} {X Y U : W.G.Cut} {f : W.G.Arr}

private lemma Γpass (hT : T.Input R) (hX : R.action.Core A X) :
    T.Pass R A X (T.Γ R A X) :=
  ((sections R).le_Γ_iff hT hX).mp le_rfl

private lemma leak (hT : T.Input R) (hX : R.action.Core A X)
    {c : ℝ} (hc : 0 ≤ c) {r : ℝ} (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap (T.Γ R A X) (W.cyl (Kernel.obj T) (A) (Kernel.ker T P) (R.action.tr (A) (X) (y))) * c ≤ r * P.mass * ε := by
  have p := hT.ρ_pos
  have pos : 0 < T.ρ * (c + 1) := by positivity
  obtain ⟨δ,d,l⟩ := (Γpass hT hX).leak (r * ε / (T.ρ * (c+1))) (by positivity)
  refine ⟨δ,d,fun P y t => ?_⟩
  linear_combination
    (c+1) * l t + HeckeWeil.AR.gap_nonneg (T.Γ R A X) (W.cyl (Kernel.obj T) (A) (Kernel.ker T P) (R.action.tr (A) (X) (y))) +
    P.mass * div_mul_cancel₀ (r * ε) pos.ne'

private lemma map_bound (hT : T.Input R) (hX : R.action.Core A X)
    (hS : S.Input R) (hY : R.action.Core B Y)
    (hf : (Arr.On (f) (W.η.ob (T.obj * A)) (W.η.ob (S.obj * B)))) {δ : ℝ} (hδ : 0 < δ)
    (e : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      (W.cyl (Kernel.obj T) (A) (Kernel.ker T P) (R.action.tr (A) (X) (y))) ≤ f.comap (W.cyl (Kernel.obj S) (B) (Kernel.ker S P) (R.action.tr (B) (Y) (y)))) :
    f.map (T.Γ R A X) ≤ S.Γ R B Y := by
  refine ((sections R).le_Γ_iff hS hY).mpr ⟨?_,fun ε hε => ?_⟩
  · rw [← hf.tgt]
    exact f.map_le_full _
  obtain ⟨δ',d,l⟩ := leak hT hX zero_le_one hS.ρ_pos ε hε
  refine ⟨min δ δ', lt_min hδ d, fun P y t => ?_⟩
  rw [Arr.gap_map _ (by rw [hf.src]; exact (Γpass hT hX).le)]
  apply (gap_anti_right _ (e (t.mono (min_le_left ..)))).trans
  simpa using l (t.mono (min_le_right ..))

private lemma comap_eq (hT : T.Input R) (hX : R.action.Core A X)
    (hS : S.Input R) (hY : R.action.Core B Y)
    (hf : (Arr.On (f) (W.η.ob (T.obj * A)) (W.η.ob (S.obj * B)))) {δ : ℝ} (hδ : 0 < δ)
    (e : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      (W.cyl (Kernel.obj T) (A) (Kernel.ker T P) (R.action.tr (A) (X) (y))) = f.comap (W.cyl (Kernel.obj S) (B) (Kernel.ker S P) (R.action.tr (B) (Y) (y)))) :
    T.Γ R A X = f.comap (S.Γ R B Y) := by
  apply le_antisymm
  · exact (Arr.map_le_iff_le_comap (by rw [hf.src]; exact (Γpass hT hX).le)).mp
      (map_bound hT hX hS hY hf hδ fun _ _ t => (e t).le)
  refine ((sections R).le_Γ_iff hT hX).mpr ⟨?_,fun ε hε => ?_⟩
  · rw [← hf.src]
    exact f.comap_le_full _
  obtain ⟨δ',d,l⟩ := leak hS hY zero_le_one hT.ρ_pos ε hε
  refine ⟨min δ δ', lt_min hδ d, fun P y t => ?_⟩
  rw [e (t.mono (min_le_left ..))]
  apply (f.gap_comap_le ..).trans
  simpa using l (t.mono (min_le_right ..))

private lemma Γmono (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core A Y) (l : X ≤ Y) : T.Γ R A X ≤ T.Γ R A Y := by
  have p := Γpass hT hX
  refine ((sections R).le_Γ_iff hT hY).mpr ⟨p.le,fun ε hε => ?_⟩
  obtain ⟨δ,d,h⟩ := p.leak ε hε
  exact ⟨δ,d,fun P y t => (gap_anti_right _
    (Coh.cyl_mono _ _ le_rfl ((hX.tr_le_tr hY y).mpr l))).trans (h t)⟩

private lemma Γcomap (hT : T.Input R) (hA : W.Neutral A)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) :
    T.Γ R A (f.comap Y) = ((W.η.ob T.obj).id * f).comap (T.Γ R B Y) := by
  refine comap_eq hT (hY.comap hf hA) hT hY ?_ one_pos fun P y _ => ?_
  · rw [W.η.ob_mulT, W.η.ob_mulT]
    exact Arr.On.mul (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hf.on
  rw [hY.tr_comap hf hA, Coh.cyl, Coh.cyl, ← hf.on.src, ← hf.on.tgt,
    Arr.comap_id_mul_cross (hT.ker_le _) (by rw [hf.on.tgt]; exact (hY.tr y).le)]

private lemma Γinf (hT : T.Input R)
    (hX : R.action.Core A X) (hY : R.action.Core A Y) :
    T.Γ R A (X ⊓ Y) = T.Γ R A X ⊓ T.Γ R A Y := by
  have i := hX.inf hY
  refine le_antisymm (le_inf (Γmono hT i hX inf_le_left)
    (Γmono hT i hY inf_le_right)) ?_
  have p := Γpass hT hX
  refine ((sections R).le_Γ_iff hT i).mpr ⟨inf_le_left.trans p.le,fun ε hε => ?_⟩
  obtain ⟨δ,d,h⟩ := p.leak _ (half_pos hε)
  obtain ⟨δ',d',h'⟩ := (Γpass hT hY).leak _ (half_pos hε)
  refine ⟨min δ δ',lt_min d d',fun P y t => ?_⟩
  rw [hX.tr_inf hY, Coh.cyl_inf_right (hT.ker_le _) (hX.tr _).le (hY.tr _).le]
  apply (gap_inf_le ..).trans
  linear_combination h (t.mono (min_le_left ..)) + h' (t.mono (min_le_right ..))

private lemma Γclear (hT : T.Input R) (hX : W.Clear A X) :
    T.Γ R A X = (Ob.full (W.η.ob (T.obj))) * X := by
  have c := hX.core R.action
  have l : (Ob.full (W.η.ob (T.obj))) * X ≤ T.Γ R A X := by
    refine ((sections R).le_Γ_iff hT c).mpr
      ⟨?_,fun ε hε => ⟨1,one_pos,fun P y _ => ?_⟩⟩
    · rw [W.η.ob_mulT]; exact Cut.mul_le_full le_rfl c.le
    · rw [hX.tr R.action, Coh.cyl, Ob.cross, gap_of_le le_sup_right]
      exact mul_nonneg (mul_nonneg hT.ρ_pos.le P.mass_nonneg) hε.le
  symm
  apply eq_of_len_eq l
  apply le_antisymm (len_mono l)
  rw [(sections R).len_Γ hT c, Cut.len_mul le_rfl c.le,
    show len (Ob.full (W.η.ob (T.obj))) = W.r T.obj from rfl, hT.rank, mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.neutral.cap_le_mul X hT.width_nonneg) hT.ρ_pos.le

private lemma Γamp (hT : T.Input R) (hX : R.action.Core A X)
    (hB : W.Neutral B) (b : 0 < W.r B) :
    (T.amplify B).Γ R A X = (Ob.full (W.η.ob (B))) * T.Γ R A X := by
  have hS := hT.amplify hB b
  have p := Γpass hT hX
  symm
  refine eq_of_len_eq (((sections R).le_Γ_iff hS hX).mpr (p.amplify B)) ?_
  rw [(sections R).len_Γ hS hX, Cut.len_mul le_rfl p.le, (sections R).len_Γ hT hX,
    ← mul_assoc]
  rfl

private lemma Γmul (hT : T.Input R) (hX : R.action.Core A X) (hB : W.Neutral B) :
    T.Γ R (A * B) (X * (Ob.full (W.η.ob (B)))) = T.Γ R A X * (Ob.full (W.η.ob (B))) := by
  have p := Γpass hT hX
  have e := hB.core_full R.action
  symm
  apply eq_of_len_eq
  · refine ((sections R).le_Γ_iff hT (hX.mul e)).mpr ⟨?_,fun ε hε => ?_⟩
    · rw [← mul_assoc, W.η.ob_mulT]
      exact Cut.mul_le_full p.le le_rfl
    obtain ⟨δ,d,h⟩ := leak hT hX (Cut.len_nonneg (Ob.full (W.η.ob (B)))) hT.ρ_pos ε hε
    refine ⟨δ,d,fun P y t => ?_⟩
    have eq : (W.cyl (Kernel.obj T) (A * B) (Kernel.ker T P) (R.action.tr (A * B) (X * (Ob.full (W.η.ob (B)))) (y))) = (W.cyl (Kernel.obj T) (A) (Kernel.ker T P) (R.action.tr (A) (X) (y))) * (Ob.full (W.η.ob (B))) := by
      rw [hX.tr_mul e, hB.tr_full R.action, Coh.cyl, Coh.cyl, Ob.cross, Ob.cross,
        W.η.ob_mulT, Ob.full_mul, Cut.sup_mul_cut, mul_assoc, mul_assoc]
    rw [eq, Cut.gap_mul_right p.le (Coh.cyl_le (hT.ker_le _) (hX.tr _).le) le_rfl]
    exact h t
  · rw [(sections R).len_Γ hT (hX.mul e), Cut.len_mul p.le le_rfl,
      (sections R).len_Γ hT hX,
      (hX.bundle.facts_mul_full hB.bundle hX.le).cap_neutral hB,
      mul_comm (W.r B), ← mul_assoc]
    rfl

private lemma sectionFun (R : Rotor W G) [R.Law] [HasTapes R] : R.SectionFun where
  Γ_mono := Γmono
  Γ_inf := Γinf
  Γ_mul_full := Γmul
  Γ_clear := Γclear
  Γ_comap := Γcomap
  Γ_amplify := Γamp
  map_Γ_le hT hX hY hf h := by
    rw [Arr.map_le_iff_le_comap (by
      rw [Arr.src_mul, Ob.src_id, hf.on.src, ← W.η.ob_mulT]
      exact (Γpass hT hX).le), ← Γcomap hT hX.neutral hY hf]
    apply Γmono hT hX (hY.comap hf hX.neutral)
    exact (Arr.map_le_iff_le_comap (by rw [hf.on.src]; exact hX.le)).mp h
  map_kernel_Γ_le hT hS hX hf δ hδ hker := by
    refine map_bound hT hX hS hX ?_ hδ fun P y t => ?_
    · rw [W.η.ob_mulT, W.η.ob_mulT]
      exact hf.mul (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    rw [Coh.cyl, Coh.cyl, ← hf.tgt,
      Arr.comap_mul_id_cross (by rw [hf.tgt]; exact hS.ker_le _) (hX.tr _).le, hf.src]
    exact Ob.cross_mono _ _
      ((Arr.map_le_iff_le_comap (by rw [hf.src]; exact hT.ker_le _)).mp (hker t)) le_rfl
  Γ_eq_kernel_comap hT hS hX hf δ hδ hker := by
    refine comap_eq hT hX hS hX ?_ hδ fun P y t => ?_
    · rw [W.η.ob_mulT, W.η.ob_mulT]
      exact hf.mul (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    rw [Coh.cyl, Coh.cyl, ← hf.tgt,
      Arr.comap_mul_id_cross (by rw [hf.tgt]; exact hS.ker_le _) (hX.tr _).le,
      hf.src, hker t]

end

theorem sectionTheory : SectionTheory where
  capScaling := Construct.capScaling
  scaling := Construct.scaling
  sections := sections
  sectionFun := sectionFun

end Conjectures.Bsd.SeedC03.C08

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.MeshAPI --- -/
namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR C09.SoftHard Finset

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G}
  {A : W.C.Ob} {X : W.G.Cut} {ι : Type*}

namespace CoreAction

variable [Φ.Basic] [W.Metric] {Y : ι → W.G.Cut}

lemma Core.meets (h : Φ.Core A X) (k : ∀ i, Φ.Core A (Y i)) :
    Φ.Core A (meets X Y) :=
  pred_meets (Φ.isClosed_core A) h (fun i _ hz => hz.inf (k i))

lemma Core.tr_meets (h : Φ.Core A X) (k : ∀ i, Φ.Core A (Y i)) (z : Z G) :
    Φ.tr A (Conjectures.Bsd.SeedC03.meets X Y) z = Conjectures.Bsd.SeedC03.meets (Φ.tr A X z) (fun i => Φ.tr A (Y i) z) := by
  cases isEmpty_or_nonempty ι
  · simp
  · rw [meets_eq,meets_eq,h.tr_inf (core_iInf k),tr_iInf k]

lemma Code.meets [Finite ι] (h : Φ.Code A X) (k : ∀ i, Φ.Code A (Y i)) :
    Φ.Code A (meets X Y) :=
  pred_meets_finite h (fun i _ hz => hz.inf (k i))

end CoreAction

lemma C09.SoftHard.ten_eq_mul_rest [Fintype ι] {T : ι → W.C.Ob}
    (ha : Pairwise (fun i j => (T i).Apart (T j))) (i : ι) :
    univ.ten T = T i * rest T i := by
  classical
  have e : insert i (univ.filter (· ≠ i)) = univ := by ext j; simp; tauto
  unfold rest
  exact (congrArg (fun s => s.ten T) e.symm).trans
    (ten_insert (by simp) fun _ _ _ _ h => (ha h).commute)

namespace CoreAction
variable [Φ.Basic] [W.Core] [Fintype ι]
  {T : ι → W.C.Ob} {C J : ι → W.G.Cut}

private lemma slot (hj : ∀ i, Φ.Core (T i) (J i))
    (ha : Pairwise (fun i j => (T i).Apart (T j))) (i : ι) :
    Φ.Core (univ.ten T) (J i * (W.η.ob (rest T i)).full) := by
  rw [Conjectures.Bsd.SeedC08.C09.SoftHard.ten_eq_mul_rest ha i]
  exact (hj i).mul ((Coh.neutral_ten (fun i _ => (hj i).neutral)).core_full Φ)

lemma Core.hard (hx : Φ.Core A X) (hc : ∀ i, Φ.Core A (C i))
    (hj : ∀ i, Φ.Core (T i) (J i)) (ha : Pairwise (fun i j => (T i).Apart (T j))) :
    Φ.Core (A * univ.ten T) (hard A C T J X) :=
  (hx.mul ((Coh.neutral_ten (fun i _ => (hj i).neutral)).core_full Φ)).meets
    (fun i => (hc i).cyl (slot hj ha i))

lemma Core.tr_hard (hx : Φ.Core A X) (hc : ∀ i, Φ.Core A (C i))
    (hj : ∀ i, Φ.Core (T i) (J i)) (ha : Pairwise (fun i j => (T i).Apart (T j))) (z : Z G) :
    Φ.tr (A * univ.ten T) (C09.SoftHard.hard A C T J X) z =
      C09.SoftHard.hard A (fun i => Φ.tr A (C i) z) T (fun i => Φ.tr (T i) (J i) z) (Φ.tr A X z) := by
  have n : W.Neutral (univ.ten T) := Coh.neutral_ten (fun i _ => (hj i).neutral)
  have f := n.core_full Φ
  unfold C09.SoftHard.hard
  rw [(hx.mul f).tr_meets (fun i => (hc i).cyl (slot hj ha i)), hx.tr_mul f, n.tr_full Φ]
  refine congrArg _ (funext fun i => ?_)
  rw [(hc i).tr_cyl (slot hj ha i)]
  have m : W.Neutral (rest T i) := Coh.neutral_ten (fun i _ => (hj i).neutral)
  rw [Conjectures.Bsd.SeedC08.C09.SoftHard.ten_eq_mul_rest ha i,(hj i).tr_mul (m.core_full Φ),m.tr_full Φ]

end CoreAction
end Conjectures.Bsd.SeedC08

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter

namespace Pens
open Finset
variable {ι : Type*} {L M : Type*} (p : Pens ι L) {n : ℕ}

 
noncomputable def refine (n : ℕ) : Pens (ι × Fin n) L :=
  ⟨fun i => p.w i.1 / n, fun i => p.tgt i.1⟩

@[simp] public lemma w_refine (i) : (p.refine n).w i = p.w i.1 / n := rfl
@[simp] public lemma tgt_refine (i) : (p.refine n).tgt i = p.tgt i.1 := rfl

lemma map_refine (n : ℕ) (f : L → M) :
    (p.refine n).map f = (p.map f).refine n := rfl

lemma scale_refine (n : ℕ) (c : ℝ) :
    (p.refine n).scale c = (p.scale c).refine n :=
  Pens.ext (funext fun _ => by simp [mul_div_assoc]) rfl

lemma Nonneg.refine {p : Pens ι L} (hp : p.Nonneg) (n : ℕ) :
    (p.refine n).Nonneg := fun i => div_nonneg (hp i.1) (by positivity)

variable [Fintype ι]

lemma Nonneg.w_le_mass {p : Pens ι L} (hp : p.Nonneg) (i) :
    p.w i ≤ p.mass :=
  single_le_sum (f := p.w) (fun j _ => hp j) (mem_univ i)

lemma Nonneg.w_refine_le {p : Pens ι L} (hp : p.Nonneg) (n : ℕ) (i) :
    (p.refine n).w i ≤ p.mass / n :=
  div_le_div_of_nonneg_right (hp.w_le_mass i.1) (by positivity)

lemma mass_refine (hn : 0 < n) : (p.refine n).mass = p.mass := by
  simp [mass,Fintype.sum_prod_type, mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

lemma loss_refine [ValLat L] (hn : 0 < n) (X : L) :
    (p.refine n).loss X = p.loss X := by
  simp [loss_eq,Fintype.sum_prod_type,← mul_assoc,
    mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

end Pens

namespace Deg
variable {ι : Type*} {L : Type*} [ValLat L] (D : Deg L ℝ) [Fintype ι] (p : Pens ι L) {n : ℕ}

lemma pObj_refine (hn : 0 < n) (t : ℝ) (X : L) :
    D.pObj (p.refine n) t X = D.pObj p t X := by rw [pObj,pObj,p.loss_refine hn]

lemma P_refine (hn : 0 < n) (t : ℝ) :
    D.P (p.refine n) t = D.P p t :=
  P_congr (fun _ => .rfl) (fun X _ => D.pObj_refine p hn t X)

end Deg

namespace C09.SoftHard
open Filter Topology

 
lemma eventually_error_le (R K L : ℝ) (F : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ F, error m t (L/n) R K L ≤ ε ∧ R * (L/n) * L ≤ ε ∧
        (K + (1 + max t 0)*R)*(L/n)*L ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (R*L)).eventually
    (gt_mem_nhds hε)] with m hm
  refine (eventually_all_finset F).mpr fun t _ => ?_
  have h := tendsto_const_div_atTop_nhds_zero_nat L
  have g : Tendsto (fun n : ℕ => (K + (1 + max t 0)*R)*(L/n)*L) atTop (𝓝 0) := by
    simpa using (h.const_mul (K + (1 + max t 0)*R)).mul_const L
  have l : Tendsto (fun n : ℕ => R * (L/n) * L) atTop (𝓝 0) := by
    simpa using (h.const_mul R).mul_const L
  have e : Tendsto (fun n : ℕ => error m t (L/n) R K L) atTop (𝓝 (R*L/m)) := by
    simpa [error] using (g.add_const (R*L/m)).add (h.const_mul (R*m))
  exact (e.eventually (ge_mem_nhds hm)).and ((l.eventually (ge_mem_nhds hε)).and
    (g.eventually (ge_mem_nhds hε)))

end C09.SoftHard
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology

namespace Deg.Good
variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
  [MetricSpace L] [DistRank L] [IicComplete L]
  {D : Deg L ℝ} (h : D.Good)
include h

lemma usc_cap : UpperSemicontinuous fun p : L × ℝ => D.cap p.1 p.2 := by
  simp_rw [cap_eq_P]
  exact h.closedLaw.usc_P_le (fun _ => ⟨_,h.bot,bot_le⟩)
    (fun _ => Pens.empty_nonneg) continuous_const continuous_fst continuous_snd

lemma tendsto_cap {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → ℝ} {x : L} {t : ℝ}
    (tx : Tendsto f l (𝓝 x)) (le : ∀ᶠ i in l, x ≤ f i) (tt : Tendsto g l (𝓝 t)) :
    Tendsto (fun i => D.cap (f i) (g i)) l (𝓝 (D.cap x t)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [((h.continuous_cap x).continuousAt.tendsto.comp tt).eventually
      (lt_mem_nhds hb), le] with i hb le
    exact hb.trans_le (h.cap_mono le _)
  · intro b hb
    exact (tx.prodMk_nhds tt).eventually (h.usc_cap (x,t) b hb)

end Deg.Good

namespace Coh
variable {W : Coh} {A B : W.C.Ob} {f : W.G.Arr} {x y z : W.G.Cut}

section
variable [W.Metric]

lemma Bundle.usc_cap (hA : W.Bundle A) :
    UpperSemicontinuous fun p : W.G.Cut × ℝ => W.cap A p.1 p.2 :=
  hA.good.usc_cap

lemma Bundle.tendsto_cap (hA : W.Bundle A) {ι : Type*} {l : Filter ι}
    {p : ι → W.G.Cut} {g : ι → ℝ} {t : ℝ}
    (tx : Tendsto p l (𝓝 x)) (le : ∀ᶠ i in l, x ≤ p i) (tt : Tendsto g l (𝓝 t)) :
    Tendsto (fun i => W.cap A (p i) (g i)) l (𝓝 (W.cap A x t)) :=
  hA.good.tendsto_cap tx le tt

namespace Integral
variable (h : W.Integral A B f)
include h

lemma cap_supermod (x y : W.G.Cut) (t : ℝ) :
    W.cap A x t + W.cap B y t ≤
      W.cap A (x ⊓ f.comap y) t + W.cap B (y ⊔ f.map x) t := by
  obtain ⟨a,ha,la,ea⟩ := h.left.exists_cap x t
  obtain ⟨b,hb,lb,eb⟩ := h.right.exists_cap y t
  rw [← ea, ← eb]
  apply le_trans _ (add_le_add
    ((ha.inf (h.reg_comap hb)).le_cap (inf_le_inf la (f.comap_mono lb)) t)
    ((hb.sup (h.reg_map ha)).le_cap (sup_le_sup lb (f.map_mono la)) t))
  have eg := f.gap_map (U := a) (by rw [h.on.src]; exact ha.le) b
  rw [gap_eq_sup, sup_comm, gap] at eg
  obtain ⟨j,hj,rfl⟩ := h.lift
  linear_combination W.map_supermod hj ha hb - t * eg

lemma cap_loss (l : f.map x ≤ z) (ly : y ≤ z) (t : ℝ) :
    W.cap A x t - W.cap A (x ⊓ f.comap y) t ≤ W.cap B z t - W.cap B y t := by
  linarith [h.cap_supermod x y t, h.right.cap_mono (sup_le ly l) t]

lemma cap_le (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ W.cap A (x ⊓ f.ker) t + W.cap B (f.map x) t := by
  simpa [h.right.cap_bot, Arr.comap_bot] using h.cap_supermod x ⊥ t

lemma cap_le_map (m : f.Mono) (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ W.cap B (f.map x) t := by
  simpa [m.ker,h.left.cap_bot] using h.cap_le x t

end Integral

lemma Below.cap (h : W.Below A B) (x : W.G.Cut) (t : ℝ) :
    W.cap A x t ≤ W.cap B x t := by
  obtain ⟨_,hr,l,e⟩ := h.left.exists_cap x t
  rw [← e]
  exact (add_le_add (h.deg_le hr) le_rfl).trans ((h.reg_iff.mp hr).le_cap l t)

end

 
structure CapMono (W : Coh) (A B : W.C.Ob) (f : W.G.Arr) : Prop
    extends W.Integral A B f where
  mono : f.Mono
  deg {x : W.G.Cut} : W.Reg A x → W.deg B (f.map x) = W.deg A x

lemma Isom.capMono (h : W.Isom A B f) : W.CapMono A B f where
  toIntegral := h.toIntegral
  mono := h.iso.mono
  deg := h.deg_map

lemma Bundle.capMono {j : W.C.Arr} (hB : W.Bundle B)
    (hj : (Arr.On (j) (A) (B))) (m : j.Mono) (sat : W.Saturated B j.im) :
    W.CapMono A B (W.η.arr j) where
  toIntegral := W.integral_eta (hB.of_mono hj m) hB hj
  mono := W.η.mono_arrT m
  deg hx := hx.deg_map_of_mono hj m sat

variable {ι : Type*} [Fintype ι]

namespace CapMono
variable (h : W.CapMono A B f)
include h

lemma pObj_comap (hx : W.Reg A x) (q : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).pObj q t (f.map x) = (W.D A).pObj (q.map f.comap) t x := by
  have l : x ≤ f.src.full := by rw [h.on.src]; exact hx.le
  simp only [Deg.pObj,D_deg,h.deg hx,h.mono.len_map l,Pens.loss_eq,f.gap_map l]
  rfl

lemma P_le_comap (x : W.G.Cut) (q : Pens ι W.G.Cut) (t : ℝ) :
    ((W.D B).restrict (· ≤ f.map x)).P q t =
      ((W.D A).restrict (· ≤ x)).P (q.map f.comap) t := by
  rw [Deg.P_eq_sSup,Deg.P_eq_sSup]
  apply congrArg sSup
  ext
  simp only [mem_image,mem_ofPred_eq,Deg.reg_restrict,D_Reg,Deg.pObj_restrict]
  constructor
  · rintro ⟨y, ⟨hy,l⟩, rfl⟩
    have hr := h.reg_comap hy
    have lx := f.comap_mono l
    rw [f.comap_map,h.mono.ker,bot_sup_eq] at lx
    refine ⟨_,⟨hr,lx.trans inf_le_left⟩,?_⟩
    rw [← h.pObj_comap hr,f.map_comap,
      inf_eq_right.mpr (l.trans (f.map_le_im x))]
  · rintro ⟨y, ⟨hy,l⟩, rfl⟩
    exact ⟨_,⟨h.reg_map hy,f.map_mono l⟩,h.pObj_comap hy q t⟩

lemma P_le (x : W.G.Cut) (p : Pens ι W.G.Cut) (t : ℝ) :
    ((W.D B).restrict (· ≤ f.map x)).P (p.map f.map) t =
      ((W.D A).restrict (· ≤ x)).P p t := by
  rw [h.P_le_comap,p.map_map]
  simp only [f.comap_map,h.mono.ker,bot_sup_eq,h.on.src]
  exact ((W.D A).restrict (· ≤ x)).P_map_inf _
    (fun _ hx => (show W.Reg _ _ from hx.1).le) _

lemma cap (x : W.G.Cut) (t : ℝ) :
    W.cap B (f.map x) t = W.cap A x t := by
  simpa [Coh.cap,Deg.cap] using h.P_le x .empty t

end CapMono

lemma Bundle.cap_map {j : W.C.Arr} (hB : W.Bundle B)
    (hj : (Arr.On (j) (A) (B))) (m : j.Mono) (sat : W.Saturated B j.im)
    (x : W.G.Cut) (t : ℝ) :
    W.cap B ((W.η.arr j).map x) t = W.cap A x t :=
  (hB.capMono hj m sat).cap x t

lemma restrict_le_full (W : Coh) (A : W.C.Ob) :
    (W.D A).restrict (· ≤ (W.η.ob A).full) = W.D A :=
  Deg.ext (fun _ => and_iff_left_of_imp (fun hx => (show W.Reg _ _ from hx).le))
    (fun _ => rfl)

namespace Isom
variable (h : W.Isom A B f)
include h

lemma cap (x : W.G.Cut) (t : ℝ) :
    W.cap B (f.map x) t = W.cap A x t := h.capMono.cap x t

lemma P (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map f.map) t = (W.D A).P p t := by
  have e := h.capMono.P_le (W.η.ob A).full p t
  rwa [Arr.map_full h.on.src,h.iso.epi.im,h.on.tgt,
    restrict_le_full,restrict_le_full] at e

lemma P_comap (q : Pens ι W.G.Cut) (t : ℝ) :
    (W.D A).P (q.map f.comap) t = (W.D B).P q t := by
  have e := (h.capMono.P_le_comap (W.η.ob A).full q t).symm
  rwa [Arr.map_full h.on.src,h.iso.epi.im,h.on.tgt,
    restrict_le_full,restrict_le_full] at e

lemma cap_comap (y : W.G.Cut) (t : ℝ) :
    W.cap A (f.comap y) t = W.cap B y t := by
  rw [← h.cap,f.map_comap,h.iso.epi.im,h.on.tgt,inf_comm,cap_inf_full]

lemma pinCost (hx : x ≤ (W.η.ob A).full) (t s : ℝ) :
    (W.D B).pinCost (f.map x) t s = (W.D A).pinCost x t s := by
  have l : x ≤ f.src.full := by rwa [h.on.src]
  rw [Deg.pinCost, Deg.pinCost, h.iso.mono.len_map l, ← h.P (.single _ x)]
  rfl

end Isom
end Coh
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Section.Mesh --- -/
namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR C09.SoftHard

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} {R : Rotor W G}

namespace CoreAction
variable {ι : Type} [Fintype ι]

 
structure MeshApprox (Φ : CoreAction W G) (A : W.C.Ob) (X : W.G.Cut)
    (p : Pens ι W.G.Cut) (F : Finset ℝ) (ε : ℝ) (S : W.C.Ob) (D : W.G.Cut) : Prop where
  neutral : W.Neutral S
  rank : W.r S = 1
  code : Φ.Code (A * S) D
  approx (z : Z G) {t : ℝ} (ht : t ∈ F) :
    |W.cap (A * S) (Φ.tr (A * S) D z) (z.R*t) -
      ((W.D A).restrict (· ≤ Φ.tr A X z)).P (Φ.trPens A p z) (z.R*t)| ≤ z.R * ε
  lift (z : Z G) {t : ℝ} (ht : t ∈ F) {Y : W.G.Cut}
      (hy : W.Reg A Y) (hle : Y ≤ Φ.tr A X z) :
    ∃ Y', W.Reg (A * S) Y' ∧ Y' ≤ Φ.tr (A * S) D z ∧
      dist Y' (Y * (W.η.ob S).full) ≤ ε ∧
      (W.D A).pObj (Φ.trPens A p z) (z.R*t) Y ≤
        W.deg (A*S) Y' + z.R*t*len Y' + z.R*ε

variable {A : W.C.Ob} {X : W.G.Cut} {p : Pens ι W.G.Cut} {F : Finset ℝ} {ε : ℝ}

private lemma of_cells [Φ.Basic] [Scaling Φ] [W.Core] [Service.{0}]
    (hx : Φ.Code A X) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    {h K : ℝ} (hh : 0 ≤ h) (mesh : ∀ i, p.w i ≤ h)
    (hk : 0 ≤ K) (hd : ∀ i, -W.deg A (p.tgt i) ≤ K)
    {m : ℕ} (hm : 0 < m)
    (he : ∀ t ∈ F, error m t h (W.r A) K p.mass ≤ ε ∧ W.r A*h*p.mass ≤ ε ∧
      (K + (1 + max t 0)*W.r A)*h*p.mass ≤ ε)
    {T : ι → W.C.Ob} {J : ι → W.G.Cut}
    (ha : Pairwise (fun i j => (T i).Apart (T j)))
    (hj : ∀ i, Φ.Core (T i) (J i))
    (cell : ∀ i (z : Z G), Cell z.R (p.w i) (T i) (Φ.tr (T i) (J i) z)) :
    ∃ S D, Φ.MeshApprox A X p F ε S D := by
  have n := hx.core.neutral
  have cap : (W.D A).H 0 = 0 := by
    simpa only [n.cap_zero, neg_zero] using (n.bundle.cap_full 0).symm
  let pz (z) := p.map (fun Y => Φ.tr A Y z)
  let V (z) := fun i => Φ.tr (T i) (J i) z

  have b (z : Z G) : Bounds A (pz z) T (V z) z.R h (W.r A) K := by
    apply Setup.bounds
    exact {
      q_pos := z.R_pos
      h_nonneg := hh
      nonneg := hp
      mesh := mesh
      bundle := n.bundle
      reg := fun i => ((hc i).tr z).reg
      rank := le_rfl
      cap := cap.le.trans (mul_nonneg z.R_pos.le hk)
      deg := fun i => by
        change _ - W.deg A (Φ.tr A (p.tgt i) z) ≤ _
        rw [cap, zero_sub, (hc i).deg_tr, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (hd i) z.R_pos.le
      apart := ha
      cell := fun i => cell i z }
  let S := Finset.univ.ten T
  have rank : W.r S = 1 :=
    Finset.ten_induction (fun Y => W.r Y = 1)
      (fun _ _ h k => by rw [W.r_mul,h,k,mul_one]) W.r_one (fun i _ => (cell i 1).rank)
  let D := hard A p.tgt T J X
  have c : Φ.Core (A * S) D := hx.core.hard (fun i => (hc i).core) hj ha
  have tr (z) : Φ.tr (A * S) D z = hard A (pz z).tgt T (V z) (Φ.tr A X z) :=
    hx.core.tr_hard (fun i => (hc i).core) hj ha z
  refine ⟨S,D,Coh.neutral_ten (fun i _ => (hj i).neutral),rank,⟨c,?_⟩,?_,?_⟩
  · rw [← c.tr_one,tr]
    exact ((b 1).shadow (hx.tr 1).reg 0).1

  · intro z t ht
    rw [tr]
    exact ((b z).approx (hx.tr z).reg.le t hm).trans
      (mul_le_mul_of_nonneg_left (he t ht).1 z.R_pos.le)
  · intro z t ht Y hy l
    rw [tr]
    obtain ⟨r,len',obj⟩ := (b z).shadow hy t
    refine ⟨_,r,meets_mono (mul_le_mul_left l _) (fun _ => le_rfl),?_,?_⟩
    · have l' : hard A (pz z).tgt T (V z) Y ≤ Y * (W.η.ob S).full := meets_le_self ..
      change d1 (hard _ _ _ _ _) (_ * _) ≤ ε
      rw [d1_of_le l',Cut.len_mul hy.le le_rfl]
      change len Y * W.r S - _ ≤ _
      rw [rank,mul_one]
      exact len'.trans (he t ht).2.1
    · exact obj.trans (add_le_add_right (mul_le_mul_of_nonneg_left (he t ht).2.2 z.R_pos.le) _)

private lemma MeshApprox.of_refine {n : ℕ} (hn : 0 < n) {S D}
    (h : Φ.MeshApprox A X (p.refine n) F ε S D) :
    Φ.MeshApprox A X p F ε S D := by
  refine ⟨h.neutral,h.rank,h.code,?_,?_⟩
  · intro z t ht
    simpa only [trPens,Pens.map_refine,Pens.scale_refine,Deg.P_refine _ _ hn]
      using h.approx z ht
  · intro z t ht Y hy l
    simpa only [trPens,Pens.map_refine,Pens.scale_refine,Deg.pObj_refine _ _ hn]
      using h.lift z ht hy l

variable [C08.CoreTheory] [C08.SectionTheory]
  [W.Core] [W.Scaled] [R.Law] [HasTapes R]

private lemma exists_cells (hp : p.Nonneg) :
    ∃ (T : ι → W.C.Ob) (J : ι → W.G.Cut),
      Pairwise (fun i j => (T i).Apart (T j)) ∧ (∀ i, R.action.Core (T i) (J i)) ∧
      ∀ i (z : Z G), Cell z.R (p.w i) (T i) (R.action.tr (T i) (J i) z) := by
  obtain ⟨r,inj⟩ := Countable.exists_injective_nat ι
  obtain ⟨U,u,w,a⟩ := HasTapes.exists_tape (R := R) 1 zero_le_one
  let T (i) := U.tag (r i)
  have t i : (T i).Normal R := ⟨u.tag _,a⟩
  choose P _ cell using fun i => (t i).exists_cell w (hp i)

  refine ⟨fun i => (T i).obj, fun i => (T i).ker (P i), ?_, fun i => (t i).core _, ?_⟩
  · intro i j h
    exact Ob.tag_apart _ _ (by exact_mod_cast inj.ne h)
  · intro i z
    rw [(t i).tr_ker]
    exact cell i z

open Filter

variable [Service.{0}]

lemma Code.exists_mesh (hx : R.action.Code A X) (hp : p.Nonneg)
    (hc : ∀ i, R.action.Code A (p.tgt i)) (F : Finset ℝ) (he : 0 < ε) :
    ∃ S D, R.action.MeshApprox A X p F ε S D := by
  obtain ⟨k,hk⟩ := (Set.finite_range (fun i => -W.deg A (p.tgt i))).bddAbove
  obtain ⟨m,e,hm⟩ := ((eventually_error_le (W.r A) (max k 0) p.mass F he).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨n,b,hn⟩ := (e.and (eventually_gt_atTop 0)).exists
  obtain ⟨T,J,ha,hj,cell⟩ := exists_cells (R := R) (hp.refine n)
  obtain ⟨S,D,h⟩ := of_cells hx (hp.refine n) (fun i => hc i.1)
    (div_nonneg hp.mass_nonneg (by positivity)) (hp.w_refine_le n) (le_max_right k _)
    (fun i => le_max_of_le_left (hk ⟨i.1,rfl⟩)) hm (F := F) (ε := ε)
    (by rw [p.mass_refine hn]; exact b) ha hj cell
  exact ⟨S,D,h.of_refine hn⟩

 
lemma mesh_scaling (R : Rotor W G) [R.Law] [HasTapes R] : R.action.PScaling where
  P_tr {A} n {_ p} hp hc z t := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (abs_nonneg _)
    have zp := z.R_pos
    let u := ε / 2 / z.R
    have ue : z.R * u = ε/2 := mul_div_cancel₀ _ zp.ne'
    obtain ⟨S,D,h⟩ := (n.code_full R.action).exists_mesh hp hc {t} (ε := u) (by unfold u; positivity)
    have a := h.approx 1 (Finset.mem_singleton_self t)
    rw [n.tr_full R.action,Coh.restrict_le_full,h.code.core.tr_one,
      R.action.trPens_one (fun i => (hc i).core),Z.R_one,one_mul,one_mul] at a
    have b := h.approx z (Finset.mem_singleton_self t)
    rw [n.tr_full R.action,Coh.restrict_le_full,h.code.core.cap_tr] at b
    rw [abs_le] at a b ⊢
    constructor
    · linear_combination z.R * a.1 + b.2 + 2 * ue
    · linear_combination z.R * a.2 + b.1 + 2 * ue

end CoreAction
end Conjectures.Bsd.SeedC08

end
