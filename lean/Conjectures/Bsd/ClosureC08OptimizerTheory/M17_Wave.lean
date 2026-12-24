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

/-!
Auto-ported bundle `M17_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet
private lemma _iso_mul_m17 {C : Sheet} [C.Tensor] {f g : C.Arr} (hf : f.Iso) (hg : g.Iso) : (f * g).Iso :=
  ⟨Arr.mono_of_left_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]),
   Arr.epi_of_right_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul])⟩

namespace Slice
theorem ext {C : Sheet} {s t : C.Slice} (h1 : s.host = t.host) (h2 : s.mid = t.mid)
    (h3 : s.obj = t.obj) (h4 : s.i = t.i) (h5 : s.p = t.p) : s = t := by
  cases s; cases t; simp_all

def mul {C : Sheet} [C.Tensor] (s t : C.Slice) : C.Slice :=
  ⟨s.host * t.host, s.mid * t.mid, s.obj * t.obj, s.i * t.i, s.p * t.p⟩

instance {C : Sheet} [C.Tensor] : Monoid C.Slice where
  mul := mul
  one := ⟨1, 1, 1, 1, 1⟩
  mul_assoc s t u := by apply Slice.ext <;> exact mul_assoc _ _ _
  one_mul s := by apply Slice.ext <;> exact one_mul _
  mul_one s := by apply Slice.ext <;> exact mul_one _
end Slice

@[simp] theorem _s_valid_i_src {C : Sheet} {s : C.Slice} (h : s.Valid) : s.i.src = s.mid := h.i.src
@[simp] theorem _s_valid_i_tgt {C : Sheet} {s : C.Slice} (h : s.Valid) : s.i.tgt = s.host := h.i.tgt
@[simp] theorem _s_valid_p_src {C : Sheet} {s : C.Slice} (h : s.Valid) : s.p.src = s.mid := h.p.src
@[simp] theorem _s_valid_p_tgt {C : Sheet} {s : C.Slice} (h : s.Valid) : s.p.tgt = s.obj := h.p.tgt
@[simp] theorem _s_sliceDom_host {C D : Sheet} {F : C.Map D} {s : C.Slice} (d : F.SliceDom s) : F.Dom s.host := d.host
@[simp] theorem _s_sliceDom_mid {C D : Sheet} {F : C.Map D} {s : C.Slice} (d : F.SliceDom s) : F.Dom s.mid := d.mid
@[simp] theorem _s_sliceDom_obj {C D : Sheet} {F : C.Map D} {s : C.Slice} (d : F.SliceDom s) : F.Dom s.obj := d.obj
@[simp] theorem _s_valid_lo_le {C : Sheet} {s : C.Slice} (h : s.Valid) : s.p.ker ≤ s.i.src.full := by
  rw [h.i.src, ← h.p.src]; exact s.p.ker_le_full
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {f g : W.C.Arr} {A B : W.C.Ob}
  {X X' Y Y' Z : W.G.Cut}

theorem loss_eq (hf : (Arr.On (f) (A) (B))) :
    W.loss f = W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im - W.d A := by
  rw [loss, hf.src, hf.tgt]

theorem cutLoss_eq (hf : (Arr.On (f) (A) (B))) (X Y : W.G.Cut) :
    W.cutLoss f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
  rw [cutLoss, hf.src, hf.tgt]

theorem cutLoss_id (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob A).full) :
    W.cutLoss A.id X Y =
      W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y := by
  rw [cutLoss_eq W (show (Arr.On (A.id) (A) (A)) from ⟨rfl, rfl⟩), W.η.arr_id, Ob.map_id,
    Ob.comap_id, inf_of_le_left hx, inf_of_le_left hy]
  simp

theorem cutLoss_split (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    W.cutLoss f X Y =
      W.cutLoss f (X ⊓ (W.η.arr f).comap Y') Y + W.cutLoss f X Y' := by
  have hm : (W.η.arr f).map X ⊔ Y' = (W.η.arr f).map X ⊔ Y :=
    le_antisymm (sup_le le_sup_left h') (sup_le_sup_left h _)
  unfold cutLoss
  rw [inf_assoc, inf_of_le_right ((W.η.arr f).comap_mono h), hm, Arr.map_inf_comap,
    inf_comm _ Y', inf_sup_assoc_of_le _ h, inf_of_le_left h']
  abel

theorem cutLoss_comp (h : f.tgt = g.src) (X Z : W.G.Cut) :
    W.cutLoss ((Arr.comp (g) (f))) X Z =
      W.cutLoss f X ((W.η.arr g).comap Z) +
        W.cutLoss g ((W.η.arr f).map X ⊔ (W.η.arr g).comap Z) Z := by
  unfold cutLoss
  rw [W.η.arr_comp h, Arr.map_comp, Arr.comap_comp, Arr.map_sup, Arr.map_comap,
    sup_assoc, show ∀ a b : W.G.Cut, (a ⊔ b) ⊓ b = b from fun _ _ => inf_of_le_right le_sup_right,
    show ∀ a b : W.G.Cut, (a ⊓ b) ⊔ b = b from fun _ _ => sup_of_le_right inf_le_right, Arr.src_comp, Arr.tgt_comp, h]
  · abel
  · simp [h]
  all_goals simp

theorem cutLoss_comp' (h : f.tgt = g.src) (X Z : W.G.Cut) :
    W.cutLoss ((Arr.comp (g) (f))) X Z =
      W.cutLoss f X ((W.η.arr f).map X ⊓ (W.η.arr g).comap Z) +
        W.cutLoss g ((W.η.arr f).map X) Z := by
  have he : X ⊓ (W.η.arr f).comap ((W.η.arr g).comap Z) ≤
      (W.η.arr f).comap ((W.η.arr f).map X) := by
    apply (Arr.map_le_iff_le_comap (inf_le_right.trans <| Arr.comap_le_full _ _)).mp
    exact (W.η.arr f).map_mono inf_le_left
  unfold cutLoss
  rw [W.η.arr_comp h, Arr.map_comp, Arr.comap_comp, Arr.comap_inf, sup_inf_self,
    inf_comm ((W.η.arr f).comap ((W.η.arr f).map X)), ← inf_assoc, inf_of_le_left he,
    Arr.src_comp, Arr.tgt_comp, h]
  · abel
  · simp [h]
  all_goals simp

theorem cutLoss_split' (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X')
    (hx : X' ≤ (W.η.ob f.src).full) :
    W.cutLoss f X Y =
      W.cutLoss f X' Y + W.cutLoss f X ((W.η.arr f).map X' ⊔ Y) := by
  rw [W.cutLoss_split (Y' := (W.η.arr f).map X' ⊔ Y) le_sup_right
    (sup_le_sup ((W.η.arr f).map_mono h) le_rfl), sup_comm _ Y,
    Arr.comap_sup_map, Map.src_arr, inf_of_le_left hx, ← inf_sup_assoc_of_le _ h,
    sup_of_le_right h']

variable {W}

namespace Isogeny

variable {D E : W.C.Ob}

theorem mono (h : W.Isogeny A B f) : f.Mono :=
  h.source.mono h.on.src h.generic.mono

theorem d_le (h : W.Isogeny A B f) : W.d A ≤ W.d B :=
  h.source.d_le h.on h.generic

theorem iso (h : W.Isogeny A B f) (e : W.d B ≤ W.d A) : f.Iso :=
  h.source.iso h.on h.generic e

theorem r_eq (h : W.Isogeny A B f) : W.r A = W.r B := by
  simpa [h.on.src, h.on.tgt] using h.generic.rk_eq

theorem of_mono (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B)
    (hm : f.Mono) (hr : W.r B ≤ W.r A) : W.Isogeny A B f :=
  ⟨hb.of_mono hf hm, hb, hf, W.eta_iso_of_mono hf hm hr⟩

theorem of_iso (hf : (Arr.On (f) (A) (B))) (ha : W.Bundle A) (hi : f.Iso) :
    W.Isogeny A B f :=
  ⟨ha, ha.of_iso hf hi, hf, W.η.iso_arrT hi⟩

theorem id (ha : W.Bundle A) : W.Isogeny A A A.id :=
  of_iso ⟨rfl, rfl⟩ ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.Isogeny A D ((Arr.comp (g) (f))) :=
  of_mono (hg.on.comp hf.on) hg.target (hg.mono.comp hf.mono
    (hf.on.tgt.trans hg.on.src.symm)) (hf.r_eq.trans hg.r_eq).ge

theorem plus (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny ((HasPlus.plus (A) (D))) ((HasPlus.plus (B) (E))) ((HasPlus.plus (f) (g))) :=
  of_mono (hf.on.plus hg.on) (hf.target.plus hg.target) (hf.mono.plus hg.mono)
    (by rw [W.r_plus, W.r_plus, hf.r_eq, hg.r_eq])

theorem mul (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny (A * D) (B * E) (f * g) := by
  refine ⟨hf.source.mul hg.source, hf.target.mul hg.target, hf.on.mul hg.on, ?_⟩
  let s := W.η.splits.split
  have i₁ := W.η.splits.split_iso f.src g.src (by simp) (by simp)
  have i₂ := W.η.splits.split_iso f.tgt g.tgt (by simp) (by simp)
  have e₁ := W.η.splits.split_on f.src g.src
  have e₂ := W.η.splits.split_on f.tgt g.tgt
  have h : ((Arr.comp (s f.tgt g.tgt) (W.η.arr (f * g)))).Iso := by
    rw [show (Arr.comp (s f.tgt g.tgt) (W.η.arr (f * g))) = (Arr.comp (W.η.arr f * W.η.arr g) (s f.src g.src)) from
      (Sheet.Map.Sym.natural f g (by simp) (by simp) (by simp) (by simp)).symm]
    exact (Conjectures.Bsd.SeedC03.Sheet._iso_mul_m17 hf.generic hg.generic).comp i₁ (by simp [s, e₁.tgt])
  refine h.mono.of_comp.iso_of_le ?_
  rw [show (W.η.arr (f * g)).tgt = (s f.tgt g.tgt).src by simp [s, e₂.src]]
  exact (i₂.rk_eq.trans h.rk_eq.symm).le

theorem map {V : Coh} [W.Strict] [V.Strict] (hf : W.Isogeny A B f) (F : W.Map V) :
    V.Isogeny (F.c.ob A) (F.c.ob B) (F.c.arr f) := by
  refine ⟨F.bundle hf.source, F.bundle hf.target, F.c.arr_on hf.on, ?_⟩
  rw [F.eta_arr]
  exact F.g.iso_arrT hf.generic

 
theorem of_comp_right (hf : W.Isogeny A B f) (hg : (Arr.On (g) (B) (D)))
    (h : W.Isogeny A D ((Arr.comp (g) (f)))) : W.Isogeny B D g := by
  refine ⟨hf.target, h.target, hg, ?_⟩
  have h₁ := h.generic
  rw [W.η.arr_compT (hf.on.tgt.trans hg.src.symm)] at h₁
  refine h₁.epi.of_comp.iso_of_le ?_
  rw [W.η.src_arr, W.η.tgt_arr, hg.src, hg.tgt]
  exact (hf.r_eq.symm.trans h.r_eq).le

theorem of_comp_left (hg : W.Isogeny B D g) (hf : (Arr.On (f) (A) (B)))
    (h : W.Isogeny A D ((Arr.comp (g) (f)))) : W.Isogeny A B f :=
  of_mono hf hg.source h.mono.of_comp (hg.r_eq.trans h.r_eq.symm).le

end Isogeny
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.CRT --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {ι : Type*} (W : Coh) {A : W.C.Ob} {X Y K : W.C.Cut}

 
theorem sum_gap_map_le (s : Finset ι) (f : ι → W.C.Arr)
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
    exact sub_nonneg.mpr (W.charge_le hK hX he)
  | @insert i s hi ih =>
    let X' := X ⊓ (f i).comap ((f i).map Y)
    have hi₁ := Finset.mem_insert_self i s
    have hIX : X ≤ (f i).src.full := (hf i hi₁).symm ▸ hX
    have hK' : K ≤ X' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIX)).mp (hmap i hi₁))
    have h' : X' ≤ X := inf_le_left
    have he' : W.η.cut K = W.η.cut X' :=
      le_antisymm (W.η.cut_mono hK') ((W.η.cut_mono h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map X = (f j).map X' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : X ⊓ (f i).ker ≤ X' := inf_le_inf_left _ ((f i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) X hX, Arr.map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, W.charge.gap_map (f i) hIX]
    change W.charge X - W.charge X' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge X) (W.charge X') (W.charge K)]
    refine add_le_add le_rfl (le_trans ?_ hsum)
    exact le_of_eq (Finset.sum_congr rfl (fun j hj => by rw [hsame j hj]))

 
theorem gap_map_eq_sum (s : Finset ι) (f : ι → W.C.Arr) (g : W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hg : g.src = A)
    (hker : ∀ i ∈ s, g.ker ≤ (f i).ker)
    (hfull : W.η.cut g.ker = (W.η.ob A).full)
    (htotal : W.charge g.im = ∑ i ∈ s, W.charge (f i).im)
    (hX : X ≤ A.full) (hY : Y ≤ A.full) :
    W.charge.gap (g.map X) (g.map Y) =
      ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y) := by
  let q (U : W.C.Cut) := W.charge (g.map U)
  let p (U : W.C.Cut) := ∑ i ∈ s, W.charge ((f i).map U)
  have hle (U V : W.C.Cut) (hle : V ≤ U) (hu : U ≤ A.full) :
      p U - p V ≤ q U - q V := by
    have hv := hle.trans hu
    have e : q U - q V = W.charge U - W.charge (U ⊓ g.comap (g.map V)) := by
      change _ = W.charge.gap U _
      rw [← W.charge.gap_map g (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
      rw [Charge.gap, inf_of_le_right (g.map_mono hle)]
    rw [e]
    apply le_trans _ (W.sum_gap_map_le (Y := V) s f hf crt hu inf_le_left ?_ ?_)
    · unfold p
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun i _ => by rw [Charge.gap, inf_of_le_right ((f i).map_mono hle)])
    · rw [W.η.cut_infT hu (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
      exact inf_of_le_left <| (W.η.cut_le_fullT hu).trans
        (hfull.ge.trans <| W.η.cut_mono <| g.ker_le_comap _)
    · intro i hi
      have h := hf i hi
      focus (rewrite [Arr.map_le_iff_le_comap, Arr.comap_map, Arr.comap_map]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
      rw [h, hg]
      exact inf_le_right.trans (sup_le_sup (hker i hi) le_rfl)
  have hbot : p ⊥ = q ⊥ := by simp [p, q, W.charge.zero]
  have htop : p A.full = q A.full := by
    unfold q p
    rw [Arr.map_full hg, htotal]
    exact Finset.sum_congr rfl (fun i hi => by rw [Arr.map_full (hf i hi)])
  have eq (U : W.C.Cut) (hu : U ≤ A.full) : p U = q U := by
    have hl := hle U ⊥ bot_le hu
    have hr := hle A.full U hu le_rfl
    rw [hbot] at hl
    rw [htop] at hr
    exact le_antisymm (sub_le_sub_iff_right _ |>.mp hl) (sub_le_sub_iff_left _ |>.mp hr)
  rw [W.charge.gap_eq_sup, ← Arr.map_sup]
  change q _ - q _ = _
  rw [← eq _ (sup_le hX hY), ← eq _ hY]
  simp_rw [p, ← Finset.sum_sub_distrib, Charge.gap_eq_sup, Arr.map_sup]

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}

namespace Place
variable (v : W.Place)

 

theorem cutDefect_eq (h : ℝ) (hf : (Arr.On (f) (A) (B))) (X Y : W.G.Cut) :
    v.cutDefect h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [cutDefect, hf.src, hf.tgt]

section
variable (p : 0 ≤ h) (hf : (Arr.On (f) (A) (B))) (a : v.Dom A X) (b : v.Dom B Y)
include p hf a b

theorem cutDefect_eq_sup :
    v.cutDefect h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  rw [v.cutDefect_eq h hf, gap_eq_sup, mul_sub, W.charge.gap_eq_sup, b.charge_spec p,
    ((a.map b.bundle hf).sup b).charge_spec p]
  abel

theorem cutDefect_sup_le :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) :=
  (sup_le_sup (a.map_spec_le p b.bundle hf) le_rfl).trans
    ((a.map b.bundle hf).le_spec_sup p b)

theorem cutDefect_eq_inf :
    v.cutDefect h f X Y =
      W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) -
        W.charge (v.spec h A (X ⊓ (W.η.arr f).comap Y)) := by
  have h1 : gap ((W.η.arr f).map X) Y = len X - len (X ⊓ (W.η.arr f).comap Y) := by
    have hX : X ≤ (W.η.arr f).src.full := by rw [W.η.src_arr, hf.src]; exact a.le
    rw [Arr.gap_map (W.η.arr f) hX, gap]
  have h2 : W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) =
      W.charge (v.spec h A X) - W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) := by
    have hS : v.spec h A X ≤ (v.redArr h f).src.full := by rw [v.src_redArr, hf.src]; exact a.spec_le p
    rw [W.charge.gap_map (v.redArr h f) hS, Charge.gap]
  rw [v.cutDefect_eq h hf, h1, h2, mul_sub, ← a.charge_spec p, ← (a.inf (b.comap a.bundle hf)).charge_spec p]
  ring

theorem cutDefect_inf_le :
    v.spec h A (X ⊓ (W.η.arr f).comap Y) ≤
      v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) :=
  (a.spec_inf_le p (b.comap a.bundle hf)).trans
    (inf_le_inf le_rfl (b.spec_comap_le p a.bundle hf))

theorem cutDefect_nonneg : 0 ≤ v.cutDefect h f X Y := by
  rw [v.cutDefect_eq_inf p hf a b, sub_nonneg]
  exact (v.tor_red p A).strict.mono_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (v.cutDefect_inf_le p hf a b)

theorem cutDefect_le : v.cutDefect h f X Y ≤
    v.weight * h * gap ((W.η.arr f).map X) Y := by
  rw [v.cutDefect_eq h hf, Charge.gap, sub_le_self_iff, sub_nonneg]
  exact (v.tor_red p B).strict.mono_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) inf_le_left

theorem cutDefect_zero_sup :
    v.cutDefect h f X Y = 0 ↔
      v.spec h B ((W.η.arr f).map X ⊔ Y) =
        (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y := by
  rw [v.cutDefect_eq_sup p hf a b, sub_eq_iff_eq_add, zero_add]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p B).strict.mono_lt
    (((a.map b.bundle hf).sup b).spec_le p)
    ((v.cutDefect_sup_le p hf a b).lt_of_ne (Ne.symm n))).ne' e

theorem cutDefect_zero_inf :
    v.cutDefect h f X Y = 0 ↔
      v.spec h A (X ⊓ (W.η.arr f).comap Y) =
        v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) := by
  rw [v.cutDefect_eq_inf p hf a b, sub_eq_iff_eq_add, zero_add, eq_comm]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p A).strict.mono_lt (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    ((v.cutDefect_inf_le p hf a b).lt_of_ne n)).ne e

end

theorem down_map_red_spec (p : 0 ≤ h) (le : h ≤ k) (hf : (Arr.On (f) (A) (B)))
    (a : v.Dom A X) :
    (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
  have t := v.redArr_reduce h (v.redArr_on k hf)
  rw [v.redArr_redArr_of_le p le] at t
  rw [← a.down_spec p le, down, down, ← map_comp, ← t, map_comp]

private theorem charge_map_bound {A} {U V : W.C.Cut} (t : W.Tor A)
    (s : f.src = A) (u : U ≤ A.full) (l : V ≤ U) :
    W.charge (f.map U) - W.charge (f.map V) ≤ W.charge U - W.charge V := by
  focus (rewrite [W.charge.map_eq_gap, W.charge.map_eq_gap, Charge.gap, Charge.gap,
    sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact inf_le_left.trans (s.symm ▸ u) | exact l.trans (s.symm ▸ u) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact t.strict.mono_le (inf_le_left.trans (s.symm ▸ u)) (inf_le_inf l le_rfl)

theorem cutDefect_mono (p : 0 ≤ h) (le : h ≤ k) (hf : (Arr.On (f) (A) (B)))
    (a : v.Dom A X) (b : v.Dom B Y) :
    v.cutDefect h f X Y ≤ v.cutDefect k f X Y := by
  have q := p.trans le
  have c := (a.map b.bundle hf).sup b
  rw [v.cutDefect_eq_sup p hf a b, v.cutDefect_eq_sup q hf a b,
    ← c.down_spec p le, ← b.down_spec p le,
    ← v.down_map_red_spec p le hf a, ← map_sup]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.cutDefect_sup_le q hf a b)

theorem cutDefect_full_bot (p : 0 ≤ h) (hf : (Arr.On (f) (A) (B))) (a : W.Bundle A) (b : W.Bundle B) :
    v.cutDefect h f (W.η.ob A).full ⊥ = v.defect h f := by
  focus (rewrite [v.cutDefect_eq h hf, v.spec_full p a, v.spec_bot p b, map_full, map_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  simp [defect, gap, Charge.gap, W.charge.zero]

theorem cutDefect_id (p : 0 ≤ h) (a : v.Dom A X) (Y : W.G.Cut) :
    v.cutDefect h A.id X Y =
      v.weight * h * gap X Y - W.charge.gap (v.spec h A X) (v.spec h A Y) := by
  focus (rewrite [v.cutDefect_eq h (A := A) (B := A), W.η.arr_idT, map_id, redArr_id, map_id,
    inf_of_le_left a.le, inf_of_le_left (a.spec_le p)]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 

theorem im_red_le (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    (v.redArr h f).im ≤ v.spec h B (W.η.arr f).im := by
  rw [v.im_redArr h t, (b.reg_im t).spec_eq_reduce v p]
  apply map_mono
  focus (rewrite [(b.reg_im t).le_sat_iff, W.η.cut_imT]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem defect_eq_im (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = W.charge (v.spec h B (W.η.arr f).im) - W.charge (v.redArr h f).im := by
  rw [((b.reg_im t).dom v).charge_spec p, defect, len_im]

theorem defect_nonneg (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    0 ≤ v.defect h f := by
  rw [v.defect_eq_im p t b, sub_nonneg]
  exact (v.tor_red p B).strict.mono_le (((b.reg_im t).dom v).spec_le p) (v.im_red_le p t b)

theorem defect_zero_im (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = 0 ↔ v.spec h B (W.η.arr f).im = (v.redArr h f).im := by
  rw [v.defect_eq_im p t b, sub_eq_iff_eq_add, zero_add]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p B).strict.mono_lt (((b.reg_im t).dom v).spec_le p)
    ((v.im_red_le p t b).lt_of_ne (Ne.symm n))).ne' e

theorem defect_of_eta_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = W.d (v.red h B) - W.charge (v.redArr h f).im := by
  rw [v.defect_eq_im p t b, e.im, W.η.tgt_arr, t, v.spec_full p b, charge_full]

theorem defect_zero_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = 0 ↔ (v.redArr h f).Epi := by
  rw [v.defect_zero_im p t b, e.im, W.η.tgt_arr, t, v.spec_full p b, Epi, tgt_redArr, t, eq_comm]

theorem defect_le (p : 0 ≤ h) (f : W.C.Arr) :
    v.defect h f ≤ v.weight * h * len (W.η.arr f) := by
  rw [defect, sub_le_self_iff, ← W.charge.zero]
  exact (v.tor_red p f.tgt).strict.mono_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) bot_le

theorem down_im_red (p : 0 ≤ h) (le : h ≤ k) (t : f.tgt = B) :
    (v.down k h B).map (v.redArr k f).im = (v.redArr h f).im := by
  rw [v.im_redArr k t, v.im_redArr h t, down, ← map_comp, v.reduce_reduce_of_le p le]

theorem defect_mono (p : 0 ≤ h) (le : h ≤ k) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f ≤ v.defect k f := by
  have q := p.trans le
  have c := (b.reg_im t).dom v
  rw [v.defect_eq_im p t b, v.defect_eq_im q t b, ← c.down_spec p le, ← v.down_im_red p le t]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.im_red_le q t b)

section
variable (p : 0 ≤ h) (hf : (Arr.On (f) (A) (B))) (a : W.Bundle A) (b : W.Bundle B)
include p hf a b

theorem le_ker_red :
    v.spec h A (W.η.arr f).ker ≤ (v.redArr h f).ker := by
  have le := (b.dom_bot v).spec_comap_le p a hf
  rwa [v.spec_bot p b, comap_bot, comap_bot] at le

theorem defect_eq_ker :
    v.defect h f = W.charge (v.redArr h f).ker - W.charge (v.spec h A (W.η.arr f).ker) := by
  focus (rewrite [← v.cutDefect_full_bot p hf a b, v.cutDefect_eq_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, comap_bot, comap_bot, inf_of_le_right, inf_of_le_right]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem defect_zero_ker :
    v.defect h f = 0 ↔ v.spec h A (W.η.arr f).ker = (v.redArr h f).ker := by
  focus (rewrite [← v.cutDefect_full_bot p hf a b, v.cutDefect_zero_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, comap_bot, comap_bot, inf_of_le_right, inf_of_le_right]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem defect_of_eta_mono (m : (W.η.arr f).Mono) :
    v.defect h f = W.charge (v.redArr h f).ker := by
  rw [v.defect_eq_ker p hf a b, m.ker, v.spec_bot p a, W.charge.zero, sub_zero]

theorem defect_zero_mono (m : (W.η.arr f).Mono) :
    v.defect h f = 0 ↔ (v.redArr h f).Mono := by
  rw [v.defect_zero_ker p hf a b, m.ker, v.spec_bot p a, eq_comm]
  rfl

end
end Place

namespace Isogeny
variable (hf : W.Isogeny A B f) (v : W.Place) (p : 0 ≤ h)
include hf p

theorem defect_eq_ker : v.defect h f = W.charge (v.redArr h f).ker :=
  v.defect_of_eta_mono p hf.on hf.source hf.target hf.generic.mono

theorem defect_zero : v.defect h f = 0 ↔ (v.redArr h f).Iso := by
  have a := v.defect_zero_mono p hf.on hf.source hf.target hf.generic.mono
  have b := v.defect_zero_epi p hf.on.tgt hf.target hf.generic.epi
  exact ⟨fun e => ⟨a.mp e, b.mp e⟩, fun i => a.mpr i.mono⟩

end Isogeny
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {f g : W.C.Arr} {A B D : W.C.Ob}
  {X X' Y Y' : W.G.Cut}

theorem loss_nonneg (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B) : 0 ≤ W.loss f := by
  rw [W.loss_eq hf]
  exact sub_nonneg.mpr (W.deg_ker_im hf hb)

theorem loss_eq_sub (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B) :
    W.loss f = W.deg B (W.η.arr f).im - W.charge f.im := by
  have e : W.charge f.im + W.charge f.ker = W.d A := hf.src ▸ W.charge.arr_add_ker f
  rw [W.loss_eq hf, deg, hb.sat_ker hf, ← e]; abel

theorem loss_eq_zero (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B) :
    W.loss f = 0 ↔ W.Saturated B f.im := by
  rw [W.loss_eq_sub hf hb, sub_eq_zero]
  constructor
  · intro e
    exact W.sat_eq_of_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.cut_imT f) e.le ▸ (hb.reg_im hf.tgt).saturated
  · intro h
    exact h.deg_eq (W.η.cut_imT f)

theorem loss_of_epi (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B) (he : f.Epi) :
    W.loss f = 0 :=
  (W.loss_eq_zero hf hb).mpr (by rw [he.im, hf.tgt]; exact W.saturated_full B)

theorem loss_of_mono (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B) (hm : f.Mono) :
    W.loss f = W.deg B (W.η.arr f).im - W.d A := by
  rw [W.loss_eq_sub hf hb, W.d_im hf.src hm]

theorem loss_of_eta_epi (hf : (Arr.On (f) (A) (B))) (he : (W.η.arr f).Epi) :
    W.loss f = W.deg A (W.η.arr f).ker + W.d B - W.d A := by
  rw [W.loss_eq hf, he.im, (W.η.arr_on hf).tgt, deg_full]

theorem loss_eq_zero_iff_epi (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B)
    (he : (W.η.arr f).Epi) :
    W.loss f = 0 ↔ f.Epi := by
  refine ⟨fun e => ?_, W.loss_of_epi hf hb⟩
  unfold Arr.Epi
  rw [hf.tgt]
  refine ((W.loss_eq_zero hf hb).mp e).eq_of_eta (W.saturated_full B) ?_
  rw [W.η.cut_imT, he.im, (W.η.arr_on hf).tgt, W.η.cut_fullT]

theorem cutLoss_nonneg (hf : (Arr.On (f) (A) (B))) (hx : W.Reg A X) (hy : W.Reg B Y) :
    0 ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_eq hf, sup_comm, sub_sub]
  exact sub_nonneg.mpr (W.map_supermod hf hx hy)

theorem cutLoss_eq_sub (hf : (Arr.On (f) (A) (B))) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [W.cutLoss_eq hf, sub_sub, W.map_balance hf hx hy, sup_comm (f.map _)]
  abel

theorem cutLoss_eq_zero (hf : (Arr.On (f) (A) (B))) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y = 0 ↔ W.Saturated B (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [W.cutLoss_eq_sub hf hx hy, sup_comm (f.map _), sup_comm _ Y, sub_eq_zero]
  constructor
  · intro e
    rw [← W.sat_eq_of_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.eta_sup_map_sat hf hx hy) e.le]
    exact (hy.sup (hx.map hy.bundle hf)).saturated
  · intro h
    exact h.deg_eq (W.eta_sup_map_sat hf hx hy)

theorem cutLoss_full_bot (hf : (Arr.On (f) (A) (B))) (hb : W.Bundle B) :
    W.cutLoss f (W.η.ob A).full ⊥ = W.loss f := by
  rw [W.cutLoss_eq hf, hb.deg_bot, W.deg_full, sub_zero, Arr.comap_bot,
    Arr.map_full (W.η.arr_on hf).src, sup_bot_eq, inf_of_le_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), W.loss_eq hf]

theorem cutLoss_le_of_split (hf : (Arr.On (f) (A) (B)))
    (hx : W.Reg A X) (hy : W.Reg B Y) (hy' : W.Reg B Y')
    (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    W.cutLoss f X Y' ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_split h h']
  exact le_add_of_nonneg_left (W.cutLoss_nonneg hf (hx.inf (hy'.comap hx.bundle hf)) hy)

theorem cutLoss_le_of_split' (hf : (Arr.On (f) (A) (B)))
    (hx : W.Reg A X) (hx' : W.Reg A X') (hy : W.Reg B Y)
    (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X') :
    W.cutLoss f X' Y ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_split' h h' (hf.src.symm ▸ hx'.le)]
  exact le_add_of_nonneg_right (W.cutLoss_nonneg hf hx ((hx'.map hy.bundle hf).sup hy))

theorem loss_comp_eq_add (hf : (Arr.On (f) (A) (B))) (hg : (Arr.On (g) (B) (D)))
    (hb : W.Bundle B) (hd : W.Bundle D)
    (he : (W.η.arr f).Epi) (hm : (W.η.arr g).Mono) :
    W.loss ((Arr.comp (g) (f))) = W.loss f + W.loss g := by
  rw [← W.cutLoss_full_bot (hg.comp hf) hd, W.cutLoss_comp (hf.tgt.trans hg.src.symm),
    Arr.comap_bot, hm.ker, sup_bot_eq, Arr.map_full (W.η.arr_on hf).src, he.im,
    (W.η.arr_on hf).tgt, W.cutLoss_full_bot hf hb, W.cutLoss_full_bot hg hd]

namespace Isogeny
variable {W}

theorem loss (h : W.Isogeny A B f) : W.loss f = W.d B - W.d A := by
  rw [W.loss_of_mono h.on h.target h.mono, h.generic.epi.im, (W.η.arr_on h.on).tgt, deg_full]

theorem loss_eq_zero (h : W.Isogeny A B f) : W.loss f = 0 ↔ f.Iso := by
  rw [W.loss_eq_zero_iff_epi h.on h.target h.generic.epi]
  exact ⟨fun e => ⟨h.mono, e⟩, Arr.Iso.epi⟩

theorem loss_comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.loss ((Arr.comp (g) (f))) = W.loss f + W.loss g :=
  W.loss_comp_eq_add hf.on hg.on hf.target hg.target hf.generic.epi hg.generic.mono

theorem loss_plus {E : W.C.Ob} (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.loss ((HasPlus.plus (f) (g))) = W.loss f + W.loss g := by
  rw [(hf.plus hg).loss, hf.loss, hg.loss, d_plus, d_plus]
  abel

theorem loss_mul {E : W.C.Ob} (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.loss (f * g) = W.r A * W.loss g + W.loss f * W.r D := by
  rw [(hf.mul hg).loss, hf.loss, hg.loss, W.d_mul hf.target, W.d_mul hf.source,
    hf.r_eq, hg.r_eq, mul_sub, sub_mul]
  abel

end Isogeny
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}

variable {ι : Type*}

section
variable (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
  (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
  (p : ∀ i ∈ s, 0 ≤ H i)
include c p

theorem sum_reduction_loss {I : W.C.Cut} (b : W.Reg B Y)
    (u : I ≤ B.full) (e : W.η.cut I = Y) :
    ∑ i ∈ s, (W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I)) ≤
      W.deg B Y - W.charge I := by
  have le := (b.le_sat_iff u).mpr e.le
  have eq (i) (hi : i ∈ s) :
      W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I) =
        W.charge.gap (((v i).reduce (H i) B).map (W.sat B Y)) (((v i).reduce (H i) B).map I) := by
    rw [b.spec_eq_reduce _ (p i hi), Charge.gap, inf_of_le_right (map_mono _ le)]
  rw [Finset.sum_congr rfl eq, deg]
  exact W.sum_gap_map_le s (fun i => (v i).reduce (H i) B) (fun i _ => by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (fun i hi j hj n _ => (c hi hj n).crt (p i hi) (p j hj)) b.sat_le le
    (e.trans b.eta_sat.symm) (fun _ _ => le_rfl)

theorem sum_cutDefect_le (hf : (Arr.On (f) (A) (B))) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, (v i).cutDefect (H i) f X Y ≤ W.cutLoss f X Y := by
  have e : W.η.cut (f.map (W.sat A X) ⊔ W.sat B Y) = (W.η.arr f).map X ⊔ Y := by
    rw [W.η.cut_sup, a.eta_map_sat hf.src, b.eta_sat]
  rw [W.cutLoss_eq_sub hf a b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p ((a.map b.bundle hf).sup b) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) e
  intro i hi
  rw [(v i).cutDefect_eq_sup (p i hi) hf (a.dom _) (b.dom _),
    a.spec_eq_reduce _ (p i hi), b.spec_eq_reduce _ (p i hi),
    (v i).map_redArr_reduce _ hf, map_sup]

 
theorem sum_defect_le (t : f.tgt = B) (b : W.Bundle B) :
    ∑ i ∈ s, (v i).defect (H i) f ≤ W.loss f := by
  rw [W.loss_eq_sub ⟨rfl, t⟩ b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p (b.reg_im t) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (W.η.cut_imT f)
  intro i hi
  rw [(v i).defect_eq_im (p i hi) t b, (v i).im_redArr _ t]

end

namespace Place
variable (v : W.Place)

theorem cutDefect_le_loss (p : 0 ≤ h) (hf : (Arr.On (f) (A) (B))) (a : W.Reg A X) (b : W.Reg B Y) :
    v.cutDefect h f X Y ≤ W.cutLoss f X Y := by
  simpa using sum_cutDefect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) hf a b

theorem defect_le_loss (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f ≤ W.loss f := by
  simpa using sum_defect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) t b

 

open Filter Topology

noncomputable def totalDefect (f : W.C.Arr) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.defect h f

noncomputable def totalCutDefect (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.cutDefect h f X Y

section
variable (t : f.tgt = B) (b : W.Bundle B)
include t b

theorem defect_le_total (p : 0 ≤ h) : v.defect h f ≤ v.totalDefect f :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.defect h f)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.defect_le_loss h.prop t b)⟩ ⟨h, p⟩

theorem totalDefect_nonneg : 0 ≤ v.totalDefect f :=
  (v.defect_nonneg le_rfl t b).trans (v.defect_le_total t b le_rfl)

theorem tendsto_defect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.defect h f) atTop (𝓝 (v.totalDefect f)) :=
  tendsto_atTop_ciSup (fun h _ l => v.defect_mono h.prop l t b)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.defect_le_loss h.prop t b)⟩

end

section
variable (hf : (Arr.On (f) (A) (B))) (a : W.Reg A X) (b : W.Reg B Y)
include hf a b

theorem cutDefect_le_total (p : 0 ≤ h) : v.cutDefect h f X Y ≤ v.totalCutDefect f X Y :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩ ⟨h, p⟩

theorem totalCutDefect_nonneg : 0 ≤ v.totalCutDefect f X Y :=
  (v.cutDefect_nonneg le_rfl hf (a.dom _) (b.dom _)).trans (v.cutDefect_le_total hf a b le_rfl)

theorem tendsto_cutDefect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y) atTop (𝓝 (v.totalCutDefect f X Y)) :=
  tendsto_atTop_ciSup (fun h _ l => v.cutDefect_mono h.prop l hf (a.dom _) (b.dom _))
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩

end
end Place

open Filter Topology

section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (t : f.tgt = B) (b : W.Bundle B)
include c t b

theorem sum_totalDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalDefect f ≤ W.loss f :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_defect t b)
    (fun h => sum_defect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) t b)

theorem summable_totalDefect : Summable (fun i => (v i).totalDefect f) :=
  summable_of_sum_le (fun i => (v i).totalDefect_nonneg t b)
    (sum_totalDefect_le v c t b)

theorem tsum_totalDefect_le :
    ∑' i, (v i).totalDefect f ≤ W.loss f :=
  (summable_totalDefect v c t b).tsum_le_of_sum_le (sum_totalDefect_le v c t b)

end

section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (hf : (Arr.On (f) (A) (B))) (a : W.Reg A X) (b : W.Reg B Y)
include c hf a b

theorem sum_totalCutDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_cutDefect hf a b)
    (fun h => sum_cutDefect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) hf a b)

theorem summable_totalCutDefect : Summable (fun i => (v i).totalCutDefect f X Y) :=
  summable_of_sum_le (fun i => (v i).totalCutDefect_nonneg hf a b)
    (sum_totalCutDefect_le v c hf a b)

theorem tsum_totalCutDefect_le :
    ∑' i, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  (summable_totalCutDefect v c hf a b).tsum_le_of_sum_le (sum_totalCutDefect_le v c hf a b)

end

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {D : Sheet} (F : C.Map D)

namespace Map

theorem sliceDom_iff : F.SliceDom s ↔ F.Dom s.host ∧ F.Dom s.mid ∧ F.Dom s.obj := by
  constructor <;> exact fun ⟨a,b,c⟩ => ⟨a,b,c⟩

@[simp] theorem sliceDom [F.Total] (s : C.Slice) : F.SliceDom s :=
  ⟨F.dom_all _, F.dom_all _, F.dom_all _⟩

theorem slice_whole (h : F.Dom X) : F.slice X.whole = (F.ob X).whole := by
  unfold Ob.whole slice
  simp only [F.arr_id h]

theorem over_slice_of_valid (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) := by
  have ha := h.arr
  have hb := h.obj
  have hs := h.src; have ht := h.tgt
  have := ds.host; have := ds.mid; have := ds.obj
  have := dt.host; have := dt.mid; have := dt.obj
  obtain ⟨r,hr,a,b⟩ := h.sq
  refine ⟨vs, vt, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), F.arr r, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_,?_⟩
  · focus (rewrite [i_slice,i_slice,← arr_comp,a,arr_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [p_slice,p_slice,← arr_comp,b,arr_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem same_slice_of_valid (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Same (F.slice t) := by
  have a := F.over_slice_of_valid h.toOver ds dt vs vt
  have b := F.over_slice_of_valid h.symm.toOver dt ds vt vs
  rw [F.arr_id ds.host,F.arr_id ds.obj] at a
  rw [F.arr_id dt.host,F.arr_id dt.obj] at b
  exact a.same (le_antisymm a.hi b.hi)

theorem subFlat_slice_of_valid (h : s.SubFlat t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) (vu : (F.slice u).Valid) :
    (F.slice s).SubFlat (F.slice t) (F.slice u) := by
  obtain ⟨g,l,r⟩ := h.witness
  have d : F.SliceDom u.mid.whole := ⟨du.mid,du.mid,du.mid⟩
  have v : (F.slice u.mid.whole).Valid := by rw [slice_whole F du.mid]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  have a := F.over_slice_of_valid l d ds v vs
  have b := F.over_slice_of_valid r d dt v vt
  rw [slice_whole F du.mid] at a b
  exact Slice.SubFlat.of_witness vu a b

section
variable [F.MidExact]

theorem valid_slice (h : s.Valid) (d : F.SliceDom s) : (F.slice s).Valid := by
  have := d.host; have := d.mid; have := d.obj
  exact ⟨F.arr_on h.i,F.arr_on h.p,F.mono_arr h.mono (by simp_all [Arr.on_iff]) (by simp_all [Arr.on_iff]),
    F.epi_arr h.epi (by simp_all [Arr.on_iff]) (by simp_all [Arr.on_iff])⟩

theorem over_slice (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice_of_valid h ds dt (F.valid_slice h.src ds) (F.valid_slice h.tgt dt)

theorem same_slice (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Same (F.slice t) :=
  F.same_slice_of_valid h ds dt (F.valid_slice h.src ds) (F.valid_slice h.tgt dt)
end

section
variable [F.PP]

theorem cut_pull (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.obj.full) :
    F.cut (s.pull U) = (F.slice s).pull (F.cut U) := by
  have := d.host; have := d.mid; have := d.obj
  focus (rewrite [Slice.pull,Slice.pull,i_slice,p_slice,cut_map,cut_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_push (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.host.full) :
    F.cut (s.push U) = (F.slice s).push (F.cut U) := by
  have := d.host; have := d.mid; have := d.obj
  focus (rewrite [Slice.push,Slice.push,i_slice,p_slice,cut_map,cut_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_hi (h : s.Valid) (d : F.SliceDom s) : F.cut s.hi = (F.slice s).hi := by
  have := d.host; have := d.mid; have := d.obj
  focus (rewrite [Slice.hi,Slice.hi,i_slice,cut_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_lo (h : s.Valid) (d : F.SliceDom s) : F.cut s.lo = (F.slice s).lo := by
  rw [Slice.lo,F.cut_pull h d bot_le,cut_bot,Slice.pull_bot]

theorem flatten_slice (h : s.Flatten t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u) :
    (F.slice s).Flatten (F.slice t) (F.slice u) := by
  apply (F.subFlat_slice_of_valid h.sub ds dt du (F.valid_slice h.fst ds)
    (F.valid_slice h.snd dt) (F.valid_slice h.tot du)).flat
  rw [← F.cut_hi h.snd dt, ← F.cut_hi h.tot du,h.hi,F.cut_pull h.fst ds]
  rw [h.mid]; exact h.snd.hi_le
end

end Map
namespace Slice

 
variable [F.Total]

theorem Valid.map [F.MidExact] (h : s.Valid) : (F.slice s).Valid :=
  F.valid_slice h (F.sliceDom s)

theorem Over.map [F.MidExact] (h : Over s t f g) :
    Over (F.slice s) (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Span.map [F.MidExact] (h : Span s t f) :
    Span (F.slice s) (F.slice t) (F.arr f) :=
  (h.over.map F).span

theorem Same.map [F.MidExact] (h : Same s t) : Same (F.slice s) (F.slice t) :=
  F.same_slice h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

variable [F.PP]

theorem Flatten.map (h : Flatten s t u) : Flatten (F.slice s) (F.slice t) (F.slice u) :=
  F.flatten_slice h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Valid.pull_map (h : s.Valid) (hu : U ≤ s.obj.full) :
    (F.slice s).pull (F.cut U) = F.cut (s.pull U) :=
  (F.cut_pull h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu).symm

theorem Valid.push_map (h : s.Valid) (hu : U ≤ s.host.full) :
    (F.slice s).push (F.cut U) = F.cut (s.push U) :=
  (F.cut_push h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu).symm

theorem Valid.hi_map (h : s.Valid) : (F.slice s).hi = F.cut s.hi := (F.cut_hi h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).symm

theorem Valid.lo_map (h : s.Valid) : (F.slice s).lo = F.cut s.lo := (F.cut_lo h (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).symm

end Slice

namespace Map
open Slice

theorem slice_plus [F.StrictAdd] (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t) :
    F.slice ((HasPlus.plus (s) (t))) = (HasPlus.plus (F.slice s) (F.slice t)) := by
  have := ds.host; have := ds.mid; have := ds.obj
  have := dt.host; have := dt.mid; have := dt.obj
  refine Slice.ext (F.ob_plus ds.host dt.host) (F.ob_plus ds.mid dt.mid)
    (F.ob_plus ds.obj dt.obj) ?_ ?_
  · focus (rewrite [i_slice,i_plus,i_plus,i_slice,i_slice,arr_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [p_slice,p_plus,p_plus,p_slice,p_slice,arr_plus]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem over_addator (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vst : (F.slice ((HasPlus.plus (s) (t)))).Valid) (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    Over (F.slice ((HasPlus.plus (s) (t)))) ((HasPlus.plus (F.slice s) (F.slice t)))
      (F.addator s.host t.host) (F.addator s.obj t.obj) := by
  have := ds.host; have := ds.mid; have := ds.obj
  have := dt.host; have := dt.mid; have := dt.obj
  refine ⟨vst, vs.plus vt, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), F.addator s.mid t.mid, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_,?_⟩
  · focus (rewrite [i_slice,i_plus,i_plus,i_slice,i_slice,
      ← hs.i.tgt,← ht.i.tgt, addator_plus,hs.i.src,ht.i.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [p_slice,p_plus,p_plus,p_slice,p_slice,
      ← hs.p.tgt,← ht.p.tgt, addator_plus,hs.p.src,ht.p.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [F.Total] [F.PP] [C.Ab] [D.Ab]

theorem slice_subSlice [F.StrictSub] (hu : U ≤ X.full) :
    F.slice (X.subSlice U) = (F.ob X).subSlice (F.cut U) := by
  have e := StrictSub.incl (F := F) X U (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  refine Slice.ext rfl es es e ?_
  focus (rewrite [p_slice,Ob.p_subSlice,Ob.p_subSlice,arr_id,es]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem slice_quotSlice [F.StrictQuot] (hu : U ≤ X.full) :
    F.slice (X.quotSlice U) = (F.ob X).quotSlice (F.cut U) := by
  have e := StrictQuot.proj (F := F) X U (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu
  have et := congrArg Arr.tgt e
  rw [tgt_arr,Ob.tgt_proj,Ob.tgt_proj] at et
  exact Slice.ext rfl rfl et (F.arr_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) e

theorem slice_slice [F.StrictSub] [F.StrictQuot] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.slice (X.slice U V) = (F.ob X).slice (F.cut U) (F.cut V) := by
  have e := StrictSub.incl (F := F) X V (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hv
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  have e' : F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
    focus (rewrite [Ob.cls, StrictQuot.proj, es, cut_comap, e]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have et := congrArg Arr.tgt e'
  rw [tgt_arr,Ob.tgt_cls,Ob.tgt_cls] at et
  exact Slice.ext rfl es et e e'

end
end Map
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Sheet.Slice Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {s t u : W.C.Slice} {A : W.C.Ob}
  {U : W.C.Cut} {X Y : W.G.Cut}

namespace Sat
variable (h : W.Sat s)
include h

theorem mid : W.Bundle s.mid := h.host.of_mono h.valid.i h.valid.mono

theorem im_i : W.Saturated s.host s.i.im := h.hi

theorem ker_p : W.Saturated s.mid s.p.ker :=
  h.obj.saturated_ker h.valid.p

theorem lo : W.Saturated s.host s.lo := by
  rw [lo_eq]
  exact h.ker_p.map_of_mono h.valid.i h.valid.mono h.im_i

theorem pull (hu : W.Saturated s.obj U) : W.Saturated s.host (s.pull U) :=
  (hu.comap h.valid.p).map_of_mono h.valid.i h.valid.mono h.im_i

theorem push (hu : W.Saturated s.host U) (hl : s.lo ≤ U) :
    W.Saturated s.obj (s.push U) :=
  (hu.comap h.valid.i).map_of_epi h.valid.p h.valid.epi
    (by rw [← h.valid.comap_lo]; exact s.i.comap_mono hl)

theorem pull_iff (hle : U ≤ s.obj.full) :
    W.Saturated s.host (s.pull U) ↔ W.Saturated s.obj U :=
  ⟨fun hu => h.valid.push_pull hle ▸ h.push hu (s.lo_le_pull U), h.pull⟩

omit h in
theorem of_endpoints (v : s.Valid) (a : W.Bundle s.host)
    (l : W.Saturated s.host s.lo) (u : W.Saturated s.host s.hi) : W.Sat s :=
  ⟨v, a, (W.saturated_ker v.p v.epi).mp
    (by rw [← v.comap_lo]; exact l.comap v.i), u⟩

theorem eta : (W.η.slice s).Valid := h.valid.map W.η

theorem eta_lo : W.η.cut s.lo = (W.η.slice s).lo := (h.valid.lo_map W.η).symm

theorem eta_hi : W.η.cut s.hi = (W.η.slice s).hi := (h.valid.hi_map W.η).symm

theorem reg_lo : W.Reg s.host (W.η.slice s).lo :=
  h.host.reg_of_eq h.lo.le h.eta_lo

theorem reg_hi : W.Reg s.host (W.η.slice s).hi :=
  h.host.reg_of_eq h.hi.le h.eta_hi

theorem sat_lo : W.sat s.host (W.η.slice s).lo = s.lo := h.lo.sat_eq h.eta_lo

theorem sat_hi : W.sat s.host (W.η.slice s).hi = s.hi := h.hi.sat_eq h.eta_hi

theorem deg_lo : W.deg s.host (W.η.slice s).lo = W.charge s.lo := h.lo.deg_eq h.eta_lo

theorem deg_hi : W.deg s.host (W.η.slice s).hi = W.charge s.hi := h.hi.deg_eq h.eta_hi

theorem eta_pull_sat (x : W.Reg s.obj X) :
    W.η.cut (s.pull (W.sat s.obj X)) = (W.η.slice s).pull X := by
  rw [← h.valid.pull_map W.η x.sat_le, x.eta_sat]

theorem eta_push_sat (x : W.Reg s.host X) :
    W.η.cut (s.push (W.sat s.host X)) = (W.η.slice s).push X := by
  rw [← h.valid.push_map W.η x.sat_le, x.eta_sat]

theorem reg_pull (x : W.Reg s.obj X) : W.Reg s.host ((W.η.slice s).pull X) :=
  h.host.reg_of_eq (h.valid.pull_le _) (h.eta_pull_sat x)

theorem reg_push (x : W.Reg s.host X) : W.Reg s.obj ((W.η.slice s).push X) :=
  h.obj.reg_of_eq (h.valid.push_le _) (h.eta_push_sat x)

theorem reg_pull_iff (x : X ≤ (W.η.ob s.obj).full) :
    W.Reg s.host ((W.η.slice s).pull X) ↔ W.Reg s.obj X :=
  ⟨fun hr => h.eta.push_pull x ▸ h.reg_push hr, h.reg_pull⟩

theorem reg_push_iff (l : (W.η.slice s).lo ≤ X) (u : X ≤ (W.η.slice s).hi) :
    W.Reg s.obj ((W.η.slice s).push X) ↔ W.Reg s.host X :=
  ⟨fun hr => h.eta.pull_push l u ▸ h.reg_pull hr, h.reg_push⟩

theorem sat_pull (x : W.Reg s.obj X) :
    W.sat s.host ((W.η.slice s).pull X) = s.pull (W.sat s.obj X) :=
  (h.pull x.saturated).sat_eq (h.eta_pull_sat x)

theorem sat_push (x : W.Reg s.host X) (l : (W.η.slice s).lo ≤ X) :
    W.sat s.obj ((W.η.slice s).push X) = s.push (W.sat s.host X) :=
  (h.push x.saturated (by rw [← h.sat_lo]; exact h.reg_lo.sat_mono x l)).sat_eq
    (h.eta_push_sat x)

theorem deg_pull (x : W.Reg s.obj X) :
    W.deg s.host ((W.η.slice s).pull X) =
      W.deg s.obj X + W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_lo, deg, h.sat_pull x]
  exact h.valid.charge_pull W.charge x.sat_le

theorem deg_push' (x : W.Reg s.host X) :
    W.deg s.obj ((W.η.slice s).push X) =
      W.deg s.host (X ⊓ (W.η.slice s).hi ⊔ (W.η.slice s).lo) -
        W.deg s.host (W.η.slice s).lo := by
  rw [← h.eta.pull_push', h.deg_pull (h.reg_push x), add_sub_cancel_right]

theorem deg_push (x : W.Reg s.host X) (l : (W.η.slice s).lo ≤ X)
    (u : X ≤ (W.η.slice s).hi) :
    W.deg s.obj ((W.η.slice s).push X) =
      W.deg s.host X - W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_push' x, inf_eq_left.mpr u, sup_eq_left.mpr l]

theorem d_obj : W.d s.obj =
    W.deg s.host (W.η.slice s).hi - W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_hi, h.deg_lo]
  exact h.valid.charge_obj W.charge

theorem d_mid : W.d s.mid = W.deg s.host (W.η.slice s).hi := by
  rw [h.deg_hi]
  exact h.valid.charge_mid W.charge

theorem r_obj : W.r s.obj = len (W.η.slice s).hi - len (W.η.slice s).lo :=
  h.eta.rk_obj

theorem r_mid : W.r s.mid = len (W.η.slice s).hi := h.eta.rk_mid

theorem r_obj_le : W.r s.obj ≤ W.r s.host := h.eta.rk_obj_le

theorem same (e : s.Same t) : W.Sat t := by
  refine ⟨e.tgt, e.host ▸ h.host, e.obj ▸ h.obj, ?_⟩
  rw [← e.host, ← e.hi]
  exact h.hi

theorem flatten (k : W.Sat t) (e : s.Flatten t u) : W.Sat u := by
  refine ⟨e.tot, e.host.symm ▸ h.host, e.obj.symm ▸ k.obj, ?_⟩
  rw [e.host, e.hi]
  apply h.pull
  rw [e.mid]
  exact k.hi

theorem thenDo (k : W.Sat t) (e : s.obj = t.host) : W.Sat (s.thenDo t) :=
  h.flatten k (h.valid.flatten k.valid e)

variable (k : W.Sat t)
include k

theorem lo_eq (e : s.host = t.host)
    (g : (W.η.slice s).lo = (W.η.slice t).lo) : s.lo = t.lo := by
  rw [← h.sat_lo, ← k.sat_lo, e, g]

theorem hi_eq (e : s.host = t.host)
    (g : (W.η.slice s).hi = (W.η.slice t).hi) : s.hi = t.hi := by
  rw [← h.sat_hi, ← k.sat_hi, e, g]

theorem lo_le (e : s.host = t.host)
    (g : (W.η.slice s).lo ≤ (W.η.slice t).lo) : s.lo ≤ t.lo := by
  rw [k.lo.le_iff (by rw [← e]; exact h.lo.le), h.eta_lo, k.eta_lo]
  exact g
theorem hi_le (e : s.host = t.host)
    (g : (W.η.slice s).hi ≤ (W.η.slice t).hi) : s.hi ≤ t.hi := by
  rw [k.hi.le_iff (by rw [← e]; exact h.hi.le), h.eta_hi, k.eta_hi]
  exact g

theorem span_id (e : s.host = t.host)
    (l : (W.η.slice s).lo ≤ (W.η.slice t).lo)
    (u : (W.η.slice s).hi ≤ (W.η.slice t).hi) : s.Span t s.host.id :=
  h.valid.span_id k.valid e (h.lo_le k e l) (h.hi_le k e u)

theorem exists_over_iso (e : s.host = t.host)
    (l : (W.η.slice s).lo = (W.η.slice t).lo)
    (u : (W.η.slice s).hi = (W.η.slice t).hi) :
    ∃ g, s.Over t s.host.id g ∧ g.Iso :=
  h.valid.exists_over_iso k.valid e (h.lo_eq k e l) (h.hi_eq k e u)

variable {f g : W.C.Arr}

theorem span (a : (Arr.On (f) (s.host) (t.host)))
    (l : (W.η.arr f).map (W.η.slice s).lo ≤ (W.η.slice t).lo)
    (u : (W.η.arr f).map (W.η.slice s).hi ≤ (W.η.slice t).hi) :
    s.Span t f := by
  refine ⟨h.valid, k.valid, a, ?_, ?_⟩
  · rwa [k.lo.map_le_iff a h.lo.le, h.eta_lo, k.eta_lo]
  · rwa [k.hi.map_le_iff a h.hi.le, h.eta_hi, k.eta_hi]

theorem span_of_eta (a : (Arr.On (f) (s.host) (t.host)))
    (e : (W.η.slice s).Span (W.η.slice t) (W.η.arr f)) : s.Span t f :=
  h.span k a e.lo e.hi

theorem over_of_eta (a : (Arr.On (f) (s.host) (t.host))) (b : (Arr.On (g) (s.obj) (t.obj)))
    (e : (W.η.slice s).Over (W.η.slice t) (W.η.arr f) (W.η.arr g)) :
    s.Over t f g := by
  have p := (h.span_of_eta k a e.span).over
  rw [k.obj.ext b p.obj (e.unique (p.map W.η))]
  exact p

 
theorem integral {f g : W.G.Arr} (a : W.Integral s.host t.host f)
    (e : (W.η.slice s).Over (W.η.slice t) f g) :
    W.Integral s.obj t.obj g := by
  obtain ⟨r,b,rfl⟩ := a.lift
  have p := (h.span_of_eta k b e.span).over
  exact ⟨h.obj,k.obj,e.obj,_,p.obj,(p.map W.η).unique e⟩

theorem same_of_eta [W.Strict] (a : s.host = t.host)
    (e : (W.η.slice s).Same (W.η.slice t)) : s.Same t := by
  obtain ⟨g,p,i⟩ := h.exists_over_iso k a e.lo e.hi
  have m := p.map W.η
  focus (rewrite [Map.arr_id] at m; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  have z : g = s.obj.id := by
    rw [← p.obj.1]
    refine Strict.compare i ?_ ?_
    · rw [p.obj.1]
      exact m.unique e.toOver
    · rw [p.obj.1]
      simp [h.obj]
  rw [z] at p
  exact p.same (h.hi_eq k a e.hi)

end Sat

theorem Bundle.whole (h : W.Bundle A) : W.Sat A.whole :=
  ⟨A.valid_whole,h,h,by simpa using W.saturated_full A⟩

theorem eta_whole (W : Coh) (A : W.C.Ob) : W.η.slice A.whole = (W.η.ob A).whole :=
  W.η.slice_whole (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

variable (x : W.Reg A X)

@[simp] theorem preSlice_valid : (W.preSlice A X).Valid := A.valid_subSlice _
@[simp] theorem postSlice_valid : (W.postSlice A X).Valid := A.valid_quotSlice _
@[simp] theorem slice_valid : (W.slice A X Y).Valid := A.valid_slice _ _

@[simp] theorem lo_preSlice : (W.preSlice A X).lo = ⊥ := A.lo_subSlice _
@[simp] theorem hi_postSlice : (W.postSlice A X).hi = A.full := A.hi_quotSlice _

namespace Reg
include x

theorem hi_preSlice : (W.preSlice A X).hi = W.sat A X := Ob.hi_subSlice x.sat_le
theorem lo_postSlice : (W.postSlice A X).lo = W.sat A X := Ob.lo_quotSlice x.sat_le

theorem preSlice : W.Sat (W.preSlice A X) :=
  Sat.of_endpoints preSlice_valid x.bundle
    (by rw [lo_preSlice]; exact x.bundle.saturated_bot)
    (by rw [x.hi_preSlice]; exact x.saturated)

theorem postSlice : W.Sat (W.postSlice A X) :=
  Sat.of_endpoints postSlice_valid x.bundle
    (by rw [x.lo_postSlice]; exact x.saturated)
    (by rw [hi_postSlice]; exact W.saturated_full A)

theorem eta_preSlice [W.Strict] :
    W.η.slice (W.preSlice A X) = (W.η.ob A).subSlice X := by
  rw [Coh.preSlice, W.η.slice_subSlice x.sat_le, x.eta_sat]
theorem eta_postSlice [W.Strict] :
    W.η.slice (W.postSlice A X) = (W.η.ob A).quotSlice X := by
  rw [Coh.postSlice, W.η.slice_quotSlice x.sat_le, x.eta_sat]

theorem hi_slice : (W.slice A Y X).hi = W.sat A X := Ob.hi_slice x.sat_le

variable (y : W.Reg A Y)
include y

theorem eta_slice [W.Strict] :
    W.η.slice (W.slice A X Y) = (W.η.ob A).slice X Y := by
  rw [Coh.slice, W.η.slice_slice x.sat_le y.sat_le, x.eta_sat, y.eta_sat]

theorem eta_cell [W.Strict] :
    W.η.ob (W.cell A X Y) = (W.η.ob A).cell X Y :=
  congrArg Slice.obj (x.eta_slice y)

variable (l : X ≤ Y)
include l

theorem lo_slice : (W.slice A X Y).lo = W.sat A X := Ob.lo_slice (x.sat_mono y l) y.sat_le

theorem slice : W.Sat (W.slice A X Y) :=
  Sat.of_endpoints slice_valid x.bundle
    (by rw [x.lo_slice y l]; exact x.saturated)
    (by rw [y.hi_slice]; exact y.saturated)

theorem eta_lo_slice : (W.η.slice (W.slice A X Y)).lo = X := by
  rw [← (x.slice y l).eta_lo, x.lo_slice y l, x.eta_sat]

theorem eta_hi_slice : (W.η.slice (W.slice A X Y)).hi = Y := by
  rw [← (x.slice y l).eta_hi, y.hi_slice, y.eta_sat]

theorem cell : W.Bundle (W.cell A X Y) := (x.slice y l).obj

theorem r_cell : W.r (W.cell A X Y) = len Y - len X := by
  rw [← obj_slice, (x.slice y l).r_obj, x.eta_hi_slice y l, x.eta_lo_slice y l]

theorem d_cell : W.d (W.cell A X Y) = W.deg A Y - W.deg A X := by
  rw [← obj_slice, (x.slice y l).d_obj, x.eta_hi_slice y l, x.eta_lo_slice y l, host_slice]

end Reg

theorem Sat.over_slice (h : W.Sat s) :
    ∃ g, s.Over (W.slice s.host (W.η.slice s).lo (W.η.slice s).hi) s.host.id g ∧ g.Iso := by
  let l := (W.η.slice s).lo_le_hi
  exact h.exists_over_iso (h.reg_lo.slice h.reg_hi l) rfl
    (h.reg_lo.eta_lo_slice h.reg_hi l).symm (h.reg_lo.eta_hi_slice h.reg_hi l).symm

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EpiKernel --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.RightExact] [C.Reg] {f g : C.Arr}

theorem ker_mul_id_rect (ef : f.Epi) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  exact ef.ker_mul_id Y

theorem ker_id_mul_rect (eg : g.Epi) (X : C.Ob) :
    (X.id * g).ker = X.full * g.ker := by
  exact eg.ker_id_mul X

theorem ker_mul_rect (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.ker * g.src.full ⊔ f.src.full * g.ker := by
  exact ef.ker_mul eg

end Conjectures.Bsd.SeedC03.Sheet.Arr.Epi

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable [C.Tensor] {s' t' u' : C.Slice} {f' g' : C.Arr}

@[simp] theorem host_mul (s t : C.Slice) :
    (s * t).host = s.host * t.host := rfl

@[simp] theorem mid_mul (s t : C.Slice) :
    (s * t).mid = s.mid * t.mid := rfl

@[simp] theorem obj_mul (s t : C.Slice) :
    (s * t).obj = s.obj * t.obj := rfl

@[simp] theorem i_mul (s t : C.Slice) :
    (s * t).i = s.i * t.i := rfl

@[simp] theorem p_mul (s t : C.Slice) :
    (s * t).p = s.p * t.p := rfl

@[simp] theorem host_one :
    (1 : C.Slice).host = 1 := rfl

@[simp] theorem mid_one :
    (1 : C.Slice).mid = 1 := rfl

@[simp] theorem obj_one :
    (1 : C.Slice).obj = 1 := rfl

@[simp] theorem i_one :
    (1 : C.Slice).i = 1 := rfl

@[simp] theorem p_one :
    (1 : C.Slice).p = 1 := rfl

theorem whole_mul (X Y : C.Ob) : (X*Y).whole = X.whole*Y.whole :=
  Slice.ext rfl rfl rfl (Ob.id_mul X Y) (Ob.id_mul X Y)

theorem whole_one : (1 : C.Ob).whole = 1 :=
  Slice.ext rfl rfl rfl Ob.id_one Ob.id_one

@[simp] theorem valid_one : (1 : C.Slice).Valid := by rw [← whole_one]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem Valid.mul_flat [C.RightExact] (hs : s.Valid) (ht : t.Valid)
    (x : s.host.Flat) (y : t.mid.Flat) : (s*t).Valid := by
  refine ⟨hs.i.mul ht.i, hs.p.mul ht.p, ?_, hs.epi.mul ht.epi⟩
  rw [i_mul, Arr.mul_eq_comp', hs.i.tgt, ht.i.src]
  exact (x.mono_id_mul ht.mono).comp (y.mono_mul_id hs.mono) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Valid.mul_whole (h : s.Valid) (x : X.Flat) : (s*X.whole).Valid :=
  ⟨h.i.mul X.valid_whole.i, h.p.mul X.valid_whole.p,
    x.mono_mul_id h.mono, x.epi_mul_id h.epi⟩

theorem Valid.whole_mul (h : s.Valid) (x : X.Flat) : (X.whole*s).Valid :=
  ⟨X.valid_whole.i.mul h.i, X.valid_whole.p.mul h.p,
    x.mono_id_mul h.mono, x.epi_id_mul h.epi⟩

theorem Over.mul_of_valid (l : Over s t f g) (r : Over s' t' f' g')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Over (s*s') (t*t') (f*f') (g*g') := by
  obtain ⟨a,ha,ia,pa⟩ := l.sq
  obtain ⟨b,hb,ib,pb⟩ := r.sq
  have := l.arr; have := r.arr; have := l.obj; have := r.obj
  have := l.src; have := l.tgt; have := r.src; have := r.tgt
  refine ⟨vs,vt,l.arr.mul r.arr,l.obj.mul r.obj,a*b,ha.mul hb,?_,?_⟩
  · focus (rewrite [i_mul,i_mul,← Arr.comp_mul_comp,ia,ib,Arr.comp_mul_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [p_mul,p_mul,← Arr.comp_mul_comp,pa,pb,Arr.comp_mul_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem Valid.over_swap_of_valid (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) (w : (t*s).Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  ⟨v,w, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), s.mid.swap t.mid, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), Ob.swap_nat_on hs.i ht.i,
    Ob.swap_nat_on hs.p ht.p⟩

theorem SubFlat.mul_of_valid (l : SubFlat s t u) (r : SubFlat s' t' u')
    (vs : (s*s').Valid) (vt : (t*t').Valid) (vu : (u*u').Valid) :
    SubFlat (s*s') (t*t') (u*u') := by
  obtain ⟨g, lg, rg⟩ := l.witness
  obtain ⟨k, lk, rk⟩ := r.witness
  have valid : (u.mid.whole*u'.mid.whole).Valid := by rw [← whole_mul]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  apply SubFlat.of_witness (g := g*k) vu <;> rw [mid_mul,whole_mul]
  · exact lg.mul_of_valid lk valid vs
  · exact rg.mul_of_valid rk valid vt

theorem Same.mul_of_valid (l : Same s t) (r : Same s' t')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Same (s*s') (t*t') := by
  have h := l.toOver.mul_of_valid r.toOver vs vt
  have k := l.symm.toOver.mul_of_valid r.symm.toOver vt vs
  rw [← Ob.id_mul,← Ob.id_mul] at h k
  exact h.same (le_antisymm h.hi k.hi)

section
variable [C.Biexact]

theorem Valid.mul (hs : s.Valid) (ht : t.Valid) : (s*t).Valid :=
  hs.mul_flat ht (_s_flat_biexact _) (_s_flat_biexact _)

theorem Over.mul (l : Over s t f g) (r : Over s' t' f' g') :
    Over (s*s') (t*t') (f*f') (g*g') :=
  l.mul_of_valid r (l.src.mul r.src) (l.tgt.mul r.tgt)

theorem Span.mul (l : Span s t f) (r : Span s' t' f') : Span (s*s') (t*t') (f*f') :=
  (l.over.mul r.over).span

theorem Valid.over_swap (hs : s.Valid) (ht : t.Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  hs.over_swap_of_valid ht (hs.mul ht) (ht.mul hs)

theorem SubFlat.mul (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat (s*s') (t*t') (u*u') :=
  l.mul_of_valid r (l.fst.mul r.fst) (l.snd.mul r.snd) (l.tot.mul r.tot)

theorem Same.mul (l : Same s t) (r : Same s' t') : Same (s*s') (t*t') :=
  l.mul_of_valid r (l.src.mul r.src) (l.tgt.mul r.tgt)

theorem Flatten.over_mul (l : Flatten s t u) (r : Flatten s' t' u') {v : C.Slice}
    (vflat : Flatten (s*s') (t*t') v) :
    Over (u*u') v (u*u').host.id (u*u').obj.id :=
  (l.sub.mul r.sub).over_id vflat
end

section
variable [C.Rectangle]

theorem hi_mul (s t : C.Slice) : (s*t).hi = s.hi*t.hi := Arr.im_mul _ _

namespace Valid
variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem push_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V := by
  focus (rewrite [push,push,push,p_mul,← Arr.map_mul_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  congr 1
  apply (v.mono.map_inj
    (U := (s * t).i.comap (U * V))
    (V := s.i.comap U * t.i.comap V)
    (by rw [v.i.src, ← v.i.src]; exact (s * t).i.comap_le_full _)
    (by rw [v.i.src, mid_mul, Ob.full_mul]; exact mul_le_mul' (hs.i.src ▸ s.i.comap_le_full U) (ht.i.src ▸ t.i.comap_le_full V))).mp
  have h : U*V ≤ (s*t).hi := by rw [hi_mul]; exact mul_le_mul' hu hv
  focus (rewrite [Arr.map_comap_of_le h, i_mul, Arr.map_mul_cut,
    Arr.map_comap_of_le hu, Arr.map_comap_of_le hv]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem pull_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo := by
  have e := hs.push_mul_of_valid ht v (s.pull_le_hi U) (t.pull_le_hi V)
  rw [hs.push_pull hu, ht.push_pull hv] at e
  have h : s.pull U * t.pull V ≤ (s*t).hi := by
    rw [hi_mul]
    exact mul_le_mul' (s.pull_le_hi _) (t.pull_le_hi _)
  rw [← e,v.pull_push',inf_eq_left.mpr h]

theorem lo_mul [C.Reg] [C.RightExact] :
    (s*t).lo = s.lo * t.hi ⊔ s.hi * t.lo := by
  focus (rewrite [lo_eq,i_mul,p_mul,hs.epi.ker_mul_rect ht.epi,Arr.map_sup,hs.p_src,ht.p_src,
    Arr.map_mul_cut,Arr.map_mul_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable [C.Biexact]

theorem push_mul (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V :=
  hs.push_mul_of_valid ht (hs.mul ht) hu hv

theorem pull_mul (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo :=
  hs.pull_mul_of_valid ht (hs.mul ht) hu hv

theorem push_mul_any [C.PureRects] (hu : U ≤ s.host.full) (hv : V ≤ t.host.full) :
    (s*t).push (U*V) = s.push U * t.push V := by
  focus (rewrite [← (hs.mul ht).push_inf_hi,hi_mul,
    Cut.mul_inf_mul_cut hu hs.hi_le hv ht.hi_le,
    hs.push_mul ht inf_le_right inf_le_right, hs.push_inf_hi, ht.push_inf_hi]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Valid

section
variable [C.Reg] [C.RightExact]

theorem Valid.lo_mul_whole (hs : s.Valid) (X : C.Ob) :
    (s*X.whole).lo = s.lo * X.full := by
  simp [hs.lo_mul X.valid_whole]

theorem Valid.lo_whole_mul (hs : s.Valid) (X : C.Ob) :
    (X.whole*s).lo = X.full * s.lo := by
  simp [X.valid_whole.lo_mul hs]

theorem Valid.pull_mul_whole (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (s*X.whole).pull (U*X.full) = s.pull U * X.full := by
  rw [hs.pull_mul_of_valid (V := X.full) X.valid_whole (hs.mul_whole x) hu le_rfl, Ob.pull_whole,
      inf_idem,hs.lo_mul_whole,sup_eq_left.mpr (mul_le_mul' (s.lo_le_pull _) le_rfl)]

theorem Valid.pull_whole_mul (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (X.whole*s).pull (X.full*U) = X.full * s.pull U := by
  rw [X.valid_whole.pull_mul_of_valid (U := X.full) hs (hs.whole_mul x) le_rfl hu, Ob.pull_whole,
      inf_idem,hs.lo_whole_mul,sup_eq_left.mpr (mul_le_mul' le_rfl (s.lo_le_pull _))]

theorem Flatten.mul_whole (h : Flatten s t u) (x : X.Flat) :
    Flatten (s*X.whole) (t*X.whole) (u*X.whole) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (h.sub.mul_of_valid w.sub (h.fst.mul_whole x) (h.snd.mul_whole x)
    (h.tot.mul_whole x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_mul_whole x,h.hi]
  rw [h.mid]; exact h.snd.hi_le

theorem Flatten.whole_mul (h : Flatten s t u) (x : X.Flat) :
    Flatten (X.whole*s) (X.whole*t) (X.whole*u) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (w.sub.mul_of_valid h.sub (h.fst.whole_mul x) (h.snd.whole_mul x)
    (h.tot.whole_mul x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_whole_mul x,h.hi]
  rw [h.mid]; exact h.snd.hi_le
end

end

theorem Valid.over_plusMul_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (((HasPlus.plus (s) (t)))*u).Valid) (b : ((HasPlus.plus (s*u) (t*u))).Valid) :
    Over (((HasPlus.plus (s) (t)))*u) ((HasPlus.plus (s*u) (t*u)))
      (Ob.plusMul s.host t.host u.host) (Ob.plusMul s.obj t.obj u.obj) ∧
    (Ob.plusMul s.host t.host u.host).map (((HasPlus.plus (s) (t)))*u).hi = ((HasPlus.plus (s*u) (t*u))).hi := by
  have e : (Arr.comp (Ob.plusMul s.host t.host u.host) ((((HasPlus.plus (s) (t)))*u).i)) =
      (Arr.comp (((HasPlus.plus (s*u) (t*u))).i) (Ob.plusMul s.mid t.mid u.mid)) :=
    Ob.plusMul_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),_,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),e,Ob.plusMul_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
    rfl

theorem Valid.over_mulPlus_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (u*((HasPlus.plus (s) (t)))).Valid) (b : ((HasPlus.plus (u*s) (u*t))).Valid) :
    Over (u*((HasPlus.plus (s) (t)))) ((HasPlus.plus (u*s) (u*t)))
      (Ob.mulPlus u.host s.host t.host) (Ob.mulPlus u.obj s.obj t.obj) ∧
    (Ob.mulPlus u.host s.host t.host).map (u*((HasPlus.plus (s) (t)))).hi = ((HasPlus.plus (u*s) (u*t))).hi := by
  have e : (Arr.comp (Ob.mulPlus u.host s.host t.host) ((u*((HasPlus.plus (s) (t)))).i)) =
      (Arr.comp (((HasPlus.plus (u*s) (u*t))).i) (Ob.mulPlus u.mid s.mid t.mid)) :=
    Ob.mulPlus_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),_,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),e,Ob.mulPlus_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
    rfl

end Conjectures.Bsd.SeedC03.Sheet.Slice

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapTensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Slice
variable {C D : Sheet} [C.Tensor] [D.Tensor]
  (F : C.Map D) [F.Sym] {s t : C.Slice}

theorem over_split (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t)
    (v : (F.slice (s*t)).Valid) (w : (F.slice s * F.slice t).Valid) :
    Over (F.slice (s*t)) (F.slice s * F.slice t)
      (F.split s.host t.host) (F.split s.obj t.obj) :=
  ⟨v,w,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),F.split s.mid t.mid,by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)),
    (F.split_nat_on h.i k.i a.mid a.host b.mid b.host).symm,
    (F.split_nat_on h.p k.p a.mid a.obj b.mid b.obj).symm⟩

variable [F.StrictMul]

theorem slice_one : F.slice 1 = 1 :=
  Slice.ext F.ob_one F.ob_one F.ob_one F.arr_one F.arr_one

theorem slice_mul (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t) :
    F.slice (s*t) = F.slice s * F.slice t := by
  refine Slice.ext (F.ob_mul a.host b.host) (F.ob_mul a.mid b.mid)
    (F.ob_mul a.obj b.obj) ?_ ?_
  · focus (rewrite [i_slice,i_mul,i_mul,i_slice,i_slice,arr_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · focus (rewrite [p_slice,p_mul,p_mul,p_slice,p_slice,arr_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Slice
variable {W : Coh} {s t : W.C.Slice} {A B : W.C.Ob}

namespace Sat

theorem plus (h : W.Sat s) (k : W.Sat t) : W.Sat ((HasPlus.plus (s) (t))) := by
  refine ⟨h.valid.plus k.valid, h.host.plus k.host, h.obj.plus k.obj, ?_⟩
  rw [h.valid.hi_plus k.valid]
  exact h.hi.box k.hi

theorem eta_plus [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice ((HasPlus.plus (s) (t))) = (HasPlus.plus (W.η.slice s) (W.η.slice t)) :=
  W.η.slice_plus h.valid k.valid (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem mul (h : W.Sat s) (k : W.Sat t) : W.Sat (s * t) := by
  refine ⟨h.valid.mul_flat k.valid h.host.flat k.mid.flat,
    h.host.mul k.host, h.obj.mul k.obj, ?_⟩
  rw [hi_mul]
  exact h.hi.mul k.hi h.host k.host

theorem eta_mul [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice (s*t) = W.η.slice s * W.η.slice t :=
  W.η.slice_mul h.valid k.valid (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem cell_iso (h : W.Sat s) :
    ∃ g, ((Arr.On (g) (W.cell s.host (W.η.slice s).lo (W.η.slice s).hi) (s.obj))) ∧ g.Iso := by
  obtain ⟨g,o,i⟩ := h.over_slice
  exact ⟨g.inv, ⟨by focus (rewrite [Arr.src_inv, o.obj.tgt, obj_slice]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))),
    by focus (rewrite [Arr.tgt_inv, o.obj.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))⟩, i.inv⟩

end Sat

namespace Reg
variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem cell_iso_mul (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, ((Arr.On (g) (W.cell (A*B) (X*Y' ⊔ X'*Y) (X'*Y')) (W.cell A X X' * W.cell B Y Y'))) ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).cell_iso
  rw [p.eta_mul q,hi_mul,p.eta.lo_mul q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h

theorem cell_iso_mul_full (x : W.Reg A X) (x' : W.Reg A X') (a : X ≤ X') (b : W.Bundle B) :
    ∃ g, Arr.On g (W.cell (A*B) (X * (W.η.ob B).full) (X' * (W.η.ob B).full))
      (W.cell A X X' * B) ∧ g.Iso := by
  have p := x.slice x' a
  have h := (p.mul b.whole).cell_iso
  rw [p.eta_mul b.whole, eta_whole, hi_mul, p.eta.lo_mul_whole,
    x.eta_lo_slice x' a, x.eta_hi_slice x' a, Ob.hi_whole] at h
  exact h

theorem cell_iso_full_mul (y : W.Reg B Y) (y' : W.Reg B Y') (b : Y ≤ Y') (a : W.Bundle A) :
    ∃ g, Arr.On g (W.cell (A*B) ((W.η.ob A).full * Y) ((W.η.ob A).full * Y'))
      (A * W.cell B Y Y') ∧ g.Iso := by
  have p := y.slice y' b
  have h := (a.whole.mul p).cell_iso
  rw [a.whole.eta_mul p, eta_whole, hi_mul, p.eta.lo_whole_mul,
    y.eta_lo_slice y' b, y.eta_hi_slice y' b, Ob.hi_whole] at h
  exact h

theorem cell_iso_plus (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, Arr.On g (W.cell ((HasPlus.plus (A) (B))) ((W.η.ob A).box (W.η.ob B) X Y)
      ((W.η.ob A).box (W.η.ob B) X' Y')) (HasPlus.plus (W.cell A X X') (W.cell B Y Y')) ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.plus q).cell_iso
  rw [p.eta_plus q,p.eta.hi_plus q.eta,p.eta.lo_plus q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h

variable (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
  (a : X ≤ X') (b : Y ≤ Y')
include x x' y y' a b

theorem sat_ells :
    W.sat (A*B) (X*Y' ⊔ X'*Y) = W.sat A X * W.sat B Y' ⊔ W.sat A X' * W.sat B Y := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).sat_lo
  rw [p.eta_mul q,p.eta.lo_mul q.eta,p.valid.lo_mul q.valid,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b,
    x.lo_slice x' a,x'.hi_slice,y.lo_slice y' b,y'.hi_slice] at h
  exact h

theorem sat_sup_ells :
    W.sat (A*B) (X*Y' ⊔ X'*Y) = W.sat (A*B) (X*Y') ⊔ W.sat (A*B) (X'*Y) := by
  rw [x.sat_ells x' y y' a b, x.sat_mul y', x'.sat_mul y]

theorem deg_ells :
    W.deg (A*B) (X*Y' ⊔ X'*Y) =
      W.deg (A*B) (X*Y') + W.deg (A*B) (X'*Y) - W.deg (A*B) (X*Y) := by
  obtain ⟨g,p,i⟩ := x.cell_iso_mul x' y y' a b
  have h := W.d_iso p i
  have l : X*Y' ⊔ X'*Y ≤ X'*Y' := sup_le (mul_le_mul_left a _) (mul_le_mul_right b _)
  rw [((x.mul y').sup (x'.mul y)).d_cell (x'.mul y') l,x'.deg_mul y',
    W.d_mul (x.cell x' a), x.r_cell x' a, x.d_cell x' a, y.r_cell y' b, y.d_cell y' b] at h
  rw [x.deg_mul y', x'.deg_mul y, x.deg_mul y]
  linarith only [h]

omit [W.Strict] in
theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  rw [Cut.mul_inf_mul_cut x.le x'.le y'.le y.le, inf_eq_left.mpr a, inf_eq_right.mpr b]

theorem inf_ells_sat :
    W.sat A X * W.sat B Y' ⊓ W.sat A X' * W.sat B Y = W.sat A X * W.sat B Y := by
  rw [← x.sat_mul y', ← x'.sat_mul y, ← x.sat_mul y,
    ← (x.mul y').sat_inf (x'.mul y), x.inf_ells x' y y' a b]

end Reg

namespace Saturated
variable [W.Strict] {X X' Y Y' : W.C.Cut}
  (x : W.Saturated A X) (x' : W.Saturated A X')
  (y : W.Saturated B Y) (y' : W.Saturated B Y')
  (a : X ≤ X') (b : Y ≤ Y') (ha : W.Bundle A) (hb : W.Bundle B)
include x x' y y' a b ha hb

theorem ells : W.Saturated (A*B) (X*Y' ⊔ X'*Y) := by
  have p := ha.reg x.le
  have p' := ha.reg x'.le
  have q := hb.reg y.le
  have q' := hb.reg y'.le
  have h := ((p.mul q').sup (p'.mul q)).saturated
  rwa [p.sat_ells p' q q' (W.η.cut_mono a) (W.η.cut_mono b), x.sat_eq rfl,
    x'.sat_eq rfl, y.sat_eq rfl, y'.sat_eq rfl] at h

theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  have h := (ha.reg x.le).inf_ells_sat (ha.reg x'.le) (hb.reg y.le) (hb.reg y'.le)
    (W.η.cut_mono a) (W.η.cut_mono b)
  rwa [x.sat_eq rfl, x'.sat_eq rfl, y.sat_eq rfl, y'.sat_eq rfl] at h

end Saturated
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

namespace Bundle
variable (h : W.Bundle A)
include h

theorem reg_hi (t) : W.Reg A (W.hi A t) := h.good.hi_reg t

theorem reg_lo (t) : W.Reg A (W.lo A t) := h.good.lo_reg t

theorem hi_le_full (t) : W.hi A t ≤ (W.η.ob A).full := (h.reg_hi t).le

theorem lo_le_full (t) : W.lo A t ≤ (W.η.ob A).full := (h.reg_lo t).le

theorem slope_Ici (t) : (W.slope A).μ.real (Set.Ici t) = len (W.hi A t) := h.fullOn.Ici t

theorem slope_Ioi (t) : (W.slope A).μ.real (Set.Ioi t) = len (W.lo A t) := h.fullOn.Ioi t

theorem lower_iff_hi : (W.slope A).Lower t ↔ W.hi A t = (W.η.ob A).full :=
  h.fullOn.lower_iff_hi

theorem upper_iff_lo : (W.slope A).Upper t ↔ W.lo A t = ⊥ :=
  h.fullOn.upper_iff_lo

end Bundle

namespace Integral
variable {f : W.G.Arr} (i : W.Integral A B f)
include i

omit [W.Metric] in
theorem score_le (hx : W.Reg A X) (hy : W.Reg B Y) (t) :
    (W.D A).score t X + (W.D B).score t Y ≤
      (W.D A).score t (X ⊓ f.comap Y) + (W.D B).score t (Y ⊔ f.map X) := by
  have e := f.gap_map ((show X ≤ f.src.full by rw [i.on.src]; exact hx.le)) Y
  rw [gap_eq_sup, sup_comm, gap_eq] at e
  obtain ⟨g,hg,rfl⟩ := i.lift
  simp only [Deg.score, D_deg]
  linear_combination W.map_supermod hg hx hy + t * e

theorem opt (hx : (W.D A).Opt t X) (hy : (W.D B).Opt t Y) :
    (W.D A).Opt t (X ⊓ f.comap Y) ∧ (W.D B).Opt t (Y ⊔ f.map X) := by
  have x : W.Reg A X := hx.1
  have y : W.Reg B Y := hy.1
  have p := i.score_le x y t
  rw [hx.2, hy.2] at p
  obtain ⟨g,hg,rfl⟩ := i.lift
  have k := x.inf (y.comap i.left hg)
  have l := y.sup (x.map i.right hg)
  have p1 := i.left.good.score_le_H t k
  have p2 := i.right.good.score_le_H t l
  exact ⟨⟨k, by linarith⟩,⟨l, by linarith⟩⟩

theorem map_hi (t) : f.map (W.hi A t) ≤ W.hi B t :=
  le_sup_right.trans (i.right.good.le_hi
    (i.opt (i.left.good.hi_opt t) (i.right.good.hi_opt t)).2)

theorem lo_le_comap (t) : W.lo A t ≤ f.comap (W.lo B t) :=
  (i.left.good.lo_le
    (i.opt (i.left.good.lo_opt t) (i.right.good.lo_opt t)).1).trans inf_le_right

theorem map_lo (t) : f.map (W.lo A t) ≤ W.lo B t :=
  Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans (i.lo_le_comap t))

theorem tailLE (m : f.Mono) : (W.slope A).TailLE (W.slope B) := by
  intro t
  rw [i.left.slope_Ici, i.right.slope_Ici, ← m.len_map]
  · exact len_mono (i.map_hi t)
  · rw [i.on.src]; exact i.left.hi_le_full t

theorem upper (m : f.Mono) (h : (W.slope B).Upper t) : (W.slope A).Upper t := by
  rw [i.right.upper_iff_lo] at h
  rw [i.left.upper_iff_lo]
  have k := i.lo_le_comap t
  rwa [h, Arr.comap_bot, m.ker, le_bot_iff] at k

theorem lower (e : f.Epi) (h : (W.slope A).Lower t) : (W.slope B).Lower t := by
  rw [i.left.lower_iff_hi] at h
  rw [i.right.lower_iff_hi]
  have k := i.map_hi t
  rw [h, Arr.map_full i.on.src, e.im, i.on.tgt] at k
  exact le_antisymm (i.right.hi_le_full t) k

theorem zero (ha : (W.slope A).Lower t) (hb : (W.slope B).Upper s) (lt : s < t) :
    f = (W.η.ob A).zero (W.η.ob B) := by
  have k := (i.map_hi t).trans (i.right.good.lo_hi lt)
  change f.map (W.hi A t) ≤ W.lo B s at k
  rw [i.left.lower_iff_hi.mp ha, i.right.upper_iff_lo.mp hb, Arr.map_full i.on.src] at k
  exact (Arr.eq_zero_iff_im i.on).mpr (le_bot_iff.mp k)

end Integral

variable (W) in
theorem bundle_arr_zero (h : W.Bundle A) (k : W.Bundle B)
    (ha : (W.slope A).Lower t) (hb : (W.slope B).Upper s) (lt : s < t)
    {f} (hf : (Arr.On (f) (A) (B))) : f = A.zero B := by
  apply k.ext hf (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [W.η.arr_zeroT]
  exact (W.integral_eta h k hf).zero ha hb lt

theorem Below.hi (h : W.Below A B) (t) : W.hi A t ≤ W.hi B t := by
  have p := h.map_hi t
  rwa [Ob.map_id, inf_eq_left.mpr (h.left.hi_le_full t)] at p

theorem Below.lo (h : W.Below A B) (t) : W.lo A t ≤ W.lo B t := by
  have p := h.map_lo t
  rwa [Ob.map_id, inf_eq_left.mpr (h.left.lo_le_full t)] at p

theorem Below.tailLE (h : W.Below A B) : (W.slope A).TailLE (W.slope B) :=
  h.toIntegral.tailLE (Ob.mono_id _)

namespace Isom
variable {f : W.G.Arr} (i : W.Isom A B f)
include i

theorem slope_eq : W.slope A = W.slope B :=
  (i.tailLE i.iso.mono).antisymm (i.inv.tailLE i.inv.iso.mono)

theorem map_hi_eq (t) : f.map (W.hi A t) = W.hi B t := by
  apply eq_of_len_eq (i.map_hi t)
  rw [i.iso.mono.len_map, ← i.left.slope_Ici, ← i.right.slope_Ici, i.slope_eq]
  rw [i.on.src]; exact i.left.hi_le_full t

theorem map_lo_eq (t) : f.map (W.lo A t) = W.lo B t := by
  apply eq_of_len_eq (i.map_lo t)
  rw [i.iso.mono.len_map, ← i.left.slope_Ioi, ← i.right.slope_Ioi, i.slope_eq]
  rw [i.on.src]; exact i.left.lo_le_full t

end Isom

variable (W) in
theorem slope_iso (h : W.Bundle A) {f} (hf : (Arr.On (f) (A) (B))) (i : f.Iso) :
    W.slope A = W.slope B :=
  (W.isom_eta h hf i).slope_eq

variable [W.Strict]

omit [W.Metric] in
private theorem plus_cut (P : W.C.Ob → W.G.Cut)
    (hle : ∀ {A}, W.Bundle A → P A ≤ (W.η.ob A).full)
    (mono : ∀ {A B f}, W.Integral A B f → f.map (P A) ≤ P B)
    (ha : W.Bundle A) (hb : W.Bundle B) :
    P ((HasPlus.plus (A) (B))) = (W.η.ob A).box (W.η.ob B) (P A) (P B) := by
  have k := ha.plus hb
  have aux {A B} (h : W.Bundle A) (l : W.Bundle B) {f}
      (hf : (Arr.On (f) (A) (B))) : (W.η.arr f).map (P A) ≤ P B :=
    mono (W.integral_eta h l hf)
  apply le_antisymm
  · apply (Ob.le_box_iff (by rw [← W.η.ob_plusT]; exact hle k)).mpr
    rw [← W.η.arr_fstT, ← W.η.arr_sndT]
    exact ⟨aux k ha (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), aux k hb (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))⟩
  · rw [Ob.box, ← W.η.arr_inlT, ← W.η.arr_inrT]
    exact sup_le (aux ha k (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) (aux hb k (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable (W)

theorem hi_plus (ha : W.Bundle A) (hb : W.Bundle B) (t) :
    W.hi ((HasPlus.plus (A) (B))) t = (W.η.ob A).box (W.η.ob B) (W.hi A t) (W.hi B t) :=
  plus_cut (fun A => W.hi A t) (fun h => h.hi_le_full t) (fun i => i.map_hi t) ha hb

theorem lo_plus (ha : W.Bundle A) (hb : W.Bundle B) (t) :
    W.lo ((HasPlus.plus (A) (B))) t = (W.η.ob A).box (W.η.ob B) (W.lo A t) (W.lo B t) :=
  plus_cut (fun A => W.lo A t) (fun h => h.lo_le_full t) (fun i => i.map_lo t) ha hb

theorem slope_plus (ha : W.Bundle A) (hb : W.Bundle B) :
    W.slope ((HasPlus.plus (A) (B))) = W.slope A + W.slope B := by
  have h (t) : (W.slope ((HasPlus.plus (A) (B)))).μ.real (Set.Ici t) =
      (W.slope A + W.slope B).μ.real (Set.Ici t) := by
    rw [(ha.plus hb).slope_Ici, W.hi_plus ha hb, SLaw.μ_add, MeasureTheory.measureReal_add_apply,
      ha.slope_Ici, hb.slope_Ici]
    exact Ob.len_box (W.η.ob A) (W.η.ob B) (W.hi A t) (W.hi B t) (ha.hi_le_full t) (hb.hi_le_full t)
  exact SLaw.TailLE.antisymm (fun t => (h t).le) (fun t => (h t).ge)

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Slice --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Set

variable {W : Coh} {s : W.C.Slice} {A : W.C.Ob} {x y : W.G.Cut}
variable {ι : Type*} [Fintype ι]

namespace Sat
variable (h : W.Sat s)
include h

lemma sliced : (W.D s.host).Sliced (W.η.slice s) (W.D s.obj) where
  valid := h.eta
  lo := h.reg_lo
  hi := h.reg_hi
  reg _ := ⟨fun hx => ⟨(show W.Reg _ _ from hx).le,h.reg_pull hx⟩,
    fun ⟨l,r⟩ => (h.reg_pull_iff l).mp r⟩
  deg hx := (eq_sub_iff_add_eq).mpr (h.deg_pull hx).symm

variable [W.Metric]

lemma H (t : ℝ) :
    (W.D s.obj).H t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).H t -
        (W.D s.host).score t (W.η.slice s).lo :=
  h.sliced.H h.host.good.feasible t

lemma P (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D s.obj).P (p.map (W.η.slice s).push) t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).P p t -
        (W.D s.host).pObj p t (W.η.slice s).lo :=
  h.sliced.P h.host.good.feasible p t

lemma P_pull (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D s.obj).P p t =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).P (p.map (W.η.slice s).pull) t -
        (W.D s.host).score (-t) (W.η.slice s).lo :=
  h.sliced.P_pull h.host.good.feasible p t

lemma pull_hi (t : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).hi t) =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).hi t :=
  h.sliced.pull_hi h.host.good.closedLaw t

lemma pull_lo (t : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).lo t) =
      ((W.D s.host).restrict
        (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).lo t :=
  h.sliced.pull_lo h.host.good.closedLaw t

end Sat

namespace Reg
variable (hx : W.Reg A x)
include hx

lemma eta_lo_preSlice : (W.η.slice (W.preSlice A x)).lo = ⊥ := by
  rw [← hx.preSlice.eta_lo, lo_preSlice, W.η.cut_bot]

lemma eta_hi_preSlice : (W.η.slice (W.preSlice A x)).hi = x := by
  rw [← hx.preSlice.eta_hi, hx.hi_preSlice, hx.eta_sat]

lemma eta_lo_postSlice : (W.η.slice (W.postSlice A x)).lo = x := by
  rw [← hx.postSlice.eta_lo, hx.lo_postSlice, hx.eta_sat]

lemma eta_hi_postSlice :
    (W.η.slice (W.postSlice A x)).hi = (W.η.ob A).full := by
  rw [← hx.postSlice.eta_hi, hi_postSlice, W.η.cut_full (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]

lemma eta_pull_preSlice :
    (W.η.slice (W.preSlice A x)).pull = (W.η.arr (W.inc A x)).map := by
  funext z
  have e : (W.η.arr (W.inc A x)).src = W.η.ob (W.pre A x) := hx.preSlice.eta.i.src
  change (W.η.arr (W.inc A x)).map ((W.η.arr (W.pre A x).id).comap z) = _
  rw [W.η.arr_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Ob.comap_id, ← e, Arr.map_inf_src]

lemma eta_push_preSlice :
    (W.η.slice (W.preSlice A x)).push = (W.η.arr (W.inc A x)).comap := by
  funext z
  have e : (W.η.arr (W.inc A x)).src = W.η.ob (W.pre A x) := hx.preSlice.eta.i.src
  change (W.η.arr (W.pre A x).id).map ((W.η.arr (W.inc A x)).comap z) = _
  rw [W.η.arr_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Ob.map_id, ← e]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

lemma eta_pull_postSlice :
    (W.η.slice (W.postSlice A x)).pull = (W.η.arr (W.proj A x)).comap := by
  funext z
  have e : (W.η.arr (W.proj A x)).src = W.η.ob A := hx.postSlice.eta.p.src
  change (W.η.arr A.id).map ((W.η.arr (W.proj A x)).comap z) = _
  rw [W.η.arr_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Ob.map_id, ← e]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

lemma eta_push_postSlice :
    (W.η.slice (W.postSlice A x)).push = (W.η.arr (W.proj A x)).map := by
  funext z
  have e : (W.η.arr (W.proj A x)).src = W.η.ob A := hx.postSlice.eta.p.src
  change (W.η.arr (W.proj A x)).map ((W.η.arr A.id).comap z) = _
  rw [W.η.arr_id (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), Ob.comap_id, ← e, Arr.map_inf_src]

end Reg

lemma restrict_Icc_full (x : W.G.Cut) :
    (W.D A).restrict (· ∈ Icc x (W.η.ob A).full) =
    (W.D A).restrict (x ≤ ·) :=
  Deg.ext (fun _ => ⟨fun ⟨h,l,_⟩ => ⟨h,l⟩, fun ⟨h,l⟩ =>
    ⟨h,l,(show W.Reg _ _ from h).le⟩⟩) (fun _ => rfl)

lemma Bundle.score_bot (hA : W.Bundle A) (t : ℝ) : (W.D A).score t ⊥ = 0 := by
  simp [Deg.score,hA.deg_bot]

namespace Reg
variable [W.Metric] (hx : W.Reg A x)
include hx

lemma H_pre (t : ℝ) :
    (W.D (W.pre A x)).H t =
      ((W.D A).restrict (· ≤ x)).H t := by
  have e := hx.preSlice.H t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.bundle.score_bot, sub_zero] at e
  simpa using e

lemma P_pre (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.pre A x)).P (p.map (W.η.arr (W.inc A x)).comap) t =
      ((W.D A).restrict (· ≤ x)).P p t := by
  have e := hx.preSlice.P p t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_push_preSlice, hx.bundle.law.pObj_bot, sub_zero] at e
  simpa using e

lemma P_pull_pre (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.pre A x)).P p t =
      ((W.D A).restrict (· ≤ x)).P (p.map (W.η.arr (W.inc A x)).map) t := by
  have e := hx.preSlice.P_pull p t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice, hx.bundle.score_bot, sub_zero] at e
  simpa using e

lemma pull_hi_pre (t : ℝ) :
    (W.η.arr (W.inc A x)).map ((W.D (W.pre A x)).hi t) =
      ((W.D A).restrict (· ≤ x)).hi t := by
  have e := hx.preSlice.pull_hi t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice] at e
  simpa using e

lemma pull_lo_pre (t : ℝ) :
    (W.η.arr (W.inc A x)).map ((W.D (W.pre A x)).lo t) =
      ((W.D A).restrict (· ≤ x)).lo t := by
  have e := hx.preSlice.pull_lo t
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_hi_preSlice,
    hx.eta_pull_preSlice] at e
  simpa using e

lemma H_post (t : ℝ) :
    (W.D (W.post A x)).H t =
      ((W.D A).restrict (x ≤ ·)).H t -
        (W.D A).score t x := by
  have e := hx.postSlice.H t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    restrict_Icc_full] at e
  exact e

lemma P_post (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.post A x)).P (p.map (W.η.arr (W.proj A x)).map) t =
      ((W.D A).restrict (x ≤ ·)).P p t -
        (W.D A).pObj p t x := by
  have e := hx.postSlice.P p t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_push_postSlice, restrict_Icc_full] at e
  exact e

lemma P_pull_post (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.post A x)).P p t =
      ((W.D A).restrict (x ≤ ·)).P (p.map (W.η.arr (W.proj A x)).comap) t -
        (W.D A).score (-t) x := by
  have e := hx.postSlice.P_pull p t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

lemma pull_hi_post (t : ℝ) :
    (W.η.arr (W.proj A x)).comap ((W.D (W.post A x)).hi t) =
      ((W.D A).restrict (x ≤ ·)).hi t := by
  have e := hx.postSlice.pull_hi t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

lemma pull_lo_post (t : ℝ) :
    (W.η.arr (W.proj A x)).comap ((W.D (W.post A x)).lo t) =
      ((W.D A).restrict (x ≤ ·)).lo t := by
  have e := hx.postSlice.pull_lo t
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_hi_postSlice,
    hx.eta_pull_postSlice, restrict_Icc_full] at e
  exact e

section
variable (hy : W.Reg A y) (l : x ≤ y)
include hy l

lemma H_cell (t : ℝ) :
    (W.D (W.cell A x y)).H t =
      ((W.D A).restrict (· ∈ Icc x y)).H t -
        (W.D A).score t x := by
  have e := (hx.slice hy l).H t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma P_cell (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.cell A x y)).P (p.map (W.η.slice (W.slice A x y)).push) t =
      ((W.D A).restrict (· ∈ Icc x y)).P p t -
        (W.D A).pObj p t x := by
  have e := (hx.slice hy l).P p t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma P_pull_cell (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D (W.cell A x y)).P p t =
      ((W.D A).restrict (· ∈ Icc x y)).P (p.map (W.η.slice (W.slice A x y)).pull) t -
        (W.D A).score (-t) x := by
  have e := (hx.slice hy l).P_pull p t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma pull_hi_cell (t : ℝ) :
    (W.η.slice (W.slice A x y)).pull ((W.D (W.cell A x y)).hi t) =
      ((W.D A).restrict (· ∈ Icc x y)).hi t := by
  have e := (hx.slice hy l).pull_hi t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

lemma pull_lo_cell (t : ℝ) :
    (W.η.slice (W.slice A x y)).pull ((W.D (W.cell A x y)).lo t) =
      ((W.D A).restrict (· ∈ Icc x y)).lo t := by
  have e := (hx.slice hy l).pull_lo t
  rw [obj_slice, host_slice, hx.eta_lo_slice hy l, hx.eta_hi_slice hy l] at e
  exact e

end

lemma cap_eq (t : ℝ) : W.cap A x t = (W.D (W.pre A x)).H (-t) :=
  (hx.H_pre _).symm

lemma cap_pre (y : W.G.Cut) (t : ℝ) :
    W.cap (W.pre A x) y t = W.cap A ((W.η.arr (W.inc A x)).map y) t := by
  have e := hx.preSlice.sliced.H_le hx.bundle.good.feasible y (-t)
  rw [obj_preSlice, host_preSlice, hx.eta_lo_preSlice, hx.eta_pull_preSlice,
    hx.bundle.score_bot, sub_zero] at e
  simpa [cap, Deg.cap] using e

lemma cap_post (y : W.G.Cut) (t : ℝ) :
    W.cap (W.post A x) y t =
      ((W.D A).restrict (· ∈ Icc x ((W.η.arr (W.proj A x)).comap y))).H (-t) -
        (W.D A).score (-t) x := by
  have e := hx.postSlice.sliced.H_le hx.bundle.good.feasible y (-t)
  rw [obj_postSlice, host_postSlice, hx.eta_lo_postSlice, hx.eta_pull_postSlice] at e
  exact e

lemma cap_post_proj (hy : W.Reg A y) (l : x ≤ y) (t : ℝ) :
    W.cap (W.post A x) ((W.η.arr (W.proj A x)).map y) t =
      (W.D (W.cell A x y)).H (-t) := by
  have e := hx.postSlice.eta.pull_push (U := y) (by rwa [hx.eta_lo_postSlice])
    (by rw [hx.eta_hi_postSlice]; exact hy.le)
  rw [hx.eta_pull_postSlice, hx.eta_push_postSlice] at e
  rw [hx.cap_post, hx.H_cell hy l, e]

end Reg
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

lemma Reg.segment (hx : W.Reg A X) (hy : W.Reg A Y) (le : X ≤ Y) :
    (W.D A).Segment X Y :=
  hx.bundle.good.segment hx hy le

lemma Reg.leftSeg (hx : W.Reg A X) : (W.D A).Segment ⊥ X :=
  hx.bundle.good.left hx

lemma Reg.rightSeg (hx : W.Reg A X) : (W.D A).Segment X (W.η.ob A).full :=
  hx.bundle.fullOn.right hx

variable {z : W.C.Slice}

lemma Sat.segment (h : W.Sat z) :
    (W.D z.host).Segment (W.η.slice z).lo (W.η.slice z).hi :=
  h.reg_lo.segment h.reg_hi (W.η.slice z).lo_le_hi

lemma Sat.slope_eq (h : W.Sat z) :
    W.slope z.obj = (W.D z.host).seg (W.η.slice z).lo (W.η.slice z).hi :=
  Deg.slope_congr fun t => (h.H t).trans (h.segment.H_interval t).symm

namespace Reg
variable (hx : W.Reg A X)
include hx

lemma slope_cell (hy : W.Reg A Y) (le : X ≤ Y) :
    W.slope (W.cell A X Y) = (W.D A).seg X Y :=
  Deg.slope_congr fun t => (hx.H_cell hy le t).trans
    ((hx.segment hy le).H_interval t).symm

lemma slope_pre :
    W.slope (W.pre A X) = (W.D A).seg ⊥ X := by
  have h := hx.preSlice.slope_eq
  rwa [hx.eta_lo_preSlice, hx.eta_hi_preSlice] at h

lemma slope_post :
    W.slope (W.post A X) = (W.D A).seg X (W.η.ob A).full := by
  have h := hx.postSlice.slope_eq
  rwa [hx.eta_lo_postSlice, hx.eta_hi_postSlice] at h

lemma opt_iff :
    (W.D A).Opt t X ↔
      (W.slope (W.pre A X)).Lower t ∧ (W.slope (W.post A X)).Upper t := by
  rw [hx.slope_pre, hx.slope_post, hx.bundle.fullOn.split_iff hx]

lemma call_subadd (t) :
    (W.slope A).call t ≤
      (W.slope (W.pre A X)).call t + (W.slope (W.post A X)).call t := by
  rw [hx.slope_pre, hx.slope_post, slope, ← hx.bundle.fullOn.seg]
  exact hx.leftSeg.call_subadd hx.rightSeg t

lemma put_subadd (t) :
    (W.slope A).put t ≤
      (W.slope (W.pre A X)).put t + (W.slope (W.post A X)).put t := by
  rw [hx.slope_pre, hx.slope_post, slope, ← hx.bundle.fullOn.seg]
  exact hx.leftSeg.put_subadd hx.rightSeg t

lemma call_post_le_iff {b} :
    (W.slope (W.post A X)).call t ≤ b ↔
      ∀ Y, W.Reg A Y → X ≤ Y → (W.D A).score t Y - (W.D A).score t X ≤ b := by
  rw [hx.slope_post, hx.rightSeg.call, sub_le_iff_le_add, hx.rightSeg.H_le_iff]
  constructor
  · exact fun h Y y le => sub_le_iff_le_add.mpr (h Y ⟨y,le,y.le⟩)
  · exact fun h Y y => sub_le_iff_le_add.mp (h Y y.1 y.2.1)

lemma le_hi (h : (W.slope (W.pre A X)).Lower t) : X ≤ W.hi A t := by
  rw [hx.slope_pre, hx.leftSeg.lower_iff] at h
  exact hx.bundle.good.le_hi_of_score hx (fun y hy le => h y hy ⟨bot_le,le⟩)

lemma lo_le (h : (W.slope (W.post A X)).Upper t) : W.lo A t ≤ X := by
  rw [hx.slope_post, hx.rightSeg.upper_iff] at h
  exact hx.bundle.good.lo_le_of_score hx (fun y hy le => h y hy ⟨le,hx.bundle.fullOn.le hy⟩)

end Reg

lemma split (o : (W.D A).Opt t X) :
    W.slope A = W.slope (W.pre A X) + W.slope (W.post A X) := by
  have x : W.Reg A X := o.1
  rw [x.slope_pre, x.slope_post]
  exact x.bundle.fullOn.split o

namespace Bundle
variable (a : W.Bundle A)
include a

lemma lower_hi (t) : (W.slope (W.pre A (W.hi A t))).Lower t :=
  ((a.reg_hi t).opt_iff.mp (a.good.hi_opt t)).1

lemma upper_hi (t) : (W.slope (W.post A (W.hi A t))).Upper t :=
  ((a.reg_hi t).opt_iff.mp (a.good.hi_opt t)).2

lemma lower_lo (t) : (W.slope (W.pre A (W.lo A t))).Lower t :=
  ((a.reg_lo t).opt_iff.mp (a.good.lo_opt t)).1

lemma upper_lo (t) : (W.slope (W.post A (W.lo A t))).Upper t :=
  ((a.reg_lo t).opt_iff.mp (a.good.lo_opt t)).2

end Bundle

lemma Integral.im_le_hi {f} (i : W.Integral A B f) (l : (W.slope A).Lower t) :
    f.im ≤ W.hi B t := by
  have e := i.map_hi t
  rwa [i.left.lower_iff_hi.mp l, f.map_full i.on.src] at e

lemma Integral.lo_le_ker {f} (i : W.Integral A B f) (h : (W.slope B).Upper t) :
    W.lo A t ≤ f.ker := by
  have e := i.lo_le_comap t
  rwa [i.right.upper_iff_lo.mp h, Arr.comap_bot] at e

variable [W.Strict] [W.TensorCompat]

lemma Reg.mul_le_hi (x : W.Reg A X) (y : W.Reg B Y)
    (hx : (W.slope (W.pre A X)).Lower s) (hy : (W.slope (W.pre B Y)).Lower t) :
    X * Y ≤ W.hi (A*B) (s+t) := by
  have ix := W.integral x.bundle_pre x.bundle (W.inc_on A X) x.eta_inc
  have iy := W.integral y.bundle_pre y.bundle (W.inc_on B Y) y.eta_inc
  rw [← Ob.im_incl x.le, ← Ob.im_incl y.le, ← Arr.im_mul]
  apply (ix.mul iy).im_le_hi
  rw [W.slope_mul x.bundle_pre y.bundle_pre]
  exact hx.mul hy

lemma TensorCompat.hi_mul (ha : W.Bundle A) (hb : W.Bundle B) (s t) :
    W.hi A s * W.hi B t ≤ W.hi (A*B) (s+t) :=
  (ha.reg_hi s).mul_le_hi (hb.reg_hi t) (ha.lower_hi s) (hb.lower_hi t)

end Conjectures.Bsd.SeedC03.Coh

end
