import Conjectures.Bsd.ClosureC07PrslotTheory.SharpFlow
import Conjectures.Bsd.ClosureC07PrslotTheory.BoxProfileExt

/-!
Boolean mask calculus for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/D/Masks.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Set
open scoped symmDiff
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomProviders1

section MasksCalc
variable {C : Sheet} {α : Type*} [MeasurableSpace α]
  {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f) {m n : Set α}

include h

lemma masks_idem (hm : MeasurableSet m) : Arr.comp (f m) (f m) = f m := by
  rw [← h.inter hm hm, inter_self]

lemma masks_apply_apply (hm : MeasurableSet m) (x : C.El) : f m (f m x) = f m x :=
  Arr.congr_apply (masks_idem h hm) x

lemma masks_im_compl (hm : MeasurableSet m) : (f mᶜ).im = (f m).ker := by
  rw [h.compl hm]
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hy
    refine Arr.mem_ker.mpr ⟨(h.on m).src.symm ▸ (by
      rw [Arr.sub_apply ((id_on X).par (h.on m))]
      exact Cut.sub_mem _ (X.id_mem x) ((h.on m).apply_mem x)), ?_⟩
    rw [Arr.sub_apply ((id_on X).par (h.on m)), map_sub,
      Arr.apply_id (h.on m).src x, masks_apply_apply h hm x, sub_self]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Arr.mem_ker.mp hx
    refine Arr.mem_im.mpr ⟨x, (h.on m).src ▸ hx1, ?_⟩
    rw [Arr.sub_apply ((id_on X).par (h.on m)), hx2, sub_zero]
    exact Ob.id_apply ((h.on m).src ▸ hx1)

lemma masks_ker_compl (hm : MeasurableSet m) : (f mᶜ).ker = (f m).im := by
  rw [← masks_im_compl h hm.compl, compl_compl]

lemma masks_empty : f ∅ = X.zero X := by
  rw [← compl_univ, h.compl .univ, h.univ]
  exact Arr.ext (by rw [Arr.src_sub]; exact Ob.src_id X) (by rw [Arr.tgt_sub]; exact Ob.tgt_id X)
    fun x => by
      rw [Arr.sub_apply ((id_on X).par (id_on X)), sub_self, Ob.zero_apply]

lemma masks_commute (hm : MeasurableSet m) (hn : MeasurableSet n) :
    Arr.comp (f m) (f n) = Arr.comp (f n) (f m) := by
  rw [← h.inter hm hn, ← h.inter hn hm, inter_comm]

lemma masks_map_im_le (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f m).map (f n).im ≤ (f n).im := by
  rw [← Arr.im_comp, masks_commute h hm hn]; exact Arr.im_comp_le_im ..

lemma masks_im_inter (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f (m ∩ n)).im = (f m).im ⊓ (f n).im := by
  rw [h.inter hm hn]
  apply le_antisymm
  · rw [Arr.im_comp]
    exact le_inf ((f m).map_le_im _)
      (((f m).map_mono le_rfl).trans (masks_map_im_le h hm hn))
  · intro y hy
    obtain ⟨hym, hyn⟩ := hy
    obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hym
    obtain ⟨z, _, hz⟩ := Arr.mem_im.mp hyn
    refine Arr.mem_im.mpr ⟨f m x, by rw [Arr.src_comp, (h.on n).src]; exact (h.on m).apply_mem x, ?_⟩
    rw [Arr.comp_apply]
    have hfix : f n (f m x) = f m x := by
      rw [← hz]; exact masks_apply_apply h hn z
    rw [hfix, masks_apply_apply h hm x]

lemma masks_ker_union (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f (m ∪ n)).ker = (f m).ker ⊓ (f n).ker := by
  rw [← masks_im_compl h (hm.union hn), compl_union,
    masks_im_inter h hm.compl hn.compl, masks_im_compl h hm, masks_im_compl h hn]

lemma masks_im_mono (hm : MeasurableSet m) (hn : MeasurableSet n) (hmn : m ⊆ n) :
    (f m).im ≤ (f n).im := by
  rw [← inf_eq_left, ← masks_im_inter h hm hn, inter_eq_self_of_subset_left hmn]

lemma masks_ker_anti (hm : MeasurableSet m) (hn : MeasurableSet n) (hmn : m ⊆ n) :
    (f n).ker ≤ (f m).ker := by
  rw [← masks_im_compl h hm, ← masks_im_compl h hn]
  exact masks_im_mono h hn.compl hm.compl (compl_subset_compl.mpr hmn)

lemma masks_sdiff (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m \ n) = f m - f (m ∩ n) := by
  rw [sdiff_eq, h.inter hm hn.compl, h.compl hn, h.inter hm hn]
  have hp1 : Arr.Par X.id (f n) := (id_on X).par (h.on n)
  have hp2 : Arr.Par (f m) (Arr.comp (f m) (f n)) := (h.on m).par (Arr.On.comp (h.on m) (h.on n))
  exact Arr.ext (by rw [Arr.src_comp, Arr.src_sub X.id (f n), Ob.src_id, Arr.src_sub (f m) _, (h.on m).src])
    (by rw [Arr.tgt_comp, (h.on m).tgt, Arr.tgt_sub (f m) _, (h.on m).tgt])
    fun x => by
      rw [Arr.comp_apply, Arr.sub_apply hp1, Arr.sub_apply hp2,
        map_sub, Arr.apply_id (h.on m).src x, Arr.comp_apply]

lemma masks_union (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m ∪ n) = f m + f (n \ m) := by
  rw [← union_sdiff_left, masks_sdiff h (hm.union hn) hm,
    inter_eq_self_of_subset_right subset_union_left]
  have hp1 : Arr.Par (f (m ∪ n)) (f m) := (h.on _).par (h.on m)
  have hp2 : Arr.Par (f m) (f (m ∪ n) - f m) :=
    (h.on m).par ⟨(Arr.src_sub (f (m ∪ n)) (f m)).trans (h.on _).src,
      (Arr.tgt_sub (f (m ∪ n)) (f m)).trans (h.on _).tgt⟩
  exact Arr.ext (by rw [Arr.src_add (f m) _, (h.on m).src, (h.on _).src])
    (by rw [Arr.tgt_add (f m) _, (h.on m).tgt, (h.on _).tgt])
    fun x => by
      rw [Arr.add_apply hp2, Arr.sub_apply hp1, add_sub_cancel]

lemma masks_union_disjoint (hm : MeasurableSet m) (hn : MeasurableSet n) (hd : Disjoint m n) :
    f (m ∪ n) = f m + f n := by
  rw [masks_union h hm hn, hd.symm.sdiff_eq_left]

end MasksCalc

section BaseMasks
variable {W : Coh} {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}

lemma base_masks (hF : F.Base) (B : Box) (w : ℝ) :
    Masks (W.η.ob (F.fam.S B w)) (F.proj B w) where
  on := F.proj_on B w
  univ := hF.proj_univ B w
  compl := hF.proj_compl B w
  inter := hF.proj_inter B w

lemma base_rk_slot (hF : F.Base) (B : Box) (w : ℝ) :
    (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass := by
  rw [← Ob.len_id, ← hF.proj_univ B w, hF.len_proj B w .univ,
    show B.profile.piece univ = (B.profile : Profile G) by
      apply Profile.ext; intro z
      rw [Profile.piece_apply _ .univ, indicator_of_mem (mem_univ _)],
    intensity_m_profile]

lemma base_proj_strip (hF : F.Base) (B : Box) (w : ℝ) :
    F.proj B w B.strip = (W.η.ob (F.fam.S B w)).id := by
  have hp : B.profile.piece B.strip = (B.profile : Profile G) := by
    apply Profile.ext; intro z
    rw [Profile.piece_apply _ B.measurableSet_strip]
    by_cases hz : z ∈ B.strip
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, B.profile_of_notMem hz]
  have hep : (F.proj B w B.strip).Epi := Arr.epi_of_le <| by
    rw [F.tgt_proj, base_rk_slot hF, hF.len_proj B w B.measurableSet_strip, hp, intensity_m_profile]
  apply (hep.cancel_iff (by rw [F.tgt_proj, F.src_proj])
    (by rw [F.tgt_proj, Ob.src_id])).mp
  rw [Arr.id_comp (F.tgt_proj B w B.strip), masks_idem (base_masks hF B w) B.measurableSet_strip]

end BaseMasks

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
