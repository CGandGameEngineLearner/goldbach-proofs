import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalOriginalCopyRestriction


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Lift the two original low row graphs to a bijection on their images of
any common subset of coordinates. The bijection uses the same native
restriction of the actual comparison map at every coordinate. -/
theoremₛ js_cover_common_critical_low_image_bijection_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' Ksep SepX SepR : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hXOwner : M.mem X OwnerX)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (separationSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Ksep SepX SepR)
    (hπSep : M.mem π SepX) (hXSep : M.mem X SepX)
    (graphImage : Rd_entry_d f f' π) :
    ∃ σ B B' g g',
      M.mem σ SepX ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
      M.mem B X ∧ M.mem B' Y ∧ M.mem g X ∧ M.mem g' Y ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      ∀ A₀, M.MemberSubset A₀ A → ∃ U V k,
        (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
        (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
        (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) := by
  obtain_dep ⟨σ, hσSep, hσπ, _, B, B', g, g', hBX, hB'Y, hgX, hg'Y,
    hgFn, hg'Fn, hgRead, hg'Read, sourceRead, targetRead, _, _⟩ :=
    js_cover_common_critical_original_copy_native_restriction_graph_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hXOwner hnω hD hf hf' hfX hf'Y hAX hAY hAD separationSource hπSep hXSep
      graphImage
  refine ⟨σ, B, B', g, g', hσSep, hσπ, hBX, hB'Y, hgX, hg'Y,
    hgFn, hg'Fn, hgRead, hg'Read, ?_⟩
  intro A₀ low
  obtainₛ U, hU := ⟪x ∈ B | ∃ i ∈ A₀, Rd_entry_d(i, x, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ V, hV := ⟪y ∈ B' | ∃ i ∈ A₀, Rd_entry_d(i, y, g')⟫ using (kp_pair_l (ZF.modelsKP Z))
  have uRows (x : M.Domain) : M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g :=
    (hU x).trans ⟨And.right, fun ⟨i, hi, hg⟩ => ⟨(hgFn.bound_l hg).2, i, hi, hg⟩⟩
  have vRows (y : M.Domain) : M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g' :=
    (hV y).trans ⟨And.right, fun ⟨i, hi, hg'⟩ => ⟨(hg'Fn.bound_l hg').2, i, hi, hg'⟩⟩
  have σAt {x y : M.Domain} (hx : M.mem x U) :
      Rd_entry_d x y σ ↔ Rd_entry_d x y π :=
    (hσπ.2 x y).trans (and_iff_right (source.transitive B hBX x ((hU x).mp hx).1))
  have total {x : M.Domain} (hx : M.mem x U) :
      ∃ y, M.mem y V ∧ Rd_entry_d x y σ := by
    obtain_dep ⟨i, hi, hix⟩ := (uRows x).mp hx
    obtain_dep ⟨y, hiy, hxy⟩ := sourceRead i x (low i hi) hix
    exact ⟨y, (vRows y).mpr ⟨i, hi, hiy⟩, (σAt hx).mpr hxy⟩
  obtainₛ k, fn, pairs := ⟪x ∈ U ↦ y ∈ V | Rd_entry_d(x, y, σ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro x hx y y' hxy hxy'
    exact compare.1.1.1.2 x y y' ((σAt hx).mp hxy) ((σAt hx).mp hxy')
  case bound =>
    intro x y hx hxy
    obtain_dep ⟨y', hy', hxy'⟩ := total hx
    have same := compare.1.1.1.2 x y' y ((σAt hx).mp hxy') ((σAt hx).mp hxy)
    exact same ▸ hy'
  have read (x y : M.Domain) : Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π :=
    (pairs x y).trans (and_congr_right fun hx => σAt hx)
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V := by
    refine ⟨⟨fn, fun x x' y hxy hx'y => compare.1.2 x x' y
      ((read x y).mp hxy).2 ((read x' y).mp hx'y).2⟩, ?_⟩
    intro y hy
    obtain_dep ⟨i, hi, hiy⟩ := (vRows y).mp hy
    obtain_dep ⟨x, hix, hxy⟩ := targetRead i y (low i hi) hiy
    have hx : M.mem x U := (uRows x).mpr ⟨i, hi, hix⟩
    exact ⟨x, hx, (read x y).mpr ⟨hx, hxy⟩⟩
  exact ⟨U, V, k, uRows, vRows, bij, read⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
