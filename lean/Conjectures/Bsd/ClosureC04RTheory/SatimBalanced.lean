import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureC04RTheory.KernelBalanced

/-!
Uses the verified kernel-balanced result and its cut/charge lemmas from
Conjectures/Bsd/ClosureP15RKernelBalanced.lean by @reaxel, merged in
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/4c3150ec78416d186a822c2e75c93586c04d52fb
(CI job_6138635c2cc2608b4fba7f23).
The saturation of the image and its neutral and rank properties below
are derived using the charge and length identities.
-/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04
open Conjectures.Bsd.C04RTheoryKB
namespace SatimBalancedAux

private theorem satSpec (W : Coh) {A : W.C.Ob} {V : W.C.Cut} (h : V ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut V)) ∧
      W.η.cut (W.sat A (W.η.cut V)) = W.η.cut V :=
  Classical.epsilon_spec (existsSaturated W A h)

private theorem nonposSubNeutral (W : Coh) {A : W.C.Ob} (hA : W.Neutral A)
    {U : W.C.Cut} (hU : U ≤ A.full) (hdeg : W.charge.eval U = 0) :
    W.Neutral (A.sub U) := by
  let j := A.incl U
  have hmono : j.Mono := inclMono _ _
  have htgt : j.tgt = A := inclTgt _ _
  have him : j.im = U := (inclIm _ _).trans (inf_eq_left.mpr hU)
  have hAj : W.Neutral j.tgt := by rw [htgt]; exact hA
  refine Coh.neutral_iff.mpr ⟨?_, ?_, ?_⟩
  · refine (W.bundle_iff _).mpr ?_
    intro V hV hc
    have hl := leKerOfCut W j hAj.bundle hV (by rw [hc]; exact bot_le)
    have hk : j.ker = ⊥ := hmono
    rw [hk] at hl
    exact le_bot_iff.mp hl
  · have h := chargeMapMono W.charge hmono (le_refl j.src.full)
    change W.charge.eval j.im = W.charge.eval j.src.full at h
    rw [him,hdeg] at h
    exact h.symm
  · intro X hX
    obtain ⟨V,hV,hcut⟩ := hX.lift
    have hSat := satSpec W hV
    have hex : ∃ E, W.Saturated (A.sub U) E ∧ W.η.cut E = X := ⟨_,hSat.1,hSat.2.trans hcut⟩
    have hspec : W.Saturated (A.sub U) (W.sat (A.sub U) X) ∧
        W.η.cut (W.sat (A.sub U) X) = X := Classical.epsilon_spec hex
    have he := chargeMapMono W.charge hmono hspec.1.le
    have hn := chargeNonpos W hAj (mapLeFull j (W.sat (A.sub U) X))
    show W.charge.eval (W.sat (A.sub U) X) ≤ 0
    exact he ▸ hn

private theorem neutralSatim (W : Coh) (f : W.C.Arr) (hA : W.Neutral f.src) (hB : W.Neutral f.tgt) :
    W.Neutral (f.tgt.sub (W.sat f.tgt (W.η.cut f.im))) := by
  let U := W.sat f.tgt (W.η.cut f.im)
  have hspec : W.Saturated f.tgt U ∧ W.η.cut U = W.η.cut f.im := satSpec W (mapLeFull f _)
  have himle : f.im ≤ U := leOfSaturated W hspec.1 (mapLeFull f _) hspec.2.ge
  have him0 : W.charge.eval f.im = 0 := by
    have h1 := chargeNonpos W hA (kerLeFull f)
    have h2 := chargeNonpos W hB (mapLeFull f f.src.full)
    change W.charge.eval f.im ≤ 0 at h2
    have h3 := chargeKerAdd W.charge f
    have h4 : W.charge.eval f.src.full = 0 := hA.eq
    linarith
  have hcharge := chargeLeOfCut W himle hspec.1.le hspec.2.le
  have hU0 := chargeNonpos W hB hspec.1.le
  exact nonposSubNeutral W hB hspec.1.le (by linarith)

private theorem rankSatim (W : Coh) (f : W.C.Arr) :
    W.r (f.tgt.sub (W.sat f.tgt (W.η.cut f.im))) +
      W.r (f.src.sub f.ker) = W.r f.src := by
  have hspec := satSpec W (mapLeFull f f.src.full)
  change W.Saturated f.tgt (W.sat f.tgt (W.η.cut f.im)) ∧
    W.η.cut (W.sat f.tgt (W.η.cut f.im)) = W.η.cut f.im at hspec
  let Q := Sheet.Length.charge W.G
  have h := chargeKerAdd Q (W.η.arr f)
  have him : (W.η.arr f).im = W.η.cut f.im := by
    change (W.η.arr f).map (W.η.arr f).src.full = W.η.cut (f.map f.src.full)
    rw [W.η.src_arr, ← Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (Sheet.Map.Total.all f.src)]
    exact (Conjectures.Bsd.C04RTheoryCompat.cut_map W.η f f.src.full (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) le_rfl).symm
  rw [him, ← cutKer W.η f, W.η.src_arr, ← Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (Sheet.Map.Total.all f.src)] at h
  rw [rankSub W _ hspec.1.le, hspec.2, rankSub W _ (kerLeFull f)]
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (Sheet.Map.Total.all f.src)] at h
  exact h

end SatimBalancedAux

open SatimBalancedAux

theorem Conjectures.Bsd.C04RTheoryImpl_SatimBalanced : ∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] {F G : W.C.RF} {m : Conjectures.Bsd.SeedC04.SlotV → W.C.Arr}, F.IsHom G m → F.WeakRF P → G.WeakRF P → Conjectures.Bsd.RadcomC06Faithful.Balanced W G (fun i => W.sat (G.obj i) (W.η.cut (m i).im)) := by
  intro W _ P _ F G m hm hF hG
  have hFb : F.BaseRF P := hF.toSharpRF.toPeriodRF.toBaseRF
  have hGb : G.BaseRF P := hG.toSharpRF.toPeriodRF.toBaseRF
  have hFv : F.Valid := Sheet.Table.RFLaws.valid hFb.toRFLaws
  have hGv : G.Valid := Sheet.Table.RFLaws.valid hGb.toRFLaws
  have hsrc (i) : (m i).src = F.obj i := (hm.on i).src
  have htgt (i) : (m i).tgt = G.obj i := (hm.on i).tgt
  let U (i : SlotV) := W.sat (G.obj i) (W.η.cut (m i).im)
  have him (i) : (m i).im ≤ (G.obj i).full := by
    rw [← htgt i]
    exact mapLeFull (m i) _
  have hspec (i) : W.Saturated (G.obj i) (U i) ∧
      W.η.cut (U i) = W.η.cut (m i).im := satSpec W (him i)
  change Conjectures.Bsd.RadcomC06Faithful.Balanced W G U
  refine { le := fun i => (hspec i).1.le, saturated := fun i => (hspec i).1,
           stable := ?_, neutral := ?_, rank := ?_ }
  · intro e
    have h1 : (G.arr e).map (U (rfNet.src e)) ≤ (G.obj (rfNet.tgt e)).full := by
      rw [← (hGv e).tgt]; exact mapLeFull _ _
    apply leOfSaturated W (hspec _).1 h1
    have him_stable : (G.arr e).map (m (rfNet.src e)).im ≤ (m (rfNet.tgt e)).im := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := (memMap _ _ _).mp hy
      obtain ⟨x,hx,rfl⟩ := (memMap (m (rfNet.src e)) _ _).mp hv
      have hc : (m (rfNet.tgt e)).run ((F.arr e).run x) =
          (G.arr e).run ((m (rfNet.src e)).run x) :=
        DFunLike.congr_fun (congrArg Sheet.Arr.run (hm.comm e)) x
      refine (memMap (m (rfNet.tgt e)) _ _).mpr ⟨(F.arr e).run x, ?_, hc⟩
      rw [hsrc, ← (hFv e).tgt]
      exact runMem _ _
    have hle1 : U (rfNet.src e) ≤ (G.arr e).src.full := by
      rw [(hGv e).src]; exact (hspec _).1.le
    have hle2 : (m (rfNet.src e)).im ≤ (G.arr e).src.full := by
      rw [(hGv e).src]; exact him _
    rw [Conjectures.Bsd.C04RTheoryCompat.cut_map W.η (G.arr e) _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hle1,
      (hspec (rfNet.src e)).2,
      ← Conjectures.Bsd.C04RTheoryCompat.cut_map W.η (G.arr e) _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hle2,
      (hspec (rfNet.tgt e)).2]
    exact cutMono W.η him_stable
  · intro w
    have h := neutralSatim W (m (SlotV.tape w))
      (by rw [hsrc]; exact hFb.tape.neutral w)
      (by rw [htgt]; exact hGb.tape.neutral w)
    rw [htgt] at h
    exact h
  · obtain ⟨z,hz⟩ := (Conjectures.Bsd.C04RTheoryKB.main hm hF hG).rank
    refine ⟨F.ρ-z, fun i => ?_⟩
    have hi := rankSatim W (m i)
    rw [hsrc,htgt] at hi
    have hsrcRank := hFb.rank i
    have hkerRank := hz i
    change W.r ((G.obj i).sub (U i)) + W.r ((F.obj i).sub (m i).ker) =
      W.r (F.obj i) at hi
    rw [hsrcRank,hkerRank] at hi
    linarith

