import Conjectures.Bsd.ClosureDotPort03.DOT3_R497_VertexRates
import Conjectures.Bsd.ClosureDotPort03.DOT3_R516_BalancedQuotientRF
import Conjectures.Bsd.ClosureP15RSatimBalanced
/-! Actual image balanced and cokernel RF closure from original C04/Exact/Proof/Regular 58d31ef00ddf029a170bcceca8af534ff4bbe5c4. True same generic cut & charge, genuine RF. No RRack assumption. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Sheet.Map.Total ClosureP15RKernelBalancedAux ClosureP02DomChargeSpecAux
open BStage

private theorem equalCutsOfGenericChargeR517 {W : Coh} [W.Here]
    {A : W.C.Ob} {V S : W.C.Cut} (hV : V ≤ S) (hS : S ≤ A.full)
    (he : W.η.cut S = W.η.cut V) (hd : W.charge.eval S = W.charge.eval V) : S = V := by
  let q := A.proj V
  have hq : q.ker = V := Ob.ker_proj (hV.trans hS)
  have hsrc : S ≤ q.src.full := by rw [show q.src = A from Ob.src_proj ..]; exact hS
  have hmap := W.η.cut_map q S (all _) (all _) hsrc
  rw [he, ← hq, cutKer W.η q, Arr.map_ker] at hmap
  have hlen : len (W.η.cut (q.map S)) = 0 := by rw [hmap,Cut.len_bot]
  have eq := W.charge.map q hsrc
  rw [hq,inf_eq_right.mpr hV] at eq
  have hdeg : W.charge.eval (q.map S) = 0 := by linarith
  have hz := BStage.zeroCut (mapLeFull q S) hlen hdeg
  have hle := (Arr.map_eq_bot_iff hsrc).mp hz
  rw [hq] at hle
  exact le_antisymm hle hV

theorem imageBalancedR517 {W : Coh} [W.Here] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine]
    {F G : W.C.RF} {m : SlotV → W.C.Arr}
    (hf : F.IsRF P) (hg : G.IsRF P) (hm : F.IsHom G m) :
    W.Balanced G (fun i => (m i).im) := by
  let K (i : SlotV) := (m i).ker
  let S (i : SlotV) := W.sat (G.obj i) (W.η.cut (m i).im)
  have hk : W.Balanced F K := Conjectures.Bsd.ClosureP15RKernelBalanced hm hf.toWeakRF hg.toWeakRF
  have hs : W.Balanced G S := Conjectures.Bsd.ClosureP15RSatimBalanced hm hf.toWeakRF hg.toWeakRF
  have hQ := balancedQuotientIsRFR516 hf hk
  have hL := Conjectures.Bsd.ClosureP15RBalancedSub hg hs
  have him (i : SlotV) : (m i).im ≤ (G.obj i).full := by
    rw [← (hm.on i).tgt]
    exact mapLeFull (m i) _
  have hreg (i : SlotV) : W.Reg (G.obj i) (W.η.cut (m i).im) :=
    ⟨⟨BSub.bunF hg i,W.η.cut_le_full (all _) (him i)⟩,(m i).im,him i,rfl⟩
  have hspec (i : SlotV) : W.η.cut (S i) = W.η.cut (m i).im :=
    (sat_spec (hreg i)).2
  have er (i : SlotV) : W.r ((BSub.Q F K).obj i) = W.r ((G.sub S).obj i) := by
    change W.r ((F.obj i).quot (K i)) = W.r ((G.obj i).sub (S i))
    rw [rankSub W _ (hs.le i),hspec i]
    have e1 := BStage.rankQuot W (F.obj i) (hk.le i)
    have e2 := BStage.rankSplit W (m i)
    rw [(hm.on i).src] at e2
    change W.r ((F.obj i).quot ((m i).ker)) + len (W.η.cut (m i).ker) = W.r (F.obj i) at e1
    change len (W.η.cut (m i).im) + len (W.η.cut (m i).ker) = W.r (F.obj i) at e2
    change W.r ((F.obj i).quot ((m i).ker)) = len (W.η.cut (m i).im)
    exact add_right_cancel (e1.trans e2.symm)
  have rho : (BSub.Q F K).ρ = (G.sub S).ρ := er (.tape 1)
  obtain ⟨σ,_,hRate⟩ := existsVertexRatesR497 (W := W) (P := P)
  have eq : S = (fun i => (m i).im) := by
    funext i
    have ed : W.d ((BSub.Q F K).obj i) = W.d ((G.sub S).obj i) := by
      rw [hRate hQ i,hRate hL i,rho]
    change W.charge.obj ((F.obj i).quot ((m i).ker)) = W.charge.obj ((G.obj i).sub (S i)) at ed
    rw [Charge.obj_quot _ _ _ (hk.le i),Charge.obj_sub _ _ _ (hs.le i)] at ed
    have ec := chargeKerAdd W.charge (m i)
    rw [(hm.on i).src] at ec
    change W.charge.eval (m i).im + W.charge.eval (m i).ker = W.charge.obj (F.obj i) at ec
    have hcharge : W.charge.eval (S i) = W.charge.eval (m i).im := by linarith
    have hl : (m i).im ≤ S i := RNeutral.below_sat (hreg i) (him i) le_rfl
    exact equalCutsOfGenericChargeR517 hl (hs.le i) (hspec i) hcharge
  rw [← eq]
  exact hs

theorem cokernelIsRFR517 {W : Coh} [W.Here] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine]
    {F G : W.C.RF} {m : SlotV → W.C.Arr}
    (hf : F.IsRF P) (hg : G.IsRF P) (hm : F.IsHom G m) :
    (BSub.Q G (fun i => (m i).im)).IsRF P :=
  balancedQuotientIsRFR516 hg (imageBalancedR517 hf hg hm)
end Dot3Private
