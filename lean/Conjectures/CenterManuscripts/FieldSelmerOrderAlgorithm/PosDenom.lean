import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosSpec

namespace SelOrder.Pos
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}

variable {J : IntermediateField K (L K)} [NumberField J]
  {a : K} {x : Input} {t j : Cert} {w : Code.Word} {u : A} {δ : J}
  {i : H →ₐ[K] J} {c : Cand E H q} {T : Ops}

open DoubleCoset (minus minusC)

def need (T : Ops) (x : Input) (t : Cert) : List A :=
  consts T (translate t.h t.a0 x) ++ t.points.map xcode ++
    (Code.autos t).map (fun y => T.inv t.h (minus y gen))

lemma needC (T : Ops) {X : Type} [Primcodable X] {x : X → Input} {t : X → Cert}
    (hx : Computable x) (ht : Computable t) : Computable fun a => need T (x a) (t a) := by
  have hv : Computable xcode := fst.comp (option_getD Computable.id (const ([],[])))
  have h1 := constsC T (translateC (fst.comp ht) (fst.comp (snd.comp ht)) hx)
  have h2 := mapC (snd.comp (snd.comp (snd.comp ht))) (hv.comp snd).to₂
  have h3 := mapC (Code.autosC.comp ht)
    (T.invC.comp ((fst.comp ht).comp fst) (minusC.comp snd (const gen))).to₂
  exact list_append.comp (list_append.comp h1 h2) h3

lemma point_code {p : PtCode} {P : Pts E H} (h : Code.Dec β p P) (hp : P ≠ 0) :
    val β (xcode p) = P.xRep 0 := by
  cases p <;> cases P <;> simp [Code.Dec,decodePt,coords,Affine.Point.zero_def] at h hp
  exact h.1

lemma denom_sound (h : Code.Setup β E q (translate t.h t.a0 x) (Code.autos t) t.points)
    (hi : IsIntegral ℤ β) (hd : denom T t.h (need T x t) D = true) :
    D ≠ 0 ∧ Good.GoodData E q β D := by
  have hb : valid β t.h := h.pres
  obtain ⟨hd,hc⟩ := (denom_iff hb).mp hd
  refine ⟨hd.ne',hi,hb.2,?_,?_,?_⟩
  · intro z hz
    have he := consts_spec (T.models β h.pres) h.curve_eq
    change z ∈ [(E.toAffine.baseChange H).b₂,(E.toAffine.baseChange H).b₄,
      (E.toAffine.baseChange H).b₆,(E.toAffine.baseChange H).b₈,(E.toAffine.baseChange H).Δ⁻¹] at hz
    rw [← he,List.mem_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact hc _ (List.mem_append_left _ (List.mem_append_left _ hy))
  · intro z hz
    obtain ⟨y,hy,he⟩ := h.pts.2 z
    rw [← point_code he hz]
    exact hc _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hy)))
  · intro σ
    obtain ⟨y,hy,he⟩ := h.keys.2 σ
    have hv := hc _ (List.mem_append_right _ (List.mem_map_of_mem
      (f:=fun y => T.inv t.h (minus y gen)) hy))
    rw [T.inv_spec β hb,val_minus,val_gen,show val β y = σ β from he] at hv
    exact hv

end
end SelOrder.Pos
