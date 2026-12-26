import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildTorsion

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open IntegralOrbit

variable {K : Type} [Field K] [NumberField K] {M : IntermediateField K (L K)}
    [NumberField M] {b : M} {g : A} {E : WeierstrassCurve K}
    {P : PtCode} {Q : B E} {ps : List PtCode}

omit [NumberField K] in
lemma fix_point (h : decodePt (readH b) P = coords Q) : Fix M Q := by
  intro σ
  apply coords_injective
  have act : coords (ArithmeticFibre.act E (σ.restrictScalars K) Q) =
      (coords Q).map (fun x => (σ x.1, σ x.2)) := by cases Q <;> rfl
  rw [act,← h]
  cases P with
  | none => rfl
  | some p =>
    simp only [decodePt,Option.map_some,Option.some.injEq,Prod.mk.injEq]
    exact ⟨σ.commutes (val b _),σ.commutes (val b _)⟩

lemma lift_point (hb : valid b g) (h : Fix M Q) : ∃ P, decodePt (readH b) P = coords Q := by
  have : IsAlgClosure M (L K) := closure M
  cases Q with
  | zero => exact ⟨none,rfl⟩
  | some x y hp =>
    have hxy (σ : Gal(L K/M)) : σ x = x ∧ σ y = y := by
      have hh : some (σ x,σ y) = some (x,y) :=
        congrArg coords (h σ)
      exact Prod.mk.inj (Option.some.inj hh)
    obtain ⟨X,hx⟩ := fixed_scalar (fun σ => (hxy σ).1)
    obtain ⟨Y,hy⟩ := fixed_scalar (fun σ => (hxy σ).2)
    obtain ⟨u,hu⟩ := read_surj hb x (hx ▸ X.property)
    obtain ⟨v,hv⟩ := read_surj hb y (hy ▸ Y.property)
    exact ⟨some (u,v),by simp [decodePt,hu,hv,coords]⟩

lemma covered.code {m : ℕ} (hc : covered E m (readH b) ps) (hQ : m • Q = 0) :
    ∃ P ∈ ps, decodePt (readH b) P = coords Q := by
  obtain ⟨ts,_,hm,hps⟩ := hc
  apply List.mem_map.mp
  rw [hps]
  exact List.mem_map_of_mem ((hm Q).mpr hQ)

def xcode (P : PtCode) := (P.getD ([],[])).1

omit [NumberField K] in
lemma point_int {p : Place M} (h : decodePt (readH b) P = coords Q)
    (hq : Q ≠ 0) (hi : p.valuation M (val b (xcode P)) ≤ 1) :
    IntegralAt M p Q := by
  refine ⟨hq,val b (xcode P),?_,hi⟩
  cases Q with
  | zero => exact (hq rfl).elim
  | some x y hp =>
    cases P with
    | none => cases h
    | some P => exact (Prod.mk.inj (Option.some.inj h)).1

lemma some_iff {F : Type} [Field F] {W : Affine F} {Y : W.Point} {u : A → F}
    (h : decodePt u P = coords Y) : P.isSome = true ↔ Y ≠ 0 := by
  cases P <;> cases Y <;> simp [decodePt,coords,Affine.Point.zero_def] at *

lemma val_one {F : Type} [Field F] [NumberField F] {p : Place F} {s : ℕ}
    (hp : (s:𝓞 F) ∉ p.asIdeal) {x : F} (hx : IsIntegral ℤ ((s:F)*x)) :
    p.valuation F x ≤ 1 := by
  have h : p.valuation F ((s:F)*x) ≤ 1 := p.valuation_le_one (⟨_,hx⟩ : 𝓞 F)
  have h1 := (p.valuation_eq_one_iff_notMem (K:=F)).mpr hp
  rw [map_natCast] at h1
  rwa [map_mul,h1,one_mul] at h

end Build

end
end PRank
