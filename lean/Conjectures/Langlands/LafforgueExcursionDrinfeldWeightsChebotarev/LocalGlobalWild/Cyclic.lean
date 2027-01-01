
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Examples
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring




noncomputable section
namespace LFInfra.LocalGlobalWild

namespace Covers
open Polynomial IntermediateField
variable {k : Type} [Field k]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def Cyclic (f : k[X]) (n : ℕ) : Prop :=
  IsGalois (base f) (RatFunc k) ∧ Nat.card (Gal(RatFunc k / base f)) = n ∧
    IsCyclic (Gal(RatFunc k / base f))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem cyclic (f : k[X]) {n : ℕ} [Fact n.Prime] (p : ℕ) [Fact p.Prime]
    [Finite k] [CharP k p] (r : Regression p f n) (g : (base f)[X]) (ng : g ≠ 0)
    (root : aeval (RatFunc.X : RatFunc k) g = 0)
    (spl : (g.map (algebraMap (base f) (RatFunc k))).Splits) : Cyclic f n := by
  obtain ⟨fin,sep,deg,_⟩ := r
  have s : IsSplittingField (base f) (RatFunc k) g := by
    refine ⟨spl,top_unique ?_⟩
    have gen := adjoin_eq_top_iff.mp (RatFunc.IntermediateField.adjoin_X (base f))
    rw [← gen]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (mem_rootSet.mpr ⟨ng,root⟩))
  have := Normal.of_isSplittingField (E := RatFunc k) g
  have gal := IsGalois.mk (F := base f) (E := RatFunc k)
  have card := (IsGalois.card_aut_eq_finrank (base f) (RatFunc k)).trans deg
  exact ⟨gal,card,isCyclic_of_prime_card card⟩

variable [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem cyclic_AS : Cyclic ((X : k[X]) ^ p - X) p := by
  let f : k[X] := X ^ p - X
  let a : base f := AdjoinSimple.gen k (z f)
  have eq : algebraMap (base f) (RatFunc k) a = RatFunc.X ^ p - RatFunc.X := by
    change z f = _
    simp [z,f]
  refine cyclic f p (artinSchreier p) (X ^ p - X - C a) ?_ (by simp [eq]) ?_
  · apply Monic.ne_zero
    rw [sub_sub]
    apply monic_X_pow_sub
    rw [degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eq]
  let u : RatFunc k := RatFunc.X
  have split : (X ^ p - X : (RatFunc k)[X]).Splits := by
    simpa only [Polynomial.map_sub,Polynomial.map_pow,map_X] using
      (Polynomial.splits_X_pow_char_sub_X (ZMod p) p).map (ZMod.castHom dvd_rfl (RatFunc k))
  convert split.comp_X_sub_C u using 1
  rw [sub_comp,pow_comp,X_comp,sub_pow_char,map_sub,map_pow]
  unfold u
  ring

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem cyclic_Kummer (n : ℕ) [Fact n.Prime] (cop : Nat.Coprime p n)
    (ζ : k) (hp : IsPrimitiveRoot ζ n) : Cyclic ((X : k[X]) ^ n) n := by
  let f : k[X] := X ^ n
  let a : base f := AdjoinSimple.gen k (z f)
  have eq : algebraMap (base f) (RatFunc k) a = RatFunc.X ^ n := by
    change z f = _
    simp [z,f]
  have hn : Nat.Prime n := Fact.out
  refine cyclic f p (kummer p n hn.one_lt cop).1 (X ^ n - C a)
    (monic_X_pow_sub_C _ hn.ne_zero).ne_zero ?_ ?_
  · simp [eq]
  simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eq]
  exact X_pow_sub_C_splits_of_isPrimitiveRoot
    (hp.map_of_injective (algebraMap k (RatFunc k)).injective) (α := RatFunc.X) rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem cyclic_examples :
    Cyclic ((X : (ZMod 2)[X]) ^ 2 - X) 2 ∧
    Cyclic ((X : (ZMod 3)[X]) ^ 3 - X) 3 ∧
    Cyclic ((X : (ZMod 5)[X]) ^ 5 - X) 5 ∧
    Cyclic ((X : (ZMod 3)[X]) ^ 2) 2 ∧ Cyclic ((X : (ZMod 5)[X]) ^ 2) 2 :=
  ⟨cyclic_AS 2,cyclic_AS 3,cyclic_AS 5,
    cyclic_Kummer 3 2 (by decide) _ (IsPrimitiveRoot.neg_one 3 (by decide)),
    cyclic_Kummer 5 2 (by decide) _ (IsPrimitiveRoot.neg_one 5 (by decide))⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- The cubic radical becomes a cyclic Kummer extension over the
quadratic constant extension. Its pole still has ramification index 3. -/
theorem cubic :
    let f := (X : (GaloisField 2 2)[X]) ^ 3
    Regression 2 f 3 ∧ Cyclic f 3 := by
  let K := GaloisField 2 2
  obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units,GaloisField.card _ _ (by decide)] at hz
  have root : IsPrimitiveRoot (z : K) 3 := IsPrimitiveRoot.coe_units_iff.mpr
    (by rw [← show orderOf z = 3 from hz]; exact IsPrimitiveRoot.orderOf _)
  exact ⟨(kummer 2 3 (by decide) (by decide)).1,cyclic_Kummer 2 3 (by decide) _ root⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- No cyclic cubic conclusion is available over the original constants.
Every deck transformation of this degree-three cover is the identity. -/
theorem cubic_F₂ :
    let f := (X : (ZMod 2)[X]) ^ 3
    Regression 2 f 3 ∧ Subsingleton (Gal(RatFunc (ZMod 2) / base f)) ∧
      ¬ IsGalois (base f) (RatFunc (ZMod 2)) := by
  let f := (X : (ZMod 2)[X]) ^ 3
  let E := RatFunc (ZMod 2)
  have reg : Regression 2 f 3 := F₂.1
  have fin := reg.1
  have fixed (σ : Gal(E / base f)) : σ RatFunc.X = RatFunc.X := by
    let r := σ RatFunc.X / RatFunc.X
    have cube : r ^ 3 = 1 := by
      have h := σ.commutes (AdjoinSimple.gen (ZMod 2) (z f))
      change σ (z f) = z f at h
      simp only [z,f,map_pow,RatFunc.algebraMap_X] at h
      unfold r
      rw [div_pow,h,div_self (pow_ne_zero _ RatFunc.X_ne_zero)]
    have alg : IsAlgebraic (ZMod 2) r :=
      ⟨X ^ 3 - C 1,(monic_X_pow_sub_C _ (by decide : (3 : ℕ) ≠ 0)).ne_zero,by simp [cube]⟩
    obtain ⟨a,ha⟩ := (LFInfra.LocalGlobalWild.ratFunc_isGlobalFunctionField (ZMod 2) inferInstance).2.2.2 r alg
    have h : r = 1 := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
      · rw [← ha,map_zero] at cube
        simp at cube
      rw [← ha,map_one]
    exact (div_eq_one_iff_eq RatFunc.X_ne_zero).mp h
  have sub : Subsingleton (Gal(E / base f)) := by
    constructor
    intro σ τ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top
      (adjoin_eq_top_iff.mp (RatFunc.IntermediateField.adjoin_X (base f)))
    rintro x (rfl : x = RatFunc.X)
    exact (fixed σ).trans (fixed τ).symm
  refine ⟨reg,sub,fun g => ?_⟩
  have bad := (IsGalois.card_aut_eq_finrank (base f) E).trans reg.2.2.1
  rw [Nat.card_eq_one_iff_unique.mpr ⟨sub,inferInstance⟩] at bad
  contradiction

end Covers

end LFInfra.LocalGlobalWild
end
