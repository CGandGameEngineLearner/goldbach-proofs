import Mathlib

import Conjectures.CenterManuscripts.FieldPlaceConstantField
import Conjectures.CenterManuscripts.PlaneParametricExclusion

/- A function with a unique simple pole at a rational place generates
   this field. The argument first treats elements integral over the
   polynomial subring, then clears a denominator. -/
noncomputable section
open Algebra
namespace SimplePole
variable {F : Type} [Field F] [Algebra ℚ F]

theorem algebraic_param [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F]
    [FiniteDimensional (RatFunc ℚ) F] {x : F} (hx : Transcendental ℚ x) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ ({x} : Set F)) F := by
  have h₁ : Algebra.trdeg ℚ (RatFunc ℚ) = 1 := by
    have : Algebra.IsAlgebraic (Polynomial ℚ) (RatFunc ℚ) :=
      ⟨fun z => (IsFractionRing.isAlgebraic_iff (Polynomial ℚ) (RatFunc ℚ) (RatFunc ℚ)).mpr
        (isAlgebraic_algebraMap (R := RatFunc ℚ) z)⟩
    rw [← trdeg_add_eq ℚ (Polynomial ℚ) (A := RatFunc ℚ),
      Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
  have h₂ : Algebra.trdeg ℚ F = 1 := by
    rw [← trdeg_add_eq ℚ (RatFunc ℚ) (A := F), h₁, trdeg_eq_zero, add_zero]
  have hi : AlgebraicIndependent ℚ (fun _ : Unit => x) := by
    exact algebraicIndependent_unique_type_iff.mpr hx
  have ht := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h₂])
  have he : Set.range (fun _ : Unit => x) = {x} := Set.range_const
  have ha := ht.isAlgebraic
  rw [he] at ha
  exact ha

end SimplePole
end

noncomputable section
namespace SimplePole

abbrev Place (F : Type) [Field F] [Algebra ℚ F] :=
  {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}

variable {F : Type} [Field F] [Algebra ℚ F]

lemma constant (v : Place F) (φ : v.1 →ₐ[ℚ] ℚ) {z : F}
    (h : ∀ w : Place F, z ∈ w.1) :
    z ∈ (⊥ : IntermediateField ℚ F) := by
  rw [← CmpcAux.key v.1 v.2.2 φ, mem_algebraicClosure_iff, isAlgebraic_iff_isIntegral]
  change z ∈ (integralClosure ℚ F).toSubring
  by_contra hn
  obtain ⟨W,hle,hz⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  let R : Subalgebra ℚ F := { W.toSubring with
    algebraMap_mem' := fun q => hle ((integralClosure ℚ F).algebraMap_mem q) }
  have nt : R ≠ ⊤ := fun he => hz (show z ∈ R by rw [he]; trivial)
  exact hz (h ⟨R,nt,W.mem_or_inv_mem⟩)

lemma subtract (v : Place F) (φ : v.1 →ₐ[ℚ] ℚ) {x : F}
    (lower : ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z*x ∈ v.1)
    (z : F) (hz : z ∈ v.1) :
    ∃ c : ℚ, (z - algebraMap ℚ F c)*x ∈ v.1 := by
  let c := φ ⟨z,hz⟩
  refine ⟨c, ?_⟩
  by_cases eq : z - algebraMap ℚ F c = 0
  · rw [eq, zero_mul]; exact v.1.zero_mem
  have hd := v.1.sub_mem hz (v.1.algebraMap_mem c)
  apply lower _ hd
  intro hi
  let a : v.1 := ⟨_,hd⟩
  let b : v.1 := ⟨_,hi⟩
  have ha : φ a = 0 := by
    change φ (⟨z,hz⟩ - algebraMap ℚ v.1 c) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have e : a*b = 1 := Subtype.ext (mul_inv_cancel₀ eq)
  have q := congrArg φ e
  rw [map_mul, ha, zero_mul, map_one] at q
  exact zero_ne_one q

end SimplePole
end

noncomputable section
namespace SimplePole
variable {F : Type} [Field F] [Algebra ℚ F]

lemma integral_mem {x z : F} (hi : IsIntegral (Algebra.adjoin ℚ ({x} : Set F)) z)
    (R : Subalgebra ℚ F) (hr : ∀ u : F, u ∈ R ∨ u⁻¹ ∈ R) (hx : x ∈ R) :
    z ∈ R := by
  let A := Algebra.adjoin ℚ ({x} : Set F)
  have h : A ≤ R := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  let W : ValuationSubring F := ⟨R.toSubring,hr⟩
  let i : A →+* W := (algebraMap A F).codRestrict W (fun a => h a.property)
  let : Algebra A W := i.toAlgebra
  have : IsScalarTower A W F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hz : IsIntegral W z := IsIntegral.tower_top (R := A) hi
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  exact y.property

/- Adjoin the pole to its valuation ring. Its elements have a bound on
   the order of the pole, and the resulting overring is a valuation ring. -/
lemma integral_bounded {x z : F} (hi : IsIntegral (Algebra.adjoin ℚ ({x} : Set F)) z)
    (R : Subalgebra ℚ F) (hr : ∀ u : F, u ∈ R ∨ u⁻¹ ∈ R) (hx : x ∉ R) :
    ∃ n : ℕ, z / x^n ∈ R := by
  have h0 : x ≠ 0 := fun e => hx (e.symm ▸ R.zero_mem)
  have h1 := (hr x).resolve_left hx
  have inc (a : F) (ha : a ∈ R) : ∃ n : ℕ, a / x^n ∈ R := ⟨0, by simpa using ha⟩
  let S := insert x (R : Set F)
  let B := Algebra.adjoin ℚ S
  have le (a : F) (ha : a ∈ R) : a ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem x ha)
  have hv (a : F) : a ∈ B ∨ a⁻¹ ∈ B := (hr a).imp (le _) (le _)
  have hB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert x _)
  have bound (y : F) (hy : y ∈ Algebra.adjoin ℚ S) : ∃ n : ℕ, y / x^n ∈ R := by
    induction hy using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with h | h
      · subst a
        exact ⟨1, by rw [pow_one, div_self h0]; exact R.one_mem⟩
      · exact inc _ h
    | algebraMap a => exact inc _ (R.algebraMap_mem a)
    | add a b _ _ ha hb =>
      obtain ⟨n,hn⟩ := ha
      obtain ⟨m,hm⟩ := hb
      refine ⟨n+m, ?_⟩
      rw [add_div, pow_add, div_mul_eq_div_div, mul_comm (x^n), div_mul_eq_div_div]
      exact R.add_mem
        (by rw [div_eq_mul_inv, ← inv_pow]; exact R.mul_mem hn (R.pow_mem h1 _))
        (by rw [div_eq_mul_inv, ← inv_pow]; exact R.mul_mem hm (R.pow_mem h1 _))
    | mul a b _ _ ha hb =>
      obtain ⟨n,hn⟩ := ha
      obtain ⟨m,hm⟩ := hb
      refine ⟨n+m, ?_⟩
      rw [pow_add, ← div_mul_div_comm]
      exact R.mul_mem hn hm
  exact bound _ (integral_mem hi B hv hB)

end SimplePole
end

noncomputable section
namespace SimplePole
variable {F : Type} [Field F] [Algebra ℚ F]

theorem bounded_expansion (v : Place F) (φ : v.1 →ₐ[ℚ] ℚ) (x : F) (hx : x ∉ v.1)
    (away : ∀ w : Place F, w ≠ v → x ∈ w.1)
    (lower : ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z*x ∈ v.1)
    (n : ℕ) (z : F) (hz : ∀ w : Place F, w ≠ v → z ∈ w.1)
    (bound : z / x^n ∈ v.1) :
    z ∈ IntermediateField.adjoin ℚ ({x} : Set F) := by
  induction n generalizing z with
  | zero =>
    apply (bot_le : (⊥ : IntermediateField ℚ F) ≤ IntermediateField.adjoin ℚ {x})
    apply constant v φ
    intro w
    by_cases h : w = v
    · subst w
      simpa using bound
    · exact hz w h
  | succ n ih =>
    have h0 : x ≠ 0 := fun h => hx (h.symm ▸ v.1.zero_mem)
    obtain ⟨c,hc⟩ := subtract v φ lower _ bound
    have he : (z - algebraMap ℚ F c * x^(n+1)) / x^n =
        (z / x^(n+1) - algebraMap ℚ F c) * x := by
      rw [pow_succ]
      field_simp
    have h' := ih (z - algebraMap ℚ F c * x^(n+1)) (fun w hw =>
      w.1.sub_mem (hz w hw) (w.1.mul_mem (w.1.algebraMap_mem c)
        (w.1.pow_mem (away w hw) _))) (he.symm ▸ hc)
    let L := IntermediateField.adjoin ℚ ({x} : Set F)
    have ht := L.add_mem h' (L.mul_mem (L.algebraMap_mem c)
      (L.toSubalgebra.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ x) (n+1)))
    rwa [sub_add_cancel] at ht

theorem generates [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F]
    [FiniteDimensional (RatFunc ℚ) F]
    (v : Place F) (φ : v.1 →ₐ[ℚ] ℚ) (x : F) (hx : x ∉ v.1)
    (away : ∀ w : Place F, w ≠ v → x ∈ w.1)
    (lower : ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z*x ∈ v.1) :
    Transcendental ℚ x ∧ IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ := by
  have tr : Transcendental ℚ x := by
    intro ha
    have h := (mem_algebraicClosure_iff (F := ℚ)).mpr ha
    rw [CmpcAux.key v.1 v.2.2 φ] at h
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp h
    exact hx (v.1.algebraMap_mem q)
  refine ⟨tr, top_unique ?_⟩
  intro a _
  let L := IntermediateField.adjoin ℚ ({x} : Set F)
  obtain ⟨b,hb,hi⟩ := ((algebraic_param tr).1 a).exists_integral_multiple
  have nz : b.val ≠ 0 := fun e => hb (Subtype.ext e)
  have mem : b.val ∈ L := (Algebra.adjoin_le (S := L.toSubalgebra)
    (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ x))) b.property
  obtain ⟨n, hn⟩ := integral_bounded hi v.1 v.2.2 hx
  have ht := bounded_expansion v φ x hx away lower n _ (fun w hw =>
    integral_mem hi w.1 w.2.2 (away w hw)) hn
  change b.val * a ∈ L at ht
  have h := L.mul_mem (L.inv_mem mem) ht
  rwa [inv_mul_cancel_left₀ nz] at h

end SimplePole
end

noncomputable section
namespace SimplePole
open PlaneParametricExclusionAux
variable {F : Type} [Field F] [Algebra ℚ F]

def coordinate (K : Type) [Field K] {D : Type} [Field D] [Algebra K D]
    (x : D) (tr : Transcendental K x) (gen : IntermediateField.adjoin K ({x} : Set D) = ⊤) :
    RatFunc K ≃+* D :=
  (RatFunc.algEquivOfTranscendental x tr).toRingEquiv.trans
    ((IntermediateField.equivOfEq gen).toRingEquiv.trans
      (IntermediateField.topEquiv (F := K) (E := D)).toRingEquiv)

theorem embed (x : F) (tr : Transcendental ℚ x)
    (gen : IntermediateField.adjoin ℚ ({x} : Set F) = ⊤) :
    ∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic),
      Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField) := by
  let e := coordinate ℚ x tr gen
  let j := Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))
  have hj : Function.Injective j :=
    Polynomial.map_injective _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  let r := g0.toRingHom.comp j
  have hr : Function.Injective r := g0_injective.comp hj
  let L : RatFunc ℚ →+* E0.toAffine.FunctionField := IsFractionRing.lift hr
  let m := L.comp e.symm.toRingHom
  have eq : m.comp (algebraMap ℚ F) = algebraMap ℚ E0.toAffine.FunctionField :=
    Subsingleton.elim _ _
  exact ⟨E0, E0_elliptic, ⟨{ m with commutes' := DFunLike.congr_fun eq }⟩⟩

end SimplePole
end


theorem Conjectures.CenterManuscripts.PlaceSimplePoleEmbedding : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); let localParam := fun {F : Type} [Field F] [Algebra ℚ F] (v : V F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {F : Type} [Field F] [Algebra ℚ F] (v : V F) (t : F) (n : ℕ) (x : F) => (∀ w : V F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], ∀ v ∈ R F, ∀ t : F, localParam v t → (∃ x : F, pole v t 1 x) → ∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic), Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField)) := by
  classical
  intro V R genus localParam pole F _ _ _ _ _ v hv t ht hp
  obtain ⟨φ⟩ := hv
  obtain ⟨x, away, hxt, hlead⟩ := hp
  rw [pow_one] at hxt hlead
  have tn : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  have small : x - t ∈ v.1 := by
    rcases hlead with eq | unit
    · rw [eq, sub_self]
      exact v.1.zero_mem
    · have hh := ht.2 _ (v.1.sub_mem hxt v.1.one_mem) unit
      rwa [sub_mul, div_mul_cancel₀ _ tn, one_mul] at hh
  have nx : x ∉ v.1 := by
    intro hx
    have h := v.1.sub_mem hx small
    rw [sub_sub_cancel] at h
    exact ht.1 h
  have lower (z : F) (hz : z ∈ v.1) (hn : z⁻¹ ∉ v.1) : z*x ∈ v.1 := by
    have h := v.1.add_mem (v.1.mul_mem hz small) (ht.2 z hz hn)
    rwa [mul_sub, sub_add_cancel] at h
  obtain ⟨tr, gen⟩ := SimplePole.generates v φ x nx away lower
  exact SimplePole.embed x tr gen
