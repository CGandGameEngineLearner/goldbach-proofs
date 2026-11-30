import Lib.ClassField.Global.CMSplittingCharacters
import New.Congruences.FirstOrder.RitterWeissRealPlace
import New.Congruences.FirstOrder.RitterWeissRayAction

/-! # The norm to the real subfield on an ordinary CM ray quotient

Every finite idèle downstairs is a norm up to a principal idèle. On
the ray quotients extension followed after norm is the operator 1+c.
The obstruction to extension being injective is a principal generator
whose ratio with its conjugate belongs to the upstairs ray level.
-/

noncomputable section

namespace New.BrumerStark.CMRay

open NumberField New.Cohomology
open scoped NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
local notation "F" => maximalRealSubfield K

/-- Extension of finite idèles from the maximal real subfield. -/
abbrev realIdeleIncl := Units.map (finAdeleIncl F K).toMonoidHom
private abbrev norm := Units.map (adeleNorm F K)

variable (W : Subgroup (𝔸f K)ˣ)
local notation "J" => (principalIdele.range ⊔ W)
local notation "W₀" => W.comap (realIdeleIncl (K := K))
local notation "J₀" => (principalIdele.range ⊔ W₀)

omit [IsCMField K] in
theorem incl_principal (x : Fˣ) :
    realIdeleIncl (principalIdele x) = principalIdele (x.map (maximalRealSubfield K).subtype) := by
  apply Units.ext
  simp [realIdeleIncl, principalIdele, Subfield.algebraMap_ofSubfield]

private theorem incl_norm (x : (𝔸f K)ˣ) : realIdeleIncl (norm x) = x * star x :=
  Units.ext (finAdeleIncl_adeleNorm_eq_mul_star x.val)

theorem star_principal (x : Kˣ) : star (principalIdele x) = principalIdele (star x) :=
  Units.ext (star_algebraMap_finAdele x.val)

private theorem star_realIdeleIncl (b : (𝔸f F)ˣ) : star (realIdeleIncl b : (𝔸f K)ˣ) = realIdeleIncl b := by
  apply Units.ext
  exact mem_range_finAdeleIncl_iff.mp ⟨b.val,rfl⟩ (IsCMField.complexConj K)

/-- Extension of an idèle class from the real subfield with the inverse-image ray level. -/
def extend : ((𝔸f F)ˣ ⧸ J₀) →* ((𝔸f K)ˣ ⧸ J) :=
  QuotientGroup.map _ _ realIdeleIncl (sup_le (by
    rintro _ ⟨x,rfl⟩
    exact Subgroup.mem_sup_left ⟨_,(incl_principal x).symm⟩) (fun _ hw ↦ Subgroup.mem_sup_right hw))

variable (hs : ∀ v ∈ W, star v ∈ W)

/-- The norm of finite ray classes to the real field. -/
def normMap : ((𝔸f K)ˣ ⧸ J) →* ((𝔸f F)ˣ ⧸ J₀) :=
  QuotientGroup.map _ _ norm (sup_le (by
    rintro _ ⟨x,rfl⟩
    exact Subgroup.mem_sup_left ⟨_,(map_adeleNorm_principalIdele x).symm⟩) (by
    intro v hv
    apply Subgroup.mem_sup_right
    change realIdeleIncl (norm v) ∈ W
    rw [incl_norm]
    exact W.mul_mem hv (hs v hv)))

/-- Surjectivity holds for ordinary ray classes downstairs in every CM field. -/
theorem normMap_surjective : Function.Surjective (normMap W hs) := by
  let : New.CMType K := {}
  intro b
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective J₀ b
  obtain ⟨x,y,hy⟩ := exists_eq_principalIdele_mul_adeleNorm (L := K) b
  refine ⟨QuotientGroup.mk y, ?_⟩
  change (QuotientGroup.mk (norm y) : _ ⧸ J₀) = QuotientGroup.mk b
  rw [hy, QuotientGroup.mk_mul]
  rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (show principalIdele x ∈ principalIdele.range from ⟨x, rfl⟩)), one_mul]

/-- Complex conjugation on finite ray classes at a conjugation-stable level. -/
def conjugate : ((𝔸f K)ˣ ⧸ J) →* ((𝔸f K)ˣ ⧸ J) :=
  QuotientGroup.map _ _ (starMulAut : MulAut (𝔸f K)ˣ).toMonoidHom (sup_le (by
    rintro _ ⟨x,rfl⟩
    exact Subgroup.mem_sup_left ⟨star x,(star_principal x).symm⟩) (fun v hv ↦ Subgroup.mem_sup_right (hs v hv)))

theorem extend_norm (a : (𝔸f K)ˣ ⧸ J) : extend W (normMap W hs a) = a * conjugate W hs a := by
  induction a using QuotientGroup.induction_on with
  | H x => exact congrArg (QuotientGroup.mk' J) (incl_norm x)

include hs in
/-- If the ratio of a principal generator and its conjugate cannot survive
the ray condition, capitulation from the real quotient is trivial. -/
theorem extend_injective (hrigid : ∀ x : Kˣ, principalIdele (x / star x) ∈ W → star x = x) :
    Function.Injective (extend W) := by
  apply (injective_iff_map_eq_one _).2
  intro b hb
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective J₀ b
  have h := (QuotientGroup.eq_one_iff _).mp (show (QuotientGroup.mk (realIdeleIncl b) : _ ⧸ J) = 1 from hb)
  obtain ⟨_,⟨x,rfl⟩,v,hv,he⟩ := Subgroup.mem_sup.mp h
  have hstar := congrArg star he
  rw [star_mul,star_principal,star_realIdeleIncl,← he] at hstar
  have hw : principalIdele (x / star x) ∈ W := by
    rw [map_div, show principalIdele x / principalIdele (star x) = star v / v by
      apply div_eq_div_iff_mul_eq_mul.2
      simpa [mul_comm] using hstar.symm]
    exact W.div_mem (hs v hv) hv
  have hx := hrigid x hw
  have hxF : x.val ∈ F := (IsCMField.complexConj_eq_self_iff K x.val).mp (congrArg Units.val hx)
  let t : F := ⟨x.val,hxF⟩
  let a := Units.mk0 t (fun hz ↦ x.ne_zero (congrArg Subtype.val hz))
  have ha : a.map (maximalRealSubfield K).subtype = x := Units.ext rfl
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_sup.mpr
  refine ⟨principalIdele a,⟨a,rfl⟩,b / principalIdele a,?_,mul_div_cancel _ _⟩
  change realIdeleIncl (b / principalIdele a) ∈ W
  rw [map_div, incl_principal, ha, ← he, mul_div_cancel_left]
  exact hv

open New.OddPart.RitterWeiss.Tate

variable {k : Type} [Field k] [NumberField.IsTotallyReal k] [Algebra k K]

include hs in
/-- The class term of the assembled cone quotients by precisely the image of the real classes. -/
theorem rayNorm_eq_extension (k : Type) [Field k] [NumberField.IsTotallyReal k] [Algebra k K] :
    rayNorm (galoisClassRep k K) W (cmConjugation k K) =
      LinearMap.range (extend W).toAdditive.toIntLinearMap := by
  rw [rayNorm_eq_range W (cmConjugation k K) (conjugate W hs).toAdditive (fun _ ↦ rfl)]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Additive.ofMul (normMap W hs x.toMul), extend_norm W hs x.toMul⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := normMap_surjective W hs x.toMul
    exact ⟨Additive.ofMul y, (extend_norm W hs y).symm.trans (congrArg (extend W) hy)⟩

variable {S T : Set (FinPlace K)}

/-- On the fixed places, the divisor of a principal element and of its conjugate agree.
If their quotient meets the ray condition, Kronecker makes it a root of unity. -/
theorem ratio_torsion_of_ray (hfix : ∀ w ∈ S, cmConjugation k K • w = w)
    (x : Kˣ) (hx : principalIdele (x / star x) ∈ rayIdeleSubgroup K S T) :
    IsOfFinOrder (x / star x) ∧ x / star x ∈ New.smoothUnits K T := by
  let y := x / star x
  obtain ⟨hcongr, hoff⟩ := mem_rayIdeleSubgroup.mp hx
  have hy : (y : K) = (x : K) / star (x : K) := by simp [y, div_eq_mul_inv]
  have hint : IsIntegral ℤ (y : K) := by
    apply (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mpr
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K
    intro w
    by_cases hw : w ∈ S
    · have he := GroundTheory.Global.SemiLocal.valuation_smul (cmConjugation k K) w (x : K)
      rw [hfix w hw] at he
      change w.valuation K (star (x : K)) = _ at he
      rw [hy, map_div₀, he, div_self (by simp)]
    · have hu : Valued.v ((principalIdele y).val w) = 1 := by
        by_cases ht : w ∈ T
        · exact valued_eq_one_of_sub_one_lt_one (hcongr w ht)
        · exact hoff w (fun h ↦ h.elim hw ht)
      simpa [principalIdele] using hu.le
  have harch (φ : K →+* ℂ) : ‖φ (y : K)‖ = 1 := by
    rw [hy, map_div₀, map_star_complex, norm_div, norm_star, div_self (by simp)]
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hint harch
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext hpow⟩, ?_⟩
  intro w hw
  rw [← v_algebraMap_eq_valuation (w := w), map_sub, map_one]
  exact hcongr w hw

/-- DKSW (24) for the inverse-image ordinary level downstairs. The smoothing condition
is the source condition that no nontrivial root of unity is trivial at every place in T. -/
theorem card_ray_eq_minus_mul_real (hfix : ∀ w ∈ S, cmConjugation k K • w = w)
    (hs : ∀ v ∈ rayIdeleSubgroup K S T, star v ∈ rayIdeleSubgroup K S T)
    (hsmooth : ∀ ζ : Kˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits K T → ζ = 1) :
    let W := rayIdeleSubgroup K S T
    let N := rayNorm (galoisClassRep k K) W (cmConjugation k K)
    Nat.card (IdeleRayClassGroup K S T) =
      Nat.card (Additive (IdeleRayClassGroup K S T) ⧸ N) *
        Nat.card ((𝔸f F)ˣ ⧸ (principalIdele.range ⊔ W.comap realIdeleIncl)) := by
  intro V N
  have hi := extend_injective V hs fun x hx ↦ by
    obtain ⟨ht, hm⟩ := ratio_torsion_of_ray hfix x hx
    exact (div_eq_one.mp (hsmooth _ ht hm)).symm
  have he := AddMonoidHom.ofInjective (f := (extend V).toAdditive) hi
  have hc := Submodule.card_eq_card_quotient_mul_card N
  change Nat.card (IdeleRayClassGroup K S T) = _ at hc
  rw [hc, Nat.mul_comm]
  congr 1
  change Nat.card (rayNorm (galoisClassRep k K) V (cmConjugation k K)) = _
  rw [rayNorm_eq_extension V hs k]
  exact Nat.card_congr he.symm.toEquiv

/-- A place downstairs is depleted precisely when its whole fibre is depleted upstairs.
One smoothing place imposes the residue-one condition on the downstairs idèle. -/
theorem comap_ray_level {L H : Type} [Field L] [NumberField L] [Field H] [NumberField H]
    (f : L →+* H) (S T : Set (FinPlace H)) :
    (rayIdeleSubgroup H S T).comap (Units.map (adeleMap f).toMonoidHom) =
      rayIdeleSubgroup L ((FinPlace.comap f '' Sᶜ)ᶜ) (FinPlace.comap f '' T) := by
  ext x
  let y := Units.map (adeleMap f).toMonoidHom x
  change y ∈ rayIdeleSubgroup H S T ↔ _
  have hu (w : FinPlace H) : Valued.v (y.val w) = 1 ↔ Valued.v (x.val (w.comap f)) = 1 := by
    change Valued.v ((adeleMap f x.val) w) = 1 ↔ _
    rw [adeleMap_apply f rfl x.val]
    exact (isEquiv_comap_locMap f rfl).eq_one_iff_eq_one
  have hr (w : FinPlace H) : Valued.v (y.val w - 1) < 1 ↔ Valued.v (x.val (w.comap f) - 1) < 1 := by
    change Valued.v ((adeleMap f x.val) w - 1) < 1 ↔ _
    rw [adeleMap_apply f rfl x.val, ← map_one (locMap f (w := w) rfl), ← map_sub]
    exact (isEquiv_comap_locMap f rfl).lt_one_iff_lt_one
  constructor
  · rintro ⟨ht, ho⟩
    constructor
    · rintro _ ⟨w, hw, rfl⟩
      exact (hr w).1 (ht w hw)
    · intro v hv
      have hS : v ∈ FinPlace.comap f '' Sᶜ := Classical.byContradiction (fun h ↦ hv (Or.inl h))
      obtain ⟨w, hw, rfl⟩ := hS
      exact (hu w).1 (ho w (fun h ↦ h.elim hw (fun ht ↦ hv (Or.inr ⟨w, ht, rfl⟩))))
  · rintro ⟨ht, ho⟩
    refine ⟨fun w hw ↦ (hr w).2 (ht _ ⟨w, hw, rfl⟩), ?_⟩
    intro w hw
    apply (hu w).2
    by_cases h : w.comap f ∈ FinPlace.comap f '' T
    · exact valued_eq_one_of_sub_one_lt_one (ht _ h)
    · exact ho _ (fun hm ↦ hm.elim (fun hc ↦ hc ⟨w, fun hS ↦ hw (Or.inl hS), rfl⟩) h)

omit [IsCMField K] in
/-- Transport of a ray level by an automorphism preserving the finite place sets. -/
theorem transport_mem_ray {k : Type} [Field k] [Algebra k K] (g : K ≃ₐ[k] K)
    (hS : ∀ w ∈ S, g • w ∈ S) (hT : ∀ w ∈ T, g⁻¹ • w ∈ T)
    (hT' : ∀ w ∈ T, g • w ∈ T) {x : (𝔸f K)ˣ} (hx : x ∈ rayIdeleSubgroup K S T) :
    finiteTransport g x ∈ rayIdeleSubgroup K S T := by
  have hc (w : FinPlace K) : w.comap g.toRingHom = g⁻¹ • w :=
    GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul g w
  have ha (w : FinPlace K) : (finiteTransport g x).val w = locMap g.toRingHom (hc w) (x.val (g⁻¹ • w)) :=
    adeleMap_apply g.toRingHom (hc w) x.val
  obtain ⟨ht, ho⟩ := mem_rayIdeleSubgroup.mp hx
  constructor
  · intro w hw
    rw [ha, ← map_one (locMap g.toRingHom (hc w)), ← map_sub, v_locMap_eq_of_surjective _ _ g.surjective]
    exact ht _ (hT _ hw)
  · intro w hw
    rw [ha, v_locMap_eq_of_surjective _ _ g.surjective]
    exact ho _ (fun hm ↦ hw (hm.elim (fun h ↦ Or.inl (by simpa using hS _ h))
      (fun h ↦ Or.inr (by simpa using hT' _ h))))

/-- Over a totally real base, a Galois-stable set of places contains each entire fibre
of the projection to the maximal real subfield. -/
theorem real_fibre_saturated (hS : ∀ (g : K ≃ₐ[k] K) w, w ∈ S → g • w ∈ S)
    {u v : FinPlace K} (h : u.below F = v.below F) (hu : u ∈ S) : v ∈ S := by
  obtain ⟨g, hg⟩ := FinPlace.exists_gal_comap_eq h
  let a : K ≃ₐ[k] K :=
    { g.toRingEquiv with
      commutes' x := by
        let := IsTotallyReal.ofRingEquiv (algebraMap k K).rangeRestrictFieldEquiv
        have hx := IsTotallyReal.le_maximalRealSubfield (algebraMap k K).fieldRange
          (show algebraMap k K x ∈ (algebraMap k K).fieldRange from ⟨x, rfl⟩)
        exact g.commutes (⟨algebraMap k K x, hx⟩ : F) }
  have ha : u.comap a.toRingHom = a⁻¹ • u :=
    GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul a u
  change u.comap a.toRingHom = v at hg
  exact hg ▸ ha.symm ▸ hS a⁻¹ u hu

/-- The ordinary level downstairs in the actual ray exact sequence. -/
theorem comap_ray_real (hS : ∀ (g : K ≃ₐ[k] K) w, w ∈ S → g • w ∈ S) :
    (rayIdeleSubgroup K S T).comap realIdeleIncl =
      rayIdeleSubgroup F (FinPlace.below F '' S) (FinPlace.below F '' T) := by
  have he : (FinPlace.below F '' Sᶜ)ᶜ = FinPlace.below F '' S := by
    ext v
    obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap F K) v
    constructor
    · intro hm
      exact ⟨w, Classical.byContradiction (fun h ↦ hm ⟨w, h, rfl⟩), rfl⟩
    · rintro ⟨u, hu, huv⟩ ⟨y, hy, hyv⟩
      exact hy (real_fibre_saturated hS (huv.trans hyv.symm) hu)
  exact (comap_ray_level (algebraMap F K) S T).trans (congrArg (fun U ↦ rayIdeleSubgroup F U _) he)

end New.BrumerStark.CMRay
