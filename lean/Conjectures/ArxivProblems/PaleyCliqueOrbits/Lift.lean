import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Square
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Higher
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Cubic

/-!
# Concentration and descent

Combine the extension degree estimates with the sharp subline
intersection test. Move the resulting subline back to the input field.
-/

/-! At the endpoint the number off the candidate subline is decisive.
An inversion at a marked pole and a change of scale preserve all the power
equalities. If no chart has d−1 base points, the exterior has strictly more
than the number in the known extremal constructions. -/

noncomputable section
namespace PaleyEdge

open Polynomial Finset PaleyNeighbors PaleyChart

variable {K : Type*} [Field K] {S T A V : Finset K} {q h : ℕ}

/-- The optimized moment already gives 36 at the one tight cubic. -/
theorem bound343 (B : Neighbors T A V q h) (he : q = 343) :
    A.card+1 ≤ 36 := by
  subst q
  have hA := B.cap.at343 rfl
  have hc := B.card
  have hV : (133:ℤ) ≤ V.card := by norm_num at hc; omega
  have hm := B.moment 7 1 2 (Or.inl le_rfl) (by decide) (by decide)
  rw [show Nat.sqrt 343 = 18 by norm_num] at hm
  norm_num at hm
  by_contra! hu
  have h : (36:ℤ) ≤ A.card := by omega
  linarith only [hm,hV,mul_le_mul_of_nonneg_right h (Int.natCast_nonneg V.card)]

variable [DecidableEq K]

def core (q : ℕ) (S : Finset K) : Finset K := S.filter (fun z => z^q = z)

def Rich (S : Finset K) (q d : ℕ) : Prop :=
  ∃ a ∈ S, ∃ u ∈ S, ∃ v ∈ S, u ≠ a ∧ v ≠ a ∧ u ≠ v ∧
    d ≤ (core q ((S.erase a).image (coord a u v))).card + 1

def CapPlus (q m : ℕ) : Prop := Cap q m ∧ (q = 343 → m ≤ 40)

theorem normalize_endpoint (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 25 ≤ q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hc : q + q % 4 = 2 * S.card)
    (hi : ∀ z ∈ S, (z^q)^q = z)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^(h+1) = (z^q-w^q)^(h+1))
    (hn : (core q S).card+1 < h+1) {U : Finset K}
    (hU : U ⊆ S) (hf : ∀ z ∈ U, z^q = z) :
    CapPlus q (U.card+1) := by
  classical
  let A := S.filter (fun z => z^q = z)
  let V := S.filter (fun z => ¬ z^q = z)
  have hal (z : K) (hz : z ∈ A) : z ∈ S ∧ z^q=z := by simpa only [A,mem_filter] using hz
  have hvl (z : K) (hz : z ∈ V) : z ∈ S ∧ z^q≠z := by simpa only [V,mem_filter] using hz
  have hcard : A.card + V.card = S.card := card_filter_add_card_filter_not (fun z => z^q = z)
  have hmiss : q % 4 + 1 < 2 * V.card := by
    change A.card + 1 < h+1 at hn
    have := B.half
    omega
  have hnbr : Neighbors T A V q h := by
    refine ⟨B,h2,hq,hpow,Or.inr ⟨by omega,hmiss⟩,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      exact (B.fix z).mpr (hal z hz).2
    · exact card_pos.mp (by omega)
    · exact fun z hz => (hvl z hz).2.symm
    · exact fun z hz => hi z (hvl z hz).1
    · intro v hv t ht
      have hw := hp t (hal t ht).1 v (hvl v hv).1
      rw [(hal t ht).2] at hw
      exact hw
    · exact fun v hv w hw => hp v (hvl v hv).1 w (hvl w hw).1
  have hUA : U ⊆ A := fun z hz => mem_filter.mpr ⟨hU hz,hf z hz⟩
  have hle := Nat.add_le_add_right (card_le_card hUA) 1
  refine ⟨hnbr.cap.mono hle, ?_⟩
  intro he
  exact hle.trans ((bound343 hnbr he).trans (by decide))

variable {ε : K → K}

theorem bound_subset (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q)
    (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 25 ≤ q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hc : q + q % 4 + 2 = 2 * S.card)
    (hi : ∀ z ∈ S, (z^q)^q = z)
    (hε : ∀ z ∈ S, ε z * ε z = 1)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^(h+1) = ε z*ε w*(z^q-w^q)^(h+1))
    (hn : ¬ Rich S q (h+1)) {U : Finset K}
    (hU : U ⊆ S) (hf : Fractional U q) : CapPlus q U.card := by
  classical
  by_cases hsmall : U.card ≤ 3
  · exact ⟨Cap.small hq hsmall,fun _ => by omega⟩
  obtain ⟨a,b,c,f,hd,_,hF⟩ := hf
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < U.card by omega)
  have hcu := card_erase_add_one he
  have hcs := card_erase_add_one (hU he)
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (U.erase e).card by omega)
  obtain ⟨hu',hu⟩ := mem_erase.mp hu
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  have hE (z : K) (hz : z ∈ U) : σ z*(c*z+f) = a*z+b := by
    rw [hσ]; exact hF _ hz
  let g := coord e u v
  have hg (z : K) (hz : z ≠ e) :
      (g z)^q = g z ↔ σ z*(c*z+f) = a*z+b := by
    rw [← hσ]
    exact coord_fixed σ (hE _ he) hd (hE _ hu) (hE _ hv) hu' hv' huv.symm hz
  let I := (S.erase e).image g
  let J := (U.erase e).image g
  have hcard : J.card+1 = U.card := by
    unfold J g
    rw [card_image_of_injective _ (coord_injective e huv)]
    exact hcu
  have hsize : q + q % 4 = 2 * I.card := by
    unfold I g
    rw [card_image_of_injective _ (coord_injective e huv)]
    omega
  have hJI : J ⊆ I := image_subset_image (erase_subset_erase e hU)
  have hσ2 (z : K) (hz : z ∈ S) : σ (σ z) = z := by rw [hσ,hσ,hi z hz]
  have hp' (z : K) (hz : z ∈ S) (w : K) (hw : w ∈ S) :
      (z-w)^(h+1) = ε z*ε w*(σ z-σ w)^(h+1) := by
    rw [hσ,hσ,hp z hz w hw]
  rw [← hcard]
  refine normalize_endpoint B h2 hq hpow hsize ?_ ?_ ?_ hJI ?_
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rw [← hσ,← hσ]
    exact coord_double σ (hσ2 _ (hU he)) (hσ2 _ (hU hu)) (hσ2 _ (hU hv))
      (hσ2 _ (mem_erase.mp hz).2)
  · intro t ht y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [← hσ,← hσ]
    exact coord_pow σ hε hp' (hU he) (hU hu) (hU hv) hu' hv'
      (mem_erase.mp hz).2 (mem_erase.mp hw).2 (mem_erase.mp hz).1 (mem_erase.mp hw).1
  · exact lt_of_not_ge (fun hge =>
      hn ⟨e,hU he,u,hU hu,v,hU hv,hu',hv',huv,hge⟩)
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact (hg z (mem_erase.mp hz).1).mpr (hE _ (mem_erase.mp hz).2)

end PaleyEdge

end

/-! Reduction to a signed configuration, including equality in the number
of marks. All incidences are measured on the same augmented set. -/

noncomputable section
namespace PaleyEdge

open PaleyChart PaleyNeighbors PaleyMixed SquareFields Polynomial Finset

variable {E K : Type*} [Field E] [Field K] [Fintype E] {p e q d : ℕ}

structure Config (K : Type*) [Field K] (p e d : ℕ) (ι : Type*) [Fintype ι]
    (x ε : ι → K) : Prop where
  nodes : 2*Fintype.card ι = p^e + p^e % 4 + 2
  injective : Function.Injective x
  fix : ∀ i, x i ^ (p^(e+e)) = x i
  signs : ∀ i, ε i * ε i = 1
  pair : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^e)-x j^(p^e))^d
  caps : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → CapPlus (p^e) T.card

def Exclude (K : Type*) [Field K] (p e d : ℕ) : Prop :=
  ∀ (R : Finset K) (ε : K → K),
    ¬ Config K p e d ↥R (fun i => i.val) (fun i => ε i.val)

theorem from_signed [Fact p.Prime] [CharP K p] [DecidableEq K]
    (φ : E →+* K) (hp : 3 ≤ p)
    (ho : Fintype.card E = (p^e)^2) (hq : IsPrimePow (p^e))
    (hbig : 25 ≤ p^e) (hd : 2*d = p^e+1)
    (R : Finset K) (ε : K → K)
    (hN : 2*R.card = p^e+p^e % 4+2)
    (hc : ∀ z ∈ R, (z^(p^e))^(p^e) = z)
    (hs : ∀ z ∈ R, ε z * ε z = 1)
    (hp' : ∀ z ∈ R, ∀ w ∈ R, (z-w)^d = ε z*ε w*(z^(p^e)-w^(p^e))^d)
    (hna : ¬ Rich R (p^e) d) :
    Config K p e d ↥R (fun i => i.val) (fun i => ε i.val) := by
  classical
  obtain ⟨σ,hσ⟩ := extended_conjugation φ ho hq
  have h₂ : (2:K) ≠ 0 := by
    have hu : (↑(2:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using hu
  refine ⟨by simpa only [Fintype.card_coe] using hN,
    Subtype.val_injective,?_,fun i => hs _ i.2,fun i j => hp' _ i.2 _ j.2,?_⟩
  · intro i
    rw [pow_add, pow_mul, hc _ i.2]
  intro U hf
  obtain ⟨a,b,c,g,hdet,hden,he⟩ := hf
  let H := U.image (fun i => i.val)
  have hH : H.card = U.card := card_image_of_injective _ Subtype.val_injective
  rw [← hH]
  obtain ⟨T,B⟩ := base_field φ ho hq.one_lt (d-1) (by omega) σ hσ
  rw [show d = d-1+1 by omega] at hp' hna
  refine bound_subset σ hσ B h₂ hbig PaleyQuartic.shifted_pow hN.symm hc hs hp' hna
    (fun _ hz => ?_) ⟨a,b,c,g,hdet,?_,?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact i.2
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact hden ⟨i,hi⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact he ⟨i,hi⟩

theorem composite [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (hp : 3 ≤ p) (he : 2 ≤ e) (hq : 81 ≤ p^e) (hd : 2*d=p^e+1) :
    Exclude K p e d := by
  intro R ε S
  have hn := S.nodes
  have hc : ∀ T : Finset R, HasMobius (fun i : T => i.val.val) (p^e) → Cap (p^e) T.card :=
    fun T hT => (S.caps T hT).1
  rcases he.eq_or_lt with he|he
  · subst e
    have hl : 11 ≤ p := by
      by_contra! h
      have hodd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      have h9 : p ≠ 9 := fun h => (by have := (Fact.out : p.Prime); rw [h] at this; norm_num at this)
      have hh := Nat.pow_le_pow_left (show p ≤ 8 by omega) 2
      norm_num at hh
      omega
    have hm : p^2 % 4 = 1 := by
      have hp' : p % 2 = 1 :=
        Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
      rw [pow_two,Nat.mul_mod]
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> rw [h]
    exact PaleySquare.Edge.square_impossible hl hd (by omega)
      S.injective S.signs S.pair hc
  by_cases h125 : p^e=125
  · obtain ⟨rfl,rfl⟩ := PaleyShift.prime_exponent (Fact.out : p.Prime) (by omega)
      (show Nat.Prime 5 by decide) (show p^e=5^3 from h125)
    have hd63 : d = 63 := by omega
    subst d
    classical
    norm_num at hn
    exact PaleyClass.Cubic.Boundary.boundary125 (by rw [Fintype.card_coe]; omega)
      S.injective S.fix S.signs S.pair hc
  exact PaleyShift.Boundary.higher hp he hq h125 hd hn S.injective S.fix S.signs S.pair
    hc (fun heq T hT => (S.caps T hT).2 heq)

end PaleyEdge

end

/-! Transfer to the original finite field. The agreement predicate is
unchanged when coordinates are embedded in an extension field. -/

noncomputable section
namespace PaleyEdge

open PaleyChart SquareFields Finset
open scoped Classical

variable {E K : Type*} [Field E] [Field K] {p e q d : ℕ} {S : Finset E}

lemma core_image (φ : E →+* K) (q : ℕ) (U : Finset E) :
    core q (U.image φ) = (core q U).image φ := by
  unfold core
  rw [filter_image]
  apply congrArg (fun X : Finset E => X.image φ)
  apply filter_congr
  intro x _
  exact (show φ x ^ q = φ x ↔ x ^ q = x by rw [← map_pow, φ.injective.eq_iff])

lemma descent (φ : E →+* K) (hr : Rich (S.image φ) q d) : Rich S q d := by
  obtain ⟨a,ha,u,hu,v,hv,hua,hva,huv,h⟩ := hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  refine ⟨x,hx,y,hy,z,hz,mt (congrArg φ) hua,mt (congrArg φ) hva,
    mt (congrArg φ) huv,?_⟩
  have he : ((S.image φ).erase (φ x)).image (coord (φ x) (φ y) (φ z)) =
      ((S.erase x).image (coord x y z)).image φ := by
    rw [← image_erase φ.injective, image_image, image_image]
    apply image_congr
    intro w _
    simp only [Function.comp_apply,coord,rescale,invAt,map_div₀,map_sub,map_inv₀]
  rwa [he,core_image,card_image_of_injective _ φ.injective] at h

variable [Fintype E]

theorem lift_rich (φ : E →+* K) [Fact p.Prime] [CharP K p]
    (hp : 3 ≤ p) (ho : Fintype.card E = (p^e)^2) (hq : IsPrimePow (p^e))
    (hbig : 25 ≤ p^e) (hd : 2*d=p^e+1) (hex : Exclude K p e d)
    (hN : 2*S.card = p^e+p^e % 4+2)
    (η : E → E) (hη : ∀ z ∈ S, η z * η z = 1)
    (hp' : ∀ z ∈ S, ∀ w ∈ S,
      (z-w)^d = η z*η w*(z^(p^e)-w^(p^e))^d) :
    Rich S (p^e) d := by
  apply descent φ
  by_contra hn
  let ε := fun w : K => φ (η (Function.invFun φ w))
  have eps (z : E) : ε (φ z) = φ (η z) := by
    unfold ε
    rw [Function.leftInverse_invFun φ.injective z]
  apply hex (S.image φ) ε
  refine from_signed φ hp ho hq hbig hd _ _ ?_ ?_ ?_ ?_ hn
  · rwa [card_image_of_injective _ φ.injective]
  · intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    rw [← pow_mul,← pow_two,← ho,← map_pow,FiniteField.pow_card]
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [eps,← map_mul,hη _ ha,map_one]
  · intro z hz w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    rw [eps,eps]
    simpa only [map_mul,map_sub,map_pow] using congrArg φ (hp' a ha b hb)

def IsClique (S : Finset E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)

lemma period (ho : Fintype.card E = q^2) (x : E) : (x^q)^q = x := by
  rw [← pow_mul,← pow_two,← ho,FiniteField.pow_card]

lemma clique_eq (ho : Fintype.card E = q^2) (hq : IsPrimePow q)
    (hd : 2*d=q+1) (hS : IsClique S) :
    ∀ x ∈ S, ∀ y ∈ S, (x-y)^d = (x^q-y^q)^d := by
  obtain ⟨σ,hσ⟩ := conjugation ho hq
  intro x hx y hy
  rcases eq_or_ne x y with rfl|hne
  · rw [sub_self,sub_self]
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp (hS x hx y hy hne)
  rw [← hσ,← hσ,← map_sub,← map_pow,hσ,ht,← pow_mul,hd,pow_succ,mul_pow,period ho,mul_comm]

theorem chart_concentration (hp : p.Prime) (hl : 3 ≤ p) (he : 0 < e)
    (ho : Fintype.card E = (p^e)^2) (hbig : 25 ≤ p^e) (hd : 2*d=p^e+1)
    (hex : Exclude (AlgebraicClosure E) p e d)
    (hN : 2*S.card = p^e+p^e % 4) (hS : IsClique S) {δ : E} (hδ : δ ∉ S) :
    Rich (chartSet δ S) (p^e) d := by
  let φ := algebraMap E (AlgebraicClosure E)
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := e*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  let : CharP (AlgebraicClosure E) p := charP_of_injective_ringHom φ.injective p
  have hq : IsPrimePow (p^e) := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩
  obtain ⟨σ,hσ⟩ := conjugation ho hq
  refine lift_rich φ hl ho hq hbig hd hex ?_ (chartSign (p^e) d)
    (fun z _ => chartSign_square hd (period ho z))
    (chartSet_signed (by omega) σ hσ hδ (clique_eq ho hq hd hS))
  rw [chartSet_card hδ]
  omega

theorem nonprime_concentration (hp : p.Prime) (hl : 3 ≤ p) (he : 2 ≤ e)
    (ho : Fintype.card E = (p^e)^2) (hbig : 81 ≤ p^e) (hd : 2*d=p^e+1)
    (hN : 2*S.card = p^e+p^e % 4) (hS : IsClique S) {δ : E} (hδ : δ ∉ S) :
    Rich (chartSet δ S) (p^e) d := by
  refine chart_concentration hp hl (by omega) ho (by omega) hd ?_ hN hS hδ
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := e*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  let : CharP (AlgebraicClosure E) p :=
    charP_of_injective_ringHom (algebraMap E (AlgebraicClosure E)).injective p
  exact composite hl he hbig hd

end PaleyEdge

end
