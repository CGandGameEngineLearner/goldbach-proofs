import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Caps
import Conjectures.ArxivProblems.PaleyCliqueGap.Correspondence
import Conjectures.ArxivProblems.PaleyCliqueGap.Specialization

/-!
# Normalizing a signed chart at a marked pole
The signs at the endpoints cancel after the change of coordinates.
A fractional linear equation on the input becomes an ordinary affine
equation between the two reciprocal coordinates.
-/

noncomputable section
namespace PaleyChart

open Finset
variable {K : Type*} [Field K]

def invAt (e z : K) : K := (z-e)⁻¹

lemma inv_injective (e : K) : Function.Injective (invAt e) :=
  by
    intro z w h
    unfold invAt at h
    exact sub_left_inj.mp (inv_inj.mp h)

lemma inv_diff (e : K) {z w : K} (hz : z ≠ e) (hw : w ≠ e) :
    invAt e z - invAt e w = (w-z)/((z-e)*(w-e)) := by
  unfold invAt
  have hz' := sub_ne_zero.mpr hz
  have hw' := sub_ne_zero.mpr hw
  field_simp
  ring

variable (σ : K →+* K) {S : Finset K} {d : ℕ} {ε : K → K} {e u v z w : K}

lemma unsigned (hε : ∀ z ∈ S, ε z * ε z = 1)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = ε z*ε w*(σ z-σ w)^d)
    (he : e ∈ S) (hz : z ∈ S) (hw : w ∈ S) (hz' : z ≠ e) (hw' : w ≠ e) :
    (invAt e z-invAt e w)^d = (σ (invAt e z)-σ (invAt e w))^d := by
  rw [← map_sub,inv_diff e hz' hw',map_div₀,map_mul,map_sub,map_sub,map_sub,
    div_pow,mul_pow,div_pow,mul_pow,hp w hw z hz,hp z hz e he,hp w hw e he]
  have hne (u : K) (hu : u ∈ S) : ε u ≠ 0 := by
    intro h
    simpa [h] using hε u hu
  have ht : ε z*ε e*(σ z-σ e)^d * (ε w*ε e*(σ w-σ e)^d) =
      ε w*ε z*((σ z-σ e)^d*(σ w-σ e)^d) := by
    calc
      _ = ε w*ε z*((σ z-σ e)^d*(σ w-σ e)^d) * (ε e*ε e) := by ring
      _ = _ := by rw [hε e he,mul_one]
  rw [ht,mul_div_mul_left _ _ (mul_ne_zero (hne _ hw) (hne _ hz))]

/-- Affine coordinates with two distinguished values zero and one. -/
def rescale (u v x : K) : K := (x-u)/(v-u)

lemma rescale_injective (huv : u ≠ v) : Function.Injective (rescale u v) := by
  intro a b h
  unfold rescale at h
  exact sub_left_inj.mp ((div_left_inj₀ (sub_ne_zero.mpr huv.symm)).mp h)

lemma rescale_diff (u v z w : K) :
    rescale u v z - rescale u v w = (z-w)/(v-u) := by
  unfold rescale
  rw [← sub_div,sub_sub_sub_cancel_right]

lemma rescale_pow (hz : (z-w)^d = (σ z-σ w)^d) (hv : (v-u)^d = (σ v-σ u)^d) :
    (rescale u v z - rescale u v w)^d = (σ (rescale u v z) - σ (rescale u v w))^d := by
  rw [← map_sub,rescale_diff,map_div₀,map_sub,map_sub,div_pow,div_pow,hz,hv]

lemma rescale_fixed {a b c : K} (hu : a*σ u = b*u+c)
    (hv : a*σ v = b*v+c) (ha : a ≠ 0) (hb : b ≠ 0) (h : v ≠ u) :
    σ (rescale u v z) = rescale u v z ↔ a*σ z = b*z+c := by
  have he : a*(σ v-σ u) = b*(v-u) := by rw [mul_sub,hv,hu]; ring
  unfold rescale
  rw [map_div₀,map_sub,map_sub,
    ← mul_div_mul_left (σ z-σ u) (σ v-σ u) ha,he,
    ← mul_div_mul_left (z-u) (v-u) hb,
    div_left_inj₀ (mul_ne_zero hb (sub_ne_zero.mpr h)),mul_sub,hu]
  constructor <;> intro hh <;> linear_combination hh


variable {a b c f : K}

lemma inv_affine (he : σ e*(c*e+f) = a*e+b) (hz : z ≠ e) :
    (a-σ e*c)*σ (invAt e z) = (c*e+f)*invAt e z+c ↔ σ z*(c*z+f) = a*z+b := by
  have hn := sub_ne_zero.mpr hz
  have hn' := sub_ne_zero.mpr (σ.injective.ne hz)
  unfold invAt
  rw [map_inv₀,map_sub]
  field_simp
  constructor <;> intro hh <;> linear_combination he - hh

lemma coeff_ne (he : σ e*(c*e+f) = a*e+b) (hd : a*f-b*c ≠ 0) :
    a-σ e*c ≠ 0 ∧ c*e+f ≠ 0 := by
  have hh : (a-σ e*c)*(c*e+f) ≠ 0 := by
    apply ne_of_eq_of_ne _ hd
    linear_combination -c*he
  exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩

def coord (e u v z : K) : K := rescale (invAt e u) (invAt e v) (invAt e z)

lemma coord_injective (e : K) (huv : u ≠ v) : Function.Injective (coord e u v) :=
  (rescale_injective ((inv_injective e).ne huv)).comp (inv_injective e)

lemma coord_fixed (he : σ e*(c*e+f) = a*e+b) (hd : a*f-b*c ≠ 0)
    (hu : σ u*(c*u+f) = a*u+b) (hv : σ v*(c*v+f) = a*v+b)
    (hu' : u ≠ e) (hv' : v ≠ e) (hvu : v ≠ u) (hz : z ≠ e) :
    σ (coord e u v z) = coord e u v z ↔ σ z*(c*z+f) = a*z+b := by
  obtain ⟨ha,hf⟩ := coeff_ne σ he hd
  exact (rescale_fixed σ ((inv_affine σ he hu').mpr hu) ((inv_affine σ he hv').mpr hv)
    ha hf ((inv_injective e).ne hvu)).trans (inv_affine σ he hz)

lemma coord_pow (hε : ∀ z ∈ S, ε z * ε z = 1)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = ε z*ε w*(σ z-σ w)^d)
    (he : e ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hu' : u ≠ e) (hv' : v ≠ e)
    (hz : z ∈ S) (hw : w ∈ S) (hz' : z ≠ e) (hw' : w ≠ e) :
    (coord e u v z - coord e u v w)^d =
    (σ (coord e u v z) - σ (coord e u v w))^d :=
  rescale_pow σ (unsigned σ hε hp he hz hw hz' hw') (unsigned σ hε hp he hv hu hv' hu')

lemma coord_double (he : σ (σ e) = e) (hu : σ (σ u) = u)
    (hv : σ (σ v) = v) (hz : σ (σ z) = z) :
    σ (σ (coord e u v z)) = coord e u v z := by
  simp only [coord,rescale,invAt,map_div₀,map_sub,map_inv₀,he,hu,hv,hz]


open PaleyNeighbors Polynomial

variable {T : Finset K} {q h : ℕ}

theorem normalized (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 25 ≤ q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hc : q + q % 4 + 2 ≤ 2 * S.card)
    (hi : ∀ z ∈ S, (z^q)^q = z)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^(h+1) = (z^q-w^q)^(h+1))
    (hn : ¬ ∀ z ∈ S, z^q = z) {U : Finset K}
    (hU : U ⊆ S) (hf : ∀ z ∈ U, z^q = z) :
    Cap q (U.card+1) := by
  classical
  let A := S.filter (fun z => z^q = z)
  let V := S.filter (fun z => ¬ z^q = z)
  have hal (z : K) (hz : z ∈ A) : z ∈ S ∧ z^q=z := by simpa only [A,mem_filter] using hz
  have hvl (z : K) (hz : z ∈ V) : z ∈ S ∧ z^q≠z := by simpa only [V,mem_filter] using hz
  have hcard : A.card + V.card = S.card := card_filter_add_card_filter_not (fun z => z^q = z)
  have hnbr : Neighbors T A V q h := by
    refine ⟨B,h2,hq,hpow,Or.inl (by rwa [hcard]),?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      exact (B.fix z).mpr (hal z hz).2
    · by_contra h0
      exact hn (fun z hz => Classical.byContradiction fun hne =>
        h0 ⟨z,mem_filter.mpr ⟨hz,hne⟩⟩)
    · exact fun z hz => (hvl z hz).2.symm
    · exact fun z hz => hi z (hvl z hz).1
    · intro v hv t ht
      have hw := hp t (hal t ht).1 v (hvl v hv).1
      rw [(hal t ht).2] at hw
      exact hw
    · exact fun v hv w hw => hp v (hvl v hv).1 w (hvl w hw).1
  have hUA : U ⊆ A := fun z hz => mem_filter.mpr ⟨hU hz,hf z hz⟩
  exact hnbr.cap.mono (Nat.add_le_add_right (card_le_card hUA) 1)

def Fractional (S : Finset K) (q : ℕ) : Prop :=
  ∃ a b c f : K, a*f-b*c ≠ 0 ∧ (∀ z ∈ S, c*z+f ≠ 0) ∧
    ∀ z ∈ S, z^q*(c*z+f)=a*z+b


/-- Quantitative obstruction to fractional linear agreement on signed marks. -/
theorem fractional_bound (hσ : ∀ z : K, σ z = z^q)
    (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 25 ≤ q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hc : q + q % 4 + 4 ≤ 2 * S.card)
    (hi : ∀ z ∈ S, (z^q)^q = z)
    (hε : ∀ z ∈ S, ε z * ε z = 1)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^(h+1) = ε z*ε w*(z^q-w^q)^(h+1))
    (hn : ¬ Fractional S q) {U : Finset K}
    (hU : U ⊆ S) (hf : Fractional U q) : Cap q U.card := by
  classical
  by_cases hsmall : U.card ≤ 3
  · exact Cap.small hq hsmall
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
  have hsize : q + q % 4 + 2 ≤ 2 * I.card := by
    unfold I g
    rw [card_image_of_injective _ (coord_injective e huv)]
    omega
  have hJI : J ⊆ I := image_subset_image (erase_subset_erase e hU)
  have hσ2 (z : K) (hz : z ∈ S) : σ (σ z) = z := by rw [hσ,hσ,hi z hz]
  have hp' (z : K) (hz : z ∈ S) (w : K) (hw : w ∈ S) :
      (z-w)^(h+1) = ε z*ε w*(σ z-σ w)^(h+1) := by
    rw [hσ,hσ,hp z hz w hw]
  rw [← hcard]
  refine normalized B h2 hq hpow hsize ?_ ?_ ?_ hJI ?_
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
  · intro hall
    have hfull (z : K) (hz : z ∈ S) : σ z*(c*z+f) = a*z+b := by
      rcases eq_or_ne z e with rfl|hne
      · exact hE _ he
      · exact (hg z hne).mp (hall _ (mem_image_of_mem g (mem_erase.mpr ⟨hne,hz⟩)))
    apply hn
    exact ⟨a,b,c,f,hd,fun z hz => (coeff_ne σ (hfull z hz) hd).2,
      fun z hz => by rw [← hσ]; exact hfull z hz⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact (hg z (mem_erase.mp hz).1).mpr (hE _ (mem_erase.mp hz).2)

end PaleyChart
end

/-! Taking a minimal nonaffine subset and changing projective chart. -/

noncomputable section
namespace SquareFields

open Finset
open scoped Classical

variable {K : Type*} [Field K] {q d n : ℕ} {S : Finset K}

/-- Any admissible number of points can be retained while preserving
    failure of affine agreement. Two marked points determine the slope,
    and one more witnesses failure. -/
lemma nonaffine_subset (hn : 3 ≤ n) (hS : n ≤ S.card)
    (hdiff : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = (z^q-w^q)^d)
    (hna : ¬ ∃ a b : K, a^d = 1 ∧ ∀ z ∈ S, z^q = a*z+b) :
    ∃ T : Finset K, T ⊆ S ∧ T.card = n ∧
      ¬ ∃ a b : K, ∀ z ∈ T, z^q = a*z+b := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let a := (u^q-v^q)/(u-v)
  let b := v^q-a*v
  have ha : a^d = 1 := by
    dsimp only [a]
    rw [div_pow, ← hdiff u hu v hv, div_self]
    exact pow_ne_zero _ (sub_ne_zero.mpr huv)
  have hbad : ∃ w ∈ S, w^q ≠ a*w+b := by
    by_contra! h
    exact hna ⟨a,b,ha,h⟩
  obtain ⟨w,hw,hfail⟩ := hbad
  have hsub : ({u,v,w} : Finset K) ⊆ S :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have hc : ({u,v,w} : Finset K).card ≤ n := by
    have h₁ := card_insert_le u ({v,w} : Finset K)
    have h₂ := card_insert_le v ({w} : Finset K)
    rw [card_singleton] at h₂
    omega
  obtain ⟨T,hT,hTS,ht⟩ := exists_subsuperset_card_eq hsub hc hS
  refine ⟨T,hTS,ht,?_⟩
  rintro ⟨c,e,he⟩
  have hv' := he v (hT (by simp))
  have hac : a = c := by
    dsimp only [a]
    rw [he u (hT (by simp)), hv', add_sub_add_right_eq_sub, ← mul_sub,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr huv)]
  have hbe : b = e := by
    dsimp only [b]
    rw [hac,hv',add_sub_cancel_left]
  exact hfail (by rw [hac,hbe]; exact he w (hT (by simp)))

/-- The old point at infinity becomes zero, with sign one. -/
def chartSign (q d : ℕ) (z : K) : K :=
  if z = 0 then 1 else z^d / (z^q)^d

lemma chartSign_zero : chartSign q d (0 : K) = 1 := by simp [chartSign]

lemma chartSign_apply (hq : 0 < q) (z : K) : z^d = chartSign q d z * (z^q)^d := by
  by_cases hz : z = 0
  · simp [chartSign,hz,zero_pow hq.ne']
  rw [chartSign,ite_eq_right hz,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hz))]

lemma chartSign_square (hd : 2*d = q+1) {z : K} (hz : (z^q)^q = z) :
    chartSign q d z * chartSign q d z = 1 := by
  by_cases h : z = 0
  · simp [chartSign,h]
  rw [chartSign,ite_eq_right h, div_mul_div_comm, ← sq, ← sq, ← pow_mul, ← pow_mul,
    Nat.mul_comm d 2, hd, pow_succ, pow_succ, hz, mul_comm (z^q), div_self]
  exact mul_ne_zero h (pow_ne_zero _ h)

lemma chart_pair (hq : 0 < q) (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q)
    {z w v : K} (hv : v^d = (σ v)^d) (h : z-w = v*z*w) :
    (z-w)^d = chartSign q d z * chartSign q d w * (z^q-w^q)^d := by
  rw [← hσ z, ← hσ w, ← map_sub, h, map_mul, map_mul, mul_pow, mul_pow,
    mul_pow, mul_pow, hv, chartSign_apply hq z, chartSign_apply hq w,
    hσ z, hσ w]
  ring


/-- Coordinates of the affine points under the reciprocal map at δ. -/
def chartCoord (δ z : K) : K := (z-δ)⁻¹

lemma chartCoord_injective (δ : K) : Function.Injective (chartCoord δ) := by
  intro x y h
  have he : x-δ=y-δ := inv_injective h
  linear_combination he

lemma chartCoord_sub {x y δ : K} (hx : x ≠ δ) (hy : y ≠ δ) :
    chartCoord δ x - chartCoord δ y = (y-x)*chartCoord δ x*chartCoord δ y := by
  dsimp only [chartCoord]
  field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr hy]
  ring

def chartSet (δ : K) (S : Finset K) : Finset K := insert 0 (S.image (chartCoord δ))

lemma chartSet_card {δ : K} (ho : δ ∉ S) :
    (chartSet δ S).card = S.card+1 := by
  have h0 : (0 : K) ∉ S.image (chartCoord δ) := by
    intro h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    exact ho ((sub_eq_zero.mp (inv_eq_zero.mp e)) ▸ hz)
  rw [chartSet,card_insert_of_notMem h0,card_image_of_injective _ (chartCoord_injective _)]

lemma chartSet_fixed (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q)
    {δ : K} (hδ : (δ^q)^q = δ) (hf : ∀ z ∈ S, (z^q)^q = z) :
    ∀ z ∈ chartSet δ S, (z^q)^q = z := by
  intro z hz
  rw [← hσ, ← hσ]
  rcases mem_insert.mp hz with rfl|h
  · rw [map_zero,map_zero]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  simp only [chartCoord,map_inv₀,map_sub]
  simp only [hσ,hδ,hf x hx]

/-- At zero a fractional linear relation has zero constant numerator.
    On undoing the reciprocal map the relation becomes affine. -/
lemma chart_affine (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q) {δ : K}
    (hδ : δ ∉ S) {a b c g : K} (hdet : a*g-b*c ≠ 0)
    (he : ∀ z ∈ chartSet δ S, z^q*(c*z+g)=a*z+b) :
    ∃ v w : K, ∀ z ∈ S, z^q = v*z+w := by
  have h₀ := he 0 (mem_insert_self _ _)
  rw [← hσ,map_zero,zero_mul,mul_zero,zero_add] at h₀
  subst b
  rw [zero_mul,sub_zero] at hdet
  have ha := left_ne_zero_of_mul hdet
  refine ⟨g/a,σ δ + (c-g*δ)/a,fun z hz ↦ ?_⟩
  have hz' : z ≠ δ := by intro e; exact hδ (e ▸ hz)
  have hz1 : z-δ ≠ 0 := sub_ne_zero.mpr hz'
  have hz2 : σ z-σ δ ≠ 0 := sub_ne_zero.mpr (σ.injective.ne hz')
  have hv := he (chartCoord δ z) (mem_insert_of_mem (mem_image_of_mem _ hz))
  rw [← hσ, chartCoord, map_inv₀, map_sub, add_zero] at hv
  rw [← hσ]
  field_simp [hz1,hz2,ha] at hv ⊢
  linear_combination -hv


lemma chartSet_signed (hq : 0 < q) (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q)
    {δ : K} (hδ : δ ∉ S)
    (hdiff : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = (z^q-w^q)^d) :
    ∀ z ∈ chartSet δ S, ∀ w ∈ chartSet δ S,
      (z-w)^d = chartSign q d z * chartSign q d w * (z^q-w^q)^d := by
  intro z hz w hw
  rcases mem_insert.mp hz with rfl|hz'
  · rw [chartSign_zero,one_mul,zero_pow hq.ne',zero_sub,zero_sub,neg_pow,neg_pow,
      chartSign_apply hq w]
    ring
  rcases mem_insert.mp hw with rfl|hw'
  · rw [chartSign_zero,mul_one,zero_pow hq.ne',sub_zero,sub_zero,chartSign_apply hq z]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw'
  have hx' : x ≠ δ := by intro e; exact hδ (e ▸ hx)
  have hy' : y ≠ δ := by intro e; exact hδ (e ▸ hy)
  apply chart_pair hq σ hσ _ (chartCoord_sub hx' hy')
  rw [map_sub,hσ,hσ,hdiff y hy x hx]

/-- Moving the old point at infinity into the affine chart preserves
    the power identity with endpoint signs. It does not introduce a
    fractional linear agreement on the whole set. -/
theorem signed_chart (hq : 0 < q) (hd : 2*d = q+1)
    (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q)
    {δ : K} (hδ : δ ∉ S) (hδ' : (δ^q)^q = δ)
    (hf : ∀ z ∈ S, (z^q)^q = z)
    (hdiff : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = (z^q-w^q)^d)
    (hna : ¬ ∃ a b : K, ∀ z ∈ S, z^q = a*z+b) :
    ∃ (R : Finset K) (ε : K → K), R.card = S.card+1 ∧
      (∀ z ∈ R, (z^q)^q = z) ∧ (∀ z ∈ R, ε z * ε z = 1) ∧
      (∀ z ∈ R, ∀ w ∈ R, (z-w)^d = ε z * ε w * (z^q-w^q)^d) ∧
      ¬ ∃ a b c g : K, a*g-b*c ≠ 0 ∧ (∀ z ∈ R, c*z+g ≠ 0) ∧
        ∀ z ∈ R, z^q*(c*z+g) = a*z+b := by
  have hfix := chartSet_fixed σ hσ hδ' hf
  refine ⟨chartSet δ S,chartSign q d,chartSet_card hδ,hfix,
    fun z hz ↦ chartSign_square hd (hfix z hz),chartSet_signed hq σ hσ hδ hdiff,?_⟩
  rintro ⟨a,b,c,g,hdet,_,he⟩
  exact hna (chart_affine σ hσ hδ hdet he)

end SquareFields

/-! From an exceptional maximal clique to a signed projective marking. -/

noncomputable section
namespace SquareFields

open Finset

variable {E K : Type*} [Field E] [Field K] [Fintype E] {q d : ℕ}

/-- The q-power map extends to any common ambient field. -/
lemma extended_conjugation (φ : E →+* K)
    (ho : Fintype.card E = q^2) (hq : IsPrimePow q) :
    ∃ σ : K →+* K, ∀ z : K, σ z = z^q := by
  obtain ⟨p, t, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := t*2) hp (by
    rw [Nat.card_eq_fintype_card, ho, pow_mul])
  let : CharP K p := charP_of_injective_ringHom φ.injective p
  exact ⟨iterateFrobenius K p t, fun z ↦ iterateFrobenius_def p t z⟩

/-- A counterexample yields exactly the required number of marked
    points in a common finite chart with no global fractional relation. -/
theorem signed_exceptional (φ : E →+* K)
    (ho : Fintype.card E = q^2) (hq : IsPrimePow q)
    (hd : 2*d = q+1) (hbad : ¬ Gap E q) :
    ∃ (R : Finset K) (ε : K → K), R.card = (q+q % 4)/2+2 ∧
      (∀ z ∈ R, (z^q)^q = z) ∧ (∀ z ∈ R, ε z * ε z = 1) ∧
      (∀ z ∈ R, ∀ w ∈ R, (z-w)^d = ε z * ε w * (z^q-w^q)^d) ∧
      ¬ ∃ a b c g : K, a*g-b*c ≠ 0 ∧ (∀ z ∈ R, c*z+g ≠ 0) ∧
        ∀ z ∈ R, z^q*(c*z+g) = a*z+b := by
  classical
  obtain ⟨S,hlo,hhi,hfix,hdiff,hna⟩ := exceptional φ ho hq hd hbad
  have hq1 := hq.one_lt
  obtain ⟨T,hT,ht,hna'⟩ :=
    nonaffine_subset (by omega : 3 ≤ (q+q % 4)/2+1) hlo hdiff hna
  obtain ⟨σ,hσ⟩ := extended_conjugation φ ho hq
  have hbig : T.card < (univ.image φ).card := by
    rw [card_image_of_injective _ φ.injective, card_univ, ho]
    exact ((card_le_card hT).trans_lt hhi).trans_le (Nat.le_self_pow (by decide) _)
  obtain ⟨δ,hδ,hδ'⟩ := exists_mem_notMem_of_card_lt_card hbig
  have hfixδ : (δ^q)^q = δ := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hδ
    rw [← pow_mul, ← pow_two, ← ho, ← map_pow, FiniteField.pow_card]
  obtain ⟨R,ε,hr,hm⟩ := signed_chart (by omega) hd σ hσ hδ' hfixδ
    (fun z hz ↦ hfix z (hT hz))
    (fun z hz w hw ↦ hdiff z (hT hz) w (hT hw)) hna'
  exact ⟨R, ε, by omega, hm⟩

end SquareFields

/-!
# Reduction to signed data on small components
A counterexample to the gap gives a canonical number of marked points in a
quadratically extended subfield and an explicit bound on every subline.
-/

namespace PaleyChart

open PaleyNeighbors PaleyMixed SquareFields Polynomial Finset

variable {E K : Type*} [Field E] [Field K] [Fintype E] {p e q d : ℕ}

lemma base_field (φ : E →+* K) (ho : Fintype.card E = q^2) (hq : 1 < q)
    (h : ℕ) (hh : 2*h+1 = q) (σ : K →+* K) (hσ : ∀ z, σ z = z^q) :
    ∃ T : Finset K, Base T q h := by
  classical
  obtain ⟨S,hs,hS⟩ := fixed ho hq
  let T := S.image φ
  have hT : T.card = q := (card_image_of_injective S φ.injective).trans hs
  have hf (z : K) (hz : z ∈ T) : z^q = z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← map_pow,hS x hx]
  refine ⟨T,hh,hT,fun z => ⟨hf z,fun he => ?_⟩,fun x y => ?_⟩
  · by_contra hn
    have heq : (X^q-X : K[X]) = 0 := by
      have hi : Function.Injective ((↑) : ↥(insert z T) → K) := Subtype.val_injective
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi ?_ ?_
      · intro w
        rw [eval_sub,eval_pow,eval_X,sub_eq_zero]
        rcases mem_insert.mp w.2 with hw|hw
        · rwa [hw]
        exact hf _ hw
      · rw [Fintype.card_coe,card_insert_of_notMem hn,hT,natDegree_X_pow_sub_X hq]
        omega
    exact X_pow_sub_X_ne_zero hq heq
  · rw [← hσ,← hσ,← hσ,map_sub]

/-- Data used in the digit, square, and exceptional cubic arguments. -/
structure Mark (K : Type*) [Field K] (p e d : ℕ) (ι : Type*) [Fintype ι]
    (x ε : ι → K) : Prop where
  nodes : 2*Fintype.card ι = p^e + p^e % 4 + 4
  injective : Function.Injective x
  fix : ∀ i, x i ^ (p^(e+e)) = x i
  signs : ∀ i, ε i * ε i = 1
  pair : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^e)-x j^(p^e))^d
  cap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → Cap (p^e) T.card

theorem marks [Fact p.Prime] [CharP K p] (φ : E →+* K) (hp : 3 ≤ p)
    (ho : Fintype.card E = (p^e)^2) (hq : IsPrimePow (p^e))
    (hbig : 25 ≤ p^e) (hd : 2*d = p^e+1) (hbad : ¬ Gap E (p^e)) :
    ∃ (R : Finset K) (ε : K → K),
      Mark K p e d ↥R (fun i => i.val) (fun i => ε i.val) := by
  classical
  obtain ⟨R,ε,hR,hc,hs,hp',hna⟩ := signed_exceptional φ ho hq hd hbad
  obtain ⟨σ,hσ⟩ := extended_conjugation φ ho hq
  have hN : 2*R.card = p^e + p^e % 4 + 4 := by omega
  have h₂ : (2:K) ≠ 0 := by
    have hu : (↑(2:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using hu
  refine ⟨R,ε,by simpa only [Fintype.card_coe] using hN,
    Subtype.val_injective,?_,fun i => hs _ i.2,fun i j => hp' _ i.2 _ j.2,?_⟩
  · intro i
    rw [pow_add, pow_mul, hc _ i.2]
  intro U hf
  obtain ⟨a,b,c,g,hdet,hden,he⟩ := hf
  let H := U.image (fun i => i.val)
  have hH : H.card = U.card := card_image_of_injective _ Subtype.val_injective
  rw [← hH]
  obtain ⟨T,B⟩ := base_field φ ho hq.one_lt (d-1) (by omega) σ hσ
  rw [show d = d-1+1 by omega] at hp'
  refine fractional_bound σ hσ B h₂ hbig PaleyQuartic.shifted_pow hN.ge hc hs hp' hna
    (fun _ hz => ?_) ⟨a,b,c,g,hdet,?_,?_⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact i.2
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact hden ⟨i,hi⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact he ⟨i,hi⟩

end PaleyChart
