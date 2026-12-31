import Mathlib
import Conjectures.ArxivProblems.PowerCliqueSpectrum.Interpolation
import Conjectures.ArxivProblems.PowerCliqueSpectrum.Rigidity
import Conjectures.ArxivProblems.PowerCliqueSpectrum.Geometry
import Conjectures.ArxivProblems.PaleyDensitySpectrum
import Conjectures.ArxivProblems.GeneralizedPaleyStability

/-!
# Uniform spectra of maximal cliques in quadratic extensions

Greg Martin and Chi Hoi Yip, Distribution of power residues over shifted
subfields and maximal cliques in generalized Paley graphs, arXiv:2403.04312v2,
Remark 6.2 and the first converse after Conjecture 6.4. Their work gives
fixed-level constructions. We give a two-sided uniform approximation in
degree two. It also covers characteristic two and varying subgroup index.
The equal-degree-and-index question for larger degrees and the separate
Peisert question have different hypotheses.

We use our approved PaleyDensitySpectrum and GeneralizedPaleyStability.
The first gives the index-two case and several interpolation tools over
its own PaleyCliqueGap dependency. The second controls large index.
The prime-order grid method of A. Cochrane, arXiv:2612.36673, motivated
the earlier proof. The additional work here includes uneven digit ranks,
descent with asymmetric contacts, and simultaneous power classes.

* Interpolation and Rigidity produce a rich fractional linear relation
  in the fixed-index positive-density case.
* Torus counts common neighbors of distinct exterior orbits. Geometry
  transfers the relation to the original field and handles maximality.
* Here the bounds are combined. A single triangle and the subfield
  classification handle moving indices above the precision cutoff.

In the proof a is the power index and c is usually the number of allowed
directions. The auxiliary exponent in interpolation may be larger than c.
The final statement names the direction count d. The zero difference is
always a power and introduces no condition on the diagonal.
-/

noncomputable section

namespace PowerLimit

open Polynomial Finset Filter PaleyLimit.Sizes

variable {p a e k q B c : ℕ}

structure Range (a k B q : ℕ) : Prop where
  index : 2 ≤ a
  large : a*a ≤ q
  size : 8*k ≤ q
  positive : 0 < k
  enough : 64*a ≤ B
  shape : ∀ p e : ℕ, p.Prime → 0 < e → p^e=q →
    a ∣ q+1 → Digits.Fits p e a (a/2) (4*k) (k*(B+1))

lemma range_eventually (ha : 2 ≤ a) (hk : 0 < k) (hB : 64*a ≤ B) :
    ∀ᶠ q : ℕ in atTop, Range a k B q := by
  filter_upwards [eventually_ge_atTop (a*a),eventually_ge_atTop (8*k),
    Digits.fits ha (by positivity : 0 < 4*k) (by positivity : 0 < k*(B+1))] with q h₁ h₂ h₃
  exact ⟨ha,h₁,h₂,hk,hB,h₃⟩

private lemma pay {s W : ℕ} (hk : 0 < k) (hs : s ≤ W)
    (hW : k*(B+1)*W ≤ q.sqrt) :
    k*(W*W+B*q.sqrt*(s-1)) ≤ q := by
  have hle : W ≤ q.sqrt := (Nat.le_mul_of_pos_left _ (by positivity)).trans hW
  calc
    _ ≤ k*(q.sqrt*W+B*q.sqrt*W) := by gcongr; omega
    _ = q.sqrt*(k*(B+1)*W) := by ring
    _ ≤ q.sqrt*q.sqrt := Nat.mul_le_mul_left _ hW
    _ ≤ q := Nat.sqrt_le _

/-- Cliques of positive density contain arbitrarily large constant
multiples of the square-root scale in a fractional linear chart.
The exponent involves the actual subgroup, including in characteristic two. -/
theorem Range.incidence (H : Range a k B q)
    {K : Type*} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (he : 0 < e) (hq : p^e=q) (hc : 0 < c) (hac : a*c=q+1)
    {S : Finset K} (hdense : q < k*S.card) (hi : ∀ z ∈ S, (z^q)^q=z)
    (hsq : ∀ z ∈ S, ∀ u ∈ S, (z-u)^c = (z^q-u^q)^c) :
    ∃ U ⊆ S, B*q.sqrt < U.card ∧ PaleyMixed.HasMobius (fun i : U => i.val) q := by
  have hp := (Fact.out : p.Prime)
  have hk := H.positive
  obtain ⟨d,n,s,W,hd,hpow,hn,hnq,hs,hsw,hW,hWn,hN,hA,hg⟩ :=
    Digits.usable H.index hk (by positivity) H.large H.size hp he hq hac
      (H.shape p e hp he hq ⟨c,hac.symm⟩)
  have hs' := hsw.trans (hWn.trans hnq)
  have hsqrt : s-1 ≤ q.sqrt := by
    have hle : W ≤ q.sqrt := (Nat.le_mul_of_pos_left _ (by positivity)).trans hW
    omega
  have hm : 2*n < S.card*(4*k) := by linarith
  have hz (z : K) (h : z ∈ S) (u : K) (hu : u ∈ S) :
      (u-z)^d = (u^q-z^q)^d := by
    rw [hd,mul_comm (a/2),pow_mul,pow_mul,hsq _ hu _ h]
  have ht : q*s ≤ S.card*(4*k*s) := by
    rw [← mul_assoc S.card]
    exact Nat.mul_le_mul_right _ (by linarith)
  obtain ⟨F,hF,hX,hY,hv⟩ := Sparse.curve hq.symm hpow hn hnq hm hs hs'
    (fun _ hr => orders_lt hr) (erase_subset _ _) hg hz (by positivity) hN hWn hA ht
  have hw : W*W+B*q.sqrt*(s-1) < S.card :=
    Nat.lt_of_mul_lt_mul_left ((pay hk hsw hW).trans_lt hdense)
  have := H.size
  exact Tilt.concentration hq.symm H.index hc hac (by omega) hi hsq hsqrt
    (Nat.mul_le_mul_right _ H.enough) hw F hF hX hY hv

end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open Filter

/-- Lift the marks to an algebraic closure to find the rich curve.
The reciprocal chart on the original field gives the required count. -/
theorem Axis.rich_line [Fintype E] [Fact p.Prime] [CharP E p]
    (he : 0 < m) (hpow : q = p^m) (D : Axis T q a c) (H : Budget a k q)
    (J : Range a k (rich a+3) q) (hS : Whole S q c) (hs : q < k*S.card) :
    ∃ t, Near k q (a^t) S.card := by
  classical
  let L := AlgebraicClosure E
  let φ := algebraMap E L
  let _ : CharP L p := charP_of_injective_ringHom φ.injective p
  let σ := iterateFrobenius L p m
  have hσ (z : L) : σ z = z^q := by rw [hpow]; exact iterateFrobenius_def _ _ _
  let M := S.image φ
  have hm : M.card = S.card := card_image_of_injective S φ.injective
  have hM (z : L) (hz : z ∈ M) : (z^q)^q = z := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    rw [← map_pow,← map_pow,D.period]
  have htest (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (z-u)^c = (z^q-u^q)^c := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have ht := D.test.mp (hS.clique x hx y hy)
    unfold Adj at ht
    simpa only [map_pow,map_sub] using congrArg φ ht
  obtain ⟨U,hU,hsize,hfrac⟩ := J.incidence he hpow.symm D.hc D.hac
    (S := M) (by rwa [hm]) hM htest
  choose f hf hf' using fun i : U => mem_image.mp (hU i.property)
  have hi : Function.Injective f := by
    intro i j heq
    exact Subtype.ext (by rw [← hf' i,← hf' j,heq])
  have hfr : PaleyMixed.HasMobius (fun i => φ (f i)) q := by
    simp_rw [hf']
    exact hfrac
  have hr : rich a*q.sqrt + 3 ≤ Fintype.card U := by
    rw [Fintype.card_coe]
    have := Nat.sqrt_pos.mpr (show 0 < q by have := D.hq;omega)
    rw [add_mul] at hsize
    omega
  obtain ⟨Z,hZ,hcard,hh⟩ := chart_from_mobius φ σ hσ D hS f hi hf hr hfr
  rw [← hcard] at hs ⊢
  exact D.exclusion hpow H hZ hs hh

def Spectrum (E : Type*) [Field E] (k q a : ℕ) : Prop :=
  (∀ S : Finset E, Maximal S a → ∃ t, Near k q (a^t) S.card) ∧
  (∀ t, ∃ S : Finset E, Maximal S a ∧ Near k q (a^t) S.card)

def Works (a k q : ℕ) :=
  ∀ c, 3 ≤ c → a*c = q+1 → IsPrimePow q →
  ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q^2 → Spectrum E k q a

theorem fixed_index (ha : 2 ≤ a) (hk : 0 < k) : ∀ᶠ q in atTop, Works a k q := by
  filter_upwards [affordable a k,range_eventually ha hk
    (show 64*a ≤ rich a+3 by unfold rich;omega)] with q H J
  intro c hc hac hq E _ _ ho
  obtain ⟨p,e,hp,he,hpow⟩ := (isPrimePow_nat_iff _).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP E p := SquareFields.characteristic (t := e*2) hp
    (by rw [Nat.card_eq_fintype_card,ho,← hpow,pow_mul])
  obtain ⟨T,D⟩ := Axis.make hpow he ho ha (by omega) hac
  constructor
  · intro S hS
    rcases le_or_gt (k*S.card) q with hs|hs
    · exact ⟨length a k,small hs ((Nat.le_succ k).trans (level ha k))⟩
    exact D.rich_line he hpow.symm H J (D.maximal.mp hS) hs
  intro t
  obtain ⟨S,hS,hs⟩ := D.realize hpow.symm H t
  exact ⟨S,D.maximal.mpr hS,hs⟩


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open PaleyChart

lemma ordinary (hS : Whole S q c) (hs : 1 < S.card) :
    ∃ U, Whole U q c ∧ (0:E) ∈ U ∧ (1:E) ∈ U ∧ U.card = S.card := by
  classical
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hs
  refine ⟨_,hS.scale hu hv hn,mem_image.mpr ⟨u,hu,?_⟩,mem_image.mpr ⟨v,hv,?_⟩,
    card_image_of_injective _ (rescale_injective hn)⟩
  · simp [rescale]
  simp [rescale,sub_ne_zero.mpr hn.symm]

namespace Axis

variable [Fintype E] [Fact p.Prime] [CharP E p]
    (D : Axis T q a c)
include D

/-- Three or more directions give a triangle off the canonical line.
The two sides at the exterior vertex are exchanged by conjugation. -/
theorem triangle (hpow : q = p^m) (hc : 3 ≤ c) :
    ∃ S, Whole S q c ∧ (0:E) ∈ S ∧ (1:E) ∈ S ∧ S ≠ T := by
  classical
  obtain ⟨ζ,hζ⟩ := D.primitive (show c ∣ q+1 from ⟨a,D.hac.symm.trans (mul_comm ..)⟩)
  have hn : 1+ζ ≠ 0 := by
    intro he
    have h : ζ = -1 := by linear_combination he
    have hd := hζ.dvd_of_pow_eq_one 2 (by rw [h]; simp)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h₁ : 1+ζ^q ≠ 0 := by
    have ha : (1+ζ)^q = 1+ζ^q := by rw [hpow,add_pow_char_pow,one_pow]
    rw [← ha]
    exact pow_ne_zero _ hn
  let z := (1+ζ)⁻¹
  have hz : z^q = ζ*z := by
    have hw : ζ^q*ζ = 1 := by
      rw [← pow_succ,← D.hac,mul_comm a,pow_mul,hζ.pow_eq_one,one_pow]
    have ha : (1+ζ)^q = 1+ζ^q := by rw [hpow,add_pow_char_pow,one_pow]
    rw [show z = _ from rfl,inv_pow,ha,← one_div,← div_eq_mul_inv,div_eq_div_iff h₁ hn]
    linear_combination -hw
  have ht : z ∉ T := by
    intro h
    have he := (D.fixed.mp h).symm.trans hz
    exact hζ.ne_one (by omega) (mul_right_cancel₀ (inv_ne_zero hn : z ≠ 0)
      (by rw [one_mul];exact he.symm))
  have h0 : Allowed q c z := by rw [Allowed,hz,mul_pow,hζ.pow_eq_one,one_mul]
  have h1 : Allowed q c (1-z) := by
    have he : 1-z = z^q := by
      rw [hz,sub_eq_iff_eq_add,add_comm (ζ*z),← one_add_mul]
      exact (mul_inv_cancel₀ hn).symm
    rw [he,Allowed,D.period]
    exact Eq.symm h0
  have hC : Club ({z,0,1} : Finset E) q c := by
    intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
    · rw [D.test,Adj,sub_self,sub_self]
    · rwa [sub_zero]
    · simpa using D.negative.mul h1
    · simpa using D.negative.mul h0
    · exact D.line _ D.zero _ D.zero
    · exact D.line _ D.zero _ D.one
    · exact h1
    · exact D.line _ D.one _ D.zero
    · exact D.line _ D.one _ D.one
  obtain ⟨S,hS,hs⟩ := D.extend hC
  exact ⟨S,hS,hs (by simp),hs (by simp),fun he => ht (he ▸ hs (mem_insert_self z _))⟩

end Axis


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

lemma cube {p j e k s : ℕ} (hp : 1 < p)
    (he : ∃ b : ℕ, 0 < b ∧ e = j*(2*b+1))
    (hs : s = (p^j)^2) (hk : k^3 ≤ p^e) : k*s ≤ p^e := by
  obtain ⟨b,hb,rfl⟩ := he
  have h : (p^j)^3 ≤ p^(j*(2*b+1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by have := hp;positivity) (by omega)
  rw [hs]
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow,← pow_mul _ 2,mul_comm 2, pow_mul _ 3]
  have hv := Nat.mul_le_mul hk (Nat.pow_le_pow_left h 2)
  exact hv.trans_eq (by ring)

/-- The large-index range uses stability, with no asymptotic estimates
depending on the power index. -/
theorem wide (hk : 0 < k) (ha : 4*k < a) (hcut : k^3 ≤ q) : Works a k q := by
  intro c hc hac hq E _ _ ho
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP E p := SquareFields.characteristic (t := e*2) hp
    (by rw [Nat.card_eq_fintype_card,ho,pow_mul])
  have ha' : 2 ≤ a := by omega
  obtain ⟨T,D⟩ := Axis.make rfl he ho ha' (by omega) hac
  have st := (Conjectures.ArxivProblems.GeneralizedPaleyStability
    E p e a c ho ha' hc hac).2
  have hT : Maximal T a := by
    obtain ⟨h₁,h₂,_⟩ := (st T D.zero D.one).mpr (Or.inl D.full)
    exact ⟨h₁,h₂⟩
  have alt (S : Finset E) (hs : Whole S (p^e) c) (h₀ : (0:E) ∈ S) (h₁ : (1:E) ∈ S) :
      S = T ∨ k*S.card ≤ p^e := by
    by_cases h : 2*c ≤ S.card+2
    · have hh := D.maximal.mpr hs
      rcases (st S h₀ h₁).mp ⟨hh.1,hh.2,h⟩ with h'|⟨j,hj,h'⟩
      · exact Or.inl (SquareSupport.Full.eq h' D.full)
      exact Or.inr (cube hp.one_lt hj.2.1 h'.1 hcut)
    right
    have hh := Nat.mul_le_mul_right c ha.le
    linarith only [Nat.mul_le_mul_left k (show S.card ≤ 2*c by omega),hh,hac,D.hq]
  constructor
  · intro S hS
    have h : S.card = p^e ∨ k*S.card ≤ p^e := by
      by_cases hsz : 1 < S.card
      · obtain ⟨U,hU,h₀,h₁,hs⟩ := ordinary (D.maximal.mp hS) hsz
        rw [← hs]
        exact (alt U hU h₀ h₁).imp_left (fun hu : U = T => hu.symm ▸ D.size)
      have := D.at_most
      have := Nat.le_mul_of_pos_right a (show 0 < c by omega)
      exact Or.inr ((Nat.mul_le_mul_left k (show S.card ≤ 1 by omega)).trans (by omega))
    rcases h with h|h
    · exact ⟨0,near_iff.mpr (by simp [h,Nat.dist])⟩
    exact ⟨1,small h (by rw [pow_one];omega)⟩
  intro t
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · exact ⟨T,hT,near_iff.mpr (by simp [D.size,Nat.dist])⟩
  obtain ⟨U,hU,h₀,h₁,hn⟩ := D.triangle (p := p) (m := e) rfl hc
  exact ⟨U,D.maximal.mpr hU,small ((alt U hU h₀ h₁).resolve_left hn)
    (le_trans (by omega : k ≤ a) (Nat.le_self_pow ht.ne' a))⟩


end PowerLimit
end

noncomputable section

namespace PowerLimit

open Finset

variable {E : Type*} [Field E] {p q a c m k l : ℕ}
  {x y v w z : E} {S T U V : Finset E}

open Filter

lemma square_club :
    (∀ x ∈ S, ∀ y ∈ S, ∃ z : E, z^2 = x-y) ↔
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y) := by
  rw [← PaleyLimit.off_diagonal]
  unfold PaleyLimit.Clique
  simp only [isSquare_iff_exists_sq,eq_comm (a := _^2)]

/-- At index two we can use the existing spectrum theorem directly. -/
lemma squares (hk : 0 < k) : ∀ᶠ q in atTop, Works 2 k q := by
  obtain ⟨Q,hQ⟩ := Conjectures.ArxivProblems.PaleyDensitySpectrum k hk
  filter_upwards [eventually_ge_atTop Q] with q hq
  intro c _ hc hp K _ _ hK
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  simp only [Spectrum,Maximal,square_club,near_iff]
  exact hQ q hp hodd hq K hK

/-- Simultaneous cutoff, including unbounded moving indices. -/
theorem uniform (hk : 0 < k) :
    ∀ᶠ q in atTop, ∀ a : ℕ, 2 ≤ a → Works a k q := by
  have h : ∀ᶠ q in atTop, ∀ a ∈ range (4*k+1), 2 ≤ a → Works a k q := by
    rw [eventually_all_finset]
    intro a _
    by_cases ha : 2 ≤ a
    · rcases ha.eq_or_lt with rfl|h
      · exact (squares hk).mono fun _ h _ => h
      exact (fixed_index ha hk).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ha h).elim
  filter_upwards [h,eventually_ge_atTop (k^3)] with q hq hcut
  intro a ha
  rcases le_or_gt a (4*k) with hb|hb
  · exact hq _ (mem_range.mpr (by omega)) ha
  exact wide hk hb hcut


end PowerLimit
end

/-- Uniform reciprocal-power approximation in both directions.
The threshold depends only on the requested precision. -/
theorem Conjectures.ArxivProblems.PowerCliqueSpectrum : (by
  classical
  exact ∀ k : ℕ, 0 < k → ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → Q ≤ q →
    ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q^2 →
    ∀ a d : ℕ, 2 ≤ a → 3 ≤ d → a*d = q+1 →
    let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, ∃ z : E, z^a = x-y
    let M := fun S : Finset E => C S ∧ ∀ T, C T → S ⊆ T → T = S
    let A := fun (S : Finset E) (t : ℕ) => k * Nat.dist (a^t * S.card) q ≤ a^t * q
    (∀ S, M S → ∃ t, A S t) ∧ (∀ t, ∃ S, M S ∧ A S t)) := by
  intro k hk
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (PowerLimit.uniform hk)
  refine ⟨Q,?_⟩
  intro q hp hq E _ _ he a d ha hd had
  have h := hQ q hq a ha d hd had hp E he
  simp only [PowerLimit.Spectrum,PowerLimit.Maximal,PowerLimit.near_iff] at h
  exact h
