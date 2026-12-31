import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Orbit
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Finite

/-!
# Two orbits of Paley cliques for all nonprime parameters from 25

Problem 4 of Goryainov, Masley and Shalaginov, arXiv:2102.03822v3,
asks for the full classification at the second size. See the two-orbit
conjecture in Chen, Goryainov and Hu, arXiv:2410.04024v1, Section 1.
The two examples, their correspondence and their separation are prior
work. See also Brouwer, Goryainov, Shalaginov and Yip, arXiv:2503.09914v2,
pp. 3–4, for the constructions and computational range.

The abstract of Hu and Chen, J. Guangxi Univ. (Natural Science Edition)
51 (2026), 476–487, DOI 10.13624/j.cnki.issn.1001-7445.2026.0476,
also states the two-orbit assertion from 25 and describes their study
of the smaller exceptional parameters. We make no priority claim.

Here we independently prove uniform exhaustion for q = p^n, n ≥ 2,
q ≥ 25, with similarity transitivity for each of the two types.
Our proof extends the signed concentration estimates of the approved
PaleyCliqueGap proof to equality and uses the verified line completions
from CyclotomicCliqueCompletion. For sufficiently large parameters one
can also use incidence estimates in the approved PaleyDensitySpectrum
and PowerCliqueSpectrum proofs. Those estimates alone leave a large
finite range and are not used as premises here.

The last step joins the uniform and small ranges, handles maximality
in both directions and specializes the models to index two. The prime
parameter case remains separate.
-/

/-! Closure of the three small nonprime cases, using the very same
subline bound as in the higher-degree argument. -/

noncomputable section
namespace PaleyEdge

open PaleyChart SquareFields Finset
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] {p e d r k : ℕ} {S : Finset E}

lemma small_concentrate [Fact p.Prime] [CharP E p]
    (hp : 3 ≤ p) (he : 0 < e)
    (ho : Fintype.card E = (p^e)^2) (hbig : 25 ≤ p^e) (hd : 2*d=p^e+1)
    (hN : 2*S.card = p^e+p^e % 4) (hS : IsClique S) {δ : E} (hδ : δ ∉ S)
    (hex : PaleyFinite.Edge.Excluded E (p^e) r k)
    (hr : p^e+2*Nat.sqrt (p^e)+1 < 4*r) (hk : k+3 ≤ S.card) :
    Rich (chartSet δ S) (p^e) d := by
  have hq : IsPrimePow (p^e) :=
    (isPrimePow_nat_iff _).mpr ⟨p,e,Fact.out,he,rfl⟩
  obtain ⟨σ,hσ⟩ := conjugation ho hq
  by_contra hn
  refine hex S ⟨hS,?_,σ,hσ⟩ hk
  intro U hU hf
  have hu := PaleyFinite.Edge.Fractional.turn σ hσ (show δ ∉ U from fun h => hδ (hU h)) hf
  have hsub : U.image (chartCoord δ) ⊆ chartSet δ S :=
    (image_subset_image hU).trans (subset_insert ..)
  have h₂ : (2:E) ≠ 0 := by
    have hu' : (↑(2:ℕ):E) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff E p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using hu'
  obtain ⟨T,B⟩ := base_field (RingHom.id E) ho hq.one_lt (d-1) (by omega) σ hσ
  have hc : p^e+p^e % 4+2 = 2*(chartSet δ S).card := by rw [chartSet_card hδ]; omega
  have hpair := chartSet_signed (by omega) σ hσ hδ (clique_eq ho hq hd hS)
  have hs : ∀ z ∈ chartSet δ S, chartSign (p^e) d z * chartSign (p^e) d z = 1 :=
    fun z _ => chartSign_square hd (period ho z)
  rw [show d = d-1+1 by omega] at hpair hn hs
  have hb := (bound_subset σ hσ B h₂ hbig PaleyQuartic.shifted_pow hc
    (fun z _ => period ho z) hs hpair hn hsub hu).1.first
  rw [card_image_of_injective _ (chartCoord_injective δ)] at hb
  omega

theorem all_nonprime_concentration (hp : p.Prime) (hl : 3 ≤ p) (he : 2 ≤ e)
    (ho : Fintype.card E = (p^e)^2) (hbig : 25 ≤ p^e) (hd : 2*d=p^e+1)
    (hN : 2*S.card = p^e+p^e % 4) (hS : IsClique S) {δ : E} (hδ : δ ∉ S) :
    Rich (chartSet δ S) (p^e) d := by
  by_cases hb : 81 ≤ p^e
  · exact nonprime_concentration hp hl he ho hb hd hN hS hδ
  have hlp : p < 9 := by
    by_contra! h
    exact hb ((Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) he))
  have hle : e < 4 := by
    by_contra! h
    exact hb ((Nat.pow_le_pow_left hl 4).trans (Nat.pow_le_pow_right (by omega) h))
  have hcase : (p = 5 ∧ e = 2) ∨ (p = 3 ∧ e = 3) ∨ (p = 7 ∧ e = 2) := by
    interval_cases p <;> interval_cases e <;> revert hp hbig hb <;> decide
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := e*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact small_concentrate hl (by decide) ho hbig hd hN hS hδ
      (PaleyFinite.Edge.Q25.excludes ho) (by norm_num) (by norm_num at hN; omega)
  · exact small_concentrate hl (by decide) ho hbig hd hN hS hδ
      (PaleyFinite.Edge.Q27.excludes ho) (by norm_num) (by norm_num at hN; omega)
  exact small_concentrate hl (by decide) ho hbig hd hN hS hδ
    (PaleyFinite.Edge.Q49.excludes ho) (by norm_num) (by norm_num at hN; omega)

end PaleyEdge

end

/-! Reduction of the endpoint classification problem to the signed
concentration statement, and the nonprime theorem. -/

noncomputable section
namespace PaleyEdge

open OrbitCompletion Finset
open scoped Classical

variable {E : Type*} [Field E] [Fintype E] {p n q d : ℕ}
  {x y u v b c : E} {S T : Finset E}

open SquareFields

def Extremal (q : ℕ) (S : Finset E) : Prop :=
  IsClique S ∧ (∀ T, IsClique T → S ⊆ T → T = S) ∧ 2*S.card = q+q % 4

def TwoModels (E : Type*) [Field E] [Fintype E] (q d : ℕ) : Prop :=
  (∃ u : E, u^q ≠ u) ∧ ∀ u : E, u^q ≠ u →
  (∀ S : Finset E, Extremal q S ↔ Copy S (direct q d u) ∨ Copy S (curved q d u)) ∧
  ∀ f : E → E, Function.Injective f → Preserves f → (direct q d u).image f ≠ curved q d u

def Concentration (E : Type*) [Field E] (q d : ℕ) : Prop :=
  ∀ S : Finset E, Extremal q S → ∃ δ ∉ S, Rich (chartSet δ S) q d

omit [Fintype E] in
lemma IsClique.edge (hS : IsClique S) (hx : x ∈ S) (hy : y ∈ S) :
    Power 2 (x-y) := by
  rcases eq_or_ne x y with rfl|h
  · exact ⟨0,by simp⟩
  exact (power_sq _).mpr (hS x hx y hy h)

omit [Fintype E] in
lemma Target.extreme (h : Target q S) : Extremal q S := by
  refine ⟨fun _ hx _ hy _ => (power_sq _).mp (h.1.edge hx hy),?_,h.2⟩
  intro T hc hi
  exact Subset.antisymm (fun z hz => (h.1 _).mpr (fun _ hx => hc.edge hz (hi hx))) hi

lemma outside_point (ho : Fintype.card E = q^2) (hq : 5 ≤ q)
    (h : Extremal q S) : ∃ δ : E, δ ∉ S := by
  by_contra! hn
  have hs : S = univ := eq_univ_of_forall hn
  have hi := h.2.2
  rw [hs,card_univ,ho] at hi
  have hr : q % 4 < 4 := Nat.mod_lt _ (by decide)
  nlinarith

variable [Fact p.Prime] [CharP E p] (R : Data E p n 2 d)
include R

lemma closed_iff : Extremal (p^n) S ↔ Target (p^n) S := by
  refine ⟨fun h => ⟨?_,h.2.2⟩, Target.extreme⟩
  refine fun z => ⟨fun hz _ hx => h.1.edge hz hx,fun hz => ?_⟩
  have hc : IsClique (insert z S) := by
    intro a ha b hb hne
    apply (power_sq _).mp
    rcases mem_insert.mp ha with h|ha'
    · rw [h]
      rcases mem_insert.mp hb with h'|hb'
      · exact (hne (h.trans h'.symm)).elim
      exact hz _ hb'
    rcases mem_insert.mp hb with h'|hb'
    · rw [h']
      exact R.rev (hz _ ha')
    exact h.1.edge ha' hb'
  exact h.2.1 _ hc (subset_insert ..) ▸ (mem_insert_self z S)

theorem of_concentration (hd : 5 ≤ d) (ha : Concentration E (p^n) d) :
    TwoModels E (p^n) d := by
  refine ⟨R.outside,fun u hu => ⟨fun S => ?_,fun _ hf hg => different R hu hd hf hg⟩⟩
  constructor
  · intro hs
    obtain ⟨δ,hδ,hr⟩ := ha S hs
    obtain ⟨T,hT,hc,h⟩ := marked_subline R hδ ((closed_iff R).mp hs) hr
    exact from_chart R hu hT hc h
  rintro (h|h)
  · exact (h.target (direct_target R hu)).extreme
  exact (h.target (curved_target R hu)).extreme

omit R [Fact p.Prime] [CharP E p] in
theorem nonprime_models (hp : p.Prime) (hl : 3 ≤ p) (he : 2 ≤ n)
    (ho : Fintype.card E = (p^n)^2) (hbig : 25 ≤ p^n) (hd : 2*d=p^n+1) :
    TwoModels E (p^n) d := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := n*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  have h : Data E p n 2 d := ⟨ho,le_rfl,by omega,hd⟩
  apply of_concentration h (by omega)
  intro S hs
  obtain ⟨δ,hδ⟩ := outside_point ho (by omega) hs
  exact ⟨δ,hδ,all_nonprime_concentration hp hl he ho hbig hd hs.2.2 hs.1 hδ⟩

end PaleyEdge

end

open PaleyEdge OrbitCompletion in
theorem Conjectures.ArxivProblems.PaleyCliqueOrbits : (by
  classical
  exact ∀ p n : ℕ, p.Prime → 3 ≤ p → 2 ≤ n → 25 ≤ p^n →
    ∀ (E : Type*) [Field E] [Fintype E], Fintype.card E = (p^n)^2 →
    let q := p^n
    let d := (q+1)/2
    let R := fun z : E => ∃ a : E, a^2 = z
    let K := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R (x-y)
    let D := fun u : E =>
      let A := insert u (Finset.univ.filter fun x : E => x^q = x ∧ R (x-u))
      if (-1:E)^d = 1 then insert (u^q) A else A
    let B := fun u : E => (D u).image fun x => (x-u)⁻¹
    let M := fun S T : Finset E =>
      ∃ b c : E, c ≠ 0 ∧ R c ∧ S = T.image (fun x => b+c*x)
    (∃ u : E, u^q ≠ u) ∧ ∀ u : E, u^q ≠ u →
      (∀ S : Finset E, (K S ∧ (∀ T, K T → S ⊆ T → T = S) ∧ 2*S.card = q+q % 4) ↔
        M S (D u) ∨ M S (B u)) ∧
      ∀ f : E → E, Function.Injective f → (∀ x y, R (x-y) → R (f x-f y)) →
        (D u).image f ≠ B u) := by
  intro p n hp hl he hbig E _ _ ho q d R K D B M
  have hd : 2*d = p^n+1 := by
    obtain ⟨a,ha⟩ := (show Odd (p^n) from (hp.odd_of_ne_two (by omega)).pow)
    unfold d q
    omega
  have hR (t : E) : IsSquare t ↔ Power 2 t := (power_sq t).symm
  have ht (u : E) : turn u 0 1 = fun x => (x-u)⁻¹ := by
    funext x
    simp only [turn,zero_add,one_div]
  have hD (u : E) : direct (p^n) d u = D u := by
    ext z
    simp only [direct, extendBy, D]
    split <;> simp only [Finset.mem_insert, block_iff, Finset.mem_filter,
      Finset.mem_univ, true_and] <;> rfl
  have h := nonprime_models hp hl he ho hbig hd
  simp only [TwoModels, Extremal, IsClique, hR, Copy, curved, ht, hD, Preserves] at h
  exact h
