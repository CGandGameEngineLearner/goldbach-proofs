import Mathlib
import Conjectures.ArxivProblems.PaleyDensitySpectrum

/-!
# Concentration with a retained chart

In our earlier PaleyDensitySpectrum the proof of PaleyLimit.Plane.subline
passes through a reciprocal chart. Retain that witness and reuse its
incidence, concentration, and character estimates. In this range there
can be at most two distinct exterior conjugate classes.
-/

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

variable {p e k : ℕ}

/-- Retain the geometric witness from our PaleyDensitySpectrum proof
(PaleyLimit.Plane.subline), before applying dyadic exclusion. -/
theorem dense_chart [Fact p.Prime] [CharP K p] (hp : 3 ≤ p) (he : 1 ≤ e)
    (hpow : q = p^e) (D : Plane T q w) (h : Window k q)
    (hc : Sizes.cutoff k (2*k) ≤ q)
    {S : Finset K} (hS : Full S) (hs : q < k*S.card) :
    ∃ Z, Full Z ∧ Z.card = S.card ∧ 4*q.sqrt < (Z ∩ T).card := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let _ : CharP L p := charP_of_injective_ringHom φ.injective p
  let σ := iterateFrobenius L p e
  have hσ (z : L) : σ z = z^q := by rw [hpow];exact iterateFrobenius_def _ _ _
  let M := S.image φ
  have hm : M.card = S.card := card_image_of_injective S φ.injective
  have hM (z : L) (hz : z ∈ M) : (z^q)^q = z := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    rw [← map_pow,← map_pow,D.period]
  have hsquare (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (u-z)^(w+1) = (u^q-z^q)^(w+1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have ht := (D.square _).mp (hS.clique b hb a ha)
    rw [D.sub] at ht
    simpa only [map_pow,map_sub] using congrArg φ ht
  have hg (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (z-u)*(z^q-u^q) = 0 ∨ ((z-u)*(z^q-u^q))^w = 1 := by
    by_cases he' : z = u
    · left;rw [he',sub_self,zero_mul]
    have hsub (x y : L) : (x-y)^q = x^q-y^q := by rw [← hσ,map_sub,hσ,hσ]
    right
    exact (split_norm D.half (sub_ne_zero.mpr he') (hsub z u)
      (by rw [hsub,hM _ hz,hM _ hu])).2.mpr (hsquare _ hu _ hz)
  obtain ⟨b,c,F,hc',hb,hF,hx,hy,hvan⟩ := Sizes.incidence hp he hpow h.pos h.large hc
    (S := M) (by rwa [hm]) (d := w+1) (by have := D.half;omega) hsquare
  have hq := calc
    25 ≤ (16*k)^2 := by have := h.pos;nlinarith
    _ ≤ q := h.size
  obtain ⟨U,hU,hsize,hfrac⟩ := concentration hpow D.half hq hM hg hc' hb F hF hx hy hvan
  choose f hf hf' using fun i : U => mem_image.mp (hU i.property)
  have hi : Function.Injective f := by
    intro i j heq
    exact Subtype.ext (by rw [← hf' i,← hf' j,heq])
  have hfr : PaleyMixed.HasMobius (fun i => φ (f i)) q := by
    simp_rw [hf']
    exact hfrac
  exact chart_from_mobius φ σ hσ D.toBase D.negative hS f hi hf
    (by rwa [Fintype.card_coe]) hfr

/-- Three exterior classes together already force a smaller clique. -/
lemma at_most_two [Fact p.Prime] [CharP K p] (hp : q = p^e)
    (D : Plane T q w) (h : Window 32 q) (hV : Reps q V)
    (hr : 4*q.sqrt < (common T V q w).card)
    {n : ℕ} (hs : q ≤ 5*n) (hb : n ≤ (common T V q w).card+2*V.card) :
    V.card ≤ 2 := by
  by_contra! hlt
  have hf := h.few hp D.toBase D.two hV hr
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq (show 3 ≤ V.card by omega)
  let b := (common T W q w).card
  have hwb : n ≤ b+2*q.sqrt := by
    have he : (common T V q w).card ≤ b := card_le_card (common_anti hw)
    omega
  have hc' := common_near hp D.toBase h.error (hV.sub hw) (by omega)
  rw [hc] at hc'
  have hu := (h.cover (n := b+2*q.sqrt) hc' (Nat.le_add_right ..) le_rfl).1
  change 32*(8*(b+2*q.sqrt)) ≤ 32*q+8*q at hu
  have := h.large
  omega

lemma reduction [Fact p.Prime] [CharP K p] (hp : 3 ≤ p) (he : 1 ≤ e)
    (hpow : q = p^e) (D : Plane T q w) (h : Window 32 q)
    (hc : Sizes.cutoff 32 (2*32) ≤ q) (hS : Full S) (hs : q ≤ 5*S.card) :
    ∃ Z V, Full Z ∧ Z.card = S.card ∧ Reps q V ∧ V ⊆ Z ∧ Z \ T ⊆ sat q V ∧ V.card ≤ 2 := by
  obtain ⟨Z,hZ,hn,hr⟩ := dense_chart hp he hpow D h hc hS (by have := h.large;omega)
  obtain ⟨V,hi,hV,hv⟩ := representatives (q := q) (W := Z \ T)
    (fun v hv ef => (mem_sdiff.mp hv).2 ((D.fix _).mpr ef.symm)) (fun v _ => D.period _)
  have eq : Z ∩ T = common T V q w :=
    (D.intersection hZ).trans (Subset.antisymm (common_anti hi) (common_sat hV hv))
  refine ⟨Z,V,hZ,hn,hV,hi.trans sdiff_subset,hv,?_⟩
  apply at_most_two hpow D h hV (by rwa [← eq]) hs
  rw [← eq]
  have ho := (card_le_card hv).trans card_sat
  have := card_sdiff_add_card_inter Z T
  omega

end PaleyThird

end
