import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band09A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section HitCharge. -/
section
open scoped BigOperators Classical
open FiveCycle.HitOverlap FiveCycle.HitSpread FiveCycle.HitPool FiveCycle.HitCoins

namespace FiveCycle.HitCharge

variable {ι : Type*}

theorem links_sum (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ)
    {D : ℕ} (h : ∀ i ∈ I, (w i).card ≤ D) :
    (∑ r ∈ S, links I w r) ≤ I.card * D := by
  calc
    _ = ∑ r ∈ S, ∑ i ∈ I, if r ∈ w i then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter]
      simp [links,fibre]
      congr 2
    _ = ∑ i ∈ I, ∑ r ∈ S, if r ∈ w i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ I, D := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact (Finset.card_le_card (show S.filter (fun r => r ∈ w i) ⊆ w i from
        fun r hr => (Finset.mem_filter.mp hr).2)).trans (h i hi)
    _ = _ := by simp

theorem single (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {D : ℕ} (h : ∀ i ∈ I, (w i).card ≤ D) {α : ℝ} (ha : 0 < α)
    (hp : ∀ r ∈ S, α * links I w r ≤ p r) :
    (∑ r ∈ S, (links I w r : ℝ)^2 * (1 / p r)) ≤ I.card * (D : ℝ) / α := by
  calc
    _ ≤ ∑ r ∈ S, (links I w r : ℝ) / α := by
      refine Finset.sum_le_sum fun r hr => ?_
      by_cases hz : links I w r = 0
      · simp [hz]
      have hpos : (0:ℝ) < links I w r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hh := hp r hr
      have ht := (mul_pos ha hpos).trans_le hh
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ ht ha]
      nlinarith only [mul_le_mul_of_nonneg_left hh hpos.le]
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast links_sum S I w h) ha.le

theorem private_coins (w : ι → Finset ℕ) (p : ℕ → ℝ) (ρ : ℝ) {i j : ι} (h : i ≠ j) :
    term (labels w) (prob w p ρ) i j = term w p i j := by
  unfold term
  rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from Subsingleton.elim _ _]
  have hi : Function.Injective (Sum.inl : ℕ → ℕ ⊕ ι) := Sum.inl_injective
  have he := inter w h
  convert_to ((labels w i ∩ labels w j).card : ℝ) /
    (∏ r ∈ labels w i ∩ labels w j, prob w p ρ r) = _ using 1
  · congr 6 <;> exact Subsingleton.elim _ _
  rw [he,Finset.card_image_of_injective _ hi,Finset.prod_image hi.injOn]
  rfl

noncomputable def budget (I : Finset ι) (w : ι → Finset ℕ) (D : ℕ) (ρ α η : ℝ) :=
  I.card * ((↑(D+1 : ℕ) : ℝ) * ρ) + ρ^2 * (I.card * (D : ℝ) / α + D * η^2 * overlap I w)

theorem charge (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {D : ℕ} (h : ∀ i ∈ I, w i ⊆ S) (hd : ∀ i ∈ I, (w i).card ≤ D)
    {ρ α η : ℝ} (hρ : 0 < ρ) (ha : 0 < α) (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, α * links I w r ≤ p r)
    (hl : ∀ i ∈ I, ∀ r ∈ w i, 1 / p r ≤ η * r)
    (hc : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    spread (bits S I) (labels w) I (prob w p ρ) ≤ budget I w D ρ α η := by
  have hp0 (r) (hr : r ∈ S) : 0 ≤ p r := le_trans (by positivity) (hp r hr)
  have hh := HitPool.bound S I w p h he he' hp0 hl hd
  refine le_trans (spread_le _ I _ _ (fun i hi => subset S I w i hi (h i hi)) hρ
    (fun i hi => marginal w p i hρ (hc i hi)) (D+1) (fun i hi => width w i (hd i hi))) ?_
  unfold budget
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (hh.trans (add_le_add (single S I w p hd ha hp) le_rfl))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_)
  exact private_coins w p ρ (Finset.mem_erase.mp hj).1.symm

end FiveCycle.HitCharge
end

/- Upstream section HitRisk. -/
section
open scoped BigOperators Classical
open FiveCycle.HitMoment FiveCycle.HitSpread FiveCycle.MasterBernoulli
open FiveCycle.MasterAverage FiveCycle.JointBernoulli

namespace FiveCycle.HitRisk

variable {ι β : Type*} {M : Finset β} {p : β → ℝ}

theorem restrict (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (base keep : Finset β → Prop)
    (f : Finset β → ℝ) (hf : ∀ a ∈ M.powerset, 0 ≤ f a)
    {t : ℝ} (ht : 0 < t) (h : ∀ a ∈ M.powerset, t > f a → keep a) :
    chance M p base - expectation M p f / t ≤
      chance M p (fun a => base a ∧ keep a) := by
  rw [sub_le_comm, le_div_iff₀ ht]
  unfold chance expectation
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have hw := positive hp a ha
  by_cases hb : base a
  · rw [if_pos hb]
    by_cases hk : keep a
    · rw [if_pos ⟨hb,hk⟩,sub_self,zero_mul]
      exact mul_nonneg hw (hf a ha)
    · rw [if_neg (fun h => hk h.2),sub_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hh => hk (h a ha hh)) hw
  · rw [if_neg hb, if_neg (fun h => hb h.1), sub_zero,zero_mul]
    exact mul_nonneg hw (hf a ha)

noncomputable def risk (M : Finset β) (labels : ι → Finset β) (I : Finset ι)
    (μ : ℝ) (a : Finset β) :=
  (((points I labels a).card : ℝ) - μ)^2 + energy M labels (points I labels a)

theorem expected (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) {μ : ℝ} (hm : (∑ i ∈ I, ∏ r ∈ labels i, p r) = μ) :
    expectation M p (risk M labels I μ) ≤ 2 * spread M labels I p := by
  subst μ
  have he := mean_energy M I labels p h
  have hv := variance M I labels p h
  have hs := second_le M I labels p h (fun i hi => (hp i hi).1)
  unfold expectation at he hv
  unfold expectation risk
  simp_rw [mul_add,Finset.sum_add_distrib]
  linarith only [he,hv,hs]

def good (I : Finset ι) (labels : ι → Finset β) (D : ℕ) (μ e : ℝ) (a : Finset β) : Prop :=
  μ - 2*e ≤ (trim labels (points I labels a) D).card ∧
    ((points I labels a).card : ℝ) ≤ μ + e

theorem sufficient (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) (D : ℕ) {μ e t : ℝ} (he : 0 ≤ e)
    (ht : t ≤ e^2) (hd : t ≤ e * (D + 1 : ℝ)) (a : Finset β)
    (hr : risk M labels I μ a < t) : good I labels D μ e a := by
  let B := points I labels a
  let V := trim labels B D
  have hn : 0 ≤ energy M labels B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : ((B.card : ℝ) - μ)^2 + energy M labels B < t := hr
  have hh : |(B.card : ℝ) - μ| ≤ e := by
    exact (sq_le_sq₀ (abs_nonneg _) he).mp (by rw [sq_abs]; linarith only [hu,ht,hn])
  obtain ⟨hl,hh'⟩ := abs_le.mp hh
  have hu' := removed M labels B D (fun i hi => h i (Finset.mem_filter.mp hi).1)
  have hc : ((B \ V).card : ℝ) ≤ e := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (D:ℝ) + 1)
    exact hu'.trans (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hu.le.trans hd))
  have hs : V ⊆ B := Finset.filter_subset _ _
  have hv : ((B \ V).card : ℝ) + V.card = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hs
  change μ - 2*e ≤ V.card ∧ (B.card : ℝ) ≤ μ + e
  constructor <;> linarith only [hl,hh',hv,hc]

theorem mass (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) {μ : ℝ} (hm : (∑ i ∈ I, ∏ r ∈ labels i, p r) = μ)
    (D : ℕ) {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (hs : t ≤ e^2) (hd : t ≤ e * (D + 1 : ℝ)) (base : Finset β → Prop) :
    chance M p base - 2 * spread M labels I p / t ≤
      chance M p (fun a => base a ∧ good I labels D μ e a) := by
  refine le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (expected hp I labels h hm) ht.le)) ?_
  refine restrict hp base _ _ ?_ ht (fun a _ => sufficient I labels h D he hs hd a)
  exact fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end FiveCycle.HitRisk
end

/- Upstream section HitDeletion. -/
section
open scoped BigOperators Classical
open FiveCycle.TestSpectrum FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.HitMoment FiveCycle.HitSpread

namespace FiveCycle.HitDeletion

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} {l : Labels M}

noncomputable abbrev B (P : Population ι l d) (I : Finset ι) (a : Finset β) : Finset ι :=
  trim P.labels (points I P.labels a) P.D

noncomputable def survivors (P : Population ι l d) (I : Finset ι) (a : Finset β)
    (X : Finset ℕ) : Finset ι :=
  (B P I a).filter fun i => Disjoint X (high l (P.labels i))

theorem sub (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) :
    survivors P I a X ⊆ B P I a :=
  Finset.filter_subset _ _

private theorem mem_points_of_mem_trim (P : Population ι l d) (I : Finset ι) (a : Finset β)
    {i : ι} (hi : i ∈ B P I a) : i ∈ points I P.labels a :=
  (Finset.mem_filter.mp hi).1

theorem loss (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) :
    (B P I a).card ≤ (survivors P I a X).card + (X ∩ high l a).card * P.D := by
  let keep (i : ι) := Disjoint X (high l (P.labels i))
  let hit (r : ℕ) := fibre P.labels (B P I a) (l.tag r)
  have hCover : (B P I a).filter (fun i => ¬keep i) ⊆ (X ∩ high l a).biUnion hit := by
    intro i hi
    obtain ⟨hiB, hNot⟩ := Finset.mem_filter.mp hi
    obtain ⟨r, hrX, hrLabel⟩ := Finset.not_disjoint_iff.mp hNot
    have hiA : P.labels i ⊆ a := (Finset.mem_filter.mp (mem_points_of_mem_trim P I a hiB)).2
    have hrA := high_mono l hiA hrLabel
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_inter.mpr ⟨hrX, hrA⟩,
        Finset.mem_filter.mpr ⟨hiB, ((mem_high l).mp hrLabel).2⟩⟩
  have hLoss : ((B P I a).filter (fun i => ¬keep i)).card ≤ (X ∩ high l a).card * P.D :=
    (Finset.card_le_card hCover).trans
      (Finset.card_biUnion_le_card_mul (X ∩ high l a) hit P.D
        (fun r _ => HitSpread.degree P.labels (points I P.labels a) P.D (l.tag r)))
  rw [← Finset.card_filter_add_card_filter_not (s := B P I a) keep]
  exact Nat.add_le_add_left hLoss _

theorem degree (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) (r : β) :
    ((survivors P I a X).filter fun i => r ∈ P.labels i).card ≤ P.D :=
  (Finset.card_le_card (Finset.filter_subset_filter _ (sub P I a X))).trans
    (HitSpread.degree P.labels (points I P.labels a) P.D r)

theorem induced (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : P.labels i ⊆ a :=
  (Finset.mem_filter.mp (mem_points_of_mem_trim P I a (sub P I a X hi))).2

theorem kept (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : high l (P.labels i) ⊆ high l a \ X := by
  intro r hr
  have hd : Disjoint X (high l (P.labels i)) := (Finset.mem_filter.mp hi).2
  exact Finset.mem_sdiff.mpr
    ⟨high_mono l (induced P I a X i hi) hr, fun hrX => Finset.disjoint_left.mp hd hrX hr⟩

theorem original (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : i ∈ I :=
  (Finset.mem_filter.mp (mem_points_of_mem_trim P I a (sub P I a X hi))).1

end FiveCycle.HitDeletion
end

/- Upstream section HitCut. -/
section
open scoped BigOperators Classical
open FiveCycle.TestSpectrum FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.MasterCrt
open FiveCycle.HitMoment FiveCycle.HitSpread FiveCycle.HitDeletion

namespace FiveCycle.HitCut

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

theorem representatives (T : Finset ℕ) (ht : T ⊆ l.S) :
    ∃ y : ℕ → (ZMod (modulus T))ˣ, ∀ i, (y (P.b i) : ZMod (modulus T)) = P.b i := by
  have hc (i) : ∃ v : (ZMod (modulus T))ˣ, (v : ZMod (modulus T)) = P.b i :=
    PrimitivePower.unit_of_coordinates (P.b i) (fun p => P.u p i)
      (fun p hp => P.unit p (ht hp) i)
  choose v hv using hc
  let y (n : ℕ) := if hn : ∃ i, P.b i = n then v hn.choose else 1
  refine ⟨y,fun i => ?_⟩
  have he : ∃ j, P.b j = P.b i := ⟨i,rfl⟩
  change ((if hn : ∃ j, P.b j = P.b i then v hn.choose else 1) : (ZMod (modulus T))ˣ).val = _
  rw [dif_pos he,hv,he.choose_spec]

theorem size (I : Finset ι) (a : Finset β) (X : Finset ℕ) {μ e : ℝ} {k : ℕ}
    (hg : HitRisk.good I P.labels P.D μ e a) (hx : (X ∩ high l a).card ≤ k) :
    μ - 2*e - k * (P.D : ℝ) ≤ (survivors P I a X).card ∧
      ((survivors P I a X).card : ℝ) ≤ μ + e := by
  have hs := (loss P I a X).trans (Nat.add_le_add_left (Nat.mul_le_mul_right P.D hx) _)
  have he : ((trim P.labels (points I P.labels a) P.D).card : ℝ) ≤
      (survivors P I a X).card + k * (P.D : ℝ) := by exact_mod_cast hs
  have hu : survivors P I a X ⊆ points I P.labels a :=
    (HitDeletion.sub P I a X).trans (Finset.filter_subset _ _)
  exact ⟨sub_le_iff_le_add.mpr (hg.1.trans he),
    (Nat.cast_le.mpr (Finset.card_le_card hu)).trans hg.2⟩

theorem exists_cut (I F : Finset ι) (a : Finset β) (X : Finset ℕ) {μ e ζ : ℝ} {k : ℕ}
    (hm : ∀ i ∈ I, (∏ r ∈ P.labels i, P.p r) = P.ρ)
    (hg : HitRisk.good I P.labels P.D μ e a) (hx : (X ∩ high l a).card ≤ k)
    (hz : 0 ≤ ζ)
    (hs : P.R + (↑(P.s+1 : ℕ) : ℝ) * (1 + P.width * (P.D : ℝ)) + (P.m : ℝ) * P.D +
      1600 * (P.qmax : ℝ) ^ 2 * ((μ + e + F.card) * ζ) ≤ μ - 2*e - k * (P.D : ℝ)) :
    ∃ c : Cut P a, c.T = high l a \ X ∧ c.B = survivors P I a X ∧
      c.C = c.B ∪ F ∧ c.δ = c.C.card * ζ := by
  let T := high l a \ X
  let C := survivors P I a X ∪ F
  have ht : T ⊆ high l a := Finset.sdiff_subset
  have hu := ht.trans (high_subset l a)
  obtain ⟨y,hy⟩ := representatives P T hu
  obtain ⟨hlo,hhi⟩ := size P I a X hg hx
  have hC : (C.card : ℝ) ≤ μ + e + F.card := by
    refine le_trans ?_ (add_le_add hhi le_rfl)
    exact_mod_cast Finset.card_union_le (survivors P I a X) F
  refine ⟨{
    T := T
    subT := ht
    hT := fun p hp => l.prime p (hu hp)
    y := y
    B := survivors P I a X
    C := C
    sub := Finset.subset_union_left
    hy := fun i _ => hy i
    induced := induced P I a X
    marginal := fun i hi => hm i (original P I a X i hi)
    degree := HitDeletion.degree P I a X
    δ := C.card * ζ
    positive := mul_nonneg (Nat.cast_nonneg _) hz
    room := ?_ },rfl,rfl,rfl,rfl⟩
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hC hz) (by positivity))) (hs.trans hlo)

end FiveCycle.HitCut
end

/- Upstream section HitBase. -/
section
open scoped BigOperators Classical
open FiveCycle.HitMoment FiveCycle.HitSpread FiveCycle.MasterBernoulli
open FiveCycle.MasterAverage FiveCycle.JointBernoulli
open FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.TestSpectrum

namespace FiveCycle.HitBase

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

def event (I : Finset ι) (e : ℝ) (other : Finset ℕ → Prop) (a : Finset β) :=
  (other (high l a) ∧ (high l a).card ≤ P.k) ∧
    HitRisk.good I P.labels P.D (I.card * P.ρ) e a

theorem first {α : Type*} (S : Finset α) (p : α → ℝ) :
    expectation S p (fun s => (s.card : ℝ)) = ∑ i ∈ S, p i := by
  have hh := MasterThinning.sum_card_inter_eq S S p
  rw [Finset.inter_self] at hh
  refine Eq.trans ?_ hh
  exact Finset.sum_congr rfl fun s hs => by rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hs)]

theorem size (other : Finset ℕ → Prop) :
    chance l.S (fun i => P.p (l.tag i)) other -
      (∑ i ∈ l.S, P.p (l.tag i)) / (P.k + 1 : ℝ) ≤
      chance M P.p (fun a => other (high l a) ∧ (high l a).card ≤ P.k) := by
  let p := fun i => P.p (l.tag i)
  have he : expectation l.S p (fun s => (s.card : ℝ)) = ∑ i ∈ l.S, p i := first l.S p
  rw [WordProject.chance_high l P.p (fun s => other s ∧ s.card ≤ P.k)]
  change chance l.S p other - (∑ i ∈ l.S, p i) / (P.k + 1 : ℝ) ≤ _
  rw [← he]
  refine HitRisk.restrict (fun i hi => P.prob _ (l.mem i hi)) other
    (fun s => s.card ≤ P.k) _ (fun _ _ => Nat.cast_nonneg _) (by positivity) ?_
  intro s _ h
  have hh : s.card < P.k + 1 := by exact_mod_cast h
  exact Nat.le_of_lt_succ hh

theorem mass (I : Finset ι) (other : Finset ℕ → Prop)
    (h : ∀ i ∈ I, P.labels i ⊆ M)
    (hm : ∀ i ∈ I, (∏ r ∈ P.labels i, P.p r) = P.ρ)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (hs : t ≤ e^2) (hd : t ≤ e * (P.D + 1 : ℝ)) :
    chance l.S (fun i => P.p (l.tag i)) other -
      (∑ i ∈ l.S, P.p (l.tag i)) / (P.k + 1 : ℝ) -
      2 * spread M P.labels I P.p / t ≤ chance M P.p (event P I e other) := by
  have hh : (∑ i ∈ I, ∏ r ∈ P.labels i, P.p r) = I.card * P.ρ := by
    rw [Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul]
  exact (sub_le_sub (size P other) le_rfl).trans
    (HitRisk.mass P.prob I P.labels h hh P.D he ht hs hd _)

end FiveCycle.HitBase
end

/- Upstream section HitDesign. -/
section
open scoped BigOperators Classical
open FiveCycle.TestSpectrum Real FiveCycle.MasterCrt FiveCycle.HitCoins FiveCycle.HitPool FiveCycle.HitCharge
open FiveCycle.WordRange FiveCycle.MasterAverage FiveCycle.WordLabels

namespace FiveCycle.HitDesign

set_option maxHeartbeats 480000 in
structure Pool (ι : Type*) [Fintype ι] (d : ℕ) where
  b : ι → ℕ
  inj : Function.Injective b
  prime : ∀ i, (b i).Prime
  v : ℕ → (ZMod d)ˣ
  S : Finset ℕ
  highPrime : Primes S
  disj : ∀ r ∈ S, ∀ i, r ≠ b i
  I : Finset ι
  w : ι → Finset ℕ
  sub : ∀ i ∈ I, w i ⊆ S
  D : ℕ
  width : ∀ i, (w i).card ≤ D
  p : ℕ → ℝ
  prob : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1
  small : ∀ r ∈ S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ)
  X : ℕ
  z : ℕ
  hz : 0 < z
  hX : 1 < X
  hx : ∀ i, b i ≤ X
  hs : ∀ r ∈ S, z ≤ r ∧ r ≤ X
  pop : 93 * log X ≤ 100 * log (Fintype.card ι)
  ρ : ℝ
  R : ℝ
  η : ℝ
  hR : 0 < R
  hρ : 0 < ρ
  rate : ρ * Fintype.card ι ≤ 8 * R
  hη : 0 ≤ η
  hi : ∀ r ∈ S, p r ≤ η
  feasible : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ

variable {ι : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)

set_option maxHeartbeats 480000 in
private theorem tag_bound {β : Type*} {M : Finset β} (l : Labels M)
    (p : β → ℝ) (η : ℝ) (h : ∀ r ∈ l.S, p (l.tag r) ≤ η) :
    ∀ i ∈ l.S.image l.tag, p i ≤ η := by
  intro i hi
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
  exact h r hr

set_option maxHeartbeats 480000 in
noncomputable def population : Population ι (setup G.highPrime G.I) d where
  b := G.b
  inj := G.inj
  prime := G.prime
  v := G.v
  u r i := if h : r ∈ G.S then ZMod.unitOfCoprime (G.b i)
    ((Nat.coprime_primes (G.prime i) (G.highPrime r h)).mpr (G.disj r h i).symm) else 1
  unit := by
    intro r hr i
    change r ∈ G.S at hr
    simp only [dif_pos hr,ZMod.coe_unitOfCoprime]
  labels := labels G.w
  p := prob G.w G.p G.ρ
  prob := prob_bounds G.S G.I G.w G.p G.hρ G.prob G.feasible
  small := small G.highPrime G.I G.w G.p G.hρ G.small G.feasible
  X := G.X
  w := G.z
  hw := G.hz
  hX := G.hX
  hx := G.hx
  hs := G.hs
  pop := G.pop
  ρ := G.ρ
  R := G.R
  η := G.η
  hR := G.hR
  hρ := G.hρ.le
  rate := G.rate
  hη := G.hη
  hi := tag_bound (setup G.highPrime G.I) (prob G.w G.p G.ρ) G.η G.hi
  k := G.K
  D := G.degree
  width := G.D + 1
  hwid := fun i => width G.w i (G.width i)
  s := G.s
  m := G.m
  qmax := G.qmax

set_option maxHeartbeats 480000 in
theorem marg (i : ι) (hi : i ∈ G.I) :
    (∏ r ∈ (population G).labels i, (population G).p r) = (population G).ρ :=
  marginal G.w G.p i G.hρ (G.feasible i hi)

set_option maxHeartbeats 480000 in
theorem lower (other : Finset ℕ → Prop) {α η e t : ℝ} (ha : 0 < α) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hp : ∀ r ∈ G.S, α * links G.I G.w r ≤ G.p r)
    (hl : ∀ i ∈ G.I, ∀ r ∈ G.w i, 1 / G.p r ≤ η * r)
    (he : 0 ≤ e) (ht : 0 < t) (hs : t ≤ e^2) (hd : t ≤ e * (G.degree + 1 : ℝ)) :
    chance G.S G.p other - (∑ i ∈ G.S, G.p i) / (G.K + 1 : ℝ) -
      2 * budget G.I G.w G.D G.ρ α η / t ≤
      chance (bits G.S G.I) (population G).p (HitBase.event (population G) G.I e other) := by
  have hh := HitCharge.charge G.S G.I G.w G.p G.sub (fun i _ => G.width i)
    G.hρ ha hη hη' hp hl G.feasible
  refine le_trans ?_ (HitBase.mass (population G) G.I other
    (fun i hi => HitCoins.subset G.S G.I G.w i hi (G.sub i hi)) (marg G) he ht hs hd)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) ht.le)

end FiveCycle.HitDesign
end

/- Upstream section HitPaid. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.HitDesign FiveCycle.HitCoins FiveCycle.HitDeletion
open FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.TestSpectrum
open FiveCycle.NeighbourFullNeighbours FiveCycle.NeighbourProduct

namespace FiveCycle.HitPaid

variable {ι β : Type*} [Fintype ι] {d : ℕ}

set_option maxHeartbeats 500000 in
theorem extend {p target d : ℕ} {S T : Finset ℕ}
    (h : OldConditions p target d (modulus S)) (hs : S ⊆ T) :
    OldConditions p target d (modulus T) := by
  obtain ⟨m,r,he,hm,hr,hc,ht⟩ := h.succ_split
  exact ⟨h.pred_dvd,h.pred_mod,m,r,he,hm,hr.trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hs),hc,ht⟩

set_option maxHeartbeats 500000 in
structure Paid (G : Pool ι d) where
  F : Finset ι
  nonempty : F.Nonempty
  target : ℕ
  hd : 16 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 4 ≡ 1 [MOD d]
  rep : ∀ i, (G.v (G.b i) : ZMod d) = G.b i
  sign : ∀ i, 13 < G.b i ∧ Residues (G.b i)
  paid : ∀ i ∈ F, OldConditions (G.b i) target d (modulus ∅)
  rest : ∀ i ∈ G.I, OldConditions (G.b i) target d (modulus (G.w i))

variable {G : Pool ι d} (D : Paid G)

set_option maxHeartbeats 500000 in
theorem valid (a : Finset (ℕ ⊕ ι)) (X : Finset ℕ) (i : ι)
    (hi : i ∈ survivors (population G) G.I a X ∪ D.F) :
    OldConditions (G.b i) D.target d (modulus (high (setup G.highPrime G.I) a \ X)) := by
  rcases Finset.mem_union.mp hi with h | h
  · have hh := HitDeletion.original (population G) G.I a X i h
    apply extend (D.rest i hh)
    have he := high_eq G.highPrime G.I G.w i (G.sub i hh)
    exact he ▸ (show high (setup G.highPrime G.I) (labels G.w i) ⊆
      high (setup G.highPrime G.I) a \ X from kept (population G) G.I a X i h)
  · exact extend (D.paid i h) (Finset.empty_subset _)

variable {M : Finset β} {l : Labels M} {P : Population ι l d} {a : Finset β}

set_option maxHeartbeats 500000 in
structure Retained (c : Cut P a) (F X : Finset ℕ) (target : ℕ) (cap ζ : ℝ) : Prop where
  avoid : Disjoint X c.T
  small : c.T.card ≤ P.k
  sub : F ⊆ c.C.image P.b
  old : ∀ i ∈ c.C.image P.b, OldConditions i target d (modulus c.T)
  bound : ((c.C.image P.b).card : ℝ) ≤ cap
  error : c.δ = ((c.C.image P.b).card : ℝ) * ζ

set_option maxHeartbeats 500000 in
noncomputable def cap (e : ℝ) := G.I.card * G.ρ + e + D.F.card

set_option maxHeartbeats 500000 in
def Room (e ζ : ℝ) (k : ℕ) : Prop :=
  G.R + (↑(G.s+1 : ℕ) : ℝ) * (1 + (↑(G.D+1 : ℕ) : ℝ) * G.degree) +
    (G.m : ℝ) * G.degree + 1600 * (G.qmax : ℝ)^2 * (cap D e * ζ) ≤
      G.I.card * G.ρ - 2*e - k * (G.degree : ℝ)

set_option maxHeartbeats 500000 in
theorem retain {a : Finset (ℕ ⊕ ι)} {X : Finset ℕ} {other : Finset ℕ → Prop}
    {e ζ : ℝ} {k : ℕ} (h : HitBase.event (population G) G.I e other a)
    (hx : (X ∩ high (setup G.highPrime G.I) a).card ≤ k)
    (hz : 0 ≤ ζ) (hs : Room D e ζ k) :
    ∃ c : Cut (population G) a, Retained c (D.F.image G.b) X D.target (cap D e) ζ := by
  obtain ⟨c,ht,hb,hc,hδ⟩ := HitCut.exists_cut (population G) G.I D.F a X
    (marg G) h.2 hx hz hs
  have hn : (c.C.image (population G).b).card = c.C.card :=
    Finset.card_image_of_injective _ G.inj
  refine ⟨c,?_,(Finset.card_le_card c.subT).trans h.1.2,?_,?_,?_,?_⟩
  · rw [ht]
    exact Finset.disjoint_left.mpr fun _ hy hu => (Finset.mem_sdiff.mp hu).2 hy
  · rw [hc]
    exact Finset.image_mono G.b Finset.subset_union_right
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [ht]
    rw [hc,hb] at hi
    exact valid D a X i hi
  · rw [hn,hc,hb]
    have hu := (HitCut.size (population G) G.I a X h.2 hx).2
    refine le_trans ?_ (add_le_add hu (le_refl (D.F.card : ℝ)))
    exact_mod_cast Finset.card_union_le (survivors (population G) G.I a X) D.F
  · rw [hn,hδ]

end FiveCycle.HitPaid
end

/- Upstream section HitUniform. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.HitDesign FiveCycle.HitPaid FiveCycle.HitSieve FiveCycle.HitCoins
open FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.TestSpectrum FiveCycle.MixSuccess FiveCycle.CutSample

namespace FiveCycle.HitUniform

variable {ι β : Type*} [Fintype ι] {d : ℕ} {M : Finset β} {l : Labels M}
    {P : Population ι l d} {a : Finset β}

set_option maxHeartbeats 600000 in
theorem size (c : Cut P a) (h : c.T.card ≤ P.k) : modulus c.T ≤ P.X ^ P.k := by
  calc
    _ ≤ ∏ _i ∈ c.T, P.X := Finset.prod_le_prod' fun i hi =>
      (P.hs i (high_subset l a (c.subT hi))).2
    _ = _ ^ c.T.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (zero_lt_one.trans P.hX) h

variable {G : Pool ι d} (D : Paid G)
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {T X : Finset ℕ} {m J L H k t : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 600000 in
def full (G : Pool ι d) := Finset.univ.image G.b

set_option maxHeartbeats 600000 in
structure Scale (D : Paid G) (r : ∀ b, ℕ → (ZMod (R b))ˣ)
    (T : Finset ℕ) (m J L H k t : ℕ) (e quota u : ℝ) where
  E : ℕ
  A : ℕ
  N : ℕ
  Y : ℕ
  width : ℕ
  n : ℕ
  z : ℕ
  p : ℝ
  ζ : ℝ
  ε : ℝ
  hz : 0 ≤ ζ
  hm : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ E
  hA : E ∣ A
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ A
  hN : G.X ^ G.K ≤ 2 ^ N
  hn : n ≤ T.card
  quota_le : quota ≤ n
  hs : ε ≤ (D.F.card : ℝ)
  he : 0 ≤ e
  scaleF : (D.F.card : ℝ) * (cap D u * ζ) ≤ e^2
  hδ : ε ≤ (D.F.card : ℝ) * ζ
  power : (J : ℝ)^2 * ε ≤ D.F.card * ζ
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ D.F.card * ζ
  ht : 0 < t
  hH : t ^ G.K * G.X ^ (k - 1) ≤ H
  hY : 0 < Y
  bounds : Bounds d (G.X ^ G.K) Y width E A (cap D u) p ε
  rough : ∀ b ∈ T, Squarefree (R b) ∧ (R b).primeFactors.card ≤ width ∧ R b ≤ Y
  lift : ∀ b ∈ T, ∀ i ∈ full G, (r b i : ZMod (R b)) = i

variable [NeZero d] {D} (s : Scale D r T m J L H k t e quota u)

set_option maxHeartbeats 600000 in
def Prepared (S : Finset ℕ) (hS : Primes S) : Prop :=
  2 ^ (Monoid.exponent (ZMod (modulus S))ˣ).factorization 2 ∣ s.A ∧
  Lists (full G) T G.v R D.target s.E s.A L (s.n+s.z) S hS

set_option maxHeartbeats 600000 in
theorem old {a : Finset (ℕ ⊕ ι)} (U : Input (population G) r T m J)
    (c : Cut (population G) a)
    (hr : Retained c (D.F.image G.b) X D.target (cap D u) s.ζ)
    (hp : Prepared s c.T c.hT) (hl : loss U L H c ≤ s.z) :
    Nonempty (Old U (D.F.image G.b) X c L H k t e quota) := by
  letI : NeZero (modulus c.T) := nonzero c
  have hf : (D.F.image G.b).card = D.F.card := Finset.card_image_of_injective _ G.inj
  have hc : D.F.card ≤ (c.C.image (population G).b).card := hf ▸ Finset.card_le_card hr.sub
  have hd : (D.F.card : ℝ) * s.ζ ≤ c.δ := by
    rw [hr.error]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) s.hz
  have hsub : c.C.image (population G).b ⊆ full G :=
    Finset.image_mono G.b (Finset.subset_univ _)
  have hq := HitSieve.union_prob s.bounds
  refine ⟨{
    avoid := hr.avoid
    small := hr.small
    sub := hr.sub
    target := D.target
    paidRep := ?_
    primes := ?_
    old := hr.old
    hd := D.hd
    ht := D.ht
    ht2 := D.ht2
    p := s.p
    hp := s.bounds.hp.le
    hp1 := s.bounds.hp1
    A := s.A
    q := 1 - (1-s.p)^s.A
    eq := rfl
    hq := hq.1
    hq1 := hq.2
    E := s.E
    hm := s.hm
    hL := s.hA
    paid := s.paid
    label := hp.1
    ε := s.ε
    hε := s.bounds.he
    hδ := s.hδ.trans hd
    power := s.power.trans hd
    N := s.N
    n := s.n
    z := s.z
    hN := s.hN
    scale := s.scale.trans hd
    hn := s.hn
    quota_le := s.quota_le
    loss_le := hl
    sieve := HitSieve.supply c.hT c.y s.bounds (size c hr.small) hsub hr.bound
      (s.hs.trans (Nat.cast_le.mpr hc)) ((Finset.card_pos.mpr D.nonempty).trans_le hc)
      s.hY s.rough s.lift hp.2
    he := s.he
    scaleF := ?_
    htpos := s.ht
    hH := s.hH }⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact D.rep i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨G.prime i,D.sign i⟩
  · rw [hf,hr.error]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr.bound s.hz) (Nat.cast_nonneg _)) s.scaleF

end FiveCycle.HitUniform
end

/- Upstream section PairTorsion. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PairTorsion

def pairs (Q : Finset ℕ) : ℕ :=
  ∏ r ∈ Q, ∏ s ∈ Q.erase r, Nat.gcd (r - 1) (s - 1)

private theorem layer_le (b n : ℕ) : (2 * b) * n ≤ n * (n - 1) + b * (b + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hConsecutive (x : ℤ) : 0 ≤ x * (x - 1) := by
    by_cases h : x ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  zify [hn1]
  nlinarith only [hConsecutive ((n : ℤ) - b)]

private theorem min_succ (x a : ℕ) :
    min x (a + 1) = min x a + (if a < x then 1 else 0) := by
  by_cases h : a < x
  · rw [if_pos h, min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h)]
  · have hh : x ≤ a := le_of_not_gt h
    rw [if_neg h, min_eq_left hh, min_eq_left (hh.trans (Nat.le_succ a)), add_zero]

private theorem layer_pairs (Q : Finset ℕ) (v : ℕ → ℕ) (a : ℕ) :
    (∑ r ∈ Q, ∑ s ∈ Q.erase r, if a < min (v r) (v s) then 1 else 0) =
      (Q.filter fun r => a < v r).card * ((Q.filter fun r => a < v r).card - 1) := by
  let R := Q.filter fun r => a < v r
  calc
    _ = ∑ r ∈ Q, if a < v r then (R.erase r).card else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : a < v r
      · have hFilter : (Q.erase r).filter (fun s => a < v s) = R.erase r := by
          ext s
          simp only [R, Finset.mem_filter, Finset.mem_erase]
          tauto
        simp only [lt_min_iff, hr, true_and, ← Finset.sum_filter, hFilter]
        simp
      · simp [hr]
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ r ∈ R, (R.erase r).card) = R.card * (R.card - 1)
      calc
        _ = ∑ _r ∈ R, (R.card - 1) := Finset.sum_congr rfl fun _ hr =>
          Finset.card_erase_of_mem hr
        _ = _ := by simp

private theorem clipped (Q : Finset ℕ) (v : ℕ → ℕ) (b a : ℕ) :
    (2 * b) * (∑ r ∈ Q, min (v r) a) ≤
      (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) a) + (b * (b + 1)) * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hLeft :
        (∑ r ∈ Q, min (v r) (a + 1)) =
          (∑ r ∈ Q, min (v r) a) + (Q.filter fun r => a < v r).card := by
      simp only [min_succ, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    have hRight :
        (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) (a + 1)) =
          (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) a) +
            (Q.filter fun r => a < v r).card * ((Q.filter fun r => a < v r).card - 1) := by
      simp only [min_succ, Finset.sum_add_distrib]
      rw [layer_pairs]
    rw [hLeft, hRight, Nat.mul_add, Nat.mul_succ]
    have hLayer := layer_le b (Q.filter fun r => a < v r).card
    omega

theorem divides (Q : Finset ℕ) (hQ : ∀ r ∈ Q, 1 < r) (j b : ℕ) (hj : 0 < j) :
    (∏ r ∈ Q, Nat.gcd (r - 1) j) ^ (2 * b) ∣ pairs Q * j ^ (b * (b + 1)) := by
  have hSub (r : ℕ) (hr : r ∈ Q) : 0 < r - 1 := Nat.sub_pos_of_lt (hQ r hr)
  have hGcd (r : ℕ) (hr : r ∈ Q) : Nat.gcd (r - 1) j ≠ 0 :=
    (Nat.gcd_pos_of_pos_left j (hSub r hr)).ne'
  have hPair (r : ℕ) (hr : r ∈ Q) (s : ℕ) (_hs : s ∈ Q.erase r) :
      Nat.gcd (r - 1) (s - 1) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left (s - 1) (hSub r hr)).ne'
  have hInner (r : ℕ) (hr : r ∈ Q) : (∏ s ∈ Q.erase r, Nat.gcd (r - 1) (s - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hPair r hr)
  have hPairs : pairs Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hInner
  have hProd : (∏ r ∈ Q, Nat.gcd (r - 1) j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hGcd
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hProd)
    (mul_ne_zero hPairs (pow_ne_zero _ hj.ne'))).mp
  intro p
  let v (r : ℕ) := (r - 1).factorization p
  have hG :
      (∏ r ∈ Q, Nat.gcd (r - 1) j).factorization p =
        ∑ r ∈ Q, min (v r) (j.factorization p) := by
    rw [Nat.factorization_prod_apply hGcd]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.factorization_gcd (hSub r hr).ne' hj.ne', Finsupp.inf_apply]
  have hP : (pairs Q).factorization p = ∑ r ∈ Q, ∑ s ∈ Q.erase r, min (v r) (v s) := by
    unfold pairs
    rw [Nat.factorization_prod_apply hInner]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.factorization_prod_apply (hPair r hr)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Nat.factorization_gcd (hSub r hr).ne' (hSub s (Finset.mem_of_mem_erase hs)).ne',
      Finsupp.inf_apply]
  simp only [Nat.factorization_mul hPairs (pow_ne_zero _ hj.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Nat.nsmul_eq_mul, hG, hP]
  refine (clipped Q v b (j.factorization p)).trans (Nat.add_le_add_right ?_ _)
  exact Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum fun s _ => min_le_left (min (v r) (v s)) _

end FiveCycle.PairTorsion
end

/- Upstream section HitTorsion. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.TestSpectrum FiveCycle.MixSuccess

namespace FiveCycle.HitTorsion

variable {ι β : Type*} [Fintype ι] {d : ℕ} {M : Finset β} {l : Labels M}
    {P : Population ι l d} {a : Finset β}
    {V b j W : ℕ}

set_option maxHeartbeats 480000 in
theorem bound {S Q : Finset ℕ} (hS : Primes S) (h : Q ⊆ S)
    (hv : PairTorsion.pairs S ≤ V) (hb : 0 < b) (hj : 0 < j)
    (hw : V * j^(b*(b+1)) ≤ W^(2*b)) :
    (∏ r ∈ Q, Nat.gcd (r-1) j) ≤ W := by
  have hp (r : ℕ) (hr : r ∈ S) : 1 < r := (hS r hr).one_lt
  have hh : 0 < PairTorsion.pairs S := Finset.prod_pos fun r hr =>
    Finset.prod_pos fun s _ => Nat.gcd_pos_of_pos_left (s-1) (Nat.sub_pos_of_lt (hp r hr))
  have hd := PairTorsion.divides S hp j b hj
  have hc := Nat.le_of_dvd (mul_pos hh (pow_pos hj _)) hd
  refine (Nat.pow_le_pow_iff_left (by omega : 2*b ≠ 0)).mp ?_
  have hd' := Finset.prod_dvd_prod_of_subset Q S (fun r => Nat.gcd (r-1) j) h
  have hu := Nat.le_of_dvd (Finset.prod_pos fun r _ => Nat.gcd_pos_of_pos_right (r-1) hj) hd'
  exact (Nat.pow_le_pow_left hu _).trans (hc.trans ((Nat.mul_le_mul_right _ hv).trans hw))

set_option maxHeartbeats 480000 in
structure Control (V : ℕ) where
  b : ℕ
  pos : 0 < b
  cap : ℕ → ℕ
  h : ∀ j, 0 < j → V * j^(b*(b+1)) ≤ (cap j)^(2*b)

variable (C : Control V)

set_option maxHeartbeats 480000 in
def room (A : Band P) : Prop :=
  ∀ j, 0 < j → j < A.q →
    A.L ^ ((P.s+1)*P.width) * P.X ^ A.h * C.cap j * P.X ^ A.e ≤ A.lo

set_option maxHeartbeats 480000 in
theorem fits_of (A : Band P) (hs : (high l a).card ≤ P.k)
    (hv : PairTorsion.pairs (high l a) ≤ V) (hr : room C A) : fits A a := by
  refine ⟨hs, fun j hj hj' => le_trans ?_ (hr j hj hj')⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (bound (fun p hp => l.prime p (high_subset l a hp)) Finset.Subset.rfl hv C.pos hj (C.h j hj)))

set_option maxHeartbeats 480000 in
def amount (d k L H J j : ℕ) :=
  d * (if j < J then min (H^3 * 2^k) (L^3 * 2^k * C.cap j) else H^3 * 2^k)

set_option maxHeartbeats 480000 in
theorem size_le [NeZero d] (c : Cut P a) (L H J : ℕ)
    (hs : (high l a).card ≤ P.k) (hv : PairTorsion.pairs (high l a) ≤ V) (hj : 0 < j) :
    MixTest.size c L H J j ≤ amount C d P.k L H J j := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) ((Finset.card_le_card c.subT).trans hs)
  unfold MixTest.size amount
  refine Nat.mul_le_mul (MasterDraw.char_bound d) ?_
  split
  · exact min_le_min (Nat.mul_le_mul_left _ ht)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht)
        (bound (fun p hp => l.prime p (high_subset l a hp)) c.subT hv C.pos hj (C.h j hj)))
  · exact Nat.mul_le_mul_left _ ht

variable {T : Finset ℕ} {R : ℕ → ℕ}
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J : ℕ}

set_option maxHeartbeats 480000 in
noncomputable def price (U : Input P r T m J) (L H : ℕ) :=
  ∑ j ∈ Finset.Ioc m J, (amount C d P.k L H J j : ℝ) * Real.sqrt (U.D.card + U.t j)

set_option maxHeartbeats 480000 in
theorem loss_le [NeZero d] (U : Input P r T m J) (c : Cut P a) (L H : ℕ)
    (hs : (high l a).card ≤ P.k) (hv : PairTorsion.pairs (high l a) ≤ V) :
    loss U L H c ≤ price C U L H := by
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (size_le C c L H J hs hv ?_)) (Real.sqrt_nonneg _)
  exact (Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1

end FiveCycle.HitTorsion
end

/- Upstream section PairMoment. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterAverage FiveCycle.MasterBernoulli FiveCycle.JointBernoulli

namespace FiveCycle.PairMoment

noncomputable def cost (S : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ r ∈ S, ∑ s ∈ S.erase r,
    p r * p s * Real.log (Nat.gcd (r - 1) (s - 1) : ℕ)

private theorem pairs_pos (a : Finset ℕ) (ha : ∀ r ∈ a, 1 < r) :
    0 < PairTorsion.pairs a :=
  Finset.prod_pos fun r hr => Finset.prod_pos fun s _ =>
    Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))

private theorem log_pairs_eq (a : Finset ℕ) (ha : ∀ r ∈ a, 1 < r) :
    Real.log (PairTorsion.pairs a) =
      ∑ r ∈ a, ∑ s ∈ a.erase r, Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) := by
  unfold PairTorsion.pairs
  simp only [Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro r hr
    exact Real.log_prod fun s _ => by
      exact_mod_cast (Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))).ne'
  · intro r hr
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact_mod_cast (Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))).ne'

private theorem log_pairs_eq_indicators (S a : Finset ℕ) (ha : a ⊆ S)
    (hS : ∀ r ∈ S, 1 < r) :
    Real.log (PairTorsion.pairs a) = ∑ r ∈ S, ∑ s ∈ S.erase r,
      if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0 := by
  have hFilter : S.filter (fun r => r ∈ a) = a := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨ha hr, hr⟩⟩
  have hErase (r : ℕ) : (S.erase r).filter (fun s => s ∈ a) = a.erase r := by
    rw [Finset.filter_erase, hFilter]
  have hIndicator (r : ℕ) :
      (∑ s ∈ S.erase r, if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) =
        if r ∈ a then ∑ s ∈ a.erase r, Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0 := by
    by_cases hr : r ∈ a
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hr, true_and,
        if_true, ← Finset.sum_filter, hErase]
    · simp [Finset.insert_subset_iff, hr]
  simp_rw [hIndicator]
  rw [← Finset.sum_filter, hFilter, log_pairs_eq a (fun r hr => hS r (ha hr))]

theorem expected (S : Finset ℕ) (p : ℕ → ℝ) (hS : ∀ r ∈ S, 1 < r) :
    expectation S p (fun a => Real.log (PairTorsion.pairs a)) = cost S p := by
  unfold expectation cost
  calc
    _ = ∑ a ∈ S.powerset, bernoulliWeight S p a * (∑ r ∈ S, ∑ s ∈ S.erase r,
        if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) := by
      exact Finset.sum_congr rfl fun a ha => by
        simp only [log_pairs_eq_indicators S a (Finset.mem_powerset.mp ha) hS]
    _ = ∑ r ∈ S, ∑ s ∈ S.erase r, ∑ a ∈ S.powerset, bernoulliWeight S p a *
        (if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := S.powerset) (t := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      have hSub : {r, s} ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hs)⟩
      have hWeight := MasterThinning.sum_containing_eq_prod S {r, s} p hSub
      rw [Finset.prod_insert (Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hs).symm),
        Finset.prod_singleton] at hWeight
      simpa only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero] using
        congrArg (fun w : ℝ => w * Real.log (Nat.gcd (r - 1) (s - 1) : ℕ)) hWeight

theorem restrict (S : Finset ℕ) (p : ℕ → ℝ) (base : Finset ℕ → Prop)
    (hS : ∀ r ∈ S, 1 < r) (hp : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1) (V : ℕ) (hV : 1 < V) :
    chance S p base - cost S p / Real.log V ≤
      chance S p (fun a => base a ∧ PairTorsion.pairs a ≤ V) := by
  have hV' : (1 : ℝ) < V := by exact_mod_cast hV
  have hPos (a : Finset ℕ) (ha : a ∈ S.powerset) : 0 < PairTorsion.pairs a :=
    pairs_pos a (fun r hr => hS r (Finset.mem_powerset.mp ha hr))
  rw [← expected S p hS]
  refine HitRisk.restrict hp base _ _ ?_ (Real.log_pos hV') ?_
  · intro a ha
    exact Real.log_nonneg (by exact_mod_cast hPos a ha)
  · intro a ha h
    have hPa : (0 : ℝ) < PairTorsion.pairs a := by exact_mod_cast hPos a ha
    have hh := (Real.log_le_log_iff hPa (zero_lt_one.trans hV')).mp h.le
    exact_mod_cast hh

end FiveCycle.PairMoment
end

/- Upstream section HitJoint. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.HitDesign FiveCycle.HitPaid FiveCycle.HitUniform FiveCycle.HitCoins
open FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.TestSpectrum FiveCycle.MixSuccess FiveCycle.CutSample
open FiveCycle.HitTorsion FiveCycle.MasterAverage FiveCycle.HitPool FiveCycle.HitCharge

namespace FiveCycle.HitJoint

variable {ι κ : Type*} [Fintype ι] {d : ℕ} {G : Pool ι d}
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {D : Paid G} {T : Finset ℕ} {m J L H k t V : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 550000 in
structure Rates (G : Pool ι d) (u : ℝ) (V : ℕ) where
  α : ℝ
  η : ℝ
  t : ℝ
  ha : 0 < α
  hη : 0 ≤ η
  hη' : η ≤ 1
  hp : ∀ r ∈ G.S, α * links G.I G.w r ≤ G.p r
  hl : ∀ i ∈ G.I, ∀ r ∈ G.w i, 1 / G.p r ≤ η * r
  he : 0 ≤ u
  ht : 0 < t
  hs : t ≤ u^2
  hd : t ≤ u * (G.degree + 1 : ℝ)
  hV : 1 < V
  pair : PairMoment.cost G.S G.p / Real.log V ≤ 1/100
  count : (∑ i ∈ G.S, G.p i) / (G.K + 1 : ℝ) ≤ 1/4
  risk : 2 * budget G.I G.w G.D G.ρ α η / t ≤ 1/5

set_option maxHeartbeats 550000 in
def base (G : Pool ι d) (u : ℝ) (V : ℕ) (E : Finset ℕ → Prop) :=
  HitBase.event (population G) G.I u (fun S => E S ∧ PairTorsion.pairs S ≤ V)

set_option maxHeartbeats 550000 in
theorem mass (b : Rates G u V) (E : Finset ℕ → Prop)
    (h : 99/100 ≤ chance G.S G.p E) :
    53/100 ≤ chance (bits G.S G.I) (population G).p (base G u V E) := by
  have hh := PairMoment.restrict G.S G.p E (fun r hr => (G.highPrime r hr).one_lt)
    G.prob V b.hV
  refine le_trans ?_ (HitDesign.lower G (fun S => E S ∧ PairTorsion.pairs S ≤ V)
    b.ha b.hη b.hη' b.hp b.hl b.he b.ht b.hs b.hd)
  linarith only [hh,h,b.pair,b.count,b.risk]

variable [NeZero d] (s : Scale D r T m J L H k t e quota u)

set_option maxHeartbeats 550000 in
def ready (S : Finset ℕ) : Prop :=
  S.card ≤ G.K → ∀ Q ⊆ S, ∀ hQ : Primes Q, Prepared s Q hQ

set_option maxHeartbeats 550000 in
theorem supply (C : Control V) (U : Input (population G) r T m J)
    {k' : ℕ} (hroom : Room D u s.ζ k') (hl : price C U L H ≤ s.z)
    {a : Finset (ℕ ⊕ ι)} (h : base G u V (ready s) a)
    (X : Finset ℕ) (hx : (X ∩ high (setup G.highPrime G.I) a).card ≤ k') :
    ∃ c : Cut (population G) a,
      Nonempty (Old U (D.F.image G.b) X c L H k t e quota) := by
  obtain ⟨c,hr⟩ := retain D h hx s.hz hroom
  exact ⟨c,HitUniform.old s U c hr (h.1.1.1 h.1.2 c.T c.subT c.hT)
    ((loss_le C U c L H h.1.2 h.1.1.2).trans hl)⟩

omit [∀ b, NeZero (R b)] [NeZero d] in
set_option maxHeartbeats 550000 in
theorem ready_of (S : Finset ℕ) (ha : ∀ i ∈ S, 2 ^ (i-1).factorization 2 ∣ s.A)
    (hl : S.card ≤ G.K → ∀ Q ⊆ S, ∀ hQ : Primes Q,
      HitSieve.Lists (full G) T G.v R D.target s.E s.A L (s.n+s.z) Q hQ) :
    ready s S := by
  intro hc Q hq hQ
  exact ⟨HitExponent.label Q hQ s.A s.bounds.hA (fun i hi => ha i (hq hi)), hl hc Q hq hQ⟩

end FiveCycle.HitJoint
end

/- Upstream section HitPlan. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.HitDesign FiveCycle.HitPaid FiveCycle.HitUniform FiveCycle.HitCoins
open FiveCycle.WordRange FiveCycle.WordLabels FiveCycle.TestSpectrum FiveCycle.MixSuccess FiveCycle.CutSample
open FiveCycle.HitTorsion FiveCycle.MasterAverage FiveCycle.HitJoint FiveCycle.CutExperiment

namespace FiveCycle.HitPlan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ} [NeZero d] {G : Pool ι d}
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {D : Paid G} {T : Finset ℕ} {m J L H k t V : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 650000 in
structure Master (D : Paid G) (R : ℕ → ℕ) (T : Finset ℕ) (k t : ℕ) (e quota : ℝ) where
  rate : ℝ
  pos : 0 < rate
  le : rate ≤ 1
  thin : ∀ i ∈ G.S, G.p i ≤ rate
  a : ℕ
  ha : 1 ≤ a
  hp : ∀ i ∈ G.S, G.p i / rate * (i : ℝ) ≤ a
  hw : 2 ≤ G.z
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : G.X ^ j ≤ G.z ^ u
  diag : G.X ^ K * j ^ j ≤ D.F.card ^ j
  B : ℕ
  h : ℕ
  s : ℕ
  Y : ℕ
  hR : ∀ b, R b ≤ Y
  gap : 12 * ((d * 1 * Y ^ s) * (2 ^ (2 * j) * (1 + 2 ^ u * a ^ K))) < t ^ (h*s)
  g : ℕ
  N : ℕ
  del : ℕ
  hq : 0 ≤ quota
  hB : 0 < B
  hD : G.K ≤ B
  hbin : (∑ i ∈ Finset.range (G.K + 1), B.choose i) < g
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ D.F.card
  lower : (T.card : ℝ) * rate ^ k * ((N - 1 : ℕ) : ℝ) <
    (1/10 - ((h*s : ℕ) : ℝ) * rate / ((del + 1 : ℕ) : ℝ)) * quota
  need : B ^ h * g ≤ (B - G.K) ^ h * N
  count : (∑ i ∈ G.S, G.p i / rate) / ((K : ℝ)+1) ≤ 1/4

variable (s : Scale D r T m J L H k t e quota u) (b : Rates G u V)
    (C : Control V) (U : Input (population G) r T m J)
    (A : κ → Band (population G)) (M : Master D R T k t e quota)

set_option maxHeartbeats 650000 in
structure Tests (s : Scale D r T m J L H k t e quota u) (C : Control V)
    (U : Input (population G) r T m J) (A : κ → Band (population G))
    (M : Master D R T k t e quota) : Prop where
  cover : WordGap.covers A L H
  pureRoom : ∀ i, room C (A i)
  mixedLoss : price C U L H ≤ s.z
  cutRoom : Room D u s.ζ M.del
  pureFee : (∑ i, Real.sqrt (cost (A i))) ≤ 1/100
  mixedFee : (∑ j ∈ Finset.Ioc m J, fee U j) ≤ 1/100
  sieve : 99/100 ≤ chance G.S G.p (ready s)

include b in
set_option maxHeartbeats 650000 in
theorem plan (h : Tests s C U A M) : Nonempty (Plan U A L H) := by
  have hf : Fintype.card ↥(D.F.image G.b) = D.F.card := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ G.inj]
  refine ⟨{
    F := D.F.image G.b
    nonempty := D.nonempty.image _
    primes := ?_
    disj := ?_
    size := ?_
    p := fun i => G.p i / M.rate
    q := fun _ => M.rate
    factor := fun i => (div_mul_cancel₀ (G.p i) M.pos.ne').symm
    rate := M.rate
    hrate := M.pos.le
    hrate1 := M.le
    bounds := fun i hi => ⟨div_nonneg (G.prob i hi).1 M.pos.le,
      (div_le_one M.pos).mpr (M.thin i hi)⟩
    thin := fun _ _ => ⟨M.pos.le,le_rfl⟩
    θ := 1/10
    hθ := by norm_num
    a := M.a
    ha := M.ha
    hp := M.hp
    hw := M.hw
    K := M.K
    j := M.j
    u := M.u
    hpow := M.hpow
    diag := by rw [hf]; exact M.diag
    Z := 12
    hZ := by decide
    t := t
    B := M.B
    h := M.h
    s := M.s
    Y := M.Y
    hR := M.hR
    gap := M.gap
    g := M.g
    N := M.N
    k := M.del
    step := k
    e := e
    quota := quota
    hq := M.hq
    hB := M.hB
    hD := M.hD
    hbin := M.hbin
    hsmall := by rw [hf]; exact M.hsmall
    lower := M.lower
    need := M.need
    base := base G u V (ready s)
    cover := h.cover
    fits := fun _ _ hb i => fits_of C (A i) hb.1.2 hb.1.1.2 (h.pureRoom i)
    mass := ?_
    supply := fun _ _ ha X _ hx => HitJoint.supply s C U h.cutRoom h.mixedLoss ha X hx }⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.prime i
  · apply Finset.disjoint_left.mpr
    intro j hj hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.disj _ hr i rfl
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.hx i
  · change 1/10 + (∑ i ∈ G.S, G.p i / M.rate) / ((M.K : ℝ)+1) + 1 / (↑(12:ℕ) : ℝ) ≤
      chance (bits G.S G.I) (population G).p (base G u V (ready s)) -
        (∑ i, Real.sqrt (cost (A i))) - (∑ j ∈ Finset.Ioc m J, fee U j)
    linarith only [HitJoint.mass b _ h.sieve,M.count,h.pureFee,h.mixedFee]

end FiveCycle.HitPlan
end

/- Upstream section SieveSample. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.HitDesign FiveCycle.HitPaid FiveCycle.HitJoint FiveCycle.HitUniform
open FiveCycle.SieveLists FiveCycle.SieveRough FiveCycle.MasterAverage FiveCycle.MasterBernoulli

namespace FiveCycle.SieveSample

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] {G : Pool ι d}
    {D : Paid G} {T : Finset ℕ} {m J L H k t z Y : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 620000 in
def event (G : Pool ι d) (T : Finset ℕ) (z E A L total Y : ℕ) (S : Finset ℕ) :=
  S.card ≤ G.K → ∀ Q ⊆ S, Lower T d (modulus Q) z E A L total Y

variable (s : Scale D (rep T z) T m J L H k t e quota u)

set_option maxHeartbeats 620000 in
theorem chance_ready (hd : ∀ p ∈ G.S, ¬ p ∣ d)
    (ht : ∀ p ∈ G.S, 2 ^ (p-1).factorization 2 ∣ s.E) (hA : 60 ∣ s.A)
    (hz : 2 ≤ z) (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ G.X < a) :
    chance G.S G.p (event G T z s.E s.A L (s.n+s.z) Y) ≤ chance G.S G.p (ready s) := by
  have hall (a) (ha : a ∈ T) : 13 < a ∧ a ≤ Y ∧ a ∉ full G := by
    refine ⟨(hT a ha).1,(hT a ha).2.1,?_⟩
    intro hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact (not_lt.mpr (G.hx i)) (hT _ ha).2.2
  unfold chance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S h
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp h
    have hh := Finset.mem_powerset.mp hs
    refine Finset.mem_filter.mpr ⟨hs,ready_of s S
      (fun p hp => (ht p (hh hp)).trans s.hA) ?_⟩
    intro hn Q hq hQ
    have hc : d.Coprime (modulus Q) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      exact ((hQ p hp).coprime_iff_not_dvd.mpr (hd p (hh (hq hp)))).symm
    have ho (p) (hp : Nat.Prime p) (h : p ∣ modulus Q) : 2 < p := by
      by_contra! hle
      have hh' : p = 2 := le_antisymm hle hp.two_le
      subst p
      have hbad := Nat.dvd_gcd ((by decide : 2 ∣ SievePaid.small).trans D.hd) h
      rw [hc.gcd_eq_one] at hbad
      exact Nat.prime_two.not_dvd_one hbad
    exact lists hQ D.hd hc ho D.ht D.ht2 s.bounds.hE s.hA hA
      (fun p hp => ht p (hh (hq hp))) hall hz (fun _ ha => SieveRough.eq ha)
      (he hn Q hq) G.v
  · intro S hs _
    exact positive G.prob S (Finset.mem_filter.mp hs).1

end FiveCycle.SieveSample
end

/- Upstream section SieveSubtract. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveCoset FiveCycle.SieveClass FiveCycle.SieveLists
open FiveCycle.ShortPair FiveCycle.ShortRange FiveCycle.ShortCount FiveCycle.ShortSieve

namespace FiveCycle.SieveSubtract

set_option maxHeartbeats 600000 in
def hits (a : ℕ) := (a^2-1).primeFactors

variable {T S Q : Finset ℕ} {d z b A M : ℕ}
    {H : Subgroup (ZMod (modulus Q))ˣ} {x : (ZMod (modulus Q))ˣ}
    {w : ℕ → ℝ} {K : ℝ}

set_option maxHeartbeats 600000 in
structure Screen (T S Q : Finset ℕ) (b d z A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ)
    (x : (ZMod (modulus Q))ˣ) (w : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  prime : Primes Q
  bounds : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ K
  support : ∀ a ∈ T, 0 < w a → a.Prime ∧ a ≡ b [MOD d^2] ∧ meets a H x A ∧
    ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → ¬ p ∣ modulus Q → p ∣ a^2-1 → p ∈ S

set_option maxHeartbeats 600000 in
noncomputable def lifts (T Q : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ Q, ∑ a ∈ T, if p^2 ∣ a+1 then w a else 0

set_option maxHeartbeats 600000 in
theorem point (h : Screen T S Q b d z A H x w K) {a : ℕ} (ha : a ∈ T) :
    (if Disjoint S (hits a) then w a else 0) ≤
      (if Allowed a b d z A H x then K else 0) +
        ∑ p ∈ Q, if p^2 ∣ a+1 then w a else 0 := by
  have hw := h.bounds a ha
  have hu (p : ℕ) (_ : p ∈ Q) : 0 ≤ if p^2 ∣ a+1 then w a else 0 := by
    split <;> simp [hw.1]
  have hv := Finset.sum_nonneg hu
  have hk : 0 ≤ if Allowed a b d z A H x then K else 0 := by split <;> simp [h.pos]
  split
  · next hs =>
    rcases hw.1.eq_or_lt with he | hp
    · exact he.symm.trans_le (add_nonneg hk hv)
    obtain ⟨hprime,hpaid,hhigh,hmem⟩ := h.support a ha hp
    by_cases hl : ∀ p : ℕ, p.Prime → p ∣ modulus Q → ¬p^2 ∣ a+1
    · have he : Allowed a b d z A H x := by
        refine ⟨hprime,hpaid,hhigh,hl,?_⟩
        intro p hpr hle hd hpn
        by_contra hn
        have hpos := Nat.sub_pos_of_lt (one_lt_pow₀ hprime.one_lt (by decide : 2 ≠ 0))
        exact Finset.disjoint_left.mp hs (hmem p hpr hle hd hn hpn)
          (Nat.mem_primeFactors.mpr ⟨hpr,hpn,hpos.ne'⟩)
      rw [if_pos he]
      exact hw.2.trans (le_add_of_nonneg_right hv)
    · push Not at hl
      obtain ⟨p,hp',hd,hbad⟩ := hl
      have hh : p ∈ Q := by
        have hn := (MasterLaw.squarefree h.prime).ne_zero
        have hh := Nat.mem_primeFactors.mpr ⟨hp',hd,hn⟩
        rwa [show (modulus Q).primeFactors = Q from Nat.primeFactors_prod h.prime] at hh
      refine le_add_of_nonneg_of_le hk ?_
      simpa only [if_pos hbad] using Finset.single_le_sum hu hh
  · exact add_nonneg hk hv

set_option maxHeartbeats 600000 in
theorem subtract (h : Screen T S Q b d z A H x w K) :
    count T w hits S - lifts T Q w ≤ K * (tags T b d z A H x).card := by
  rw [sub_le_iff_le_add,count,lifts,Finset.sum_comm,tags]
  have he : K * ((T.filter fun a => Allowed a b d z A H x).card : ℝ) =
      ∑ a ∈ T, if Allowed a b d z A H x then K else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ ha => point h ha

set_option maxHeartbeats 600000 in
theorem lower_count (h : Screen T S Q b d z A H x w K)
    (a : Pack S M z) (ha : Valid a) {e m : ℝ} {g : ℕ → ℝ}
    (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hm : 0 ≤ m) :
    m * ((1-e) * model S g) - err (lower a) (price T w hits) g m - lifts T Q w ≤
      K * (tags T b d z A H x).card :=
  le_trans (sub_le_sub (estimate a ha hu he hg hm T w
    (fun i hi => (h.bounds i hi).1) hits).1 le_rfl) (subtract h)

end FiveCycle.SieveSubtract
end

/- Upstream section SieveScreen. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveCoset FiveCycle.SieveClass FiveCycle.SieveLists
open FiveCycle.ShortPair FiveCycle.ShortRange FiveCycle.ShortCount FiveCycle.ShortSieve FiveCycle.SieveSubtract

namespace FiveCycle.SieveScreen

variable {T Q : Finset ℕ} {d z b A P r : ℕ}
    {H : Subgroup (ZMod (modulus Q))ˣ} {x : (ZMod (modulus Q))ˣ}
    {w : ℕ → ℝ} {K : ℝ}

set_option maxHeartbeats 560000 in
def primes (d P z : ℕ) (Q : Finset ℕ) :=
  (Finset.range (z+1)).filter fun p => p.Prime ∧ ¬p ∣ d ∧ ¬p ∣ modulus Q ∧ p ≠ P

set_option maxHeartbeats 560000 in
noncomputable def density (p : ℕ) : ℝ := 2 / ((p:ℝ)-1)

set_option maxHeartbeats 560000 in
theorem local_bounds (hd : 12 ∣ d) {p : ℕ} (h : p ∈ primes d P z Q) :
    0 ≤ density p ∧ density p ≤ 1/2 ∧ density p ≤ 3/p := by
  obtain ⟨_,hp,hnd,_⟩ := Finset.mem_filter.mp h
  have hh : 5 ≤ p := by
    by_contra! hlt
    have hu : p ∣ 12 := by
      have := hp.two_le
      interval_cases p <;> decide
    exact hnd (hu.trans hd)
  have he : (5:ℝ) ≤ p := by exact_mod_cast hh
  have hpos : (0:ℝ) < p - 1 := by linarith
  unfold density
  refine ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith),
    (div_le_div_iff₀ hpos (by linarith)).mpr (by linarith)⟩

set_option maxHeartbeats 560000 in
noncomputable def weight (w : ℕ → ℝ) (b d A : ℕ)
    (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ) (a : ℕ) :=
  if a ≡ b [MOD d^2] ∧ meets a H x A then w a else 0

set_option maxHeartbeats 560000 in
structure Raw (T : Finset ℕ) (P : ℕ) (w : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  bounds : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ K
  support : ∀ a ∈ T, 0 < w a → a.Prime ∧ (P.Prime → ¬P ∣ a^2-1)

set_option maxHeartbeats 560000 in
theorem screen (hw : Raw T P w K) (hQ : Primes Q)
    (b d z A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ) :
    Screen T (primes d P z Q) Q b d z A H x (weight w b d A H x) K := by
  refine ⟨hw.pos.le,hQ,?_,?_⟩
  · intro a ha
    unfold weight
    split
    · exact hw.bounds a ha
    · exact ⟨le_rfl,hw.pos.le⟩
  · intro a ha hp
    unfold weight at hp
    split at hp
    · next hu =>
      obtain ⟨hpr,havoid⟩ := hw.support a ha hp
      refine ⟨hpr,hu.1,hu.2,?_⟩
      intro p pp hle hd hq hdiv
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),pp,hd,hq,
        fun h => havoid (h ▸ pp) (h ▸ hdiv)⟩
    · exact False.elim (lt_irrefl _ hp)

set_option maxHeartbeats 560000 in
theorem weights (hd : 12 ∣ d) (P z : ℕ) (Q : Finset ℕ) (hz : 1 ≤ z) (hr : Even r) :
    ∃ a : Pack (primes d P z Q) (z^(2*r+4)) z, Valid a ∧ Error a density (ShortTail.fee r) := by
  exact uniform z hz _ (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun p hp => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)) r hr
    density (fun _ h => local_bounds hd h)

end FiveCycle.SieveScreen
end
