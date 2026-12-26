import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band06
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.IntegralDomain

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


/- Upstream section ArcTuple. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcTuple

variable {ι : Type*} [Fintype ι]

theorem count_le (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ}
    (hq : 0 < q) (h : ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    {s : ℕ} (T : Finset (Fin (s + 1) → ι))
    (ht : ∀ u ∈ T, ∃ w : ℂ, ∀ k, (q : ℝ) * ‖z (u k) - w‖ ≤ 1 / 20) :
    (T.card : ℝ) * (q : ℝ) ^ s ≤
      (Fintype.card ι : ℝ) * (4 * (Fintype.card ι : ℝ)) ^ s := by
  let U (i : ι) := Finset.univ.filter fun d => (q : ℝ) * ‖z d - z i‖ ≤ 1 / 10
  have bound (i : ι) := ArcMass.card_le z hz hq h (z i) (hz i) (U i)
    (fun _ hd => (Finset.mem_filter.mp hd).2)
  let V (i : ι) := T.filter fun u => u 0 = i
  have sz (i : ι) : (V i).card ≤ (U i).card ^ s := by
    let tail (u : Fin (s + 1) → ι) (k : Fin s) := u k.succ
    have mem (u) (hu : u ∈ V i) :
        tail u ∈ Fintype.piFinset (fun _ : Fin s => U i) := by
      obtain ⟨hu', h0⟩ := Finset.mem_filter.mp hu
      obtain ⟨w, hw⟩ := ht u hu'
      apply Fintype.mem_piFinset.mpr
      intro k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← h0]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
        (z (tail u k)) w (z (u 0))) (Nat.cast_nonneg q)).trans ?_
      rw [mul_add, norm_sub_rev w]
      exact (add_le_add (hw k.succ) (hw 0)).trans (by norm_num)
    have inj : Set.InjOn tail ↑(V i) := by
      intro u hu v hv he
      funext k
      refine Fin.cases ?_ (fun d => congrFun he d) k
      exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    simpa using Finset.card_le_card_of_injOn tail mem inj
  have maps (u) (_ : u ∈ T) := Finset.mem_univ (u 0)
  have hc : T.card = ∑ i, (V i).card := by
    simpa [V] using (Finset.sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))).symm
  rw [hc, Nat.cast_sum, Finset.sum_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ((U i).card : ℝ) ^ s * (q : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast sz i) (by positivity)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (bound i) _

end FiveCycle.ArcTuple
end

/- Upstream section TestPacking. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TestPacking

variable {ι β : Type*}

def separated (labels : ι → Finset β) {s : ℕ} (u : Fin s → ι) : Prop :=
  ∀ j k, j ≠ k → u j ≠ u k ∧ Disjoint (labels (u j)) (labels (u k))

noncomputable def tuples [Fintype ι] (A : Finset ι) (labels : ι → Finset β)
    (s : ℕ) : Finset (Fin s → ι) :=
  Finset.univ.filter (fun u => (∀ k, u k ∈ A) ∧ separated labels u)

noncomputable def conflict (A : Finset ι) (labels : ι → Finset β)
    (i : ι) : Finset ι :=
  A.filter fun d => d = i ∨ ¬ Disjoint (labels d) (labels i)

theorem conflict_card_le (A : Finset ι) (labels : ι → Finset β)
    {D L : ℕ} (hD : ∀ i ∈ A, (labels i).card ≤ D)
    (hL : ∀ r, (A.filter fun i => r ∈ labels i).card ≤ L) (i : ι) (hi : i ∈ A) :
    (conflict A labels i).card ≤ 1 + D * L := by
  let V (r : β) := A.filter fun d => r ∈ labels d
  have sub : conflict A labels i ⊆ {i} ∪ (labels i).biUnion V := by
    intro d hd
    obtain ⟨hd', h⟩ := Finset.mem_filter.mp hd
    rcases h with he | hb
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr he))
    obtain ⟨r, hr, hr'⟩ := Finset.not_disjoint_iff.mp hb
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨r, hr', Finset.mem_filter.mpr ⟨hd', hr⟩⟩))
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_singleton]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ r ∈ labels i, (V r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ labels i, L := Finset.sum_le_sum (fun r _ => hL r)
    _ = (labels i).card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hD i hi)

variable [Fintype ι]

theorem many (A : Finset ι) (labels : ι → Finset β)
    {D L : ℕ} (hD : ∀ i ∈ A, (labels i).card ≤ D)
    (hL : ∀ r, (A.filter fun i => r ∈ labels i).card ≤ L)
    {s : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hsize : R + (s : ℝ) * (1 + D * (L : ℝ)) ≤ A.card) :
    R ^ s ≤ ((tuples A labels s).card : ℝ) := by
  induction s with
  | zero =>
    have e : tuples A labels 0 = Finset.univ := by
      ext u
      simp [tuples, separated]
    simp [e]
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hsize
    have hs : R + (s : ℝ) * (1 + D * (L : ℝ)) ≤ A.card := by
      linarith only [hsize, show (0 : ℝ) ≤ 1 + D * (L : ℝ) by positivity]
    let T := tuples A labels s
    let B (u : Fin s → ι) := Finset.univ.biUnion (fun j => conflict A labels (u j))
    let V (u : Fin s → ι) := A \ B u
    have hV (u) (hu : u ∈ T) : R ≤ ((V u).card : ℝ) := by
      have hb : (B u).card ≤ s * (1 + D * L) := by
        refine Finset.card_biUnion_le.trans ?_
        have hmem := (Finset.mem_filter.mp hu).2.1
        simpa using Finset.sum_le_sum (s := Finset.univ)
          (fun j _ => conflict_card_le A labels hD hL (u j) (hmem j))
      have hc : A.card ≤ (V u).card + s * (1 + D * L) := by
        have h := Finset.card_union_le (V u) (B u)
        have hsub : A ⊆ V u ∪ B u := by
          intro d hd
          by_cases hB : d ∈ B u <;> simp [V, hB, hd]
        exact (Finset.card_le_card hsub).trans (h.trans (Nat.add_le_add_left hb _))
      have hc' : (A.card : ℝ) ≤ (V u).card + s * (1 + D * (L : ℝ)) := by
        exact_mod_cast hc
      linarith only [hs,hc']
    let extend (a : (u : Fin s → ι) × ι) : Fin (s + 1) → ι := Fin.cons a.2 a.1
    have mem (a) (ha : a ∈ T.sigma V) : extend a ∈ tuples A labels (s+1) := by
      obtain ⟨hu, hv⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hm, he⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hv', hn⟩ := Finset.mem_sdiff.mp hv
      have hh (j : Fin s) : a.2 ≠ a.1 j ∧ Disjoint (labels a.2) (labels (a.1 j)) := by
        have hnot : a.2 ∉ conflict A labels (a.1 j) := fun h =>
          hn (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
        simpa [conflict, hv'] using hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa [extend] using hv'
        | succ k => simpa [extend] using hm k
      · intro j k
        cases j using Fin.cases <;> cases k using Fin.cases
        · simp
        · rename_i k
          exact fun _ => by simpa [extend] using hh k
        · rename_i j
          exact fun _ => by simpa [extend] using And.intro (hh j).1.symm (hh j).2.symm
        · rename_i j k
          intro hne
          simpa [extend] using he j k (fun h => hne (congrArg Fin.succ h))
    have inj : Function.Injective extend := by
      rintro ⟨u,i⟩ ⟨v,d⟩ h
      have hi : i = d := by simpa [extend] using congrFun h 0
      have huv : u = v := by
        funext k
        simpa [extend] using congrFun h k.succ
      subst v d
      rfl
    calc
      _ = R ^ s * R := pow_succ _ _
      _ ≤ (T.card : ℝ) * R := mul_le_mul_of_nonneg_right (ih hs) hR
      _ ≤ ∑ u ∈ T, ((V u).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hV
      _ = ((T.sigma V).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
      _ ≤ _ := by exact_mod_cast Finset.card_le_card_of_injOn extend mem inj.injOn

end FiveCycle.TestPacking
end

/- Upstream section ForcedBernoulli. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ForcedBernoulli

open JointBernoulli MasterBernoulli

variable {α : Type*}

private theorem expectation_congr {M : Finset α} (p : α → ℝ)
    {f g : Finset α → ℝ} (h : ∀ A ⊆ M, f A = g A) :
    expectation M p f = expectation M p g := by
  unfold expectation
  exact Finset.sum_congr rfl fun A hA =>
    congrArg (bernoulliWeight M p A * ·) (h A (Finset.mem_powerset.mp hA))

theorem expectation_indicator (M U : Finset α) (hUM : U ⊆ M)
    (p : α → ℝ) (f : Finset α → ℝ) :
    expectation M p (fun A => if U ⊆ A then f A else 0) =
      (∏ i ∈ U, p i) * expectation M p (fun A => f (A ∪ U)) := by
  induction M using Finset.induction_on generalizing U f with
  | empty =>
    have hU : U = ∅ := Finset.subset_empty.mp hUM
    simp [hU, expectation, bernoulliWeight]
  | @insert x S hx ih =>
    rw [expectation_insert hx, expectation_insert hx]
    have hErase : U.erase x ⊆ S := Finset.subset_insert_iff.mp hUM
    have hInsert : expectation S p (fun A => if U ⊆ insert x A then f (insert x A) else 0) =
        (∏ i ∈ U.erase x, p i) *
          expectation S p (fun A => f (insert x (A ∪ U.erase x))) := by
      simp_rw [Finset.subset_insert_iff]
      exact ih (U.erase x) hErase (fun A => f (insert x A))
    by_cases hxU : x ∈ U
    · have hZero : expectation S p (fun A => if U ⊆ A then f A else 0) = 0 := by
        calc
          _ = expectation S p (fun _ => 0) :=
            expectation_congr p fun A hAS =>
              if_neg (fun hUA => hx (hAS (hUA hxU)))
          _ = _ := by simp [expectation]
      have hWeights : (∏ i ∈ U, p i) = p x * ∏ i ∈ U.erase x, p i := by
        nth_rw 1 [← Finset.insert_erase hxU]
        rw [Finset.prod_insert (Finset.notMem_erase _ _)]
      have hUnionErase (A : Finset α) : insert x (A ∪ U.erase x) = A ∪ U := by
        rw [← Finset.union_insert, Finset.insert_erase hxU]
      have hUnionInsert (A : Finset α) : insert x A ∪ U = A ∪ U := by
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union.mpr (.inr hxU))]
      rw [hZero, hInsert, hWeights]
      simp_rw [hUnionErase, hUnionInsert]
      ring
    · have hUS := (Finset.subset_insert_iff_of_notMem hxU).mp hUM
      rw [Finset.erase_eq_of_notMem hxU] at hInsert
      rw [ih U hUS f, hInsert]
      simp_rw [Finset.insert_union]
      ring

theorem sum_forced (M U : Finset α) (hUM : U ⊆ M)
    (p : α → ℝ) (f : Finset α → ℝ) :
    (∑ A ∈ M.powerset.filter (fun A => U ⊆ A), bernoulliWeight M p A * f A) =
      (∏ i ∈ U, p i) * expectation M p (fun A => f (A ∪ U)) := by
  calc
    _ = expectation M p (fun A => if U ⊆ A then f A else 0) := by
      unfold expectation
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : U ⊆ A <;> simp [h]
    _ = _ := expectation_indicator M U hUM p f

end FiveCycle.ForcedBernoulli
end

/- Upstream section TestForcing. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli FiveCycle.MasterBernoulli FiveCycle.TestPacking

namespace FiveCycle.TestForcing

variable {ι β : Type*}

noncomputable def required (labels : ι → Finset β) {s : ℕ} (u : Fin s → ι) :=
  Finset.univ.biUnion (fun j => labels (u j))

theorem force_tuple (M : Finset β) (p : β → ℝ)
    (labels : ι → Finset β) {s : ℕ} (u : Fin s → ι)
    (hsep : separated labels u) (hsub : ∀ j, labels (u j) ⊆ M)
    {ρ : ℝ} (hmarg : ∀ j, (∏ r ∈ labels (u j), p r) = ρ) (f : Finset β → ℝ) :
    (∑ A ∈ M.powerset.filter (fun A => required labels u ⊆ A), bernoulliWeight M p A * f A) =
      ρ ^ s * expectation M p (fun A => f (A ∪ required labels u)) := by
  have sub : required labels u ⊆ M := by
    intro r hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
    exact hsub j hj
  rw [ForcedBernoulli.sum_forced M _ sub]
  congr 1
  unfold required
  rw [Finset.prod_biUnion (fun i _ j _ h => (hsep i j h).2)]
  simp_rw [hmarg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable [Fintype ι]

theorem incidence (M : Finset β) (p : β → ℝ)
    (labels : ι → Finset β) {s : ℕ} (T : Finset (Fin s → ι))
    (E : Finset (Finset β)) (hE : E ⊆ M.powerset) (A : Finset β → Finset ι)
    (hT : ∀ a ∈ E, tuples (A a) labels s ⊆ T)
    (hind : ∀ a ∈ E, ∀ i ∈ A a, labels i ⊆ a)
    (hsep : ∀ u ∈ T, separated labels u) (hsub : ∀ u ∈ T, ∀ j, labels (u j) ⊆ M)
    {ρ : ℝ} (hmarg : ∀ u ∈ T, ∀ j, (∏ r ∈ labels (u j), p r) = ρ) :
    (∑ a ∈ E, bernoulliWeight M p a * ((tuples (A a) labels s).card : ℝ)) =
      ρ ^ s * ∑ u ∈ T, expectation M p (fun a =>
        if a ∪ required labels u ∈ E ∧ u ∈ tuples (A (a ∪ required labels u)) labels s
        then 1 else 0) := by
  let I (a : Finset β) (u : Fin s → ι) : ℝ :=
    if a ∈ E ∧ u ∈ tuples (A a) labels s then 1 else 0
  have row (a : Finset β) (ha : a ∈ E) :
      ((tuples (A a) labels s).card : ℝ) = ∑ u ∈ T, I a u := by
    simp only [I, ha, true_and, ← Finset.sum_filter]
    rw [show T.filter (fun u => u ∈ tuples (A a) labels s) = tuples (A a) labels s from
      by ext u; exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hT a ha h,h⟩⟩]
    simp
  calc
    _ = ∑ a ∈ E, ∑ u ∈ T, bernoulliWeight M p a * I a u := by
      exact Finset.sum_congr rfl fun a ha => by rw [row a ha, Finset.mul_sum]
    _ = ∑ u ∈ T, ∑ a ∈ E, bernoulliWeight M p a * I a u := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      refine Eq.trans ?_ (force_tuple M p labels u (hsep u hu) (hsub u hu)
        (hmarg u hu) (fun a => I a u))
      have ext : E = M.powerset.filter (fun a => a ∈ E) := by
        ext a
        exact ⟨fun h => Finset.mem_filter.mpr ⟨hE h,h⟩, fun h => (Finset.mem_filter.mp h).2⟩
      conv_lhs => rw [ext, Finset.sum_filter]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a ∈ E ∧ u ∈ tuples (A a) labels s
      · have sub : required labels u ⊆ a := by
          intro r hr
          obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
          exact hind a h.1 (u j) ((Finset.mem_filter.mp h.2).2.1 j) hj
        rw [if_pos h.1, if_pos sub]
      · simp [I,h]

end FiveCycle.TestForcing
end

/- Upstream section TestCollision. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TestCollision

variable {τ α β : Type*}

private theorem sum_sq_bound {δ : Type*} (S : Finset δ) (f : δ → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f

theorem cauchy_records (T : Finset τ) (Ω : Finset α) (w : α → ℝ) (E : τ → Finset α)
    (hE : ∀ t ∈ T, E t ⊆ Ω) (r : τ → α → β) (R : τ → Finset β)
    (hR : ∀ t ∈ T, ∀ a ∈ E t, r t a ∈ R t)
    (K : ℝ) (hK : ∀ t ∈ T, ((R t).card : ℝ) ≤ K) :
    (∑ t ∈ T, ∑ a ∈ E t, w a) ^ 2 ≤
      (T.card : ℝ) * K * (∑ a ∈ Ω, ∑ b ∈ Ω, w a * w b *
        ((T.filter (fun t => a ∈ E t ∧ b ∈ E t ∧ r t a = r t b)).card : ℝ)) := by
  let fiber (t : τ) (c : β) : ℝ := ∑ a ∈ (E t).filter (fun a => r t a = c), w a
  have hTotal (t : τ) (ht : t ∈ T) : (∑ c ∈ R t, fiber t c) = ∑ a ∈ E t, w a :=
    Finset.sum_fiberwise_of_maps_to (hR t ht) w
  have hEach (t : τ) (ht : t ∈ T) :
      (∑ a ∈ E t, w a) ^ 2 ≤ K * ∑ c ∈ R t, (fiber t c) ^ 2 := by
    rw [← hTotal t ht]
    exact (sum_sq_bound (R t) (fiber t)).trans
      (mul_le_mul_of_nonneg_right (hK t ht) (Finset.sum_nonneg fun c _ => sq_nonneg (fiber t c)))
  have hCauchy :
      (∑ t ∈ T, ∑ a ∈ E t, w a) ^ 2 ≤
        (T.card : ℝ) * K * (∑ t ∈ T, ∑ c ∈ R t, (fiber t c) ^ 2) := by
    calc
      _ ≤ (T.card : ℝ) * ∑ t ∈ T, (∑ a ∈ E t, w a) ^ 2 :=
        sum_sq_bound T (fun t => ∑ a ∈ E t, w a)
      _ ≤ (T.card : ℝ) * ∑ t ∈ T, K * ∑ c ∈ R t, (fiber t c) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEach) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  have hSwap (t : τ) (ht : t ∈ T) :
      (∑ c ∈ R t, (fiber t c) ^ 2) =
        ∑ a ∈ Ω, ∑ b ∈ Ω, if a ∈ E t ∧ b ∈ E t ∧ r t a = r t b then w a * w b else 0 := by
    let u (c : β) (a : α) : ℝ := if a ∈ E t ∧ r t a = c then w a else 0
    have hu (c : β) : fiber t c = ∑ a ∈ Ω, u c a := by
      have hFilter : Ω.filter (fun a => a ∈ E t ∧ r t a = c) =
          (E t).filter (fun a => r t a = c) := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hE t ht h.1, h⟩⟩
      unfold fiber u
      rw [← Finset.sum_filter, hFilter]
    have hPair (a b : α) : (∑ c ∈ R t, u c a * u c b) =
        if a ∈ E t ∧ b ∈ E t ∧ r t a = r t b then w a * w b else 0 := by
      by_cases h : a ∈ E t ∧ b ∈ E t ∧ r t a = r t b
      · rw [if_pos h]
        obtain ⟨ha, hb, heq⟩ := h
        rw [Finset.sum_eq_single (r t a)]
        · simp [u, ha, hb, heq]
        · intro c _ hne
          simp [u, Ne.symm hne]
        · intro hnot
          exact (hnot (hR t ht a ha)).elim
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro c _
        by_cases ha : a ∈ E t ∧ r t a = c
        · have hb : ¬ (b ∈ E t ∧ r t b = c) :=
            fun hb => h ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩
          simp [u, hb]
        · simp [u, ha]
    calc
      _ = ∑ c ∈ R t, ∑ a ∈ Ω, ∑ b ∈ Ω, u c a * u c b := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hu, pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      _ = ∑ a ∈ Ω, ∑ b ∈ Ω, ∑ c ∈ R t, u c a * u c b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hPair a b
  have hExpand :
      (∑ t ∈ T, ∑ c ∈ R t, (fiber t c) ^ 2) =
        ∑ a ∈ Ω, ∑ b ∈ Ω, w a * w b *
          ((T.filter (fun t => a ∈ E t ∧ b ∈ E t ∧ r t a = r t b)).card : ℝ) := by
    let v (t : τ) (a b : α) : ℝ :=
      if a ∈ E t ∧ b ∈ E t ∧ r t a = r t b then w a * w b else 0
    calc
      _ = ∑ t ∈ T, ∑ a ∈ Ω, ∑ b ∈ Ω, v t a b := Finset.sum_congr rfl hSwap
      _ = ∑ a ∈ Ω, ∑ b ∈ Ω, ∑ t ∈ T, v t a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        unfold v
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hExpand]
  exact hCauchy

end FiveCycle.TestCollision
end

/- Upstream section TestConcentration. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli FiveCycle.MasterBernoulli FiveCycle.TestPacking FiveCycle.TestForcing

namespace FiveCycle.TestConcentration

variable {ι β : Type*} [Fintype ι]

structure Packed (M : Finset β) (p : β → ℝ) (labels : ι → Finset β)
    (E : Finset (Finset β)) (A : Finset β → Finset ι) (s : ℕ) (ρ R : ℝ) : Prop where
  subset : E ⊆ M.powerset
  prob : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1
  induced : ∀ a ∈ E, ∀ i ∈ A a, labels i ⊆ a
  marginal : ∀ a ∈ E, ∀ i ∈ A a, (∏ r ∈ labels i, p r) = ρ
  enough : ∀ a ∈ E, R ^ s ≤ ((tuples (A a) labels s).card : ℝ)

variable {M : Finset β} {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ}

theorem mass {s : ℕ} (H : Packed M p labels E A s ρ R) (hρ : 0 ≤ ρ) :
    (∑ a ∈ E, bernoulliWeight M p a) * R ^ s ≤
      ρ ^ s * ((E.biUnion (fun a => tuples (A a) labels s)).card : ℝ) := by
  let T := E.biUnion (fun a => tuples (A a) labels s)
  have hT (a) (ha : a ∈ E) : tuples (A a) labels s ⊆ T := fun _ h =>
    Finset.mem_biUnion.mpr ⟨a, ha, h⟩
  have typ (u) (hu : u ∈ T) :
      separated labels u ∧ (∀ j, labels (u j) ⊆ M) ∧
        ∀ j, (∏ r ∈ labels (u j), p r) = ρ := by
    obtain ⟨a,ha,hu'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hm,hs⟩ := (Finset.mem_filter.mp hu').2
    exact ⟨hs, fun j => (H.induced a ha _ (hm j)).trans (Finset.mem_powerset.mp (H.subset ha)),
      fun j => H.marginal a ha _ (hm j)⟩
  calc
    _ ≤ ∑ a ∈ E, bernoulliWeight M p a * ((tuples (A a) labels s).card : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (H.enough a ha) (positive H.prob a (H.subset ha))
    _ = _ := incidence M p labels T E H.subset A hT H.induced (fun u h => (typ u h).1)
        (fun u h => (typ u h).2.1) (fun u h => (typ u h).2.2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
      change _ ≤ (T.card : ℝ)
      rw [show (T.card : ℝ) = ∑ _u ∈ T, (1 : ℝ) by simp]
      apply Finset.sum_le_sum
      intro u _
      unfold expectation
      rw [← total M p]
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_of_le_one_right (positive H.prob a ha)
      simp only [total]
      split <;> simp

private theorem simplify {P N : ℝ} {q s : ℕ} (hR : 0 < R)
    (hsmall : ρ * N ≤ 8 * R) (hρ : 0 ≤ ρ) (hN : 0 ≤ N)
    (hm : P * R ^ (s + 1) * (q : ℝ) ^ s ≤ ρ ^ (s + 1) * (N * (4 * N) ^ s)) :
    P * (q : ℝ) ^ s ≤ 8 * 32 ^ s := by
  apply le_of_mul_le_mul_right _ (pow_pos hR (s + 1))
  calc
    _ = P * R ^ (s + 1) * (q : ℝ) ^ s := by ring
    _ ≤ _ := hm
    _ = (ρ * N) ^ (s + 1) * 4 ^ s := by rw [mul_pow, mul_pow, pow_succ N]; ring
    _ ≤ (8 * R) ^ (s + 1) * 4 ^ s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hρ hN) hsmall _) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_succ (8 : ℝ), show (32 : ℝ) = 8 * 4 by norm_num, mul_pow]
      ring

theorem rare {s q : ℕ} (H : Packed M p labels E A (s + 1) ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hq : 0 < q)
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (hcenter : ∀ a ∈ E, ∃ w : ℂ, ∀ i ∈ A a, (q : ℝ) * ‖z i - w‖ ≤ 1 / 20) :
    (∑ a ∈ E, bernoulliWeight M p a) * (q : ℝ) ^ s ≤ 8 * 32 ^ s := by
  apply simplify hR hrate hρ (by positivity)
  refine (mul_le_mul_of_nonneg_right (mass H hρ) (by positivity : 0 ≤ (q : ℝ) ^ s)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
  apply ArcTuple.count_le z hz hq h
  intro u hu
  obtain ⟨a,ha,hu'⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨w, hw⟩ := hcenter a ha
  exact ⟨w, fun j => hw _ ((Finset.mem_filter.mp hu').2.1 j)⟩

end FiveCycle.TestConcentration
end

/- Upstream section TestCoupling. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli FiveCycle.MasterBernoulli FiveCycle.TestPacking
open FiveCycle.TestConcentration FiveCycle.TestForcing

namespace FiveCycle.TestCoupling

variable {ι β γ : Type*} [Fintype ι]

noncomputable def completions (M : Finset β) (labels : ι → Finset β)
    (E : Finset (Finset β)) (A : Finset β → Finset ι) {s : ℕ} (u : Fin s → ι) :=
  M.powerset.filter fun a =>
    a ∪ required labels u ∈ E ∧ u ∈ tuples (A (a ∪ required labels u)) labels s

noncomputable def agree {τ α : Type*} [Fintype τ] (C : τ → Finset α)
    (r : τ → α → γ) (a b : α) : Finset τ :=
  Finset.univ.filter fun u => a ∈ C u ∧ b ∈ C u ∧ r u a = r u b

noncomputable def matched (M : Finset β) (labels : ι → Finset β)
    (E : Finset (Finset β)) (A : Finset β → Finset ι)
    {s : ℕ} (r : (Fin s → ι) → Finset β → γ) (a b : Finset β) :=
  agree (fun u => completions M labels E A u) r a b

variable {M : Finset β} {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ} {s : ℕ}

theorem one (H : Packed M p labels E A s ρ R) :
    (∑ a ∈ E, bernoulliWeight M p a) * R ^ s ≤
      ρ ^ s * ∑ u : Fin s → ι, ∑ a ∈ completions M labels E A u,
        bernoulliWeight M p a := by
  let T := E.biUnion (fun a => tuples (A a) labels s)
  have hT (a) (ha : a ∈ E) : tuples (A a) labels s ⊆ T := fun _ h =>
    Finset.mem_biUnion.mpr ⟨a, ha, h⟩
  have typ (u) (hu : u ∈ T) :
      separated labels u ∧ (∀ j, labels (u j) ⊆ M) ∧
        ∀ j, (∏ r ∈ labels (u j), p r) = ρ := by
    obtain ⟨a,ha,hu'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hm,hs⟩ := (Finset.mem_filter.mp hu').2
    exact ⟨hs, fun j => (H.induced a ha _ (hm j)).trans (Finset.mem_powerset.mp (H.subset ha)),
      fun j => H.marginal a ha _ (hm j)⟩
  calc
    _ ≤ ∑ a ∈ E, bernoulliWeight M p a * ((tuples (A a) labels s).card : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (H.enough a ha) (positive H.prob a (H.subset ha))
    _ = _ := incidence M p labels T E H.subset A hT H.induced (fun u h => (typ u h).1)
        (fun u h => (typ u h).2.1) (fun u h => (typ u h).2.2)
    _ = ρ ^ s * ∑ u ∈ T, ∑ a ∈ completions M labels E A u, bernoulliWeight M p a := by
      simp only [completions, expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ = _ := by
      congr 1
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro u _ hu
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ha
      exact (hu (hT _ h1 h2)).elim

private theorem comparison {P W N K Z : ℝ} (hN : 0 < N) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hρ : 0 ≤ ρ) (hR : 0 < R) (hrate : ρ * N ≤ 8 * R)
    (h1 : P * R ^ s ≤ ρ ^ s * W) (h2 : W ^ 2 ≤ N ^ s * K * Z) :
    P ^ 2 * N ^ s ≤ 8 ^ (2 * s) * K * Z := by
  have hw : P * N ^ s ≤ 8 ^ s * W := by
    apply le_of_mul_le_mul_right _ (pow_pos hR s)
    calc
      _ = (P * R ^ s) * N ^ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (pow_nonneg hN.le s)
      _ = (ρ * N) ^ s * W := by rw [mul_pow]; ring
      _ ≤ (8 * R) ^ s * W :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hρ hN.le) hrate _) hW
      _ = _ := by rw [mul_pow]; ring
  apply le_of_mul_le_mul_right _ (pow_pos hN s)
  calc
    _ = (P * N ^ s) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hw 2
    _ = (8 ^ s) ^ 2 * W ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [Nat.mul_comm 2 s, pow_mul]; ring

theorem two [Nonempty ι] (H : Packed M p labels E A s ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (r : (Fin s → ι) → Finset β → γ) (V : (Fin s → ι) → Finset γ)
    (hv : ∀ u, ∀ a ∈ completions M labels E A u, r u a ∈ V u)
    {K : ℝ} (hK : ∀ u, ((V u).card : ℝ) ≤ K) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 * (Fintype.card ι : ℝ) ^ s ≤
      8 ^ (2 * s) * K * ∑ a ∈ M.powerset, ∑ b ∈ M.powerset,
        bernoulliWeight M p a * bernoulliWeight M p b *
          ((matched M labels E A r a b).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hP := Finset.sum_nonneg (s := E) fun a ha => positive H.prob a (H.subset ha)
  have hW : 0 ≤ ∑ u : Fin s → ι, ∑ a ∈ completions M labels E A u, bernoulliWeight M p a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a ha =>
      positive H.prob a (Finset.mem_filter.mp ha).1
  have hh := TestCollision.cauchy_records Finset.univ M.powerset (bernoulliWeight M p)
    (fun u : Fin s → ι => completions M labels E A u) (fun _ _ => Finset.filter_subset _ _)
    r V (fun u _ => hv u) K (fun u _ => hK u)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hh
  exact comparison hN hP hW hρ hR hrate (one H) hh

end FiveCycle.TestCoupling
end

/- Upstream section TestUpper. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli FiveCycle.MasterBernoulli FiveCycle.TestPacking
open FiveCycle.TestConcentration FiveCycle.TestForcing FiveCycle.TestCoupling

namespace FiveCycle.TestUpper

variable {ι β γ δ : Type*} [Fintype ι]

theorem cover {s q : ℕ} (T : Finset (Fin (s + 1) → ι))
    (W : Finset δ) (z : δ → ι → ℂ) (hq : 0 < q)
    (hz : ∀ d ∈ W, ∀ i, ‖z d i‖ = 1)
    (hs : ∀ d ∈ W, ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z d i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (hc : ∀ u ∈ T, ∃ d ∈ W, ∃ w : ℂ, ∀ j, (q : ℝ) * ‖z d (u j) - w‖ ≤ 1 / 20) :
    (T.card : ℝ) * (q : ℝ) ^ s ≤
      W.card * (4 : ℝ) ^ s * (Fintype.card ι : ℝ) ^ (s + 1) := by
  let V (d : δ) := T.filter fun u => ∃ w : ℂ, ∀ j, (q : ℝ) * ‖z d (u j) - w‖ ≤ 1 / 20
  have hn : (T.card : ℝ) ≤ ∑ d ∈ W, ((V d).card : ℝ) := by
    have sub : T ⊆ W.biUnion V := by
      intro u hu
      obtain ⟨d,hd,h⟩ := hc u hu
      exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hu,h⟩⟩
    exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (q : ℝ) ^ s)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _d ∈ W, (Fintype.card ι : ℝ) * (4 * (Fintype.card ι : ℝ)) ^ s :=
      Finset.sum_le_sum fun d hd => ArcTuple.count_le (z d) (hz d hd) hq (hs d hd) (V d)
        (fun _ hu => (Finset.mem_filter.mp hu).2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow, pow_succ]
      ring

theorem average {M : Finset β} {p : β → ℝ} (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (bad : Finset β → Finset β → Prop) (Z : Finset β → Finset β → ℝ)
    {G U : ℝ} (hG : 0 ≤ G)
    (hbad : ∀ a ∈ M.powerset, ∀ b ∈ M.powerset, Z a b ≤ U)
    (hgood : ∀ a ∈ M.powerset, ∀ b ∈ M.powerset, ¬ bad a b → Z a b ≤ G) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * Z a b) ≤ G +
      U * ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
        bernoulliWeight M p b * (if bad a b then 1 else 0) := by
  let w := bernoulliWeight M p
  have he : G = ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, w a * w b * G := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp [w,total]
  conv_rhs => lhs; rw [he]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  have hh : Z a b ≤ G + U * (if bad a b then 1 else 0) := by
    by_cases h : bad a b
    · rw [if_pos h, mul_one]
      exact (hbad a ha b hb).trans (le_add_of_nonneg_left hG)
    · rw [if_neg h, mul_zero, add_zero]
      exact hgood a ha b hb h
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (positive hp a ha)
    (positive hp b hb))).trans ?_
  unfold w
  exact le_of_eq (by ring)

end FiveCycle.TestUpper
end

/- Upstream section TestPower. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli FiveCycle.MasterBernoulli FiveCycle.TestPacking
open FiveCycle.TestConcentration FiveCycle.TestForcing FiveCycle.TestCoupling

namespace FiveCycle.TestPower

variable {ι β γ : Type*} [Fintype ι] [Nonempty ι]
variable {M : Finset β} {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ} {s : ℕ}

theorem rare (H : Packed M p labels E A (s + 1) ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (r : (Fin (s + 1) → ι) → Finset β → γ) (V : (Fin (s + 1) → ι) → Finset γ)
    (hv : ∀ u, ∀ a ∈ completions M labels E A u, r u a ∈ V u)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ u, ((V u).card : ℝ) ≤ K)
    (bad : Finset β → Finset β → Prop) {B L : ℝ} (hL : 0 ≤ L)
    (hbad : (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if bad a b then 1 else 0)) ≤ B)
    {q : ℕ} (hq : 0 < q)
    (hgood : ∀ a ∈ M.powerset, ∀ b ∈ M.powerset, ¬ bad a b →
      ∃ W : Finset (ι → ℂ), (W.card : ℝ) ≤ L ∧
        (∀ z ∈ W, ∀ i, ‖z i‖ = 1) ∧
        (∀ z ∈ W, ∀ l : ℕ, 0 < l → l < q →
          ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2) ∧
        ∀ u ∈ matched M labels E A r a b, ∃ z ∈ W, ∃ w : ℂ,
          ∀ j, (q : ℝ) * ‖z (u j) - w‖ ≤ 1 / 20) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤
      8 ^ (2 * (s + 1)) * K * (L * (4 / (q : ℝ)) ^ s + B) := by
  let Z (a b : Finset β) := ((matched M labels E A r a b).card : ℝ)
  let N := (Fintype.card ι : ℝ) ^ (s + 1)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn' : 0 < N := pow_pos hn _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have trivial (a b) : Z a b ≤ N := by
    have hh := Finset.card_le_univ (matched M labels E A r a b)
    rw [Fintype.card_fun, Fintype.card_fin] at hh
    unfold Z N
    exact_mod_cast hh
  have cell (a) (ha : a ∈ M.powerset) (b) (hb : b ∈ M.powerset) (h : ¬ bad a b) :
      Z a b ≤ L * (4 / (q : ℝ)) ^ s * N := by
    obtain ⟨W,hw,hz,hs,hc⟩ := hgood a ha b hb h
    have hl := TestUpper.cover (matched M labels E A r a b) W (fun z => z) hq hz hs hc
    apply le_of_mul_le_mul_right _ (pow_pos hq' s)
    refine hl.trans ?_
    calc
      _ ≤ L * 4 ^ s * N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hw (by positivity)) hn'.le
      _ = _ := by
        rw [div_pow]
        field_simp
  have avg := TestUpper.average H.prob bad Z
    (by positivity : 0 ≤ L * (4 / (q : ℝ)) ^ s * N) (fun a _ b _ => trivial a b) cell
  apply le_of_mul_le_mul_right _ hn'
  refine (two H hR hρ hrate r V hv hK).trans ?_
  rw [mul_assoc (8 ^ (2 * (s + 1)) * K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine avg.trans ?_
  rw [add_mul, mul_comm B]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad hn'.le)

end FiveCycle.TestPower
end

/- Upstream section TestExceptional. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimitiveCrt FiveCycle.PrimitivePower
open FiveCycle.TestSpectrum FiveCycle.JointBernoulli Real

namespace FiveCycle.TestExceptional

variable {ι β δ κ : Type*} [Fintype ι] {M : Finset β} {x : ℕ}

noncomputable def readWord (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : ι → ℂ) (z : Word) (i : ι) :=
  t i * ∏ p ∈ l.S, z p (Additive.ofMul (u p i))

def exceptional (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (q : ℕ) (F G : ℝ) (a c : Finset β) : Prop :=
  ∃ (d : δ) (z : Word) (j : ℕ), 0 < j ∧ j < q ∧
    (∀ p ∈ active l.S z j, l.tag p ∈ a ∪ c) ∧
    F ≤ (modulus (active l.S z j) : ℝ) ∧ (modulus (active l.S z j) : ℝ) ≤ G ∧
    (Fintype.card ι : ℝ) / (q : ℝ) ^ 2 ≤ ‖∑ i, readWord l u (t d) z i ^ j‖

theorem small (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) {q : ℕ} {F G : ℝ} {a c : Finset β}
    (h : ¬ exceptional l u t q F G a c) (d : δ) (z : Word) (j : ℕ)
    (hj : 0 < j) (hjq : j < q)
    (ha : ∀ p ∈ active l.S z j, l.tag p ∈ a ∪ c)
    (hf : F ≤ (modulus (active l.S z j) : ℝ))
    (hg : (modulus (active l.S z j) : ℝ) ≤ G) :
    ‖∑ i, readWord l u (t d) z i ^ j‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2 :=
  le_of_not_ge (fun hh => h ⟨d,z,j,hj,hjq,ha,hf,hg,hh⟩)

variable [Nonempty ι] [Fintype δ] [Fintype κ]

theorem rare (l : Labels M) (p : β → ℝ) (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ x) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (u : ∀ p : ℕ, ι → (ZMod p)ˣ) (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (t : δ → ι → ℂ) (ht : ∀ d i, ‖t d i‖ = 1)
    {q : ℕ} (hq : 0 < q) (hmax : 1000 * log q ≤ log x)
    {F G : ℝ} (hF : 0 < F) (v : κ → Window x) (hv : ∀ k, F ≤ (v k).F)
    (hcover : ∀ m : ℝ, F ≤ m → m ≤ G → ∃ k, (v k).F ≤ m ∧ m ≤ 2 * (v k).F) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if exceptional l u t q F G a c then (1 : ℝ) else 0)) ≤
      (Fintype.card δ : ℝ) * (q * (Fintype.card κ : ℝ)) * F ^ (-68 / 100 : ℝ) := by
  let D := (Finset.univ : Finset (δ × Fin q × κ))
  let bands (d : δ × Fin q × κ) :=
    band l b (q : ℝ) (v d.2.2) (fun i => t d.1 i ^ d.2.1.val)
      (fun i => by simp [norm_pow,ht])
  have cv (a) (_ : a ∈ M.powerset) (c) (_ : c ∈ M.powerset)
      (h : exceptional l u t q F G a c) :
      ∃ d ∈ D, ∃ m ∈ (bands d).S, support l m ⊆ a ∪ c := by
    obtain ⟨d,z,j,_,hj,ha,hf,hg,hh⟩ := h
    obtain ⟨k,hk⟩ := hcover _ hf hg
    refine ⟨(d, ⟨j,hj⟩, k), Finset.mem_univ _, modulus (active l.S z j),
      covered l b q (v k) (t d) z j u hu hk hh, ?_⟩
    rw [support_eq l (active l.S z j) (Finset.filter_subset _ _)]
    exact Finset.image_subset_iff.mpr ha
  have prob := TestBands.rare M p hp l.r hsmall b hinj hprime hx (support l)
    (by exact_mod_cast hq : (0 : ℝ) < q) hpop hmax D bands hF (fun d _ => hv d.2.2)
    (exceptional l u t q F G) cv
  simpa only [D, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using prob

end FiveCycle.TestExceptional
end

/- Upstream section TestProjected. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TestProjected

open JointBernoulli

variable {β : Type*}

private theorem fixed (M a : Finset β) (ha : a ⊆ M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ}
    (hpδ : ∀ i ∈ a, p i ≤ δ) (l : ℕ) :
    (∑ b ∈ M.powerset, bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0)) ≤
      (a.card.choose l : ℝ) * δ ^ l := by
  let S := a.powersetCard l
  let I (b U : Finset β) : ℝ := if U ⊆ b then bernoulliWeight M p b else 0
  have hI (b : Finset β) (hb : b ∈ M.powerset) (U : Finset β) : 0 ≤ I b U :=
    ite_nonneg (MasterBernoulli.positive hp b hb) le_rfl
  have hCover (b : Finset β) (hb : b ∈ M.powerset) :
      bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0) ≤ ∑ U ∈ S, I b U := by
    by_cases h : l ≤ (a ∩ b).card
    · obtain ⟨U, hU, hSize⟩ := Finset.exists_subset_card_eq h
      have hUA : U ⊆ a := hU.trans Finset.inter_subset_left
      have hUB : U ⊆ b := hU.trans Finset.inter_subset_right
      have hUS : U ∈ S := Finset.mem_powersetCard.mpr ⟨hUA, hSize⟩
      calc
        _ = I b U := by simp [I, h, hUB]
        _ ≤ _ := Finset.single_le_sum (fun V _ => hI b hb V) hUS
    · rw [if_neg h, mul_zero]
      exact Finset.sum_nonneg fun U _ => hI b hb U
  have hOne (U : Finset β) (hU : U ∈ S) : (∑ b ∈ M.powerset, I b U) ≤ δ ^ l := by
    obtain ⟨hUA, hCard⟩ := Finset.mem_powersetCard.mp hU
    have hUM : U ⊆ M := hUA.trans ha
    unfold I
    rw [← Finset.sum_filter, MasterThinning.sum_containing_eq_prod M U p hUM, ← hCard,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i hi => (hp i (hUM hi)).1) (fun i hi => hpδ i (hUA hi))
  calc
    _ ≤ ∑ b ∈ M.powerset, ∑ U ∈ S, I b U := Finset.sum_le_sum hCover
    _ = ∑ U ∈ S, ∑ b ∈ M.powerset, I b U := Finset.sum_comm
    _ ≤ ∑ _U ∈ S, δ ^ l := Finset.sum_le_sum hOne
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

theorem projected (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (H : Finset β) (hs : H ⊆ M) (hpδ : ∀ i ∈ H, p i ≤ δ) (k l : ℕ) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a * bernoulliWeight M p b *
      (if (a ∩ H).card ≤ k ∧ l ≤ ((a ∩ H) ∩ b).card then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ k * δ ^ l := by
  have hFirst (a : Finset β) (_ha : a ∈ M.powerset) :
      (∑ b ∈ M.powerset, bernoulliWeight M p b *
        (if (a ∩ H).card ≤ k ∧ l ≤ ((a ∩ H) ∩ b).card then (1 : ℝ) else 0)) ≤
        (2 : ℝ) ^ k * δ ^ l := by
    by_cases hCard : (a ∩ H).card ≤ k
    · have hChoose : (a ∩ H).card.choose l ≤ 2 ^ (a ∩ H).card := by
        rw [← Finset.card_powersetCard l (a ∩ H), ← Finset.card_powerset (a ∩ H)]
        exact Finset.card_le_card fun U hU =>
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
      have hCount : ((a ∩ H).card.choose l : ℝ) ≤ (2 : ℝ) ^ (a ∩ H).card := by exact_mod_cast hChoose
      simp only [hCard, true_and]
      exact (fixed M (a ∩ H) (Finset.inter_subset_right.trans hs) p hp
        (fun i hi => hpδ i (Finset.mem_inter.mp hi).2) l).trans
        (mul_le_mul_of_nonneg_right
          (hCount.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hCard)) (pow_nonneg hδ _))
    · simp [hCard, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) (pow_nonneg hδ l)]
  calc
    _ = ∑ a ∈ M.powerset, bernoulliWeight M p a * ∑ b ∈ M.powerset,
        bernoulliWeight M p b * (if (a ∩ H).card ≤ k ∧ l ≤ ((a ∩ H) ∩ b).card then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a ∈ M.powerset, bernoulliWeight M p a * ((2 : ℝ) ^ k * δ ^ l) :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (hFirst a ha) (MasterBernoulli.positive hp a ha)
    _ = _ := by rw [← Finset.sum_mul, MasterBernoulli.total, one_mul]

end FiveCycle.TestProjected
end

/- Upstream section TestPure. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimitiveCrt FiveCycle.PrimitivePower
open FiveCycle.TestSpectrum FiveCycle.JointBernoulli Real
open FiveCycle.TestCoupling FiveCycle.TestExceptional FiveCycle.TestConcentration

namespace FiveCycle.TestPure

variable {ι β δ κ γ : Type*} [Fintype ι] {M : Finset β} {x : ℕ}

private theorem union_le (p : β → ℝ) (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (A B C : Finset β → Finset β → Prop) [DecidableRel A]
    (he : ∀ a b, C a b ↔ A a b ∨ B a b) {X Y : ℝ}
    (hA : (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if A a b then 1 else 0)) ≤ X)
    (hB : (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if B a b then 1 else 0)) ≤ Y) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if C a b then 1 else 0)) ≤ X + Y := by
  refine le_trans ?_ (add_le_add hA hB)
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (MasterBernoulli.positive hp a ha) (MasterBernoulli.positive hp b hb))
  by_cases a' : A a b <;> by_cases b' : B a b <;> norm_num [he,a',b']

variable [Nonempty ι] [Fintype δ] [Fintype κ]

def pool (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ) (t : δ → ι → ℂ)
    (q : ℕ) (F G L : ℝ) (a c : Finset β) {s : ℕ} (T : Finset (Fin s → ι)) : Prop :=
  ∃ W : Finset (δ × Word), (W.card : ℝ) ≤ L ∧
    (∀ y ∈ W, ∀ j : ℕ, 0 < j → j < q →
      (∀ p ∈ active l.S y.2 j, l.tag p ∈ a ∪ c) ∧
      F ≤ (modulus (active l.S y.2 j) : ℝ) ∧ (modulus (active l.S y.2 j) : ℝ) ≤ G) ∧
    ∀ v ∈ T, ∃ y ∈ W, ∃ w : ℂ, ∀ k, (q : ℝ) * ‖readWord l u (t y.1) y.2 (v k) - w‖ ≤ 1 / 20

variable {p : β → ℝ} {labels : ι → Finset β}
    {E : Finset (Finset β)} {A : Finset β → Finset ι} {ρ R : ℝ} {s : ℕ}

theorem rare (H : Packed M p labels E A (s + 1) ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (r : (Fin (s + 1) → ι) → Finset β → γ) (V : (Fin (s + 1) → ι) → Finset γ)
    (hv : ∀ u, ∀ a ∈ completions M labels E A u, r u a ∈ V u)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ u, ((V u).card : ℝ) ≤ K)
    (l : Labels M)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ x) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (u : ∀ p : ℕ, ι → (ZMod p)ˣ) (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (t : δ → ι → ℂ) (ht : ∀ d i, ‖t d i‖ = 1)
    {q : ℕ} (hq : 0 < q) (hmax : 1000 * log q ≤ log x)
    {F G : ℝ} (hF : 0 < F) (v : κ → Window x) (hwin : ∀ k, F ≤ (v k).F)
    (hcover : ∀ m : ℝ, F ≤ m → m ≤ G → ∃ k, (v k).F ≤ m ∧ m ≤ 2 * (v k).F)
    {η L : ℝ} (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hi : ∀ i ∈ l.S.image l.tag, p i ≤ η) (k e : ℕ)
    (hpools : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset,
      ¬ ((a ∩ l.S.image l.tag).card ≤ k ∧ e ≤ ((a ∩ l.S.image l.tag) ∩ c).card) →
        pool l u t q F G L a c (matched M labels E A r a c)) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤ 8 ^ (2 * (s + 1)) * K *
      (L * (4 / (q : ℝ)) ^ s + (2 ^ k * η ^ e +
        (Fintype.card δ : ℝ) * (q * (Fintype.card κ : ℝ)) * F ^ (-68 / 100 : ℝ))) := by
  let common (a c : Finset β) := (a ∩ l.S.image l.tag).card ≤ k ∧
    e ≤ ((a ∩ l.S.image l.tag) ∩ c).card
  have hb := TestProjected.projected M p H.prob hη (l.S.image l.tag)
    (Finset.image_subset_iff.mpr l.mem) hi k e
  have hc := TestExceptional.rare l p H.prob hsmall b hinj hprime hx hpop
    u hu t ht hq hmax hF v hwin hcover
  have hd := union_le p H.prob common (exceptional l u t q F G)
    (fun a c => common a c ∨ exceptional l u t q F G a c) (fun _ _ => Iff.rfl) hb hc
  refine TestPower.rare H hR hρ hrate r V hv hk hK
    (fun a c => common a c ∨ exceptional l u t q F G a c) hL hd hq ?_
  intro a ha c hcm hnot
  obtain ⟨W,hw,hy,hv'⟩ := hpools a ha c hcm (fun h => hnot (Or.inl h))
  let f (y : δ × Word) := readWord l u (t y.1) y.2
  refine ⟨W.image f, (Nat.cast_le.mpr Finset.card_image_le).trans hw, ?_, ?_, ?_⟩
  · intro z hz i
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    unfold f readWord
    rw [norm_mul, ht, one_mul, norm_prod]
    exact Finset.prod_eq_one fun p _ => (y.2 p).norm_apply _
  · intro z hz j hj hjq
    obtain ⟨y,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,hl,hg⟩ := hy y hm j hj hjq
    exact small l u t (fun h => hnot (Or.inr h)) y.1 y.2 j hj hjq hs hl hg
  · intro v' hm
    obtain ⟨y,hmem,he⟩ := hv' v' hm
    exact ⟨f y,Finset.mem_image_of_mem f hmem,he⟩

end FiveCycle.TestPure
end

/- Upstream section WordLabels. -/
section
open scoped Classical
open FiveCycle.TestSpectrum

namespace FiveCycle.WordLabels

variable {β : Type*} {M : Finset β}

noncomputable def high (l : Labels M) (a : Finset β) : Finset ℕ :=
  l.S.filter (fun p => l.tag p ∈ a)

@[simp]
theorem mem_high (l : Labels M) {a : Finset β} {p : ℕ} :
    p ∈ high l a ↔ p ∈ l.S ∧ l.tag p ∈ a :=
  Finset.mem_filter

theorem high_subset (l : Labels M) (a : Finset β) : high l a ⊆ l.S :=
  Finset.filter_subset _ _

theorem high_mono (l : Labels M) : Monotone (high l) := by
  intro a b hab p hp
  obtain ⟨hS, ha⟩ := (mem_high l).mp hp
  exact (mem_high l).mpr ⟨hS, hab ha⟩

theorem high_union (l : Labels M) (a b : Finset β) :
    high l (a ∪ b) = high l a ∪ high l b := by
  ext p
  simp only [mem_high, Finset.mem_union]
  tauto

theorem high_inter (l : Labels M) (a b : Finset β) :
    high l (a ∩ b) = high l a ∩ high l b := by
  ext p
  simp only [mem_high, Finset.mem_inter]
  tauto

theorem image_high (l : Labels M) (a : Finset β) :
    (high l a).image l.tag = a ∩ l.S.image l.tag := by
  ext i
  constructor
  · intro hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hS, ha⟩ := (mem_high l).mp hp
    exact Finset.mem_inter.mpr ⟨ha, Finset.mem_image_of_mem l.tag hS⟩
  · intro hi
    obtain ⟨ha, hi'⟩ := Finset.mem_inter.mp hi
    obtain ⟨p, hS, rfl⟩ := Finset.mem_image.mp hi'
    exact Finset.mem_image_of_mem l.tag ((mem_high l).mpr ⟨hS, ha⟩)

theorem card_high (l : Labels M) (a : Finset β) :
    (high l a).card = (a ∩ l.S.image l.tag).card := by
  rw [← image_high, Finset.card_image_of_injective _ l.left.injective]

theorem card_high_inter (l : Labels M) (a b : Finset β) :
    (high l a ∩ high l b).card = ((a ∩ l.S.image l.tag) ∩ b).card := by
  rw [← high_inter, card_high]
  congr 1
  ext i
  simp only [Finset.mem_inter]
  tauto

theorem card_high_le (l : Labels M) (a : Finset β) :
    (high l a).card ≤ a.card := by
  rw [card_high]
  exact Finset.card_le_card Finset.inter_subset_left

end FiveCycle.WordLabels
end

/- Upstream section OrderWeights. -/
section
open scoped BigOperators Classical

namespace FiveCycle.OrderWeights

variable {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]

theorem card_exact_order_le {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun g : G => orderOf g = n)).card ≤ n := by
  refine (Finset.card_le_card (t := Finset.univ.filter (fun g : G => g ^ n = 1)) ?_).trans
    (IsCyclic.card_pow_eq_one_le hn)
  intro g hg
  have hOrder := (Finset.mem_filter.mp hg).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOrder ▸ pow_orderOf_eq_one g⟩

omit [IsCyclic G] in
private theorem index_eq_order (g : G) (j : ℕ) : orderOf g - 1 = j ↔ orderOf g = j + 1 := by
  have h := orderOf_pos g
  omega

private theorem inverse_square_step (s : ℝ) (hs : 0 < s) :
    1 / (s + 1) ^ 2 ≤ 1 / s - 1 / (s + 1) := by
  have hs' : 0 < s + 1 := by positivity
  calc
    _ ≤ 1 / (s * (s + 1)) :=
      one_div_le_one_div_of_le (mul_pos hs hs') (by nlinarith only [hs])
    _ = _ := by
      field_simp
      ring

private theorem inverse_square_sum_succ_le (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := inverse_square_step ((N : ℝ) + 1) (by positivity)
    linarith only [ih, h]

private theorem inverse_square_sum_le (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ N => exact (inverse_square_sum_succ_le N).trans (sub_le_self _ (by positivity))

theorem sum_inv_order_cube_le :
    (∑ g : G, 1 / (orderOf g : ℝ) ^ 3) ≤ 2 := by
  let idx (g : G) := orderOf g - 1
  let S := Finset.range (Fintype.card G)
  have hMaps (g : G) (_ : g ∈ Finset.univ) : idx g ∈ S := by
    have hPos := orderOf_pos g
    have hCard : orderOf g ≤ Fintype.card G := orderOf_le_card_univ
    apply Finset.mem_range.mpr
    dsimp [idx]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hMaps (fun g => 1 / (orderOf g : ℝ) ^ 3)]
  refine (Finset.sum_le_sum (s := S) (g := fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) ?_).trans
    (inverse_square_sum_le _)
  intro j _
  simp only [idx, index_eq_order]
  let F := Finset.univ.filter (fun g : G => orderOf g = j + 1)
  have hCard : (F.card : ℝ) ≤ (j : ℝ) + 1 := by
    exact_mod_cast (card_exact_order_le (G := G) (Nat.succ_pos j))
  calc
    _ = ∑ _g ∈ F, 1 / ((j : ℝ) + 1) ^ 3 := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [show orderOf g = j + 1 from (Finset.mem_filter.mp hg).2, Nat.cast_add, Nat.cast_one]
    _ = (F.card : ℝ) * (1 / ((j : ℝ) + 1) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1) ^ 3) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by field_simp

theorem card_order_le (L : ℕ) :
    (Finset.univ.filter (fun g : G => orderOf g ≤ L)).card ≤ L ^ 2 := by
  let F := Finset.univ.filter (fun g : G => orderOf g ≤ L)
  let idx (g : G) := orderOf g - 1
  have hMaps (g : G) (hg : g ∈ F) : idx g ∈ Finset.range L := by
    have hp := orderOf_pos g
    have hl := (Finset.mem_filter.mp hg).2
    apply Finset.mem_range.mpr
    dsimp [idx]
    omega
  have hFib : F.card = ∑ j ∈ Finset.range L, (F.filter (fun g => idx g = j)).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℕ))).symm
  rw [hFib]
  calc
    _ ≤ ∑ _j ∈ Finset.range L, L := by
      apply Finset.sum_le_sum
      intro j hj
      have hSub : F.filter (fun g => idx g = j) ⊆
          Finset.univ.filter (fun g : G => orderOf g = j + 1) := by
        intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (index_eq_order g j).mp (Finset.mem_filter.mp hg).2⟩
      exact (Finset.card_le_card hSub).trans
        ((card_exact_order_le (Nat.succ_pos j)).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    _ = _ := by simp [pow_two]

end FiveCycle.OrderWeights
end

/- Upstream section OrderVector. -/
section
open scoped BigOperators Classical

namespace FiveCycle.OrderVector

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

theorem count (S : Finset (∀ i, G i)) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ S, (↑(∏ i, orderOf (z i)) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ Fintype.card ι := by
  let w (i : ι) (g : G i) : ℝ := 1 / (orderOf g : ℝ) ^ 3
  have hw (i) (g : G i) : 0 ≤ w i g := by unfold w; positivity
  have total : (∑ z : ∀ i, G i, ∏ i, w i (z i)) ≤ (2 : ℝ) ^ Fintype.card ι := by
    rw [← Fintype.prod_sum w]
    calc
      _ ≤ ∏ _i : ι, (2 : ℝ) := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun g _ => hw i g)
        (fun i _ => OrderWeights.sum_inv_order_cube_le (G := G i))
      _ = _ := by simp
  have hh (z) (hz : z ∈ S) : (1 : ℝ) ≤ L ^ 3 * ∏ i, w i (z i) := by
    have pos : (0 : ℝ) < ↑(∏ i, orderOf (z i)) := by
      exact_mod_cast (Finset.prod_pos fun i _ => orderOf_pos (z i))
    unfold w
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow,
      ← Nat.cast_prod, ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos pos _), one_mul]
    exact pow_le_pow_left₀ pos.le (h z hz) _
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ S, L ^ 3 * ∏ i, w i (z i) := Finset.sum_le_sum hh
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL _)
      refine le_trans ?_ total
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
        Finset.prod_nonneg fun i _ => hw i (z i)

theorem records (S : Finset (∀ i, G i)) (L : ℕ)
    (h : ∀ z ∈ S, ∀ i, orderOf (z i) ≤ L) :
    S.card ≤ (L ^ 2) ^ Fintype.card ι := by
  let V (i) := Finset.univ.filter fun g : G i => orderOf g ≤ L
  have sub : S ⊆ Fintype.piFinset V := fun z hz => Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h z hz i⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ = ∏ i, (V i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : ι, L ^ 2 := Finset.prod_le_prod' (fun i _ =>
      OrderWeights.card_order_le (G := G i) L)
    _ = _ := by simp

end FiveCycle.OrderVector
end

/- Upstream section OrderRatio. -/
section
open scoped BigOperators Classical

namespace FiveCycle.OrderRatio

variable {ι : Type*} {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

theorem ratio_le (I : Finset ι) (x y : ∀ i, G i) :
    (∏ i ∈ I, orderOf (x i / y i)) ≤
      (∏ i ∈ I, orderOf (x i)) * ∏ i ∈ I, orderOf (y i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i _
  rw [div_eq_mul_inv, ← orderOf_inv (y i)]
  exact Nat.le_of_dvd (mul_pos (orderOf_pos _) (orderOf_pos _))
    (Commute.all _ _).orderOf_mul_dvd_mul_orderOf

variable [∀ i, IsCyclic (G i)]

theorem sparse (I : Finset ι) (S : Finset (∀ i, G i))
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ S, (↑(∏ i ∈ I, orderOf (z i)) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ I.card := by
  let f (z : ∀ i, G i) : ∀ i : I, G i.val := fun i => z i.val
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ I
    · exact congrFun he ⟨i,hi⟩
    · rw [off x hx i hi, off y hy i hi]
  have hb : ∀ z ∈ S.image f, (↑(∏ i, orderOf (z i)) : ℝ) ≤ L := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hh := h x hx
    rw [← Finset.prod_coe_sort I (fun i => orderOf (x i))] at hh
    exact hh
  have hh := OrderVector.count _ hL hb
  rwa [Finset.card_image_of_injOn inj, Fintype.card_coe] at hh

theorem records (I : Finset ι) (S : Finset (∀ i, G i))
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) (L : ℕ)
    (h : ∀ z ∈ S, ∀ i ∈ I, orderOf (z i) ≤ L) :
    S.card ≤ (L ^ 2) ^ I.card := by
  let f (z : ∀ i, G i) : ∀ i : I, G i.val := fun i => z i.val
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ I
    · exact congrFun he ⟨i,hi⟩
    · rw [off x hx i hi, off y hy i hi]
  have hb : ∀ z ∈ S.image f, ∀ i, orderOf (z i) ≤ L := by
    intro z hz i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact h x hx _ i.property
  have hh := OrderVector.records _ L hb
  rwa [Finset.card_image_of_injOn inj, Fintype.card_coe] at hh

end FiveCycle.OrderRatio
end
