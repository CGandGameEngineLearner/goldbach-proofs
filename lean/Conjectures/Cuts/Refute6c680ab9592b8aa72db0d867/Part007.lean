import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part006
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.IntegralDomain

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.ArcTuple in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcTuple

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

end BPSW.ArcTuple
end

/- Adapted from BPSW.TestPacking in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TestPacking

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

end BPSW.TestPacking
end

/- Adapted from BPSW.ForcedBernoulli in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ForcedBernoulli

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

end BPSW.ForcedBernoulli
end

/- Adapted from BPSW.TestForcing in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking

namespace BPSW.TestForcing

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

end BPSW.TestForcing
end

/- Adapted from BPSW.TestCollision in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TestCollision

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

end BPSW.TestCollision
end

/- Adapted from BPSW.TestConcentration in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking BPSW.TestForcing

namespace BPSW.TestConcentration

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

end BPSW.TestConcentration
end

/- Adapted from BPSW.TestCoupling in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking
open BPSW.TestConcentration BPSW.TestForcing

namespace BPSW.TestCoupling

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

end BPSW.TestCoupling
end

/- Adapted from BPSW.TestUpper in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking
open BPSW.TestConcentration BPSW.TestForcing BPSW.TestCoupling

namespace BPSW.TestUpper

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

end BPSW.TestUpper
end

/- Adapted from BPSW.TestPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.MasterBernoulli BPSW.TestPacking
open BPSW.TestConcentration BPSW.TestForcing BPSW.TestCoupling

namespace BPSW.TestPower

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

end BPSW.TestPower
end

/- Adapted from BPSW.TestExceptional in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.JointBernoulli Real

namespace BPSW.TestExceptional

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

end BPSW.TestExceptional
end

/- Adapted from BPSW.TestProjected in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.TestProjected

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

end BPSW.TestProjected
end

/- Adapted from BPSW.TestPure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.JointBernoulli Real
open BPSW.TestCoupling BPSW.TestExceptional BPSW.TestConcentration

namespace BPSW.TestPure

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

end BPSW.TestPure
end

/- Adapted from BPSW.WordLabels in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open BPSW.TestSpectrum

namespace BPSW.WordLabels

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

end BPSW.WordLabels
end

/- Adapted from BPSW.OrderWeights in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OrderWeights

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

end BPSW.OrderWeights
end

/- Adapted from BPSW.OrderVector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OrderVector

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

end BPSW.OrderVector
end

/- Adapted from BPSW.OrderRatio in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OrderRatio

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

end BPSW.OrderRatio
end

/- Adapted from BPSW.OrderSurvive in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OrderSurvive

variable {ι : Type*} {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

theorem power (I F B : Finset ι) (x y : ∀ i, G i) (j L X : ℕ)
    (hX : 0 < X)
    (hx : ∀ i ∈ I, Nat.card (G i) ≤ X)
    (hf : ∀ i ∈ I, i ∈ F → orderOf (x i) ≤ L)
    (hy : ∀ i ∈ I, i ∉ F → i ∉ B → y i = 1) :
    (∏ i ∈ I, orderOf (x i)) ≤
      L ^ (I ∩ F).card * X ^ (I ∩ B).card *
        (∏ i ∈ I, Nat.gcd (Nat.card (G i)) j) *
        X ^ (I.filter fun i => (x i / y i) ^ j ≠ 1).card := by
  let g (i : ι) := Nat.gcd (Nat.card (G i)) j
  have pos (i : ι) : 1 ≤ g i := Nat.gcd_pos_of_pos_left j Nat.card_pos
  have point (i) (hi : i ∈ I) : orderOf (x i) ≤
      (if i ∈ F then L else 1) * (if i ∈ B then X else 1) * g i *
        (if (x i / y i) ^ j ≠ 1 then X else 1) := by
    have cap : orderOf (x i) ≤ X :=
      (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (x i))).trans (hx i hi)
    have h1 : 1 ≤ (if i ∈ B then X else 1) := by split <;> omega
    have h2 : 1 ≤ (if (x i / y i) ^ j ≠ 1 then X else 1) := by split <;> omega
    by_cases h : i ∈ F
    · rw [if_pos h]
      simpa only [one_mul, mul_one] using
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hf i hi h) h1) (pos i)) h2
    rw [if_neg h, one_mul]
    by_cases h' : i ∈ B
    · rw [if_pos h']
      simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul cap (pos i)) h2
    rw [if_neg h', one_mul, hy i hi h h', div_one]
    by_cases he : x i ^ j = 1
    · rw [if_neg (not_not.mpr he), mul_one]
      exact Nat.le_of_dvd (pos i)
        (Nat.dvd_gcd (orderOf_dvd_natCard _) (orderOf_dvd_iff_pow_eq_one.mpr he))
    · rw [if_pos he]
      simpa only [one_mul] using Nat.mul_le_mul (pos i) cap
  have hh := Finset.prod_le_prod' point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_filter, ← Finset.prod_filter, ← Finset.prod_filter,
    Finset.prod_const, Finset.prod_const, Finset.prod_const] at hh
  simpa only [Finset.filter_mem_eq_inter, g] using hh

theorem survivors (I F B : Finset ι) (x y : ∀ i, G i) (j L X l : ℕ)
    (hX : 0 < X)
    (hx : ∀ i ∈ I, Nat.card (G i) ≤ X)
    (hf : ∀ i ∈ I, i ∈ F → orderOf (x i) ≤ L)
    (hy : ∀ i ∈ I, i ∉ F → i ∉ B → y i = 1)
    (hgap : L ^ (I ∩ F).card * X ^ (I ∩ B).card *
        (∏ i ∈ I, Nat.gcd (Nat.card (G i)) j) * X ^ l <
      ∏ i ∈ I, orderOf (x i)) :
    l < (I.filter fun i => (x i / y i) ^ j ≠ 1).card := by
  by_contra! h
  exact hgap.not_ge ((power I F B x y j L X hX hx hf hy).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX h)))

end BPSW.OrderSurvive
end

/- Adapted from BPSW.WordPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower

namespace BPSW.WordPower

abbrev C (p : ℕ) := AddChar (Additive (ZMod p)ˣ) ℂ

theorem card (p : ℕ) (hp : p.Prime) : Nat.card (C p) = p - 1 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  unfold C
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_congr
    (Additive.ofMul : (ZMod p)ˣ ≃ Additive (ZMod p)ˣ).symm,
    ZMod.card_units_eq_totient, Nat.totient_prime hp]

theorem many (S a b F : Finset ℕ) (hS : Primes S) (ha : a ∪ F ⊆ S)
    (u v : Word) (hv : ∀ p ∉ b ∪ F, v p = 1)
    {X L : ℕ} (hX : 0 < X) (hL : 0 < L)
    (hs : ∀ p ∈ S, p ≤ X)
    (hf : ∀ p ∈ F, orderOf (u p) ≤ L)
    (j e : ℕ)
    (hgap : L ^ F.card * X ^ (a ∩ b).card * (∏ p ∈ a ∪ F, Nat.gcd (p - 1) j) *
        X ^ e < ∏ p ∈ a ∪ F, orderOf (u p)) :
    e < (active S (u / v) j).card := by
  letI : ∀ p, Fintype (C p) := fun _ => Fintype.ofFinite _
  have sub : (a ∪ F) ∩ (b \ F) ⊆ a ∩ b := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp h2
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp h1).resolve_right hn,hb⟩
  have hc (p) (hp : p ∈ a ∪ F) : Nat.card (C p) ≤ X :=
    (card p (hS p (ha hp))).le.trans ((Nat.sub_le _ _).trans (hs _ (ha hp)))
  have ht : (∏ p ∈ a ∪ F, Nat.gcd (Nat.card (C p)) j) =
      ∏ p ∈ a ∪ F, Nat.gcd (p - 1) j :=
    Finset.prod_congr rfl fun p hp => by rw [card p (hS p (ha hp))]
  have hy (p) (_ : p ∈ a ∪ F) (hn : p ∉ F) (hb : p ∉ b \ F) : v p = 1 := by
    apply hv
    intro hp
    exact hb (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hp).resolve_right hn,hn⟩)
  have he := OrderSurvive.survivors (G := C) (a ∪ F) F (b \ F) u v j L X e hX hc
    (fun p _ hp => hf p hp) hy
  have hdec : (fun a b : ℕ => Classical.propDecidable (a = b) : DecidableEq ℕ) =
      instDecidableEqNat := Subsingleton.elim _ _
  rw [hdec] at he
  refine lt_of_lt_of_le (he ?_) (Finset.card_le_card (Finset.filter_subset_filter _ ha))
  rw [ht]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.pow_le_pow_right hL (Finset.card_le_card Finset.inter_subset_right))
      (Nat.pow_le_pow_right hX (Finset.card_le_card sub))))) hgap

theorem subset (S a b F : Finset ℕ) (u v : Word)
    (hu : ∀ p ∉ a ∪ F, u p = 1) (hv : ∀ p ∉ b ∪ F, v p = 1)
    (he : ∀ p ∈ F, u p = v p) (j : ℕ) :
    active S (u / v) j ⊆ a ∪ b := by
  intro p hp
  by_contra hn
  have eq : u p = v p := by
    by_cases h : p ∈ F
    · exact he p h
    · obtain ⟨hna,hnb⟩ := Finset.notMem_union.mp hn
      rw [hu p (by simp [hna,h]), hv p (by simp [hnb,h])]
  exact (Finset.mem_filter.mp hp).2 (by simp [Pi.div_apply, eq])

theorem span (S T : Finset ℕ) {w X e k : ℕ} (hsub : T ⊆ S)
    (hw : 0 < w) (hX : 0 < X) (hS : ∀ p ∈ S, w ≤ p ∧ p ≤ X)
    (hlo : e < T.card) (hhi : T.card ≤ k) :
    w ^ (e+1) ≤ modulus T ∧ modulus T ≤ X ^ k := by
  constructor
  · calc
      _ ≤ w ^ T.card := Nat.pow_le_pow_right hw hlo
      _ = ∏ _p ∈ T, w := by simp
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (hS p (hsub hp)).1
  · calc
      _ ≤ ∏ _p ∈ T, X := Finset.prod_le_prod' fun p hp => (hS p (hsub hp)).2
      _ = X ^ T.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right hX hhi

end BPSW.WordPower
end

/- Adapted from BPSW.WordRatio in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional

namespace BPSW.WordRatio

variable {ι β : Type*} {M : Finset β}

theorem order_le (a b F : Finset ℕ) (u v : Word)
    (hu : ∀ p ∉ a ∪ F, u p = 1) (hv : ∀ p ∉ b ∪ F, v p = 1) :
    (∏ p ∈ a ∪ b, orderOf ((u / v) p)) ≤
      (∏ p ∈ a ∪ F, orderOf (u p)) * (∏ p ∈ b ∪ F, orderOf (v p)) := by
  letI : ∀ p, Fintype (WordPower.C p) := fun _ => Fintype.ofFinite _
  have ext (I J : Finset ℕ) (z : Word) (hz : ∀ p ∉ J, z p = 1) :
      (∏ p ∈ I, orderOf (z p)) ≤ ∏ p ∈ J, orderOf (z p) := by
    calc
      _ = ∏ p ∈ I ∩ J, orderOf (z p) := by
        symm
        apply Finset.prod_subset Finset.inter_subset_left
        intro p hp hn
        rw [hz p (fun h => hn (Finset.mem_inter.mpr ⟨hp,h⟩)), orderOf_one]
      _ ≤ _ := Nat.le_of_dvd (Finset.prod_pos fun p _ => orderOf_pos (z p))
        (Finset.prod_dvd_prod_of_subset (I ∩ J) J (fun p => orderOf (z p)) Finset.inter_subset_right)
  exact (OrderRatio.ratio_le (G := WordPower.C) (a ∪ b) u v).trans
    (Nat.mul_le_mul (ext _ _ _ hu) (ext _ _ _ hv))

theorem off (a b F : Finset ℕ) (u v : Word)
    (hu : ∀ p ∉ a ∪ F, u p = 1) (hv : ∀ p ∉ b ∪ F, v p = 1)
    (he : ∀ p ∈ F, u p = v p) :
    ∀ p ∉ a ∪ b, (u / v) p = 1 := by
  intro p hp
  rw [Pi.div_apply, div_eq_one]
  by_cases h : p ∈ F
  · exact he p h
  · obtain ⟨hna,hnb⟩ := Finset.notMem_union.mp hp
    rw [hu p (by simp [hna,h]), hv p (by simp [hnb,h])]

theorem near (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (x y : Word) (t r : ι → ℂ) (hr : ∀ i, ‖r i‖ = 1) (i : ι) :
    ‖readWord l u (t / r) (x / y) i - 1‖ ≤
      ‖readWord l u t x i - 1‖ + ‖readWord l u r y i - 1‖ := by
  have hn : ‖readWord l u r y i‖ = 1 := by
    unfold readWord
    rw [norm_mul, hr, one_mul, norm_prod]
    exact Finset.prod_eq_one fun p _ => (y p).norm_apply _
  have hne := norm_ne_zero_iff.mp (by rw [hn]; norm_num : ‖readWord l u r y i‖ ≠ 0)
  have he : readWord l u (t / r) (x / y) i =
      readWord l u t x i / readWord l u r y i := by
    unfold readWord
    simp only [Pi.div_apply, AddChar.div_apply, AddChar.map_neg_eq_inv, ← div_eq_mul_inv, Finset.prod_div_distrib, div_mul_div_comm]
  rw [he, div_sub_one hne, norm_div, hn, div_one]
  simpa only [norm_sub_rev (1 : ℂ)] using
    norm_sub_le_norm_sub_add_norm_sub (readWord l u t x i) 1 (readWord l u r y i)

end BPSW.WordRatio
end

/- Adapted from BPSW.LocalVector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.LocalPrescription BPSW.NegFifteenSupport

namespace BPSW.LocalVector

theorem cyclic (U : Type) [CommGroup U] [Fintype U] [IsCyclic U] :
    IsCyclic (AddChar (Additive U) ℂ) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := U)
  let eval : AddChar (Additive U) ℂ →* ℂ :=
    { toFun := fun χ => χ (Additive.ofMul g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply isCyclic_of_injective_ringHom eval
  intro χ ψ h
  apply DFunLike.ext
  intro u
  let f : U →* ℂ := χ.toMonoidHom
  let d : U →* ℂ := ψ.toMonoidHom
  change f u.toMul = d u.toMul
  obtain ⟨n,hn⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg u.toMul)
  change g ^ n = u.toMul at hn
  rw [← hn, map_pow, map_pow]
  exact congrArg (fun z : ℂ => z ^ n) h

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {Q : ℕ}

theorem injective (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) :
    Function.Injective (fun ν : NegFifteenClass.Char Q => fun i => localChar ρ i ν) := by
  intro ν μ he
  apply DFunLike.ext
  intro u
  let f : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
  let d : (ZMod Q)ˣ →* ℂ := μ.toMonoidHom
  change f u.toMul = d u.toMul
  obtain ⟨x,hx⟩ := ρ.surjective u.toMul
  rw [← hx, ← Finset.univ_prod_mulSingle x, map_prod, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact DFunLike.congr_fun (congrFun he i) (Additive.ofMul (x i))

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

theorem count (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (S : Finset (NegFifteenClass.Char Q)) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ ν ∈ S, (mass ρ ν : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ Fintype.card ι := by
  let f (ν : NegFifteenClass.Char Q) := fun i => localChar ρ i ν
  letI : ∀ i, IsCyclic (AddChar (Additive (G i)) ℂ) := fun i => cyclic (G i)
  rw [← Finset.card_image_of_injective S (show Function.Injective f from injective ρ)]
  apply OrderVector.count _ hL
  intro z hz
  obtain ⟨ν,hν,rfl⟩ := Finset.mem_image.mp hz
  exact hs ν hν

end BPSW.LocalVector
end

/- Adapted from BPSW.WordCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt

namespace BPSW.WordCount

private theorem cyclic_at {I : Finset ℕ} (hI : Primes I) (i : I) :
    IsCyclic (AddChar (Additive (ZMod i.val)ˣ) ℂ) := by
  letI : Fact i.val.Prime := ⟨hI _ i.property⟩
  exact LocalVector.cyclic ((ZMod i.val)ˣ)

private theorem restriction_injOn (I : Finset ℕ) (S : Finset Word)
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) :
    Set.InjOn (fun (z : Word) (i : I) => z i.val) (↑S : Set Word) := by
  intro x hx y hy he
  funext i
  by_cases hi : i ∈ I
  · exact congrFun he ⟨i, hi⟩
  · rw [off x hx i hi, off y hy i hi]

theorem sparse (I : Finset ℕ) (hI : Primes I) (S : Finset Word)
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ S, (↑(∏ i ∈ I, orderOf (z i)) : ℝ) ≤ L) :
    (S.card : ℝ) ≤ L ^ 3 * 2 ^ I.card := by
  letI : ∀ i : I, NeZero i.val := fun i => ⟨(hI _ i.property).ne_zero⟩
  letI : ∀ i : I, IsCyclic (AddChar (Additive (ZMod i.val)ˣ) ℂ) := cyclic_at hI
  let f (z : Word) (i : I) := z i.val
  have hb : ∀ z ∈ S.image f, (↑(∏ i, orderOf (z i)) : ℝ) ≤ L := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hh := h x hx
    rw [← Finset.prod_coe_sort I (fun i => orderOf (x i))] at hh
    exact hh
  have hh := OrderVector.count _ hL hb
  rwa [Finset.card_image_of_injOn (restriction_injOn I S off), Fintype.card_coe] at hh

theorem records (I : Finset ℕ) (hI : Primes I) (S : Finset Word)
    (off : ∀ z ∈ S, ∀ i ∉ I, z i = 1) (L : ℕ)
    (h : ∀ z ∈ S, ∀ i ∈ I, orderOf (z i) ≤ L) :
    S.card ≤ (L ^ 2) ^ I.card := by
  letI : ∀ i : I, NeZero i.val := fun i => ⟨(hI _ i.property).ne_zero⟩
  letI : ∀ i : I, IsCyclic (AddChar (Additive (ZMod i.val)ˣ) ℂ) := cyclic_at hI
  let f (z : Word) (i : I) := z i.val
  have hb : ∀ z ∈ S.image f, ∀ i, orderOf (z i) ≤ L := by
    intro z hz i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact h x hx _ i.property
  have hh := OrderVector.records _ L hb
  rwa [Finset.card_image_of_injOn (restriction_injOn I S off), Fintype.card_coe] at hh

end BPSW.WordCount
end

/- Adapted from BPSW.WordPool in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional

namespace BPSW.WordPool

variable {ι β δ : Type*} {M : Finset β} {s : ℕ}

structure Pair (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (a b : Finset ℕ) (X L q e : ℕ) (H : ℝ)
    (v : Fin s → ι) where
  F : Finset ℕ
  sub : F ⊆ l.S
  d : δ
  d' : δ
  x : Word
  y : Word
  first : ∀ p ∉ a ∪ F, x p = 1
  second : ∀ p ∉ b ∪ F, y p = 1
  same : ∀ p ∈ F, x p = y p
  low : ∀ p ∈ F, orderOf (x p) ≤ L
  cap : (↑(∏ p ∈ a ∪ F, orderOf (x p)) : ℝ) ≤ H
  cap' : (↑(∏ p ∈ b ∪ F, orderOf (y p)) : ℝ) ≤ H
  gap : ∀ j : ℕ, 0 < j → j < q →
    L ^ F.card * X ^ (a ∩ b).card * (∏ p ∈ a ∪ F, Nat.gcd (p - 1) j) *
      X ^ e < ∏ p ∈ a ∪ F, orderOf (x p)
  hit : ∀ k, (q : ℝ) * ‖readWord l u (t d) x (v k) - 1‖ ≤ 1 / 40
  hit' : ∀ k, (q : ℝ) * ‖readWord l u (t d') y (v k) - 1‖ ≤ 1 / 40

variable [Fintype δ] [Div δ]

theorem build (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (ht : ∀ d i, ‖t d i‖ = 1)
    (hdiv : ∀ i j, t (i / j) = t i / t j)
    (A B : Finset β) (a b : Finset ℕ) (hab : a ∪ b ⊆ l.S)
    (htags : ∀ p ∈ a ∪ b, l.tag p ∈ A ∪ B)
    {w X L q e k : ℕ} (hw : 0 < w) (hX : 0 < X) (hL : 0 < L)
    (hs : ∀ p ∈ l.S, w ≤ p ∧ p ≤ X)
    {H : ℝ} (hH : 0 ≤ H) (T : Finset (Fin s → ι))
    (pairs : ∀ v ∈ T, Nonempty (Pair l u t a b X L q e H v))
    (hsize : T.Nonempty → (a ∪ b).card ≤ k) :
    TestPure.pool l u t q (↑(w ^ (e + 1) : ℕ)) (↑(X ^ k : ℕ))
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ k)) A B T := by
  let f (v : T) := Classical.choice (pairs v.val v.property)
  let z (v : T) := (f v).x / (f v).y
  let y (v : T) := ((f v).d / (f v).d', z v)
  let W := Finset.univ.image y
  let Z := Finset.univ.image z
  have hoff : ∀ χ ∈ Z, ∀ i ∉ a ∪ b, χ i = 1 := by
    intro χ hχ
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hχ
    exact WordRatio.off a b (f v).F _ _ (f v).first (f v).second (f v).same
  have hz : (Z.card : ℝ) ≤ (H ^ 2) ^ 3 * (2 : ℝ) ^ k := by
    rcases T.eq_empty_or_nonempty with hem | hn
    · have he : Z = ∅ := by
        ext χ
        constructor
        · intro hm
          obtain ⟨v,_,_⟩ := Finset.mem_image.mp hm
          have hv : v.val ∈ T := v.property
          exact (Finset.notMem_empty _ (show v.val ∈ (∅ : Finset (Fin s → ι)) from by simpa only [hem] using hv)).elim
        · simp
      rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
    have hc : ∀ χ ∈ Z, (↑(∏ i ∈ a ∪ b, orderOf (χ i)) : ℝ) ≤ H ^ 2 := by
      intro χ hχ
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hχ
      have hh := Nat.cast_le (α := ℝ) |>.mpr
        (WordRatio.order_le a b (f v).F _ _ (f v).first (f v).second)
      rw [Nat.cast_mul] at hh
      rw [sq]
      exact hh.trans (mul_le_mul (f v).cap (f v).cap' (by positivity) hH)
    exact (WordCount.sparse _ (fun p hp => l.prime p (hab hp)) Z hoff (sq_nonneg _) hc).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hsize hn)) (by positivity))
  refine ⟨W, ?_, ?_, ?_⟩
  · have sub : W ⊆ Finset.univ ×ˢ Z := by
      intro g hg
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem z hv⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_product, Finset.card_univ] at hc
    exact (show (W.card : ℝ) ≤ Fintype.card δ * (Z.card : ℝ) by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))
  · intro g hg j hj hjq
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hg
    have sub : active l.S (z v) j ⊆ a ∪ b :=
      WordPower.subset _ a b (f v).F _ _ (f v).first (f v).second (f v).same j
    have hlo := WordPower.many l.S a b (f v).F l.prime
      (Finset.union_subset (Finset.subset_union_left.trans hab) (f v).sub)
      (f v).x (f v).y (f v).second hX hL (fun p hp => (hs p hp).2)
      (f v).low j e ((f v).gap j hj hjq)
    have hhi := (Finset.card_le_card sub).trans (hsize ⟨v.val,v.property⟩)
    obtain ⟨h₁,h₂⟩ := WordPower.span l.S (active l.S (z v) j) (sub.trans hab) hw hX hs hlo hhi
    exact ⟨fun p hp => htags p (sub hp), Nat.cast_le.mpr h₁, Nat.cast_le.mpr h₂⟩
  · intro v hv
    let i : T := ⟨v,hv⟩
    refine ⟨y i,Finset.mem_image_of_mem y (Finset.mem_univ _),1,?_⟩
    intro k
    change (q : ℝ) * ‖readWord l u (t ((f i).d / (f i).d')) ((f i).x / (f i).y) (v k) - 1‖ ≤ _
    rw [hdiv]
    refine (mul_le_mul_of_nonneg_left (WordRatio.near _ _ _ _ _ _ (ht _) _) (Nat.cast_nonneg q)).trans ?_
    rw [mul_add]
    exact (add_le_add ((f i).hit k) ((f i).hit' k)).trans (by norm_num)

end BPSW.WordPool
end

/- Adapted from BPSW.WordDraw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional BPSW.WordLabels
open BPSW.TestPacking BPSW.TestCoupling BPSW.TestForcing

namespace BPSW.WordDraw

variable {ι β δ : Type*} [Fintype ι] {M : Finset β} {s : ℕ}

noncomputable def record (F : Finset ℕ) (z : Word) : Word :=
  fun p => if p ∈ F then z p else 1

structure Witness (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (labels : ι → Finset β)
    (A : Finset β → Finset ι) (E : Finset (Finset β))
    (X L q e k h n : ℕ) (H : ℝ) where
  d : Finset β → δ
  z : Finset β → Word
  size : ∀ a ∈ E, (high l a).card ≤ k
  off : ∀ a ∈ E, ∀ p ∉ high l a, z a p = 1
  low : ∀ a ∈ E, ∀ i ∈ A a, ∀ p ∈ high l (labels i), orderOf (z a p) ≤ L
  cap : ∀ a ∈ E, (↑(∏ p ∈ high l a, orderOf (z a p)) : ℝ) ≤ H
  gap : ∀ a ∈ E, ∀ j : ℕ, 0 < j → j < q →
    L ^ n * X ^ h * (∏ p ∈ high l a, Nat.gcd (p - 1) j) * X ^ e <
      ∏ p ∈ high l a, orderOf (z a p)
  hit : ∀ a ∈ E, ∀ i ∈ A a, (q : ℝ) * ‖readWord l u (t (d a)) (z a) i - 1‖ ≤ 1 / 40

variable {l : Labels M} {u : ∀ p : ℕ, ι → (ZMod p)ˣ}
    {t : δ → ι → ℂ} {labels : ι → Finset β}
    {A : Finset β → Finset ι} {E : Finset (Finset β)}
    {X L q e k h n : ℕ} {H : ℝ}

noncomputable def key (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (a : Finset β) : Word :=
  record (high l (required labels v)) (W.z (a ∪ required labels v))

theorem forced_low (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (a : Finset β) (ha : a ∈ completions M labels E A v) :
    ∀ p ∈ high l (required labels v), orderOf (W.z (a ∪ required labels v) p) ≤ L := by
  intro p hp
  obtain ⟨_,hea,htu⟩ := Finset.mem_filter.mp ha
  obtain ⟨hs,hi⟩ := (mem_high l).mp hp
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact W.low _ hea _ ((Finset.mem_filter.mp htu).2.1 j) p ((mem_high l).mpr ⟨hs,hj⟩)

theorem keys (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (hL : 0 < L)
    (hn : (high l (required labels v)).card ≤ n) :
    ((completions M labels E A v).image (key W v)).card ≤ (L ^ 2) ^ n := by
  refine le_trans ?_ (Nat.pow_le_pow_right (pow_pos hL 2) hn)
  apply WordCount.records _ (fun p hp => l.prime p (high_subset l _ hp))
  · intro z hz p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    simp [key,record,hp]
  · intro z hz p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    simpa [key,record,hp] using forced_low W v a ha p hp

theorem pair (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (hL : 0 < L) (hX : 0 < X)
    (hn : (high l (required labels v)).card ≤ n)
    (a b : Finset β) (ha : a ∈ completions M labels E A v)
    (hb : b ∈ completions M labels E A v) (he : key W v a = key W v b)
    (hh : (high l a ∩ high l b).card ≤ h) :
    Nonempty (WordPool.Pair l u t (high l a) (high l b) X L q e H v) := by
  let F := high l (required labels v)
  let a' := a ∪ required labels v
  let b' := b ∪ required labels v
  obtain ⟨_,hea,hta⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,heb,htb⟩ := Finset.mem_filter.mp hb
  refine ⟨⟨F,high_subset _ _,W.d a',W.d b',W.z a',W.z b',?_,?_,?_,
    forced_low W v a ha,?_,?_,?_,?_,?_⟩⟩
  · simpa only [a',F,high_union] using W.off _ hea
  · simpa only [b',F,high_union] using W.off _ heb
  · intro p hp
    have hh' := congrFun he p
    unfold F at hp
    simpa [key,record,hp] using hh'
  · simpa only [a',F,high_union] using W.cap _ hea
  · simpa only [b',F,high_union] using W.cap _ heb
  · intro j hj hjq
    have hg := W.gap _ hea j hj hjq
    rw [high_union] at hg
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right hL hn) (Nat.pow_le_pow_right hX hh)))) hg
  · exact fun i => W.hit _ hea _ ((Finset.mem_filter.mp hta).2.1 i)
  · exact fun i => W.hit _ heb _ ((Finset.mem_filter.mp htb).2.1 i)

end BPSW.WordDraw
end

/- Adapted from BPSW.WordCut in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimitiveCrt BPSW.TestSpectrum BPSW.WordLabels

namespace BPSW.WordCut

theorem card_large (I : Finset ℕ) (z : Word) {L m : ℕ} (hL : 0 < L)
    (hprod : (∏ p ∈ I, orderOf (z p)) < L ^ (m + 1)) :
    (I.filter fun p => L < orderOf (z p)).card ≤ m := by
  let T := I.filter fun p => L < orderOf (z p)
  have hLower : L ^ T.card ≤ ∏ p ∈ T, orderOf (z p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    exact (Finset.mem_filter.mp hp).2.le
  have hUpper : (∏ p ∈ T, orderOf (z p)) ≤ ∏ p ∈ I, orderOf (z p) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p _ _ => orderOf_pos (z p))
  by_contra! hTooMany
  exact (not_le_of_gt hprod)
    ((Nat.pow_le_pow_right hL (Nat.succ_le_of_lt hTooMany)).trans (hLower.trans hUpper))

variable {ι β : Type*} {M : Finset β}

theorem card_low (l : Labels M) (a : Finset β) (z : Word) (B : Finset ι)
    (labels : ι → Finset β) {L m D : ℕ}
    (hsub : ∀ i ∈ B, labels i ⊆ a)
    (hdeg : ∀ r ∈ a, (B.filter fun i => r ∈ labels i).card ≤ D)
    (hLarge : ((high l a).filter fun p => L < orderOf (z p)).card ≤ m) :
    B.card ≤ (B.filter fun i => ∀ p ∈ high l (labels i), orderOf (z p) ≤ L).card +
      m * D := by
  let T := (high l a).filter fun p => L < orderOf (z p)
  let low (i : ι) := ∀ p ∈ high l (labels i), orderOf (z p) ≤ L
  let hit (p : ℕ) := B.filter fun i => l.tag p ∈ labels i
  have hCover : B.filter (fun i => ¬low i) ⊆ T.biUnion hit := by
    intro i hi
    obtain ⟨hiB, hBad⟩ := Finset.mem_filter.mp hi
    have hex : ∃ p ∈ high l (labels i), L < orderOf (z p) := by
      by_contra! hn
      exact hBad hn
    obtain ⟨p, hp, hgt⟩ := hex
    have hpT : p ∈ T := Finset.mem_filter.mpr ⟨high_mono l (hsub i hiB) hp, hgt⟩
    exact Finset.mem_biUnion.mpr
      ⟨p, hpT, Finset.mem_filter.mpr ⟨hiB, ((mem_high l).mp hp).2⟩⟩
  have hDegree (p : ℕ) (hp : p ∈ T) : (hit p).card ≤ D :=
    hdeg _ ((mem_high l).mp (Finset.mem_filter.mp hp).1).2
  have hLoss : (B.filter (fun i => ¬low i)).card ≤ m * D :=
    ((Finset.card_le_card hCover).trans
      (Finset.card_biUnion_le_card_mul T hit D hDegree)).trans (Nat.mul_le_mul_right D hLarge)
  rw [← Finset.card_filter_add_card_filter_not (s := B) low]
  exact Nat.add_le_add_left hLoss _

theorem card_low_of_product_lt (l : Labels M) (a : Finset β) (z : Word) (B : Finset ι)
    (labels : ι → Finset β) {L m D : ℕ} (hL : 0 < L)
    (hprod : (∏ p ∈ high l a, orderOf (z p)) < L ^ (m + 1))
    (hsub : ∀ i ∈ B, labels i ⊆ a)
    (hdeg : ∀ r ∈ a, (B.filter fun i => r ∈ labels i).card ≤ D) :
    B.card ≤ (B.filter fun i => ∀ p ∈ high l (labels i), orderOf (z p) ≤ L).card +
      m * D :=
  card_low l a z B labels hsub hdeg (card_large _ z hL hprod)

theorem card_required (l : Labels M) (labels : ι → Finset β) {s d : ℕ}
    (v : Fin s → ι) (hlabels : ∀ j, (high l (labels (v j))).card ≤ d) :
    (high l (TestForcing.required labels v)).card ≤ s * d := by
  have he : high l (TestForcing.required labels v) =
      Finset.univ.biUnion (fun j => high l (labels (v j))) := by
    ext p
    simp only [mem_high, TestForcing.required, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hS, j, hj⟩
      exact ⟨j, hS, hj⟩
    · rintro ⟨j, hS, hj⟩
      exact ⟨hS, j, hj⟩
  rw [he]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul Finset.univ (fun j => high l (labels (v j))) d
      (fun j _ => hlabels j)

end BPSW.WordCut
end

/- Adapted from BPSW.WordRare in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower
open BPSW.TestSpectrum BPSW.TestExceptional BPSW.WordLabels
open BPSW.TestPacking BPSW.TestCoupling BPSW.TestForcing BPSW.WordDraw
open BPSW.TestConcentration BPSW.JointBernoulli Real

namespace BPSW.WordRare

variable {ι β δ : Type*} [Fintype ι] {M : Finset β} {s : ℕ}
    {l : Labels M} {u : ∀ p : ℕ, ι → (ZMod p)ˣ}
    {t : δ → ι → ℂ} {labels : ι → Finset β}
    {A : Finset β → Finset ι} {E : Finset (Finset β)}
    {X L q e k h n w : ℕ} {H : ℝ}

private theorem agree_elim {τ α γ : Type*} [Fintype τ] {C : τ → Finset α}
    {r : τ → α → γ} {a b : α} {v : τ} (h : v ∈ agree C r a b) :
    a ∈ C v ∧ b ∈ C v ∧ r v a = r v b := (Finset.mem_filter.mp h).2

private theorem cap (W : Witness l u t labels A E X L q e k h n H)
    (v : Fin s → ι) (a : Finset β) (ha : a ∈ completions M labels E A v) :
    (high l a).card ≤ k :=
  (Finset.card_le_card ((high_mono l) (show a ⊆ a ∪ required labels v from Finset.subset_union_left))).trans (W.size _ (Finset.mem_filter.mp ha).2.1)

variable [Fintype δ] [Div δ]

theorem pools (W : Witness l u t labels A E X L q e k h n H)
    (ht : ∀ d i, ‖t d i‖ = 1) (hdiv : ∀ i j, t (i / j) = t i / t j)
    (hw : 0 < w) (hX : 0 < X) (hL : 0 < L) (hH : 0 ≤ H)
    (hs : ∀ p ∈ l.S, w ≤ p ∧ p ≤ X)
    (hn : ∀ v : Fin s → ι, (high l (required labels v)).card ≤ n)
    (a b : Finset β)
    (hbad : ¬ ((a ∩ l.S.image l.tag).card ≤ k ∧ h + 1 ≤ ((a ∩ l.S.image l.tag) ∩ b).card)) :
    TestPure.pool l u t q (↑(w ^ (e + 1) : ℕ)) (↑(X ^ (k + k) : ℕ))
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ (k + k))) a b
      (matched M labels E A (key W (s := s)) a b) := by
  have sub := Finset.union_subset (high_subset l a) (high_subset l b)
  have tags (p) (hp : p ∈ high l a ∪ high l b) : l.tag p ∈ a ∪ b := by
    rw [← high_union] at hp
    exact ((mem_high l).mp hp).2
  apply WordPool.build l u t ht hdiv a b (high l a) (high l b) sub tags hw hX hL hs hH
  · intro v hv
    obtain ⟨ha,hb,he⟩ := agree_elim hv
    have hka := cap W v a ha
    rw [← card_high l a, ← card_high_inter l a b] at hbad
    exact pair W v hL hX (hn v) a b ha hb he
      (Nat.le_of_not_gt fun h' => hbad ⟨hka,h'⟩)
  · rintro ⟨v,hv⟩
    obtain ⟨ha,hb,_⟩ := agree_elim hv
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (cap W v a ha) (cap W v b hb))

variable {κ : Type*} [Fintype κ] [Nonempty ι] {p : β → ℝ} {ρ R : ℝ}

theorem rare (P : Packed M p labels E A (s + 1) ρ R)
    (W : Witness l u t labels A E X L q e k h n H)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (ht : ∀ d i, ‖t d i‖ = 1) (hdiv : ∀ i j, t (i / j) = t i / t j)
    (hw : 0 < w) (hX : 0 < X) (hL : 0 < L) (hH : 0 ≤ H)
    (hs : ∀ r ∈ l.S, w ≤ r ∧ r ≤ X)
    (hn : ∀ v : Fin (s + 1) → ι, (high l (required labels v)).card ≤ n)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ X) (hpop : 93 * log X ≤ 100 * log (Fintype.card ι))
    (hu : ∀ r ∈ l.S, ∀ i, (u r i : ZMod r) = b i)
    (hq : 0 < q) (hmax : 1000 * log q ≤ log X)
    (v : κ → Window X) (hwin : ∀ i, (↑(w ^ (e + 1) : ℕ) : ℝ) ≤ (v i).F)
    (hcover : ∀ m : ℝ, ↑(w ^ (e + 1) : ℕ) ≤ m → m ≤ ↑(X ^ (k + k) : ℕ) →
      ∃ i, (v i).F ≤ m ∧ m ≤ 2 * (v i).F)
    {η : ℝ} (hη : 0 ≤ η) (hi : ∀ i ∈ l.S.image l.tag, p i ≤ η) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤ 8 ^ (2 * (s + 1)) * (↑((L ^ 2) ^ n : ℕ) : ℝ) *
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ (k + k)) * (4 / (q : ℝ)) ^ s +
      (2 ^ k * η ^ (h + 1) + (Fintype.card δ : ℝ) * (q * (Fintype.card κ : ℝ)) *
        (↑(w ^ (e + 1) : ℕ) : ℝ) ^ (-68 / 100 : ℝ))) := by
  let V (v : Fin (s + 1) → ι) := (completions M labels E A v).image (key W v)
  exact TestPure.rare P hR hρ hrate (key W) V
    (fun v _ ha => Finset.mem_image_of_mem (key W v) ha) (Nat.cast_nonneg _)
    (fun v => Nat.cast_le.mpr (keys W v hL (hn v))) l hsmall b hinj hprime hx hpop
    u hu t ht hq hmax (by positivity : 0 < (↑(w ^ (e + 1) : ℕ) : ℝ)) v hwin
    hcover hη (by positivity) hi k (h + 1)
    (fun a _ b _ => pools W ht hdiv hw hX hL hH hs hn a b)

end BPSW.WordRare
end

/- Adapted from BPSW.TestRms in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.JointBernoulli BPSW.TestPacking BPSW.TestConcentration

namespace BPSW.TestRms

variable {ι β : Type*}

noncomputable def core (B : Finset ι) (z : ι → ℂ) (w : ℂ) (q : ℕ) :=
  B.filter (fun i => (q : ℝ) * ‖z i - w‖ ≤ 1 / 20)

theorem loss {B C : Finset ι} (hBC : B ⊆ C) (z : ι → ℂ) (w : ℂ) (q : ℕ) :
    (B.card : ℝ) ≤ (core B z w q).card +
      400 * (q : ℝ) ^ 2 * ∑ i ∈ C, ‖z i - w‖ ^ 2 := by
  let V := B \ core B z w q
  have sub : V ⊆ C := Finset.sdiff_subset.trans hBC
  have h : (V.card : ℝ) ≤ 400 * (q : ℝ) ^ 2 * ∑ i ∈ C, ‖z i - w‖ ^ 2 := by
    calc
      _ = ∑ _ ∈ V, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ V, 400 * (q : ℝ) ^ 2 * ‖z i - w‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
        have hbad : 1 / 20 ≤ (q : ℝ) * ‖z i - w‖ :=
          le_of_not_ge (fun he => hn (Finset.mem_filter.mpr ⟨hb,he⟩))
        have hh := pow_le_pow_left₀ (by norm_num) hbad 2
        linarith only [hh]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  have hsize : V.card + (core B z w q).card = B.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [← hsize, Nat.cast_add, add_comm]
  exact add_le_add le_rfl h

variable [Fintype ι]

theorem rare (M : Finset β) (p : β → ℝ) (labels : ι → Finset β)
    (E : Finset (Finset β)) (B C : Finset β → Finset ι) (w : Finset β → ℂ)
    (hE : E ⊆ M.powerset) (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1)
    (hBC : ∀ a ∈ E, B a ⊆ C a)
    (hind : ∀ a ∈ E, ∀ i ∈ B a, labels i ⊆ a)
    {ρ R : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (hmarg : ∀ a ∈ E, ∀ i ∈ B a, (∏ r ∈ labels i, p r) = ρ)
    {D L : ℕ} (hD : ∀ a ∈ E, ∀ i ∈ B a, (labels i).card ≤ D)
    (hL : ∀ a ∈ E, ∀ r, ((B a).filter fun i => r ∈ labels i).card ≤ L)
    {s q : ℕ} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hq : 0 < q)
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (hsmall : ∀ a ∈ E, R + (↑(s + 1 : ℕ) : ℝ) * (1 + D * (L : ℝ)) +
        400 * (q : ℝ) ^ 2 * (∑ i ∈ C a, ‖z i - w a‖ ^ 2) ≤ (B a).card) :
    (∑ a ∈ E, bernoulliWeight M p a) * (q : ℝ) ^ s ≤ 8 * 32 ^ s := by
  let A (a : Finset β) := core (B a) z (w a) q
  have sub (a) : A a ⊆ B a := Finset.filter_subset _ _
  have pack : Packed M p labels E A (s + 1) ρ R := by
    refine ⟨hE, hp, fun a ha i hi => hind a ha i (sub a hi),
      fun a ha i hi => hmarg a ha i (sub a hi), ?_⟩
    intro a ha
    apply many (D := D) (L := L) _ _ (fun i hi => hD a ha i (sub a hi)) _ hR.le
    · exact le_of_add_le_add_right ((hsmall a ha).trans (loss (hBC a ha) z (w a) q))
    · intro r
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (sub a))).trans (hL a ha r)
  apply TestConcentration.rare pack hR hρ hrate z hz hq h
  exact fun a _ => ⟨w a, fun _ hi => (Finset.mem_filter.mp hi).2⟩

end BPSW.TestRms
end

/- Adapted from BPSW.WordTrim in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.PrimitiveCrt BPSW.TestSpectrum BPSW.TestExceptional
open BPSW.TestPacking BPSW.WordDraw BPSW.TestConcentration BPSW.WordLabels

namespace BPSW.WordTrim

variable {ι β δ : Type*} [Fintype ι] {M : Finset β} {s : ℕ}

structure Draw (l : Labels M) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (t : δ → ι → ℂ) (labels : ι → Finset β) (E : Finset (Finset β))
    (p : β → ℝ) (s X L q e k h m D d : ℕ) (H ρ R : ℝ) where
  B : Finset β → Finset ι
  C : Finset β → Finset ι
  z : Finset β → Word
  twist : Finset β → δ
  subset : E ⊆ M.powerset
  prob : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1
  induced : ∀ a ∈ E, ∀ i ∈ B a, labels i ⊆ a
  marginal : ∀ a ∈ E, ∀ i ∈ B a, (∏ r ∈ labels i, p r) = ρ
  width : ∀ i, (labels i).card ≤ d
  degree : ∀ a ∈ E, ∀ r, ((B a).filter fun i => r ∈ labels i).card ≤ D
  sub : ∀ a ∈ E, B a ⊆ C a
  size : ∀ a ∈ E, (high l a).card ≤ k
  off : ∀ a ∈ E, ∀ r ∉ high l a, z a r = 1
  cap : ∀ a ∈ E, (↑(∏ r ∈ high l a, orderOf (z a r)) : ℝ) ≤ H
  top : H < (L : ℝ) ^ (m+1)
  gap : ∀ a ∈ E, ∀ j : ℕ, 0 < j → j < q →
    L ^ (s*d) * X ^ h * (∏ r ∈ high l a, Nat.gcd (r - 1) j) * X ^ e <
      ∏ r ∈ high l a, orderOf (z a r)
  rms : ∀ a ∈ E, R + (s : ℝ) * (1 + d * (D : ℝ)) + (m : ℝ) * D +
    1600 * (q : ℝ) ^ 2 * (∑ i ∈ C a, ‖1 - readWord l u (t (twist a)) (z a) i‖ ^ 2) ≤
      (B a).card

variable {l : Labels M} {u : ∀ p : ℕ, ι → (ZMod p)ˣ}
    {t : δ → ι → ℂ} {labels : ι → Finset β} {E : Finset (Finset β)}
    {p : β → ℝ} {X L q e k h m D d : ℕ} {H ρ R : ℝ}

theorem trim (P : Draw l u t labels E p s X L q e k h m D d H ρ R)
    (hL : 0 < L) (hR : 0 ≤ R) :
    ∃ A, Packed M p labels E A s ρ R ∧
      Nonempty (Witness l u t labels A E X L q e k h (s*d) H) := by
  let V (a : Finset β) := (P.B a).filter fun i =>
    ∀ r ∈ high l (labels i), orderOf (P.z a r) ≤ L
  let f (a : Finset β) := readWord l u (t (P.twist a)) (P.z a)
  let A (a : Finset β) := TestRms.core (V a) (f a) 1 (2 * q)
  have vs (a) : V a ⊆ P.B a := Finset.filter_subset _ _
  have sub (a) : A a ⊆ P.B a := (Finset.filter_subset _ _).trans (vs a)
  refine ⟨A, ⟨P.subset,P.prob,fun a ha i hi => P.induced a ha i (sub a hi),
    fun a ha i hi => P.marginal a ha i (sub a hi),?_⟩,
    ⟨⟨P.twist,P.z,P.size,P.off,?_,P.cap,P.gap,?_⟩⟩⟩
  · intro a ha
    have hdeg (r) : ((A a).filter fun i => r ∈ labels i).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (sub a))).trans (P.degree a ha r)
    apply many _ _ (fun i _ => P.width i) hdeg hR
    have hl := TestRms.loss ((vs a).trans (P.sub a ha)) (f a) 1 (2 * q)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hl
    have hh := P.rms a ha
    have htop : (∏ r ∈ high l a, orderOf (P.z a r)) < L ^ (m+1) := by
      exact_mod_cast (P.cap a ha).trans_lt P.top
    have hb : (P.B a).card ≤ (V a).card + m * D := by
      exact WordCut.card_low_of_product_lt l a (P.z a) (P.B a) labels hL htop
        (P.induced a ha) (fun r _ => P.degree a ha r)
    have hb' : ((P.B a).card : ℝ) ≤ (V a).card + (m : ℝ) * D := by exact_mod_cast hb
    simp only [f, norm_sub_rev (1 : ℂ)] at hh hl
    unfold A
    unfold f
    linarith only [hb',hh,hl]
  · intro a _ i hi
    have hm : i ∈ V a := (Finset.mem_filter.mp hi).1
    exact (Finset.mem_filter.mp hm).2
  · intro a _ i hi
    have hh := (Finset.mem_filter.mp hi).2
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    unfold f at hh
    linarith only [hh]

variable [Fintype δ] [Div δ] [Nonempty ι] {w : ℕ}
open Real BPSW.JointBernoulli BPSW.TestForcing

theorem rare (P : Draw l u t labels E p (s + 1) X L q e k h m D d H ρ R)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hrate : ρ * Fintype.card ι ≤ 8 * R)
    (ht : ∀ d i, ‖t d i‖ = 1) (hdiv : ∀ i j, t (i / j) = t i / t j)
    (hw : 0 < w) (hX : 1 < X) (hL : 0 < L) (hH : 0 ≤ H)
    (hs : ∀ r ∈ l.S, w ≤ r ∧ r ≤ X)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    (hx : ∀ i, b i ≤ X) (hpop : 93 * log X ≤ 100 * log (Fintype.card ι))
    (hu : ∀ r ∈ l.S, ∀ i, (u r i : ZMod r) = b i)
    (hq : 0 < q) (hmax : 1000 * log q ≤ log X)
    (j : ℕ) {F : ℝ} (hf : F = ↑(w ^ (e + 1) : ℕ))
    (hlower : 100 * log 2 ≤ log F / 3) (hsep : 100 * log X ≤ log F)
    (hcap : 23 * log ((2 : ℝ) ^ j * F) / (10 * log X) + 1 ≤ (X : ℝ) ^ (1 / 200 : ℝ))
    (hbig : (↑(X ^ (k + k) : ℕ) : ℝ) ≤ 2 ^ j * F)

    {η : ℝ} (hη : 0 ≤ η) (hi : ∀ i ∈ l.S.image l.tag, p i ≤ η) :
    (∑ a ∈ E, bernoulliWeight M p a) ^ 2 ≤ 8 ^ (2 * (s + 1)) * (↑((L ^ 2) ^ ((s+1)*d) : ℕ) : ℝ) *
      (Fintype.card δ * ((H ^ 2) ^ 3 * (2 : ℝ) ^ (k + k)) * (4 / (q : ℝ)) ^ s +
      (2 ^ k * η ^ (h + 1) + (Fintype.card δ : ℝ) * (q * (↑(j+1 : ℕ) : ℝ)) *
        F ^ (-68 / 100 : ℝ))) := by
  obtain ⟨A,hP,⟨W⟩⟩ := trim P hL hR.le
  have hn (v : Fin (s + 1) → ι) : (high l (required labels v)).card ≤ (s + 1)*d :=
    WordCut.card_required l labels v (fun i => (card_high_le l _).trans (P.width _))
  have hf' : 1 ≤ F := by rw [hf]; exact_mod_cast (show 1 ≤ w ^ (e+1) from pow_pos hw _)
  obtain ⟨v,hv,hh⟩ := TestWindow.exists_dyadic hX hf' hlower hsep j hcap
  have hv' (i) : F ≤ (v i).F := by
    rw [hv]
    exact le_mul_of_one_le_left (zero_le_one.trans hf') (one_le_pow₀ (by norm_num))
  subst F
  have he := WordRare.rare hP W hR hρ hrate ht hdiv hw (by omega) hL hH hs hn
    hsmall b hinj hprime hx hpop hu hq hmax v hv'
    (fun z hz hz' => hh z hz (hz'.trans hbig)) hη hi
  rwa [Fintype.card_fin] at he

end BPSW.WordTrim
end

/- Adapted from BPSW.WordPad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.LocalPrescription

namespace BPSW.WordPad

variable {T : Finset ℕ}

noncomputable def pad (hT : Primes T) (ν : NegFifteenClass.Char (modulus T)) : Word :=
  fun p => if hp : p ∈ T then localChar (split hT).symm ⟨p, hp⟩ ν else 1

theorem pad_on (hT : Primes T) (ν : NegFifteenClass.Char (modulus T)) {p : ℕ}
    (hp : p ∈ T) : pad hT ν p = localChar (split hT).symm ⟨p, hp⟩ ν :=
  dif_pos hp

theorem pad_off (hT : Primes T) (ν : NegFifteenClass.Char (modulus T)) {p : ℕ}
    (hp : p ∉ T) : pad hT ν p = 1 :=
  dif_neg hp

theorem prod_order_eq_mass (hT : Primes T) (ν : NegFifteenClass.Char (modulus T))
    (I : Finset ℕ) (hTI : T ⊆ I) :
    (∏ p ∈ I, orderOf (pad hT ν p)) = NegFifteenSupport.mass (split hT).symm ν := by
  calc
    _ = ∏ p ∈ T, orderOf (pad hT ν p) := by
      symm
      exact Finset.prod_subset hTI fun p _ hp => by rw [pad_off hT ν hp, orderOf_one]
    _ = _ := by
      rw [← Finset.prod_coe_sort T (fun p => orderOf (pad hT ν p))]
      unfold NegFifteenSupport.mass
      apply Finset.prod_congr rfl
      intro p _
      rw [pad_on hT ν p.property]

theorem prod_local_eval (hT : Primes T) (ν : NegFifteenClass.Char (modulus T))
    (y : (ZMod (modulus T))ˣ) :
    (∏ p : T, localChar (split hT).symm p ν
      (Additive.ofMul (split hT y p))) = ν (Additive.ofMul y) := by
  letI : DecidableEq T := Classical.decEq _
  let w := split hT y
  let f : (ZMod (modulus T))ˣ →* ℂ := ν.toMonoidHom
  calc
    _ = ∏ p : T, f ((split hT).symm (Pi.mulSingle p (w p))) := by
      exact Finset.prod_congr rfl fun _ _ => rfl
    _ = f ((split hT).symm (∏ p : T, Pi.mulSingle p (w p))) := by
      rw [map_prod, map_prod]
    _ = _ := by
      rw [Finset.univ_prod_mulSingle]
      exact congrArg f ((split hT).symm_apply_apply y)

theorem prod_eval (hT : Primes T) (ν : NegFifteenClass.Char (modulus T))
    (S : Finset ℕ) (hTS : T ⊆ S) (y : (ZMod (modulus T))ˣ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (n : ℕ) (hy : (y : ZMod (modulus T)) = n) (hu : ∀ p ∈ T, (u p : ZMod p) = n) :
    (∏ p ∈ S, pad hT ν p (Additive.ofMul (u p))) = ν (Additive.ofMul y) := by
  calc
    _ = ∏ p ∈ T, pad hT ν p (Additive.ofMul (u p)) := by
      symm
      exact Finset.prod_subset hTS fun p _ hp => by rw [pad_off hT ν hp, AddChar.one_apply]
    _ = ∏ p : T, localChar (split hT).symm p ν (Additive.ofMul (split hT y p)) := by
      rw [← Finset.prod_coe_sort T (fun p => pad hT ν p (Additive.ofMul (u p)))]
      apply Finset.prod_congr rfl
      intro p _
      have hUnit : u p.val = split hT y p :=
        Units.ext ((hu p.val p.property).trans (split_nat hT y n hy p).symm)
      rw [pad_on hT ν p.property, hUnit]
    _ = _ := prod_local_eval hT ν y

end BPSW.WordPad
end

/- Adapted from BPSW.WordRange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.TestSpectrum BPSW.TestExceptional
open BPSW.WordLabels BPSW.WordPad BPSW.NegFifteenSupport BPSW.MasterRecord
open BPSW.JointBernoulli Real

namespace BPSW.WordRange

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}

set_option maxHeartbeats 480000 in
structure Population (ι : Type*) [Fintype ι] (l : Labels M) (d : ℕ) where
  b : ι → ℕ
  inj : Function.Injective b
  prime : ∀ i, (b i).Prime
  v : ℕ → (ZMod d)ˣ
  u : ∀ p : ℕ, ι → (ZMod p)ˣ
  unit : ∀ r ∈ l.S, ∀ i, (u r i : ZMod r) = b i
  labels : ι → Finset β
  p : β → ℝ
  prob : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1
  small : ∀ i ∈ M, 2 * p i ≤ (l.r i : ℝ) ^ (-89 / 100 : ℝ)
  X : ℕ
  w : ℕ
  hw : 0 < w
  hX : 1 < X
  hx : ∀ i, b i ≤ X
  hs : ∀ r ∈ l.S, w ≤ r ∧ r ≤ X
  pop : 93 * log X ≤ 100 * log (Fintype.card ι)
  ρ : ℝ
  R : ℝ
  η : ℝ
  hR : 0 < R
  hρ : 0 ≤ ρ
  rate : ρ * Fintype.card ι ≤ 8 * R
  hη : 0 ≤ η
  hi : ∀ i ∈ l.S.image l.tag, p i ≤ η
  k : ℕ
  D : ℕ
  width : ℕ
  hwid : ∀ i, (labels i).card ≤ width
  s : ℕ
  m : ℕ
  qmax : ℕ

variable {l : Labels M} (P : Population ι l d)

set_option maxHeartbeats 480000 in
noncomputable def twist (ψ : Ch d) (i : ι) := ψ (Additive.ofMul (P.v (P.b i)))

set_option maxHeartbeats 480000 in
theorem twist_div (x y : Ch d) : twist P (x/y) = twist P x / twist P y := by
  funext i
  simp only [twist, Pi.div_apply, AddChar.div_apply']

set_option maxHeartbeats 480000 in
structure Cut (a : Finset β) where
  T : Finset ℕ
  subT : T ⊆ high l a
  hT : Primes T
  y : ℕ → (ZMod (modulus T))ˣ
  B : Finset ι
  C : Finset ι
  sub : B ⊆ C
  hy : ∀ i ∈ C, (y (P.b i) : ZMod (modulus T)) = P.b i
  induced : ∀ i ∈ B, P.labels i ⊆ a
  marginal : ∀ i ∈ B, (∏ r ∈ P.labels i, P.p r) = P.ρ
  degree : ∀ r, (B.filter fun i => r ∈ P.labels i).card ≤ P.D
  δ : ℝ
  positive : 0 ≤ δ
  room : P.R + (↑(P.s+1 : ℕ) : ℝ) * (1 + P.width * (P.D : ℝ)) + (P.m : ℝ) * P.D +
    1600 * (P.qmax : ℝ) ^ 2 * δ ≤ B.card

variable {P} {a : Finset β}

set_option maxHeartbeats 480000 in
def near (c : Cut P a) (ψ : Ch d) (ν : Ch (modulus c.T)) :=
  (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i))‖ ^ 2)
    ≤ c.δ

set_option maxHeartbeats 480000 in
theorem transfer (c : Cut P a) (ψ : Ch d) (ν : Ch (modulus c.T)) (hn : near c ψ ν) :
    (∑ i ∈ c.C, ‖1 - readWord l P.u (twist P ψ) (pad c.hT ν) i‖ ^ 2) ≤ c.δ := by
  unfold near at hn
  rw [Finset.sum_image P.inj.injOn] at hn
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hn
  intro i hi
  have ht := c.subT.trans (high_subset l a)
  have he := prod_eval c.hT ν l.S ht (c.y (P.b i)) (fun p => P.u p i) (P.b i)
    (c.hy i hi) (fun p hp => P.unit p (ht hp) i)
  unfold readWord twist
  rw [he]

variable (P)

set_option maxHeartbeats 480000 in
structure Band where
  lo : ℕ
  hi : ℕ
  L : ℕ
  q : ℕ
  e : ℕ
  h : ℕ
  j : ℕ
  F : ℝ
  pos : 0 < L
  top : (hi : ℝ) < (L : ℝ) ^ (P.m+1)
  hq : 0 < q
  max : q ≤ P.qmax
  small : 1000 * log q ≤ log P.X
  hf : F = ↑(P.w ^ (e + 1) : ℕ)
  lower : 100 * log 2 ≤ log F / 3
  sep : 100 * log P.X ≤ log F
  cap : 23 * log ((2 : ℝ) ^ j * F) / (10 * log P.X) + 1 ≤ (P.X : ℝ) ^ (1 / 200 : ℝ)
  big : (↑(P.X ^ (P.k + P.k) : ℕ) : ℝ) ≤ 2 ^ j * F

variable {P}

set_option maxHeartbeats 480000 in
def fits (A : Band P) (a : Finset β) : Prop :=
  (high l a).card ≤ P.k ∧ ∀ j : ℕ, 0 < j → j < A.q →
    A.L ^ ((P.s+1)*P.width) * P.X ^ A.h * (∏ r ∈ high l a, Nat.gcd (r - 1) j) *
      P.X ^ A.e ≤ A.lo

set_option maxHeartbeats 480000 in
structure Failure (A : Band P) (a : Finset β) where
  c : Cut P a
  ψ : Ch d
  ν : Ch (modulus c.T)
  close : near c ψ ν
  lo : A.lo < mass (split c.hT).symm ν
  hi : mass (split c.hT).symm ν ≤ A.hi

variable {A : Band P}

set_option maxHeartbeats 480000 in
theorem to_draw {E : Finset (Finset β)} (hE : E ⊆ M.powerset)
    (ht : ∀ a ∈ E, fits A a) (h : ∀ a ∈ E, Nonempty (Failure A a)) :
    Nonempty (WordTrim.Draw l P.u (twist P) P.labels E P.p (P.s + 1) P.X A.L A.q A.e
      P.k A.h P.m P.D P.width A.hi P.ρ P.R) := by
  let f := fun a ha => (h a ha).some
  let B (a : Finset β) := if ha : a ∈ E then (f a ha).c.B else ∅
  let C (a : Finset β) := if ha : a ∈ E then (f a ha).c.C else ∅
  let z (a : Finset β) : Word :=
    if ha : a ∈ E then pad (f a ha).c.hT (f a ha).ν else 1
  let t (a : Finset β) : Ch d := if ha : a ∈ E then (f a ha).ψ else 1
  have he (a) (ha : a ∈ E) : (∏ r ∈ high l a, orderOf (z a r)) =
      mass (split (f a ha).c.hT).symm (f a ha).ν := by
    simp only [z,dif_pos ha]
    exact prod_order_eq_mass _ _ _ (f a ha).c.subT
  refine ⟨⟨B,C,z,t,hE,P.prob,?_,?_,P.hwid,?_,?_,fun a ha => (ht a ha).1,?_,?_,A.top,?_,?_⟩⟩
  · intro a ha
    simpa only [B,dif_pos ha] using (f a ha).c.induced
  · intro a ha
    simpa only [B,dif_pos ha] using (f a ha).c.marginal
  · intro a ha
    simpa only [B,dif_pos ha] using (f a ha).c.degree
  · intro a ha
    simpa only [B,C,dif_pos ha] using (f a ha).c.sub
  · intro a ha r hr
    simp only [z,dif_pos ha]
    exact pad_off _ _ (fun h => hr ((f a ha).c.subT h))
  · intro a ha
    rw [he a ha]
    exact_mod_cast (f a ha).hi
  · intro a ha j hj hq
    rw [he a ha]
    exact ((ht a ha).2 j hj hq).trans_lt (f a ha).lo
  · intro a ha
    simp only [B,C,z,t,dif_pos ha]
    refine le_trans (add_le_add_right ?_ _) (f a ha).c.room
    have hh := transfer _ _ _ (f a ha).close
    have hq : (A.q : ℝ) ≤ P.qmax := by exact_mod_cast A.max
    exact mul_le_mul (by gcongr) hh (by positivity) (by positivity)

set_option maxHeartbeats 480000 in
noncomputable def cost (A : Band P) : ℝ :=
  8 ^ (2 * (P.s + 1)) * (↑((A.L ^ 2) ^ ((P.s+1)*P.width) : ℕ) : ℝ) *
    (Fintype.card (Ch d) * (((A.hi : ℝ) ^ 2) ^ 3 * (2 : ℝ) ^ (P.k + P.k)) * (4 / (A.q : ℝ)) ^ P.s +
    (2 ^ P.k * P.η ^ (A.h + 1) + (Fintype.card (Ch d) : ℝ) * (A.q * (↑(A.j+1 : ℕ) : ℝ)) *
      A.F ^ (-68 / 100 : ℝ)))

set_option maxHeartbeats 480000 in
theorem rare [Nonempty ι] {E : Finset (Finset β)} (hE : E ⊆ M.powerset)
    (ht : ∀ a ∈ E, fits A a) (h : ∀ a ∈ E, Nonempty (Failure A a)) :
    ∑ a ∈ E, bernoulliWeight M P.p a ≤ Real.sqrt (cost A) := by
  obtain ⟨W⟩ := to_draw hE ht h
  have he := WordTrim.rare W P.hR P.hρ P.rate (fun ψ i => ψ.norm_apply _)
    (twist_div P) P.hw P.hX A.pos (by positivity) P.hs P.small P.b P.inj P.prime
    P.hx P.pop P.unit A.hq A.small A.j A.hf A.lower A.sep A.cap A.big P.hη P.hi
  exact Real.le_sqrt_of_sq_le he

end BPSW.WordRange
end

/- Adapted from BPSW.MasterAverage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterAverage

open MasterBernoulli MasterThinning JointBernoulli
variable {ι : Type*}

noncomputable def chance (S : Finset ι) (p : ι → ℝ) (event : Finset ι → Prop) : ℝ :=
  ∑ A ∈ S.powerset.filter event, bernoulliWeight S p A

theorem chance_le {S : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (event : Finset ι → Prop) : chance S p event ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun A hA _ => positive hp A hA)).trans_eq (total S p)

theorem chance_thin (S : Finset ι) (p q : ι → ℝ) (event : Finset ι → Prop) :
    expectation S p (fun A => chance A q event) =
    chance S (fun i => p i * q i) event := by
  have hh (T : Finset ι) (f : ι → ℝ) :
      chance T f event = expectation T f (fun A => if event A then 1 else 0) := by
    simp [chance, expectation, Finset.sum_filter]
  simp only [hh, thin]

theorem restrict_law {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (event : Finset ι → Prop) :
    DominatedThinning S (S.powerset.filter event) id p (bernoulliWeight S p) := by
  refine dominatedThinning_of_marginal_eq (Finset.filter_subset _ _)
    (fun _ h => Finset.mem_powerset.mp h) (positive hp) ?_
  intro J hJ
  have he : S.powerset.filter (fun A => id A = J) = {J} := by
    ext A
    simp only [Finset.mem_filter, id_eq, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hJ, h⟩⟩
  rw [he, Finset.sum_singleton]

noncomputable def masters (S : Finset ι) (q : ι → ℝ) (event : Finset ι → Prop)
    (k : ℕ) (θ : ℝ) : Finset (Finset ι) :=
  S.powerset.filter fun A => A.card ≤ k ∧ θ ≤ chance A q event

theorem good_mass (S : Finset ι) (p q : ι → ℝ) (event : Finset ι → Prop)
    (k : ℕ) {θ m : ℝ} (hθ : 0 ≤ θ)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1)
    (h : θ + (∑ i ∈ S, p i) / ((k : ℝ) + 1) + m ≤
      chance S (fun i => p i * q i) event) :
    m ≤ ∑ A ∈ masters S q event k θ, bernoulliWeight S p A := by
  let g (A : Finset ι) := A.card ≤ k ∧ θ ≤ chance A q event
  have point (A : Finset ι) (hA : A ∈ S.powerset) :
      chance A q event ≤ θ + (A.card : ℝ) / ((k : ℝ)+1) + (if g A then 1 else 0) := by
    have hu := chance_le (S := A) (p := q)
      (fun i hi => hq i (Finset.mem_powerset.mp hA hi)) event
    by_cases hg : g A
    · rw [if_pos hg]
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg hg, add_zero]
    by_cases ht : A.card ≤ k
    · exact (le_of_not_ge (fun hh => hg ⟨ht, hh⟩)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hsize : (k : ℝ)+1 ≤ A.card := by exact_mod_cast Nat.lt_of_not_ge ht
      exact hu.trans ((one_le_div (by positivity)).mpr hsize |>.trans
        (le_add_of_nonneg_left hθ))
  have hh : expectation S p (fun A => chance A q event) ≤
      ∑ A ∈ S.powerset, (bernoulliWeight S p A * θ +
          bernoulliWeight S p A * A.card / ((k : ℝ)+1) +
          (if g A then bernoulliWeight S p A else 0)) := by
    refine Finset.sum_le_sum fun A hA => ?_
    simpa only [mul_add, mul_ite, mul_one, mul_zero, mul_div_assoc]
      using mul_le_mul_of_nonneg_left (point A hA) (positive hp A hA)
  rw [chance_thin, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    total, one_mul, ← Finset.sum_div, ← Finset.sum_filter] at hh
  have hc := mean_card S p
  unfold expectation at hc
  rw [hc] at hh
  exact le_of_add_le_add_left (h.trans hh)

end BPSW.MasterAverage
end

/- Adapted from BPSW.MasterLaw in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterLaw

open MasterBernoulli MasterAverage MasterCrt JointBernoulli MasterThinning
variable {S : Finset ℕ}

theorem coprime_product (hs : Primes S) {p : ℕ} (hp : p.Prime) (hn : p ∉ S) :
    p.Coprime (modulus S) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hz : modulus S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (hs _ h).ne_zero
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩
  exact hn ((Nat.primeFactors_prod hs) ▸ hm)

theorem squarefree (hs : Primes S) : Squarefree (modulus S) := by
  induction S using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p S hp ih =>
    have hp' := hs p (Finset.mem_insert_self _ _)
    have hS : Primes S := fun _ h => hs _ (Finset.mem_insert_of_mem h)
    unfold modulus
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul (coprime_product hS hp' hp)).mpr ⟨hp'.squarefree, ih hS⟩

noncomputable def weight (S : Finset ℕ) (p : ℕ → ℝ) (W : ℕ) : ℝ :=
  bernoulliWeight S p W.primeFactors

theorem image_mass (hs : Primes S) (p : ℕ → ℝ) (U : Finset (Finset ℕ))
    (hU : U ⊆ S.powerset) :
    (∑ W ∈ U.image modulus, weight S p W) =
      ∑ J ∈ U, bernoulliWeight S p J := by
  have he (J : Finset ℕ) (hJ : J ∈ U) : (modulus J).primeFactors = J :=
    Nat.primeFactors_prod fun _ h => hs _ (Finset.mem_powerset.mp (hU hJ) h)
  have hi : Set.InjOn modulus ↑U := by
    intro I hI J hJ h
    exact (he I hI).symm.trans ((congrArg Nat.primeFactors h).trans (he J hJ))
  rw [Finset.sum_image hi]
  exact Finset.sum_congr rfl fun J hJ => by rw [weight, he J hJ]

theorem inclusion (p : ℕ → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (W : ℕ)
    (hW : W.primeFactors ⊆ S) :
    weight S p W ≤ ∏ i ∈ W.primeFactors, p i := by
  have hi : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim (α := DecidableEq ℕ) _ _
  have h := sum_containing_eq_prod S _ p hW
  rw [hi] at h
  rw [← h]
  exact Finset.single_le_sum (f := bernoulliWeight S p)
    (fun A hA => positive hp A (Finset.mem_filter.mp hA).1)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW, Finset.Subset.rfl⟩)

end BPSW.MasterLaw
end

