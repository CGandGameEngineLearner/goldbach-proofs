import Mathlib
import Conjectures.CenterManuscripts.SubringResidueAlgorithm

/- Taoyu Zhu, number fields manuscript §7 (53bd725dcc).
We apply our earlier SubringResidueAlgorithm, verified submission
535f00a00a02459a2edd3bc77e38a65c306311d2, in particular its lemmas on
representatives and legal expressions. See that module for the power-basis
arithmetic originally developed by @wuumark. -/
open QuotientCover ResidueCode


theorem Conjectures.CenterManuscripts.SubringClosedResidues : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let eqc := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (c : ℕ) (x y : K) => (x-y)/(c : K) ∈ O a s; let closed := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (c : ℕ) (v : List T) => let w := v.map (evalT a s); let hit := fun x => ∃ r ∈ w, eqc a s c x r; (∀ t ∈ v, legal s t) ∧ w.Nodup ∧ (∀ x ∈ w, ∀ y ∈ w, eqc a s c x y → x = y) ∧ hit 0 ∧ hit 1 ∧ (∀ x ∈ s.map (val a), hit x) ∧ (∀ x ∈ w, hit (-x)) ∧ ∀ x ∈ w, ∀ y ∈ w, hit (x+y) ∧ hit (x*y); ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : ℕ, 0 < c → ∃ v : List T, closed a s c v) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal eqc closed K _ _ a l _ s _ c hc
  obtain ⟨w,hw,hn,hcov,hu⟩ := pick (S a s) c hc
  have encode (x : K) : ∃ t, x ∈ R a s → legal s t ∧ evalT a s t = x := by
    by_cases h : x ∈ R a s
    · obtain ⟨t,ht,he⟩ := represent (s.map (val a)) x h
      exact ⟨t,fun _ => ⟨by simpa [legal,ResidueCode.legal] using ht,he⟩⟩
    · exact ⟨[],fun h' => (h h').elim⟩
  choose f hf using encode
  have recov : (w.map f).map (evalT a s) = w := by
    rw [List.map_map]
    exact (List.map_congr_left (f := evalT a s ∘ f) (g := id) (fun x hx => (hf x (hw x hx)).2)).trans (List.map_id w)
  have eq (x y : K) : eqc a s c x y ↔ equivC (S a s) c x y :=
    normalize_iff (O a s : Set K) x y hc
  have hit (x : K) (hx : x ∈ R a s) : ∃ r ∈ w, eqc a s c x r := by
    obtain ⟨r,hr,e⟩ := hcov x hx
    exact ⟨r,hr,(eq x r).mpr e⟩
  refine ⟨w.map f,?_⟩
  unfold closed
  rw [recov]
  refine ⟨?_,hn,fun x hx y hy h => hu x hx y hy ((eq x y).mp h), hit _ (zero_mem _),
    hit _ (one_mem _),?_,fun x hx => hit _ (neg_mem (hw x hx)),?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact (hf x (hw x hx)).1
  · intro x hx
    exact hit _ (Algebra.subset_adjoin (List.mem_toFinset.mpr hx))
  · intro x hx y hy
    exact ⟨hit _ (add_mem (hw x hx) (hw y hy)),hit _ (mul_mem (hw x hx) (hw y hy))⟩
