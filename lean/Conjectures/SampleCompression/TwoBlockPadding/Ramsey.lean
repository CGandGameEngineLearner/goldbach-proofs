import Mathlib

/-!
Finite Ramsey for unordered subsets. One free ultrafilter on the natural
numbers provides the extension colors and the passage to a finite bound.
-/

namespace PairRamsey

open Finset Filter

private theorem shade {q : ℕ} (f : ℕ → Fin q) :
    ∃ v, ∀ᶠ n in hyperfilter ℕ, f n = v :=
  (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)
    (P := fun v n => f n = v)).mp (Eventually.of_forall fun n => ⟨f n, rfl⟩)

private theorem fresh (S : Finset ℕ) : ∀ᶠ n in hyperfilter ℕ, n ∉ S :=
  S.finite_toSet.compl_mem_hyperfilter

/-- The extension condition can be imposed simultaneously on every subset
of the finite set built so far. -/
private theorem prepare {q : ℕ} (k : ℕ) (c : Finset ℕ → Fin q) :
    ∃ (v : Fin q) (G : Finset ℕ → Prop), G ∅ ∧
      (∀ T, G T → ∀ᶠ n in hyperfilter ℕ, G (insert n T)) ∧
      ∀ T, G T → T.card = k → c T = v := by
  induction k generalizing c with
  | zero =>
    refine ⟨c ∅, fun _ => True, trivial, fun _ _ => eventually_true _, ?_⟩
    intro T _ h
    rw [card_eq_zero.mp h]
  | succ k ih =>
    choose d hd using fun T : Finset ℕ => shade (fun n => c (insert n T))
    obtain ⟨v, G, h0, step, mono⟩ := ih d
    refine ⟨v, fun T => G T ∧ (T.card = k + 1 → c T = v),
      ⟨h0, by simp⟩, ?_, fun _ h => h.2⟩
    rintro T ⟨g, _⟩
    filter_upwards [step T g, hd T, fresh T] with n hn he ht
    refine ⟨hn, fun h => he.trans (mono T g ?_)⟩
    rw [card_insert_of_notMem ht] at h
    exact Nat.succ.inj h

private theorem grow (G : Finset ℕ → Prop) (h0 : G ∅)
    (step : ∀ T, G T → ∀ᶠ n in hyperfilter ℕ, G (insert n T)) (L : ℕ) :
    ∃ S : Finset ℕ, S.card = L ∧ ∀ T ⊆ S, G T := by
  induction L with
  | zero => exact ⟨∅, rfl, by simpa⟩
  | succ L ih =>
    obtain ⟨S, size, good⟩ := ih
    have ext : ∀ᶠ n in hyperfilter ℕ, ∀ T ∈ S.powerset, G (insert n T) :=
      (eventually_all_finset _).mpr fun T ht => step T (good T (mem_powerset.mp ht))
    obtain ⟨n, hn, hx⟩ := ((fresh S).and ext).exists
    refine ⟨insert n S, by rw [card_insert_of_notMem hn, size], ?_⟩
    intro T sub
    by_cases h : n ∈ T
    · simpa only [insert_erase h] using
        hx (T.erase n) (mem_powerset.mpr (subset_insert_iff.mp sub))
    · exact good T ((subset_insert_iff_of_notMem h).mp sub)

/-- Every coloring of the k-subsets of a sufficiently large finite set
has a homogeneous L-subset. -/
theorem homogeneous (k L q : ℕ) [NeZero q] :
    ∃ N : ℕ, ∀ c : Finset (Fin N) → Fin q, ∃ S : Finset (Fin N), S.card = L ∧
      ∃ v, ∀ T ∈ S.powersetCard k, c T = v := by
  by_contra bad
  have fail (n : ℕ) : ∃ c : Finset (Fin n) → Fin q, ¬ ∃ S : Finset (Fin n),
      S.card = L ∧ ∃ v, ∀ T ∈ S.powersetCard k, c T = v :=
    not_forall.mp fun h => bad ⟨n, h⟩
  choose c hc using fail
  let e (n : ℕ) : Fin n ↪ ℕ := Fin.valEmbedding
  choose d hd using fun T : Finset ℕ =>
    shade (fun n => c n (T.preimage (e n) (e n).injective.injOn))
  obtain ⟨v, G, h0, step, mono⟩ := prepare k d
  obtain ⟨S, size, good⟩ := grow G h0 step L
  have bounds : ∀ᶠ n in hyperfilter ℕ, ∀ x ∈ S, x < n :=
    (eventually_all_finset _).mpr fun x _ =>
      (eventually_gt_atTop x).filter_mono Nat.hyperfilter_le_atTop
  have agree : ∀ᶠ n in hyperfilter ℕ, ∀ T ∈ S.powersetCard k,
      c n (T.preimage (e n) (e n).injective.injOn) = d T :=
    (eventually_all_finset _).mpr fun T _ => hd T
  obtain ⟨n, bound, same⟩ := (bounds.and agree).exists
  let A := S.preimage (e n) (e n).injective.injOn
  have restore : A.map (e n) = S := by
    refine Finset.Subset.antisymm (map_subset_iff_subset_preimage.mpr (Subset.refl _)) ?_
    intro x hx
    exact mem_map.mpr ⟨⟨x, bound x hx⟩, mem_preimage.mpr hx, rfl⟩
  refine hc n ⟨A, by rw [← card_map (e n), restore, size], v, ?_⟩
  intro T ht
  obtain ⟨sub, count⟩ := mem_powersetCard.mp ht
  have sub' : T.map (e n) ⊆ S := map_subset_iff_subset_preimage.mpr sub
  have count' : (T.map (e n)).card = k := (card_map _).trans count
  have h := same (T.map (e n)) (mem_powersetCard.mpr ⟨sub', count'⟩)
  rw [preimage_map] at h
  exact h.trans (mono _ (good _ sub') count')

end PairRamsey

namespace PairRamsey

open Finset
open scoped Classical

/-- A choice of a color on each increasing tuple can be made
uniform on all increasing subtuples of a prescribed length. The predicate
may depend on the embedding into an unordered finite ambient set. -/
theorem uniform_choice (p L : ℕ) (Y : Type) [Nonempty Y] [Fintype Y] :
    ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      ∀ R : (Fin p ↪ X) → Y → Prop, (∀ e, ∃ y, R e y) →
      ∃ (f : Fin L ↪ X) (y : Y), ∀ e : Fin p ↪o Fin L, R (e.toEmbedding.trans f) y := by
  classical
  obtain ⟨N, ram⟩ := homogeneous p L (Fintype.card Y)
  refine ⟨N, ?_⟩
  intro X _ room R ok
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card X by simpa using room)
  choose tag tagOk using ok
  let v := Fintype.equivFin Y
  let color (D : Finset (Fin N)) : Y :=
    if h : D.card = p then tag ((D.orderEmbOfFin h).toEmbedding.trans u)
    else Classical.arbitrary Y
  obtain ⟨S, size, c, mono⟩ := ram fun D => v (color D)
  refine ⟨(S.orderEmbOfFin size).toEmbedding.trans u, v.symm c, ?_⟩
  intro e
  let i := e.trans (S.orderEmbOfFin size)
  let D := univ.map i.toEmbedding
  have count : D.card = p := by simp [D]
  have sub : D ⊆ S := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem size (e t)
  have eq : i = D.orderEmbOfFin count :=
    orderEmbOfFin_unique' count fun t => mem_map_of_mem i.toEmbedding (mem_univ t)
  have hu : color D = v.symm c :=
    v.eq_symm_apply.mpr (mono D (mem_powersetCard.mpr ⟨sub,count⟩))
  rw [← hu]
  change R (i.toEmbedding.trans u) (color D)
  unfold color
  rw [dite_eq_left count, ← eq]
  exact tagOk _

end PairRamsey
