import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Coordinates

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set Cardinal

theorem avoid_small {A T : Set R} (h : 𝔠 ≤ #A) (l : #T < 𝔠) :
    ∃ r ∈ A, r ∉ T := by
  by_contra! e
  exact l.not_ge (h.trans (mk_le_mk_of_subset (show A ⊆ T from fun x hx => e x hx)))

theorem count_small {A : Set R} (h : A.Countable) : #A < 𝔠 :=
  (le_aleph0_iff_set_countable.mpr h).trans_lt aleph0_lt_continuum

theorem choose_outside {T : Set R} (l : #T < 𝔠) : ∃ r, r ∉ T := by
  obtain ⟨r,_,h⟩ := avoid_small (A:=univ) (by rw [mk_univ, card_R]) l
  exact ⟨r,h⟩

/-- Keep a prescribed finite initial segment and violate each of
a countable collection of locally bounded systems of tests. -/
theorem diagonal {s : Set Gate} (h : s.Countable) (r : R)
    (hr : ∀ g ∈ s, r ∉ exceptional g.val)
    {c : ℕ → ℕ} (hc : Monotone c) (k : ℕ) :
    ∃ a : ℕ → ℕ, Monotone a ∧ (∀ i < k, a i = c i) ∧
      ∀ g ∈ s, Fails g r a := by
  classical
  have : Countable s := h.to_subtype
  obtain ⟨e,he⟩ := Countable.exists_injective_nat s
  let idx (g : s) := k + e g
  have inj : Function.Injective idx := fun _ _ eq => he (Nat.add_left_cancel eq)
  choose n hn using fun g : s => enabled (hr g g.property) (idx g)
  let b (g : s) := g.val.val (idx g) (key (n g) r)
  let f := Function.extend idx b (fun _ => 0)
  let a (i : ℕ) := if i < k then c i else max (c i) ((Finset.range (i+1)).sup f)
  refine ⟨a,?_,fun i hi => ite_eq_left hi,?_⟩
  · intro i j le
    dsimp only [a]
    split_ifs with ih jh
    · exact hc le
    · exact le_max_of_le_left (hc le)
    · omega
    · exact max_le_max (hc le) (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ le)))
  · intro g hg
    let t : s := ⟨g,hg⟩
    refine ⟨idx t,n t,hn t,?_⟩
    change b t ≤ a (idx t)
    have ee : f (idx t) = b t := inj.extend_apply _ _ _
    rw [← ee]
    dsimp only [a]
    rw [ite_eq_right (not_lt_of_ge (Nat.le_add_right k (e t)))]
    exact le_max_of_le_right (Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega)))

end CylinderSpace
