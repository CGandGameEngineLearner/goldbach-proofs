import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.PermStep

/-! The endpoint in the permutation lemma follows by induction on the
number of columns plus their augmented rank. -/
namespace WAM.Perm

variable {ι E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {s : Finset ι} {g : ι → E} {t : E →ₗ[K] K} {a d : ℕ} {P : E → K}

/-- Close the induction, using a second removable column with a different value. -/
lemma Miss.finish (h : Miss a s g t P d)
    (ih : Step ι a t (s.card + Module.finrank K (cols s g))) : Endpoint s g d := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have hb := h.bound
  obtain ⟨r, hr, hred⟩ : ∃ r ∈ s, cols (s.erase r) g = cols s g ∨ d = 0 := by
    by_cases hzero : d = 0
    · obtain ⟨r, hr⟩ := h.nonempty
      exact ⟨r, hr, Or.inr hzero⟩
    · obtain ⟨r, hr, he⟩ := exists_removable
        (show Module.finrank K (cols s g) < s.card by omega)
      exact ⟨r, hr, Or.inl he⟩
  have hsum := h.translates ih hr hred
  obtain ⟨x, hx, htx, hn⟩ := h.witness
  obtain ⟨j, hj, hjr⟩ := nonconstant_cols h.ones hx htx hn h.vanish r
  have he := removable_of_sum hr hsum hj hjr
  have hsum' := h.translates ih hj (Or.inl he)
  have hd : (s.card : K) = 0 := by
    have hz : (s.card : K) • (g j - g r) = 0 := by
      rw [smul_sub, ← hsum, ← hsum', sub_self]
    exact (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hjr)
  refine ⟨?_, hd, by rw [hsum, hd, zero_smul]⟩
  by_contra hne
  let u : E := ((a : K) + (s.card : K)) • g j
  let Q : E → K := fun y => P (y + u)
  obtain ⟨hx', ht'⟩ := lower_slice h.ones hj he hx htx
  have hcard := Finset.card_erase_of_mem hj
  have hp := Finset.card_pos.mpr h.nonempty
  have hnew : Miss a (s.erase j) g t Q (d + 1) :=
    ⟨fun i hi => h.ones i (Finset.mem_of_mem_erase hi), h.deg.shift u,
      fun _ hl => h.vanish.high hj hl,
      ⟨x - u, hx', ht', by simpa [Q] using hn⟩, by rw [he]; omega⟩
  have hd' := (ih _ _ _ _ (by rw [he]; omega) hnew).2.1
  rw [cast_card_erase hj, hd'] at hd
  simp at hd

/-- Permutation lemma in augmented coordinates over the field of order three.
The sum constraint is recorded by the functional t. -/
theorem perm_endpoint (h : Miss a s g t P d) : Endpoint s g d := by
  have hstep : ∀ n : ℕ, Step ι a t n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s g P d hlt hh
      exact hh.finish (ih _ hlt)
  exact h.finish (hstep _)

/-- A test of sufficiently small finite-difference degree succeeds at
some bijection when the exceptional endpoint is ruled out. -/
theorem find_lab (ht : ∀ i ∈ s, t (g i) = 1) (hp : Deg d P)
    (hw : ∃ x ∈ cols s g, t x = total a s.card ∧ P x ≠ 0)
    (hc : Module.finrank K (cols s g) + d ≤ s.card + 1)
    (he : Module.finrank K (cols s g) + d = s.card + 1 →
      (s.card : K) = 0 → (∑ i ∈ s, g i) ≠ 0) :
    ∃ l, lab a s l ∧ P (wt s g l) ≠ 0 := by
  by_contra! hh
  have hm : Miss a s g t P d := ⟨ht, hp, hh, hw, hc⟩
  obtain ⟨h₁, h₂, h₃⟩ := perm_endpoint hm
  exact he h₁ h₂ h₃

end WAM.Perm
