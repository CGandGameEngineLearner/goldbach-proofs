import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65
-- SPDX-License-Identifier: Apache-2.0

/-!
# Simultaneous double products, the CKS indexing

For a hypothetical family A,B replace every B by its negative.
Then x - b = u - v is equivalent to u + b = x + v.
It preserves uniqueness in a single row. For different rows the
second equation is the CKS obstruction with indices j, i, k.
The imported refutation covers the resulting family.
-/

theorem Conjectures.Cuts.Refuted599fcbeccac884564250284 : ¬ (
by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H), (n : ℝ)^(2-ε) ≤ Nat.card H ∧ (Nat.card H : ℝ) ≤ (n : ℝ)^(2+ε) ∧ (∀ i, (n : ℝ)^(2-ε) ≤ ((A i).card : ℝ)*(B i).card) ∧ (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A i, ∀ v ∈ B i, x+y=u+v → x=u ∧ y=v) ∧ ∀ i j k, i ≠ k → ∀ x ∈ A i, ∀ y ∈ B j, ∀ u ∈ A j, ∀ v ∈ B k, x+y ≠ u+v
) := by
  classical
  intro h
  apply Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65
  intro ε hε M
  obtain ⟨n,hn,H,inst,fin,A,B,lo,hi,size,uniq,avoid⟩ := h ε hε M
  let C (i : Fin n) := (B i).image (fun b => -b)
  have cross {x b u v : H} (e : x + -b = u + -v) : x + v = u + b := by
    calc
      x + v = (x + -b) + (v + b) := by abel
      _ = (u + -v) + (v + b) := by rw [e]
      _ = u + b := by abel
  refine ⟨n,hn,H,inst,fin,A,C,lo,hi,?_,?_,?_⟩
  · intro i
    have hc : (C i).card = (B i).card :=
      Finset.card_image_of_injective _ (fun _ _ e => neg_injective e)
    rw [hc]
    exact size i
  · intro i x hx y hy u hu w hw eq
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e₁,e₂⟩ := uniq i x hx v hv u hu b hb (cross eq)
    exact ⟨e₁, congrArg Neg.neg e₂.symm⟩
  · intro i j k ne x hx y hy u hu w hw eq
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact avoid j i k ne u hu b hb x hx v hv (cross eq).symm
