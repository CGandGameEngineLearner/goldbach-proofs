import Mathlib

theorem Conjectures.GeneralizedRamanujan.ShellEmbedding : (by
  classical
  exact ∀ (d k : ℕ) (s : Finset (Fin d → ℕ)), (∀ x ∈ s, (∑ i, x i)=k) → s.card ≤ (k+1)^d) := by
  classical
  intro d k s hs
  have key : ∀ x ∈ s, ∀ i : Fin d, x i ≤ k := by
    intro x hx i
    rw [← hs x hx]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  let g : s → (Fin d → Fin (k + 1)) :=
    fun x i => ⟨x.1 i, Nat.lt_succ_of_le (key x.1 x.2 i)⟩
  have hinj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Fin d → Fin (k + 1)) := Fintype.card_le_of_injective g hinj
    _ = (k + 1) ^ d := by simp

/-!
Correspondence to the manuscript (EDGE-Public,
papers/function-field-ramanujan-and-reciprocity,
04-temperedness/paper.md, line 236, Volume 4, Step C3 / S4).

For a function field of dimension d, the lattice points of total degree k
inside N^d number at most (k+1)^d: the k-th shell lies in the box {0,...,k}^d.
This is the finite truncation step feeding the generic pointwise temperedness
estimate for functions on the function field.  The declaration above is the
frozen task statement verbatim; no hypotheses are weakened and no extra
axioms or placeholders are used.
-/
