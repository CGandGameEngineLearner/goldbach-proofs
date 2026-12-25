import Mathlib

theorem Conjectures.MolsTen.ReedSolomonRootBound : ∀ (F : Type) [Field F] [DecidableEq F] (n k : ℕ) (x : Fin n → F), Function.Injective x → ∀ p : Polynomial F, p ≠ 0 → p.natDegree < k → (Finset.univ.filter (fun i => p.eval (x i) = 0)).card < k := by
  intro F _ _ n k x hx p hp hdeg
  classical
  have hsub : (Finset.univ.filter (fun i => p.eval (x i) = 0)).image x
      ⊆ p.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    simp only [Multiset.mem_toFinset]
    exact Polynomial.mem_roots hp |>.mpr hi
  have hcard : (Finset.univ.filter (fun i => p.eval (x i) = 0)).card
      = ((Finset.univ.filter (fun i => p.eval (x i) = 0)).image x).card :=
    (Finset.card_image_of_injOn (fun i _ j _ h => hx h)).symm
  have hle := Finset.card_le_card hsub
  have hroots : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le p.roots) (Polynomial.card_roots' p)
  omega
