import Mathlib

theorem Conjectures.CenterManuscripts.LocalBoxLifting : (by
  classical
  exact ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] (I : Ideal R), (∀ n : ℕ, IsClosed (↑(I ^ n) : Set R)) → (∀ x : R, (∀ n : ℕ, x ∈ I ^ n) → x = 0) → ∀ (d : ℕ) (F : Finset (MvPolynomial (Fin d) R)) (B : Set (Fin d → R)), IsClosed B → ((∃ x ∈ B, ∀ f ∈ F, MvPolynomial.eval x f = 0) ↔ ∀ n : ℕ, ∃ x ∈ B, ∀ f ∈ F, MvPolynomial.eval x f ∈ I ^ n)) := by
  intro R _ _ _ _ _ I hc hz d F B hb
  constructor
  · rintro ⟨x,hx,h⟩ n
    exact ⟨x,hx,fun f hf => by rw [h f hf]; exact Ideal.zero_mem _⟩
  intro h
  let C (n : ℕ) := B ∩ ⋂ f ∈ F, (fun x => MvPolynomial.eval x f) ⁻¹' (↑(I^n) : Set R)
  have cl (n) : IsClosed (C n) :=
    hb.inter (isClosed_iInter fun f => isClosed_iInter fun _ =>
      (hc n).preimage (MvPolynomial.continuous_eval f))
  have sp (x n) : x ∈ C n ↔ x ∈ B ∧ ∀ f ∈ F, MvPolynomial.eval x f ∈ I^n := by
    simp [C]
  have dec (n) : C (n+1) ⊆ C n := by
    intro x hx
    obtain ⟨hx,hf⟩ := (sp _ _).mp hx
    exact (sp _ _).mpr ⟨hx,fun f hm => Ideal.pow_le_pow_right (Nat.le_succ n) (hf f hm)⟩
  have ne (n) : (C n).Nonempty := by
    obtain ⟨x,hx⟩ := h n
    exact ⟨x,(sp _ _).mpr hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C dec ne (cl 0).isCompact cl
  have alln (n) := (sp _ n).mp (Set.mem_iInter.mp hx n)
  exact ⟨x,(alln 0).1,fun f hf => hz _ (fun n => (alln n).2 f hf)⟩
