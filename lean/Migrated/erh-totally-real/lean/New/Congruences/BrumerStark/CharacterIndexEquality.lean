import Lib.General.Algebra.FittingIdealsAndLengths

/-! # Character indices in the equality step of Dasgupta–Kakde §5

The class number formula supplies the product of the indices, after the arithmetic
identifications of §5. Neither a product formula at a trivial zero nor cancellation of a
zero divisor in the group ring is needed. -/

namespace ERH.DKRibet

open Finset

/-- For an injective endomorphism preserving a finite-index lattice, the determinant index
can be computed in the ambient lattice. This is the cancellation of the order index in
Dasgupta–Kakde Lemmas 2.4–2.5. -/
theorem lattice_relIndex_of_injective {L : Type*} [AddCommGroup L]
    (A : AddSubgroup L) (t : L →+ L) (ht : Function.Injective t)
    (hs : A.map t ≤ A) (hfin : A.index ≠ 0) :
    (A.map t).relIndex A = t.range.index := by
  have hr : A.map t ≤ t.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hm : (A.map t).relIndex t.range = A.index := by
    simpa [AddSubgroup.map_top] using AddSubgroup.relIndex_map_map_of_injective A ⊤ ht
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfin)
  rw [AddSubgroup.relIndex_mul_index hs, ← AddSubgroup.relIndex_mul_index hr, hm, Nat.mul_comm]

variable {R O : Type*} [CommRing R] [CommRing O] [IsDomain O]

/-- In a character order of finite index inside a product of domains, the index of a
non-zero-divisor is the product of the principal-ideal indices in the character components.
No maximal-order assumption is made on the character order. -/
theorem character_order_index {ι : Type*} [Fintype ι] (A : Subring (ι → O)) (x : A)
    (hx : ∀ j, x.val j ≠ 0) (hfin : A.toAddSubgroup.index ≠ 0) :
    (A.toAddSubgroup.map (AddMonoidHom.mulLeft x.val)).relIndex A.toAddSubgroup =
      ∏ j, Nat.card (O ⧸ Ideal.span {x.val j}) := by
  let t := AddMonoidHom.mulLeft x.val
  have hi : Function.Injective t := fun a b h ↦ funext fun j ↦
    mul_left_cancel₀ (hx j) (congrFun h j)
  have hs : A.toAddSubgroup.map t ≤ A.toAddSubgroup := by
    rintro _ ⟨w, hw, rfl⟩
    exact A.mul_mem x.property hw
  have hr : t.range = AddSubgroup.pi Set.univ (fun j ↦ (Ideal.span {x.val j}).toAddSubgroup) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩ j _
      exact Ideal.mem_span_singleton.2 ⟨a j, rfl⟩
    · intro h
      choose a ha using fun j ↦ Ideal.mem_span_singleton.1 (h j (Set.mem_univ j))
      exact ⟨a, funext fun j ↦ (ha j).symm⟩
  rw [lattice_relIndex_of_injective A.toAddSubgroup t hi hs hfin, hr, AddSubgroup.index_pi]
  rfl

/-- The nonzero specialization in §5.2 detects the unit multiplying the Stickelberger
element. The group ring R itself may contain zero divisors. -/
theorem span_eq_of_character_index (χ : R →+* O) [IsLocalHom χ]
    {f θ : R} (hdiv : θ ∣ f) (hn : χ θ ≠ 0)
    [Finite (O ⧸ Ideal.span {χ f})]
    (hcard : Nat.card (O ⧸ Ideal.span {χ f}) = Nat.card (O ⧸ Ideal.span {χ θ})) :
    Ideal.span {f} = Ideal.span {θ} := by
  obtain ⟨x, rfl⟩ := hdiv
  have hle : Ideal.span {χ (θ*x)} ≤ Ideal.span {χ θ} :=
    Ideal.span_singleton_le_span_singleton.2 ⟨χ x, map_mul χ θ x⟩
  have hinj := ((Nat.bijective_iff_surjective_and_card (Ideal.Quotient.factor hle)).2
    ⟨Ideal.Quotient.factor_surjective hle, hcard⟩).1
  have hθ : χ θ ∈ Ideal.span {χ (θ*x)} := by
    apply Ideal.Quotient.eq_zero_iff_mem.1
    apply hinj
    rw [map_zero, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hθ
  rw [map_mul, mul_assoc] at hy
  have hx : IsUnit x := IsUnit.of_map χ x (isUnit_iff_dvd_one.2 ⟨y,
    mul_left_cancel₀ hn (by simpa using hy)⟩)
  apply le_antisymm (Ideal.span_singleton_le_span_singleton.2 ⟨x, rfl⟩)
  obtain ⟨v, rfl⟩ := hx
  exact Ideal.span_singleton_le_span_singleton.2 ⟨↑v⁻¹, by simp⟩

/-- The finite product comparison in Lemma 5.3: a one-sided bound on each character
component and equality in the total class number force equality at every component. -/
theorem component_indices_eq {ι : Type*} [Fintype ι] (m n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hle : ∀ i, m i ≤ n i) (hp : ∏ i, m i = ∏ i, n i) :
    ∀ i, m i = n i := by
  intro i
  apply (hle i).antisymm
  by_contra! hi
  exact (ne_of_lt (Finset.prod_lt_prod₀ (s := univ) (fun j _ ↦ hm j)
    (fun j _ ↦ hle j) ⟨i, mem_univ _, hi⟩)) hp

/-- The character-product criterion of §5.1 for a square presentation with determinant f.
At a trivial zero, §5.2 instead supplies a *nonzero* specialization via the cyclic subfield.
The hypotheses are arithmetic indices of the specialized quotients; the group-ring
excess unit and equality of the two principal ideals are conclusions. -/
theorem span_eq_of_character_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (χ : ι → R →+* O) [∀ i, IsLocalHom (χ i)] {f θ : R} (hdiv : θ ∣ f)
    (hn : ∀ i, χ i θ ≠ 0)
    [∀ i, Finite (O ⧸ Ideal.span {χ i f})]
    (hp : (∏ i, Nat.card (O ⧸ Ideal.span {χ i θ})) =
          ∏ i, Nat.card (O ⧸ Ideal.span {χ i f})) : Ideal.span {f} = Ideal.span {θ} := by
  have hle (i : ι) : Ideal.span {χ i f} ≤ Ideal.span {χ i θ} :=
    Ideal.span_singleton_le_span_singleton.2 (map_dvd (χ i) hdiv)
  let (i : ι) : Finite (O ⧸ Ideal.span {χ i θ}) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective (hle i))
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply span_eq_of_character_index (χ i) hdiv (hn i)
  exact (component_indices_eq _ _ (fun _ ↦ Nat.card_pos)
    (fun j ↦ Nat.card_le_card_of_surjective _ (Ideal.Quotient.factor_surjective (hle j))) hp i).symm

end ERH.DKRibet
