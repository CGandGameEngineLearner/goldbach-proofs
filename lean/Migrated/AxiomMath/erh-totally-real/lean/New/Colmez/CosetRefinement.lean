import New.Colmez.GaussIntegral

/-!
# Refinement of a lattice of `K_w` into cosets of a smaller lattice

For a number field `K`, a finite place `w` and lattices `c₁ O_w ⊆ c O_w` of `K_w`, the lattice
`c O_w` is a finite disjoint union of cosets of `c₁ O_w` (`exists_finset_lattice_eq_sum`): the
characteristic function of `c O_w` is a finite sum of characteristic functions of cosets
`v + c₁ O_w` with `v ∈ c O_w`. The proof is by compactness of `c O_w` (the cosets are open).

Used to show that the Schwartz–Bruhat space of `K_w^n` (the span of the twisted coset functions)
is stable under multiplication by characters of second degree `ψ_w(t q(x))` — the operators
`r(n(t))` of the Weil representation (Yuan–Zhang–Zhang §2.1.3): on a coset of a small enough
lattice such a character is a constant times a character.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The lattice `c O_w` as an additive subgroup of `K_w`. -/
def latticeAddSubgroup (c : (LocField w)ˣ) : AddSubgroup (LocField w) where
  carrier := lattice K w c
  add_mem' := fun {a b} ha hb ↦ by
    rw [mem_lattice] at ha hb ⊢
    rw [mul_add]
    exact add_mem ha hb
  zero_mem' := by
    rw [mem_lattice, mul_zero]
    exact zero_mem _
  neg_mem' := fun {a} ha ↦ by
    rw [mem_lattice] at ha ⊢
    rw [mul_neg]
    exact neg_mem ha

lemma mem_latticeAddSubgroup {c : (LocField w)ˣ} {x : LocField w} :
    x ∈ latticeAddSubgroup K w c ↔ x ∈ lattice K w c := Iff.rfl

/-- The lattice `c O_w` is compact. -/
lemma isCompact_lattice (c : (LocField w)ˣ) : IsCompact (lattice K w c) := by
  have h1 : lattice K w c =
      (fun y : LocField w ↦ (c : LocField w) * y) '' (LocInt w : Set (LocField w)) := by
    ext y
    constructor
    · intro hy
      refine ⟨((c⁻¹ : (LocField w)ˣ) : LocField w) * y, mem_lattice.1 hy, ?_⟩
      change (c : LocField w) * (((c⁻¹ : (LocField w)ˣ) : LocField w) * y) = y
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · rintro ⟨z, hz, rfl⟩
      rw [mem_lattice]
      change ((c⁻¹ : (LocField w)ˣ) : LocField w) * ((c : LocField w) * z) ∈ LocInt w
      rw [← mul_assoc, Units.inv_mul, one_mul]
      exact hz
  rw [h1]
  exact (isCompact_LocInt w).image (continuous_const.mul continuous_id)

/-- A coset `b + c O_w` is open. -/
lemma isOpen_latticeCoset (b : LocField w) (c : (LocField w)ˣ) : IsOpen (latticeCoset K w b c) :=
  (Valued.isOpen_integer (LocField w)).preimage
    (continuous_const.mul (continuous_id.sub continuous_const))

/-- Membership in a coset of `c₁ O_w` in terms of the quotient by `c₁ O_w`. -/
lemma mem_latticeCoset_iff_mk_eq {c₁ : (LocField w)ˣ} {v x : LocField w} :
    x ∈ latticeCoset K w v c₁ ↔
      (QuotientAddGroup.mk x : LocField w ⧸ latticeAddSubgroup K w c₁) = QuotientAddGroup.mk v := by
  rw [eq_comm, QuotientAddGroup.eq, mem_latticeAddSubgroup, mem_lattice, mem_latticeCoset,
    neg_add_eq_sub]

/-- **Refinement of a lattice into cosets of a smaller lattice.** If `c₁ O_w ⊆ c O_w`, there is
a finite set `R ⊆ c O_w` such that the characteristic function of `c O_w` is the sum of the
characteristic functions of the cosets `v + c₁ O_w`, `v ∈ R`. -/
theorem exists_finset_lattice_eq_sum (c c₁ : (LocField w)ˣ)
    (hsub : ((c⁻¹ * c₁ : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    ∃ R : Finset (LocField w), (∀ v ∈ R, v ∈ lattice K w c) ∧
      ∀ x : LocField w, (lattice K w c).indicator (fun _ ↦ (1 : ℂ)) x =
        ∑ v ∈ R, (latticeCoset K w v c₁).indicator (fun _ ↦ (1 : ℂ)) x := by
  classical
  have hLL : lattice K w c₁ ⊆ lattice K w c := by
    intro x hx
    rw [mem_lattice] at hx ⊢
    have h1 : ((c⁻¹ : (LocField w)ˣ) : LocField w) * x =
        ((c⁻¹ * c₁ : (LocField w)ˣ) : LocField w) *
          (((c₁⁻¹ : (LocField w)ˣ) : LocField w) * x) := by
      rw [Units.val_mul, mul_assoc, ← mul_assoc (c₁ : LocField w), Units.mul_inv, one_mul]
    rw [h1]
    exact mul_mem hsub hx
  -- a finite subcover by cosets
  obtain ⟨T, hT⟩ := (isCompact_lattice K w c).elim_finite_subcover
    (fun v : lattice K w c ↦ latticeCoset K w (v : LocField w) c₁)
    (fun v ↦ isOpen_latticeCoset K w _ c₁)
    (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      rw [mem_latticeCoset, sub_self, mul_zero]
      exact zero_mem _⟩)
  -- the classes of the centres, and one representative for each class
  let mk : LocField w → LocField w ⧸ latticeAddSubgroup K w c₁ := QuotientAddGroup.mk
  let Q : Finset (LocField w ⧸ latticeAddSubgroup K w c₁) :=
    T.image (fun v : lattice K w c ↦ mk v.1)
  have hQ_mem {q : LocField w ⧸ latticeAddSubgroup K w c₁} (hq : q ∈ Q) :
      ∃ v : LocField w, v ∈ lattice K w c ∧ mk v = q := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨v.1, v.2, rfl⟩
  have hout (q : LocField w ⧸ latticeAddSubgroup K w c₁) : mk (Quotient.out q) = q :=
    Quotient.out_eq q
  refine ⟨Q.image Quotient.out, fun v hv ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨v₀, hv₀, hv₀q⟩ := hQ_mem hq
    -- `out q - v₀` lies in the small lattice
    have h1 : Quotient.out q ∈ latticeCoset K w v₀ c₁ := by
      rw [mem_latticeCoset_iff_mk_eq]
      exact (hout q).trans hv₀q.symm
    have h2 : Quotient.out q - v₀ ∈ lattice K w c := hLL (by
      rw [mem_lattice]
      exact h1)
    have h3 : Quotient.out q = (Quotient.out q - v₀) + v₀ := by ring
    rw [h3]
    exact (add_mem_lattice_iff hv₀).2 h2
  · rw [Finset.sum_image (fun q _ q' _ h ↦ by rw [← hout q, ← hout q', h])]
    have hterm (q : LocField w ⧸ latticeAddSubgroup K w c₁) :
        (latticeCoset K w (Quotient.out q) c₁).indicator (fun _ ↦ (1 : ℂ)) x =
        if mk x = q then 1 else 0 := by
      by_cases hx : x ∈ latticeCoset K w (Quotient.out q) c₁
      · rw [Set.indicator_of_mem hx, ite_eq_left (((mem_latticeCoset_iff_mk_eq K w).1 hx).trans
          (hout q))]
      · rw [Set.indicator_of_notMem hx, ite_eq_right (fun h ↦ hx
          ((mem_latticeCoset_iff_mk_eq K w).2 (h.trans (hout q).symm)))]
    simp_rw [hterm]
    by_cases hx : x ∈ lattice K w c
    · -- `x` lies in one of the cosets of the subcover
      obtain ⟨v, hvT, hxv⟩ : ∃ v ∈ T, x ∈ latticeCoset K w (v : LocField w) c₁ := by
        have := hT hx
        simpa only [Set.mem_iUnion, exists_prop] using this
      have hmem : mk x ∈ Q :=
        Finset.mem_image.2 ⟨v, hvT, ((mem_latticeCoset_iff_mk_eq K w).1 hxv).symm⟩
      rw [Set.indicator_of_mem hx]
      symm
      refine (Finset.sum_eq_single (mk x) (fun q _ hq ↦ ?_) (fun h ↦ absurd hmem h)).trans ?_
      · exact ite_eq_right (Ne.symm hq)
      · exact ite_eq_left rfl
    · rw [Set.indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun q hq ↦ ?_).symm
      rw [ite_eq_right]
      intro hxq
      obtain ⟨v₀, hv₀, hv₀q⟩ := hQ_mem hq
      have h1 : x ∈ latticeCoset K w v₀ c₁ :=
        (mem_latticeCoset_iff_mk_eq K w).2 (hxq.trans hv₀q.symm)
      have h2 : x - v₀ ∈ lattice K w c := hLL (by
        rw [mem_lattice]
        exact h1)
      have h3 : x = (x - v₀) + v₀ := by ring
      exact hx (h3 ▸ (add_mem_lattice_iff hv₀).2 h2)

end ERH.Colmez
