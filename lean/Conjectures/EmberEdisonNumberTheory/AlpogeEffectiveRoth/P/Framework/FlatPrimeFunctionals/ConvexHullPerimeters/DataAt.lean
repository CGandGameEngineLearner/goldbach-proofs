module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.TellSetoid

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem univIff [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : TellCondition Γ σ) (hσ' : TellCondition Γ σ') (ht : TellCondition_2 Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ submoduleCard_2 ρ + submoduleCard_2 σ' ≤ submoduleCard_2 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.cardLeFactorial g a) = hσ'.cardLeFactorial g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have homogeneousComponentMemMove : ∀ b : Quotient σ', ∃ g, hσ'.cardLeFactorial g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using homogeneousComponentMemMove
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.cardLeFactorial (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.cardLeFactorial (g p.1)⁻¹ p.2
  have hback : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← hback p, hp, hback]
    refine Prod.ext h1 (Subtype.ext ((hσ.cardLeFactorial (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [submoduleCard_2, submoduleCard_2, submoduleCard_2, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem setoidEqZero [Nonempty Ω] : submoduleCard_2 (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [submoduleCard_2, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem integralIdentityIdentity_18 (y : V → EuclideanPlane) (k : A → EuclideanPlane) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    integralIdentity (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = integralIdentity y D + integralIdentity k M := by
  rw [integralIdentity, integralIdentity, integralIdentity, ← addIdentity_94 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def dataAt (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlane) (k : A ⊕ C → EuclideanPlane) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem vleftBound_9 : Vleft (k ∘ .inl) ≤ Vleft k :=
  vleftBound _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem dataAtBound_2 [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : TellCondition Γ (s u))
    (hσ' : TellCondition Γ σ') (ht : TellCondition_2 Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B (s u)) + (Vleft k - Vleft (k ∘ .inl)) * submoduleCard_2 σ' ≤
      polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B σ') + (Vleft k - Vleft (k ∘ .inl)) * submoduleCard_2 (s u) := by
  classical
  obtain ⟨ρ, hρ, hLamBound_4, hCStrictBound_2⟩ := univIff hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let toLexIdentity : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have elimPos : toLexIdentity.Nonempty := univ_nonempty.map
  have tell := integralIdentityBound_2 G w (fun p => y p.1 + k p.2) (κ := dataAt s B σ') (σ := ρ) (hD.product elimPos)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : integralIdentity k toLexIdentity = Vleft (k ∘ .inl) := by
      rw [vleftEqRange, integralIdentity, Set.range_comp]
      simp [toLexIdentity]
    have hIntegralIdentityEqVleft : integralIdentity k univ = Vleft k := by rw [vleftEqRange, integralIdentity, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), integralIdentityIdentity_18 y k hD elimPos,
      integralIdentityIdentity_18 y k hD (elimPos.mono (subset_univ _)), hvol, hIntegralIdentityEqVleft] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have locInProof_2 := inrLe G w (fun p => y p.1 + k p.2) (κ := setoidInProof_8 (dataAt s B σ') (D ×ˢ univ) ρ)
      (κ' := dataAt s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left hCStrictBound_2 (sub_nonneg.2 (vleftBound_9 k))]
    rintro ⟨v, a | c⟩
    · exact setoidBound_3 ..
    by_cases hvImpl : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [setoidIdentity_8 _ _ (by simp [D, hvImpl, hvu])]
        simp only [dataAt, hvImpl, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact hLamBound_4
      · refine (setoidBound_3 ..).trans ?_
        simp only [dataAt, hvImpl, ite_true, sup_eq_left.2 ((hnext v hvImpl).resolve_left hvu)]
        exact le_sup_left
    · simp [dataAt, hvImpl]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem dataAtBound [Nonempty Ω] [Nonempty A] (hs : ∀ v, TellCondition Γ (s v)) (ht : ∀ v ∈ B, TellCondition_2 Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B (s u)) ≤
      polynomialElimPos G w (fun p => y p.1 + k p.2) (dataAt s B ⊤) + (Vleft k - Vleft (k ∘ .inl)) * submoduleCard_2 (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | hNeInProof
  · have step := dataAtBound_2 G w y k hu (hs u) setoidInProof_11 ((ht u hu).mono le_top) le_top
      fun v hvImpl => .inl (by simpa using filter_eq_empty_iff.1 h0 hvImpl)
    rwa [setoidEqZero, mul_zero, add_zero] at step
  · obtain ⟨u', hu', hminImpl⟩ := exists_min_image _ ξ hNeInProof
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := dataAtBound_2 G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v hvImpl =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v hvImpl (hminImpl v (mem_filter.2 ⟨hvImpl, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
