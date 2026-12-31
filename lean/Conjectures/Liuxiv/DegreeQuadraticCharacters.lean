import Mathlib

/-!
# Quadratic characters and the image of the degree map

For the divisor class computations in Liu, liuxiv:2612.0205v1, pp. 21, 29, 62.
We split off a generator of the actual image of the degree homomorphism.
In particular a degree-one class is never needed.
-/

noncomputable section
namespace Liuxiv.DegreeQuadraticCharacters

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def twice (A : Type*) [AddCommGroup A] : A →+ A :=
  AddMonoidHom.mk' (fun x => x + x) (by intro x y; abel)

abbrev ModTwo (A : Type*) [AddCommGroup A] := A ⧸ (twice A).range

abbrev Torsion (A : Type*) [AddCommGroup A] := (twice A).ker

def project (A : Type*) [AddCommGroup A] : A →+ ModTwo A :=
  QuotientAddGroup.mk' (twice A).range

theorem twice_apply (x : A) : twice A x = x + x := rfl

theorem torsion_iff (x : A) : x ∈ Torsion A ↔ x + x = 0 := Iff.rfl

theorem project_surjective : Function.Surjective (project A) :=
  QuotientAddGroup.mk'_surjective _

theorem project_zero (x : A) : project A x = 0 ↔ ∃ y, x = y+y := by
  rw [project, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact exists_congr fun _ => eq_comm

theorem project_eq (x y : A) : project A x = project A y ↔ ∃ z, x-y = z+z := by
  rw [← sub_eq_zero, ← map_sub, project_zero]

theorem exponent (x : ModTwo A) : x+x = 0 := by
  obtain ⟨a, rfl⟩ := project_surjective x
  rw [← map_add, project_zero]
  exact ⟨a, rfl⟩

theorem sign (ψ : AddChar (ModTwo A) ℂ) (x : ModTwo A) : ψ x ^ 2 = 1 := by
  rw [sq, ← ψ.map_add_eq_mul, exponent, ψ.map_zero_eq_one]

/-- A quadratic character kills the range of doubling. -/
def descend (χ : AddChar A ℂ) (hs : ∀ x, χ x ^ 2 = 1) : AddChar (ModTwo A) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift (twice A).range χ.toAddMonoidHom (by
      rintro _ ⟨a, rfl⟩
      change χ (a + a) = 1
      rw [χ.map_add_eq_mul, ← sq, hs])

theorem descend_apply (χ : AddChar A ℂ) (hs : ∀ x, χ x ^ 2 = 1) (x : A) :
    descend χ hs (project A x) = χ x := rfl

def induced (f : A →+ B) : ModTwo A →+ ModTwo B :=
  QuotientAddGroup.lift (twice A).range ((project B).comp f) (by
    rintro _ ⟨a, rfl⟩
    change project B (f (a + a)) = 0
    rw [map_add, map_add, exponent])

theorem induced_apply (f : A →+ B) (x : A) :
    induced f (project A x) = project B (f x) := rfl

theorem finite_card [Finite A] : Nat.card (ModTwo A) = Nat.card (Torsion A) := by
  have e := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (twice A)).toEquiv
  have hk := (twice A).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [e, mul_comm] at hk
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((twice A).range.card_eq_card_quotient_mul_card_addSubgroup.symm.trans hk)

variable (δ : A →+ ℤ)

/-- Lift an additive generator of the subgroup of degrees, also for the zero map. -/
theorem generator : ∃ b : A, ∀ x, ∃ n : ℤ, δ x = n • δ b := by
  obtain ⟨⟨_, b, rfl⟩, h⟩ := IsAddCyclic.exists_generator (α := δ.range)
  refine ⟨b, fun x => ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (h ⟨δ x, x, rfl⟩)
  exact ⟨n, congrArg Subtype.val hn.symm⟩

theorem split (b : A) (hb : ∀ x, ∃ n : ℤ, δ x = n • δ b) (x : A) :
    ∃ k : δ.ker, ∃ n : ℤ, x = k.val + n • b := by
  obtain ⟨n, hn⟩ := hb x
  have hk : x - n • b ∈ δ.ker := by rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hn, sub_self]
  exact ⟨⟨_, hk⟩, n, (sub_add_cancel x _).symm⟩

theorem parity (n : ℤ) (x : ModTwo A) : n • x = 0 ∨ n • x = x := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl (by rw [add_smul, exponent])
  · right
    rw [two_mul, add_smul, add_smul, exponent, one_smul, zero_add]

def cover (b : A) (p : Bool × ModTwo δ.ker) : ModTwo A :=
  induced δ.ker.subtype p.2 + if p.1 then project A b else 0

theorem cover_surjective (b : A) (hb : ∀ x, ∃ n : ℤ, δ x = n • δ b) :
    Function.Surjective (cover δ b) := by
  intro y
  obtain ⟨x, rfl⟩ := project_surjective y
  obtain ⟨k, n, rfl⟩ := split δ b hb x
  rw [map_add, map_zsmul]
  rcases parity n (project A b) with h | h
  · exact ⟨(false, project _ k), by rw [h]; rfl⟩
  · exact ⟨(true, project _ k), by rw [h]; rfl⟩

theorem torsion_kernel (x : Torsion A) : x.val ∈ δ.ker := by
  have h := congrArg δ ((torsion_iff _).mp x.property)
  rw [map_add, map_zero] at h
  rw [AddMonoidHom.mem_ker]
  omega

def restrict : Torsion A ≃ Torsion δ.ker where
  toFun x := ⟨⟨x.val, torsion_kernel δ x⟩, (torsion_iff _).mpr
    (Subtype.ext ((torsion_iff _).mp x.property))⟩
  invFun y := ⟨y.val.val, (torsion_iff _).mpr
    (congrArg Subtype.val ((torsion_iff _).mp y.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (hf : Finite δ.ker)

include δ hf in
theorem finite_torsion : Finite (Torsion A) :=
  Finite.of_equiv (Torsion δ.ker) (restrict δ).symm

include δ hf in
theorem finite_quotient : Finite (ModTwo A) := by
  obtain ⟨b, hb⟩ := generator δ
  exact Finite.of_surjective _ (cover_surjective δ b hb)

include hf in
theorem bound :
    Nat.card (ModTwo A) ≤ 2 * Nat.card (Torsion A) := by
  obtain ⟨b, hb⟩ := generator δ
  have h := Nat.card_le_card_of_surjective _ (cover_surjective δ b hb)
  rw [Nat.card_prod, finite_card (A := δ.ker), ← Nat.card_congr (restrict δ)] at h
  simpa using h

theorem dual_card [Finite A] : Nat.card (AddChar A ℂ) = Nat.card A := by
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

include δ hf in
theorem dual_bound :
    Nat.card (AddChar (ModTwo A) ℂ) ≤ 2 * Nat.card (Torsion A) := by
  have := finite_quotient δ hf
  rw [dual_card]
  exact bound δ hf

abbrev Index (A : Type*) [AddCommGroup A] := Bool × Torsion A

variable (f : Index A → AddChar (ModTwo A) ℂ) (hi : Function.Injective f)

include δ hf hi in
/-- The upper bound forces an injective family of this size to exhaust the dual. -/
theorem complete : Function.Bijective f := by
  have := finite_quotient δ hf
  let _ := Fintype.ofFinite (ModTwo A)
  refine (Nat.bijective_iff_injective_and_card f).mpr ⟨hi, le_antisymm ?_ ?_⟩
  · exact Nat.card_le_card_of_injective _ hi
  · unfold Index
    rw [Nat.card_prod]
    simpa using dual_bound δ hf

include δ hf hi in
theorem criterion (x : A) : (∀ i, f i (project A x) = 1) ↔ ∃ y : A, x = y+y := by
  have := finite_quotient δ hf
  rw [← project_zero, ← AddChar.forall_apply_eq_zero]
  constructor
  · intro h ψ
    obtain ⟨i, rfl⟩ := (complete δ hf f hi).surjective ψ
    exact h i
  · exact fun h i => h (f i)

include δ hf hi in
theorem distinct (x y : A) (hne : ¬∃ z : A, x-y = z+z) :
    ∃ i, f i (project A x) ≠ f i (project A y) := by
  by_contra! he
  apply hne
  apply (criterion δ hf f hi _).mp
  intro i
  rw [map_sub, (f i).map_sub_eq_div, he]
  rw [← (f i).map_sub_eq_div, sub_self, AddChar.map_zero_eq_one]

/-- An element whose double has degree zero already has degree zero. -/
theorem induced_injective : Function.Injective (induced δ.ker.subtype) := by
  intro x y h
  obtain ⟨a, rfl⟩ := project_surjective x
  obtain ⟨b, rfl⟩ := project_surjective y
  rw [induced_apply, induced_apply, project_eq] at h
  obtain ⟨z, hz⟩ := h
  have hk : z ∈ δ.ker := by
    have hd := congrArg δ hz
    rw [map_sub, map_add, (show δ (δ.ker.subtype a) = 0 from a.property),
      (show δ (δ.ker.subtype b) = 0 from b.property)] at hd
    rw [AddMonoidHom.mem_ker]
    omega
  exact (project_eq a b).mpr ⟨⟨z, hk⟩, Subtype.ext hz⟩

theorem odd_degree (b : A) (hb : ∀ x, ∃ n : ℤ, δ x = n • δ b) (hd : δ b ≠ 0)
    (x y : ModTwo δ.ker) :
    induced δ.ker.subtype x ≠ induced δ.ker.subtype y + project A b := by
  obtain ⟨v, rfl⟩ := project_surjective x
  obtain ⟨w, rfl⟩ := project_surjective y
  rw [induced_apply, induced_apply, ← map_add, Ne, project_eq]
  rintro ⟨a, ha⟩
  obtain ⟨n, hn⟩ := hb a
  have he := congrArg δ ha
  rw [map_sub, map_add, map_add, (show δ (δ.ker.subtype v) = 0 from v.property),
    (show δ (δ.ker.subtype w) = 0 from w.property), hn, zsmul_eq_mul] at he
  have hu : (-1 : ℤ) * δ b = (n + n) * δ b := by
    rw [neg_one_mul, add_mul]
    simpa using he
  have := mul_right_cancel₀ hd hu
  omega

theorem cover_injective (b : A) (hb : ∀ x, ∃ n : ℤ, δ x = n • δ b) (hd : δ b ≠ 0) :
    Function.Injective (cover δ b) := by
  rintro ⟨e, x⟩ ⟨e', y⟩ h
  cases e <;> cases e' <;> simp only [cover, Bool.false_eq_true, ↓reduceIte,
    add_zero, add_left_inj] at h
  · exact Prod.ext rfl (induced_injective δ h)
  · exact (odd_degree δ b hb hd x y h).elim
  · exact (odd_degree δ b hb hd y x h.symm).elim
  · exact Prod.ext rfl (induced_injective δ h)

include hf in
theorem exact_card (hn : ∃ a, δ a ≠ 0) :
    Nat.card (ModTwo A) = 2 * Nat.card (Torsion A) := by
  obtain ⟨b, hb⟩ := generator δ
  obtain ⟨a, ha⟩ := hn
  have hd : δ b ≠ 0 := by
    intro hz
    obtain ⟨n, he⟩ := hb a
    exact ha (by rw [he, hz, smul_zero])
  let e := Equiv.ofBijective (cover δ b) ⟨cover_injective δ b hb hd, cover_surjective δ b hb⟩
  rw [← Nat.card_congr e, Nat.card_prod, finite_card (A := δ.ker), ← Nat.card_congr (restrict δ)]
  simp

end Liuxiv.DegreeQuadraticCharacters
