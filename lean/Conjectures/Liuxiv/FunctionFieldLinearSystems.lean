import Conjectures.Liuxiv.FunctionFieldPicardGroup
noncomputable section
namespace Liuxiv.FunctionFieldLinearSystems
open FunctionFieldPicardGroup FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality
open FunctionFieldRationalDivisors FunctionFieldIdeleDegree FunctionFieldPoleGrowth
open FunctionFieldDivisorFiniteness FunctionFieldIdeleClassDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def sections : Set Fˣ := {u | u.val ∈ space h D}

def system : Set (GlobalFunctionFieldPlace k F →₀ ℤ) :=
  {A | 0 ≤ A ∧ mk h A = mk h D}

def pairs (k F : Type*) [Field k] [Field F] [Algebra k F] (t : ℤ) :
    Set ((GlobalFunctionFieldPlace k F →₀ ℤ) × (GlobalFunctionFieldPlace k F →₀ ℤ)) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ weighted p.1 + weighted p.2 = t}

theorem sections_iff (u : Fˣ) :
    u ∈ sections h D ↔ 0 ≤ D + principalDivisor h u :=
  mem_space_unit h D u

theorem constant_iff (u : Fˣ) :
    u ∈ sections h 0 ↔ principalDivisor h u = 0 := by
  rw [sections_iff, zero_add]
  exact ⟨fun he => (weighted_eq_zero_iff _ h he).mp (weighted_principal h u),
    fun he => he.ge⟩

def nonzeroEquiv : sections h D ≃ {x : space h D // x ≠ 0} where
  toFun u := ⟨⟨u.val.val, u.property⟩, fun he => u.val.ne_zero (congrArg Subtype.val he)⟩
  invFun x := ⟨Units.mk0 x.val.val (fun he => x.property (Subtype.ext he)), x.val.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := rfl

theorem finite_sections : Finite (sections h D) := by
  have : Finite (space h D) := space_finite h D
  exact Finite.of_injective _ (nonzeroEquiv h D).injective

theorem card_space : Nat.card (space h D) = Nat.card k ^ ell h D := by
  have := space_finiteDimensional h D
  exact Module.natCard_eq_pow_finrank

theorem card_sections : Nat.card (sections h D) + 1 = Nat.card k ^ ell h D := by
  classical
  have : Finite (space h D) := space_finite h D
  let _ := Fintype.ofFinite (space h D)
  rw [← card_space, Nat.card_congr (nonzeroEquiv h D), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : space h D => x = 0),
    Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel Fintype.card_pos

theorem card_constants : Nat.card (sections h 0) = Nat.card k - 1 := by
  have he := card_sections h 0
  rw [ell_zero, pow_one] at he
  omega

theorem degree_mem (A : system h D) : weighted A.val = weighted D :=
  congrArg (picardDegree h) A.property.2

theorem finite_system : Finite (system h D) := by
  apply Set.Finite.to_subtype
  exact (finite_effective_degree h (weighted D)).subset fun A ha =>
    ⟨ha.1, degree_mem h D ⟨A, ha⟩⟩

def representative (A : system h D) : Fˣ :=
  ((mk_eq_iff h A.val D).mp A.property.2).choose

theorem representative_eq (A : system h D) : A.val = D + principalDivisor h (representative h D A) :=
  ((mk_eq_iff h A.val D).mp A.property.2).choose_spec

def associated (x : sections h D) : system h D :=
  ⟨D + principalDivisor h x.val, (sections_iff h D x.val).mp x.property,
    by rw [map_add, mk_principal, add_zero]⟩

theorem associated_val (x : sections h D) : (associated h D x).val = D + principalDivisor h x.val := rfl

theorem ratio (x : sections h D) :
    x.val * (representative h D (associated h D x))⁻¹ ∈ sections h 0 := by
  rw [constant_iff, principal_mul, principal_inv, ← sub_eq_add_neg, sub_eq_zero]
  exact add_left_cancel ((associated_val h D x).symm.trans (representative_eq h D _))

def split (x : sections h D) : system h D × sections h 0 :=
  (associated h D x,⟨x.val * (representative h D (associated h D x))⁻¹,ratio h D x⟩)

theorem recover (x : sections h D) :
    (split h D x).2.val * representative h D (split h D x).1 = x.val :=
  inv_mul_cancel_right _ _

theorem split_injective : Function.Injective (split h D) := by
  intro x y he
  apply Subtype.ext
  rw [← recover h D x, ← recover h D y, he]

theorem split_surjective : Function.Surjective (split h D) := by
  rintro ⟨A, c⟩
  have he : D + principalDivisor h (c.val * representative h D A) = A.val := by
    rw [principal_mul, (constant_iff h _).mp c.property, zero_add, ← representative_eq]
  let x : sections h D := ⟨c.val * representative h D A,
    (sections_iff h D _).mpr (he.symm ▸ A.property.1)⟩
  have ha : associated h D x = A := Subtype.ext he
  refine ⟨x, Prod.ext ha (Subtype.ext ?_)⟩
  change c.val * representative h D A * (representative h D (associated h D x))⁻¹ = c.val
  rw [ha, mul_inv_cancel_right]

theorem system_count :
    Nat.card (system h D) * (Nat.card k - 1) + 1 = Nat.card k ^ ell h D := by
  have he := Nat.card_congr (Equiv.ofBijective (split h D)
    ⟨split_injective h D, split_surjective h D⟩)
  rw [Nat.card_prod, card_constants] at he
  rw [← he, card_sections]

include h in
private theorem card_gt_one : 1 < Nat.card k := by
  have : Finite k := h.1
  let _ := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem system_lower (m : ℕ) (hm : riemannConstant h + m ≤ weighted D) :
    Nat.card k ^ m ≤ Nat.card (system h D) := by
  have hq := card_gt_one h
  have hr := riemann_inequality h D
  have hp := Nat.pow_le_pow_right (show 0 < Nat.card k by omega)
    (show m+1 ≤ ell h D by omega)
  rw [pow_succ, ← system_count] at hp
  have hpos : 0 < Nat.card k ^ m := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card k - 1 by omega)
  rw [Nat.mul_sub, mul_one]
  omega

include h in
theorem finite_pairs (t : ℤ) : Finite (pairs k F t) := by
  have hf := finite_effective_le h t
  apply Set.Finite.to_subtype
  apply (hf.prod hf).subset
  rintro ⟨A, B⟩ ⟨ha, hb, he⟩
  have h₁ := weighted_nonneg _ ha
  have h₂ := weighted_nonneg _ hb
  exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩

variable (P H : GlobalFunctionFieldPlace k F →₀ ℤ)

def step (P H : GlobalFunctionFieldPlace k F →₀ ℤ) (j : ℕ) :
    GlobalFunctionFieldPlace k F →₀ ℤ := H + j • P

omit [Algebra (RatFunc k) F] in
theorem degree_step (j : ℕ) :
    weighted (step P H j) = weighted H + j * weighted P := by
  rw [step, map_add, map_nsmul, nsmul_eq_mul]

omit [Algebra (RatFunc k) F] in
theorem step_injective (hp : 0 < weighted P) :
    Function.Injective (fun j => weighted (step P H j)) := by
  intro i j he
  simp only [degree_step, add_right_inj] at he
  exact Nat.cast_injective (mul_right_cancel₀ hp.ne' he : (i : ℤ) = j)

variable (n : ℕ)

omit [Algebra (RatFunc k) F] in
theorem fixed_sum (i : Fin (n+1)) :
    weighted (step P H i.val) + weighted (step P H (n-i.val)) =
      n * weighted P + 2 * weighted H := by
  rw [degree_step, degree_step, Nat.cast_sub (by omega)]
  ring

abbrev block (i : Fin (n+1)) :=
  system h (step P H i.val) × system h (step P H (n-i.val))

def pack (p : Σ i : Fin (n+1), block h P H n i) :
    pairs k F (n * weighted P + 2 * weighted H) :=
  ⟨(p.2.1.val, p.2.2.val), p.2.1.property.1, p.2.2.property.1,
    (congrArg₂ (· + ·) (degree_mem h _ p.2.1) (degree_mem h _ p.2.2)).trans
      (fixed_sum P H n p.1)⟩

theorem pack_injective (hp : 0 < weighted P) :
    Function.Injective (pack h P H n) := by
  rintro ⟨i, A, B⟩ ⟨j, C, D⟩ he
  have ha : A.val = C.val := congrArg (fun x => x.val.1) he
  have hb : B.val = D.val := congrArg (fun x => x.val.2) he
  have hij : i = j := Fin.ext (step_injective P H hp ((degree_mem h _ A).symm.trans
    ((congrArg weighted ha).trans (degree_mem h _ C))))
  subst j
  rw [show A = C from Subtype.ext ha, show B = D from Subtype.ext hb]

theorem step_lower (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H) (j : ℕ) :
    Nat.card k ^ (j * (weighted P).toNat) ≤ Nat.card (system h (step P H j)) := by
  apply system_lower
  rw [degree_step, Nat.cast_mul, Int.toNat_of_nonneg hp.le]
  exact add_le_add_left hh _

theorem block_lower (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H) (i : Fin (n+1)) :
    Nat.card k ^ (n * (weighted P).toNat) ≤ Nat.card (block h P H n i) := by
  unfold block
  rw [Nat.card_prod]
  have he := Nat.mul_le_mul (step_lower h P H hp hh i.val) (step_lower h P H hp hh (n-i.val))
  rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le (show i.val ≤ n by omega)] at he
  exact he

theorem many_pairs (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H) :
    (n+1) * (Nat.card k ^ (n * (weighted P).toNat)) ≤
      Nat.card (pairs k F (n * weighted P + 2 * weighted H)) := by
  have : Finite (pairs k F (n * weighted P + 2 * weighted H)) := finite_pairs h _
  have : ∀ i : Fin (n+1), Finite (block h P H n i) := by
    intro i
    have := finite_system h (step P H i.val)
    have := finite_system h (step P H (n-i.val))
    unfold block
    infer_instance
  apply le_trans _ (Nat.card_le_card_of_injective _ (pack_injective h P H n hp))
  rw [Nat.card_sigma]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => block_lower h P H n hp hh i))

theorem unbounded_ratio (hp : 0 < weighted P) (hh : riemannConstant h ≤ weighted H)
    (C : ℕ) :
    ∃ j : ℕ, C * (Nat.card k ^ (j * (weighted P).toNat)) <
      Nat.card (pairs k F (j * weighted P + 2 * weighted H)) := by
  have : Finite k := h.1
  refine ⟨C, lt_of_lt_of_le ?_ (many_pairs h P H C hp hh)⟩
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (pow_pos Nat.card_pos _)

theorem system_singleton (he : ell h D = 1) : Nat.card (system h D) = 1 := by
  have hq := card_gt_one h
  have hc := system_count h D
  rw [he, pow_one] at hc
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card k - 1 by omega)
  rw [one_mul]
  omega

theorem empty_iff :
    system h D = ∅ ↔ ell h D = 0 := by
  have he : (system h D).Nonempty ↔ 0 < ell h D := effective_iff h D
  rw [← Set.not_nonempty_iff_eq_empty, he]
  omega

theorem systems_equal (he : mk h D = mk h E) : system h D = system h E := by
  unfold system
  rw [he]

include h in
theorem pairs_zero :
    pairs k F 0 = {(0,0)} := by
  ext ⟨A, B⟩
  constructor
  · rintro ⟨ha, hb, he⟩
    have h₁ := weighted_nonneg A ha
    have h₂ := weighted_nonneg B hb
    change weighted A + weighted B = 0 at he
    exact Prod.ext ((weighted_eq_zero_iff A h ha).mp (by omega))
      ((weighted_eq_zero_iff B h hb).mp (by omega))
  · rintro (he : (A, B) = (0, 0))
    cases he
    exact ⟨le_rfl, le_rfl, by simp⟩

end Liuxiv.FunctionFieldLinearSystems
