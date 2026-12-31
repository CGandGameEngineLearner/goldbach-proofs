
import Mathlib.RepresentationTheory.Character

/-! Weighted lower numbering conductors. The cutoff is only an upper bound. -/

noncomputable section
namespace LFInfra.Weil
open Module Representation
universe u v w

/-- Lower numbering on a finite inertia group. Level zero is the whole group. -/
structure Filtration (I : Type*) [Group I] [Finite I] where
  level : ℕ → Subgroup I
  zero : level 0 = ⊤
  anti : Antitone level
  last : ℕ
  stop : level (last + 1) = ⊥

variable {I : Type v} [Group I] [Finite I]
  {k : Type u} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
  (F : Filtration I) (ρ : Representation k I V)

theorem Filtration.terminal {n : ℕ} (h : F.last < n) : F.level n = ⊥ :=
  bot_unique ((F.anti h).trans F.stop.le)

/-- Dimension lost on taking invariants. -/
def defect [FiniteDimensional k V] : ℚ := (finrank k V : ℚ) - finrank k ρ.invariants

variable [FiniteDimensional k V]

omit [Finite I] in
theorem defect_nonneg : 0 ≤ defect ρ :=
  sub_nonneg.mpr (Nat.cast_le.mpr ρ.invariants.finrank_le)

omit [Finite I] in
theorem defect_zero_iff : defect ρ = 0 ↔ ∀ g, ρ g = 1 := by
  rw [defect, sub_eq_zero, Nat.cast_inj]
  constructor
  · intro h g
    have ht := Submodule.eq_top_of_finrank_eq h.symm
    apply LinearMap.ext
    intro x
    have hx : x ∈ ρ.invariants := ht.symm ▸ Submodule.mem_top
    exact (mem_invariants ρ x).mp hx g
  · intro h
    have ht : ρ.invariants = ⊤ := top_unique fun x _ g => by rw [h]; rfl
    rw [ht, finrank_top]

omit [Finite I] in
theorem defect_restrict_zero_iff (H : Subgroup I) :
    defect (ρ.comp H.subtype) = 0 ↔ H ≤ ρ.ker := by
  rw [defect_zero_iff]
  exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.property⟩

omit [Finite I] [FiniteDimensional k V] in
theorem invariants_top_restrict :
    invariants (ρ.comp (⊤ : Subgroup I).subtype) = ρ.invariants := by
  ext x
  exact ⟨fun h g => h ⟨g, trivial⟩, fun h g => h g.val⟩

def swan : ℚ :=
  ∑ j ∈ Finset.range F.last, (Nat.card (F.level (j+1)) : ℚ) / Nat.card I *
    defect (ρ.comp (F.level (j+1)).subtype)

def artin : ℚ := swan F ρ + defect ρ

theorem weight_pos (H : Subgroup I) : 0 < (Nat.card H : ℚ) / Nat.card I :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

theorem swan_nonneg : 0 ≤ swan F ρ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (weight_pos _).le (defect_nonneg _)

theorem artin_nonneg : 0 ≤ artin F ρ := add_nonneg (swan_nonneg F ρ) (defect_nonneg ρ)

/-- Nonnegative rational form with the same underlying rational value. -/
def swanNN : ℚ≥0 := ⟨swan F ρ, swan_nonneg F ρ⟩

def artinNN : ℚ≥0 := ⟨artin F ρ, artin_nonneg F ρ⟩

/-- Increasing the cutoff does not change the conductor. -/
theorem swan_eq_sum {m : ℕ} (hm : F.last ≤ m) :
    swan F ρ = ∑ j ∈ Finset.range m, (Nat.card (F.level (j+1)) : ℚ) / Nat.card I *
      ((finrank k V : ℚ) - finrank k (invariants (ρ.comp (F.level (j+1)).subtype))) := by
  unfold swan
  apply Finset.sum_subset (Finset.range_mono hm)
  intro j _ hj
  have he := F.terminal (n := j+1) (by simp only [Finset.mem_range] at hj; lia)
  rw [he, (defect_restrict_zero_iff ρ _).mpr bot_le, mul_zero]

theorem swan_ext {F' : Filtration I} (h : ∀ n, F.level n = F'.level n) :
    swan F ρ = swan F' ρ := by
  rw [swan_eq_sum _ _ (le_max_left F.last F'.last),
    swan_eq_sum _ _ (le_max_right F.last F'.last)]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]

theorem swan_zero_iff : swan F ρ = 0 ↔ F.level 1 ≤ ρ.ker := by
  unfold swan
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_nonneg (weight_pos _).le (defect_nonneg _))]
  constructor
  · intro h
    by_cases hm : F.last = 0
    · rw [F.terminal (by lia)]
      exact bot_le
    exact (defect_restrict_zero_iff ρ _).mp
      ((mul_eq_zero.mp (h 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm)))).resolve_left
        (weight_pos _).ne')
  · intro h j _
    rw [(defect_restrict_zero_iff ρ _).mpr ((F.anti (Nat.succ_pos j)).trans h), mul_zero]

theorem swan_trivial : swan F (trivial k I V) = 0 :=
  (swan_zero_iff _ _).mpr fun _ _ => rfl

theorem artin_trivial : artin F (trivial k I V) = 0 := by
  rw [artin, swan_trivial, (defect_zero_iff _).mpr (fun _ => rfl), add_zero]

section Sum
variable {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  (τ : Representation k I U)

omit [Finite I] [FiniteDimensional k V] [FiniteDimensional k U] in
theorem invariants_prod : (ρ.prod τ).invariants = ρ.invariants.prod τ.invariants := by
  ext x
  exact ⟨fun h => ⟨fun g => congrArg Prod.fst (h g), fun g => congrArg Prod.snd (h g)⟩,
    fun h g => Prod.ext (h.1 g) (h.2 g)⟩

omit [Finite I] in
theorem defect_prod : defect (ρ.prod τ) = defect ρ + defect τ := by
  unfold defect
  rw [invariants_prod, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_prod,
    Nat.cast_add, Nat.cast_add]
  ring

theorem swan_prod : swan F (ρ.prod τ) = swan F ρ + swan F τ := by
  unfold swan
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← defect_prod]
  rfl

theorem artin_prod : artin F (ρ.prod τ) = artin F ρ + artin F τ := by
  rw [artin, swan_prod, defect_prod, artin, artin]
  ring
end Sum

section Trace
variable [CharZero k]

/-- The character identity for a single group, in the universe of bundled FDRep. -/
theorem sum_trace_sub_fd {U : Type u} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [Fintype I] (τ : Representation k I U) :
    ∑ g, ((finrank k U : k) - LinearMap.trace k U (τ g)) = Nat.card I * (defect τ : k) := by
  have hn : (Nat.card I : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have hav : (Nat.card I : k)⁻¹ * ∑ g, LinearMap.trace k U (τ g) =
      (finrank k τ.invariants : k) :=
    FDRep.average_char_eq_finrank_invariants (FDRep.of τ)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, defect, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast,
    mul_sub, ← hav, mul_inv_cancel_left₀ hn]

/-- Use coordinates only to enter FDRep. The space of ρ can live in any universe. -/
theorem sum_trace_sub [Fintype I] :
    ∑ g, ((finrank k V : k) - LinearMap.trace k V (ρ g)) = Nat.card I * (defect ρ : k) := by
  let e := (finBasis k V).equivFun
  let τ : Representation k I (Fin (finrank k V) → k) := e.conjRingEquiv.toMonoidHom.comp ρ
  have hmap : ρ.invariants.map e.toLinearMap = τ.invariants := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩ g
      change e (ρ g (e.symm (e x))) = e x
      rw [e.symm_apply_apply, show ρ g x = x from hx g]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      intro g
      apply e.injective
      rw [e.apply_symm_apply]
      exact hy g
  have hd : defect τ = defect ρ := by
    rw [defect, defect, ← e.finrank_eq, (e.ofSubmodules _ _ hmap).finrank_eq]
  rw [← hd, ← sum_trace_sub_fd τ]
  apply Finset.sum_congr rfl
  intro g _
  rw [← e.finrank_eq, ← LinearMap.trace_conj' (ρ g) e]
  rfl

/-- Transport to the coefficient field. No ordering of that field is required. -/
theorem swan_eq_trace :
    (swan F ρ : k) = (Nat.card I : k)⁻¹ * ∑ j ∈ Finset.range F.last,
      letI := Fintype.ofFinite (F.level (j+1))
      ∑ s : F.level (j+1), ((finrank k V : k) - LinearMap.trace k V (ρ s.val)) := by
  rw [swan, Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let := Fintype.ofFinite (F.level (j+1))
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    div_eq_mul_inv, mul_comm _ (Nat.card I : k)⁻¹, mul_assoc, ← sum_trace_sub]
  rfl

/-- The Artin trace formula adds the full inertia term at level zero. -/
theorem artin_eq_trace :
    (artin F ρ : k) = (Nat.card I : k)⁻¹ * ∑ j ∈ Finset.range (F.last + 1),
      letI := Fintype.ofFinite (F.level j)
      ∑ s : F.level j, ((finrank k V : k) - LinearMap.trace k V (ρ s.val)) := by
  rw [artin, Rat.cast_add, swan_eq_trace, Finset.sum_range_succ', mul_add]
  congr 1
  let := Fintype.ofFinite (F.level 0)
  have h := sum_trace_sub (ρ.comp (F.level 0).subtype)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h
  rw [h, F.zero, Subgroup.card_top, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    defect, defect, invariants_top_restrict]
end Trace

/-- A single positive-depth plateau, including the empty plateau at b = 0. -/
def plateau (H : Subgroup I) (b : ℕ) : Filtration I where
  level i := if i = 0 then ⊤ else if i ≤ b then H else ⊥
  zero := by simp
  anti := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | lia
  last := b
  stop := by simp

theorem swan_plateau (H : Subgroup I) (b : ℕ) :
    swan (plateau H b) ρ =
      b * ((Nat.card H : ℚ) / Nat.card I * defect (ρ.comp H.subtype)) := by
  unfold swan
  change (∑ i ∈ Finset.range b, _) = _
  rw [← nsmul_eq_mul, ← Finset.card_range b, ← Finset.sum_const, Finset.card_range]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (plateau H b).level (i+1) = H := by
    simp [plateau, show i + 1 ≤ b from Finset.mem_range.mp hi]
  rw [h]

theorem swan_full (b : ℕ) : swan (plateau ⊤ b) ρ = b * defect ρ := by
  rw [swan_plateau, Subgroup.card_top, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    one_mul, defect, invariants_top_restrict]
  rfl

omit [Finite I] in
theorem defect_line (hd : finrank k V = 1) (h : ¬ ∀ g, ρ g = 1) : defect ρ = 1 := by
  have hn : finrank k ρ.invariants ≠ finrank k V := by
    intro he
    exact h ((defect_zero_iff ρ).mp (by rw [defect, he, sub_self]))
  have hl := Nat.lt_of_le_of_ne ρ.invariants.finrank_le hn
  rw [defect, hd, show finrank k ρ.invariants = 0 by lia, Nat.cast_one, Nat.cast_zero, sub_zero]

theorem swan_line (b : ℕ) (hd : finrank k V = 1) (h : ¬ ∀ g, ρ g = 1) :
    swan (plateau ⊤ b) ρ = b := by
  rw [swan_full, defect_line ρ hd h, mul_one]

variable (k I)

/-- Coordinates of the left regular representation in the group basis. -/
def regularCoordinates : MonoidAlgebra k I ≃ₗ[k] (I → k) :=
  (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k I)

theorem regular_translate (g : I) (x : MonoidAlgebra k I) (t : I) :
    regularCoordinates I k (leftRegular k I g x) t = regularCoordinates I k x (g⁻¹ * t) :=
  coeff_ofMulAction g x t

/-- Evaluation at the identity identifies the invariant vectors with constants. -/
def regularFixed : (leftRegular k I).invariants ≃ₗ[k] k where
  toFun x := regularCoordinates I k x.val 1
  invFun a := ⟨(regularCoordinates I k).symm fun _ => a, by
    intro g
    apply (regularCoordinates I k).injective
    funext i
    rw [regular_translate, LinearEquiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply (regularCoordinates I k).injective
    funext i
    rw [LinearEquiv.apply_symm_apply]
    have h := regular_translate I k i x.val i
    rw [show leftRegular k I i x.val = x.val from x.property i, inv_mul_cancel] at h
    exact h.symm
  right_inv a := by simp
  map_add' x y := by simp
  map_smul' a x := by simp

/-- In particular this gives b(p−1) on C_p with break b. -/
theorem swan_regular (b : ℕ) :
    swan (plateau ⊤ b) (leftRegular k I) = b * ((Nat.card I : ℚ) - 1) := by
  let := Fintype.ofFinite I
  rw [swan_full, defect, (regularFixed I k).finrank_eq, finrank_self,
    (regularCoordinates I k).finrank_eq, finrank_pi, Fintype.card_eq_nat_card, Nat.cast_one]

end LFInfra.Weil
