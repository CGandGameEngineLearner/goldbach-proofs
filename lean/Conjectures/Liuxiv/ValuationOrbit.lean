import Conjectures.Liuxiv.AbsoluteInertia
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Existence of geometric Frobenius in a decomposition group

Liu v2, Set-up 2.1(1), (6), pp. 7, 9, and (25.11), p. 391.
Work in the ring of elements whose entire Galois orbit is integral.
An explicit denominator argument extends the residue action to the full
valuation ring. The inverse of the arithmetic lift has positive degree.
-/

noncomputable section
namespace Liuxiv.ValuationOrbit
open AbsoluteInertia FunctionFieldWeilProjection IsLocalRing
open scoped Pointwise
variable {F : Type*} [Field F]

open Filter
/-- At a given residue, either a power is one or at most one exponent is bad. -/
theorem avoid (x : F) :
    ∀ᶠ n : ℕ in atTop, x ^ (n.factorial + 1) - x + 1 ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hp : ∃ m : ℕ, 0 < m ∧ x ^ m = 1
  · obtain ⟨m, hm, he⟩ := hp
    filter_upwards [eventually_ge_atTop m] with n hn
    have hd := Nat.dvd_factorial hm hn
    have h : x ^ n.factorial = 1 := by
      obtain ⟨a, ha⟩ := hd
      rw [ha, pow_mul, he, one_pow]
    rw [pow_succ, h, one_mul, sub_self, zero_add]
    exact one_ne_zero
  by_cases hb : ∃ m : ℕ, x ^ (m + 1) - x + 1 = 0
  · obtain ⟨m, hm⟩ := hb
    filter_upwards [eventually_gt_atTop m] with n hn
    intro h
    have he : x ^ (n.factorial + 1) = x ^ (m + 1) := by
      exact sub_left_inj.mp (add_right_cancel (h.trans hm.symm))
    have hlt := hn.trans_le (Nat.self_le_factorial n)
    refine hp ⟨n.factorial - m, Nat.sub_pos_of_lt hlt, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero (m + 1) hx)
    rw [← pow_add, ← add_assoc, Nat.sub_add_cancel hlt.le, he, one_mul]
  exact Eventually.of_forall fun n h => hb ⟨n.factorial, h⟩

variable (A : ValuationSubring F)

theorem inverse_mem (x : A) (hx : residue A x ≠ 0) : (x.val)⁻¹ ∈ A := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit x).mp hx)
  have he : x.val * y.val = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right he]
  exact y.property

/-- At poles, divide the denominator by its leading power before reducing. -/
theorem denominator (x : F) :
    ∀ᶠ n : ℕ in atTop,
      let d := x ^ (n.factorial + 1) - x + 1
      d⁻¹ ∈ A ∧ x * d⁻¹ ∈ A ∧ (x ∈ A → d ∈ A ∧ d ≠ 0) := by
  by_cases hx : x ∈ A
  · let a : A := ⟨x, hx⟩
    filter_upwards [avoid (residue A a)] with n hn
    let d := a ^ (n.factorial + 1) - a + 1
    have h : residue A d ≠ 0 := by simpa only [d, map_add, map_sub, map_pow, map_one] using hn
    have hi := inverse_mem A d h
    exact ⟨hi, A.toSubring.mul_mem hx hi, fun _ => ⟨d.property, fun hz =>
      h (by rw [show d = 0 from Subtype.ext hz, map_zero])⟩⟩
  · have hu := hx
    have hx := (A.mem_or_inv_mem x).resolve_left hu
    let a : A := ⟨x⁻¹, hx⟩
    have ha : residue A a = 0 := by
      by_contra h
      have hi := inverse_mem A a h
      exact hu (by simpa [a] using hi)
    have h0 : x ≠ 0 := fun hz => hu (hz.symm ▸ A.zero_mem)
    apply Eventually.of_forall
    intro n
    let d := 1 - a ^ n.factorial + a ^ (n.factorial + 1)
    have hd : residue A d ≠ 0 := by simp [d, ha, Nat.factorial_ne_zero]
    have hi := inverse_mem A d hd
    have he : x ^ (n.factorial + 1) - x + 1 = x ^ (n.factorial + 1) * d.val := by
      change _ = _ * (1 - (x⁻¹) ^ n.factorial + (x⁻¹) ^ (n.factorial + 1))
      rw [mul_add, mul_sub, mul_one, inv_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ h0),
        pow_succ, mul_comm (x ^ n.factorial), mul_inv_cancel_right₀ (pow_ne_zero _ h0)]
    dsimp only
    rw [he, mul_inv, ← inv_pow]
    refine ⟨A.toSubring.mul_mem (A.pow_mem hx _) hi, ?_, fun h => (hu h).elim⟩
    rw [← mul_assoc, pow_succ', ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    exact A.toSubring.mul_mem (A.pow_mem hx _) hi

variable {k : Type*} [Field k] [Algebra k F] (v : GlobalFunctionFieldPlace k F) (V : Above v)

def orbitRing : Subalgebra v.valSubring (SeparableClosure F) :=
  let R := ⨅ g : Absolute F, V.val.toSubring.toSubsemiring.comap g.toRingEquiv.toRingHom
  let B : Subalgebra v.valSubring (SeparableClosure F) := ⟨R, by
    intro a
    apply Subsemiring.mem_iInf.mpr
    intro g
    change g (algebraMap v.valSubring (SeparableClosure F) a) ∈ V.val
    rw [IsScalarTower.algebraMap_apply v.valSubring F (SeparableClosure F), AlgEquiv.commutes]
    exact (V.property _).mpr a.property⟩
  B.copy {x | ∀ g : Absolute F, g x ∈ V.val} (by
    ext x
    change (∀ g : Absolute F, g x ∈ V.val) ↔ x ∈ R
    symm
    unfold R
    rw [Subsemiring.mem_iInf]
    rfl)

theorem mem_base (a : orbitRing v V) : a.val ∈ V.val := a.property 1

theorem clear_denominator (x : SeparableClosure F) (hx : x ∈ V.val) :
    ∃ a b : orbitRing v V, b.val ≠ 0 ∧ b.val⁻¹ ∈ V.val ∧ x * b.val = a.val := by
  classical
  let S := ((minpoly F x).aroots (SeparableClosure F)).toFinset
  obtain ⟨n, hn⟩ := ((eventually_all_finite S.finite_toSet).mpr
    (fun y _ => denominator V.val y)).exists
  have hb (g : Absolute F) : g x ∈ (S : Set (SeparableClosure F)) := by
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_aroots, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), rfl⟩
  let d := x ^ (n.factorial + 1) - x + 1
  have hd : d ∈ V.val ∧ d ≠ 0 := (hn _ (hb 1)).2.2 hx
  have hd' : d⁻¹ ∈ orbitRing v V := by
    intro g
    simp only [map_inv₀, d, map_add, map_sub, map_pow, map_one]
    exact (hn _ (hb g)).1
  have ha : x * d⁻¹ ∈ orbitRing v V := by
    intro g
    simp only [map_mul, map_inv₀, d, map_add, map_sub, map_pow, map_one]
    exact (hn _ (hb g)).2.1
  exact ⟨⟨_, ha⟩, ⟨_, hd'⟩, inv_ne_zero hd.2, (inv_inv d).symm ▸ hd.1, rfl⟩

instance orbitAction : MulSemiringAction (Absolute F) (orbitRing v V) where
  smul g x := ⟨g x.val, fun s => x.property (s * g)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g x y := Subtype.ext (map_add g x.val y.val)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g x y := Subtype.ext (map_mul g x.val y.val)

instance orbitComm : SMulCommClass (Absolute F) v.valSubring (orbitRing v V) where
  smul_comm g a x := Subtype.ext (map_smul (g.restrictScalars v.valSubring).toLinearMap a x.val)

instance orbitInvariant : Algebra.IsInvariant v.valSubring (orbitRing v V) (Absolute F) where
  isInvariant b hb := by
    have h : ∀ g : Absolute F, g b.val = b.val := fun g => congrArg Subtype.val (hb g)
    have hf : b.val ∈ (⊥ : IntermediateField F (SeparableClosure F)) := by
      rw [← InfiniteGalois.fixedField_bot]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr (fun g _ => h g)
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hf
    have hmem : x ∈ v.valSubring := (V.property x).mp (hx.symm ▸ mem_base v V b)
    refine ⟨⟨x, hmem⟩, Subtype.ext ?_⟩
    change algebraMap v.valSubring (SeparableClosure F) ⟨x, hmem⟩ = b.val
    rw [IsScalarTower.algebraMap_apply v.valSubring F (SeparableClosure F)]
    exact hx

theorem action_continuous [TopologicalSpace (orbitRing v V)] [DiscreteTopology (orbitRing v V)] :
    ContinuousSMul (Absolute F) (orbitRing v V) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro b
  have he : MulAction.stabilizer (Absolute F) b = MulAction.stabilizer (Absolute F) b.val := by
    ext g
    exact ⟨fun h => congrArg Subtype.val (show g • b = b from h), fun h => Subtype.ext h⟩
  rw [he]
  exact stabilizer_isOpen_of_isIntegral _

def reduce : orbitRing v V →+* ResidueField V.val :=
  (residue V.val).comp ((orbitRing v V).val.toRingHom.codRestrict V.val.toSubring (mem_base v V))

abbrev prime := RingHom.ker (reduce v V)

theorem integral : Algebra.IsIntegral v.valSubring (orbitRing v V) := by
  let : TopologicalSpace (orbitRing v V) := ⊥
  have : DiscreteTopology (orbitRing v V) := ⟨rfl⟩
  have := action_continuous v V
  exact Algebra.IsInvariant.isIntegral_of_profinite (G := Absolute F)

theorem reduce_ne (b : orbitRing v V) :
    reduce v V b ≠ 0 ↔ b.val ≠ 0 ∧ b.val⁻¹ ∈ V.val := by
  change residue V.val ⟨b.val, mem_base v V b⟩ ≠ 0 ↔ _
  rw [residue_ne_zero_iff_isUnit]
  constructor
  · intro h
    have hn : b.val ≠ 0 := fun he => h.ne_zero (Subtype.ext he)
    exact ⟨hn, inverse_mem _ _ ((residue_ne_zero_iff_isUnit _).mpr h)⟩
  · rintro ⟨hn, hi⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

instance lies : (prime v V).LiesOver (maximalIdeal v.valSubring) := by
  constructor
  ext a
  rw [Ideal.mem_under, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  change ¬ IsUnit a ↔ reduce v V (algebraMap v.valSubring (orbitRing v V) a) = 0
  rw [← not_iff_not, not_not, ← ne_eq, reduce_ne]
  change IsUnit a ↔ algebraMap v.valSubring (SeparableClosure F) a ≠ 0 ∧
    (algebraMap v.valSubring (SeparableClosure F) a)⁻¹ ∈ V.val
  rw [IsScalarTower.algebraMap_apply v.valSubring F (SeparableClosure F), ← map_inv₀,
    V.property, map_ne_zero_iff _ (algebraMap F (SeparableClosure F)).injective]
  constructor
  · intro h
    exact ⟨fun he => h.ne_zero (Subtype.ext he),
      inverse_mem _ a ((residue_ne_zero_iff_isUnit _).mpr h)⟩
  · rintro ⟨hn, hi⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem exists_arithmetic [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    ∃ g : Absolute F, ∀ b : orbitRing v V,
      reduce v V (g • b) = reduce v V b ^ Nat.card v.residueField := by
  have : Finite k := h.1
  have := finiteDimensional_residueField v h
  have : Finite v.residueField := Module.finite_of_finite k
  let P := maximalIdeal v.valSubring
  let Q := prime v V
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Q.LiesOver P := lies v V
  have := integral v V
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  have : Finite (v.valSubring ⧸ P) := inferInstanceAs (Finite v.residueField)
  let := Fintype.ofFinite (v.valSubring ⧸ P)
  have : Algebra.IsIntegral (v.valSubring ⧸ P) (orbitRing v V ⧸ Q) := by infer_instance
  have : Algebra.IsAlgebraic (v.valSubring ⧸ P) (orbitRing v V ⧸ Q) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (v.valSubring ⧸ P) (orbitRing v V ⧸ Q)
  let : TopologicalSpace (orbitRing v V) := ⊥
  have : DiscreteTopology (orbitRing v V) := ⟨rfl⟩
  have := action_continuous v V
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Absolute F) P Q σ
  refine ⟨g.val, fun b => ?_⟩
  have he := DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
  rw [Ideal.Quotient.stabilizerHom_apply] at he
  change Ideal.Quotient.mk Q (g.val • b) = Ideal.Quotient.mk Q b ^ Fintype.card (v.valSubring ⧸ P) at he
  rw [← map_pow, ← Nat.card_eq_fintype_card] at he
  have he' : g.val • b - b ^ Nat.card v.residueField ∈ Q := Ideal.Quotient.eq.mp he
  change reduce v V _ = 0 at he'
  rwa [map_sub, map_pow, sub_eq_zero] at he'

theorem stabilizes (g : Absolute F)
    (hg : ∀ b : orbitRing v V, reduce v V (g • b) ≠ 0 ↔ reduce v V b ≠ 0) :
    g ∈ V.val.decompositionSubgroup F := by
  have aux (s : Absolute F) (hs : ∀ b : orbitRing v V, reduce v V b ≠ 0 → reduce v V (s • b) ≠ 0)
      (x : SeparableClosure F) (hx : x ∈ V.val) : s x ∈ V.val := by
    obtain ⟨a, b, hn, hi, ha⟩ := clear_denominator v V x hx
    have hb := ((reduce_ne v V _).mp (hs b ((reduce_ne v V b).mpr ⟨hn, hi⟩))).2
    have hx' : s x = s a.val * (s b.val)⁻¹ := by
      rw [← ha, map_mul, mul_inv_cancel_right₀ ((map_ne_zero s).mpr hn)]
    rw [hx']
    exact V.val.toSubring.mul_mem (mem_base v V (s • a)) hb
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact aux g (fun b => (hg b).mpr) y hy
  · intro hx
    exact ⟨g⁻¹ • x, aux g⁻¹ (fun b h => (hg _).mp (by rwa [smul_inv_smul])) x hx,
      smul_inv_smul g x⟩

theorem lift_arithmetic [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    ∃ g : V.val.decompositionSubgroup F, ∀ z : ResidueField V.val, g • z = z ^ Nat.card v.residueField := by
  obtain ⟨s, hs⟩ := exists_arithmetic v V h
  have : Finite k := h.1
  have := finiteDimensional_residueField v h
  have : Finite v.residueField := Module.finite_of_finite k
  have hg : s ∈ V.val.decompositionSubgroup F := by
    apply stabilizes v V
    intro b
    rw [hs, pow_ne_zero_iff (Nat.card_pos (α := v.residueField)).ne']
  let g : V.val.decompositionSubgroup F := ⟨s, hg⟩
  have hm (b : orbitRing v V) : g • reduce v V b = reduce v V b ^ Nat.card v.residueField := by
    change g • residue V.val ⟨b.val, mem_base v V b⟩ = _
    rw [← ResidueField.residue_smul]
    exact hs b
  refine ⟨g, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨a, b, hn, hi, ha⟩ := clear_denominator v V x.val x.property
  have he : residue V.val x * reduce v V b = reduce v V a := by
    change _ * residue V.val ⟨b.val, mem_base v V b⟩ = residue V.val ⟨a.val, mem_base v V a⟩
    rw [← map_mul]
    exact congrArg _ (Subtype.ext ha)
  apply mul_right_cancel₀ (pow_ne_zero (Nat.card v.residueField) ((reduce_ne v V b).mpr ⟨hn, hi⟩))
  rw [← mul_pow, he, ← hm b, ← smul_mul', he, hm a]

theorem exists_frob [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    ∃ g : V.val.decompositionSubgroup F, IsGeometricFrob v V g := by
  obtain ⟨g, hg⟩ := lift_arithmetic v V h
  exact ⟨g⁻¹, fun z => by rw [inv_inv]; exact hg z⟩

open WeilGroupDegree
variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
  [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

def Lifts (w : weilSubgroup (projection k F p)) : Prop :=
  ∃ g : V.val.decompositionSubgroup F, IsGeometricFrob v V g ∧ w.val = g.val

include h in
theorem weil_lift :
    ∃ w : weilSubgroup (projection k F p), Lifts v V p w ∧
      degInt (projection k F p) w = (v.degree : ℤ) := by
  obtain ⟨g, hg⟩ := exists_frob v V h
  obtain ⟨w, hw, hd⟩ := frob_degree v h p V g hg
  exact ⟨w, ⟨g, hg, hw⟩, hd⟩

include h in
theorem unique_value {Z : Type*} [Group Z] (ρ : weilSubgroup (projection k F p) →* Z)
    (hu : ∀ w, w.val ∈ inertia V.val → ρ w = 1) :
    ∃! z : Z, ∀ w, Lifts v V p w → ρ w = z := by
  obtain ⟨w, ⟨g, hg, hw⟩, _⟩ := weil_lift v V h p
  refine ⟨ρ w, ?_, fun z hz => (hz w ⟨g, hg, hw⟩).symm⟩
  rintro w' ⟨s, hs, hw'⟩
  exact unramified_value v p V ρ hu s g hs hg w' w hw' hw

end Liuxiv.ValuationOrbit
end
