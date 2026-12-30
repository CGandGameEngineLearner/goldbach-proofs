import Conjectures.LanglandsBridges.V28Part5ReflectedAdjacentPairing
import Conjectures.Liuxiv.RationalPeriodExchange

noncomputable section
namespace Liuxiv.UnitaryExchangePairing
open Module

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  (τ : E ≃ₐ[F] E) (n : ℕ)

def layer : Submodule F (Fin n → E) where
  toAddSubmonoid := ⟨⟨{x | ∀ j, τ (x j.rev) = x j}, by
    intro x y hx hy j
    change τ (x j.rev + y j.rev) = x j + y j
    rw [map_add, hx j, hy j]⟩, fun j => map_zero τ⟩
  smul_mem' := by
    intro a x hx j
    change τ (a • x j.rev) = a • x j
    rw [map_smul, hx j]

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

theorem aut_count : Nat.card (E ≃ₐ[F] E) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

theorem involution (t : E) : τ (τ t) = t := by
  have he := pow_card_eq_one' (x := τ)
  rw [aut_count, pow_two] at he
  exact DFunLike.congr_fun he t

variable (hτ : τ ≠ 1)

include hτ in
theorem trace_formula (t : E) :
    algebraMap F E (Algebra.trace F E t) = t + τ t := by
  classical
  rw [trace_eq_sum_automorphisms]
  refine Fintype.sum_eq_add 1 τ hτ.symm ?_
  rintro σ ⟨hs, ht⟩
  have h : ({1, τ} : Finset (E ≃ₐ[F] E)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, aut_count,
      Finset.card_pair hτ.symm]
  have hm : σ ∈ ({1, τ} : Finset (E ≃ₐ[F] E)) := h.symm ▸ Finset.mem_univ _
  simp [hs, ht] at hm

include hτ in
theorem fixed_iff (x : E) : τ x = x ↔ ∃ y : F, algebraMap F E y = x := by
  constructor
  · intro hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).mpr
    intro σ
    classical
    have h : ({1, τ} : Finset (E ≃ₐ[F] E)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, aut_count, Finset.card_pair hτ.symm]
    have hm : σ ∈ ({1, τ} : Finset (E ≃ₐ[F] E)) := h.symm ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rfl
    · exact hx
  · rintro ⟨y, rfl⟩
    exact τ.commutes y

theorem exists_conjugation : ∃ σ : E ≃ₐ[F] E, σ ≠ 1 := by
  obtain ⟨a, b, hab, _⟩ := Nat.card_eq_two_iff.mp (aut_count (F := F) (E := E))
  by_cases ha : a = 1
  · exact ⟨b, ha ▸ hab.symm⟩
  · exact ⟨a, ha⟩

def difference (t : E) : (Fin n → E) →ₗ[F] (Fin n → E) where
  toFun z j := (z j - τ (z j.rev)) / (t - τ t)
  map_add' := by
    intro a b
    ext j
    simp only [Pi.add_apply, map_add, add_sub_add_comm, add_div]
  map_smul' := by
    intro c a
    ext j
    simp only [Pi.smul_apply, map_smul, ← smul_sub, smul_div_assoc, RingHom.id_apply]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem difference_ker (t : E) (ht : t ≠ τ t) :
    (difference τ n t).ker = layer τ n := by
  ext z
  rw [LinearMap.mem_ker]
  change (fun j => (z j - τ (z j.rev)) / (t - τ t)) = (0 : Fin n → E) ↔
    ∀ j, τ (z j.rev) = z j
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [Pi.zero_apply, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr ht), sub_eq_zero, eq_comm]

theorem difference_range (t : E) (ht : t ≠ τ t) :
    (difference τ n t).range = layer τ n := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩ j
    change τ ((z j.rev - τ (z j.rev.rev)) / (t - τ t)) = (z j - τ (z j.rev)) / (t - τ t)
    rw [map_div₀, map_sub, map_sub, Fin.rev_rev, involution τ, involution τ,
      ← neg_sub (z j), ← neg_sub t, neg_div_neg_eq]
  · intro hx
    refine ⟨fun j => t * x j, ?_⟩
    funext j
    change (t * x j - τ (t * x j.rev)) / (t - τ t) = x j
    rw [map_mul, hx j, ← sub_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

include hτ in
theorem dimension : finrank F (layer τ n) = n := by
  obtain ⟨t, ht⟩ : ∃ t, t ≠ τ t := by
    by_contra! he
    exact hτ (AlgEquiv.ext fun t => (he t).symm)
  have he := (difference τ n t).finrank_range_add_finrank_ker
  rw [difference_ker τ n t ht, difference_range τ n t ht, finrank_pi_fintype] at he
  simp only [Algebra.IsQuadraticExtension.finrank_eq_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at he
  omega

def pairing : layer τ (n+1) →ₗ[F] layer τ n →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun x y => Algebra.trace F E (∑ j : Fin n, x.val j.castSucc * y.val j))
    (by
      intro a b y
      simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add])
    (by
      intro c x y
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_mul_assoc,
        ← Finset.smul_sum, map_smul])
    (by
      intro x a b
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add])
    (by
      intro c x y
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_smul_comm,
        ← Finset.smul_sum, map_smul])

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem pairing_apply (x : layer τ (n+1)) (y : layer τ n) :
    pairing τ n x y = Algebra.trace F E (∑ j : Fin n, x.val j.castSucc * y.val j) := rfl

include hτ in
theorem pairing_adjacent (x : layer τ (n+1)) (y : layer τ n) :
    algebraMap F E (pairing τ n x y) =
      ∑ j, (x.val j.castSucc + x.val j.succ) * y.val j := by
  rw [pairing_apply, trace_formula τ hτ, map_sum]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j => τ (x.val j.castSucc * y.val j))]
  apply Finset.sum_congr rfl
  intro j _
  change τ (x.val j.rev.castSucc * y.val j.rev) = _
  rw [map_mul, ← Fin.rev_succ, x.property, y.property]

include hτ in
theorem onto : Function.Surjective (pairing τ n) := by
  intro f
  obtain ⟨L, he⟩ := LinearMap.exists_extend f
  obtain ⟨x, hx, h⟩ := (Conjectures.LanglandsBridges.V28Part5ReflectedAdjacentPairing
    F E τ (-1) n neg_one_sq hτ (involution τ) (fixed_iff τ hτ)).2.2.2 L
  simp only [map_neg, map_one, neg_neg, one_mul] at hx h
  refine ⟨⟨x, hx⟩, LinearMap.ext fun y => ?_⟩
  apply (algebraMap F E).injective
  rw [pairing_adjacent τ n hτ, ← he]
  exact h y.val y.property

include hτ in
theorem kernel_dimension : finrank F (pairing τ n).ker = 1 := by
  have he := (pairing τ n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto τ n hτ), finrank_top,
    Module.finrank_linearMap, finrank_self, mul_one, dimension τ n hτ,
    dimension τ (n+1) hτ] at he
  omega

def coordinates (hτ : τ ≠ 1) : (Fin n → F) ≃ₗ[F] layer τ n :=
  (finBasisOfFinrankEq F (layer τ n) (dimension τ n hτ)).equivFun.symm

def rationalForm (hτ : τ ≠ 1) :
    layer τ (n+1) →ₗ[F] (Fin n → F) →ₗ[F] F :=
  (pairing τ n).compl₂ (coordinates τ n hτ).toLinearMap

include hτ in
theorem rationalForm_apply (x : layer τ (n+1)) (v : Fin n → F) :
    rationalForm τ n hτ x v = pairing τ n x (coordinates τ n hτ v) := rfl

include hτ in
theorem rationalForm_onto : Function.Surjective (rationalForm τ n hτ) := by
  intro f
  obtain ⟨x, hx⟩ := onto τ n hτ (f.comp (coordinates τ n hτ).symm.toLinearMap)
  refine ⟨x, LinearMap.ext fun v => ?_⟩
  rw [rationalForm_apply, hx]
  simp

section Blocks
open Matrix

variable {m : ℕ}

def upper (X : Matrix (Fin m) (Fin m) E) :
    (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)ˣ where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

def lower (Y : Matrix (Fin m) (Fin m) E) :
    (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E)ˣ where
  val := fromBlocks 1 0 Y 1
  inv := fromBlocks 1 0 (-Y) 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

def cBlock (X Y : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) E :=
  (upper X * lower Y * (upper X)⁻¹ * (lower Y)⁻¹).val.toBlocks₁₁

theorem block_formula (X Y : Matrix (Fin m) (Fin m) E) :
    cBlock X Y = 1 + X * Y + (X * Y) * (X * Y) := by
  change (fromBlocks 1 X 0 1 * fromBlocks 1 0 Y 1 * fromBlocks 1 (-X) 0 1 *
    fromBlocks 1 0 (-Y) 1).toBlocks₁₁ = _
  simp [fromBlocks_multiply, add_mul, mul_assoc]

variable (d : ℕ)

def crossX (x : Fin (n+1) → E) : Matrix (Fin (d+n+1)) (Fin (d+n+1)) E :=
  of fun i j => if h : i.val = d + j.val then x ⟨j.val, by omega⟩ else 0

def crossY (y : Fin n → E) : Matrix (Fin (d+n+1)) (Fin (d+n+1)) E :=
  of fun i j => if h : j.val = d + i.val + 1 then y ⟨i.val, by omega⟩ else 0

variable (x : Fin (n+1) → E) (y : Fin n → E)

theorem product_support (i j : Fin (d+n+1)) (h : j.val ≠ i.val + 1) :
    (crossX n d x * crossY n d y) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [crossX, crossY, Matrix.of_apply]
  split_ifs <;> first | omega | simp

theorem first_diagonal (i : Fin (d+n)) :
    cBlock (crossX n d x) (crossY n d y) i.castSucc i.succ =
      (crossX n d x * crossY n d y) i.castSucc i.succ := by
  let Z := crossX n d x * crossY n d y
  have hz : (Z * Z) i.castSucc i.succ = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k.val = i.castSucc.val + 1
    · exact mul_eq_zero_of_right _ (product_support n d x y k i.succ (by simp at *; omega))
    · exact mul_eq_zero_of_left (product_support n d x y i.castSucc k h) _
  rw [block_formula, Matrix.add_apply, Matrix.add_apply, hz, Matrix.one_apply_ne (show i.castSucc ≠ i.succ by simp [Fin.ext_iff]),
    zero_add, add_zero]

theorem leading_zero (i : Fin d) :
    let k := i.castAdd n
    (crossX n d x * crossY n d y) k.castSucc k.succ = 0 := by
  intro k
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  have he : k.castSucc.val ≠ d + j.val := by simp [k]; omega
  simp [crossX, show k.val ≠ d + j.val from he]

theorem leading_value (i : Fin n) :
    let k := i.natAdd d
    (crossX n d x * crossY n d y) k.castSucc k.succ = x i.castSucc * y i := by
  intro k
  let j : Fin (d+n+1) := ⟨i.val, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [crossX, crossY, Matrix.of_apply]
    rw [dite_eq_left (show k.castSucc.val = d + j.val from rfl),
      dite_eq_left (show k.succ.val = d + j.val + 1 from rfl)]
    rfl
  · intro l _ hl
    have h : k.castSucc.val ≠ d + l.val := by
      change d + i.val ≠ d + l.val
      exact fun he => hl (Fin.ext (Nat.add_left_cancel he).symm)
    simp only [crossX, Matrix.of_apply, dite_eq_right h, zero_mul]
  · simp

def superSum (Z : Matrix (Fin (m+1)) (Fin (m+1)) E) : E :=
  ∑ i : Fin m, Z i.castSucc i.succ

theorem commutator_sum :
    superSum (cBlock (crossX n d x) (crossY n d y)) = ∑ j : Fin n, x j.castSucc * y j := by
  unfold superSum
  simp only [first_diagonal]
  rw [Fin.sum_univ_add]
  simp only [leading_zero, leading_value, Finset.sum_const_zero, zero_add]

end Blocks

section Reflection
variable (d : ℕ)
omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem reflected_X (x : layer τ (n+1)) (i j : Fin (d+n+1)) :
    τ (crossX n d x.val j.rev i.rev) = crossX n d x.val i j := by
  simp only [crossX, Matrix.of_apply]
  split_ifs with h h'
  · exact (congrArg (fun k => τ (x.val k)) (show _ = Fin.rev _ from Fin.ext (by
      simp only [Fin.val_rev] at *; omega))).trans (x.property _)
  · have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    omega
  · have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    omega
  · exact map_zero τ

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem reflected_Y (y : layer τ n) (i j : Fin (d+n+1)) :
    τ (crossY n d y.val j.rev i.rev) = crossY n d y.val i j := by
  simp only [crossY, Matrix.of_apply]
  split_ifs with h h'
  · exact (congrArg (fun k => τ (y.val k)) (show _ = Fin.rev _ from Fin.ext (by
      simp only [Fin.val_rev] at *; omega))).trans (y.property _)
  · have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    omega
  · have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    omega
  · exact map_zero τ

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem trace_commutator (x : layer τ (n+1)) (y : layer τ n) :
    Algebra.trace F E (superSum (cBlock (crossX n d x.val) (crossY n d y.val))) =
      pairing τ n x y := by
  rw [commutator_sum, pairing_apply]

def coefficient (hτ : τ ≠ 1) (x : layer τ (n+1)) (i : Fin n) : F :=
  Algebra.trace F E (superSum (cBlock (crossX n d x.val)
    (crossY n d (coordinates τ n hτ (Pi.single i 1)).val)))

include hτ in
theorem coefficient_eq (x : layer τ (n+1)) (i : Fin n) :
    coefficient τ n d hτ x i = rationalForm τ n hτ x (Pi.single i 1) := by
  unfold coefficient
  rw [trace_commutator, rationalForm_apply]

end Reflection

section Adeles
open MeasureTheory PrincipalAdeleDiscreteness FunctionFieldAdeleDuality RationalPeriodExchange
open UnipotentPeriodAverage PeriodIntegrationStages

variable {k : Type} [Field k] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F) (ξ : AddChar (FunctionFieldAdeleRing k F) ℂ)
  (hp : principalTrivial h ξ) (hn : ξ ≠ 0) (hl : IsLocallyConstant ξ)
  (d : ℕ)

include hτ hp hn hl in
theorem frequencies (ψ : AddChar (Fin n → Classes h) ℂ) (hlc : IsLocallyConstant ψ) :
    ∃ x : layer τ (n+1), ∀ y : Fin n → FunctionFieldAdeleRing k F,
      ξ (∑ i, diagonalEmbedding h (coefficient τ n d hτ x i) * y i) =
        ψ (fun i => QuotientAddGroup.mk (y i)) := by
  obtain ⟨x, hx⟩ := pairing_exhaustive h ξ (rationalForm τ n hτ) hn hp hl
    (rationalForm_onto τ n hτ) ψ hlc
  refine ⟨x, fun y => ?_⟩
  simp only [coefficient_eq, ← hx, pairingFrequency_mk]

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] [IsTopologicalGroup H] {Γ : Subgroup G}
  {q : G →* (Fin n → Multiplicative (FunctionFieldAdeleRing k F))}
  {σ : (Fin n → Multiplicative (FunctionFieldAdeleRing k F)) → G}
  {ι : G →* H} {χ : G →* ℂ} {φ : H → ℂ} {l : layer τ (n+1) → H}
  (hΔ : ∀ y, y ∈ Γ.map q ↔ ∀ i, (y i).toAdd ∈ principalAdeles h)
  (hc : ∀ a y, ∃ u : q.ker, ι u.val = l a * ι (σ y) * (l a)⁻¹ * (ι (σ y))⁻¹ ∧
    χ u.val = ξ (∑ i, diagonalEmbedding h (coefficient τ n d hτ a i) * (y i).toAdd))
  [CompactSpace (G ⧸ Γ)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [MeasurableSpace (q.ker ⧸ Γ.subgroupOf q.ker)] [BorelSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
  [MeasurableSpace (Fin n → Classes h)] [BorelSpace (Fin n → Classes h)]
  (s : Setup Γ q σ ι χ φ) (e : RationalAction Γ q ι χ φ l)
  (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
  (κ : Measure (q.ker ⧸ Γ.subgroupOf q.ker)) [IsProbabilityMeasure κ]
  [SMulInvariantMeasure q.ker (q.ker ⧸ Γ.subgroupOf q.ker) κ]
  (ν : Measure (Fin n → Classes h)) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
  (hι : Function.Injective ι)

include hτ hp hn hl hΔ hc s e ν hι in
theorem rational_translate (z : H) (hne : kernelPeriod Γ q κ ι χ φ z ≠ 0) :
    ∃ a : layer τ (n+1), period Γ ι χ φ μ (l a * z) ≠ 0 := by
  simp only [coefficient_eq] at hc
  exact adelic_witness h ξ (rationalForm τ n hτ) hp hΔ hc s e μ κ ν hι hn hl
    (rationalForm_onto τ n hτ) z hne

end Adeles

end Liuxiv.UnitaryExchangePairing
end
