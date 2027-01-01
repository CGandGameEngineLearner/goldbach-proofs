import Conjectures.Liuxiv.FunctionFieldAdelicRiemannRoch
import Conjectures.Liuxiv.FunctionFieldReducedDivisor
import Conjectures.Liuxiv.FiniteQuadraticSums
noncomputable section
namespace Liuxiv.FunctionFieldResiduePairing

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldIdeleDivisor

open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality FunctionFieldIdeleDegree

open FunctionFieldCharacterDivisor FunctionFieldAdelicRiemannRoch FunctionFieldReducedDivisor

open FunctionFieldAdeleDuality FunctionFieldPoleGrowth FiniteQuadraticSums

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (D W C : GlobalFunctionFieldPlace k F →₀ ℤ)
    (φ : AddChar (Slice C) ℂ)

def realizes : Prop := ∀ x : boxGroup h D, φ (project D C h x) = χ x.val

theorem on_fibres (hc : reduced C) (hk : kills h χ (D-C))
    (x y : boxGroup h D) (he : project D C h x = project D C h y) :
    χ x.val = χ y.val := by
  have hx := hk _ ((project_eq D C h hc x y).mp he)
  calc
    _ = χ (x.val - y.val + y.val) := by rw [sub_add_cancel]
    _ = _ := by rw [AddChar.map_add_eq_mul, hx, one_mul]

theorem descend (hc : reduced C) (hk : kills h χ (D-C)) :
    ∃ φ, realizes h χ D C φ := by
  choose f hf using project_surjective D C h
  let g := fun z => χ (f z).val
  have hg (x : boxGroup h D) : g (project D C h x) = χ x.val :=
    on_fibres h χ D C hc hk _ _ (hf _)
  refine ⟨⟨g, ?_, ?_⟩, hg⟩
  · rw [← map_zero (project D C h), hg]
    exact χ.map_zero_eq_one
  · intro x y
    obtain ⟨a, rfl⟩ := project_surjective D C h x
    obtain ⟨b, rfl⟩ := project_surjective D C h y
    rw [← map_add, hg, hg, hg]
    exact χ.map_add_eq_mul _ _

theorem unique (hp : realizes h χ D C φ) (ψ : AddChar (Slice C) ℂ)
    (hq : realizes h χ D C ψ) : φ = ψ := by
  apply AddChar.ext
  intro z
  obtain ⟨x, rfl⟩ := project_surjective D C h z
  exact (hp x).trans (hq x).symm

theorem component_nonzero [DecidableEq C.support] (hc : reduced C) (hd : conductor h χ (D-C))
    (hp : realizes h χ D C φ) (i : C.support) : component φ i ≠ 0 := by
  intro he
  let T := D - C + Finsupp.single i.val 1
  have ht : T ≤ D := by
    unfold T
    exact (add_le_add_right (contains C hc i) _).trans_eq (sub_add_cancel D C)
  have hk : kills h χ T := by
    intro x hx
    let y : boxGroup h D := ⟨x, box_mono h T D ht hx⟩
    change χ y.val = 1
    rw [← hp y, project_supported D C h hc y i hx, ← component_apply, he, AddChar.zero_apply]
  have hi := (hd T).mp hk i.val
  simp only [T, Finsupp.add_apply, Finsupp.single_eq_same] at hi
  omega

theorem primitive (hc : reduced C) (hd : conductor h χ (D-C))
    (hp : realizes h χ D C φ) : regular φ := by
  classical
  exact regular_of_components φ (component_nonzero h χ D C φ hc hd hp)

theorem exists_primitive (hc : reduced C) (hd : conductor h χ (D-C)) :
    ∃ φ, realizes h χ D C φ ∧ regular φ := by
  obtain ⟨φ, hp⟩ := descend h χ D C hc ((hd _).mpr le_rfl)
  exact ⟨φ, hp, primitive h χ D C φ hc hd hp⟩

variable (b u : (FunctionFieldAdeleRing k F)ˣ)

def scaled : space h (W + divisor h b) →+ boxGroup h W :=
  AddMonoidHom.mk' (fun x => ⟨b.val * diagonalEmbedding h x.val,
    (mul_mem_box h W b _).mpr ((diagonal_mem_box h _ _).mpr x.property)⟩)
    (by
      intro x y
      apply Subtype.ext
      change b.val * diagonalEmbedding h (x.val + y.val) =
        b.val * diagonalEmbedding h x.val + b.val * diagonalEmbedding h y.val
      rw [map_add,mul_add])

def sections : space h (W + divisor h b) →+ Slice C :=
  (project W C h).comp (scaled h W b)

def points : AddSubgroup (Slice C) := (sections h W C b).range

theorem mem_points (y : Slice C) : y ∈ points h W C b ↔
    ∃ x, project W C h (scaled h W b x) = y := Iff.rfl

theorem section_zero (hc : reduced C) (x : space h (W + divisor h b)) :
    sections h W C b x = 0 ↔ x.val ∈ space h (W - C + divisor h b) := by
  change project W C h (scaled h W b x) = 0 ↔ _
  rw [project_zero W C h hc, ← diagonal_mem_box, ← mul_mem_box h (W-C) b]
  rfl

def kernelEquiv (hc : reduced C) :
    (sections h W C b).ker ≃ space h (W-C + divisor h b) where
  toFun x := ⟨x.val.val, (section_zero h W C b hc x.val).mp x.property⟩
  invFun y := by
    have hl : W-C + divisor h b ≤ W + divisor h b :=
      by exact add_le_add_left (sub_le_self W (reduced_nonneg C hc)) _
    let x : space h (W + divisor h b) := ⟨y.val, space_mono h _ _ hl y.property⟩
    exact ⟨x, (section_zero h W C b hc x).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem points_count (hc : reduced C) :
    Nat.card k ^ ell h (W-C + divisor h b) * Nat.card (points h W C b) =
      Nat.card k ^ ell h (W + divisor h b) := by
  have he := AddSubgroup.card_ker_mul_card_range (sections h W C b)
  have hcard (A : GlobalFunctionFieldPlace k F →₀ ℤ) : Nat.card (space h A) = Nat.card k ^ ell h A := by
    have := space_finiteDimensional h A
    exact Module.natCard_eq_pow_finrank
  rw [Nat.card_congr (kernelEquiv h W C b hc), hcard, hcard] at he
  exact he

variable (a : Fˣ)

theorem shift_degree (he : principalDivisor h a = divisor h b + divisor h b) :
    weighted (divisor h b) = 0 := by
  have hz : weighted (principalDivisor h a) = 0 := FunctionFieldPrincipalDegree.degree_principal h a
  rw [he, map_add] at hz
  omega

theorem shift_dual (he : principalDivisor h a = divisor h b + divisor h b) :
    ell h (W-C + divisor h b) = ell h (W+W-C - (W + divisor h b)) := by
  have eq : W-C + divisor h b = W+W-C - (W + divisor h b) + principalDivisor h a := by
    rw [he]; abel
  rw [eq]
  exact ell_principal_translate h _ a

variable (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (hd : conductor h χ (W+W-C))

include hn hp hl hd in
theorem half_dimension (he : principalDivisor h a = divisor h b + divisor h b) :
    2 * ((ell h (W + divisor h b) : ℤ) - ell h (W-C + divisor h b)) = weighted C := by
  have hr := riemann_roch h χ _ (W + divisor h b) hn hp hl hd
  have hg := conductor_degree h χ _ hn hp hl hd
  rw [map_sub, map_add] at hg
  rw [map_add, shift_degree h b a he] at hr
  rw [shift_dual h W C b a he]
  omega

include hn hp hl hd in
theorem half_size (hc : reduced C) (he : principalDivisor h a = divisor h b + divisor h b) :
    Nat.card (points h W C b) ^ 2 = Nat.card (Slice C) := by
  have : Finite k := h.1
  have hd' := half_dimension h χ W C b a hn hp hl hd he
  have hn' := FunctionFieldRationalDivisors.weighted_nonneg _ (reduced_nonneg C hc)
  have hh := points_count h W C b hc
  rw [slice_card C h hc]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos (Nat.card_pos (α := k))
    (ell h (W-C + divisor h b))) 2)
  rw [← mul_pow, hh, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem pure_shift (he : u * b ^ 2 = diagonalUnitsEmbedding h a) (x y : F) :
    u.val * ((b.val * diagonalEmbedding h x) * (b.val * diagonalEmbedding h y)) =
      diagonalEmbedding h (a.val * (x*y)) := by
  have hv : u.val * b.val ^ 2 = diagonalEmbedding h a.val := by
    have hv' := congrArg Units.val he
    rw [Units.val_mul, Units.val_pow_eq_pow_val] at hv'
    exact hv'
  rw [map_mul, map_mul, ← hv]
  ring

include hp in
theorem isotropic_shift (hr : realizes h χ (W+W) C φ) (hu : divisor h u = 0)
    (he : u * b ^ 2 = diagonalUnitsEmbedding h a) :
    isotropic (φ.mulShift (fun i : C.support => unitResidue h u hu i.val)) (points h W C b) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  let X := scaled h W b x
  let Y := scaled h W b y
  let U : boxGroup h 0 := ⟨u.val, unit_box h u hu⟩
  let Z := multiply W W h X Y
  let T : boxGroup h (W+W) := ⟨_, product_integral _ h U Z⟩
  change φ (project 0 C h U * (project W C h X * project W C h Y)) = 1
  rw [← project_mul, ← project_integral (W+W) C h U Z T rfl, hr]
  change χ (u.val * ((b.val * diagonalEmbedding h x.val) * (b.val * diagonalEmbedding h y.val))) = 1
  rw [pure_shift h b u a he, hp]

include hp in
theorem isotropic_base (hr : realizes h χ (W+W) C φ) :
    isotropic φ (points h W C 1) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  change φ (project W C h (scaled h W 1 x) * project W C h (scaled h W 1 y)) = 1
  rw [← project_mul, hr]
  change χ (((1 : FunctionFieldAdeleRing k F) * diagonalEmbedding h x.val) *
    (1 * diagonalEmbedding h y.val)) = 1
  rw [one_mul, one_mul, ← map_mul, hp]

omit [Algebra (RatFunc k) F] in
theorem residue_odd (ho : ringChar F ≠ 2) (v : GlobalFunctionFieldPlace k F) :
    ringChar v.localResidueField ≠ 2 := by
  rw [← Algebra.ringChar_eq k v.localResidueField, Algebra.ringChar_eq k F]
  exact ho

open scoped Classical

def unitSign (hu : divisor h u = 0) (v : GlobalFunctionFieldPlace k F) : ℂ :=
  if IsSquare (unitResidue h u hu v) then 1 else -1

theorem sign_one_iff (hu : divisor h u = 0) (v : GlobalFunctionFieldPlace k F) :
    unitSign h u hu v = 1 ↔ IsSquare (unitResidue h u hu v) := by
  unfold unitSign
  split_ifs with hs
  · exact iff_of_true rfl hs
  · exact iff_of_false (by norm_num) hs

theorem sign_square (hu : divisor h u = 0) (v : GlobalFunctionFieldPlace k F) :
    unitSign h u hu v ^ 2 = 1 := by
  unfold unitSign
  split_ifs <;> simp

theorem sign_character (hu : divisor h u = 0) (v : GlobalFunctionFieldPlace k F)
    [Fintype v.localResidueField] [DecidableEq v.localResidueField] :
    unitSign h u hu v = (quadraticChar v.localResidueField (unitResidue h u hu v) : ℂ) := by
  unfold unitSign
  split_ifs with hs
  · rw [(quadraticChar_one_iff_isSquare (unitResidue_ne h u hu v)).mpr hs, Int.cast_one]
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs, Int.cast_neg, Int.cast_one]

theorem unitSign_mul (u b : (FunctionFieldAdeleRing k F)ˣ) (hu : divisor h u = 0) (hb : divisor h b = 0)
    (hub : divisor h (u*b) = 0) (v : GlobalFunctionFieldPlace k F) :
    unitSign h (u*b) hub v = unitSign h u hu v * unitSign h b hb v := by
  have := v.localResidueField_finite h
  let _ := Fintype.ofFinite v.localResidueField
  rw [sign_character, sign_character, sign_character, unitResidue_mul h u b hu hb hub,
    map_mul, Int.cast_mul]

theorem square_divisor (hu : divisor h u = 0) (he : u * b ^ 2 = diagonalUnitsEmbedding h a) :
    principalDivisor h a = divisor h b + divisor h b := by
  unfold principalDivisor
  rw [← he, pow_two, divisor_mul, hu, zero_add, divisor_mul]

include hn hp hl hd in
theorem comparison (ho : ringChar F ≠ 2) (hc : reduced C) (hu : divisor h u = 0)
    (he : u * b ^ 2 = diagonalUnitsEmbedding h a) :
    ∏ i : C.support, unitSign h u hu i.val = 1 := by
  let _ : ∀ i : C.support, Fintype i.val.localResidueField := fun i => by
    have := i.val.localResidueField_finite h
    exact Fintype.ofFinite _
  obtain ⟨φ, hr, hreg⟩ := exists_primitive h χ (W+W) C hc hd
  have hbase := half_size h χ W C 1 1 hn hp hl hd hc (by rw [principal_one, divisor_one, zero_add])
  have htw := half_size h χ W C b a hn hp hl hd hc (square_divisor h b u a hu he)
  simp only [sign_character]
  exact signs φ (fun i : C.support => unitResidue h u hu i.val) _ _
    (fun i => residue_odd ho i.val) ((regular_iff φ).mp hreg) (fun i => unitResidue_ne h u hu i.val)
    (isotropic_base h χ W C φ hp hr) (isotropic_shift h χ W C φ b u a hp hr hu he) hbase htw

include hn hp hl in
theorem conductor_signs (ho : ringChar F ≠ 2) (hd' : conductor h χ D) (hu : divisor h u = 0)
    (he : u * b ^ 2 = diagonalUnitsEmbedding h a) :
    ∏ i : (parity D).support, unitSign h u hu i.val = 1 := by
  have hh : conductor h χ (half D + half D - parity D) := by
    rw [half_parity, add_sub_cancel_right]
    exact hd'
  exact comparison h χ (half D) (parity D) b u a hn hp hl hh ho (parity_reduced D) hu he

end Liuxiv.FunctionFieldResiduePairing
