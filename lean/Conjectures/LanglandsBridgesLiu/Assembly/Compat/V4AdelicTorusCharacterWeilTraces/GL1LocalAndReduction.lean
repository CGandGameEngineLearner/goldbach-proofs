-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 61e691cd8ff86d0216c127225af2db47c43f27a89fc3d2cae93761d169e060d6.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.PicardFinite

/-!
Local and global algebraic reductions for GL1 global class field theory over
global function fields:
1. Divisible extension of characters and abelian central extensions.
2. CRT prime-power splitting of finite-order characters.
3. Riemann-Roch defect stabilization for Artin-Schreier counting.
4. S-class number trivialization (`Pic(O_S) = 0`) and Dirichlet S-unit rank.
5. `L ∩ L_v^p = L^p` and closedness of `p`-th powers in `L_v`.
6. Explicit Artin-Schreier local norm identity `Nm(1 - z β) = 1 + z - z^p x^{p-1}`
   and Hensel/Cauchy norm surjectivity on `1 + ϖ^{m+1} O_v`.
-/

namespace GL1LocalAndReduction
noncomputable section

open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldRiemannRochBounds
open LB4Liuxiv.FunctionFieldPrincipalDegree

section DivisibleAndCentral

/-- Any algebraically closed field has divisible unit group. -/
theorem exists_root_units {k : Type*} [Field k] [IsAlgClosed k]
    {m : ℕ} (hm : 0 < m) (x : kˣ) : ∃ y : kˣ, y ^ m = x := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x.val hm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at ha
    exact x.ne_zero ha.symm
  exact ⟨Units.mk0 a ha0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha)⟩

/-- Any homomorphism from a subgroup of a commutative group into `kˣ`
(for algebraically closed `k`) extends to the whole commutative group. -/
theorem extend_char_comm {M N k : Type*} [CommGroup M] [CommGroup N]
    [Field k] [IsAlgClosed k]
    (f : M →* N) (hf : Function.Injective f) (g : M →* kˣ) :
    ∃ h : N →* kˣ, ∀ m : M, h (f m) = g m := by
  let r1 : RootableBy kˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn x =>
    exists_root_units (Nat.pos_of_ne_zero hn) x
  let r2 : RootableBy kˣ ℤ := Group.rootableByIntOfRootableByNat _
  let r3 : DivisibleBy (Additive kˣ) ℤ :=
    { div := fun a n => Additive.ofMul (RootableBy.root a.toMul n)
      div_zero := fun a => congrArg Additive.ofMul (RootableBy.root_zero a.toMul)
      div_cancel := fun a hn => congrArg Additive.ofMul (RootableBy.root_cancel a.toMul hn) }
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f) hf (MonoidHom.toAdditive g)
  exact ⟨MonoidHom.toAdditive.symm h, fun m => DFunLike.congr_fun hh (Additive.ofMul m)⟩

/-- A `G`-conjugation-invariant character on a normal subgroup `H ⊴ G` with cyclic
quotient `G / H` extends to a character of `G` valued in `kˣ` (algebraically closed). -/
theorem extend_char_cyclic_quotient {G k : Type*} [Group G] [Field k] [IsAlgClosed k]
    (H : Subgroup G) [hH : H.Normal]
    (hcyc : IsCyclic (G ⧸ H))
    (η : H →* kˣ)
    (hinv : ∀ (g : G) (h : H), η ⟨g * h.val * g⁻¹, hH.conj_mem h.val h.property g⟩ = η h) :
    ∃ η' : G →* kˣ, ∀ h : H, η' h.val = η h := by
  let K : Subgroup G := η.ker.map H.subtype
  have hK_le : K ≤ H := by
    rintro _ ⟨h, _, rfl⟩
    exact h.property
  have hK_norm : K.Normal := by
    constructor
    rintro _ ⟨h, hh, rfl⟩ g
    refine ⟨⟨g * h.val * g⁻¹, hH.conj_mem h.val h.property g⟩, ?_, rfl⟩
    change η _ = 1
    rw [hinv g h]
    exact hh
  let Q := G ⧸ K
  let q : G →* Q := QuotientGroup.mk' K
  let Hbar : Subgroup Q := H.map q
  have hcomm_Hbar : ∀ x : Q, ∀ y ∈ Hbar, x * y = y * x := by
    intro x y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨h, hh, rfl⟩ := hy
    have hconj : (g * h * g⁻¹) * h⁻¹ ∈ K := by
      refine ⟨⟨g * h * g⁻¹, hH.conj_mem h hh g⟩ * ⟨h, hh⟩⁻¹, ?_, by simp⟩
      change η _ = 1
      rw [map_mul, map_inv, hinv g ⟨h, hh⟩, mul_inv_cancel]
    have hq1 : q (g * h * g⁻¹ * h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hconj
    simp only [map_mul, map_inv] at hq1
    have h1 := mul_inv_eq_one.mp hq1
    calc q g * q h = (q g * q h * (q g)⁻¹) * q g := by group
      _ = q h * q g := by rw [h1]
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    obtain ⟨gen, hgen⟩ := hcyc
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective H gen
    have hcov (x : Q) : ∃ (m : ℤ) (y : Hbar), x = q g₀ ^ m * y.val := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
      obtain ⟨m, hm⟩ := hgen (QuotientGroup.mk' H g)
      dsimp only at hm
      rw [← hg₀, ← map_zpow] at hm
      have hmem : (g₀ ^ m)⁻¹ * g ∈ H := by
        have h1 : QuotientGroup.mk' H ((g₀ ^ m)⁻¹ * g) = 1 := by
          rw [map_mul, map_inv, hm, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      refine ⟨m, ⟨q ((g₀ ^ m)⁻¹ * g), ⟨_, hmem, rfl⟩⟩, ?_⟩
      rw [← map_zpow, ← map_mul, mul_inv_cancel_left]
    intro x y
    obtain ⟨m₁, y₁, rfl⟩ := hcov x
    obtain ⟨m₂, y₂, rfl⟩ := hcov y
    have h1 := hcomm_Hbar (q g₀ ^ m₂) y₁.val y₁.property
    have h2 := hcomm_Hbar (q g₀ ^ m₁) y₂.val y₂.property
    have h3 := hcomm_Hbar y₁.val y₂.val y₂.property
    calc q g₀ ^ m₁ * y₁.val * (q g₀ ^ m₂ * y₂.val)
        = q g₀ ^ m₁ * (y₁.val * q g₀ ^ m₂) * y₂.val := by group
      _ = q g₀ ^ m₁ * (q g₀ ^ m₂ * y₁.val) * y₂.val := by rw [h1]
      _ = (q g₀ ^ m₁ * q g₀ ^ m₂) * (y₁.val * y₂.val) := by group
      _ = (q g₀ ^ m₂ * q g₀ ^ m₁) * (y₂.val * y₁.val) := by rw [← zpow_add, add_comm, zpow_add, h3]
      _ = q g₀ ^ m₂ * (q g₀ ^ m₁ * y₂.val) * y₁.val := by group
      _ = q g₀ ^ m₂ * (y₂.val * q g₀ ^ m₁) * y₁.val := by rw [h2]
      _ = q g₀ ^ m₂ * y₂.val * (q g₀ ^ m₁ * y₁.val) := by group
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  let ηbar : Hbar →* kˣ :=
    { toFun := fun y => η ⟨(Subgroup.mem_map.mp y.property).choose,
        (Subgroup.mem_map.mp y.property).choose_spec.1⟩
      map_one' := by
        have hs := (Subgroup.mem_map.mp Hbar.one_mem).choose_spec
        have hk : (Subgroup.mem_map.mp Hbar.one_mem).choose ∈ K :=
          (QuotientGroup.eq_one_iff _).mp hs.2
        obtain ⟨u, hu, he⟩ := hk
        have hu' : (⟨(Subgroup.mem_map.mp Hbar.one_mem).choose, hs.1⟩ : H) = u :=
          Subtype.ext he.symm
        rw [hu']
        exact hu
      map_mul' := by
        intro y₁ y₂
        have hs₁ := (Subgroup.mem_map.mp y₁.property).choose_spec
        have hs₂ := (Subgroup.mem_map.mp y₂.property).choose_spec
        have hs₁₂ := (Subgroup.mem_map.mp (Hbar.mul_mem y₁.property y₂.property)).choose_spec
        let g₁ : H := ⟨_, hs₁.1⟩
        let g₂ : H := ⟨_, hs₂.1⟩
        let g₁₂ : H := ⟨_, hs₁₂.1⟩
        have hq_eq : q (g₁₂.val * (g₁.val * g₂.val)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_mul, hs₁.2, hs₂.2, hs₁₂.2, mul_inv_cancel]
        obtain ⟨u, hu, he⟩ := (QuotientGroup.eq_one_iff _).mp hq_eq
        have heq : g₁₂ * (g₁ * g₂)⁻¹ = u := Subtype.ext he.symm
        have h1 : η (g₁₂ * (g₁ * g₂)⁻¹) = 1 := by rw [heq]; exact hu
        rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h1
        exact h1 }
  have hηbar_eq (h : H) : ηbar ⟨q h.val, ⟨h.val, h.property, rfl⟩⟩ = η h := by
    have hs := (Subgroup.mem_map.mp (show q h.val ∈ Hbar from ⟨h.val, h.property, rfl⟩)).choose_spec
    let g₁ : H := ⟨_, hs.1⟩
    have hq_eq : q (g₁.val * h.val⁻¹) = 1 := by
      rw [map_mul, map_inv, hs.2, mul_inv_cancel]
    obtain ⟨u, hu, he⟩ := (QuotientGroup.eq_one_iff _).mp hq_eq
    have heq : g₁ * h⁻¹ = u := Subtype.ext he.symm
    have h1 : η (g₁ * h⁻¹) = 1 := by rw [heq]; exact hu
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  obtain ⟨φ, hφ⟩ := extend_char_comm Hbar.subtype Subtype.val_injective ηbar
  refine ⟨φ.comp q, fun h => ?_⟩
  change φ (Hbar.subtype ⟨q h.val, ⟨h.val, h.property, rfl⟩⟩) = η h
  rw [hφ, hηbar_eq]

/-- CRT splitting of a finite-order character into prime-power order characters. -/
theorem crt_split_char {A B : Type*} [CommGroup A] [CommGroup B]
    (χ : A →* B) {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (hord : ∀ x : A, χ x ^ (m₁ * m₂) = 1) :
    ∃ (χ₁ χ₂ : A →* B),
      (∀ x : A, χ x = χ₁ x * χ₂ x) ∧
      (∀ x : A, χ₁ x ^ m₁ = 1) ∧
      (∀ x : A, χ₂ x ^ m₂ = 1) ∧
      (∀ x : A, χ x = 1 → χ₁ x = 1 ∧ χ₂ x = 1) := by
  have hbez : (Nat.gcd m₁ m₂ : ℤ) = (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ :=
    Nat.gcd_eq_gcd_ab m₁ m₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let a : ℤ := Nat.gcdB m₁ m₂
  let b : ℤ := Nat.gcdA m₁ m₂
  let χ₁ : A →* B :=
    { toFun := fun x => χ x ^ ((m₂ : ℤ) * a)
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, mul_zpow] }
  let χ₂ : A →* B :=
    { toFun := fun x => χ x ^ ((m₁ : ℤ) * b)
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, mul_zpow] }
  refine ⟨χ₁, χ₂, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · change χ x = χ x ^ ((m₂ : ℤ) * a) * χ x ^ ((m₁ : ℤ) * b)
    rw [← zpow_add, add_comm, ← hbez, zpow_one]
  · change (χ x ^ ((m₂ : ℤ) * a)) ^ m₁ = 1
    rw [← zpow_natCast, ← zpow_mul,
      show (m₂ : ℤ) * a * (m₁ : ℤ) = ((m₁ * m₂ : ℕ) : ℤ) * a by push_cast; ring,
      zpow_mul, zpow_natCast, hord x, one_zpow]
  · change (χ x ^ ((m₁ : ℤ) * b)) ^ m₂ = 1
    rw [← zpow_natCast, ← zpow_mul,
      show (m₁ : ℤ) * b * (m₂ : ℤ) = ((m₁ * m₂ : ℕ) : ℤ) * b by push_cast; ring,
      zpow_mul, zpow_natCast, hord x, one_zpow]
  · simp [χ₁, χ₂, hx]

end DivisibleAndCentral

section RiemannDefectStabilize

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- Public uniform defect bound (re-exporting the proof structure of `PicardFinite`). -/
theorem defect_bounded (h : IsGlobalFunctionField k F) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, defect h D ≤ C := by
  have ht : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
    parameter_transcendental k F h
  let t : Fˣ := Units.mk0 _ ht.ne_zero
  let P : GlobalFunctionFieldPlace k F →₀ ℤ := -divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  let Z : GlobalFunctionFieldPlace k F →₀ ℤ := divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  have hsplit : divisor h (diagonalUnitsEmbedding h t) = Z - P := by
    ext v
    simp only [Z, P, Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    omega
  have hZP : weighted Z = weighted P := by
    have hp0 : degree h (diagonalUnitsEmbedding h t) = 0 := degree_principal h t
    rw [degree, hsplit, map_sub] at hp0
    omega
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have ht' : Transcendental k t.val := ht
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht'
  have hP_eq : weighted P = (Module.finrank (IntermediateField.adjoin k {t.val}) F : ℤ) :=
    le_antisymm (hZP ▸ zero_upper_bound h t ht') (pole_lower_bound h t ht')
  have hd_pos : 0 < Module.finrank (IntermediateField.adjoin k {t.val}) F := Module.finrank_pos
  obtain ⟨E, hE, hgrowth⟩ := pole_growth h t ht'
  have hE_nonneg : 0 ≤ weighted E := by
    rw [weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hE w)
  refine ⟨1 + weighted E, by omega, fun D => ?_⟩
  let B : GlobalFunctionFieldPlace k F →₀ ℤ := D ⊔ 0
  have hB : 0 ≤ B := le_sup_right
  let n : ℕ := (weighted B).toNat + 1
  let S : GlobalFunctionFieldPlace k F →₀ ℤ := E + n • P
  have hn_le : n ≤ ell h S := by
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * Module.finrank (IntermediateField.adjoin k {t.val}) F :=
        Nat.mul_le_mul_left n hd_pos
      _ ≤ ell h S := hgrowth n
  have hu := ell_le_of_le h (S - B) S (sub_le_self S hB)
  rw [map_sub] at hu
  have hBn : weighted B ≤ ((weighted B).toNat : ℤ) := Int.self_le_toNat _
  have hpos : 0 < ell h (S - B) := by
    have : (n : ℤ) = ((weighted B).toNat : ℤ) + 1 := by simp [n]
    omega
  have := space_finiteDimensional h (S - B)
  have hne : (space h (S - B)) ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hpos)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  let u : Fˣ := Units.mk0 x hx0
  have hu' : 0 ≤ (S - B) + divisor h (diagonalUnitsEmbedding h u) :=
    (mem_space_unit h (S - B) u).mp hx
  have hDS : D ≤ S + divisor h (diagonalUnitsEmbedding h u) := by
    refine le_trans (show D ≤ B from le_sup_left) ?_
    rw [sub_add_eq_add_sub] at hu'
    exact sub_nonneg.mp hu'
  have hmono := defect_mono h D (S + divisor h (diagonalUnitsEmbedding h u)) hDS
  rw [defect_principal_translate, degree_principal, add_zero] at hmono
  have hS_bound : defect h S ≤ 1 + weighted E := by
    have hg : (n : ℤ) * (Module.finrank (IntermediateField.adjoin k {t.val}) F : ℤ) ≤
        (ell h (E + n • P) : ℤ) := by
      exact_mod_cast hgrowth n
    change 1 + weighted (E + n • P) - (ell h (E + n • P) : ℤ) ≤ 1 + weighted E
    rw [map_add, map_nsmul, nsmul_eq_mul, hP_eq]
    omega
  exact hmono.trans hS_bound

/-- For any effective divisor `D₀` and integer `p ≥ 2`, scaling `D₀` by a power `p ^ m`
stabilizes the Riemann defect: `ell(p · D) - ell(D) = (p - 1) · deg(D)`. -/
theorem defect_stabilize_pow (h : IsGlobalFunctionField k F)
    {p : ℕ} (hp : 1 < p) (D₀ : GlobalFunctionFieldPlace k F →₀ ℤ) (hD₀ : 0 ≤ D₀) :
    ∃ m : ℕ,
      let D := (p ^ m) • D₀
      (ell h (p • D) : ℤ) - (ell h D : ℤ) = ((p : ℤ) - 1) * weighted D := by
  obtain ⟨C, _, hC⟩ := defect_bounded h
  have hmono (m : ℕ) : defect h ((p ^ m) • D₀) ≤ defect h ((p ^ (m + 1)) • D₀) := by
    apply defect_mono h
    intro v
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    have hpow : (p ^ m : ℤ) ≤ (p ^ (m + 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    exact mul_le_mul_of_nonneg_right hpow (hD₀ v)
  have hstep : ∃ m : ℕ, defect h ((p ^ (m + 1)) • D₀) = defect h ((p ^ m) • D₀) := by
    by_contra! hne
    have hinc (m : ℕ) : defect h ((p ^ m) • D₀) + 1 ≤ defect h ((p ^ (m + 1)) • D₀) := by
      have hlt : defect h ((p ^ m) • D₀) < defect h ((p ^ (m + 1)) • D₀) :=
        lt_of_le_of_ne (hmono m) (hne m).symm
      omega
    have hlin (m : ℕ) : defect h D₀ + (m : ℤ) ≤ defect h ((p ^ m) • D₀) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hinc m
        push_cast
        omega
    let N : ℕ := (C - defect h D₀).toNat + 1
    have h1 := hlin N
    have h2 := hC ((p ^ N) • D₀)
    have h3 : C - defect h D₀ ≤ ((C - defect h D₀).toNat : ℤ) := Int.self_le_toNat _
    have hN : (N : ℤ) = ((C - defect h D₀).toNat : ℤ) + 1 := by simp [N]
    omega
  obtain ⟨m, hm⟩ := hstep
  refine ⟨m, ?_⟩
  have heq : (p ^ (m + 1)) • D₀ = p • ((p ^ m) • D₀) := by
    rw [pow_succ', mul_smul]
  rw [heq] at hm
  unfold defect at hm
  rw [map_nsmul, nsmul_eq_mul] at hm
  linarith

end RiemannDefectStabilize

section LocalArtinSchreierNorm

/-- Algebraic norm identity for the shifted root `β = x * α⁻¹` of `α^p - α = x`:
if `P(T) = T^p + T^{p-1} - x^{p-1}`, then `z^p * P(z⁻¹) = 1 + z - z^p * x^{p-1}`. -/
theorem artin_schreier_poly_eval {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    (x z : K) (hz : z ≠ 0) :
    z ^ p * ((z⁻¹) ^ p + (z⁻¹) ^ (p - 1) - x ^ (p - 1)) = 1 + z - z ^ p * x ^ (p - 1) := by
  have h1 : z ^ p * (z⁻¹) ^ p = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  have h2 : z ^ p * (z⁻¹) ^ (p - 1) = z := by
    have hzp : z ^ p = z * z ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
    rw [hzp, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  rw [mul_sub, mul_add, h1, h2]

/-- If `α ^ p - α = x` with `x ≠ 0`, then `β := x * α⁻¹` satisfies `β^p + β^{p-1} - x^{p-1} = 0`. -/
theorem artin_schreier_beta_root {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    {x α : K} (hx : x ≠ 0) (hα : α ^ p - α = x) :
    let β := x * α⁻¹
    β ^ p + β ^ (p - 1) - x ^ (p - 1) = 0 := by
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne', sub_zero] at hα
    exact hx hα.symm
  dsimp only
  have hmul : α ^ p * ((x * α⁻¹) ^ p + (x * α⁻¹) ^ (p - 1) - x ^ (p - 1)) =
      x ^ (p - 1) * (x + α - α ^ p) := by
    have ha1 : α ^ p * (α⁻¹) ^ p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα0, one_pow]
    have ha2 : α ^ p * (α⁻¹) ^ (p - 1) = α := by
      have hap : α ^ p = α * α ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
      rw [hap, mul_assoc, ← mul_pow, mul_inv_cancel₀ hα0, one_pow, mul_one]
    have hx1 : x ^ p = x ^ (p - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    rw [mul_pow, mul_pow, mul_sub, mul_add,
      show α ^ p * (x ^ p * (α⁻¹) ^ p) = x ^ p * (α ^ p * (α⁻¹) ^ p) by ring, ha1, mul_one,
      show α ^ p * (x ^ (p - 1) * (α⁻¹) ^ (p - 1)) = x ^ (p - 1) * (α ^ p * (α⁻¹) ^ (p - 1)) by ring,
      ha2, hx1]
    ring
  have hzero : x + α - α ^ p = 0 := by
    rw [← hα]; ring
  rw [hzero, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero p hα0)

end LocalArtinSchreierNorm

section PureInseparableIntersection

/-- In a global function field `L` of char `p` (`[FunctionField (ZMod p) L]`),
every uniformizer `t ∈ L` at a discrete valuation `v` satisfies `L ∩ L_v^p = L^p`. -/
theorem field_inter_completion_pows {p : ℕ} [hp : Fact p.Prime]
    {L : Type*} [Field L] [CharP L p] [Algebra (RatFunc (ZMod p)) L]
    [FunctionField (ZMod p) L]
    (v : ValuationSubring L) [IsDiscreteValuationRing v]
    {u : L} {y : v.valuation.Completion}
    (hy : (↑(WithVal.toVal v.valuation u) : v.valuation.Completion) = y ^ p) :
    ∃ a : L, u = a ^ p := by
  classical
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  let E := v.valuation.Completion
  let inc : L →+* E := UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v.valuation).symm.toRingHom
  have hinc_val (x : L) : Valued.v (inc x) = v.valuation x :=
    Valued.valuedCompletion_apply (WithVal.toVal v.valuation x)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v
  have hϖ0 : (ϖ : L) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  let t : L := ϖ.val
  have hvt_lt : v.valuation t < 1 := (v.valuation_lt_one_iff ϖ).mp hϖ.not_isUnit
  have hvt_ne : v.valuation t ≠ 0 := (map_ne_zero v.valuation).mpr hϖ0
  -- Valuation of any unit of `v` is 1.
  have hval_unit (u₀ : vˣ) : v.valuation u₀.val.val = 1 := by
    have hle1 : v.valuation u₀.val.val ≤ 1 := v.valuation_le_one u₀.val
    have hle2 : v.valuation (u₀⁻¹ : vˣ).val.val ≤ 1 := v.valuation_le_one (u₀⁻¹ : vˣ).val
    have hprod : v.valuation u₀.val.val * v.valuation (u₀⁻¹ : vˣ).val.val = 1 := by
      rw [← map_mul]
      have h1 : u₀.val.val * (u₀⁻¹ : vˣ).val.val = 1 := congrArg Subtype.val u₀.mul_inv
      rw [h1, map_one]
    refine le_antisymm hle1 ?_
    calc (1 : _) = v.valuation u₀.val.val * v.valuation (u₀⁻¹ : vˣ).val.val := hprod.symm
      _ ≤ v.valuation u₀.val.val * 1 := by
        rw [mul_one]
        exact mul_le_of_le_one_right zero_le hle2
      _ = v.valuation u₀.val.val := mul_one _
  -- Valuation of any nonzero element of `L` is an integer power of `v.valuation t`.
  have hval_pow (x : L) (hx : x ≠ 0) : ∃ m : ℤ, v.valuation x = (v.valuation t) ^ m := by
    have hmem : ∀ z : v, z ≠ 0 → ∃ n : ℕ, Associated z (ϖ ^ n) := fun z hz =>
      IsDiscreteValuationRing.associated_pow_irreducible hz hϖ
    rcases v.mem_or_inv_mem x with hx' | hx'
    · obtain ⟨n, hn⟩ := hmem ⟨x, hx'⟩ (fun h => hx (congrArg Subtype.val h))
      obtain ⟨u₀, hu₀⟩ := hn.symm
      refine ⟨(n : ℤ), ?_⟩
      have he : x = t ^ n * u₀.val.val := by
        have := congrArg Subtype.val hu₀.symm
        simpa [t] using this
      rw [he, map_mul, map_pow, hval_unit u₀, mul_one, zpow_natCast]
    · obtain ⟨n, hn⟩ := hmem ⟨x⁻¹, hx'⟩ (fun h => inv_ne_zero hx (congrArg Subtype.val h))
      obtain ⟨u₀, hu₀⟩ := hn.symm
      refine ⟨-(n : ℤ), ?_⟩
      have he : x⁻¹ = t ^ n * u₀.val.val := by
        have := congrArg Subtype.val hu₀.symm
        simpa [t] using this
      have hvi := congrArg v.valuation he
      rw [map_inv₀, map_mul, map_pow, hval_unit u₀, mul_one] at hvi
      rw [zpow_neg, zpow_natCast, ← hvi, inv_inv]
  -- Powers `t ^ i` (`0 ≤ i < p`) have distinct valuations mod `p` over `E^p`.
  have hpow_inj {m₁ m₂ : ℤ} (h : (v.valuation t) ^ m₁ = (v.valuation t) ^ m₂) : m₁ = m₂ := by
    have hpos : (0 : _) < v.valuation t := zero_lt_iff.mpr hvt_ne
    exact (zpow_right_strictAnti₀ hpos hvt_lt).injective h
  have hind_E (c : Fin p → E) (hc : ∑ i : Fin p, (c i) ^ p * (inc t) ^ i.val = 0) :
      ∀ i : Fin p, c i = 0 := by
    by_contra! hex
    let S : Finset (Fin p) := Finset.univ.filter fun i => c i ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S
      (fun i => Valued.v ((c i) ^ p * (inc t) ^ i.val)) hSne
    have hi₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
    -- Any `j ∈ S` with `j ≠ i₀` has strictly smaller valuation (since mod `p` orders differ!).
    have hval_c (i : Fin p) (hi : c i ≠ 0) : ∃ m : ℤ, Valued.v (c i) = (v.valuation t) ^ m := by
      have hne : Valued.v.restrict (c i) ≠ 0 := (map_ne_zero _).mpr hi
      have hcl : c i ∈ closure (Set.range inc) := by
        have hdense : DenseRange (WithVal.equiv v.valuation).symm :=
          (WithVal.equiv v.valuation).symm.surjective.denseRange
        exact UniformSpace.Completion.denseRange_coe.comp hdense
          (UniformSpace.Completion.continuous_coe _) (c i)
      obtain ⟨z, hz, ⟨x, rfl⟩⟩ := (mem_closure_iff.mp hcl)
        {z | Valued.v.restrict z = Valued.v.restrict (c i)} (Valued.isOpen_sphere E hne) rfl
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hz
        exact hne (hz.symm.trans (map_zero _))
      obtain ⟨m, hm⟩ := hval_pow x hx0
      refine ⟨m, ?_⟩
      rw [← hm, ← hinc_val x]
      exact (Valued.v.restrict_inj.mp hz).symm
    have hlt_other (j : Fin p) (hjS : j ∈ S) (hji : j ≠ i₀) :
        Valued.v ((c j) ^ p * (inc t) ^ j.val) < Valued.v ((c i₀) ^ p * (inc t) ^ i₀.val) := by
      have hle := hmax j hjS
      refine lt_of_le_of_ne hle fun heq => hji ?_
      obtain ⟨mj, hmj⟩ := hval_c j (Finset.mem_filter.mp hjS).2
      obtain ⟨mi, hmi⟩ := hval_c i₀ hi₀
      rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hmj, hmi, hinc_val,
        ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hvt_ne,
        ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hvt_ne] at heq
      have hmeq := hpow_inj heq
      have hdvd : (p : ℤ) ∣ ((j.val : ℤ) - (i₀.val : ℤ)) := ⟨mi - mj, by linarith⟩
      have hjlt : j.val < p := j.isLt
      have hilt : i₀.val < p := i₀.isLt
      have hzero : (j.val : ℤ) - (i₀.val : ℤ) = 0 := by
        rcases lt_trichotomy ((j.val : ℤ) - (i₀.val : ℤ)) 0 with hneg | h0 | hpos
        · have hle : (p : ℤ) ≤ -((j.val : ℤ) - (i₀.val : ℤ)) :=
            Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd)
          omega
        · exact h0
        · have hle : (p : ℤ) ≤ (j.val : ℤ) - (i₀.val : ℤ) :=
            Int.le_of_dvd hpos hdvd
          omega
      ext
      omega
    have hsum_S : ∑ i ∈ S, (c i) ^ p * (inc t) ^ i.val = 0 := by
      rw [← hc]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have h0 : c i = 0 := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      rw [h0, zero_pow hp.out.ne_zero, zero_mul]
    rw [← Finset.add_sum_erase _ _ hi₀S, add_comm] at hsum_S
    have hlt_rest : Valued.v (∑ j ∈ S.erase i₀, (c j) ^ p * (inc t) ^ j.val) <
        Valued.v ((c i₀) ^ p * (inc t) ^ i₀.val) := by
      have hpos : (0 : _) < Valued.v ((c i₀) ^ p * (inc t) ^ i₀.val) :=
        zero_lt_iff.mpr ((map_ne_zero _).mpr
          (mul_ne_zero (pow_ne_zero p hi₀) (pow_ne_zero _ ((map_ne_zero inc).mpr hϖ0))))
      have hsum_lt : ∀ (T : Finset (Fin p)),
          (∀ j ∈ T, Valued.v ((c j) ^ p * (inc t) ^ j.val) <
            Valued.v ((c i₀) ^ p * (inc t) ^ i₀.val)) →
          Valued.v (∑ j ∈ T, (c j) ^ p * (inc t) ^ j.val) <
            Valued.v ((c i₀) ^ p * (inc t) ^ i₀.val) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simpa using hpos
        | insert a T ha ih =>
          intro hT
          rw [Finset.sum_insert ha]
          exact Valuation.map_add_lt _ (hT a (Finset.mem_insert_self _ _))
            (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))
      exact hsum_lt (S.erase i₀) fun j hj =>
        hlt_other j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have heq_max := Valued.v.map_add_eq_of_lt_right hlt_rest
    rw [hsum_S, map_zero] at heq_max
    exact ((map_ne_zero _).mpr
      (mul_ne_zero (pow_ne_zero p hi₀) (pow_ne_zero _ ((map_ne_zero inc).mpr hϖ0)))) heq_max.symm
  -- Now show `[L : L^p] = p` so `{1, t, ..., t^{p-1}}` spans `L` over `L^p`.
  let Lp : Subfield L := (frobenius L p).fieldRange
  have hli_L : LinearIndependent Lp (fun i : Fin p => t ^ i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hE : ∑ j : Fin p, (inc (g j).val) * (inc t) ^ j.val = 0 := by
      have := congrArg inc hg
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      change inc (g j).val * inc t ^ j.val = inc ((g j).val * t ^ j.val)
      rw [map_mul, map_pow]
    choose c hc using fun j : Fin p => (g j).property
    have hE' : ∑ j : Fin p, (inc (c j)) ^ p * (inc t) ^ j.val = 0 := by
      rw [← hE]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_pow, ← hc j]
      rfl
    have hci : inc (c i) = 0 := hind_E (fun j => inc (c j)) hE' i
    have hci0 : c i = 0 := (map_eq_zero_iff inc inc.injective).mp hci
    apply Subtype.ext
    change (g i).val = 0
    rw [← hc i, hci0]
    exact zero_pow hp.out.ne_zero
  -- Show `u ∈ Submodule.span Lp (Set.range fun i : Fin p => t ^ i.val)` by comparing
  -- `Kp`-dimension (`Kp = (RatFunc (ZMod p))^p`): `L` is spanned by `p * d` elements over `Kp`,
  -- whereas `p + 1` `Lp`-independent elements give `(p + 1) * d` `Kp`-independent elements!
  let K := RatFunc (ZMod p)
  let Kp : Subfield K := (frobenius K p).fieldRange
  let e_K : K ≃+* Kp :=
    RingEquiv.ofBijective (frobenius K p).rangeRestrict
      ⟨fun a b h => frobenius_inj K p (congrArg Subtype.val h),
       fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  have hspan_K : Submodule.span Kp (Set.range fun i : Fin p => (RatFunc.X : K) ^ i.val) = ⊤ := by
    apply eq_top_iff.mpr
    intro f _
    let P : Polynomial (ZMod p) := f.num * f.denom ^ (p - 1)
    let Q : Polynomial (ZMod p) := f.denom
    have hQ0 : Q ≠ 0 := RatFunc.denom_ne_zero f
    have hf_eq : f = algebraMap (Polynomial (ZMod p)) K P /
        (algebraMap (Polynomial (ZMod p)) K Q) ^ p := by
      have hQp : (algebraMap (Polynomial (ZMod p)) K Q) ^ p =
          algebraMap (Polynomial (ZMod p)) K (Q ^ (p - 1)) *
            algebraMap (Polynomial (ZMod p)) K Q := by
        rw [← map_pow, ← map_mul, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
      have hQ1ne : algebraMap (Polynomial (ZMod p)) K (Q ^ (p - 1)) ≠ 0 := by
        simpa [map_zero] using
          (FaithfulSMul.algebraMap_injective (Polynomial (ZMod p)) K).ne_iff.mpr
            (pow_ne_zero _ hQ0)
      rw [hQp, show P = f.num * Q ^ (p - 1) from rfl, map_mul, mul_comm (algebraMap _ _ f.num),
        mul_div_mul_left _ _ hQ1ne, RatFunc.num_div_denom]
    have hmem_pow (r : Polynomial (ZMod p)) :
        algebraMap (Polynomial (ZMod p)) K r ∈
          Submodule.span Kp (Set.range fun i : Fin p => (RatFunc.X : K) ^ i.val) := by
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ h₁ h₂ =>
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
      | monomial m c =>
        have hcm : (c : ZMod p) ^ p = c := by simp
        let q := m / p
        let rem : Fin p := ⟨m % p, Nat.mod_lt m hp.out.pos⟩
        have hm_eq : m = p * q + rem.val := (Nat.div_add_mod m p).symm
        let coeff_rf : K :=
          algebraMap (Polynomial (ZMod p)) K (Polynomial.C c * Polynomial.X ^ q)
        have hval_rf : algebraMap (Polynomial (ZMod p)) K (Polynomial.monomial m c) =
            coeff_rf ^ p * (RatFunc.X : K) ^ rem.val := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, hm_eq, pow_add, pow_mul, ← mul_assoc]
          have h1 : Polynomial.C c * (Polynomial.X ^ p) ^ q =
              (Polynomial.C c * Polynomial.X ^ q) ^ p := by
            rw [mul_pow, ← Polynomial.C_pow, hcm, ← pow_mul, ← pow_mul, mul_comm q p]
          rw [h1, map_mul, map_pow, map_pow]
          rfl
        rw [hval_rf]
        change (e_K coeff_rf) • (RatFunc.X : K) ^ rem.val ∈ _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨rem, rfl⟩)
    rw [hf_eq, div_eq_inv_mul]
    change (e_K (algebraMap (Polynomial (ZMod p)) K Q))⁻¹ • (algebraMap (Polynomial (ZMod p)) K P) ∈ _
    exact Submodule.smul_mem _ _ (hmem_pow P)
  have hu_mem : u ∈ Submodule.span Lp (Set.range fun i : Fin p => t ^ i.val) := by
    by_contra hu_not
    -- Let `b : Fin d → L` be a `K`-basis of `L` (`d = finrank K L > 0`).
    let d : ℕ := Module.finrank K L
    have hd_pos : 0 < d := Module.finrank_pos
    let b : Module.Basis (Fin d) K L := Module.finBasis K L
    -- `L` is spanned over `Kp` by the `p * d` elements `(X^i) • (b j)`.
    have hspan_Kp : Submodule.span Kp
        (Set.range fun ij : Fin p × Fin d => ((RatFunc.X : K) ^ ij.1.val) • b ij.2) = ⊤ := by
      apply eq_top_iff.mpr
      intro z _
      rw [← b.sum_repr z]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hmemK : b.repr z j ∈ Submodule.span Kp (Set.range fun i : Fin p => (RatFunc.X : K) ^ i.val) := by
        rw [hspan_K]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmemK
      obtain ⟨c, hc⟩ := hmemK
      rw [← hc, Finset.sum_smul]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hsm : (c i • (RatFunc.X : K) ^ i.val) • b j = c i • (((RatFunc.X : K) ^ i.val) • b j) :=
        mul_smul (c i).val ((RatFunc.X : K) ^ i.val) (b j)
      rw [hsm]
      exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨(i, j), rfl⟩)
    -- Meanwhile, `w : Fin (p + 1) → L` (`t^0, ..., t^{p-1}, u`) is `Lp`-linearly independent!
    let w : Fin (p + 1) → L := Fin.snoc (fun i : Fin p => t ^ i.val) u
    have hli_w : LinearIndependent Lp w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∑ i : Fin p, g i.castSucc • t ^ i.val + g (Fin.last p) • u = 0 := by
        rw [Fin.sum_univ_castSucc] at hg
        simpa [w, Fin.snoc_castSucc, Fin.snoc_last] using hg
      have hlast : g (Fin.last p) = 0 := by
        by_contra hne
        apply hu_not
        have hu_eq : u = ∑ i : Fin p, (-(g (Fin.last p))⁻¹ * g i.castSucc) • t ^ i.val := by
          have h1 : g (Fin.last p) • u = -(∑ i : Fin p, g i.castSucc • t ^ i.val) :=
            eq_neg_of_add_eq_zero_right hg'
          have h2 := congrArg (fun z : L => (g (Fin.last p))⁻¹ • z) h1
          rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun i _ => by rw [neg_mul, neg_smul, mul_smul]
        rw [hu_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hlast, zero_smul, add_zero] at hg'
      have hprev := (Fintype.linearIndependent_iff.mp hli_L) (fun i => g i.castSucc) hg'
      intro k
      refine Fin.lastCases hlast (fun i => hprev i) k
    -- Hence `(b j)^p * w k` (`(p + 1) * d` elements!) are `Kp`-linearly independent!
    have hli_Kp : LinearIndependent Kp
        (fun kj : Fin (p + 1) × Fin d => (b kj.2) ^ p * w kj.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      choose r hr using fun kj : Fin (p + 1) × Fin d => (c kj).property
      have hLp_comb : ∑ k : Fin (p + 1),
          (⟨(∑ j : Fin d, r (k, j) • b j) ^ p, ⟨∑ j : Fin d, r (k, j) • b j, rfl⟩⟩ : Lp) • w k = 0 := by
        rw [← hc, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (∑ j : Fin d, r (k, j) • b j) ^ p * w k = ∑ j : Fin d, (c (k, j)) • ((b j) ^ p * w k)
        rw [sum_pow_char, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcj : (c (k, j)).val = (r (k, j)) ^ p := (hr (k, j)).symm
        rw [Algebra.smul_def, mul_pow, ← map_pow, ← hcj]
        change (algebraMap K L (c (k, j)).val) * (b j) ^ p * w k = (c (k, j)).val • ((b j) ^ p * w k)
        rw [Algebra.smul_def, mul_assoc]
      have hzero_k := (Fintype.linearIndependent_iff.mp hli_w) _ hLp_comb
      rintro ⟨k, j⟩
      have hk0 : (∑ j' : Fin d, r (k, j') • b j') ^ p = 0 := congrArg Subtype.val (hzero_k k)
      have hk0' : ∑ j' : Fin d, r (k, j') • b j' = 0 := eq_zero_of_pow_eq_zero hk0
      have hr0 : r (k, j) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hk0' j
      apply Subtype.ext
      change (c (k, j)).val = 0
      rw [← hr (k, j), hr0]
      exact zero_pow hp.out.ne_zero
    -- Compare cardinalities: `(p + 1) * d ≤ finrank Kp L ≤ p * d`, impossible since `d > 0`!
    have hfin_KpL : FiniteDimensional Kp L := by
      refine ⟨⟨Finset.univ.image (fun ij : Fin p × Fin d => ((RatFunc.X : K) ^ ij.1.val) • b ij.2), ?_⟩⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hspan_Kp
    have hle : Module.finrank Kp L ≤ p * d := by
      have h1 := finrank_span_le_card (R := Kp)
        (Set.range fun ij : Fin p × Fin d => ((RatFunc.X : K) ^ ij.1.val) • b ij.2)
      rw [hspan_Kp, finrank_top] at h1
      have h2 : (Set.range fun ij : Fin p × Fin d => ((RatFunc.X : K) ^ ij.1.val) • b ij.2).toFinset.card ≤ p * d := by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le).trans (by simp)
      exact h1.trans h2
    have hge : (p + 1) * d ≤ Module.finrank Kp L := by
      have h1 := hli_Kp.fintype_card_le_finrank
      simpa [Fintype.card_prod, Fintype.card_fin] using h1
    nlinarith
  rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
  obtain ⟨g, hg⟩ := hu_mem
  choose a ha using fun i : Fin p => (g i).property
  have hu_eq : u = ∑ i : Fin p, (a i) ^ p * t ^ i.val := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (g i).val * t ^ i.val = (a i) ^ p * t ^ i.val
    rw [← ha i]
    rfl
  let c : Fin p → E := fun i => if i = ⟨0, hp.out.pos⟩ then inc (a i) - y else inc (a i)
  have hsum_zero : ∑ i : Fin p, (c i) ^ p * (inc t) ^ i.val = 0 := by
    have h0 : (⟨0, hp.out.pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
    have h1 : inc u = ∑ i : Fin p, (inc (a i)) ^ p * (inc t) ^ i.val := by
      rw [hu_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, map_pow]
    have h2 : ∑ i : Fin p, (c i) ^ p * (inc t) ^ i.val =
        (∑ i : Fin p, (inc (a i)) ^ p * (inc t) ^ i.val) - y ^ p := by
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
      have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hp.out.pos⟩, (c i) ^ p * (inc t) ^ i.val =
          ∑ i ∈ Finset.univ.erase ⟨0, hp.out.pos⟩, (inc (a i)) ^ p * (inc t) ^ i.val := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ ⟨0, hp.out.pos⟩ := Finset.ne_of_mem_erase hi
        dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
      rw [hrest]
      have hc0 : c ⟨0, hp.out.pos⟩ = inc (a ⟨0, hp.out.pos⟩) - y := by simp [c]
      rw [hc0, pow_zero, mul_one, mul_one]
      let _ : CharP E p := charP_of_injective_ringHom inc.injective p
      rw [sub_pow_char]
      ring
    rw [h2, ← h1]
    change inc u - y ^ p = 0
    rw [sub_eq_zero]
    exact hy
  have hc_zero := hind_E c hsum_zero
  refine ⟨a ⟨0, hp.out.pos⟩, ?_⟩
  rw [hu_eq, Finset.sum_eq_single ⟨0, hp.out.pos⟩]
  · simp
  · intro i _ hi
    have hci := hc_zero i
    dsimp only [c] at hci
    rw [ite_eq_right_iff.mpr fun h => (hi h).elim] at hci
    rw [(map_eq_zero_iff inc inc.injective).mp hci, zero_pow hp.out.ne_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

end PureInseparableIntersection

end
end GL1LocalAndReduction
