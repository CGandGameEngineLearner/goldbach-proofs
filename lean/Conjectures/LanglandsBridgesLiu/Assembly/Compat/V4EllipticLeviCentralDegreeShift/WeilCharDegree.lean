-- Adapted from community proof Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.WeilCharDegree.
-- Source revision 33b4372d79e9d87ee3c8f186045fc2a43d5b03f6, original SHA256 93a661f9515156f0b6a369ce7de483a29075c1d56a7acb36567eae6d1e39ec2b.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.CenterChar
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.PicardFinite
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Reciprocity
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.Abelianization

namespace V4ELCDS
noncomputable section

open scoped BigOperators Classical
open Filter Topology V4WTDU

/-! ### Part 1: Finite Picard-zero exponent & finite DVR unit-congruence exponent -/

section PicardAndRay

open LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleTopology LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree LB4Liuxiv.PrincipalAdeleDiscreteness
open LB4Liuxiv.FunctionFieldRiemannRochBounds LB4Liuxiv.FunctionFieldPrincipalDegree

variable {k₀ L : Type} [Field k₀] [Field L] [Algebra k₀ L] [Algebra (RatFunc k₀) L]

private lemma single_bound (v : GlobalFunctionFieldPlace k₀ L)
    (D : GlobalFunctionFieldPlace k₀ L →₀ ℤ) (hD : 0 ≤ D) :
    (v.degree : ℤ) * D v ≤ weighted D := by
  by_cases hv : v ∈ D.support
  · rw [weighted_apply]
    exact Finset.single_le_sum (f := fun w => (w.degree : ℤ) * D w)
      (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)) hv
  · rw [Finsupp.notMem_support_iff.mp hv, mul_zero, weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)

private lemma degree_bound (v : GlobalFunctionFieldPlace k₀ L)
    (D : GlobalFunctionFieldPlace k₀ L →₀ ℤ)
    (hD : 0 ≤ D) (hv : v ∈ D.support) :
    (v.degree : ℤ) ≤ weighted D := by
  have hp : 0 < D v := lt_of_le_of_ne (hD v) (Finsupp.mem_support_iff.mp hv).symm
  have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hp)
    (Int.natCast_nonneg v.degree)
  rw [zero_add, mul_one] at hb
  exact hb.trans (single_bound v D hD)

private lemma frobenius_diff_ne_zero {x : L} (hx : Transcendental k₀ x)
    {m : ℕ} (hm : 1 < m) : x ^ m - x ≠ 0 := by
  intro he
  have he' : (Polynomial.X : Polynomial k₀) ^ m = Polynomial.X := by
    apply transcendental_iff_injective.mp hx
    rw [Polynomial.aeval_X_pow, Polynomial.aeval_X]
    exact sub_eq_zero.mp he
  have := congrArg Polynomial.natDegree he'
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at this
  exact hm.ne' this

private lemma finite_effective_le (h : IsGlobalFunctionField k₀ L) (N : ℤ) :
    {E : GlobalFunctionFieldPlace k₀ L →₀ ℤ | 0 ≤ E ∧ weighted E ≤ N}.Finite := by
  have hfin_deg : ∀ n : ℕ, {w : GlobalFunctionFieldPlace k₀ L | w.degree = n}.Finite := by
    intro n
    by_cases hn : 0 < n
    · have : Finite k₀ := h.1
      have hm : 1 < Nat.card k₀ ^ n := one_lt_pow₀ Finite.one_lt_card hn.ne'
      have hx := parameter_transcendental k₀ L h
      let x := algebraMap (RatFunc k₀) L RatFunc.X
      refine ((finite_not_mem_valSubring h x hx.ne_zero).union
        (finite_valuation_ne_one h _ (frobenius_diff_ne_zero hx hm))).subset ?_
      intro w hw
      by_cases hg : x ∈ w.valSubring
      · refine Or.inr ?_
        change w.valSubring.valuation (x ^ (Nat.card k₀ ^ n) - x) ≠ 1
        have hsmall : w.valSubring.valuation (x ^ (Nat.card k₀ ^ w.degree) - x) < 1 := by
          have := finiteDimensional_residueField w h
          have : Finite w.residueField := Module.finite_of_finite k₀
          let _ := Fintype.ofFinite w.residueField
          have hc : Nat.card w.residueField = Nat.card k₀ ^ w.degree :=
            Module.natCard_eq_pow_finrank (K := k₀)
          let a : w.valSubring := ⟨x, hg⟩
          apply (w.valSubring.valuation_lt_one_iff (a ^ (Nat.card k₀ ^ w.degree) - a)).mp
          apply (IsLocalRing.residue_eq_zero_iff _).mp
          rw [map_sub, map_pow, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
        rw [← show w.degree = n from hw]
        exact hsmall.ne
      · exact Or.inl hg
    · refine Set.finite_empty.subset fun w hw => False.elim (hn ((show w.degree = n from hw) ▸ degree_pos w h))
  let S := {w : GlobalFunctionFieldPlace k₀ L | w.degree ≤ N.toNat}
  have hS : S.Finite := ((Set.finite_Iic N.toNat).biUnion fun i _ => hfin_deg i).subset fun w hw =>
    Set.mem_biUnion hw rfl
  have : Finite S := hS.to_subtype
  have hcoeff : ∀ (v : GlobalFunctionFieldPlace k₀ L) (D : GlobalFunctionFieldPlace k₀ L →₀ ℤ),
      0 ≤ D → D v ≤ weighted D := fun v D hD => by
    have hb := mul_le_mul_of_nonneg_right
      (show 1 ≤ (v.degree : ℤ) from Int.natCast_pos.mpr (degree_pos v h)) (hD v)
    rw [one_mul] at hb
    exact hb.trans (single_bound v D hD)
  have hz (E : GlobalFunctionFieldPlace k₀ L →₀ ℤ) (he : 0 ≤ E ∧ weighted E ≤ N)
      (w : GlobalFunctionFieldPlace k₀ L) (hw : w ∉ S) : E w = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hm
    have hb := (degree_bound w E he.1 hm).trans he.2
    apply hw
    change w.degree ≤ N.toNat
    omega
  refine Set.Finite.of_injOn (f := fun (E : GlobalFunctionFieldPlace k₀ L →₀ ℤ) (i : S) => E i.val)
    ?_ ?_ (Set.Finite.pi fun _ : S => Set.finite_Icc 0 N)
  · intro E he w _
    exact ⟨he.1 w.val, (hcoeff w.val E he.1).trans he.2⟩
  · intro E he B hb heq
    ext w
    by_cases hw : w ∈ S
    · exact congrFun heq ⟨w, hw⟩
    · rw [hz E he w hw, hz B hb w hw]

private lemma exists_effective_translate_above (h : IsGlobalFunctionField k₀ L) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ D : GlobalFunctionFieldPlace k₀ L →₀ ℤ,
      C ≤ weighted D → ∃ x : Lˣ, 0 ≤ D + divisor h (diagonalUnitsEmbedding h x) := by
  have hell_iff : ∀ D : GlobalFunctionFieldPlace k₀ L →₀ ℤ,
      0 < ell h D ↔ ∃ x : Lˣ, 0 ≤ D + divisor h (diagonalUnitsEmbedding h x) := by
    intro D
    have := space_finiteDimensional h D
    rw [ell, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
    exact ⟨fun ⟨x, hx, hne⟩ => ⟨Units.mk0 x hne, (mem_space_unit h D (Units.mk0 x hne)).mp hx⟩,
      fun ⟨x, hx⟩ => ⟨x.val, (mem_space_unit h D x).mpr hx, x.ne_zero⟩⟩
  have ht : Transcendental k₀ (algebraMap (RatFunc k₀) L RatFunc.X) :=
    parameter_transcendental k₀ L h
  let t : Lˣ := Units.mk0 _ ht.ne_zero
  let P_d : GlobalFunctionFieldPlace k₀ L →₀ ℤ := -divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  let Z_d : GlobalFunctionFieldPlace k₀ L →₀ ℤ := divisor h (diagonalUnitsEmbedding h t) ⊔ 0
  have hsplit : divisor h (diagonalUnitsEmbedding h t) = Z_d - P_d := by
    ext v; simp only [Z_d, P_d, Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]; omega
  have hZP : weighted Z_d = weighted P_d := by
    have hp0 : degree h (diagonalUnitsEmbedding h t) = 0 := degree_principal h t
    rw [degree, hsplit, map_sub] at hp0; omega
  have : FunctionField k₀ L := h.2.2.1
  have : IsScalarTower k₀ (RatFunc k₀) L := h.2.1
  have ht' : Transcendental k₀ (t : L) := ht
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht'
  have hP_eq : weighted P_d = (Module.finrank (IntermediateField.adjoin k₀ {t.val}) L : ℤ) :=
    le_antisymm (hZP ▸ zero_upper_bound h t ht') (pole_lower_bound h t ht')
  have hd_pos : 0 < Module.finrank (IntermediateField.adjoin k₀ {t.val}) L := Module.finrank_pos
  obtain ⟨E, hE, hgrowth⟩ := pole_growth h t ht'
  have hE_nonneg : 0 ≤ weighted E := by
    rw [weighted_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hE w)
  refine ⟨1 + weighted E, by omega, fun D hD => ?_⟩
  apply (hell_iff D).mp
  let B_d : GlobalFunctionFieldPlace k₀ L →₀ ℤ := D ⊔ 0
  have hB : 0 ≤ B_d := le_sup_right
  let n : ℕ := (weighted B_d).toNat + 1
  let S_d : GlobalFunctionFieldPlace k₀ L →₀ ℤ := E + n • P_d
  have hn_le : n ≤ ell h S_d :=
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * Module.finrank (IntermediateField.adjoin k₀ {t.val}) L := Nat.mul_le_mul_left n hd_pos
      _ ≤ ell h S_d := hgrowth n
  have hu := ell_le_of_le h (S_d - B_d) S_d (sub_le_self S_d hB)
  rw [map_sub] at hu
  have hBn : weighted B_d ≤ ((weighted B_d).toNat : ℤ) := Int.self_le_toNat _
  have hpos : 0 < ell h (S_d - B_d) := by
    have : (n : ℤ) = ((weighted B_d).toNat : ℤ) + 1 := by simp [n]
    omega
  obtain ⟨u, hu'⟩ := (hell_iff (S_d - B_d)).mp hpos
  have hDS : D ≤ S_d + divisor h (diagonalUnitsEmbedding h u) := by
    refine le_trans (le_sup_left (a := D) (b := 0)) ?_
    rw [sub_add_eq_add_sub] at hu'
    exact sub_nonneg.mp hu'
  have hmono := defect_mono h D (S_d + divisor h (diagonalUnitsEmbedding h u)) hDS
  rw [defect_principal_translate, degree_principal, add_zero] at hmono
  have hS_bound : defect h S_d ≤ 1 + weighted E := by
    have hg : (n : ℤ) * (Module.finrank (IntermediateField.adjoin k₀ {t.val}) L : ℤ) ≤
        (ell h (E + n • P_d) : ℤ) := by exact_mod_cast hgrowth n
    change 1 + weighted (E + n • P_d) - (ell h (E + n • P_d) : ℤ) ≤ 1 + weighted E
    rw [map_add, map_nsmul, nsmul_eq_mul, hP_eq]
    omega
  have hdef : defect h D ≤ 1 + weighted E := hmono.trans hS_bound
  rw [defect] at hdef
  omega

/-- Finite exponent of `Pic^0(L)`: there exists `H_pic > 0` such that every degree-zero
divisor `D` of `L` satisfies `H_pic • D = div(x)` for some `x ∈ Lˣ`. -/
theorem picard_zero_exponent (h : IsGlobalFunctionField k₀ L) :
    ∃ H_pic : ℕ, 0 < H_pic ∧ ∀ D : GlobalFunctionFieldPlace k₀ L →₀ ℤ,
      weighted D = 0 → ∃ x : Lˣ, H_pic • D = divisor h (diagonalUnitsEmbedding h x) := by
  let Div0 : AddSubgroup (GlobalFunctionFieldPlace k₀ L →₀ ℤ) :=
    (weighted (k := k₀) (F := L)).ker
  let prinHom : Lˣ →* Multiplicative (GlobalFunctionFieldPlace k₀ L →₀ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (divisor h (diagonalUnitsEmbedding h x))
      map_one' := by simp [divisor_one]
      map_mul' := fun x y => by simp [map_mul, divisor_mul] }
  let Prin : AddSubgroup Div0 :=
    { carrier := {D : Div0 | ∃ x : Lˣ, D.val = divisor h (diagonalUnitsEmbedding h x)}
      zero_mem' := ⟨1, by simp [divisor_one]⟩, add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by simp [hx, hy, map_mul, divisor_mul]⟩
      neg_mem' := fun ⟨x, hx⟩ => ⟨x⁻¹, by simp [hx, map_inv, divisor_inv]⟩ }
  obtain ⟨C, hC0, heff⟩ := exists_effective_translate_above h
  obtain ⟨v₀⟩ := nonempty_place h
  let D₀ : GlobalFunctionFieldPlace k₀ L →₀ ℤ := Finsupp.single v₀ C
  have hD₀_deg : C ≤ weighted D₀ := by
    rw [weighted_single]
    have hv : (1 : ℤ) ≤ (v₀.degree : ℤ) := Int.natCast_pos.mpr (degree_pos v₀ h)
    nlinarith
  let S : Set (GlobalFunctionFieldPlace k₀ L →₀ ℤ) := {E | 0 ≤ E ∧ weighted E ≤ weighted D₀}
  have hS_fin : S.Finite := finite_effective_le h (weighted D₀)
  have hsurj : (Set.univ : Set (Div0 ⧸ Prin)).Finite := by
    let f : S → Div0 ⧸ Prin := fun E =>
      if hdeg : weighted (E.val - D₀) = 0 then
        QuotientAddGroup.mk ⟨E.val - D₀, hdeg⟩
      else 0
    have : Finite S := hS_fin.to_subtype
    refine (Set.finite_range f).subset fun q _ => ?_
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hD0 : weighted D.val = 0 := D.property
    obtain ⟨u, hu⟩ := heff (D₀ + D.val) (by rw [map_add, hD0, add_zero]; exact hD₀_deg)
    let E : GlobalFunctionFieldPlace k₀ L →₀ ℤ := (D₀ + D.val) + divisor h (diagonalUnitsEmbedding h u)
    have hE_deg : weighted E = weighted D₀ := by
      simp only [E, map_add, hD0, add_zero]
      change weighted D₀ + degree h (diagonalUnitsEmbedding h u) = weighted D₀
      rw [degree_principal, add_zero]
    have hE_mem : E ∈ S := ⟨hu, hE_deg.le⟩
    refine ⟨⟨E, hE_mem⟩, ?_⟩
    have hsub_deg : weighted (E - D₀) = 0 := by rw [map_sub, hE_deg, sub_self]
    simp only [f, dite_eq_left hsub_deg]
    rw [QuotientAddGroup.eq]
    refine ⟨u⁻¹, ?_⟩
    change -(E - D₀) + D.val = divisor h (diagonalUnitsEmbedding h u⁻¹)
    rw [map_inv, divisor_inv]
    simp only [E]
    abel
  have hfin_pic : Finite (Div0 ⧸ Prin) := Set.finite_univ_iff.mp hsurj
  let H_pic : ℕ := Nat.card (Div0 ⧸ Prin)
  have hH_pos : 0 < H_pic := Nat.card_pos
  refine ⟨H_pic, hH_pos, fun D hD => ?_⟩
  let q : Div0 ⧸ Prin := QuotientAddGroup.mk ⟨D, hD⟩
  have hq0 : H_pic • q = 0 := by
    have h1 := pow_card_eq_one' (x := Multiplicative.ofAdd q)
    rw [← ofAdd_nsmul, ← ofAdd_zero] at h1
    exact Multiplicative.ofAdd.injective h1
  have hmem : H_pic • (⟨D, hD⟩ : Div0) ∈ Prin := by
    rw [← QuotientAddGroup.eq_zero_iff]
    exact hq0
  exact hmem

/-- For a DVR `R` with finite residue field and uniformizer `π`, the quotient `R ⧸ (π ^ m)` is finite. -/
lemma dvr_quot_pow_finite {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] (π : R) (hπ : Irreducible π) (m : ℕ) :
    Finite (R ⧸ Ideal.span {π ^ m}) := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact inferInstance
  | succ m ih =>
    let I₁ := Ideal.span ({π ^ (m + 1)} : Set R)
    let I₀ := Ideal.span ({π ^ m} : Set R)
    have hle : I₁ ≤ I₀ := by
      rw [Ideal.span_singleton_le_span_singleton, pow_succ]
      exact dvd_mul_right _ _
    let proj : (R ⧸ I₁) →+ (R ⧸ I₀) := (Ideal.Quotient.factor hle).toAddMonoidHom
    -- Kernel of `proj` is surjective image of `ResidueField R` via `a ↦ a * π ^ m`.
    have hker_fin : Finite proj.ker := by
      let f : R →+ proj.ker :=
        { toFun := fun a => ⟨Ideal.Quotient.mk I₁ (a * π ^ m), by
            change Ideal.Quotient.mk I₀ (a * π ^ m) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
          map_zero' := Subtype.ext (by simp)
          map_add' := fun a b => Subtype.ext (by simp [add_mul]) }
      have hf_ker : IsLocalRing.maximalIdeal R ≤ RingHom.ker ((Ideal.Quotient.mk I₁).comp
          (RingHom.id R)) ∨ True := Or.inr trivial
      have hdesc : ∀ a ∈ IsLocalRing.maximalIdeal R, f a = 0 := by
        intro a ha
        apply Subtype.ext
        change Ideal.Quotient.mk I₁ (a * π ^ m) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
        rcases ha with ⟨b, rfl⟩
        exact ⟨b, by rw [pow_succ]; ring⟩
      let g : IsLocalRing.ResidueField R → proj.ker :=
        Quotient.lift f fun a b hab => by
          have hsub : a - b ∈ IsLocalRing.maximalIdeal R :=
            (Submodule.quotientRel_def (IsLocalRing.maximalIdeal R)).mp hab
          have h0 := hdesc (a - b) hsub
          rw [map_sub, sub_eq_zero] at h0
          exact h0
      have hg_surj : Function.Surjective g := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk I₀ x = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
        rcases hq with ⟨a, rfl⟩
        refine ⟨IsLocalRing.residue R a, ?_⟩
        apply Subtype.ext
        change Ideal.Quotient.mk I₁ (a * π ^ m) = Ideal.Quotient.mk I₁ (π ^ m * a)
        rw [mul_comm]
      exact Finite.of_surjective g hg_surj
    -- Exact sequence `0 → proj.ker → R ⧸ I₁ → R ⧸ I₀` with finite kernel and target implies finite domain.
    have : Finite (R ⧸ I₀) := ih
    let sec : Set.range proj → (R ⧸ I₁) := fun y => y.property.choose
    have hsec : ∀ y : Set.range proj, proj (sec y) = y.val := fun y => y.property.choose_spec
    let enc : (R ⧸ I₁) → Set.range proj × proj.ker := fun x =>
      let y : Set.range proj := ⟨proj x, ⟨x, rfl⟩⟩
      (y, ⟨x - sec y, by change proj (x - sec y) = 0; rw [map_sub, hsec]; exact sub_self _⟩)
    have henc_inj : Function.Injective enc := by
      intro x₁ x₂ heq
      have h1 : proj x₁ = proj x₂ := congrArg (fun p => p.1.val) heq
      have h2 : x₁ - sec ⟨proj x₁, ⟨x₁, rfl⟩⟩ = x₂ - sec ⟨proj x₂, ⟨x₂, rfl⟩⟩ :=
        congrArg (fun p => p.2.val) heq
      have hsec_eq : sec ⟨proj x₁, ⟨x₁, rfl⟩⟩ = sec ⟨proj x₂, ⟨x₂, rfl⟩⟩ := by
        congr 1; exact Subtype.ext h1
      rw [hsec_eq] at h2
      exact sub_left_inj.mp h2
    exact Finite.of_injective enc henc_inj

/-- At a place `v : Place F` with prolongation `W v` and uniformizer `t v`, there is a positive
integer `M_v > 0` such that every unit `u ∈ v.val` satisfies `Valued.v (incl (W v) (u^M_v - 1)) < Valued.v (t v)^r`. -/
theorem dvr_unit_congruence_exponent (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : LB4.Place F) (T : ValuationSubring (AlgebraicClosure F)) (hT : LB4.Above v T)
    (t : LB4.K T) (ht : LB4.Uniform T t) (r : ℕ) :
    ∃ M_v : ℕ, 0 < M_v ∧ ∀ x : Fˣ, x.val ∈ v.val → x.inv ∈ v.val →
      Valued.v (LB4.incl T (x.val ^ M_v - 1)) < Valued.v t ^ r := by
  have : IsDiscreteValuationRing v.val := v.property
  have : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have : Finite (v.val ⧸ Ideal.span ({π ^ (r + 1)} : Set v.val)) :=
    dvr_quot_pow_finite π hπ (r + 1)
  let Rq := v.val ⧸ Ideal.span ({π ^ (r + 1)} : Set v.val)
  let M_v : ℕ := Nat.card Rqˣ
  have hM_pos : 0 < M_v := Nat.card_pos
  have hπ_ne : π.val ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hπ_lt : Valued.v (LB4.incl T π.val) < 1 :=
    (LB4.lt_incl hT π.val).mpr ((v.val.valuation_lt_one_iff π).mp hπ.not_isUnit)
  have hπ_le_t : Valued.v (LB4.incl T π.val) ≤ Valued.v t := by
    have hmem : LB4.incl T π.val ∈ LB4.base T := subset_closure (Set.mem_range_self π.val)
    obtain ⟨b, _, hb, heq⟩ := (ht.2.2 _ hmem).mp hπ_lt
    rw [heq, map_mul]
    exact mul_le_of_le_one_right zero_le hb
  refine ⟨M_v, hM_pos, fun x hx1 hx2 => ?_⟩
  let u : (v.val)ˣ := ⟨⟨x.val, hx1⟩, ⟨x.inv, hx2⟩, Subtype.ext x.val_inv, Subtype.ext x.inv_val⟩
  let uq : Rqˣ := Units.map (Ideal.Quotient.mk (Ideal.span ({π ^ (r + 1)} : Set v.val))).toMonoidHom u
  have hpow1 : uq ^ M_v = 1 := pow_card_eq_one'
  have hsub0 : Ideal.Quotient.mk (Ideal.span ({π ^ (r + 1)} : Set v.val)) (u.val ^ M_v - 1) = 0 := by
    rw [map_sub, map_pow, map_one, sub_eq_zero]
    exact congrArg Units.val hpow1
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub0
  rcases hsub0 with ⟨b, hb⟩
  have hval_eq : x.val ^ M_v - 1 = π.val ^ (r + 1) * b.val := by
    have := congrArg Subtype.val hb
    simpa [u] using this
  rw [hval_eq, map_mul, map_mul, map_pow, map_pow]
  have hb_le : Valued.v (LB4.incl T b.val) ≤ 1 := (LB4.le_incl hT b.val).mpr b.property
  have hpos_t : 0 < Valued.v t := LB4.uniform_pos ht
  calc Valued.v (LB4.incl T π.val) ^ (r + 1) * Valued.v (LB4.incl T b.val)
      ≤ Valued.v (LB4.incl T π.val) ^ (r + 1) := mul_le_of_le_one_right zero_le hb_le
    _ ≤ Valued.v t ^ (r + 1) := pow_le_pow_left' hπ_le_t (r + 1)
    _ = Valued.v t ^ r * Valued.v t := pow_succ _ _
    _ < Valued.v t ^ r * 1 := mul_lt_mul_of_pos_left ht.small (pow_pos hpos_t r)
    _ = Valued.v t ^ r := mul_one _

end PicardAndRay

/-! ### Part 2: Every unramified continuous Weil character on a global function field
has a positive power equal to a pure degree character -/

section WeilCharDegree

set_option maxHeartbeats 800000 in
/-- For any global function field `L` over `ZMod p` and any `χ : Aut L → kˣ` which is a
homomorphism on `Weil p L`, continuous on `Geometric p L`, and unramified on `U` (`Uᶜ.Finite`),
there exist `N > 0` and `z₀ : kˣ` such that `χ g ^ N = z₀ ^ degW_L g` for all `g ∈ Weil p L`. -/
theorem weil_char_pow_eq_deg
    (p l : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime]
    (L k : Type) [Field L] [Algebra (RatFunc (ZMod p)) L] [FunctionField (ZMod p) L]
    [NormedField k] [NormedAlgebra (Padic l) k] [IsAlgClosed k]
    (hpl : p ≠ l)
    (W : LB4.Prolong L) (hW : ∀ v, LB4.Above v (W v))
    (U : Set (LB4.Place L)) (hU_fin : Uᶜ.Finite)
    (χ : LB4.Aut L → kˣ)
    (hχ_mul : ∀ g ∈ LB4.Weil p L, ∀ h ∈ LB4.Weil p L, χ (g * h) = χ g * χ h)
    (hχ_cont : ContinuousOn (fun g => (χ g).val) (LB4.Geometric p L))
    (hχ_unram : ∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup L, χ s.val = 1)
    (b_deg : ℕ) (degW : LB4.Aut L → ℤ)
    (hb_pos : 0 < b_deg)
    (hdeg_mul : ∀ g ∈ LB4.Weil p L, ∀ a ∈ LB4.Weil p L, degW (g * a) = degW g + degW a)
    (hdeg_geom : ∀ g ∈ LB4.Geometric p L, degW g = 0)
    (hdeg_frob : ∀ (v : LB4.Place L) (a : LB4.D (W v)), LB4.Frob v (W v) a →
      a.val ∈ LB4.Weil p L ∧ 0 < degW a.val ∧
        LB4.size v = (p ^ b_deg) ^ (degW a.val).toNat) :
    ∃ (N : ℕ) (z₀ : kˣ), 0 < N ∧ ∀ g ∈ LB4.Weil p L, χ g ^ N = z₀ ^ degW g := by
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) L).injective p
  letI : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra (Padic l)
  -- Setup `n = 1`, `L_split = ⊥`, `a = 1`, `c g μ := χ g ^ (μ 1)`.
  let a : LB4.Action L 1 := 1
  let c : LB4.Aut L → LB4.Y 1 → kˣ := fun g μ => χ g ^ (μ (fun _ => 1))
  have hc_add : ∀ g ∈ LB4.Weil p L, ∀ μ ν : LB4.Y 1, c g (μ + ν) = c g μ * c g ν := by
    intro g _ μ ν; simp [c, zpow_add]
  have hc_cc : ∀ g ∈ LB4.Weil p L, ∀ h ∈ LB4.Weil p L, ∀ μ : LB4.Y 1,
      c (g * h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom) := by
    intro g hg h hh μ
    have hcomp : μ.comp (a g).toLinearMap.toAddMonoidHom = μ := by
      ext m; simp [a]
    rw [hcomp]; simp only [c, hχ_mul g hg h hh, mul_zpow]
  have h1 : χ 1 = 1 := by
    have ho : (1 : LB4.Aut L) ∈ LB4.Weil p L := LB4.geometric_in_weil (LB4.geom_one L p)
    have h := hχ_mul 1 ho 1 ho
    rw [one_mul] at h
    exact mul_left_cancel (show χ 1 * χ 1 = χ 1 * 1 by rw [← h, mul_one])
  have hc_cont : ∀ μ : LB4.Y 1, ContinuousOn (fun g => (c g μ).val) (LB4.Geometric p L) := by
    intro μ
    have heq : (fun g => (c g μ).val) = fun g => ((χ g).val) ^ (μ (fun _ => 1)) := by
      funext g; simp [c, Units.val_zpow_eq_zpow_val]
    rw [heq]
    exact hχ_cont.zpow₀ _ (fun g _ => Or.inl (χ g).ne_zero)
  choose γ hγ hγ_w using fun v => (LB4.frob_at (p := p) v (W v) (hW v)).1
  choose t ht using fun v => LB4.exists_uniform (v := v) (T := W v) (hW v)
  let α : LB4.Place L → LB4.Y 1 → kˣ := fun v => c (γ v).val
  have hα : ∀ v μ ν, α v (μ + ν) = α v μ * α v ν := fun v => hc_add _ (hγ_w v)
  -- Step 1: Invoke `LB4.DiscreteReciprocity` (from `LB4.global_sum`) + `LB4.exact_of_approx`!
  have hdisc : LB4.DiscreteReciprocity :=
    LB4.discrete_of_finite (LB4.finite_of_cyclic (LB4.cyclic_of_ray (LB4.ray_of_sum LB4.global_sum)))
  have happrox : LB4.Approximate (⊥ : IntermediateField L (AlgebraicClosure L)) a W U t ht α := by
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε one_pos
    have hδ' : δ ≤ 1 := min_le_right _ _
    let S_cong := LB4.congruence k hδ hδ'
    let π_q : kˣ →* kˣ ⧸ S_cong := QuotientGroup.mk' S_cong
    have hπ (z : kˣ) : π_q z = 1 ↔ z ∈ S_cong := QuotientGroup.eq_one_iff _
    obtain ⟨J, hJ, hn, hker⟩ := LB4.geometric_kernel (p := p) c hδ hδ' hc_cont
      (fun μ => by simp [c, h1]) hc_add
    obtain ⟨r, hr⟩ := hdisc p 1 L (⊥ : IntermediateField L (AlgebraicClosure L)) a W U γ t ht
      (kˣ ⧸ S_cong) (fun g μ => π_q (c g μ))
      (fun _ _ => rfl) hW hγ
      (fun g hg μ ν => by rw [hc_add g hg, map_mul])
      (fun g hg h hh μ => by rw [hc_cc g hg h hh, map_mul])
      hU_fin
      (fun v hv s hs => ⟨rfl, fun μ => by simp [c, hχ_unram v hv s hs]⟩)
      ⟨J, hJ, hn, fun g hg hj μ => (hπ _).mpr (hker g hg hj μ)⟩
    refine ⟨r, fun x hx d hd => ?_⟩
    have he : π_q (∏ᶠ v, α v (d v)) = 1 := by
      have hsupp := LB4.support_product α hα d hd.1
      have hsupp_q : Function.HasFiniteMulSupport (fun v => π_q (α v (d v))) :=
        hsupp.subset fun v hv h1 => hv (by dsimp only at h1 ⊢; rw [h1, map_one])
      rw [finprod_eq_prod _ hsupp, map_prod]
      have hsub : hsupp_q.toFinset ⊆ hsupp.toFinset := fun v hv =>
        hsupp.mem_toFinset.mpr fun h1 =>
          (hsupp_q.mem_toFinset.mp hv) (by dsimp only at h1 ⊢; rw [h1, map_one])
      have hprod_eq : ∏ v ∈ hsupp.toFinset, π_q (α v (d v)) = ∏ᶠ v, π_q (α v (d v)) := by
        rw [finprod_eq_prod _ hsupp_q]
        symm
        refine Finset.prod_subset hsub fun v _ hv => ?_
        by_contra hne
        exact hv (hsupp_q.mem_toFinset.mpr hne)
      rw [hprod_eq]
      exact hr x hx d hd
    exact ((hπ _).mp he).trans_le (min_le_left _ _)
  obtain ⟨r, hr_prin⟩ := LB4.exact_of_approx (⊥ : IntermediateField L (AlgebraicClosure L))
    a W U t ht α p hα l hpl happrox
  -- Step 2: Obtain global function field structure on `L`, `Pic^0` exponent `H_pic`, and bad-place exponent `M_bad`.
  obtain ⟨k₀, _, _, _, hglob⟩ := V4WTDU.exists_isGlobalFunctionField_const p L
  have hfin_k₀ : Finite k₀ := hglob.1
  have hchar_k₀ : CharP k₀ p := ⟨fun n => by
    have h := CharP.cast_eq_zero_iff L p n
    rw [← map_natCast (algebraMap k₀ L), map_eq_zero_iff _ (algebraMap k₀ L).injective] at h
    exact h⟩
  letI : Algebra (ZMod p) k₀ := @ZMod.algebra k₀ _ p hchar_k₀
  have hfd_k₀ : FiniteDimensional (ZMod p) k₀ := Module.Finite.of_finite
  let d_k₀ : ℕ := Module.finrank (ZMod p) k₀
  have hd_k₀_pos : 0 < d_k₀ := Module.finrank_pos
  have hk₀_card : Nat.card k₀ = p ^ d_k₀ := (FiniteField.pow_finrank_eq_natCard p k₀).symm
  obtain ⟨H_pic, hH_pos, hPic⟩ := picard_zero_exponent hglob
  choose M_v hM_v_pos hM_v using fun v : LB4.Place L =>
    dvr_unit_congruence_exponent p L v (W v) (hW v) (t v) (ht v) r
  let M_bad : ℕ := ∏ v ∈ hU_fin.toFinset, M_v v
  have hM_bad_pos : 0 < M_bad := Finset.prod_pos fun v _ => hM_v_pos v
  -- Step 3: For any principal `x ∈ Lˣ` that is a unit at all `v ∉ U`, `(∏_{v ∈ U} χ(γ v)^(ord_v x))^M_bad = 1`.
  let jP : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L ≃ LB4.Place L := LB4.placeMap hglob
  have hprin_kill : ∀ x : Lˣ,
      (∀ v ∉ U, x.val ∈ v.val ∧ x.inv ∈ v.val) →
      (∏ᶠ v : LB4.Place L, χ (γ v).val ^
        (LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm v))) ^ M_bad = 1 := by
    intro x hx_unit
    let y : Lˣ := x ^ M_bad
    let D_y := LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob (LB4Liuxiv.diagonalUnitsEmbedding hglob y)
    -- Build the rational idele `ay` for `y` and `dy : Place L → Y 1`.
    let ay_raw : LB4.X W 1 := fun v m =>
      Units.mk0 (LB4.incl (W v) y.val ^ m 0) (zpow_ne_zero _ ((map_ne_zero (LB4.incl (W v))).mpr y.ne_zero))
    have hay_mem : ay_raw ∈ LB4.Adeles (⊥ : IntermediateField L (AlgebraicClosure L)) a W := by
      refine ⟨fun v => ⟨fun m m' => Units.ext (by simp [ay_raw, zpow_add₀ ((map_ne_zero _).mpr y.ne_zero)]),
        fun s m => subset_closure ⟨⟨algebraMap L (AlgebraicClosure L) (y.val ^ m 0),
          IntermediateField.algebraMap_mem _ _⟩, ?_⟩⟩, ?_⟩
      · have hcomm : s.val (algebraMap L (AlgebraicClosure L) (y.val ^ m 0)) =
            algebraMap L (AlgebraicClosure L) (y.val ^ m 0) := s.val.commutes _
        ext
        · simp [LB4.leftMap, ay_raw, LB4.incl, map_zpow₀]
        · simp [LB4.rightMap, ay_raw, a, LB4.incl, hcomm, map_zpow₀]
      · refine (D_y.support.map jP.toEmbedding).finite_toSet.subset ?_
        intro v hv
        by_contra hnot
        apply hv
        intro m
        have h0 : D_y (jP.symm v) = 0 := by
          apply Finsupp.notMem_support_iff.mp
          intro hmem
          exact hnot (Finset.mem_map.mpr ⟨jP.symm v, hmem, jP.apply_symm_apply v⟩)
        have hnv := LB4.norm_at_place hglob (jP.symm v) (W v)
          (by rw [show LB4.placeMap hglob (jP.symm v) = v from jP.apply_symm_apply v]; exact hW v) (ht v) y
        rw [show LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          (LB4Liuxiv.diagonalUnitsEmbedding hglob y) (jP.symm v) = 0 from h0, zpow_zero] at hnv
        simp [ay_raw, hnv]
    have hay_rat : LB4.Rational (⊥ : IntermediateField L (AlgebraicClosure L)) a W ay_raw := by
      refine ⟨fun m => Units.mk0 ⟨algebraMap L (AlgebraicClosure L) (y.val ^ m 0),
          IntermediateField.algebraMap_mem _ _⟩ (fun h0 => zpow_ne_zero _ y.ne_zero
            ((algebraMap L (AlgebraicClosure L)).injective
              ((congrArg Subtype.val h0).trans (map_zero _).symm))),
        fun m m' => Units.ext (Subtype.ext (by simp [zpow_add₀ y.ne_zero])),
        fun g m => by simp [a, g.commutes],
        fun v m => by simp [ay_raw, LB4.incl, map_zpow₀]⟩
    let dy : LB4.Place L → LB4.Y 1 := fun v =>
      { toFun := fun m => D_y (jP.symm v) * m 0
        map_zero' := by simp
        map_add' := fun m₁ m₂ => by simp [mul_add] }
    have hdy_fit : LB4.AtLevel a W U t ht r ay_raw dy := by
      refine ⟨?_, fun v s m => by simp [a], fun v _ m => ?_, fun v hv => ⟨?_, fun m => ?_⟩⟩
      · refine (D_y.support.map jP.toEmbedding).finite_toSet.subset ?_
        intro v hv
        by_contra hnot
        apply hv
        ext m
        have h0 : D_y (jP.symm v) = 0 := Finsupp.notMem_support_iff.mp fun hm =>
          hnot (Finset.mem_map.mpr ⟨jP.symm v, hm, jP.apply_symm_apply v⟩)
        simp [dy, h0]
      · have hnv := LB4.norm_at_place hglob (jP.symm v) (W v)
          (by rw [show LB4.placeMap hglob (jP.symm v) = v from jP.apply_symm_apply v]; exact hW v) (ht v) y
        change Valued.v (LB4.incl (W v) y.val ^ m 0) = Valued.v (t v) ^ (D_y (jP.symm v) * m 0)
        rw [map_zpow₀, hnv, ← zpow_mul]
      · ext m
        have hxu := hx_unit v hv
        have hy1 : y.val ∈ v.val := v.val.pow_mem hxu.1 M_bad
        have hy2 : y.inv ∈ v.val := v.val.pow_mem hxu.2 M_bad
        have hval1 : v.val.valuation y.val = 1 := by
          have hle1 := (v.val.valuation_le_one_iff _).mpr hy1
          have hle2 := (v.val.valuation_le_one_iff _).mpr hy2
          rw [Units.inv_eq_val_inv, Units.val_inv_eq_inv_val, map_inv₀,
            inv_le_one₀ (by simp [pos_iff_ne_zero, y.ne_zero])] at hle2
          exact le_antisymm hle1 hle2
        have h0 : D_y (jP.symm v) = 0 := by
          have hnv := LB4.norm_at_place hglob (jP.symm v) (W v)
            (by rw [show LB4.placeMap hglob (jP.symm v) = v from jP.apply_symm_apply v]; exact hW v) (ht v) y
          have hinc1 : Valued.v (LB4.incl (W v) y.val) = 1 := by
            have h1 := (LB4.val_equiv_eq (hW v) y.val 1 y.ne_zero one_ne_zero).mpr (by simpa using hval1)
            simpa using h1
          rw [hinc1] at hnv
          exact (LB4.uniform_inj (ht v) (hnv.symm.trans (zpow_zero _).symm))
        simp [dy, h0]
      · -- Show `Valued.v (incl (W v) y.val ^ m 0 - 1) < Valued.v (t v) ^ r`.
        have hdvd : M_v v ∣ M_bad := Finset.dvd_prod_of_mem M_v (hU_fin.mem_toFinset.mpr hv)
        obtain ⟨k_mul, hk_mul⟩ := hdvd
        have hxu := hx_unit v hv
        have hy_ray : LB4.incl (W v) y.val ∈ (LB4.ray (ht v) r).carrier := by
          have hpow : y.val = (x.val ^ M_v v) ^ k_mul := by
            simp only [y, Units.val_pow_eq_pow_val, hk_mul, pow_mul]
          have hbase : LB4.incl (W v) (x.val ^ M_v v) ∈ (LB4.ray (ht v) r).carrier := by
            change Valued.v (LB4.incl (W v) (x.val ^ M_v v) - 1) < Valued.v (t v) ^ r
            rw [← map_one (LB4.incl (W v)), ← map_sub]
            exact hM_v v x hxu.1 hxu.2
          rw [hpow, map_pow]
          have hsub : ∀ q : ℕ, LB4.incl (W v) (x.val ^ M_v v) ^ q ∈ (LB4.ray (ht v) r).carrier := by
            intro q; induction q with
            | zero => rw [pow_zero]; exact (LB4.ray (ht v) r).one
            | succ q ih => rw [pow_succ]; exact (LB4.ray (ht v) r).mul ih hbase
          exact hsub k_mul
        change (ay_raw v m).val ∈ (LB4.ray (ht v) r).carrier
        change LB4.incl (W v) y.val ^ m 0 ∈ (LB4.ray (ht v) r).carrier
        have hinv : (LB4.incl (W v) y.val)⁻¹ ∈ (LB4.ray (ht v) r).carrier :=
          (LB4.ray (ht v) r).inv hy_ray
        have hzpow : ∀ z : ℤ, LB4.incl (W v) y.val ^ z ∈ (LB4.ray (ht v) r).carrier := by
          intro z
          rcases Int.natAbs_eq z with hz | hz
          · rw [hz, zpow_natCast]
            induction z.natAbs with
            | zero => rw [pow_zero]; exact (LB4.ray (ht v) r).one
            | succ q ih => rw [pow_succ]; exact (LB4.ray (ht v) r).mul ih hy_ray
          · rw [hz, zpow_neg, zpow_natCast, ← inv_pow]
            induction z.natAbs with
            | zero => rw [pow_zero]; exact (LB4.ray (ht v) r).one
            | succ q ih => rw [pow_succ]; exact (LB4.ray (ht v) r).mul ih hinv
        exact hzpow (m 0)
    have hprod1 := hr_prin ⟨ay_raw, hay_mem⟩ hay_rat dy hdy_fit
    -- Rewrite `∏ᶠ v, α v (dy v)` as `(∏ᶠ v, χ (γ v) ^ (divisor x v)) ^ M_bad`.
    have hdiv_pow : ∀ w, D_y w = (M_bad : ℤ) *
        LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob (LB4Liuxiv.diagonalUnitsEmbedding hglob x) w := by
      intro w
      have hpow_emb : LB4Liuxiv.diagonalUnitsEmbedding hglob y =
          (LB4Liuxiv.diagonalUnitsEmbedding hglob x) ^ M_bad := map_pow _ x M_bad
      have hpow_div : ∀ q : ℕ, LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          ((LB4Liuxiv.diagonalUnitsEmbedding hglob x) ^ q) =
          q • LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob (LB4Liuxiv.diagonalUnitsEmbedding hglob x) := by
        intro q; induction q with
        | zero => simp [LB4Liuxiv.FunctionFieldIdeleDivisor.divisor_one]
        | succ q ih => rw [pow_succ, LB4Liuxiv.FunctionFieldIdeleDivisor.divisor_mul, ih, succ_nsmul]
      change LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob (LB4Liuxiv.diagonalUnitsEmbedding hglob y) w = _
      rw [hpow_emb, hpow_div M_bad]
      simp [nsmul_eq_mul]
    have hsupp_x : (Function.mulSupport fun v : LB4.Place L =>
        χ (γ v).val ^ (LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm v))).Finite := by
      refine ((LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
        (LB4Liuxiv.diagonalUnitsEmbedding hglob x)).support.map jP.toEmbedding).finite_toSet.subset ?_
      intro v hv
      by_contra hnot
      apply hv
      have h0 : LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm v) = 0 :=
        Finsupp.notMem_support_iff.mp fun hm =>
          hnot (Finset.mem_map.mpr ⟨jP.symm v, hm, jP.apply_symm_apply v⟩)
      simp [h0]
    rw [finprod_pow hsupp_x]
    refine Eq.trans (finprod_congr fun v => ?_) hprod1
    change (χ (γ v).val ^ _) ^ M_bad = χ (γ v).val ^ (D_y (jP.symm v) * 1)
    rw [mul_one, hdiv_pow, ← zpow_natCast, ← zpow_mul, mul_comm]
  -- Step 4: Pick a good place `v₀ ∈ U` and deduce `χ(γ v)^N = z₀^(degW (γ v))` for all `v ∈ U`.
  have hU_nonempty : U.Nonempty := by
    obtain ⟨_, hcheb, _⟩ := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) L
    obtain ⟨v₀, hv₀, _⟩ := hcheb L (1 : L ≃ₐ[L] L) hU_fin.toFinset 0
    refine ⟨v₀, ?_⟩
    by_contra hnot
    exact hv₀ (hU_fin.mem_toFinset.mpr hnot)
  obtain ⟨v₀, hv₀⟩ := hU_nonempty
  let d₀_nat : ℕ := (jP.symm v₀).degree
  have hd₀_pos : 0 < d₀_nat := LB4Liuxiv.degree_pos (jP.symm v₀) hglob
  have hrel_deg : ∀ v : LB4.Place L,
      d_k₀ * (jP.symm v).degree = b_deg * (degW (γ v).val).toNat := by
    intro v
    have hcard_res : LB4.size v = p ^ (d_k₀ * (jP.symm v).degree) := by
      haveI := LB4Liuxiv.finiteDimensional_residueField (jP.symm v) hglob
      change Nat.card (IsLocalRing.ResidueField v.val) = _
      have heqv : v.val = (jP.symm v).valSubring := by
        have := jP.apply_symm_apply v; exact congrArg Subtype.val this.symm
      rw [heqv, Module.natCard_eq_pow_finrank (K := k₀), hk₀_card, ← pow_mul]
      rfl
    have hfrob_sz := (hdeg_frob v (γ v) (hγ v)).2.2
    rw [hcard_res, ← pow_mul] at hfrob_sz
    exact Nat.pow_right_injective hp.out.one_lt hfrob_sz
  let N_base : ℕ := d₀_nat * H_pic * M_bad * d_k₀
  have hN_pos : 0 < N_base :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd₀_pos hH_pos) hM_bad_pos) hd_k₀_pos
  let z₁ : kˣ := χ (γ v₀).val ^ (H_pic * M_bad * b_deg)
  have hgood_eq : ∀ v ∈ U, χ (γ v).val ^ N_base = z₁ ^ degW (γ v).val := by
    intro v hv
    let d_v_nat : ℕ := (jP.symm v).degree
    let D_v : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L →₀ ℤ :=
      (d₀_nat : ℤ) • Finsupp.single (jP.symm v) 1 - (d_v_nat : ℤ) • Finsupp.single (jP.symm v₀) 1
    have hD_deg : LB4Liuxiv.FunctionFieldIdeleDegree.weighted D_v = 0 := by
      dsimp only [D_v, d_v_nat, d₀_nat]
      rw [map_sub, map_zsmul, map_zsmul, LB4Liuxiv.FunctionFieldIdeleDegree.weighted_single,
        LB4Liuxiv.FunctionFieldIdeleDegree.weighted_single]
      simp only [zsmul_eq_mul, mul_one]
      push_cast
      ring
    obtain ⟨x, hx⟩ := hPic D_v hD_deg
    have hx_unit : ∀ w ∉ U, x.val ∈ w.val ∧ x.inv ∈ w.val := by
      intro w hw
      have h0 : LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm w) = 0 := by
        rw [← hx]
        have hne1 : jP.symm w ≠ jP.symm v := fun h => hw ((jP.symm.injective h) ▸ hv)
        have hne2 : jP.symm w ≠ jP.symm v₀ := fun h => hw ((jP.symm.injective h) ▸ hv₀)
        simp [D_v, Finsupp.single_apply, hne1.symm, hne2.symm]
      have hnv := LB4.norm_at_place hglob (jP.symm w) (W w)
        (by rw [show LB4.placeMap hglob (jP.symm w) = w from jP.apply_symm_apply w]; exact hW w) (ht w) x
      rw [h0, zpow_zero] at hnv
      have hinc1 : Valued.v (LB4.incl (W w) x.val) = 1 := hnv
      have hw1 : x.val ∈ w.val := (LB4.le_incl (hW w) x.val).mp hinc1.le
      have hinv1 : Valued.v (LB4.incl (W w) x.inv) = 1 := by
        rw [Units.inv_eq_val_inv, Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, hinc1, inv_one]
      have hw2 : x.inv ∈ w.val := (LB4.le_incl (hW w) x.inv).mp hinv1.le
      exact ⟨hw1, hw2⟩
    have hkill := hprin_kill x hx_unit
    have hprod_eval : (∏ᶠ w : LB4.Place L, χ (γ w).val ^
        (LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
          (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm w))) =
        χ (γ v).val ^ ((H_pic : ℤ) * d₀_nat) * χ (γ v₀).val ^ (-((H_pic : ℤ) * d_v_nat)) := by
      have hfun : ∀ w : LB4.Place L,
          LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
            (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm w) =
          (H_pic : ℤ) * ((if w = v then (d₀_nat : ℤ) else 0) -
            (if w = v₀ then (d_v_nat : ℤ) else 0)) := by
        intro w
        rw [← hx]
        simp only [D_v, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
          nsmul_eq_mul, zsmul_eq_mul, jP.symm.injective.eq_iff]
        by_cases h1 : v = w <;> by_cases h2 : v₀ = w <;> simp [h1, h2, eq_comm]
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        rw [finprod_eq_single _ v (fun w hw => by simp [hfun w, hw])]
        rw [hfun v]
        dsimp only [d_v_nat, d₀_nat]
        simp only [↓reduceIte, sub_self, mul_zero, ← zpow_add, add_neg_cancel, zpow_zero]
      · have hsupp : Function.mulSupport (fun w : LB4.Place L =>
            χ (γ w).val ^ (LB4Liuxiv.FunctionFieldIdeleDivisor.divisor hglob
              (LB4Liuxiv.diagonalUnitsEmbedding hglob x) (jP.symm w))) ⊆ ({v, v₀} : Finset (LB4.Place L)) := by
          intro w hw
          by_contra hnot
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at hnot
          apply hw
          simp [hfun w, hnot.1, hnot.2]
        rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_pair hvv₀]
        simp [hfun v, hfun v₀, hvv₀, Ne.symm hvv₀]
    rw [hprod_eval, mul_pow, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul] at hkill
    have heq_base : χ (γ v).val ^ (d₀_nat * H_pic * M_bad) =
        χ (γ v₀).val ^ (d_v_nat * H_pic * M_bad) := by
      have h1 : χ (γ v).val ^ ((d₀_nat * H_pic * M_bad : ℕ) : ℤ) *
          (χ (γ v₀).val ^ ((d_v_nat * H_pic * M_bad : ℕ) : ℤ))⁻¹ = 1 := by
        convert hkill using 1
        congr 1
        · congr 1; push_cast; ring
        · rw [← zpow_neg]; congr 1; push_cast; ring
      have h2 := mul_inv_eq_one.mp h1
      simpa only [zpow_natCast] using h2
    have hdeg_pos := (hdeg_frob v (γ v) (hγ v)).2.1
    have hdeg_eq : ((degW (γ v).val).toNat : ℤ) = degW (γ v).val := Int.toNat_of_nonneg hdeg_pos.le
    calc χ (γ v).val ^ N_base
        = (χ (γ v).val ^ (d₀_nat * H_pic * M_bad)) ^ d_k₀ := by rw [← pow_mul]
      _ = (χ (γ v₀).val ^ (d_v_nat * H_pic * M_bad)) ^ d_k₀ := by rw [heq_base]
      _ = (χ (γ v₀).val ^ (H_pic * M_bad)) ^ (d_k₀ * d_v_nat) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ = (χ (γ v₀).val ^ (H_pic * M_bad)) ^ (b_deg * (degW (γ v).val).toNat) := by rw [hrel_deg v]
      _ = z₁ ^ (degW (γ v).val).toNat := by
          simp only [z₁, ← pow_mul]; congr 1; ring
      _ = z₁ ^ degW (γ v).val := by rw [← zpow_natCast, hdeg_eq]
  -- Step 5: Define `d g := χ g ^ N_base * z₁ ^ (-degW g)` and kill it on all of `Weil p L` via Chebotarev!
  let d : LB4.Aut L → kˣ := fun g => χ g ^ N_base * z₁ ^ (-degW g)
  have hd_mul : ∀ g ∈ LB4.Weil p L, ∀ h ∈ LB4.Weil p L, d (g * h) = d g * d h := by
    intro g hg h hh
    simp only [d, hχ_mul g hg h hh, mul_pow, hdeg_mul g hg h hh, neg_add, zpow_add]
    rw [mul_assoc, ← mul_assoc (χ h ^ N_base), mul_comm (χ h ^ N_base), mul_assoc, ← mul_assoc]
  have hd_one : d 1 = 1 := by
    simp only [d, h1, one_pow, hdeg_geom 1 (LB4.geom_one L p), neg_zero, zpow_zero, mul_one]
  have hd_cont : ContinuousOn (fun g => (d g).val) (LB4.Geometric p L) := by
    have heq : Set.EqOn (fun g => (d g).val) (fun g => (χ g).val ^ N_base) (LB4.Geometric p L) := by
      intro g hg
      simp only [d, hdeg_geom g hg, neg_zero, zpow_zero, mul_one, Units.val_pow_eq_pow_val]
    exact (hχ_cont.pow N_base).congr heq
  have hd_frob : ∀ v ∈ U, d (γ v).val = 1 := by
    intro v hv
    simp only [d, hgood_eq v hv, zpow_neg, mul_inv_cancel]
  refine ⟨N_base, z₁, hN_pos, fun g hg => ?_⟩
  suffices hd_eq1 : d g = 1 by
    have h1 := hd_eq1
    simp only [d, zpow_neg] at h1
    exact mul_inv_eq_one.mp h1
  apply Units.ext
  rw [Units.val_one]
  by_contra hne
  have hpos_norm : 0 < ‖(d g).val - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε : ℝ := min (‖(d g).val - 1‖ / 2) 1
  have hε : 0 < ε := lt_min (half_pos hpos_norm) one_pos
  have hε' : ε ≤ 1 := min_le_right _ _
  have hε_lt : ε < ‖(d g).val - 1‖ := (min_le_left _ _).trans_lt (half_lt_self hpos_norm)
  let S_cong := LB4.congruence k hε hε'
  let π_q : kˣ →* kˣ ⧸ S_cong := QuotientGroup.mk' S_cong
  have hπ (z : kˣ) : π_q z = 1 ↔ z ∈ S_cong := QuotientGroup.eq_one_iff _
  let cd : LB4.Aut L → LB4.Y 1 → kˣ := fun h μ => d h ^ (μ (fun _ => 1))
  have hcd_add : ∀ h ∈ LB4.Weil p L, ∀ μ ν, cd h (μ + ν) = cd h μ * cd h ν := by
    intro h _ μ ν; simp [cd, zpow_add]
  have hcd_cc : ∀ h₁ ∈ LB4.Weil p L, ∀ h₂ ∈ LB4.Weil p L, ∀ μ,
      cd (h₁ * h₂) μ = cd h₁ μ * cd h₂ (LB4.twist a h₁ μ) := by
    intro h₁ hh₁ h₂ hh₂ μ
    have htw : LB4.twist a h₁ μ = μ := by ext m; simp [LB4.twist, a]
    rw [htw]; simp [cd, hd_mul h₁ hh₁ h₂ hh₂, mul_zpow]
  have hcd_cont : ∀ μ, ContinuousOn (fun h => (cd h μ).val) (LB4.Geometric p L) := by
    intro μ
    have heq : (fun h => (cd h μ).val) = fun h => (d h).val ^ (μ (fun _ => 1)) := by
      funext h; simp [cd, Units.val_zpow_eq_zpow_val]
    rw [heq]
    exact hd_cont.zpow₀ _ (fun h _ => Or.inl (d h).ne_zero)
  obtain ⟨J, hJ, hJN, hJker⟩ := LB4.geometric_kernel (p := p) cd hε hε' hcd_cont
    (fun μ => by simp [cd, hd_one]) hcd_add
  let qcd : LB4.Aut L → LB4.Y 1 → (kˣ ⧸ S_cong) := fun h μ => π_q (cd h μ)
  obtain ⟨H_im, hH_fg, hH_mem⟩ := LB4.finitely_generated_image a qcd
    (fun h hh μ ν => by simp [qcd, hcd_add h hh])
    (fun h₁ hh₁ h₂ hh₂ μ => by simp [qcd, hcd_cc h₁ hh₁ h₂ hh₂])
    J (fun h hh hj μ => (hπ _).mpr (hJker h hh hj μ))
  let μ₀ : LB4.Y 1 := LB4.dualCoord 1 0
  have hμ₀_one : μ₀ (fun _ => 1) = 1 := by
    simp [μ₀, LB4.dualCoord]
  have hdg_eq_cd : ∀ h, cd h μ₀ = d h := fun h => by simp [cd, hμ₀_one]
  let h_el : H_im := ⟨π_q (d g), by rw [← hdg_eq_cd g]; exact hH_mem g hg μ₀⟩
  -- Every homomorphism `φ : H_im →* C` to a finite commutative group kills `h_el` via Chebotarev!
  have hall_fin : ∀ (C : Type) [CommGroup C] [Finite C] (φ : H_im →* C), φ h_el = 1 := by
    intro C _ _ φ
    let c_φ : LB4.Aut L → LB4.Y 1 → C := fun h μ =>
      if hh : h ∈ LB4.Weil p L then φ ⟨qcd h μ, hH_mem h hh μ⟩ else 1
    have hcφ_cc : ∀ h₁ ∈ LB4.Weil p L, ∀ h₂ ∈ LB4.Weil p L, ∀ μ,
        c_φ (h₁ * h₂) μ = c_φ h₁ μ * c_φ h₂ (LB4.twist a h₁ μ) := by
      intro h₁ hh₁ h₂ hh₂ μ
      have h12 := LB4.weil_mul hh₁ hh₂
      simp only [c_φ, dite_eq_left h12, dite_eq_left hh₁, dite_eq_left hh₂]
      rw [← map_mul]
      congr 1; apply Subtype.ext
      exact (congrArg π_q (hcd_cc h₁ hh₁ h₂ hh₂ μ)).trans (map_mul π_q _ _)
    obtain ⟨R, hR_fd, hR_N, hR_ker⟩ := LB4.finite_kernel (⊥ : IntermediateField L (AlgebraicClosure L))
      a c_φ (fun _ _ => rfl) hcφ_cc J (fun h hh hj μ => by
        have hw := LB4.geometric_in_weil hh
        simp only [c_φ, dite_eq_left hw]
        have hq1 : qcd h μ = 1 := (hπ _).mpr (hJker h hh hj μ)
        have hsub1 : (⟨qcd h μ, hH_mem h hw μ⟩ : H_im) = 1 := Subtype.ext hq1
        rw [hsub1, map_one])
    obtain ⟨_, _, hdense⟩ := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) L
    have hcard_zmod : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
    have hfr_lift : ∀ v : LB4.Place L,
        ∃ T : ValuationSubring (AlgebraicClosure L),
          T.comap (algebraMap L (AlgebraicClosure L)) = v.val ∧
          (∀ x, (γ v).val x ∈ T ↔ x ∈ T) ∧
          ∀ x ∈ T, T.valuation (((γ v).val x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x) < 1 := by
      intro v
      have hg_geom := (LB4.lift_iff v (W v) (γ v)).mp (hγ v)
      exact ⟨W v, hW v, hg_geom.1, hg_geom.2⟩
    have hd_set := hdense hU_fin.toFinset 0 (fun v => (γ v).val) hfr_lift
    let O_g : Set (LB4.Aut L) := (fun x => g⁻¹ * x) ⁻¹' (R.fixingSubgroup : Set (LB4.Aut L))
    have hO_open : IsOpen O_g := R.fixingSubgroup_isOpen.preimage (Continuous.mul continuous_const continuous_id)
    have hO_ne : O_g.Nonempty := ⟨g, by change g⁻¹ * g ∈ R.fixingSubgroup; rw [inv_mul_cancel]; exact R.fixingSubgroup.one_mem⟩
    obtain ⟨s, hs_O, ⟨v, hv_not, _, a_el, ⟨j_deg, ha_deg⟩, rfl⟩⟩ := hd_set.inter_open_nonempty O_g hO_open hO_ne
    have hvU : v ∈ U := by
      by_contra hnot; exact hv_not (hU_fin.mem_toFinset.mpr hnot)
    have ha_weil : a_el ∈ LB4.Weil p L := by
      refine ⟨j_deg, Or.inr fun x hx => ?_⟩
      have h1 := ha_deg (a_el⁻¹ x) (by
        rcases hx with ⟨n, hn, hxn⟩
        exact ⟨n, hn, by rw [hcard_zmod, ← map_pow, hxn]⟩)
      rw [hcard_zmod] at h1
      have h2 : a_el (a_el⁻¹ x) = x := a_el.apply_symm_apply x
      rw [h2] at h1
      exact h1.symm
    have hγv_weil : (γ v).val ∈ LB4.Weil p L := hγ_w v
    have hs_weil : a_el * (γ v).val * a_el⁻¹ ∈ LB4.Weil p L :=
      LB4.weil_mul (LB4.weil_mul ha_weil hγv_weil) (LB4.weil_inv ha_weil)
    have hgs_weil : g⁻¹ * (a_el * (γ v).val * a_el⁻¹) ∈ LB4.Weil p L :=
      LB4.weil_mul (LB4.weil_inv hg) hs_weil
    have hgs_ker : c_φ (g⁻¹ * (a_el * (γ v).val * a_el⁻¹)) μ₀ = 1 :=
      (hR_ker _ hgs_weil hs_O).2 μ₀
    have htw_id : ∀ h, LB4.twist a h μ₀ = μ₀ := fun h => by ext m; simp [LB4.twist, a]
    have hcg_eq_cs : c_φ g μ₀ = c_φ (a_el * (γ v).val * a_el⁻¹) μ₀ := by
      have h1 := hcφ_cc g hg _ hgs_weil μ₀
      rw [mul_inv_cancel_left, htw_id, hgs_ker, mul_one] at h1
      exact h1.symm
    have hcs_eq1 : c_φ (a_el * (γ v).val * a_el⁻¹) μ₀ = 1 := by
      rw [hcφ_cc _ (LB4.weil_mul ha_weil hγv_weil) _ (LB4.weil_inv ha_weil) μ₀, htw_id,
        hcφ_cc _ ha_weil _ hγv_weil μ₀, htw_id]
      have hγ1 : c_φ (γ v).val μ₀ = 1 := by
        simp only [c_φ, dite_eq_left hγv_weil]
        have hq1 : qcd (γ v).val μ₀ = 1 := by simp [qcd, hdg_eq_cd, hd_frob v hvU]
        have hsub1 : (⟨qcd (γ v).val μ₀, hH_mem _ hγv_weil μ₀⟩ : H_im) = 1 := Subtype.ext hq1
        rw [hsub1, map_one]
      have ha_inv : c_φ a_el μ₀ * c_φ a_el⁻¹ μ₀ = 1 := by
        have hcc := hcφ_cc _ ha_weil _ (LB4.weil_inv ha_weil) μ₀
        rw [htw_id, mul_inv_cancel] at hcc
        rw [← hcc]
        have ho := LB4.geometric_in_weil (LB4.geom_one L p)
        simp only [c_φ, dite_eq_left ho]
        have hq1 : qcd 1 μ₀ = 1 := by simp [qcd, hdg_eq_cd, hd_one]
        have hsub1 : (⟨qcd 1 μ₀, hH_mem _ ho μ₀⟩ : H_im) = 1 := Subtype.ext hq1
        rw [hsub1, map_one]
      rw [hγ1, mul_one, ha_inv]
    have hcg_val : φ h_el = c_φ g μ₀ := by
      simp only [c_φ, dite_eq_left hg, h_el]
      congr 1; apply Subtype.ext; simp [qcd, hdg_eq_cd]
    rw [hcg_val, hcg_eq_cs, hcs_eq1]
  obtain ⟨B_det, _, _, f_det, hf_det⟩ := LB4.finite_detection p H_im
  have hel1 : h_el = 1 := hf_det h_el (hall_fin B_det f_det) (fun C _ _ φ => ⟨0, by simpa using hall_fin C φ⟩)
  have hπ1 : π_q (d g) = 1 := congrArg Subtype.val hel1
  have hmemS : d g ∈ S_cong := (hπ (d g)).mp hπ1
  exact lt_irrefl _ (hmemS.trans hε_lt)

end WeilCharDegree

/-! ### Part 3: Weil degree data, Galois transitivity on places, and central degree shift -/

section CentralDegreeShift

/-- Exact Weil degree homomorphism `degW : Aut F → ℤ` extracted directly from `LB4.get_generator`. -/
theorem weil_degree_data_from_gen (p : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] :
    ∃ (b_deg : ℕ) (degW : LB4.Aut F → ℤ),
      0 < b_deg ∧
      (∀ g ∈ LB4.Weil p F, ∀ a ∈ LB4.Weil p F, degW (g * a) = degW g + degW a) ∧
      (∀ g ∈ LB4.Geometric p F, degW g = 0) ∧
      (∀ (v : LB4.Place F) (T : ValuationSubring (AlgebraicClosure F)), LB4.Above v T →
        ∀ a : LB4.D T, LB4.Frob v T a →
          a.val ∈ LB4.Weil p F ∧ 0 < degW a.val ∧
            LB4.size v = (p ^ b_deg) ^ (degW a.val).toNat) ∧
      (∀ g i, LB4.Forward p g⁻¹ i → (b_deg : ℤ) * degW g = (i : ℤ)) ∧
      (∀ g i, LB4.Forward p g i → (b_deg : ℤ) * degW g = -(i : ℤ)) := by
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  letI : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra _ _
  -- Step 1: Uniqueness of exponent in `Forward p h i`.
  have hfwd_one_zero : ∀ i : ℕ, LB4.Forward p (1 : LB4.Aut F) i → i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < i := Nat.pos_of_ne_zero hne
    let m : ℕ := i + 1
    let f : GaloisField p m →ₐ[ZMod p] AlgebraicClosure F := IsAlgClosed.lift
    have hcard : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m (by omega)
    let _ := Fintype.ofFinite (GaloisField p m)
    have hpow_all : ∀ x : GaloisField p m, x ^ (p ^ i) = x := by
      intro x
      apply f.injective
      rw [map_pow]
      have hconst : LB4.IsConst p (f x) := ⟨m, by omega, by
        rw [← map_pow, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩
      exact (hi (f x) hconst).symm
    let poly : Polynomial (GaloisField p m) := Polynomial.X ^ (p ^ i) - Polynomial.X
    have hpi_gt : 1 < p ^ i := one_lt_pow₀ hp.out.one_lt hne
    have hpoly_ne : poly ≠ 0 := fun h0 => by
      have hc := congrArg (fun q : Polynomial (GaloisField p m) => q.coeff (p ^ i)) h0
      simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, Polynomial.coeff_zero] at hc
      rw [ite_eq_right hpi_gt.ne, sub_zero] at hc; exact one_ne_zero hc
    have hdeg_le : poly.natDegree ≤ p ^ i :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
        (Polynomial.natDegree_X_le.trans hpi_gt.le))
    have hsub : (Finset.univ : Finset (GaloisField p m)).val ⊆ poly.roots := by
      intro x _
      rw [Polynomial.mem_roots hpoly_ne]
      simp [poly, hpow_all x]
    have hle : p ^ m ≤ p ^ i := by
      rw [← hcard, Nat.card_eq_fintype_card]
      exact (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.nodup)).mpr hsub)).trans
        ((Polynomial.card_roots' poly).trans hdeg_le)
    exact not_lt_of_ge hle (Nat.pow_lt_pow_right hp.out.one_lt (by omega : i < m))
  have hfwd_unique : ∀ (h : LB4.Aut F) (i j : ℕ), LB4.Forward p h i → LB4.Forward p h j → i = j := by
    intro h i j hi hj
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi (le_of_not_ge hle)).symm
    have hdiff : LB4.Forward p (1 : LB4.Aut F) (j - i) := by
      intro x hx
      have h1 : (x ^ (p ^ (j - i))) ^ (p ^ i) = x ^ (p ^ i) := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle, ← hj x hx, ← hi x hx]
      have h2 := congrArg h⁻¹ (hi x hx)
      have h3 := congrArg h⁻¹ (hj x hx)
      -- Simply use `h (x ^ p^(j-i)) = (h x) ^ p^(j-i)` and `h` injective? Even simpler:
      -- `x^(p^j) = h x = x^(p^i)` so `(x^(p^(j-i)) - x)^(p^i) = 0` in char `p`!
      have : CharP (AlgebraicClosure F) p :=
        charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
      have hsub0 : (x ^ (p ^ (j - i)) - x) ^ (p ^ i) = 0 := by
        rw [sub_pow_char_pow, h1, sub_self]
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)).symm
    have := hfwd_one_zero (j - i) hdiff
    omega
  -- Step 2: Obtain minimal generator `(b_deg, s)`.
  obtain ⟨k_F, _, _, _, hglob_F⟩ := V4WTDU.exists_isGlobalFunctionField_const p F
  obtain ⟨v₀_g⟩ := LB4Liuxiv.nonempty_place hglob_F
  let v₀ : LB4.Place F := LB4.placeMap hglob_F v₀_g
  obtain ⟨T₀, hT₀⟩ := LB4.above_exists v₀
  obtain ⟨γ₀, hγ₀, _⟩ := (LB4.frob_at (p := p) v₀ T₀ hT₀).1
  have hlf₀ := LB4.local_forward (p := p) v₀ hT₀ γ₀ hγ₀
  obtain ⟨b_deg, s, hs⟩ := LB4.get_generator (F := F) hlf₀.1 hlf₀.2
  have hfwd_pos : ∀ (g : LB4.Aut F) (i : ℕ), LB4.Forward p g i → LB4.Forward p g⁻¹ 0 ∨ ¬ ∃ j, LB4.Forward p g⁻¹ j := by
    intro g i hi
    by_cases h0 : i = 0
    · left; subst h0; intro x hx; rw [pow_zero, pow_one]
      have h1 := hi x hx; rw [pow_zero, pow_one] at h1
      change g.symm x = x; exact g.symm_apply_eq.mpr h1.symm
    · right; rintro ⟨j, hj⟩
      have hprod : LB4.Forward p (1 : LB4.Aut F) (i + j) := by
        intro x hx; rw [← mul_inv_cancel g]
        change g (g⁻¹ x) = _
        rw [hj x hx, map_pow, hi x hx, ← pow_mul, ← pow_add, add_comm]
      have := hfwd_one_zero (i + j) hprod; omega
  let degW : LB4.Aut F → ℤ := fun g =>
    if h1 : ∃ i : ℕ, LB4.Forward p g⁻¹ i then
      ((h1.choose / b_deg : ℕ) : ℤ)
    else if h2 : ∃ i : ℕ, LB4.Forward p g i then
      -((h2.choose / b_deg : ℕ) : ℤ)
    else 0
  have hdeg_of_inv : ∀ g i, LB4.Forward p g⁻¹ i → degW g = ((i / b_deg : ℕ) : ℤ) ∧ b_deg ∣ i := by
    intro g i hi
    have hex : ∃ j, LB4.Forward p g⁻¹ j := ⟨i, hi⟩
    have heq : hex.choose = i := hfwd_unique g⁻¹ _ i hex.choose_spec hi
    refine ⟨by simp only [degW, dite_eq_left hex, heq], hs.dvd i g⁻¹ hi⟩
  have hdeg_of_fwd : ∀ g i, LB4.Forward p g i → degW g = -((i / b_deg : ℕ) : ℤ) ∧ b_deg ∣ i := by
    intro g i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hinv0 : LB4.Forward p g⁻¹ 0 := by
        intro x hx; rw [pow_zero, pow_one]
        have h1 := hi x hx; rw [pow_zero, pow_one] at h1
        change g.symm x = x; exact g.symm_apply_eq.mpr h1.symm
      have ⟨hd, _⟩ := hdeg_of_inv g 0 hinv0
      exact ⟨by simpa using hd, dvd_zero b_deg⟩
    · have hnot : ¬ ∃ j, LB4.Forward p g⁻¹ j := by
        rintro ⟨j, hj⟩
        have hprod : LB4.Forward p (1 : LB4.Aut F) (i + j) := by
          intro x hx; rw [← mul_inv_cancel g]
          change g (g⁻¹ x) = _
          rw [hj x hx, map_pow, hi x hx, ← pow_mul, ← pow_add, add_comm]
        have := hfwd_one_zero (i + j) hprod; omega
      have hex : ∃ j, LB4.Forward p g j := ⟨i, hi⟩
      have heq : hex.choose = i := hfwd_unique g _ i hex.choose_spec hi
      exact ⟨by simp only [degW, dite_eq_right hnot, dite_eq_left hex, heq], hs.dvd i g hi⟩
  have hdeg_inv : ∀ g ∈ LB4.Weil p F, degW g⁻¹ = -degW g := by
    intro g hg
    rcases hg with ⟨i, hi | hi⟩
    · have ⟨h1, _⟩ := hdeg_of_fwd g i hi
      have ⟨h2, _⟩ := hdeg_of_inv g⁻¹ i ((inv_inv g).symm ▸ hi)
      rw [h1, h2, neg_neg]
    · have ⟨h1, _⟩ := hdeg_of_inv g i hi
      have ⟨h2, _⟩ := hdeg_of_fwd g⁻¹ i hi
      rw [h1, h2]
  have hfwd_mul : ∀ (g h : LB4.Aut F) (i j : ℕ),
      LB4.Forward p g i → LB4.Forward p h j → LB4.Forward p (g * h) (i + j) := by
    intro g h i j hg hh x hx
    change g (h x) = _; rw [hh x hx, map_pow, hg x hx, ← pow_mul, ← pow_add]
  have hfwd_cancel_le : ∀ (g h : LB4.Aut F) (i j : ℕ), i ≤ j →
      LB4.Forward p g i → LB4.Forward p h j → LB4.Forward p (g⁻¹ * h) (j - i) := by
    intro g h i j hij hg hh x hx
    change g.symm (h x) = _
    apply g.injective
    rw [g.apply_symm_apply, map_pow, hg x hx, hh x hx, ← pow_mul, ← pow_add, Nat.add_sub_of_le hij]
  have hfwd_cancel_right : ∀ (g h : LB4.Aut F) (i j : ℕ), i ≤ j →
      LB4.Forward p g i → LB4.Forward p h j → LB4.Forward p (h * g⁻¹) (j - i) := by
    intro g h i j hij hg hh x hx
    have hgx : LB4.IsConst p (g⁻¹ x) := by
      rcases hx with ⟨d, hd, hxd⟩
      refine ⟨d, hd, ?_⟩
      change g.symm x ^ p ^ d = g.symm x
      rw [← map_pow, hxd]
    have hpow : (h (g⁻¹ x)) ^ (p ^ i) = (x ^ (p ^ (j - i))) ^ (p ^ i) := by
      rw [← map_pow, ← hg (g⁻¹ x) hgx, show g (g⁻¹ x) = x from g.apply_symm_apply x,
        hh x hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hij]
    have : CharP (AlgebraicClosure F) p :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    have hsub0 : (h (g⁻¹ x) - x ^ (p ^ (j - i))) ^ (p ^ i) = 0 := by
      rw [sub_pow_char_pow, hpow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
  refine ⟨b_deg, degW, hs.pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg a ha
    have hmul_pos : ∀ (x y : LB4.Aut F) (i j : ℕ),
        LB4.Forward p x i → LB4.Forward p y j → degW (x * y) = degW x + degW y := by
      intro x y i j hx hy
      have ⟨h1, hd1⟩ := hdeg_of_fwd x i hx
      have ⟨h2, hd2⟩ := hdeg_of_fwd y j hy
      have ⟨h3, _⟩ := hdeg_of_fwd (x * y) (i + j) (hfwd_mul x y i j hx hy)
      rcases hd1 with ⟨q1, rfl⟩; rcases hd2 with ⟨q2, rfl⟩
      rw [h1, h2, h3, ← mul_add, Nat.mul_div_cancel_left _ hs.pos,
        Nat.mul_div_cancel_left _ hs.pos, Nat.mul_div_cancel_left _ hs.pos]
      push_cast; ring
    have hmul_mixed : ∀ (x y : LB4.Aut F) (i j : ℕ),
        LB4.Forward p x⁻¹ i → LB4.Forward p y j → degW (x * y) = degW x + degW y := by
      intro x y i j hx hy
      have ⟨h1, hd1⟩ := hdeg_of_inv x i hx
      have ⟨h2, hd2⟩ := hdeg_of_fwd y j hy
      rcases le_total i j with hij | hji
      · have hf := hfwd_cancel_le x⁻¹ y i j hij hx hy
        rw [inv_inv] at hf
        have ⟨h3, _⟩ := hdeg_of_fwd (x * y) (j - i) hf
        rcases hd1 with ⟨q1, rfl⟩; rcases hd2 with ⟨q2, rfl⟩
        have hq : q1 ≤ q2 := Nat.le_of_mul_le_mul_left hij hs.pos
        rw [h1, h2, h3, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hs.pos,
          Nat.mul_div_cancel_left _ hs.pos, Nat.mul_div_cancel_left _ hs.pos, Nat.cast_sub hq]
        ring
      · have hf := hfwd_cancel_le y x⁻¹ j i hji hy hx
        have hinv_eq : (x * y)⁻¹ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        have ⟨h3, _⟩ := hdeg_of_inv (x * y) (i - j) (hinv_eq ▸ hf)
        rcases hd1 with ⟨q1, rfl⟩; rcases hd2 with ⟨q2, rfl⟩
        have hq : q2 ≤ q1 := Nat.le_of_mul_le_mul_left hji hs.pos
        rw [h1, h2, h3, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hs.pos,
          Nat.mul_div_cancel_left _ hs.pos, Nat.mul_div_cancel_left _ hs.pos, Nat.cast_sub hq]
        ring
    have hmul_mixed2 : ∀ (x y : LB4.Aut F) (i j : ℕ),
        LB4.Forward p x i → LB4.Forward p y⁻¹ j → degW (x * y) = degW x + degW y := by
      intro x y i j hx hy
      have ⟨h1, hd1⟩ := hdeg_of_fwd x i hx
      have ⟨h2, hd2⟩ := hdeg_of_inv y j hy
      rcases le_total i j with hij | hji
      · have hf := hfwd_cancel_right x y⁻¹ i j hij hx hy
        have hinv_eq : (x * y)⁻¹ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        have ⟨h3, _⟩ := hdeg_of_inv (x * y) (j - i) (hinv_eq ▸ hf)
        rcases hd1 with ⟨q1, rfl⟩; rcases hd2 with ⟨q2, rfl⟩
        have hq : q1 ≤ q2 := Nat.le_of_mul_le_mul_left hij hs.pos
        rw [h1, h2, h3, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hs.pos,
          Nat.mul_div_cancel_left _ hs.pos, Nat.mul_div_cancel_left _ hs.pos, Nat.cast_sub hq]
        ring
      · have hf := hfwd_cancel_right y⁻¹ x j i hji hy hx
        rw [inv_inv] at hf
        have ⟨h3, _⟩ := hdeg_of_fwd (x * y) (i - j) hf
        rcases hd1 with ⟨q1, rfl⟩; rcases hd2 with ⟨q2, rfl⟩
        have hq : q2 ≤ q1 := Nat.le_of_mul_le_mul_left hji hs.pos
        rw [h1, h2, h3, ← Nat.mul_sub, Nat.mul_div_cancel_left _ hs.pos,
          Nat.mul_div_cancel_left _ hs.pos, Nat.mul_div_cancel_left _ hs.pos, Nat.cast_sub hq]
        ring
    rcases hg with ⟨i, hi | hi⟩ <;> rcases ha with ⟨j, hj | hj⟩
    · exact hmul_pos g a i j hi hj
    · exact hmul_mixed2 g a i j hi hj
    · exact hmul_mixed g a i j hi hj
    · have h1 := hmul_pos a⁻¹ g⁻¹ j i hj hi
      rw [← mul_inv_rev, hdeg_inv _ (LB4.weil_mul ⟨i, Or.inr hi⟩ ⟨j, Or.inr hj⟩),
        hdeg_inv a ⟨j, Or.inr hj⟩, hdeg_inv g ⟨i, Or.inr hi⟩] at h1
      linarith
  · intro g hg
    have h0 : LB4.Forward p g 0 := fun x hx => by rw [pow_zero, pow_one]; exact hg x hx
    have ⟨hd, _⟩ := hdeg_of_fwd g 0 h0
    simpa using hd
  · intro v T hT a ha
    have hlf := LB4.local_forward (p := p) v hT a ha
    have ⟨hd, hdvd⟩ := hdeg_of_inv a.val (LB4.fdeg p v) hlf.2
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq; exact hlf.1.ne' hq
    refine ⟨⟨LB4.fdeg p v, Or.inr hlf.2⟩, ?_, ?_⟩
    · rw [hd, hq, Nat.mul_div_cancel_left _ hs.pos]; exact_mod_cast hq_pos
    · rw [hd, hq, Nat.mul_div_cancel_left _ hs.pos, Int.toNat_natCast, ← pow_mul]
      obtain ⟨m, _, hsz, _⟩ := LB4.local_claim (ZMod p) F v
      rw [Nat.card_zmod] at hsz
      have hfm : LB4.fdeg p v = m := by unfold LB4.fdeg; rw [hsz, Nat.log_pow hp.out.one_lt]
      rw [hsz, ← hfm, hq]
  · intro g i hi
    rcases hdeg_of_inv g i hi with ⟨hd, q, hq⟩
    rw [hd, hq, Nat.mul_div_cancel_left _ hs.pos]; push_cast; ring
  · intro g i hi
    rcases hdeg_of_fwd g i hi with ⟨hd, q, hq⟩
    rw [hd, hq, Nat.mul_div_cancel_left _ hs.pos]; push_cast; ring

/-- Exact finite Galois splitting field `L_split / F` whose fixing subgroup equals `σ.ker`. -/
lemma exists_exact_splitting_field (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [CharP F p]
    (σ : LB4.Aut F →* Equiv.Perm (Fin n))
    (ho : IsOpen (σ.ker : Set (LB4.Aut F))) :
    ∃ L_split : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F L_split ∧ IsGalois F L_split ∧
      ∀ g : LB4.Aut F, g ∈ L_split.fixingSubgroup ↔ σ g = 1 := by
  obtain ⟨N₀, hN₀_fd, hN₀_gal, hN₀_ker⟩ := TcV.finite_ker p σ ho
  let D₀ : Subgroup (N₀ ≃ₐ[F] N₀) := σ.ker.map (AlgEquiv.restrictNormalHom N₀)
  have : D₀.Normal := Subgroup.Normal.map (inferInstance : σ.ker.Normal)
    (AlgEquiv.restrictNormalHom N₀) (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))
  let L_split : IntermediateField F (AlgebraicClosure F) :=
    (IntermediateField.fixedField σ.ker) ⊓ N₀
  have hL_eq : L_split = IntermediateField.lift (IntermediateField.fixedField D₀) :=
    InfiniteGalois.restrict_fixedField σ.ker N₀
  have hL_fd : FiniteDimensional F L_split := by
    rw [hL_eq]; exact Module.Finite.equiv
      (IntermediateField.liftAlgEquiv (IntermediateField.fixedField D₀)).toLinearEquiv
  have hL_gal : IsGalois F L_split := by
    rw [hL_eq]; exact IsGalois.of_algEquiv
      (IntermediateField.liftAlgEquiv (IntermediateField.fixedField D₀))
  refine ⟨L_split, hL_fd, hL_gal, fun g => ⟨?_, ?_⟩⟩
  · intro hg
    have hg' : g.restrictNormal N₀ ∈ (IntermediateField.fixedField D₀).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hxL : (x : AlgebraicClosure F) ∈ L_split := by
        rw [hL_eq]
        exact (IntermediateField.liftAlgEquiv (IntermediateField.fixedField D₀) ⟨x, hx⟩).property
      have hgx : g (x : AlgebraicClosure F) = x :=
        (IntermediateField.mem_fixingSubgroup_iff L_split g).mp hg _ hxL
      apply Subtype.ext; exact (AlgEquiv.restrictNormal_apply N₀ g x).trans hgx
    rw [IntermediateField.fixingSubgroup_fixedField D₀] at hg'
    obtain ⟨h, hh_ker, hh_eq⟩ := hg'
    have hfix : ∀ y : N₀, (h⁻¹ * g) y.val = y.val := by
      intro y
      have h1 : (h⁻¹ * g).restrictNormal N₀ = 1 := by
        change (AlgEquiv.restrictNormalHom N₀) (h⁻¹ * g) = 1
        rw [map_mul, map_inv, hh_eq]
        change (g.restrictNormal N₀)⁻¹ * g.restrictNormal N₀ = 1
        exact inv_mul_cancel _
      have h2 := congrArg (fun f : N₀ ≃ₐ[F] N₀ => (f y).val) h1
      simpa only [AlgEquiv.restrictNormal_apply, AlgEquiv.one_apply] using h2
    have hσ_mul : σ (h⁻¹ * g) = 1 := hN₀_ker (h⁻¹ * g) hfix
    rw [map_mul, map_inv, show σ h = 1 from hh_ker, inv_one, one_mul] at hσ_mul
    exact hσ_mul
  · intro hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixedField_iff σ.ker x).mp hx.1 g hσ

/-- Galois transitivity on places of a finite Galois extension `L / F` above `v : Place F`. -/
lemma galois_transitivity_places (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (v : LB4.Place F) (V : ValuationSubring (AlgebraicClosure F)) (hV : LB4.Above v V)
    (w : LB4.Place L) (hw : w.val.comap (algebraMap F L) = v.val) :
    ∃ γ : L ≃ₐ[F] L, w.val = V.comap (L.val.toRingHom.comp γ.toRingHom) := by
  let : Algebra (RatFunc (ZMod p)) L := L.algebra'
  have : IsScalarTower (RatFunc (ZMod p)) F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FunctionField (ZMod p) L :=
    Module.Finite.equiv ((Module.finBasis F L).equivFun.restrictScalars (RatFunc (ZMod p))).symm
  obtain ⟨k₀, _, _, _, hglob_L⟩ := V4WTDU.exists_isGlobalFunctionField_const p L
  let w_of : (L ≃ₐ[F] L) → ValuationSubring L := fun γ => V.comap (L.val.toRingHom.comp γ.toRingHom)
  have hw_of_ne_top : ∀ γ : L ≃ₐ[F] L, w_of γ ≠ ⊤ := by
    intro γ htop
    have : IsDiscreteValuationRing v.val := v.property
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.val
    have hπ0 : (π : F) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
    have hinv_not : (π : F)⁻¹ ∉ v.val := fun hm => hπ.not_isUnit
      (isUnit_of_dvd_one ⟨⟨(π : F)⁻¹, hm⟩, Subtype.ext (mul_inv_cancel₀ hπ0).symm⟩)
    have hmem : algebraMap F L (π : F)⁻¹ ∈ w_of γ := by rw [htop]; trivial
    change (γ (algebraMap F L (π : F)⁻¹) : AlgebraicClosure F) ∈ V at hmem
    rw [γ.commutes] at hmem
    have hmem' : (π : F)⁻¹ ∈ V.comap (algebraMap F (AlgebraicClosure F)) := hmem
    rw [hV] at hmem'; exact hinv_not hmem'
  have hw_of_dvr : ∀ γ : L ≃ₐ[F] L, IsDiscreteValuationRing (w_of γ) := by
    intro γ
    have : Finite k₀ := hglob_L.1
    let pl : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L := ⟨w_of γ, hw_of_ne_top γ, inferInstance⟩
    exact LB4Liuxiv.isDiscreteValuationRing pl hglob_L
  -- Step 1: If `w.val ≤ w_of γ` then `w.val = w_of γ` (since `w.val` is a DVR).
  have hmax : ∀ γ : L ≃ₐ[F] L, w.val ≤ w_of γ → w.val = w_of γ := by
    intro γ hle
    apply le_antisymm hle
    intro x hx
    by_contra hnot
    have : IsDiscreteValuationRing w.val := w.property
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.val
    have hπ0 : (π : L) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
    have hx_ne : x ≠ 0 := fun h0 => hnot (h0 ▸ w.val.zero_mem)
    have hxinv_mem : x⁻¹ ∈ w.val := (w.val.mem_or_inv_mem x).resolve_left hnot
    have hxinv_nonunit : ¬ IsUnit (⟨x⁻¹, hxinv_mem⟩ : w.val) := by
      intro hu
      have h1 : x ∈ w.val := by
        obtain ⟨u, hu_eq⟩ := hu
        have hmul : u.inv.val * x⁻¹ = 1 := by
          have h := congrArg Subtype.val u.inv_val
          simpa [hu_eq] using h
        have hxeq : x = u.inv.val := by
          calc x = 1 * x := (one_mul x).symm
            _ = (u.inv.val * x⁻¹) * x := by rw [hmul]
            _ = u.inv.val := by rw [mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]
        exact hxeq ▸ u.inv.property
      exact hnot h1
    have hmem_max : (⟨x⁻¹, hxinv_mem⟩ : w.val) ∈ IsLocalRing.maximalIdeal w.val := by
      rw [IsLocalRing.mem_maximalIdeal]; exact hxinv_nonunit
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem_max
    rcases hmem_max with ⟨b, hb⟩
    have hπinv : (π : L)⁻¹ ∈ w_of γ := by
      have heq : (π : L)⁻¹ = b.val * x := by
        have h1 : x⁻¹ = (π : L) * b.val := congrArg Subtype.val hb
        calc (π : L)⁻¹ = (π : L)⁻¹ * (x⁻¹ * x) := by rw [inv_mul_cancel₀ hx_ne, mul_one]
          _ = ((π : L)⁻¹ * (π : L)) * b.val * x := by rw [h1]; ring
          _ = b.val * x := by rw [inv_mul_cancel₀ hπ0, one_mul]
      rw [heq]; exact (w_of γ).toSubring.mul_mem (hle b.property) hx
    apply hw_of_ne_top γ
    rw [eq_top_iff]
    intro z _
    by_cases hz : z ∈ w.val
    · exact hle hz
    · have hz_ne : z ≠ 0 := fun h0 => hz (h0 ▸ w.val.zero_mem)
      have hzinv : z⁻¹ ∈ w.val := (w.val.mem_or_inv_mem z).resolve_left hz
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (show (⟨z⁻¹, hzinv⟩ : w.val) ≠ 0 from fun h0 => inv_ne_zero hz_ne (congrArg Subtype.val h0)) hπ
      have hzeq : z = (u⁻¹ : (w.val)ˣ).val.val * ((π : L)⁻¹) ^ k := by
        have h1 : z⁻¹ = u.val.val * (π : L) ^ k := by
          have := congrArg Subtype.val hu; simpa using this
        have h2 : u.val.val * (u⁻¹ : (w.val)ˣ).val.val = 1 := congrArg Subtype.val u.val_inv
        calc z = (z⁻¹)⁻¹ := (inv_inv z).symm
          _ = (u.val.val * (π : L) ^ k)⁻¹ := by rw [h1]
          _ = (u.val.val)⁻¹ * ((π : L)⁻¹) ^ k := by rw [mul_inv, inv_pow]
          _ = (u⁻¹ : (w.val)ˣ).val.val * ((π : L)⁻¹) ^ k := by
              congr 1; exact inv_eq_of_mul_eq_one_right h2
      rw [hzeq]
      exact (w_of γ).toSubring.mul_mem (hle (u⁻¹ : (w.val)ˣ).val.property) ((w_of γ).pow_mem hπinv k)
  -- Step 2: Archimedean property on each DVR `w_of γ`.
  have harch : ∀ (γ : L ≃ₐ[F] L) (a b : L), a ∉ w_of γ →
      ∃ m : ℕ, (w_of γ).valuation b < (w_of γ).valuation (a ^ m) := by
    intro γ a b ha
    let _ : IsDiscreteValuationRing (w_of γ) := hw_of_dvr γ
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (w_of γ)
    have hπ_lt : (w_of γ).valuation (π : L) < 1 :=
      ((w_of γ).valuation_lt_one_iff π).mp hπ.not_isUnit
    have ha_ne : a ≠ 0 := fun h0 => ha (h0 ▸ (w_of γ).zero_mem)
    have hainv_mem : a⁻¹ ∈ w_of γ := ((w_of γ).mem_or_inv_mem a).resolve_left ha
    have hainv_lt : (w_of γ).valuation a⁻¹ < 1 := by
      have hgt1 : 1 < (w_of γ).valuation a := by
        by_contra hle; exact ha (((w_of γ).valuation_le_one_iff a).mp (not_lt.mp hle))
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt1
    have hainv_le_π : (w_of γ).valuation a⁻¹ ≤ (w_of γ).valuation (π : L) := by
      have hmem : (⟨a⁻¹, hainv_mem⟩ : w_of γ) ∈ IsLocalRing.maximalIdeal (w_of γ) :=
        ((w_of γ).valuation_lt_one_iff _).mpr hainv_lt
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have heq : a⁻¹ = (π : L) * c.val := congrArg Subtype.val hc
      rw [heq, map_mul]
      exact mul_le_of_le_one_right zero_le (((w_of γ).valuation_le_one_iff c.val).mpr c.property)
    by_cases hb : b ∈ w_of γ
    · refine ⟨1, ?_⟩
      rw [pow_one]
      have hle1 : (w_of γ).valuation b ≤ 1 := ((w_of γ).valuation_le_one_iff b).mpr hb
      have hgt1 : 1 < (w_of γ).valuation a := by
        by_contra hle; exact ha (((w_of γ).valuation_le_one_iff a).mp (not_lt.mp hle))
      exact hle1.trans_lt hgt1
    · have hb_ne : b ≠ 0 := fun h0 => hb (h0 ▸ (w_of γ).zero_mem)
      have hbinv_mem : b⁻¹ ∈ w_of γ := ((w_of γ).mem_or_inv_mem b).resolve_left hb
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (show (⟨b⁻¹, hbinv_mem⟩ : w_of γ) ≠ 0 from fun h0 => inv_ne_zero hb_ne (congrArg Subtype.val h0)) hπ
      have hbinv_eq : (w_of γ).valuation b⁻¹ = (w_of γ).valuation (π : L) ^ k := by
        have h1 : b⁻¹ = u.val.val * (π : L) ^ k := by have := congrArg Subtype.val hu; simpa using this
        have hu1 : (w_of γ).valuation u.val.val = 1 := ((w_of γ).valuation_eq_one_iff u.val).mp u.isUnit
        rw [h1, map_mul, hu1, one_mul, map_pow]
      refine ⟨k + 1, ?_⟩
      have hpow_lt : (w_of γ).valuation (a ^ (k + 1))⁻¹ < (w_of γ).valuation b⁻¹ := by
        rw [← inv_pow, map_pow, hbinv_eq]
        calc (w_of γ).valuation a⁻¹ ^ (k + 1)
            ≤ (w_of γ).valuation (π : L) ^ (k + 1) := pow_le_pow_left' hainv_le_π (k + 1)
          _ = (w_of γ).valuation (π : L) ^ k * (w_of γ).valuation (π : L) := pow_succ _ _
          _ < (w_of γ).valuation (π : L) ^ k * 1 := by
              have hπ0 : (π : L) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
              have hpos : 0 < (w_of γ).valuation (π : L) ^ k :=
                pow_pos (zero_lt_iff.mpr ((map_ne_zero _).mpr hπ0)) k
              exact mul_lt_mul_of_pos_left hπ_lt hpos
          _ = (w_of γ).valuation (π : L) ^ k := mul_one _
      rw [map_inv₀, map_inv₀] at hpow_lt
      have hpos_a : 0 < (w_of γ).valuation (a ^ (k + 1)) :=
        zero_lt_iff.mpr ((map_ne_zero _).mpr (pow_ne_zero _ ha_ne))
      have hpos_b : 0 < (w_of γ).valuation b := zero_lt_iff.mpr ((map_ne_zero _).mpr hb_ne)
      exact (inv_lt_inv₀ hpos_a hpos_b).mp hpow_lt
  -- Step 3: By contradiction, build `x ∈ w.val` with `∀ γ, x ∉ w_of γ`, and kill `1` via minimal poly!
  by_contra hno
  push Not at hno
  have hnot_le : ∀ γ : L ≃ₐ[F] L, ∃ a ∈ w.val, a ∉ w_of γ := by
    intro γ
    have hnl : ¬ w.val ≤ w_of γ := fun hle => hno γ (hmax γ hle)
    rw [IsConcreteLE.not_le_iff_exists] at hnl
    exact hnl
  have hex_all : ∀ s : Finset (L ≃ₐ[F] L), ∃ x ∈ w.val, ∀ γ ∈ s, x ∉ w_of γ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, w.val.one_mem, by simp⟩
    | @insert γ₀ s hγ₀ ih =>
      obtain ⟨a, haw, has⟩ := ih
      obtain ⟨b, hbw, hb0⟩ := hnot_le γ₀
      by_cases ha0 : a ∉ w_of γ₀
      · exact ⟨a, haw, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγs
          · exact ha0
          · exact has γ hγs⟩
      · push Not at ha0
        choose m_γ hm_γ using fun γ : s => harch γ.val a b (has γ.val γ.property)
        let m : ℕ := 1 + Finset.univ.sup m_γ
        refine ⟨a ^ m + b, w.val.toSubring.add_mem (w.val.pow_mem haw m) hbw, fun γ hγ => ?_⟩
        rcases Finset.mem_insert.mp hγ with hγeq | hγs
        · rw [hγeq]
          have hle : (w_of γ₀).valuation (a ^ m) ≤ 1 := ((w_of γ₀).valuation_le_one_iff _).mpr ((w_of γ₀).pow_mem ha0 m)
          have hgt : 1 < (w_of γ₀).valuation b := by
            by_contra hle'; exact hb0 (((w_of γ₀).valuation_le_one_iff b).mp (not_lt.mp hle'))
          have heq := (w_of γ₀).valuation.map_add_eq_of_lt_left (hle.trans_lt hgt)
          intro hmem
          have hle2 := ((w_of γ₀).valuation_le_one_iff _).mpr hmem
          rw [add_comm, heq] at hle2; exact not_lt_of_ge hle2 hgt
        · have hgt1 : 1 < (w_of γ).valuation a := by
            by_contra hle'; exact has γ hγs (((w_of γ).valuation_le_one_iff a).mp (not_lt.mp hle'))
          have hm_le : m_γ ⟨γ, hγs⟩ ≤ m :=
            le_trans (Finset.le_sup (f := m_γ) (Finset.mem_univ (⟨γ, hγs⟩ : s))) (Nat.le_add_left _ _)
          have hpow_le : (w_of γ).valuation (a ^ m_γ ⟨γ, hγs⟩) ≤ (w_of γ).valuation (a ^ m) := by
            rw [map_pow, map_pow]
            exact pow_le_pow_right₀ hgt1.le hm_le
          have hlt_b : (w_of γ).valuation b < (w_of γ).valuation (a ^ m) :=
            (hm_γ ⟨γ, hγs⟩).trans_le hpow_le
          have heq := (w_of γ).valuation.map_add_eq_of_lt_right hlt_b
          have hgt_m : 1 < (w_of γ).valuation (a ^ m) := by
            rw [map_pow]; exact one_lt_pow₀ hgt1 (by omega)
          intro hmem
          have hle2 := ((w_of γ).valuation_le_one_iff _).mpr hmem
          rw [add_comm, heq] at hle2; exact not_lt_of_ge hle2 hgt_m
  let _ := Fintype.ofFinite (L ≃ₐ[F] L)
  obtain ⟨x, hxw, hx_not⟩ := hex_all Finset.univ
  have hx_ne : x ≠ 0 := fun h0 => hx_not 1 (Finset.mem_univ 1) (h0 ▸ (w_of 1).zero_mem)
  -- Consider `P(T) = ∏_{γ : L ≃ₐ[F] L} (T - (γ x)⁻¹)`! Its coefficients are fixed by `Gal(L/F)`,
  -- hence lie in `F`, and for `k < card`, `c_k ∈ m_v ⊆ m_w`, contradicting `P(x⁻¹) = 0`!
  let d_gal : ℕ := Fintype.card (L ≃ₐ[F] L)
  let P_L : Polynomial L := ∏ γ : L ≃ₐ[F] L, (Polynomial.X - Polynomial.C (γ x⁻¹))
  have hP_monic : P_L.Monic := Polynomial.monic_prod_of_monic _ _ fun γ _ => Polynomial.monic_X_sub_C _
  have hP_deg : P_L.natDegree = d_gal := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun γ _ => Polynomial.monic_X_sub_C _]
    simp [d_gal]
  have hP_root : P_L.eval x⁻¹ = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : L ≃ₐ[F] L)) (by simp)
  have hP_coeff_fix : ∀ (k : ℕ) (τ : L ≃ₐ[F] L), τ (P_L.coeff k) = P_L.coeff k := by
    intro k τ
    have hmap : P_L.map τ.toRingHom = P_L := by
      simp only [P_L, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_bij (fun γ _ => τ * γ) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun γ _ => ⟨τ⁻¹ * γ, Finset.mem_univ _, by simp⟩)
        (fun γ _ => rfl)
    have hc_eq : (P_L.map τ.toRingHom).coeff k = τ (P_L.coeff k) := Polynomial.coeff_map τ.toRingHom k
    rw [← hc_eq, hmap]
  have hP_coeff_in_F : ∀ k : ℕ, ∃ c : F, algebraMap F L c = P_L.coeff k := by
    intro k
    have hmem : P_L.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) :=
      fun τ => hP_coeff_fix k τ.val
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  have hP_coeff_lt : ∀ k : ℕ, k < d_gal → V.valuation (P_L.coeff k : AlgebraicClosure F) < 1 := by
    -- Expand `P_L = ∏_{γ} (X - C (γ x⁻¹))` over `B`: each `γ x⁻¹` has `V.valuation (γ x⁻¹) < 1`!
    -- By induction on `s : Finset (L ≃ₐ[F] L)`, every non-leading coeff of `∏_{γ ∈ s} (X - C (γ x⁻¹))`
    -- has `V.valuation < 1`!
    have hind : ∀ (s : Finset (L ≃ₐ[F] L)),
        (∀ k < s.card, V.valuation ((∏ γ ∈ s, (Polynomial.X - Polynomial.C (γ x⁻¹))).coeff k : AlgebraicClosure F) < 1) ∧
        (∀ k, V.valuation ((∏ γ ∈ s, (Polynomial.X - Polynomial.C (γ x⁻¹))).coeff k : AlgebraicClosure F) ≤ 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨fun k hk => by simp at hk, fun k => ?_⟩
        rw [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs <;> simp
      | @insert γ s hγ ih =>
        rw [Finset.prod_insert hγ, Finset.card_insert_of_notMem hγ]
        set Q := ∏ γ' ∈ s, (Polynomial.X - Polynomial.C (γ' x⁻¹))
        have hγx_lt : V.valuation (γ x⁻¹ : AlgebraicClosure F) < 1 := by
          have hnot : (γ x : AlgebraicClosure F) ∉ V := hx_not γ (Finset.mem_univ γ)
          have hnot' : ((γ x⁻¹ : L) : AlgebraicClosure F)⁻¹ ∉ V := by
            simpa [map_inv₀] using hnot
          have hnonu := V.mem_nonunits_iff_or.mpr (Or.inr hnot')
          exact V.mem_nonunits_iff.mp hnonu
        have hcoeff_mul : ∀ k : ℕ, ((Polynomial.X - Polynomial.C (γ x⁻¹)) * Q).coeff k =
            (if k = 0 then 0 else Q.coeff (k - 1)) - γ x⁻¹ * Q.coeff k := by
          intro k
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          cases k with
          | zero => simp
          | succ k => simp
        constructor
        · intro k hk
          rw [hcoeff_mul k]
          push_cast
          refine V.valuation.map_sub_lt ?_ ?_
          · split_ifs with hk0
            · simp
            · exact ih.1 (k - 1) (by omega)
          · rw [map_mul]
            exact (mul_le_of_le_one_right zero_le (ih.2 k)).trans_lt hγx_lt
        · intro k
          rw [hcoeff_mul k]
          push_cast
          refine le_trans (V.valuation.map_sub _ _) (max_le ?_ ?_)
          · split_ifs with hk0
            · simp
            · exact ih.2 (k - 1)
          · rw [map_mul]
            exact (mul_le_of_le_one_right zero_le (ih.2 k)).trans hγx_lt.le
    exact (hind Finset.univ).1
  have hP_coeff_lt_w : ∀ k : ℕ, k < d_gal → w.val.valuation (P_L.coeff k) < 1 := by
    intro k hk
    obtain ⟨c, hc⟩ := hP_coeff_in_F k
    rw [← hc]
    have hlt_V : V.valuation (algebraMap F (AlgebraicClosure F) c) < 1 := by
      have : (algebraMap F L c : AlgebraicClosure F) = algebraMap F (AlgebraicClosure F) c := rfl
      rw [← this, hc]; exact hP_coeff_lt k hk
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_lt_one
    · have hcinv_not : c⁻¹ ∉ v.val := by
        intro hm
        rw [← hV] at hm
        have hle := (V.valuation_le_one_iff _).mpr hm
        rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr hc0)))] at hle
        exact not_lt_of_ge hle hlt_V
      have hcinv_not_w : (algebraMap F L c)⁻¹ ∉ w.val := by
        intro hm
        apply hcinv_not
        rw [← hw]; change algebraMap F L c⁻¹ ∈ w.val; rwa [map_inv₀]
      exact w.val.mem_nonunits_iff.mp (w.val.mem_nonunits_iff_or.mpr (Or.inr hcinv_not_w))
  -- Now multiply `P_L.eval x⁻¹ = 0` by `x ^ d_gal` to get `1 = - ∑_{k < d_gal} c_k * x^(d_gal - k)`!
  have h1_eq : (1 : L) = - ∑ k ∈ Finset.range d_gal, P_L.coeff k * x ^ (d_gal - k) := by
    have hev : (∑ k ∈ Finset.range (d_gal + 1), P_L.coeff k * (x⁻¹) ^ k) = 0 := by
      rw [← hP_root, Polynomial.eval_eq_sum_range, hP_deg]
    rw [Finset.sum_range_succ, ← hP_deg, hP_monic.coeff_natDegree, one_mul, hP_deg] at hev
    have hmul := congrArg (· * x ^ d_gal) hev
    rw [zero_mul, add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero d_gal hx_ne), Finset.sum_mul] at hmul
    have hterms : ∑ k ∈ Finset.range d_gal, P_L.coeff k * (x⁻¹) ^ k * x ^ d_gal =
        ∑ k ∈ Finset.range d_gal, P_L.coeff k * x ^ (d_gal - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ d_gal := (Finset.mem_range.mp hk).le
      calc P_L.coeff k * (x⁻¹) ^ k * x ^ d_gal
          = P_L.coeff k * (x ^ k)⁻¹ * (x ^ k * x ^ (d_gal - k)) := by
            rw [inv_pow, ← pow_add, Nat.add_sub_of_le hk_le]
        _ = P_L.coeff k * ((x ^ k)⁻¹ * x ^ k) * x ^ (d_gal - k) := by ring
        _ = P_L.coeff k * x ^ (d_gal - k) := by
            rw [inv_mul_cancel₀ (pow_ne_zero k hx_ne), mul_one]
    rw [hterms] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  have hlt1 : w.val.valuation (1 : L) < 1 := by
    rw [h1_eq, Valuation.map_neg]
    refine w.val.valuation.map_sum_lt' zero_lt_one fun k hk => ?_
    rw [map_mul, map_pow]
    have hx_le : w.val.valuation x ≤ 1 := (w.val.valuation_le_one_iff x).mpr hxw
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx_le)).trans_lt
      (hP_coeff_lt_w k (Finset.mem_range.mp hk))
  rw [map_one] at hlt1
  exact lt_irrefl _ hlt1

end CentralDegreeShift

end
end V4ELCDS
