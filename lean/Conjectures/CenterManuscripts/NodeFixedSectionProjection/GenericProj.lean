import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.BaseChange

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- If `v : Fin m → L'` is algebraically independent over `K` and every `v i` is algebraic
over `K(S)` for a finite set `S ⊆ L'`, then `m ≤ S.card`. -/
lemma card_le_of_algIndep_le_adjoin {L' : Type} [Field L'] [Algebra K L']
    {m : ℕ} {v : Fin m → L'} (hv : AlgebraicIndependent K v)
    (S : Finset L') (hS : ∀ i : Fin m, IsAlgebraic (adjoin K (S : Set L')) (v i)) :
    m ≤ S.card := by
  classical
  have htr_v : (m : Cardinal) ≤ Algebra.trdeg K L' := by
    have h1 := hv.lift_cardinalMk_le_trdeg
    simpa [Cardinal.mk_fintype, Fintype.card_fin] using h1
  let M : IntermediateField K L' := adjoin K (S : Set L')
  let N : IntermediateField K L' := adjoin K ((S : Set L') ∪ Set.range v)
  have hle_M : M ≤ N := adjoin.mono K _ _ Set.subset_union_left
  have htr_v_N : (m : Cardinal) ≤ Algebra.trdeg K N := by
    have hvN : AlgebraicIndependent K (fun i : Fin m => (⟨v i,
        subset_adjoin K _ (Or.inr ⟨i, rfl⟩)⟩ : N)) := by
      rw [algebraicIndependent_iff]
      intro p hp
      have hp' := congrArg N.val hp
      rw [map_zero] at hp'
      have hcomm : N.val.comp (aeval (fun i : Fin m => (⟨v i,
          subset_adjoin K _ (Or.inr ⟨i, rfl⟩)⟩ : N))) = aeval v := by
        apply MvPolynomial.algHom_ext; intro i; simp
      have hp'' : aeval v p = 0 := by
        rw [← DFunLike.congr_fun hcomm p, AlgHom.comp_apply]; exact hp'
      exact algebraicIndependent_iff.mp hv p hp''
    simpa [Cardinal.mk_fintype, Fintype.card_fin] using hvN.lift_cardinalMk_le_trdeg
  -- Every generator of N over K is algebraic over M, so N is algebraic over M.
  letI : Algebra M N := (IntermediateField.inclusion hle_M).toRingHom.toAlgebra
  haveI : IsScalarTower K M N :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext rfl
  have hN_alg : Algebra.IsAlgebraic M N := by
    refine ⟨fun x => ?_⟩
    have hx_sub : ∀ z : L', z ∈ adjoin K ((S : Set L') ∪ Set.range v) →
        IsAlgebraic M z := by
      let A : IntermediateField M L' := algebraicClosure M L'
      intro z hz
      have hle : adjoin K ((S : Set L') ∪ Set.range v) ≤ A.restrictScalars K := by
        rw [adjoin_le_iff]
        rintro w (hw | ⟨i, rfl⟩)
        · exact (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨w, subset_adjoin K _ hw⟩ : M)))
        · exact mem_algebraicClosure_iff.mpr (hS i)
      exact mem_algebraicClosure_iff.mp (hle hz)
    obtain ⟨p, hp0, hp⟩ := hx_sub x.val x.property
    refine ⟨p, hp0, Subtype.ext ?_⟩
    have hcomm : (N.val.toRingHom.comp (algebraMap M N)) = algebraMap M L' := by
      ext m; rfl
    change N.val (Polynomial.eval₂ (algebraMap M N) x p) = 0
    rw [show N.val (Polynomial.eval₂ (algebraMap M N) x p) =
      Polynomial.eval₂ (N.val.toRingHom.comp (algebraMap M N)) x.val p from
      Polynomial.hom_eval₂ p (algebraMap M N) N.val.toRingHom x, hcomm]
    exact hp
  have htr_eq : Algebra.trdeg K M = Algebra.trdeg K N :=
    (Algebra.trdeg_eq_of_isAlgebraic K M N).symm
  have htr_M_le : Algebra.trdeg K M ≤ (S.card : Cardinal) := by
    let sM : Set M := (fun x : S => (⟨x.val, subset_adjoin K _ x.property⟩ : M)) '' Set.univ
    let Fsub : IntermediateField K M := {
      carrier := {w : M | ∃ a b : Algebra.adjoin K sM, b.val ≠ 0 ∧ w * b.val = a.val}, add_mem' := fun {u v} ⟨a1, b1, hb1, h1⟩ ⟨a2, b2, hb2, h2⟩ =>
        ⟨a1 * b2 + a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, by
          change (u + v) * (b1.val * b2.val) = a1.val * b2.val + a2.val * b1.val
          linear_combination b2.val * h1 + b1.val * h2⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      mul_mem' := fun {u v} ⟨a1, b1, hb1, h1⟩ ⟨a2, b2, hb2, h2⟩ =>
        ⟨a1 * a2, b1 * b2, mul_ne_zero hb1 hb2, by
          change u * v * (b1.val * b2.val) = a1.val * a2.val
          calc u * v * (b1.val * b2.val) = (u * b1.val) * (v * b2.val) := by ring
            _ = a1.val * a2.val := by rw [h1, h2]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      inv_mem' := fun {u} ⟨a1, b1, hb1, h1⟩ => by
        by_cases ha0 : a1.val = 0
        · have hu0 : u = 0 := (mul_eq_zero.mp (h1.trans ha0)).resolve_right hb1
          exact ⟨0, 1, one_ne_zero, by simp [hu0]⟩
        · exact ⟨b1, a1, ha0, by
            have hu0 : u ≠ 0 := fun h0 => ha0 (by rw [← h1, h0, zero_mul])
            rw [inv_mul_eq_iff_eq_mul₀ hu0]; exact h1.symm⟩
      algebraMap_mem' := fun c => ⟨algebraMap K _ c, 1, one_ne_zero, by simp⟩
    }
    have hfrac : ∀ z : M, z ∈ Fsub := fun z => by
      have hle : adjoin K (S : Set L') ≤ IntermediateField.map M.val Fsub := by
        rw [adjoin_le_iff]; intro w hw
        exact ⟨⟨w, subset_adjoin K _ hw⟩,
          ⟨⟨⟨w, subset_adjoin K _ hw⟩, Algebra.subset_adjoin ⟨⟨w, hw⟩, trivial, rfl⟩⟩,
            1, one_ne_zero, by simp⟩, rfl⟩
      obtain ⟨y, hy, hye⟩ := hle z.property
      exact (Subtype.ext hye : y = z) ▸ hy
    haveI : Algebra.IsAlgebraic (Algebra.adjoin K sM) M := ⟨fun z => by
      obtain ⟨a1, b1, hb1, h1⟩ := hfrac z
      refine ⟨Polynomial.C b1 * Polynomial.X - Polynomial.C a1, fun h0 => by
        have hc := congrArg (fun p : Polynomial (Algebra.adjoin K sM) => p.coeff 1) h0
        simp [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc
        exact hb1 (congrArg Subtype.val hc), by
        change Polynomial.eval₂ (algebraMap (Algebra.adjoin K sM) M) z _ = 0
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
        linear_combination h1⟩⟩
    obtain ⟨T, hT_sub, hT_basis⟩ :=
      exists_isTranscendenceBasis_subset (R := K) (A := M) sM
    rw [← hT_basis.cardinalMk_eq_trdeg]
    calc Cardinal.mk T
        ≤ Cardinal.mk sM := Cardinal.mk_le_mk_of_subset hT_sub
      _ ≤ Cardinal.mk S := Cardinal.mk_image_le.trans (by simp)
      _ = (S.card : Cardinal) := by simp
  have hcard : (m : Cardinal) ≤ (S.card : Cardinal) := (htr_v_N.trans_eq htr_eq.symm).trans htr_M_le
  exact_mod_cast hcard

open Classical in
/-- If `c : Fin n → L'` is nonzero and `∑ c i * x i = 0`, some `x k` lies in `M(x_i : i ≠ k)`
whenever all `c i ∈ M`. -/
lemma elim_one {L' : Type} [Field L'] [Algebra K L'] {M : IntermediateField K L'}
    {n : ℕ} {c x : Fin n → L'} (hcM : ∀ i, c i ∈ M) (hc_ne : ∃ k, c k ≠ 0)
    (hsum : ∑ i : Fin n, c i * x i = 0) :
    ∃ k : Fin n, x k ∈ adjoin (M : Type) ((Finset.univ.erase k).image x : Set L') := by
  classical
  obtain ⟨k, hk⟩ := hc_ne
  refine ⟨k, ?_⟩
  have h1 := Finset.add_sum_erase Finset.univ (fun i => c i * x i) (Finset.mem_univ k)
  rw [hsum] at h1
  have hxk : x k = -(c k)⁻¹ * ∑ i ∈ Finset.univ.erase k, c i * x i := by
    have : c k * x k = -∑ i ∈ Finset.univ.erase k, c i * x i := eq_neg_of_add_eq_zero_left h1
    field_simp [hk]; linear_combination this
  let S := adjoin (M : Type) ((Finset.univ.erase k).image x : Set L')
  rw [hxk]
  have hc_mem (i : Fin n) : c i ∈ S := by
    change c i ∈ adjoin M _
    exact (S.algebraMap_mem (⟨c i, hcM i⟩ : M))
  refine S.mul_mem (S.neg_mem (S.inv_mem (hc_mem k))) (S.sum_mem fun i hi =>
    S.mul_mem (hc_mem i) (subset_adjoin M _ (Finset.mem_image_of_mem x hi)))

open Classical in
/-- If `c₁, c₂ : Fin n → M` are linearly independent over `M` and `∑ c₁ i * x i = ∑ c₂ i * x i = 0`,
then two distinct `x k₁, x k₂` lie in `M(x_i : i ≠ k₁, i ≠ k₂)`. -/
lemma elim_two {L' : Type} [Field L'] [Algebra K L'] {M : IntermediateField K L'}
    {n : ℕ} {c₁ c₂ x : Fin n → L'} (hc₁M : ∀ i, c₁ i ∈ M) (hc₂M : ∀ i, c₂ i ∈ M)
    (hc₁_ne : ∃ i, c₁ i ≠ 0) (hind : ∀ α : L', c₂ ≠ fun i => α * c₁ i)
    (hsum₁ : ∑ i : Fin n, c₁ i * x i = 0) (hsum₂ : ∑ i : Fin n, c₂ i * x i = 0) :
    ∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧
      let rest := ((Finset.univ.erase k₁).erase k₂).image x
      x k₁ ∈ adjoin (M : Type) (rest : Set L') ∧
      x k₂ ∈ adjoin (M : Type) (rest : Set L') := by
  classical
  obtain ⟨k₁, k₂, hdet⟩ : ∃ k₁ k₂ : Fin n, c₁ k₁ * c₂ k₂ - c₁ k₂ * c₂ k₁ ≠ 0 := by
    by_contra! hh
    obtain ⟨i₀, hi₀⟩ := hc₁_ne
    apply hind (c₂ i₀ / c₁ i₀)
    ext i
    have := sub_eq_zero.mp (hh i₀ i)
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]; linear_combination this
  have hne : k₁ ≠ k₂ := fun h => hdet (by subst h; ring)
  let rest : Finset (Fin n) := (Finset.univ.erase k₁).erase k₂
  let r₁ : L' := -∑ i ∈ rest, c₁ i * x i
  let r₂ : L' := -∑ i ∈ rest, c₂ i * x i
  have heq₁ : c₁ k₁ * x k₁ + c₁ k₂ * x k₂ = r₁ := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i => c₁ i * x i) (Finset.mem_univ k₁)
    have h2 := Finset.add_sum_erase (Finset.univ.erase k₁) (fun i => c₁ i * x i)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
    rw [← h2] at h1; rw [hsum₁] at h1; dsimp only [r₁, rest]; linear_combination h1
  have heq₂ : c₂ k₁ * x k₁ + c₂ k₂ * x k₂ = r₂ := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i => c₂ i * x i) (Finset.mem_univ k₁)
    have h2 := Finset.add_sum_erase (Finset.univ.erase k₁) (fun i => c₂ i * x i)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
    rw [← h2] at h1; rw [hsum₂] at h1; dsimp only [r₂, rest]; linear_combination h1
  let det := c₁ k₁ * c₂ k₂ - c₁ k₂ * c₂ k₁
  have hxk₁ : x k₁ = (c₂ k₂ * r₁ - c₁ k₂ * r₂) / det := by
    rw [eq_div_iff hdet]; linear_combination c₂ k₂ * heq₁ - c₁ k₂ * heq₂
  have hxk₂ : x k₂ = (c₁ k₁ * r₂ - c₂ k₁ * r₁) / det := by
    rw [eq_div_iff hdet]; linear_combination c₁ k₁ * heq₂ - c₂ k₁ * heq₁
  let S := adjoin (M : Type) (rest.image x : Set L')
  have hM₁ (i : Fin n) : c₁ i ∈ S := S.algebraMap_mem (⟨c₁ i, hc₁M i⟩ : M)
  have hM₂ (i : Fin n) : c₂ i ∈ S := S.algebraMap_mem (⟨c₂ i, hc₂M i⟩ : M)
  have hr₁ : r₁ ∈ S := S.neg_mem (S.sum_mem fun i hi =>
    S.mul_mem (hM₁ i) (subset_adjoin M _ (Finset.mem_image_of_mem x hi)))
  have hr₂ : r₂ ∈ S := S.neg_mem (S.sum_mem fun i hi =>
    S.mul_mem (hM₂ i) (subset_adjoin M _ (Finset.mem_image_of_mem x hi)))
  have hdet_mem : det ∈ S := S.sub_mem (S.mul_mem (hM₁ k₁) (hM₂ k₂)) (S.mul_mem (hM₁ k₂) (hM₂ k₁))
  exact ⟨k₁, k₂, hne,
    by rw [hxk₁]; exact S.div_mem (S.sub_mem (S.mul_mem (hM₂ k₂) hr₁) (S.mul_mem (hM₁ k₂) hr₂)) hdet_mem,
    by rw [hxk₂]; exact S.div_mem (S.sub_mem (S.mul_mem (hM₁ k₁) hr₂) (S.mul_mem (hM₂ k₁) hr₁)) hdet_mem⟩

/-- If `D - E` has degree ≥ 1 on a genus-1 curve, then `ℓ(D - E) = deg D - deg E`. -/
lemma ell_sub_eq_of_genus_one {L F : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Algebra L F] [IsFunctionField L F] (hg : genus L F = 1)
    {D E : Divisor L F} (hpos : 1 ≤ D.deg - E.deg) :
    (D - E).ell = D.deg - E.deg := by
  have hdeg : (D - E).deg = D.deg - E.deg := map_sub Divisor.deg D E
  have h := Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D - E) (by rw [hdeg, hg]; omega)
  rw [hdeg, hg] at h; omega

/-- If `deg D ≥ 2` on a genus-1 curve, there exists `f ∈ D.sections` with `P.ord f = -D P`. -/
lemma exists_in_sections_ord_eq {L F : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Algebra L F] [IsFunctionField L F] (hg : genus L F = 1)
    {D : Divisor L F} (hD : 2 ≤ D.deg) (P : Place L F) :
    ∃ f ∈ D.sections, P.ord f = -D P := by
  have h1 := ell_sub_eq_of_genus_one hg (D := D) (E := Finsupp.single P 1)
    (by rw [Divisor.deg_single, P.deg_eq_one]; simp; omega)
  have h0 : (D - Finsupp.single P 1).ell < D.ell := by
    have hD' := Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D) (by rw [hg]; omega)
    rw [hg] at hD'; rw [Divisor.deg_single, P.deg_eq_one] at h1
    omega
  have hle : (D - Finsupp.single P 1).sections ≤ D.sections := fun f hf Q => by
    have := hf Q; refine this.trans (exp_le_exp.mpr ?_)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    by_cases hQP : P = Q <;> simp [hQP]
  have hne : (D - Finsupp.single P 1).sections ≠ D.sections := fun he => by
    have := congrArg (fun S : Submodule L F => Module.finrank L S) he; exact h0.ne this
  obtain ⟨f, hfD, hfnot⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  refine ⟨f, hfD, ?_⟩
  have hf_ne : f ≠ 0 := fun hz => hfnot (by simp [hz])
  have hleP : P.1 f ≤ exp (D P) := hfD P
  have hgtP : exp (D P - 1) < P.1 f := by
    by_contra hle'; push Not at hle'; apply hfnot; intro Q
    by_cases hQP : P = Q
    · subst hQP; simpa using hle'
    · simpa [Finsupp.single_eq_of_ne (Ne.symm hQP)] using hfD Q
  rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hf_ne), exp_le_exp] at hleP
  rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hf_ne), exp_lt_exp] at hgtP
  change -(P.1 f).log = -D P; omega

/-- Helper: linear independence of evaluation functionals on a basis `gL` of `D_L.sections`
follows from `finrank (⋂ ker φ_j) = n - r`. -/
lemma finrank_ker_iInf_eq {L F : Type} [Field L] [Field F] [Algebra L F] {n : ℕ}
    {V : Submodule L F} (hV : Module.finrank L V = n) {g : Fin n → F}
    (hg_span : Submodule.span L (Set.range g) = V) (hg_li : LinearIndependent L g)
    {r : ℕ} (φ : Fin r → (V →ₗ[L] L))
    (hker : Module.finrank L ↥(⨅ j : Fin r, LinearMap.ker (φ j)) = n - r)
    (hr : r ≤ n) :
    ∀ c : Fin r → L, (∀ i : Fin n, ∑ j : Fin r, c j * φ j ⟨g i, hg_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩ = 0) →
      c = 0 := by
  letI : FiniteDimensional L V := Module.Finite.iff_fg.mpr (by
    rw [← hg_span]; exact Submodule.fg_span (Set.finite_range g))
  let Φ : V →ₗ[L] (Fin r → L) := LinearMap.pi φ
  have hker_eq : LinearMap.ker Φ = ⨅ j : Fin r, LinearMap.ker (φ j) := by
    ext v; simp [Φ, LinearMap.mem_ker, funext_iff]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hV, hker_eq, hker] at hrk
  have hrange_eq : Module.finrank L (LinearMap.range Φ) = r := by omega
  have hsurj : Function.Surjective Φ := by
    have : LinearMap.range Φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrange_eq, Module.finrank_pi, Fintype.card_fin])
    exact LinearMap.range_eq_top.mp this
  intro c hc
  funext j0
  obtain ⟨v, hv⟩ := hsurj (Pi.single j0 1)
  have hvm : v.val ∈ Submodule.span L (Set.range g) := hg_span.symm ▸ v.property
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hvm
  have hv_eq : v = ∑ i : Fin n, d i • (⟨g i, hg_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩ : V) :=
    Subtype.ext (by simpa using hd.symm)
  have hsum0 : ∑ j : Fin r, c j * Φ v j = 0 := by
    rw [hv_eq, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (d i * ·) (hc i)
    simp only [mul_zero, Finset.mul_sum] at this
    simpa [Φ, mul_left_comm, mul_comm, mul_assoc] using this
  rw [hv] at hsum0
  simpa [Pi.single_apply] using hsum0

/-- Helper: if `f ∈ L'⟮g₀, ..., g_{n-1}⟯` and `P` is a place with `P ∉ D.support` and
`P.ring.comap jL = ⊤`, then `evP : E_K →ₐ[K] L'` (`z ↦ P.value (jL z)`) is algebraic over
`K⟮evP (jK x₀)⟯` on all of `E_K`. -/
lemma isAlgebraic_evP_over_x0 {E_K L' E_L : Type}
    [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    [Field L'] [Algebra K L'] [Field E_L] [Algebra L' E_L] [Algebra E_K E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L)
    (hmK : IsPlaneModel fK x₀K x₁K)
    (evP : E_K →ₐ[K] L') (z : E_K) :
    IsAlgebraic (adjoin K ({evP x₀K} : Set L')) (evP z) := by
  haveI : FiniteDimensional K⟮x₀K⟯ E_K := hmK.finiteDimensional
  have hz_alg : IsAlgebraic K⟮x₀K⟯ z := Algebra.IsAlgebraic.isAlgebraic z
  obtain ⟨p, hp0, hp⟩ := hz_alg
  let M : IntermediateField K L' := adjoin K ({evP x₀K} : Set L')
  let φ : K⟮x₀K⟯ →ₐ[K] M :=
    { toFun := fun w => ⟨evP w.val, by
        obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K w.val).mp w.property
        have hpoly : ∀ q : Polynomial K, evP (Polynomial.aeval x₀K q) ∈ M := fun q => by
          induction q using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add]; exact M.add_mem ha hb
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, evP.commutes]
            exact M.mul_mem (IntermediateField.algebraMap_mem M c) (pow_mem (subset_adjoin K _ rfl) k)
        rw [show w.val = Polynomial.aeval x₀K r / Polynomial.aeval x₀K s from hrs, map_div₀]
        exact M.div_mem (hpoly r) (hpoly s)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (evP.commutes c) }
  refine ⟨p.map φ.toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff φ.toRingHom.injective).mpr hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap M L').comp φ.toRingHom = evP.toRingHom.comp (algebraMap K⟮x₀K⟯ E_K) := by
      ext w; rfl
    change Polynomial.eval₂ ((algebraMap M L').comp φ.toRingHom) (evP.toRingHom z) p = 0
    rw [hcomp, ← Polynomial.hom_eval₂ p (algebraMap K⟮x₀K⟯ E_K) evP.toRingHom z,
      show Polynomial.eval₂ (algebraMap K⟮x₀K⟯ E_K) z p = 0 from hp, map_zero]

/-- Linear independence of powers of `j x₁` over `L'⟮j x₀⟯` under a constant extension. -/
private lemma linearIndependent_baseChange_powers {k L' F E : Type}
    [Field k] [Field L'] [Algebra k L']
    [Field F] [Algebra k F] [IsFunctionField k F]
    [Field E] [Algebra L' E] [Algebra F E] [IsFunctionField L' E]
    (hExt : IsConstantExtension k F L' E)
    {f : MvPolynomial (Fin 2) k} {x₀ x₁ : F} (hm : IsPlaneModel f x₀ x₁) :
    LinearIndependent L'⟮algebraMap F E x₀⟯ (fun i : Fin (f.degreeOf 1) => algebraMap F E x₁ ^ i.val) := by
  classical
  letI : Algebra k E := ((algebraMap L' E).comp (algebraMap k L')).toAlgebra
  haveI : IsScalarTower k L' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c => (hExt.commutes c).symm
  let j := algebraMap F E
  let d := f.degreeOf 1
  have htr0 : Transcendental L' (j x₀) := hExt.transcendental hm.transcendental
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hex_pq : ∀ i : Fin d, ∃ p q : Polynomial L', q ≠ 0 ∧
      (c i : E) = Polynomial.aeval (j x₀) p / Polynomial.aeval (j x₀) q := fun i => by
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff L' (c i).val).mp (c i).property
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨0, 1, one_ne_zero, by simpa using hpq⟩
    · exact ⟨p, q, hq0, hpq⟩
  choose p q hq_ne hpq using hex_pq
  let Q : Polynomial L' := ∏ i : Fin d, q i
  let r (i : Fin d) : Polynomial L' := p i * ∏ k ∈ Finset.univ.erase i, q k
  have hr_sum : ∑ i : Fin d, Polynomial.aeval (j x₀) (r i) * j x₁ ^ i.val = 0 := by
    have := congrArg (Polynomial.aeval (j x₀) Q * ·) hc
    simp only [mul_zero, Finset.mul_sum, Algebra.smul_def] at this
    rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_
    change _ = Polynomial.aeval (j x₀) Q * ((c i : E) * j x₁ ^ i.val)
    rw [hpq i, ← mul_assoc]; congr 1
    have hsplit : Polynomial.aeval (j x₀) Q =
        Polynomial.aeval (j x₀) (q i) * Polynomial.aeval (j x₀) (∏ k ∈ Finset.univ.erase i, q k) := by
      dsimp only [Q]; rw [← map_mul, Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
    have hqi_ev : Polynomial.aeval (j x₀) (q i) ≠ 0 := fun hz =>
      hq_ne i (transcendental_iff_injective.mp htr0 (hz.trans (map_zero _).symm))
    rw [hsplit]; dsimp only [r]; rw [map_mul]; field_simp [hqi_ev]
  obtain ⟨ι, ⟨B⟩⟩ := Module.Basis.exists_basis k L'
  have hcoeff_zero : ∀ (i : Fin d) (m : ℕ), (r i).coeff m = 0 := by
    let S : Finset (Fin d × ℕ) := Finset.univ.biUnion fun i => (r i).support.image (i, ·)
    let M_idx : Finset ι := S.biUnion fun im => (B.repr ((r im.1).coeff im.2)).support
    let c_r (i : Fin d) (m : ℕ) (α : ι) : k := B.repr ((r i).coeff m) α
    have hrep : ∀ (i : Fin d) (m : ℕ), m ∈ (r i).support →
        (r i).coeff m = ∑ α ∈ M_idx, c_r i m α • B α := fun i m hm => by
      have hsub : (B.repr ((r i).coeff m)).support ⊆ M_idx := fun α hα =>
        Finset.mem_biUnion.mpr ⟨(i, m),
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩, hα⟩
      have h1 := (B.linearCombination_repr ((r i).coeff m)).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      rw [Finset.sum_subset hsub (fun α _ hna => by simp [Finsupp.notMem_support_iff.mp hna])] at h1
      exact h1
    have hdecomp : ∑ α ∈ M_idx, algebraMap L' E (B α) *
        j (∑ i : Fin d, Polynomial.aeval x₀ (∑ m ∈ (r i).support,
          Polynomial.C (c_r i m α) * Polynomial.X ^ m) * x₁ ^ i.val) = 0 := by
      rw [← hr_sum]
      have heq_r (i : Fin d) : Polynomial.aeval (j x₀) (r i) =
          ∑ α ∈ M_idx, algebraMap L' E (B α) *
            j (Polynomial.aeval x₀ (∑ m ∈ (r i).support,
              Polynomial.C (c_r i m α) * Polynomial.X ^ m)) := by
        conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (r i)]
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        calc ∑ m ∈ (r i).support, algebraMap L' E ((r i).coeff m) * j x₀ ^ m
            = ∑ m ∈ (r i).support,
                (∑ α ∈ M_idx, algebraMap L' E (c_r i m α • B α)) * j x₀ ^ m := by
                refine Finset.sum_congr rfl fun m hm => ?_
                rw [hrep i m hm, map_sum]
          _ = _ := by
                simp only [Finset.sum_mul, map_sum, map_mul, map_pow, Polynomial.aeval_C,
                  Polynomial.aeval_X, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
                rw [Algebra.smul_def, map_mul, hExt.commutes]; ring
      simp_rw [heq_r, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]; ring
    let μ := AlgHom.liftEquiv k L' F E (IsScalarTower.toAlgHom k F E)
    have hμ_inj : Function.Injective μ :=
      (RingHom.injective_iff_ker_eq_bot μ).2 (hExt.ker_liftEquiv L' (j := .id k F) fun _ _ => id)
    have htmul0 : ∑ α : M_idx, B α.val ⊗ₜ[k]
        (∑ i : Fin d, Polynomial.aeval x₀ (∑ m ∈ (r i).support,
          Polynomial.C (c_r i m α.val) * Polynomial.X ^ m) * x₁ ^ i.val) = 0 := by
      apply hμ_inj; rw [map_zero, map_sum]
      rw [← hdecomp, ← Finset.sum_attach M_idx]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [μ, Algebra.smul_def, c_r, j]
    have hcomp0 : ∀ α ∈ M_idx, ∑ i : Fin d, Polynomial.aeval x₀ (∑ m ∈ (r i).support,
        Polynomial.C (B.repr ((r i).coeff m) α) * Polynomial.X ^ m) * x₁ ^ i.val = 0 := by
      intro α hα
      let ψ : TensorProduct k L' F →ₗ[k] F :=
        (TensorProduct.lid k F).toLinearMap.comp ((B.coord α).rTensor F)
      have hψ := congrArg ψ htmul0
      rw [map_zero, map_sum] at hψ
      rw [← hψ, Finset.sum_eq_single (⟨α, hα⟩ : M_idx)]
      · simp [ψ, Module.Basis.coord_apply, B.repr_self, c_r]
      · intro β _ hne
        have hne' : β.val ≠ α := fun h => hne (Subtype.ext h)
        simp [ψ, Module.Basis.coord_apply, B.repr_self, hne']
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    intro i m
    by_cases hm_s : m ∈ (r i).support
    · have hzero_α : ∀ α ∈ M_idx, B.repr ((r i).coeff m) α = 0 := by
        intro α hα
        have hrel := hcomp0 α hα
        have hfin : Module.finrank k⟮x₀⟯ F = d := hm.finrank_eq_degreeOf
        have hp_li := Fintype.linearIndependent_iff.mp
          (hm.powers_independent.comp (finCongr hfin.symm) (Equiv.injective _))
        have hmem_s (i' : Fin d) : Polynomial.aeval x₀ (∑ m' ∈ (r i').support,
            Polynomial.C (B.repr ((r i').coeff m') α) * Polynomial.X ^ m') ∈ k⟮x₀⟯ := by
          rw [map_sum]
          refine (k⟮x₀⟯).sum_mem fun m' _ => ?_
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          exact (k⟮x₀⟯).mul_mem (IntermediateField.algebraMap_mem _ _)
            (pow_mem (IntermediateField.mem_adjoin_simple_self k x₀) m')
        have hci := hp_li (fun i' : Fin d => ⟨_, hmem_s i'⟩) (by
          simpa [Algebra.smul_def] using hrel) i
        have hpoly0 : ∑ m' ∈ (r i).support,
            Polynomial.C (B.repr ((r i).coeff m') α) * Polynomial.X ^ m' = 0 :=
          transcendental_iff_injective.mp hm.transcendental (by simpa using congrArg Subtype.val hci)
        have := congrArg (fun p : Polynomial k => p.coeff m) hpoly0
        rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at this
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
        rw [Finset.sum_eq_single m (fun b _ hbm => by simp [Ne.symm hbm]) (fun hn => (hn hm_s).elim)] at this
        simpa using this
      have hrep0 : B.repr ((r i).coeff m) = 0 := Finsupp.ext fun α => by
        by_cases hα : α ∈ M_idx
        · exact hzero_α α hα
        · exact Finsupp.notMem_support_iff.mp fun hmem =>
            hα (Finset.mem_biUnion.mpr ⟨(i, m), Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm_s⟩, hmem⟩)
      exact B.repr.map_eq_zero_iff.mp hrep0
    · exact Polynomial.notMem_support_iff.mp hm_s
  intro i
  have hri0 : r i = 0 := Polynomial.ext (hcoeff_zero i)
  have hpi0 : p i = 0 := (mul_eq_zero.mp hri0).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun k _ => hq_ne k)
  exact Subtype.ext (by change (c i : E) = 0; rw [hpq i, hpi0, map_zero, zero_div])

/-- Base change of a plane model along a constant extension preserves irreducibility. -/
lemma isPlaneModel_of_isConstantExtension {k L' F E : Type}
    [Field k] [Field L'] [Algebra k L']
    [Field F] [Algebra k F] [IsFunctionField k F]
    [Field E] [Algebra L' E] [Algebra F E] [IsFunctionField L' E]
    (hExt : IsConstantExtension k F L' E)
    {f : MvPolynomial (Fin 2) k} {x₀ x₁ : F} (hm : IsPlaneModel f x₀ x₁) :
    IsPlaneModel (MvPolynomial.map (algebraMap k L') f) (algebraMap F E x₀) (algebraMap F E x₁) := by
  classical
  letI : Algebra k E := ((algebraMap L' E).comp (algebraMap k L')).toAlgebra
  haveI : IsScalarTower k L' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c => (hExt.commutes c).symm
  let j := algebraMap F E
  let fL : MvPolynomial (Fin 2) L' := MvPolynomial.map (algebraMap k L') f
  let eK := (Polynomial.Bivariate.equivMvPolynomial k).symm
  let eL := (Polynomial.Bivariate.equivMvPolynomial L').symm
  let gK : Polynomial (Polynomial k) := eK f
  let gL : Polynomial (Polynomial L') := eL fL
  have hgL_eq : gL = gK.map (Polynomial.mapRingHom (algebraMap k L')) := by
    apply (Polynomial.Bivariate.equivMvPolynomial L').injective
    rw [AlgEquiv.apply_symm_apply]
    change MvPolynomial.map (algebraMap k L') f = _
    have hcomm : (Polynomial.Bivariate.equivMvPolynomial L').toRingHom.comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k L'))) =
        (MvPolynomial.map (algebraMap k L')).comp (Polynomial.Bivariate.equivMvPolynomial k).toRingHom := by
      refine Polynomial.ringHom_ext (fun q => ?_) (by simp [Polynomial.Bivariate.equivMvPolynomial])
      exact DFunLike.congr_fun (Polynomial.ringHom_ext
        (fun c => by simp [Polynomial.Bivariate.equivMvPolynomial])
        (by simp [Polynomial.Bivariate.equivMvPolynomial]) :
        ((Polynomial.Bivariate.equivMvPolynomial L').toRingHom.comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k L')))).comp Polynomial.C =
        ((MvPolynomial.map (algebraMap k L')).comp
          (Polynomial.Bivariate.equivMvPolynomial k).toRingHom).comp Polynomial.C) q
    have := DFunLike.congr_fun hcomm gK
    change MvPolynomial.map (algebraMap k L') f =
      Polynomial.Bivariate.equivMvPolynomial L' (Polynomial.map (Polynomial.mapRingHom (algebraMap k L')) gK)
    rw [show Polynomial.Bivariate.equivMvPolynomial L'
      (Polynomial.map (Polynomial.mapRingHom (algebraMap k L')) gK) =
      MvPolynomial.map (algebraMap k L') (Polynomial.Bivariate.equivMvPolynomial k gK) from this]
    congr 1; exact ((Polynomial.Bivariate.equivMvPolynomial k).apply_symm_apply f).symm
  have hgK_irr : Irreducible gK := hm.irreducible.map eK
  have hdeg_eq : f.degreeOf 1 = gK.natDegree := by
    have hcoeff : ∀ (p : Polynomial (Polynomial k)) (m : Fin 2 →₀ ℕ),
        (Polynomial.Bivariate.equivMvPolynomial k p).coeff m = (p.coeff (m 1)).coeff (m 0) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => intro m; simp [map_add, ha, hb]
      | monomial n q =>
        intro m
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show Polynomial.Bivariate.equivMvPolynomial k Polynomial.X = X 1 by
            simp [Polynomial.Bivariate.equivMvPolynomial],
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        induction q using Polynomial.induction_on' with
        | add a b ha hb =>
          simp only [map_add, add_mul, Polynomial.coeff_add]
          rw [show ∀ u v : MvPolynomial (Fin 2) k, (u + v).coeff m = u.coeff m + v.coeff m from
            fun u v => map_add (MvPolynomial.lcoeff k m) u v, ha, hb]
        | monomial r c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            show Polynomial.Bivariate.equivMvPolynomial k (Polynomial.C (Polynomial.C c)) = C c by
              simp [Polynomial.Bivariate.equivMvPolynomial],
            show Polynomial.Bivariate.equivMvPolynomial k (Polynomial.C Polynomial.X) = X 0 by
              simp [Polynomial.Bivariate.equivMvPolynomial]]
          have hmon : (C c * X 0 ^ r * X 1 ^ n : MvPolynomial (Fin 2) k) =
              monomial (Finsupp.single 0 r + Finsupp.single 1 n) c := by
            rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, mul_one,
              C_mul_monomial, mul_one]
          rw [hmon, coeff_monomial]
          by_cases h1 : n = m 1
          · by_cases h0 : r = m 0
            · have he : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 n = m := by
                ext i; fin_cases i <;> simp [h0, h1]
              rw [if_pos he, if_pos h1.symm, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos h0.symm, mul_one]
            · have hne : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 n ≠ m := fun he =>
                h0 (by simpa using congrArg (fun s => s 0) he)
              rw [if_neg hne, if_pos h1.symm, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm h0), mul_zero]
          · have hne : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 n ≠ m := fun he =>
              h1 (by simpa using congrArg (fun s => s 1) he)
            rw [if_neg hne, if_neg (Ne.symm h1), mul_zero, Polynomial.coeff_zero]
    have hfg : Polynomial.Bivariate.equivMvPolynomial k gK = f :=
      (Polynomial.Bivariate.equivMvPolynomial k).apply_symm_apply f
    apply le_antisymm
    · rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have hne : (gK.coeff (m 1)).coeff (m 0) ≠ 0 := by
        rw [← hcoeff, hfg]; exact MvPolynomial.mem_support_iff.mp hm
      exact Polynomial.le_natDegree_of_ne_zero (fun hz => hne (by simp [hz]))
    · by_cases hg0 : gK = 0
      · simp [hg0]
      · have hlc : gK.coeff gK.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
        obtain ⟨r, hr⟩ : ∃ r, (gK.coeff gK.natDegree).coeff r ≠ 0 := by
          by_contra! hh; exact hlc (Polynomial.ext fun r => by simpa using hh r)
        let m : Fin 2 →₀ ℕ := Finsupp.single 0 r + Finsupp.single 1 gK.natDegree
        have hm : m ∈ f.support := MvPolynomial.mem_support_iff.mpr (by
          rw [← hfg, hcoeff]; simpa [m] using hr)
        simpa [m] using le_degreeOf_of_mem_support 1 hm
  have hgL_prim : gL.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro p hp
    -- Show gcd of coeffs of gK is 1 (Bézout in PID k[X]), hence p ∣ 1.
    let I : Ideal (Polynomial k) := Ideal.span (Set.range fun i => gK.coeff i)
    have hI_top : I = ⊤ := by
      obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal I)
      have hr_dvd : ∀ i, r ∣ gK.coeff i := fun i => by
        have hm' : gK.coeff i ∈ I := Ideal.subset_span ⟨i, rfl⟩
        rw [hr, Ideal.mem_span_singleton] at hm'; exact hm'
      have hr_gK : Polynomial.C r ∣ gK := (Polynomial.C_dvd_iff_dvd_coeff r gK).mpr hr_dvd
      obtain ⟨q, hq⟩ := hr_gK
      rcases hgK_irr.isUnit_or_isUnit hq with hu | hq_u
      · have hr_u : IsUnit r := by
          obtain ⟨s, hs⟩ := hu.exists_right_inv
          have h0 := congrArg (fun p : Polynomial (Polynomial k) => p.coeff 0) hs
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_zero] at h0
          exact isUnit_iff_exists_inv.mpr ⟨s.coeff 0, h0⟩
        rw [hr, Ideal.span_singleton_eq_top]; exact hr_u
      · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_u
        have hg0 : gK.natDegree = 0 := by
          rw [hq, Polynomial.natDegree_mul (fun h0 => hgK_irr.ne_zero (by rw [hq, h0, zero_mul]))
            hq_u.ne_zero, Polynomial.natDegree_C, zero_add, hq0]
        exfalso; exact hm.toIsIrreducibleEquation.degreeOf_ne_zero (hdeg_eq.trans hg0)
    have h1 : (1 : Polynomial k) ∈ I := hI_top.symm ▸ trivial
    have hmap : (1 : Polynomial L') ∈ Ideal.map (Polynomial.mapRingHom (algebraMap k L')) I := by
      have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (algebraMap k L')) h1
      simpa using this
    rw [Ideal.map_span] at hmap
    have hp_dvd : p ∣ 1 := by
      have hle : Ideal.span (Polynomial.mapRingHom (algebraMap k L') '' Set.range fun i => gK.coeff i) ≤
          Ideal.span {p} := by
        rw [Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change _ ∈ Ideal.span {p}
        rw [Ideal.mem_span_singleton]
        have := (Polynomial.C_dvd_iff_dvd_coeff p gL).mp hp i
        simpa [hgL_eq, Polynomial.coeff_map] using this
      exact Ideal.mem_span_singleton.mp (hle hmap)
    exact isUnit_of_dvd_one hp_dvd
  -- Prove LinearIndependent L'⟮j x₀⟯ (fun i : Fin d => j x₁ ^ i.val) via helper lemma.
  let d := f.degreeOf 1
  have htr0 : Transcendental L' (j x₀) := hExt.transcendental hm.transcendental
  have hli : LinearIndependent L'⟮j x₀⟯ (fun i : Fin d => j x₁ ^ i.val) :=
    linearIndependent_baseChange_powers hExt hm
  -- Now finish via Gauss's lemma!
  let ι_L : Polynomial L' →+* L'⟮j x₀⟯ :=
    { toFun := fun p => ⟨Polynomial.aeval (j x₀) p, by
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add]; exact L'⟮j x₀⟯.add_mem ha hb
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X]
          exact L'⟮j x₀⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self L' (j x₀)) m)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  letI : Algebra (Polynomial L') L'⟮j x₀⟯ := ι_L.toAlgebra
  haveI : FaithfulSMul (Polynomial L') L'⟮j x₀⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab =>
      transcendental_iff_injective.mp htr0 (congrArg Subtype.val hab)
  haveI : IsFractionRing (Polynomial L') L'⟮j x₀⟯ :=
    IsFractionRing.of_field (Polynomial L') L'⟮j x₀⟯ fun w => by
      obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff L' w.val).mp w.property
      exact ⟨p, q, Subtype.ext hpq⟩
  have hgL_deg : gL.natDegree = d := by
    rw [hgL_eq, Polynomial.natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (algebraMap k L').injective)]
    exact hdeg_eq.symm
  have hgL_ev : Polynomial.aeval (j x₁) (gL.map (algebraMap (Polynomial L') L'⟮j x₀⟯)) = 0 := by
    letI : Algebra k E := ((algebraMap L' E).comp (algebraMap k L')).toAlgebra
    haveI : IsScalarTower k L' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h1 : aeval ![j x₀, j x₁] fL = 0 := by
      rw [show fL = MvPolynomial.map (algebraMap k L') f from rfl, aeval_map_algebraMap]
      have hcomm : (aeval ![j x₀, j x₁] : MvPolynomial (Fin 2) k →ₐ[k] E) =
          ({ toRingHom := j, commutes' := fun c => hExt.commutes c } : F →ₐ[k] E).comp
            (aeval ![x₀, x₁]) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
      rw [DFunLike.congr_fun hcomm f, AlgHom.comp_apply, hm.aeval_eq_zero, map_zero]
    rw [← h1, show fL = Polynomial.Bivariate.equivMvPolynomial L' gL from
      ((Polynomial.Bivariate.equivMvPolynomial L').apply_symm_apply fL).symm]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    induction gL using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        show Polynomial.Bivariate.equivMvPolynomial L' Polynomial.X = X 1 by
          simp [Polynomial.Bivariate.equivMvPolynomial], map_mul, map_pow, aeval_X]
      congr 1
      change Polynomial.aeval (j x₀) q = aeval ![j x₀, j x₁] (Polynomial.Bivariate.equivMvPolynomial L' (Polynomial.C q))
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [Polynomial.Bivariate.equivMvPolynomial]
  have hx1_int : IsIntegral L'⟮j x₀⟯ (j x₁) := by
    have hne : gL.map (algebraMap (Polynomial L') L'⟮j x₀⟯) ≠ 0 := by
      rw [Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)]
      intro h0; exact hm.toIsIrreducibleEquation.degreeOf_ne_zero
        (hgL_deg.symm.trans (by simp [h0]))
    exact (isAlgebraic_iff_isIntegral.mp ⟨_, hne, hgL_ev⟩)
  have hmin_ge : d ≤ (minpoly L'⟮j x₀⟯ (j x₁)).natDegree := by
    by_contra hlt; push Not at hlt
    have hdep : ¬ LinearIndependent L'⟮j x₀⟯ (fun i : Fin d => j x₁ ^ i.val) := by
      intro hli'
      have hsub := hli'.cardinal_le_rank
      have hrk : Module.finrank L'⟮j x₀⟯ L'⟮j x₀⟯⟮j x₁⟯ = (minpoly L'⟮j x₀⟯ (j x₁)).natDegree :=
        adjoin.finrank hx1_int
      have hli_sub : LinearIndependent L'⟮j x₀⟯ (fun i : Fin d =>
          (⟨j x₁ ^ i.val, pow_mem (IntermediateField.mem_adjoin_simple_self _ _) i.val⟩ : L'⟮j x₀⟯⟮j x₁⟯)) := by
        refine Fintype.linearIndependent_iff.mpr fun c hc =>
          Fintype.linearIndependent_iff.mp hli' c (by simpa using congrArg Subtype.val hc)
      haveI : FiniteDimensional L'⟮j x₀⟯ L'⟮j x₀⟯⟮j x₁⟯ :=
        IntermediateField.adjoin.finiteDimensional hx1_int
      have := hli_sub.fintype_card_le_finrank
      rw [Fintype.card_fin, hrk] at this; omega
    exact hdep hli
  have hgL_frac_irr : Irreducible (gL.map (algebraMap (Polynomial L') L'⟮j x₀⟯)) := by
    obtain ⟨q, hq⟩ := minpoly.dvd L'⟮j x₀⟯ (j x₁) hgL_ev
    have hdeg_f : (gL.map (algebraMap (Polynomial L') L'⟮j x₀⟯)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), hgL_deg]
    have hq_ne : q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hq
      have := congrArg Polynomial.natDegree hq
      rw [hdeg_f, Polynomial.natDegree_zero] at this
      exact hm.toIsIrreducibleEquation.degreeOf_ne_zero this
    have hq0 : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hdeg_f, Polynomial.natDegree_mul (minpoly.ne_zero hx1_int) hq_ne] at this
      omega
    have hqu : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0]
      exact (isUnit_iff_ne_zero.mpr (fun hz => hq_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, hz, map_zero]))).map Polynomial.C
    rw [hq]
    exact (irreducible_mul_isUnit hqu).mpr (minpoly.irreducible hx1_int)
  have hgL_irr : Irreducible gL :=
    (hgL_prim.irreducible_iff_irreducible_map_fraction_map (K := L'⟮j x₀⟯)).mpr hgL_frac_irr
  have hfL_irr : Irreducible fL := by
    rw [show fL = Polynomial.Bivariate.equivMvPolynomial L' gL from
      ((Polynomial.Bivariate.equivMvPolynomial L').apply_symm_apply fL).symm]
    exact hgL_irr.map (Polynomial.Bivariate.equivMvPolynomial L')
  refine ⟨⟨hfL_irr, htr0, ?_⟩, ?_⟩
  · letI : Algebra k E := ((algebraMap L' E).comp (algebraMap k L')).toAlgebra
    haveI : IsScalarTower k L' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    change aeval ![j x₀, j x₁] fL = 0
    rw [show fL = MvPolynomial.map (algebraMap k L') f from rfl, aeval_map_algebraMap]
    have hcomm : (aeval ![j x₀, j x₁] : MvPolynomial (Fin 2) k →ₐ[k] E) =
        ({ toRingHom := j, commutes' := fun c => hExt.commutes c } : F →ₐ[k] E).comp
          (aeval ![x₀, x₁]) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    rw [DFunLike.congr_fun hcomm f, AlgHom.comp_apply, hm.aeval_eq_zero, map_zero]
  · simpa [Set.image_pair] using hExt.adjoin_image_eq_top hm.adjoin_eq_top

/-- Helper: for a place `P : Place L' E_L` with `P.ring.comap jL = ⊤`, `P.ordForm (diff L' (jL x₀K)) = 0`. -/
lemma ordForm_diff_x0_eq_zero_of_comap_top {l : Input} (hl : one l)
    {F₀ E_K L' E_L : Type} [Field F₀] [Algebra ℚ F₀] [Field E_K] [Algebra K E_K] [Algebra F₀ E_K]
    [IsFunctionField K E_K] [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    (hExtL : IsConstantExtension K E_K L' E_L)
    {x₀ x₁ : F₀} (hmK : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    {P : Place L' E_L} (htop : P.ring.comap (algebraMap E_K E_L) = ⊤) :
    P.ordForm (diff L' (algebraMap E_K E_L (algebraMap F₀ E_K x₀))) = 0 := by
  let jL := algebraMap E_K E_L
  let x₀K := algebraMap F₀ E_K x₀
  let x₁K := algebraMap F₀ E_K x₁
  have hmem (z : E_K) : P.1 (jL z) ≤ 1 := by
    change z ∈ P.ring.comap jL; rw [htop]; trivial
  let evP : E_K →ₐ[K] L' := {
    toFun := fun z => P.value (jL z)
    map_one' := by simp
    map_mul' := fun a b => by rw [map_mul]; exact P.value_mul P.deg_eq_one (hmem a) (hmem b)
    map_zero' := by simp
    map_add' := fun a b => by rw [map_add]; exact map_add _ _ _
    commutes' := fun c => by rw [hExtL.commutes, P.value_algebraMap]
  }
  let fL : MvPolynomial (Fin 2) L' := MvPolynomial.map (algebraMap K L') (polyK l)
  have hmL : IsPlaneModel fL (jL x₀K) (jL x₁K) :=
    isPlaneModel_of_isConstantExtension hExtL hmK
  have hdeg0_ne : fL.degreeOf 0 ≠ 0 := by
    rw [degreeOf_map_eq_of_injective (algebraMap K L').injective, polyK_eq_map_polyQ,
      degreeOf_map_eq_of_injective (algebraMap ℚ K).injective]
    exact degreeOf_zero_ne_zero_of_one hl
  have htr0 : Transcendental K (evP x₀K) :=
    (isAlgebraic_algHom_iff evP evP.injective).not.mpr hmK.transcendental
  have hpd1_ne : eval ![evP x₀K, evP x₁K] (pderiv 1 fL) ≠ 0 := by
    have hpd1_K_ne : pderiv 1 (polyK l) ≠ 0 := by
      have hd1 : (polyK l).degreeOf 1 ≠ 0 := by
        rw [polyK_eq_map_polyQ, degreeOf_map_eq_of_injective (algebraMap ℚ K).injective]
        exact degreeOf_one_ne_zero_of_one hl
      obtain ⟨m, hm, hm1⟩ : ∃ m ∈ (polyK l).support, m 1 ≠ 0 := by
        by_contra! hh; exact hd1 (Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_eq_sup 1 _).le.trans
          (Finset.sup_le fun m hm => by simp [hh m hm])))
      intro h0
      let m' : Fin 2 →₀ ℕ := m - Finsupp.single (1 : Fin 2) 1
      have hc := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff m') h0
      have hzero : ((0 : MvPolynomial (Fin 2) K).coeff m') = 0 := by simp
      rw [coeff_pderiv, hzero] at hc
      have hadd : m' + Finsupp.single (1 : Fin 2) 1 = m := by
        ext i; fin_cases i
        · simp [m']
        · simp [m']; omega
      rw [hadd] at hc
      have : ((m' 1 : K) + 1) ≠ 0 := by exact_mod_cast (by omega : m' 1 + 1 ≠ 0)
      exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp hm) this
    have hndvd : ¬ polyK l ∣ pderiv 1 (polyK l) := by
      intro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun hz => hpd1_K_ne (by rw [hq, hz, mul_zero])
      have hd1 : (polyK l).degreeOf 1 ≠ 0 := by
        rw [polyK_eq_map_polyQ, degreeOf_map_eq_of_injective (algebraMap ℚ K).injective]
        exact degreeOf_one_ne_zero_of_one hl
      have hlt : (pderiv 1 (polyK l)).degreeOf 1 < (polyK l).degreeOf 1 := by
        have hsup : (pderiv 1 (polyK l)).degreeOf 1 ≤ (polyK l).degreeOf 1 - 1 := by
          rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm' => ?_
          have hcm : (polyK l).coeff (m + Finsupp.single 1 1) ≠ 0 := fun hz =>
            MvPolynomial.mem_support_iff.mp hm' (by rw [coeff_pderiv, hz, zero_mul])
          have hle' := le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hcm)
          simp at hle'; omega
        omega
      have heq := congrArg (MvPolynomial.degreeOf 1) hq
      rw [degreeOf_mul_eq hl.1.ne_zero hq0] at heq; omega
    have hz_ne : aeval ![x₀K, x₁K] (pderiv 1 (polyK l)) ≠ 0 := fun hz =>
      hndvd ((hmK.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp hz)
    have hev_ne : evP (aeval ![x₀K, x₁K] (pderiv 1 (polyK l))) ≠ 0 :=
      (map_ne_zero_iff _ evP.injective).mpr hz_ne
    have hpd_map : pderiv 1 fL = MvPolynomial.map (algebraMap K L') (pderiv 1 (polyK l)) := by
      dsimp only [fL]
      induction (polyK l) using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, pderiv_X, map_X]
        by_cases hki : k = 1 <;> simp [hki, pderiv_X]
    have hcomm : eval ![evP x₀K, evP x₁K] (pderiv 1 fL) =
        evP (aeval ![x₀K, x₁K] (pderiv 1 (polyK l))) := by
      rw [hpd_map, show eval ![evP x₀K, evP x₁K] (MvPolynomial.map (algebraMap K L') _) =
        aeval ![evP x₀K, evP x₁K] (MvPolynomial.map (algebraMap K L') _) from rfl,
        aeval_map_algebraMap]
      have : (aeval ![evP x₀K, evP x₁K] : MvPolynomial (Fin 2) K →ₐ[K] L') =
          evP.comp (aeval ![x₀K, x₁K]) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
      exact DFunLike.congr_fun this _
    rwa [hcomm]
  have hu0 : eval ![evP x₀K, evP x₁K] fL = 0 := by
    change aeval ![evP x₀K, evP x₁K] (MvPolynomial.map (algebraMap K L') (polyK l)) = 0
    rw [aeval_map_algebraMap]
    have : (aeval ![evP x₀K, evP x₁K] : MvPolynomial (Fin 2) K →ₐ[K] L') =
        evP.comp (aeval ![x₀K, x₁K]) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    rw [DFunLike.congr_fun this (polyK l), AlgHom.comp_apply, hmK.aeval_eq_zero, map_zero]
  obtain ⟨P', _, huniq, hunif⟩ :=
    smooth_point_unique_place hmL hdeg0_ne ![evP x₀K, evP x₁K] hu0 ⟨1, hpd1_ne⟩
  have hPP' : P = P' := huniq P ⟨
    (P.mem_fibre_iff).mpr ⟨hmem x₀K, rfl⟩, (P.mem_fibre_iff).mpr ⟨hmem x₁K, rfl⟩⟩
  have hord1 : P.ord (jL x₀K - algebraMap L' E_L (evP x₀K)) = 1 := by
    rw [hPP']; simpa using hunif 1 hpd1_ne
  rw [show diff L' (jL x₀K) = diff L' (jL x₀K - algebraMap L' E_L (evP x₀K)) by
    change KaehlerDifferential.D L' E_L (jL x₀K) = KaehlerDifferential.D L' E_L (jL x₀K - algebraMap L' E_L (evP x₀K))
    rw [map_sub,
      show KaehlerDifferential.D L' E_L (algebraMap L' E_L (evP x₀K)) = 0 from
        Derivation.map_algebraMap _ _, sub_zero]]
  exact P.ordForm_diff_of_ord_eq_one hord1

end Conjectures.CenterManuscripts.NodeAlg
