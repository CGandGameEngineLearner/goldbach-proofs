import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericProj

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- If `M` is algebraic over `K(S)` and `z ∈ M(T)` with `T ⊆ S`, then `z` is algebraic over `K(S)`. -/
lemma isAlgebraic_of_mem_adjoin_over {L' : Type} [Field L'] [Algebra K L']
    {S T : Set L'} (hTS : T ⊆ S) {M : IntermediateField K L'}
    (hM_alg : ∀ x ∈ M, IsAlgebraic (adjoin K S) x)
    {z : L'} (hz : z ∈ adjoin (M : Type) T) :
    IsAlgebraic (adjoin K S) z := by
  let KS := adjoin K S
  let A : IntermediateField KS L' := algebraicClosure KS L'
  have hM_le : (M : Set L') ⊆ (A : Set L') := fun x hx =>
    mem_algebraicClosure_iff.mpr (hM_alg x hx)
  have hT_le : T ⊆ (A : Set L') := fun x hx =>
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, subset_adjoin K S (hTS hx)⟩ : KS))
  let AM : Subfield L' := A.toSubfield
  let A_M : IntermediateField M L' := { AM with algebraMap_mem' := fun x => hM_le x.property }
  have hsub : ∀ w ∈ adjoin (M : Type) T, w ∈ AM := fun w hw =>
    (adjoin_le_iff.mpr hT_le : adjoin M T ≤ A_M) hw
  exact mem_algebraicClosure_iff.mp (hsub z hz)

/-- Clean helper combining `no_double_elim_one`, `no_vert_tangent`, `no_tacnode_A`, `no_triple`. -/
lemma contradiction_of_elim_cards {L' : Type} [Field L'] [Algebra K L'] {n : ℕ}
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    {S : Finset L'} (hS_card : S.card < 2 * n)
    (ha_alg : ∀ i : Fin n, IsAlgebraic (adjoin K (S : Set L')) (a i))
    (hb_alg : ∀ i : Fin n, IsAlgebraic (adjoin K (S : Set L')) (b i)) : False := by
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (by omega : 2 * n = n + n)).trans finSumFinEquiv.symm
  have hv_all : AlgebraicIndependent K (Sum.elim a b ∘ e) := hab_ind.comp e e.injective
  have hle := card_le_of_algIndep_le_adjoin hv_all S fun j => by
    change IsAlgebraic _ (Sum.elim a b (e j))
    rcases e j with i | i
    · exact ha_alg i
    · exact hb_alg i
  omega


/-- Helper for `tacnode_subcase_B_contra`: `v₂ = α v₀ + β v₁` forces `n = 4`. -/
private lemma tacnode_B_n_eq_four {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {x₀K : E_K} (hgenL : genus L' E_L = 1) {n : ℕ} (hn4 : 4 ≤ n)
    {g dg : Fin n → E_K} {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    (hdiff_s : ∀ y : Fin n → L',
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (dg i)) • diff L' (algebraMap E_K E_L x₀K))
    (P₁ P₂ : Place L' E_L) (hne : P₁ ≠ P₂)
    (htop1 : P₁.ring.comap (algebraMap E_K E_L) = ⊤)
    (htop2 : P₂.ring.comap (algebraMap E_K E_L) = ⊤)
    (hD1 : D_L P₁ = 0) (hD2 : D_L P₂ = 0)
    (evP₁ evP₂ : E_K →ₐ[K] L')
    (hev1 : ∀ z, evP₁ z = P₁.value (algebraMap E_K E_L z))
    (hev2 : ∀ z, evP₂ z = P₂.value (algebraMap E_K E_L z))
    (hval1 : ∀ y : Fin n → L', P₁.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
      ∑ i, evP₁ (g i) * y i)
    (hval2 : ∀ y : Fin n → L', P₂.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
      ∑ i, evP₂ (g i) * y i)
    (hmem_D2_1 : ∀ (f : E_L), f ∈ D_L.sections → ∀ (df : E_L),
      diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P₁ 2).sections ↔ P₁.value f = 0 ∧ P₁.value df = 0))
    (hmem_D2_2 : ∀ (f : E_L), f ∈ D_L.sections → ∀ (df : E_L),
      diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P₂ 2).sections ↔ P₂.value f = 0 ∧ P₂.value df = 0))
    (α β : L')
    (hv2_eq : (fun i => evP₂ (dg i)) = fun i => α * (evP₁ (g i) - evP₂ (g i)) + β * evP₁ (dg i)) :
    n = 4 := by
  classical
  let jL := algebraMap E_K E_L
  let gL : Fin n → E_L := fun i => jL (g i)
  let v0 : Fin n → L' := fun i => evP₁ (g i) - evP₂ (g i)
  let v1 : Fin n → L' := fun i => evP₁ (dg i)
  let v2 : Fin n → L' := fun i => evP₂ (dg i)
  by_contra hn_ne4
  have hn5 : 5 ≤ n := by omega
  have e1 := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := Finsupp.single P₁ 2 + Finsupp.single P₂ 1)
    (by rw [hDL_deg]; simp [P₁.deg_eq_one, P₂.deg_eq_one]; omega)
  have e2 := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := Finsupp.single P₁ 2 + Finsupp.single P₂ 2)
    (by rw [hDL_deg]; simp [P₁.deg_eq_one, P₂.deg_eq_one]; omega)
  obtain ⟨f, hf1, hf2⟩ : ∃ f ∈ (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 1)).sections,
      f ∉ (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 2)).sections := by
    by_contra! hh
    have hle : (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 1)).ell ≤
        (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 2)).ell := Submodule.finrank_mono hh
    simp [hDL_deg, P₁.deg_eq_one, P₂.deg_eq_one] at e1 e2; omega
  have hfD : f ∈ D_L.sections := fun R => (hf1 R).trans (exp_le_exp.mpr (by
    simp only [Finsupp.sub_apply, Finsupp.add_apply]
    have h1_nn : 0 ≤ (Finsupp.single P₁ (2 : ℤ)) R := by by_cases h : R = P₁ <;> simp [h]
    have h2_nn : 0 ≤ (Finsupp.single P₂ (1 : ℤ)) R := by by_cases h : R = P₂ <;> simp [h]
    omega))
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hgL_span.symm ▸ hfD)
  have hf_eq : f = ∑ i, algebraMap L' E_L (r i) * gL i := by simpa [Algebra.smul_def] using hr.symm
  have hdf_eq : diff L' f = (∑ i, algebraMap L' E_L (r i) * jL (dg i)) • diff L' (jL x₀K) := by
    rw [hf_eq]; exact hdiff_s r
  have hf1_d2 : f ∈ (D_L - Finsupp.single P₁ 2).sections := fun R => by
    by_cases hR : R = P₁
    · rw [hR]; have := hf1 P₁; simpa [hD1, hne] using this
    · refine (hf1 R).trans (exp_le_exp.mpr ?_)
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hR)]
      have h2_nn : 0 ≤ (Finsupp.single P₂ (1 : ℤ)) R := by by_cases h : R = P₂ <;> simp [h]
      omega
  have ⟨hf1v, hdv1⟩ := (hmem_D2_1 f hfD _ hdf_eq).mp hf1_d2
  have hf2v : P₂.value f = 0 := P₂.value_eq_zero ((by
    have h := hf1 P₂
    rw [Finsupp.sub_apply, Finsupp.add_apply, hD2, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.single_eq_same] at h
    exact h : P₂.1 f ≤ exp (0 - (0 + 1))).trans_lt
    (by rw [← exp_zero, exp_lt_exp]; omega))
  have hv0r : ∑ i, v0 i * r i = 0 := by
    dsimp only [v0]; simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← hval1 r, ← hval2 r, ← hf_eq, hf1v, hf2v, sub_self]
  have hv1r : ∑ i, v1 i * r i = 0 := by
    rw [← hdv1, map_sum]; refine Finset.sum_congr rfl fun i _ => by
      rw [P₁.value_mul P₁.deg_eq_one (P₁.algebraMap_mem_ring _)
        (by change dg i ∈ P₁.ring.comap jL; rw [htop1]; trivial), P₁.value_algebraMap, mul_comm, ← hev1 (dg i)]
  have hdv2 : P₂.value (∑ i, algebraMap L' E_L (r i) * jL (dg i)) = 0 := by
    rw [map_sum]
    have : ∑ i, P₂.value (algebraMap L' E_L (r i) * jL (dg i)) = ∑ i, v2 i * r i :=
      Finset.sum_congr rfl fun i _ => by
        rw [P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _)
          (by change dg i ∈ P₂.ring.comap jL; rw [htop2]; trivial), P₂.value_algebraMap, mul_comm, ← hev2 (dg i)]
    rw [this, show ∑ i, v2 i * r i = ∑ i, (α * v0 i + β * v1 i) * r i from
      Finset.sum_congr rfl fun i _ => congrArg (· * r i) (congrFun hv2_eq i)]
    simp_rw [show ∀ i, (α * v0 i + β * v1 i) * r i = α * (v0 i * r i) + β * (v1 i * r i) by intro i; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hv0r, hv1r, mul_zero, add_zero]
  have hf2_d2 := (hmem_D2_2 f hfD _ hdf_eq).mpr ⟨hf2v, hdv2⟩
  apply hf2; intro R
  by_cases hR : R = P₂
  · rw [hR]; have := hf2_d2 P₂; simpa [hD2, hne.symm] using this
  · have h := hf1 R
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hR] at h
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hR]
    exact h

/-- Helper for `tacnode_subcase_B_contra`: given `r₁, r₂ ∈ ker Φ` linearly independent over `L'`,
produce `h₁, h₂` spanning `L(D_L - 2 P₁)` with `P₂.value (h₁ * dh₂ - h₂ * dh₁) = 0`. -/
private lemma tacnode_B_wronskian_zero {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {x₀K : E_K} (hgenL : genus L' E_L = 1) {n : ℕ} (hn_eq4 : n = 4)
    {g dg : Fin n → E_K} {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_li : LinearIndependent L' (fun i => algebraMap E_K E_L (g i)))
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    (hdiff_s : ∀ y : Fin n → L',
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (dg i)) • diff L' (algebraMap E_K E_L x₀K))
    (P₁ P₂ : Place L' E_L) (hne : P₁ ≠ P₂)
    (htop1 : P₁.ring.comap (algebraMap E_K E_L) = ⊤)
    (htop2 : P₂.ring.comap (algebraMap E_K E_L) = ⊤)
    (hD1 : D_L P₁ = 0) (hD2 : D_L P₂ = 0)
    (evP₁ evP₂ : E_K →ₐ[K] L')
    (hev1 : ∀ z, evP₁ z = P₁.value (algebraMap E_K E_L z))
    (hev2 : ∀ z, evP₂ z = P₂.value (algebraMap E_K E_L z))
    (hval1 : ∀ y : Fin n → L', P₁.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
      ∑ i, evP₁ (g i) * y i)
    (hval2 : ∀ y : Fin n → L', P₂.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
      ∑ i, evP₂ (g i) * y i)
    (hmem_D2_1 : ∀ (f : E_L), f ∈ D_L.sections → ∀ (df : E_L),
      diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P₁ 2).sections ↔ P₁.value f = 0 ∧ P₁.value df = 0))
    (α β : L')
    (hv2_eq : (fun i => evP₂ (dg i)) = fun i => α * (evP₁ (g i) - evP₂ (g i)) + β * evP₁ (dg i))
    (r₁ r₂ : Fin n → L')
    (hr1_g : ∑ i, evP₁ (g i) * r₁ i = 0) (hr1_dg : ∑ i, evP₁ (dg i) * r₁ i = 0)
    (hr2_g : ∑ i, evP₁ (g i) * r₂ i = 0) (hr2_dg : ∑ i, evP₁ (dg i) * r₂ i = 0)
    (hli_r : ∀ c₁ c₂ : L', (∀ i : Fin n, c₁ * r₁ i + c₂ * r₂ i = 0) → c₁ = 0 ∧ c₂ = 0) :
    let jL := algebraMap E_K E_L
    let h₁ : E_L := ∑ i, algebraMap L' E_L (r₁ i) * jL (g i)
    let h₂ : E_L := ∑ i, algebraMap L' E_L (r₂ i) * jL (g i)
    let dh₁ : E_L := ∑ i, algebraMap L' E_L (r₁ i) * jL (dg i)
    let dh₂ : E_L := ∑ i, algebraMap L' E_L (r₂ i) * jL (dg i)
    LinearIndependent L' ![h₁, h₂] ∧ P₂.value (h₁ * dh₂ - h₂ * dh₁) = 0 := by
  classical
  let jL := algebraMap E_K E_L
  let gL : Fin n → E_L := fun i => jL (g i)
  let v0 : Fin n → L' := fun i => evP₁ (g i) - evP₂ (g i)
  let v1 : Fin n → L' := fun i => evP₁ (dg i)
  let v2 : Fin n → L' := fun i => evP₂ (dg i)
  let h₁ : E_L := ∑ i, algebraMap L' E_L (r₁ i) * gL i
  let h₂ : E_L := ∑ i, algebraMap L' E_L (r₂ i) * gL i
  let dh₁ : E_L := ∑ i, algebraMap L' E_L (r₁ i) * jL (dg i)
  let dh₂ : E_L := ∑ i, algebraMap L' E_L (r₂ i) * jL (dg i)
  have hhD (r : Fin n → L') : (∑ i, algebraMap L' E_L (r i) * gL i) ∈ D_L.sections :=
    D_L.sections.sum_mem fun i _ => by
      simpa [Algebra.smul_def] using D_L.sections.smul_mem (r i) (hgL_span ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hval_dg (P : Place L' E_L) (htop : P.ring.comap jL = ⊤) (ev : E_K →ₐ[K] L')
      (hev : ∀ z, ev z = P.value (jL z)) (r : Fin n → L') :
      P.value (∑ i, algebraMap L' E_L (r i) * jL (dg i)) = ∑ i, ev (dg i) * r i := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.value_mul P.deg_eq_one (P.algebraMap_mem_ring _)
      (by change dg i ∈ P.ring.comap jL; rw [htop]; trivial),
      P.value_algebraMap, mul_comm, ← hev (dg i)]
  have hh1_D : h₁ ∈ D_L.sections := hhD r₁
  have hh2_D : h₂ ∈ D_L.sections := hhD r₂
  have hh1_D2 : h₁ ∈ (D_L - Finsupp.single P₁ 2).sections :=
    (hmem_D2_1 h₁ hh1_D dh₁ (hdiff_s _)).mpr ⟨(hval1 r₁).trans hr1_g,
      (hval_dg P₁ htop1 evP₁ hev1 r₁).trans hr1_dg⟩
  have hh2_D2 : h₂ ∈ (D_L - Finsupp.single P₁ 2).sections :=
    (hmem_D2_1 h₂ hh2_D dh₂ (hdiff_s _)).mpr ⟨(hval1 r₂).trans hr2_g,
      (hval_dg P₁ htop1 evP₁ hev1 r₂).trans hr2_dg⟩
  have hh_li : LinearIndependent L' ![h₁, h₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : ∑ i, algebraMap L' E_L (c 0 * r₁ i + c 1 * r₂ i) * gL i = 0 := by
      have h0 : c 0 • h₁ + c 1 • h₂ = 0 := by simpa [Fin.sum_univ_two] using hc
      rw [← h0]; dsimp only [h₁, h₂]
      simp_rw [Algebra.smul_def, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_mul, map_mul]; ring
    have hcoef : ∀ i, c 0 * r₁ i + c 1 * r₂ i = 0 := fun i =>
      (Fintype.linearIndependent_iff.mp hgL_li) (fun i => c 0 * r₁ i + c 1 * r₂ i)
        (by simpa [Algebra.smul_def] using hsum) i
    obtain ⟨hc0, hc1⟩ := hli_r (c 0) (c 1) hcoef
    intro k; fin_cases k <;> assumption
  have hh_span : Submodule.span L' (Set.range ![h₁, h₂]) = (D_L - Finsupp.single P₁ 2).sections := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption
    · rw [finrank_span_eq_card hh_li, Fintype.card_fin]
      have h := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := Finsupp.single P₁ 2)
        (by rw [hDL_deg]; simp [P₁.deg_eq_one]; omega)
      simp [hDL_deg, hn_eq4, P₁.deg_eq_one] at h; exact_mod_cast h.symm
  have hf_ex : ∃ f ∈ (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 1)).sections, f ≠ 0 := by
    have h := ell_sub_eq_of_genus_one hgenL (D := D_L) (E := Finsupp.single P₁ 2 + Finsupp.single P₂ 1)
      (by rw [hDL_deg]; simp [P₁.deg_eq_one, P₂.deg_eq_one]; omega)
    simp [hDL_deg, hn_eq4, P₁.deg_eq_one, P₂.deg_eq_one] at h
    haveI : Nontrivial (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 1)).sections :=
      Module.nontrivial_of_finrank_pos (by change 0 < (D_L - _).ell; omega)
    obtain ⟨⟨f, hf⟩, hne0⟩ := exists_ne (0 : (D_L - (Finsupp.single P₁ 2 + Finsupp.single P₂ 1)).sections)
    exact ⟨f, hf, fun h0 => hne0 (Subtype.ext h0)⟩
  obtain ⟨f, hf_mem, hf_ne⟩ := hf_ex
  have hf_D2 : f ∈ (D_L - Finsupp.single P₁ 2).sections := fun R => (hf_mem R).trans (exp_le_exp.mpr (by
    simp only [Finsupp.sub_apply, Finsupp.add_apply]
    have h2_nn : 0 ≤ (Finsupp.single P₂ (1 : ℤ)) R := by by_cases h : R = P₂ <;> simp [h]
    omega))
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun L').mp (hh_span.symm ▸ hf_D2)
  have hc_nz : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra! hh; apply hf_ne; rw [← hc_eq, Fin.sum_univ_two, hh.1, hh.2]; simp
  let s : Fin n → L' := fun i => c 0 * r₁ i + c 1 * r₂ i
  have hf_s : f = ∑ i, algebraMap L' E_L (s i) * gL i := by
    rw [← hc_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    dsimp only [h₁, h₂, s]
    simp_rw [Algebra.smul_def, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_mul, map_mul]; ring
  have hf2v : P₂.value f = 0 := P₂.value_eq_zero ((by
    have h := hf_mem P₂
    rw [Finsupp.sub_apply, Finsupp.add_apply, hD2, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.single_eq_same] at h
    exact h : P₂.1 f ≤ exp (0 - (0 + 1))).trans_lt
    (by rw [← exp_zero, exp_lt_exp]; omega))
  have hdv2_s : P₂.value (c 0 • dh₁ + c 1 • dh₂) = 0 := by
    have hsum_dh : c 0 • dh₁ + c 1 • dh₂ = ∑ i, algebraMap L' E_L (s i) * jL (dg i) := by
      dsimp only [dh₁, dh₂, s]
      simp_rw [Algebra.smul_def, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_mul, map_mul]; ring
    have hfD : f ∈ D_L.sections := fun R => (hf_D2 R).trans (exp_le_exp.mpr (by
      simp only [Finsupp.sub_apply]
      have h1_nn : 0 ≤ (Finsupp.single P₁ (2 : ℤ)) R := by by_cases h : R = P₁ <;> simp [h]
      omega))
    have hdf_eq : diff L' f = (∑ i, algebraMap L' E_L (s i) * jL (dg i)) • diff L' (jL x₀K) := by
      rw [hf_s]; exact hdiff_s s
    have ⟨hf1v, hdv1⟩ := (hmem_D2_1 f hfD _ hdf_eq).mp hf_D2
    have hv0s : ∑ i, v0 i * s i = 0 := by
      dsimp only [v0]; simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← hval1 s, ← hval2 s, ← hf_s, hf1v, hf2v, sub_self]
    have hv1s : ∑ i, v1 i * s i = 0 := (hval_dg P₁ htop1 evP₁ hev1 s).symm.trans hdv1
    rw [hsum_dh, hval_dg P₂ htop2 evP₂ hev2 s,
      show ∑ i, v2 i * s i = ∑ i, (α * v0 i + β * v1 i) * s i from
        Finset.sum_congr rfl fun i _ => congrArg (· * s i) (congrFun hv2_eq i)]
    simp_rw [show ∀ i, (α * v0 i + β * v1 i) * s i = α * (v0 i * s i) + β * (v1 i * s i) by intro i; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hv0s, hv1s, mul_zero, add_zero]
  have hreg_h1 : P₂.1 h₁ ≤ 1 := by have h := hh1_D P₂; rwa [hD2, exp_zero] at h
  have hreg_h2 : P₂.1 h₂ ≤ 1 := by have h := hh2_D P₂; rwa [hD2, exp_zero] at h
  have hreg_dg (r : Fin n → L') : P₂.1 (∑ i, algebraMap L' E_L (r i) * jL (dg i)) ≤ 1 :=
    P₂.1.map_sum_le fun i _ => by
      rw [map_mul]; exact (mul_le_mul' (P₂.algebraMap_mem_ring _)
        (by change dg i ∈ P₂.ring.comap jL; rw [htop2]; trivial)).trans_eq (mul_one 1)
  have hreg_dh1 : P₂.1 dh₁ ≤ 1 := hreg_dg r₁
  have hreg_dh2 : P₂.1 dh₂ ≤ 1 := hreg_dg r₂
  refine ⟨hh_li, ?_⟩
  have eq1 : c 0 * P₂.value h₁ + c 1 * P₂.value h₂ = 0 := by
    have hv := hf2v
    rw [← hc_eq, Fin.sum_univ_two] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hv
    rw [map_add, Algebra.smul_def, Algebra.smul_def,
      P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _) hreg_h1,
      P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _) hreg_h2,
      P₂.value_algebraMap, P₂.value_algebraMap] at hv
    exact hv
  have eq2 : c 0 * P₂.value dh₁ + c 1 * P₂.value dh₂ = 0 := by
    rw [map_add, Algebra.smul_def, Algebra.smul_def,
      P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _) hreg_dh1,
      P₂.value_mul P₂.deg_eq_one (P₂.algebraMap_mem_ring _) hreg_dh2,
      P₂.value_algebraMap, P₂.value_algebraMap] at hdv2_s
    exact hdv2_s
  rw [map_sub, P₂.value_mul P₂.deg_eq_one hreg_h1 hreg_dh2, P₂.value_mul P₂.deg_eq_one hreg_h2 hreg_dh1]
  rcases hc_nz with hc0 | hc1
  · have : c 0 * (P₂.value h₁ * P₂.value dh₂ - P₂.value h₂ * P₂.value dh₁) = 0 := by
      linear_combination P₂.value dh₂ * eq1 - P₂.value h₂ * eq2
    exact (mul_eq_zero.mp this).resolve_left hc0
  · have : c 1 * (P₂.value h₁ * P₂.value dh₂ - P₂.value h₂ * P₂.value dh₁) = 0 := by
      linear_combination P₂.value h₁ * eq2 - P₂.value dh₁ * eq1
    exact (mul_eq_zero.mp this).resolve_left hc1

private lemma tacnode_B_hφ_ne {L' : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    {E_L : Type} [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    {h₁ h₂ dh₁ dh₂ t₀ : E_L}
    (hh_li : LinearIndependent L' ![h₁, h₂])
    (hd1 : diff L' h₁ = dh₁ • diff L' t₀) (hd2 : diff L' h₂ = dh₂ • diff L' t₀) :
    h₁ * dh₂ - h₂ * dh₁ ≠ 0 := by
  intro h0
  have hh1_ne : h₁ ≠ 0 := fun hz => by
    have := (Fintype.linearIndependent_iff.mp hh_li) ![1, 0] (by simp [Fin.sum_univ_two, hz]) 0
    norm_num at this
  have hd_quot : diff L' (h₂ / h₁) = 0 := by
    have h1 := congrArg (diff L') (div_mul_cancel₀ h₂ hh1_ne)
    change KaehlerDifferential.D L' E_L ((h₂ / h₁) * h₁) = KaehlerDifferential.D L' E_L h₂ at h1
    rw [Derivation.leibniz] at h1
    have hq : h₁ • diff L' (h₂ / h₁) = ((h₁ * dh₂ - h₂ * dh₁) / h₁) • diff L' t₀ := by
      rw [sub_div, mul_div_cancel_left₀ _ hh1_ne, sub_smul, ← hd2,
        show (h₂ * dh₁ / h₁) • diff L' t₀ = (h₂ / h₁) • (dh₁ • diff L' t₀) by
          rw [smul_smul, div_mul_eq_mul_div], ← hd1]
      have h1' : h₁ • diff L' (h₂ / h₁) + (h₂ / h₁) • diff L' h₁ = diff L' h₂ := by
        rw [add_comm]; exact h1
      exact eq_sub_of_add_eq h1'
    rw [h0, zero_div, zero_smul] at hq
    exact (smul_eq_zero.mp hq).resolve_left hh1_ne
  have halg : IsAlgebraic L' (h₂ / h₁) := by
    by_contra hnt; exact (show Transcendental L' (h₂ / h₁) from hnt).diff_ne_zero hd_quot
  obtain ⟨c0, hc0⟩ : ∃ c0 : L', algebraMap L' E_L c0 = h₂ / h₁ := by
    let mp := minpoly L' (h₂ / h₁)
    have hdeg_pos : mp.degree ≠ 0 := (minpoly.natDegree_pos halg.isIntegral).ne' |> fun h => by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero halg.isIntegral)]; exact_mod_cast h
    obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_root mp hdeg_pos
    have hdvd : Polynomial.X - Polynomial.C c0 ∣ mp := Polynomial.dvd_iff_isRoot.mpr hc0
    have hirr : Irreducible mp := minpoly.irreducible halg.isIntegral
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left (by
      intro hu1; have := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [Polynomial.natDegree_X_sub_C] at this; omega)
    have h0' : (Polynomial.X - Polynomial.C c0).eval₂ (algebraMap L' E_L) (h₂ / h₁) = 0 := by
      have hmp0 : mp.eval₂ (algebraMap L' E_L) (h₂ / h₁) = 0 := minpoly.aeval L' (h₂ / h₁)
      rw [hu, Polynomial.eval₂_mul] at hmp0
      exact (mul_eq_zero.mp hmp0).resolve_right (by
        obtain ⟨a, ha0, ha⟩ := Polynomial.isUnit_iff.mp hu_unit
        rw [← ha, Polynomial.eval₂_C]
        exact (map_ne_zero_iff _ (algebraMap L' E_L).injective).mpr ha0.ne_zero)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at h0'
    exact ⟨c0, (sub_eq_zero.mp h0').symm⟩
  have hrel : c0 • h₁ + (-1 : L') • h₂ = 0 := by
    have : h₂ = c0 • h₁ := by rw [Algebra.smul_def, hc0, div_mul_cancel₀ _ hh1_ne]
    rw [this]; simp
  have := (Fintype.linearIndependent_iff.mp hh_li) ![c0, -1] (by simpa [Fin.sum_univ_two] using hrel) 1
  norm_num at this

private lemma tacnode_B_x2_alg_M1 {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (M₁ : IntermediateField K L') {n : ℕ} (g dg : Fin n → E_K) (r₁ r₂ : Fin n → M₁)
    (P₂ : Place L' E_L) (htop2 : P₂.ring.comap (algebraMap E_K E_L) = ⊤)
    (evP₂ : E_K →ₐ[K] L') (hev2 : ∀ z, evP₂ z = P₂.value (algebraMap E_K E_L z))
    (φL : E_L)
    (hφ_eq : φL = (∑ i, algebraMap L' E_L (r₁ i : L') * algebraMap E_K E_L (g i)) *
        (∑ i, algebraMap L' E_L (r₂ i : L') * algebraMap E_K E_L (dg i)) -
      (∑ i, algebraMap L' E_L (r₂ i : L') * algebraMap E_K E_L (g i)) *
        (∑ i, algebraMap L' E_L (r₁ i : L') * algebraMap E_K E_L (dg i)))
    (hφ_ne : φL ≠ 0) (hφ_val : P₂.value φL = 0) :
    IsAlgebraic M₁ (evP₂ x₀K) := by
  let jL := algebraMap E_K E_L
  letI : Algebra K E_L := ((algebraMap L' E_L).comp (algebraMap K L')).toAlgebra
  haveI : IsScalarTower K L' E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E_K E_L := IsScalarTower.of_algebraMap_eq fun c => (hExtL.commutes c).symm
  letI : Algebra M₁ E_L :=
    { algebraMap := (algebraMap L' E_L).comp M₁.val.toRingHom
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun r x => Algebra.smul_def r.val x }
  haveI : IsScalarTower K M₁ E_L := IsScalarTower.of_algebraMap_eq (R := K) (S := M₁) (A := E_L) fun _ => rfl
  have hM1_map (c : M₁) : algebraMap M₁ E_L c = algebraMap L' E_L c.val := rfl
  have hreg_sum (r : Fin n → M₁) (u : Fin n → E_K) :
      P₂.1 (∑ i, algebraMap L' E_L (r i : L') * jL (u i)) ≤ 1 :=
    P₂.1.map_sum_le fun i _ => by
      rw [map_mul]
      have hu : P₂.1 (jL (u i)) ≤ 1 := by change u i ∈ P₂.ring.comap jL; rw [htop2]; trivial
      exact (mul_le_mul' (P₂.algebraMap_mem_ring _) hu).trans_eq (mul_one 1)
  have hreg_φ : P₂.1 φL ≤ 1 := by
    rw [hφ_eq]
    exact P₂.1.map_sub_le
      (by rw [map_mul]; exact (mul_le_mul' (hreg_sum r₁ g) (hreg_sum r₂ dg)).trans_eq (mul_one 1))
      (by rw [map_mul]; exact (mul_le_mul' (hreg_sum r₂ g) (hreg_sum r₁ dg)).trans_eq (mul_one 1))
  have hφ_mem : φL ∈ adjoin M₁ {jL x₀K, jL x₁K} := by
    have hEK_mem : ∀ z : E_K, jL z ∈ adjoin M₁ {jL x₀K, jL x₁K} := fun z => by
      have hz : z ∈ adjoin K ({x₀K, x₁K} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
      have hle : adjoin K ({x₀K, x₁K} : Set E_K) ≤
          ((adjoin M₁ {jL x₀K, jL x₁K}).restrictScalars K).comap
            (IsScalarTower.toAlgHom K E_K E_L) := by
        rw [adjoin_le_iff]; rintro _ (rfl | rfl)
        · exact subset_adjoin M₁ _ (Set.mem_insert _ _)
        · exact subset_adjoin M₁ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact hle hz
    have hr_mem (r : Fin n → M₁) (u : Fin n → E_K) :
        ∑ i, algebraMap L' E_L (r i : L') * jL (u i) ∈ adjoin M₁ {jL x₀K, jL x₁K} :=
      (adjoin M₁ _).sum_mem fun i _ =>
        (adjoin M₁ _).mul_mem (show algebraMap M₁ E_L (r i) ∈ _ from (adjoin M₁ _).algebraMap_mem (r i)) (hEK_mem _)
    rw [hφ_eq]
    exact (adjoin M₁ _).sub_mem ((adjoin M₁ _).mul_mem (hr_mem r₁ g) (hr_mem r₂ dg))
      ((adjoin M₁ _).mul_mem (hr_mem r₂ g) (hr_mem r₁ dg))
  let K1x : IntermediateField M₁ E_L := adjoin M₁ {jL x₀K}
  have hx1_alg : IsAlgebraic K1x (jL x₁K) := by
    haveI : FiniteDimensional K⟮x₀K⟯ E_K := hmK.finiteDimensional
    obtain ⟨p, hp0, hp_ev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮x₀K⟯) x₁K
    have hsub0 : adjoin K ({x₀K} : Set E_K) ≤
        (K1x.restrictScalars K).comap (IsScalarTower.toAlgHom K E_K E_L) :=
      adjoin_le_iff.mpr (by rintro _ rfl; exact subset_adjoin M₁ _ (Set.mem_singleton _))
    let f0 : adjoin K {x₀K} →+* K1x :=
      { toFun := fun z => ⟨jL z.val, hsub0 z.property⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    refine ⟨p.map f0, ?_, ?_⟩
    · intro hz0; apply hp0
      exact Polynomial.map_injective f0
        (fun a b h => Subtype.ext (jL.injective (congrArg Subtype.val h))) (by simpa using hz0)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap K1x E_L).comp f0 = jL.comp (algebraMap K⟮x₀K⟯ E_K) :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Polynomial.hom_eval₂ p (algebraMap K⟮x₀K⟯ E_K) jL x₁K,
        show Polynomial.eval₂ (algebraMap K⟮x₀K⟯ E_K) x₁K p = 0 from hp_ev, map_zero]
  have hφ_alg : IsAlgebraic K1x φL := by
    let A : IntermediateField K1x E_L := algebraicClosure K1x E_L
    have hle : adjoin M₁ {jL x₀K, jL x₁K} ≤ A.restrictScalars M₁ := by
      rw [adjoin_le_iff]; rintro _ (rfl | rfl)
      · exact mem_algebraicClosure_iff.mpr
          (isAlgebraic_algebraMap (⟨jL x₀K, subset_adjoin M₁ _ (Set.mem_singleton _)⟩ : K1x))
      · exact mem_algebraicClosure_iff.mpr hx1_alg
    exact mem_algebraicClosure_iff.mp (hle hφ_mem)
  obtain ⟨q0, hq0_ne, hq0_ev⟩ := hφ_alg
  let k0 : ℕ := q0.natTrailingDegree
  let q : Polynomial K1x :=
    ∑ i ∈ Finset.range (q0.natDegree + 1 - k0), Polynomial.C (q0.coeff (i + k0)) * Polynomial.X ^ i
  have hq0_eq : q0 = Polynomial.X ^ k0 * q := by
    apply Polynomial.ext; intro m; rw [Polynomial.coeff_X_pow_mul']
    by_cases hm : k0 ≤ m
    · rw [if_pos hm]; dsimp only [q]
      change q0.coeff m = Polynomial.lcoeff K1x (m - k0)
        (∑ i ∈ Finset.range (q0.natDegree + 1 - k0), Polynomial.C (q0.coeff (i + k0)) * Polynomial.X ^ i)
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hhi : m - k0 < q0.natDegree + 1 - k0
      · rw [Finset.sum_eq_single (m - k0)
          (fun i _ hne => by simp [Polynomial.coeff_C_mul_X_pow, hne.symm])
          (fun hn => (hn (Finset.mem_range.mpr hhi)).elim),
          Polynomial.coeff_C_mul_X_pow, if_pos rfl, Nat.sub_add_cancel hm]
      · rw [Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_range.mp hi
          simp [Polynomial.coeff_C_mul_X_pow, show m - k0 ≠ i by omega]]
        have hk0_le : k0 ≤ q0.natDegree := Polynomial.natTrailingDegree_le_natDegree q0
        exact q0.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [if_neg hm]; exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hm)
  have hq_c0 : q.coeff 0 ≠ 0 := by
    have : q.coeff 0 = q0.coeff k0 := by
      have := congrArg (fun p : Polynomial K1x => p.coeff k0) hq0_eq
      rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
      exact this.symm
    rw [this]; exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hq0_ne
  have hq_ev : Polynomial.aeval φL q = 0 := by
    have h := hq0_ev; rw [hq0_eq, map_mul, map_pow, Polynomial.aeval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero k0 hφ_ne)
  have htr_M1 : Transcendental M₁ (jL x₀K) := fun ha =>
    (hExtL.transcendental hmK.transcendental) (by
      obtain ⟨p, hp0, hpe⟩ := ha
      refine ⟨p.map M₁.val.toRingHom,
        fun hz => hp0 (Polynomial.map_injective _ M₁.val.injective (by simpa using hz)), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap L' E_L).comp M₁.val.toRingHom = algebraMap M₁ E_L :=
        RingHom.ext fun c => (hM1_map c).symm
      rw [hcomp]; exact hpe)
  have hfrac (i : ℕ) : ∃ num den : Polynomial M₁, den ≠ 0 ∧
      (q.coeff i).val = Polynomial.aeval (jL x₀K) num / Polynomial.aeval (jL x₀K) den := by
    obtain ⟨num, den, hnd⟩ := (IntermediateField.mem_adjoin_simple_iff M₁ (q.coeff i).val).mp (q.coeff i).property
    by_cases hden : den = 0
    · exact ⟨0, 1, one_ne_zero, by simp [show (q.coeff i).val = 0 by rw [hnd, hden, map_zero, div_zero]]⟩
    · exact ⟨num, den, hden, hnd⟩
  choose num den hden_ne hnum_eq using hfrac
  let Sidx := Finset.range (q.natDegree + 1)
  let p_M1 : ℕ → Polynomial M₁ := fun i => num i * ∏ j ∈ Sidx.erase i, den j
  have hp0_ne : p_M1 0 ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j)
    intro h0; apply hq_c0; apply Subtype.ext
    rw [hnum_eq 0, h0, map_zero, zero_div]; rfl
  have hrel_M1 : ∑ i ∈ Sidx, Polynomial.aeval (jL x₀K) (p_M1 i) * φL ^ i = 0 := by
    let D : E_L := ∏ j ∈ Sidx, Polynomial.aeval (jL x₀K) (den j)
    have hmul : ∑ i ∈ Sidx, Polynomial.aeval (jL x₀K) (p_M1 i) * φL ^ i = D * Polynomial.aeval φL q := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi_ne : Polynomial.aeval (jL x₀K) (den i) ≠ 0 := fun hz =>
        hden_ne i (transcendental_iff_injective.mp htr_M1 (by simpa using hz))
      have hDfac : D = Polynomial.aeval (jL x₀K) (den i) * ∏ j ∈ Sidx.erase i, Polynomial.aeval (jL x₀K) (den j) :=
        (Finset.mul_prod_erase Sidx _ hi).symm
      rw [hDfac]; dsimp only [p_M1]; rw [map_mul, map_prod]
      change _ = _ * ((q.coeff i).val * φL ^ i)
      rw [hnum_eq i]; field_simp [hdi_ne]
    rw [hmul, hq_ev, mul_zero]
  have hreg_x0 : P₂.1 (jL x₀K) ≤ 1 := by change x₀K ∈ P₂.ring.comap jL; rw [htop2]; trivial
  have hval_poly (p : Polynomial M₁) : P₂.1 (Polynomial.aeval (jL x₀K) p) ≤ 1 ∧
      P₂.value (Polynomial.aeval (jL x₀K) p) = Polynomial.aeval (evP₂ x₀K) p := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add]; exact ⟨P₂.1.map_add_le ha.1 hb.1, by rw [ha.2, hb.2]⟩
    | monomial k c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hcr : P₂.1 (algebraMap M₁ E_L c) ≤ 1 := by rw [hM1_map]; exact P₂.algebraMap_mem_ring c.val
      have hxr : P₂.1 (jL x₀K ^ k) ≤ 1 := by rw [map_pow]; exact pow_le_one' hreg_x0 k
      refine ⟨(mul_le_mul' hcr (pow_le_one' hreg_x0 k)).trans_eq (mul_one 1), ?_⟩
      rw [P₂.value_mul P₂.deg_eq_one hcr hxr, hM1_map, P₂.value_algebraMap c.val,
        P₂.value_pow P₂.deg_eq_one hreg_x0 k, ← hev2 x₀K]; rfl
  have h0_ev : Polynomial.aeval (evP₂ x₀K) (p_M1 0) = 0 := by
    have hv := congrArg P₂.value hrel_M1
    rw [map_zero, map_sum] at hv
    rw [show ∑ i ∈ Sidx, P₂.value (Polynomial.aeval (jL x₀K) (p_M1 i) * φL ^ i) =
        P₂.value (Polynomial.aeval (jL x₀K) (p_M1 0)) by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        rw [P₂.value_mul P₂.deg_eq_one (hval_poly (p_M1 i)).1 (by rw [map_pow]; exact pow_le_one' hreg_φ i),
          P₂.value_pow P₂.deg_eq_one hreg_φ i, hφ_val, zero_pow hi0, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim] at hv
    rw [(hval_poly (p_M1 0)).2] at hv; exact hv
  exact ⟨p_M1 0, hp0_ne, h0_ev⟩

/-- Tacnode Subcase B (`v₂ = α v₀ + β v₁`): forces `n = 4` and `x_{P₂}` algebraic over `K(x_{P₁})`,
contradicting algebraic independence of `(a, b)` over `K`. -/
lemma tacnode_subcase_B_contra {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hExtL : IsConstantExtension K E_K L' E_L) (hmK : IsPlaneModel fK x₀K x₁K)
    (hgenL : genus L' E_L = 1)
    {n : ℕ} (hn4 : 4 ≤ n)
    {g : Fin n → E_K} {dg : Fin n → E_K}
    {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    (hgL_li : LinearIndependent L' (fun i => algebraMap E_K E_L (g i)))
    (hgL_span : Submodule.span L' (Set.range fun i => algebraMap E_K E_L (g i)) = D_L.sections)
    {a b : Fin n → L'} (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (hdiff_s : ∀ y : Fin n → L',
      diff L' (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
        (∑ i : Fin n, algebraMap L' E_L (y i) * algebraMap E_K E_L (dg i)) • diff L' (algebraMap E_K E_L x₀K))
    (P₁ P₂ : Place L' E_L) (hne : P₁ ≠ P₂)
    (htop1 : P₁.ring.comap (algebraMap E_K E_L) = ⊤)
    (htop2 : P₂.ring.comap (algebraMap E_K E_L) = ⊤)
    (hD1 : D_L P₁ = 0) (hD2 : D_L P₂ = 0)
    (evP₁ evP₂ : E_K →ₐ[K] L')
    (hev1 : ∀ z, evP₁ z = P₁.value (algebraMap E_K E_L z))
    (hev2 : ∀ z, evP₂ z = P₂.value (algebraMap E_K E_L z))
    (hval1 : ∀ y : Fin n → L', P₁.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
      ∑ i, evP₁ (g i) * y i)
    (hval2 : ∀ y : Fin n → L', P₂.value (∑ i, algebraMap L' E_L (y i) * algebraMap E_K E_L (g i)) =
      ∑ i, evP₂ (g i) * y i)
    (hmem_D2_1 : ∀ (f : E_L), f ∈ D_L.sections → ∀ (df : E_L),
      diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P₁ 2).sections ↔ P₁.value f = 0 ∧ P₁.value df = 0))
    (hmem_D2_2 : ∀ (f : E_L), f ∈ D_L.sections → ∀ (df : E_L),
      diff L' f = df • diff L' (algebraMap E_K E_L x₀K) →
      (f ∈ (D_L - Finsupp.single P₂ 2).sections ↔ P₂.value f = 0 ∧ P₂.value df = 0))
    (α β : L')
    (hv2_eq : (fun i => evP₂ (dg i)) = fun i => α * (evP₁ (g i) - evP₂ (g i)) + β * evP₁ (dg i))
    (hv0_a : ∑ i, (evP₁ (g i) - evP₂ (g i)) * a i = 0)
    (hv0_b : ∑ i, (evP₁ (g i) - evP₂ (g i)) * b i = 0)
    (hv0_ne : ∃ i, evP₁ (g i) - evP₂ (g i) ≠ 0) : False := by
  classical
  let jL := algebraMap E_K E_L
  let gL : Fin n → E_L := fun i => jL (g i)
  let t₀ : E_K := x₀K
  let x₀ := x₀K
  let x₁ := x₁K
  let v0 : Fin n → L' := fun i => evP₁ (g i) - evP₂ (g i)
  let v1 : Fin n → L' := fun i => evP₁ (dg i)
  let v2 : Fin n → L' := fun i => evP₂ (dg i)
  have hn_eq4 : n = 4 := tacnode_B_n_eq_four hgenL hn4 hDL_deg hgL_span hdiff_s
    P₁ P₂ hne htop1 htop2 hD1 hD2 evP₁ evP₂ hev1 hev2 hval1 hval2 hmem_D2_1 hmem_D2_2 α β hv2_eq
  let G₁ : Finset L' := {evP₁ (x₀K)}
  let K₁ : IntermediateField K L' := adjoin K (G₁ : Set L')
  let M₁ : IntermediateField K L' := (algebraicClosure K₁ L').restrictScalars K
  have hK1_eq : K⟮evP₁ x₀K⟯ = K₁ := by simp [K₁, G₁]
  have hg1M (i : Fin n) : evP₁ (g i) ∈ M₁ := by
    have h := isAlgebraic_evP_over_x0 hExtL hmK evP₁ (g i)
    rw [hK1_eq] at h; exact mem_algebraicClosure_iff.mpr h
  have hdg1M (i : Fin n) : evP₁ (dg i) ∈ M₁ := by
    have h := isAlgebraic_evP_over_x0 hExtL hmK evP₁ (dg i)
    rw [hK1_eq] at h; exact mem_algebraicClosure_iff.mpr h
  let Φ : (Fin n → M₁) →ₗ[M₁] (Fin 2 → M₁) :=
    { toFun := fun r => ![∑ i, ⟨evP₁ (g i), hg1M i⟩ * r i,
                          ∑ i, ⟨evP₁ (dg i), hdg1M i⟩ * r i]
      map_add' := fun r s => by ext k; fin_cases k <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c r => by ext k; fin_cases k <;> simp [Finset.mul_sum, mul_left_comm] }
  have hker_dim : 2 ≤ Module.finrank M₁ (LinearMap.ker Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : Module.finrank M₁ (LinearMap.range Φ) ≤ 2 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    have h3 : Module.finrank M₁ (Fin n → M₁) = n := by rw [Module.finrank_fin_fun]
    omega
  obtain ⟨r₁_k, hr1_ne⟩ : ∃ r : LinearMap.ker Φ, r ≠ 0 := by
    haveI : Nontrivial (LinearMap.ker Φ) := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide : 0 < 2) hker_dim)
    exact exists_ne 0
  obtain ⟨r₂_k, hr2_nm⟩ : ∃ r : LinearMap.ker Φ, r ∉ Submodule.span M₁ ({r₁_k} : Set (LinearMap.ker Φ)) := by
    by_contra! hh
    have hle := Submodule.finrank_mono (show (⊤ : Submodule M₁ (LinearMap.ker Φ)) ≤ Submodule.span M₁ {r₁_k} from fun x _ => hh x)
    have hsp : Module.finrank M₁ (Submodule.span M₁ ({r₁_k} : Set (LinearMap.ker Φ))) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    rw [finrank_top] at hle; omega
  let r₁ : Fin n → M₁ := r₁_k.val
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, r₁ i₁ ≠ 0 := by
    by_contra! hh; exact hr1_ne (Subtype.ext (funext hh))
  let r₂ : Fin n → M₁ := fun i => r₂_k.val i - (r₂_k.val i₁ / r₁ i₁) * r₁ i
  have hr2_ker : r₂ ∈ LinearMap.ker Φ :=
    (LinearMap.ker Φ).sub_mem r₂_k.property ((LinearMap.ker Φ).smul_mem _ r₁_k.property)
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin n, r₂ i₂ ≠ 0 := by
    by_contra! hh
    apply hr2_nm
    have heq : r₂_k = (r₂_k.val i₁ / r₁ i₁) • r₁_k := Subtype.ext (funext fun i => sub_eq_zero.mp (hh i))
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hr2_i1 : r₂ i₁ = 0 := by simp [r₂, div_mul_cancel₀ _ hi₁]
  have hli_r : ∀ c₁ c₂ : L', (∀ i : Fin n, c₁ * (r₁ i : L') + c₂ * (r₂ i : L') = 0) → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have h2 := hc i₂; have h1 := hc i₁
    have hc2 : c₂ = 0 := by
      have hdet : ((r₁ i₁ : L') * (r₂ i₂ : L')) * c₂ = 0 := by
        have h1' : c₁ * (r₁ i₁ : L') = 0 := by simpa [hr2_i1] using h1
        linear_combination (r₁ i₁ : L') * h2 - (r₁ i₂ : L') * h1'
      exact (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero (by exact_mod_cast hi₁) (by exact_mod_cast hi₂))
    rw [hc2, zero_mul, add_zero] at h1
    exact ⟨(mul_eq_zero.mp h1).resolve_right (by exact_mod_cast hi₁), hc2⟩
  let h₁ : E_L := ∑ i, algebraMap L' E_L (r₁ i : L') * gL i
  let h₂ : E_L := ∑ i, algebraMap L' E_L (r₂ i : L') * gL i
  let dh₁ : E_L := ∑ i, algebraMap L' E_L (r₁ i : L') * jL (dg i)
  let dh₂ : E_L := ∑ i, algebraMap L' E_L (r₂ i : L') * jL (dg i)
  have hr1_g : ∑ i, evP₁ (g i) * (r₁ i : L') = 0 := by
    have h0 : ∑ i : Fin n, (⟨evP₁ (g i), hg1M i⟩ : M₁) * r₁ i = 0 := congrFun r₁_k.property 0
    have := congrArg M₁.val.toAddMonoidHom h0; rwa [map_zero, map_sum] at this
  have hr1_dg : ∑ i, evP₁ (dg i) * (r₁ i : L') = 0 := by
    have h1 : ∑ i : Fin n, (⟨evP₁ (dg i), hdg1M i⟩ : M₁) * r₁ i = 0 := congrFun r₁_k.property 1
    have := congrArg M₁.val.toAddMonoidHom h1; rwa [map_zero, map_sum] at this
  have hr2_g : ∑ i, evP₁ (g i) * (r₂ i : L') = 0 := by
    have h0 : ∑ i : Fin n, (⟨evP₁ (g i), hg1M i⟩ : M₁) * r₂ i = 0 := congrFun hr2_ker 0
    have := congrArg M₁.val.toAddMonoidHom h0; rwa [map_zero, map_sum] at this
  have hr2_dg : ∑ i, evP₁ (dg i) * (r₂ i : L') = 0 := by
    have h1 : ∑ i : Fin n, (⟨evP₁ (dg i), hdg1M i⟩ : M₁) * r₂ i = 0 := congrFun hr2_ker 1
    have := congrArg M₁.val.toAddMonoidHom h1; rwa [map_zero, map_sum] at this
  obtain ⟨hh_li, hφ_val⟩ := tacnode_B_wronskian_zero hgenL hn_eq4 hDL_deg hgL_li hgL_span hdiff_s
    P₁ P₂ hne htop1 htop2 hD1 hD2 evP₁ evP₂ hev1 hev2 hval1 hval2 hmem_D2_1 α β hv2_eq
    (fun i => (r₁ i : L')) (fun i => (r₂ i : L')) hr1_g hr1_dg hr2_g hr2_dg hli_r
  let φL : E_L := h₁ * dh₂ - h₂ * dh₁
  have hφ_ne : φL ≠ 0 := tacnode_B_hφ_ne hh_li (hdiff_s _) (hdiff_s _)
  have hx2_alg_M1 : IsAlgebraic M₁ (evP₂ (x₀K)) :=
    tacnode_B_x2_alg_M1 hExtL hmK M₁ g dg r₁ r₂ P₂ htop2 evP₂ hev2 φL rfl hφ_ne hφ_val
  let M₁_K1 : IntermediateField K₁ L' := algebraicClosure K₁ L'
  haveI : Algebra.IsAlgebraic K₁ M₁_K1 :=
    ⟨fun z => (isAlgebraic_algHom_iff M₁_K1.val M₁_K1.val.injective).mp
      (mem_algebraicClosure_iff.mp z.property)⟩
  haveI : Algebra.IsIntegral K₁ M₁_K1 :=
    ⟨fun z => isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic z)⟩
  have hx2_M1 : evP₂ (x₀K) ∈ M₁ := by
    obtain ⟨p, hp0, hpe⟩ := hx2_alg_M1
    have hpe' : Polynomial.aeval (evP₂ (x₀K)) p = 0 := hpe
    have hxa : IsAlgebraic M₁_K1 (evP₂ (x₀K)) := ⟨p, hp0, hpe'⟩
    have hint_M1 : IsIntegral M₁_K1 (evP₂ (x₀K)) := isAlgebraic_iff_isIntegral.mp hxa
    exact mem_algebraicClosure_iff.mpr
      (isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := K₁) (A := M₁_K1) _ hint_M1))
  have isAlg_of_le {F₁ F₂ : IntermediateField K L'} (hle : F₁ ≤ F₂) {x : L'}
      (h : IsAlgebraic F₁ x) : IsAlgebraic F₂ x := by
    obtain ⟨p, hp0, hpe⟩ := h
    let f : F₁ →+* F₂ := (IntermediateField.inclusion hle).toRingHom
    refine ⟨p.map f, fun hz => hp0 (Polynomial.map_injective f
      (IntermediateField.inclusion_injective hle) (by simpa using hz)), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hpe
  have hv0M1 (i : Fin n) : v0 i ∈ M₁ := M₁.sub_mem (hg1M i) (by
    have h1 : IsAlgebraic (adjoin K ({evP₂ (x₀K)} : Set L')) (evP₂ (g i)) :=
      isAlgebraic_evP_over_x0 hExtL hmK (evP₂) (g i)
    have hsub : adjoin K ({evP₂ (x₀K)} : Set L') ≤ M₁ :=
      adjoin_le_iff.mpr (by rintro _ rfl; exact hx2_M1)
    obtain ⟨p, hp0, hpe⟩ := isAlg_of_le hsub h1
    have hxa : IsAlgebraic M₁_K1 (evP₂ (g i)) := ⟨p, hp0, hpe⟩
    have hint_M1 : IsIntegral M₁_K1 (evP₂ (g i)) := isAlgebraic_iff_isIntegral.mp hxa
    exact mem_algebraicClosure_iff.mpr
      (isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := K₁) (A := M₁_K1) _ hint_M1)))
  obtain ⟨ka, hka⟩ := elim_one hv0M1 hv0_ne hv0_a
  obtain ⟨kb, hkb⟩ := elim_one hv0M1 hv0_ne hv0_b
  let S : Finset L' := G₁ ∪ (Finset.univ.erase ka).image a ∪ (Finset.univ.erase kb).image b
  have hS_card : S.card < 2 * n := by
    have hG : G₁.card = 1 := Finset.card_singleton _
    have ca : ((Finset.univ.erase ka).image a).card ≤ n - 1 := Finset.card_image_le.trans (by simp)
    have cb : ((Finset.univ.erase kb).image b).card ≤ n - 1 := Finset.card_image_le.trans (by simp)
    have u1 := Finset.card_union_le G₁ ((Finset.univ.erase ka).image a)
    have u2 := Finset.card_union_le (G₁ ∪ (Finset.univ.erase ka).image a) ((Finset.univ.erase kb).image b)
    dsimp only [S]; omega
  have hM_S : ∀ z ∈ M₁, IsAlgebraic (adjoin K (S : Set L')) z := fun z hz =>
    isAlg_of_le (adjoin.mono K _ _ fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw))
      (mem_algebraicClosure_iff.mp hz)
  refine contradiction_of_elim_cards hab_ind hS_card (fun i => ?_) (fun i => ?_)
  · by_cases hi : i = ka
    · subst hi; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_left _ (Finset.mem_union_right _ hw)) hM_S hka
    · exact isAlgebraic_algebraMap (⟨a i, subset_adjoin K _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))))⟩ : adjoin K (S : Set L'))
  · by_cases hi : i = kb
    · subst hi; exact isAlgebraic_of_mem_adjoin_over
        (fun w hw => Finset.mem_union_right _ hw) hM_S hkb
    · exact isAlgebraic_algebraMap (⟨b i, subset_adjoin K _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem b (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)))⟩ : adjoin K (S : Set L'))

/-- Birationality `L'⟮s₁, s₂⟯ = ⊤` from the absence of a partner to any generic `K`-place. -/
lemma birational_of_no_partner {L' : Type} [Field L'] [Algebra K L'] [IsAlgClosed L'] [CharZero L']
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    {fK : MvPolynomial (Fin 2) K} {x₀K x₁K : E_K}
    (hmK : IsPlaneModel fK x₀K x₁K)
    {n : ℕ} (hn4 : 4 ≤ n)
    {liftPlace : Place K E_K → Place L' E_L} (hlp_inj : Function.Injective liftPlace)
    {D_K : Divisor K E_K} {D_L : Divisor L' E_L}
    (hDL_deg : D_L.deg = n) (hDL_apply_lp : ∀ Q, D_L (liftPlace Q) = D_K Q)
    {s₁ s₂ : E_L} (hp1 : poles L' s₁ = D_L)
    (hs1_mem : s₁ ∈ D_L.sections) (hs2_mem : s₂ ∈ D_L.sections)
    (h_lp_no_partner : ∀ (Q : Place K E_K), Q ∉ D_K.support → ∀ P₂ : Place L' E_L,
      P₂ ≠ liftPlace Q → P₂ ∉ D_L.support →
      ¬ (P₂.value s₁ = (liftPlace Q).value s₁ ∧ P₂.value s₂ = (liftPlace Q).value s₂)) :
    L'⟮s₁, s₂⟯ = ⊤ := by
  classical
  let jK := id (α := E_K)
  let x₀ := x₀K
  let M : IntermediateField L' E_L := L'⟮s₁, s₂⟯
  by_contra hne_top
  have hs1_tr : Transcendental L' s₁ := fun ha => by
    obtain ⟨P, hP⟩ : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have h0 : D_L = 0 := Finsupp.support_eq_empty.mp he
      have := hDL_deg; rw [h0, map_zero] at this; omega
    have := P.ord_eq_zero_of_isAlgebraic ha
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp1
    simp [poles_apply] at hpo
    have := Finsupp.mem_support_iff.mp hP; omega
  haveI : FiniteDimensional L'⟮s₁⟯ E_L := by
    have h := Curve.deg_poles_eq_finrank (k := L') (t := s₁)
    rw [hp1, hDL_deg] at h
    exact Module.finite_of_finrank_pos (by omega)
  letI : Algebra L'⟮s₁⟯ M := (IntermediateField.inclusion (show L'⟮s₁⟯ ≤ M from adjoin.mono L' _ _ (by simp))).toRingHom.toAlgebra
  haveI : IsScalarTower L'⟮s₁⟯ M E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional M E_L := Module.Finite.right L'⟮s₁⟯ M E_L
  have hdeg_ge2 : 2 ≤ Module.finrank M E_L := by
    have hpos : 0 < Module.finrank M E_L := Module.finrank_pos
    by_contra hlt; have h1 : Module.finrank M E_L = 1 := by omega
    exact hne_top (IntermediateField.finrank_eq_one_iff_eq_top.mp h1)
  haveI : CharZero M := Algebra.charZero_of_charZero L' M
  haveI : Algebra.IsSeparable M E_L := inferInstance
  obtain ⟨u, hu_gen⟩ := Field.exists_primitive_element M E_L
  let p : Polynomial M := minpoly M u
  have hp_mon : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral u)
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable M u
  have hp_deg : 2 ≤ p.natDegree := by
    have h := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := M) u)
    rw [hu_gen, IntermediateField.finrank_top'] at h
    change Module.finrank M E_L = p.natDegree at h; omega
  obtain ⟨α, β, hbez⟩ := hp_sep
  let Nidx : ℕ := max p.natDegree (max α.natDegree β.natDegree) + 1
  let badE : Finset E_L := {u} ∪ (Finset.range Nidx).image (fun k => (p.coeff k).val) ∪
    (Finset.range Nidx).image (fun k => (α.coeff k).val) ∪
    (Finset.range Nidx).image (fun k => (β.coeff k).val)
  let badP : Set (Place L' E_L) := ⋃ z ∈ badE, {P : Place L' E_L | 1 < P.1 z}
  have hbad_fin : badP.Finite := badE.finite_toSet.biUnion fun z _ => Curve.finite_setOf_one_lt_valuation z
  have hQ_ex : ∃ Q : Place K E_K, Q ∉ D_K.support ∧ liftPlace Q ∉ badP := by
    let Sbad : Set (Place K E_K) := (D_K.support : Set (Place K E_K)) ∪ liftPlace ⁻¹' badP
    have hSbad_fin : Sbad.Finite := D_K.support.finite_toSet.union (hbad_fin.preimage hlp_inj.injOn)
    obtain ⟨Q, hQ_n⟩ := Infinite.exists_notMem_finset hSbad_fin.toFinset
    have hQn : Q ∉ Sbad := fun h => hQ_n (hSbad_fin.mem_toFinset.mpr h)
    exact ⟨Q, fun h => hQn (Or.inl h), fun h => hQn (Or.inr h)⟩
  obtain ⟨Q, hQ, hP1_nb⟩ := hQ_ex
  let P₁ : Place L' E_L := liftPlace Q
  have hP1_reg (z : E_L) (hz : z ∈ badE) : P₁.1 z ≤ 1 :=
    not_lt.mp fun hlt => hP1_nb (Set.mem_biUnion hz hlt)
  let A_M : Subring M := (P₁.ring.comap M.val.toRingHom).toSubring
  let resM : A_M →+* L' :=
    { toFun := fun x => P₁.value x.val.val
      map_one' := by simp
      map_mul' := fun x y => P₁.value_mul P₁.deg_eq_one x.property y.property
      map_zero' := by simp
      map_add' := fun x y => map_add _ _ _ }
  have hres_L' (c : L') : resM ⟨algebraMap L' M c, P₁.algebraMap_mem_ring c⟩ = c := P₁.value_algebraMap c
  have htoA (q : Polynomial M) (hq : q.natDegree < Nidx)
      (hr : ∀ k ∈ Finset.range Nidx, P₁.1 (q.coeff k).val ≤ 1) :
      ∃ qA : Polynomial A_M, qA.map A_M.subtype = q ∧ qA.natDegree = q.natDegree := by
    let qA : Polynomial A_M := ∑ k ∈ (Finset.range (q.natDegree + 1)).attach,
      Polynomial.C ⟨q.coeff k.val, hr k.val (Finset.mem_range.mpr (by
        have hk := Finset.mem_range.mp k.property; omega))⟩ * Polynomial.X ^ k.val
    have hmap : qA.map A_M.subtype = q := by
      rw [Polynomial.map_sum]; simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Subring.subtype_apply]
      rw [Finset.sum_attach (Finset.range (q.natDegree + 1)) (fun k => Polynomial.C (q.coeff k) * Polynomial.X ^ k)]
      exact (Polynomial.as_sum_range_C_mul_X_pow q).symm
    exact ⟨qA, hmap, by rw [← hmap, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]⟩
  obtain ⟨pA, hpA_map, hpA_deg⟩ := htoA p (by dsimp [Nidx]; omega) fun k hk =>
    hP1_reg _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))))
  obtain ⟨αA, hαA_map, _⟩ := htoA α (by dsimp [Nidx]; omega) fun k hk =>
    hP1_reg _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)))
  obtain ⟨βA, hβA_map, _⟩ := htoA β (by dsimp [Nidx]; omega) fun k hk =>
    hP1_reg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  have hpA_mon : pA.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hpA_deg]
    apply Subtype.ext
    have := congrArg (fun q => q.coeff p.natDegree) hpA_map
    rw [Polynomial.coeff_map] at this
    simpa using this.trans hp_mon.leadingCoeff
  have hbezA : αA * pA + βA * pA.derivative = 1 :=
    Polynomial.map_injective A_M.subtype Subtype.val_injective (by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        hαA_map, hpA_map, hβA_map, hbez, Polynomial.map_one])
  let pbar : Polynomial L' := pA.map resM
  have hpbar_mon : pbar.Monic := hpA_mon.map resM
  have hpbar_deg : pbar.natDegree = p.natDegree := by rw [hpA_mon.natDegree_map resM, hpA_deg]
  have hpbar_sep : pbar.Separable := by
    refine ⟨αA.map resM, βA.map resM, ?_⟩
    have := congrArg (Polynomial.map resM) hbezA
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map, pbar] using this
  obtain ⟨r₂, hr2_root, hr2_ne⟩ : ∃ r₂ : L', pbar.eval r₂ = 0 ∧ r₂ ≠ P₁.value u := by
    have hcard : pbar.roots.toFinset.card = p.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hpbar_sep),
        IsAlgClosed.card_roots_eq_natDegree, hpbar_deg]
    by_contra! hh
    have hle : pbar.roots.toFinset.card ≤ 1 := by
      refine (Finset.card_le_card (t := {P₁.value u}) fun r hr => ?_).trans (by simp)
      simp only [Finset.mem_singleton]
      exact hh r ((Polynomial.mem_roots hpbar_mon.ne_zero).mp (Multiset.mem_toFinset.mp hr))
    omega
  let ι : A_M →+* E_L := M.val.toRingHom.comp A_M.subtype
  let evU : Polynomial A_M →+* E_L := Polynomial.eval₂RingHom ι u
  let B : Subring E_L := evU.range
  have hker_ev : RingHom.ker evU ≤ RingHom.ker (Polynomial.eval₂RingHom resM r₂) := by
    intro q hq
    have hqM : (q.map A_M.subtype).eval₂ M.val.toRingHom u = 0 := by
      rw [Polynomial.eval₂_map]; exact hq
    have hdvdM : p ∣ q.map A_M.subtype := minpoly.dvd M u hqM
    have hmod0 : q %ₘ pA = 0 := by
      apply Polynomial.map_injective A_M.subtype Subtype.val_injective
      rw [Polynomial.map_zero, Polynomial.map_modByMonic A_M.subtype hpA_mon, hpA_map]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hp_mon).mpr hdvdM
    have hq_eq : q = pA * (q /ₘ pA) := by
      have := Polynomial.modByMonic_add_div q pA; rw [hmod0, zero_add] at this; exact this.symm
    change q.eval₂ resM r₂ = 0
    rw [hq_eq, Polynomial.eval₂_mul, show pA.eval₂ resM r₂ = pbar.eval r₂ by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_eval_map], hr2_root, zero_mul]
  have hker_eq : RingHom.ker evU.rangeRestrict = RingHom.ker evU := by
    ext q; simp [RingHom.mem_ker, Subtype.ext_iff]
  let ψ : B →+* L' :=
    (Ideal.Quotient.lift (RingHom.ker evU.rangeRestrict) (Polynomial.eval₂RingHom resM r₂)
      (fun q hq => hker_ev (hker_eq ▸ hq))).comp
      (RingHom.quotientKerEquivOfSurjective evU.rangeRestrict_surjective).symm.toRingHom
  have hψ_apply (q : Polynomial A_M) : ψ (evU.rangeRestrict q) = q.eval₂ resM r₂ := by
    have : (RingHom.quotientKerEquivOfSurjective evU.rangeRestrict_surjective).symm (evU.rangeRestrict q) =
        Ideal.Quotient.mk (RingHom.ker evU.rangeRestrict) q := by
      apply (RingHom.quotientKerEquivOfSurjective evU.rangeRestrict_surjective).injective
      rw [RingEquiv.apply_symm_apply]; rfl
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this]; rfl
  have hψ_L' (c : L') : algebraMap L' E_L c ∈ B :=
    ⟨Polynomial.C ⟨algebraMap L' M c, P₁.algebraMap_mem_ring c⟩, by
      change Polynomial.eval₂ ι u (Polynomial.C _) = _
      rw [Polynomial.eval₂_C]; rfl⟩
  have hker_ne_top : RingHom.ker ψ ≠ ⊤ := fun h => by
    have h1 : (1 : B) ∈ RingHom.ker ψ := by rw [h]; trivial
    change ψ 1 = 0 at h1
    exact one_ne_zero (map_one ψ ▸ h1)
  obtain ⟨V, hBV, hkerV⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) hker_ne_top
  have hV_over : V.IsOver L' := fun c => hBV (hψ_L' c)
  have hV_ne_top : V ≠ ⊤ := fun htop => by
    let qX : Polynomial A_M := Polynomial.X - Polynomial.C ⟨algebraMap L' M r₂, P₁.algebraMap_mem_ring r₂⟩
    have hqX_ev : evU qX = u - algebraMap L' E_L r₂ := by
      change Polynomial.eval₂ ι u qX = _
      dsimp only [qX]; rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; rfl
    have hu_mem : u - algebraMap L' E_L r₂ ∈ B := ⟨qX, hqX_ev⟩
    have hu_ker : (⟨u - algebraMap L' E_L r₂, hu_mem⟩ : B) ∈ RingHom.ker ψ := by
      change ψ ⟨u - algebraMap L' E_L r₂, hu_mem⟩ = 0
      rw [show (⟨u - algebraMap L' E_L r₂, hu_mem⟩ : B) = evU.rangeRestrict qX from Subtype.ext hqX_ev.symm,
        hψ_apply]
      simp [qX, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hres_L']
    have hnu : u - algebraMap L' E_L r₂ ∈ V.nonunits := hkerV ⟨⟨_, hu_mem⟩, hu_ker, rfl⟩
    have hne0 : u - algebraMap L' E_L r₂ ≠ 0 := fun hz => hr2_ne (by
      have := congrArg P₁.value (sub_eq_zero.mp hz)
      simpa [P₁.value_algebraMap] using this.symm)
    rw [htop] at hnu
    rw [ValuationSubring.mem_nonunits_iff] at hnu
    have hge : 1 ≤ (⊤ : ValuationSubring E_L).valuation (u - algebraMap L' E_L r₂) :=
      calc (1 : _) = (⊤ : ValuationSubring E_L).valuation
            ((u - algebraMap L' E_L r₂) * (u - algebraMap L' E_L r₂)⁻¹) := by
              rw [mul_inv_cancel₀ hne0, map_one]
        _ = (⊤ : ValuationSubring E_L).valuation (u - algebraMap L' E_L r₂) *
            (⊤ : ValuationSubring E_L).valuation (u - algebraMap L' E_L r₂)⁻¹ := map_mul _ _ _
        _ ≤ (⊤ : ValuationSubring E_L).valuation (u - algebraMap L' E_L r₂) * 1 :=
            mul_le_mul' le_rfl ((⊤ : ValuationSubring E_L).valuation_le_one ⟨_, ValuationSubring.mem_top _⟩)
        _ = (⊤ : ValuationSubring E_L).valuation (u - algebraMap L' E_L r₂) := mul_one _
    exact not_le_of_gt hnu hge
  obtain ⟨P₂, hP2_ring⟩ := (Curve.eq_top_or_exists_ring_eq V hV_over).resolve_left hV_ne_top
  have hlt_of_ker : ∀ z : E_L, (hz : z ∈ B) → ψ ⟨z, hz⟩ = 0 → P₂.1 z < 1 := fun z hz h0 => by
    have hnu : z ∈ P₂.ring.nonunits := hP2_ring ▸ hkerV ⟨⟨z, hz⟩, h0, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at hnu
    exact P₂.valuation_ring_lt_one_iff.mp hnu
  have hP2_u : P₂.value u = r₂ := by
    let qX : Polynomial A_M := Polynomial.X - Polynomial.C ⟨algebraMap L' M r₂, P₁.algebraMap_mem_ring r₂⟩
    have hqX_ev : evU qX = u - algebraMap L' E_L r₂ := by
      change Polynomial.eval₂ ι u qX = _
      dsimp only [qX]; rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; rfl
    have hmem : u - algebraMap L' E_L r₂ ∈ B := ⟨qX, hqX_ev⟩
    have h0 : ψ ⟨u - algebraMap L' E_L r₂, hmem⟩ = 0 := by
      rw [show (⟨u - algebraMap L' E_L r₂, hmem⟩ : B) = evU.rangeRestrict qX from Subtype.ext hqX_ev.symm,
        hψ_apply]
      simp [qX, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hres_L']
    exact Curve.fibre.value_eq (hlt_of_ker _ hmem h0)
  have hP2_s (s : E_L) (hsM : s ∈ M) (hsR : P₁.1 s ≤ 1) : P₂.1 s ≤ 1 ∧ P₂.value s = P₁.value s := by
    let qS : Polynomial A_M :=
      Polynomial.C ⟨⟨s, hsM⟩, hsR⟩ - Polynomial.C ⟨algebraMap L' M (P₁.value s), P₁.algebraMap_mem_ring _⟩
    have hqS_ev : evU qS = s - algebraMap L' E_L (P₁.value s) := by
      change Polynomial.eval₂ ι u qS = _
      dsimp only [qS]; rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_C]; rfl
    have hmem : s - algebraMap L' E_L (P₁.value s) ∈ B := ⟨qS, hqS_ev⟩
    have h0 : ψ ⟨s - algebraMap L' E_L (P₁.value s), hmem⟩ = 0 := by
      rw [show (⟨s - algebraMap L' E_L (P₁.value s), hmem⟩ : B) = evU.rangeRestrict qS from Subtype.ext hqS_ev.symm,
        hψ_apply]
      simp [qS, Polynomial.eval₂_sub, Polynomial.eval₂_C, resM, hres_L']
    have hfib : P₂ ∈ Curve.fibre L' s (P₁.value s) := hlt_of_ker _ hmem h0
    exact ⟨Curve.fibre.valuation_le_one hfib, Curve.fibre.value_eq hfib⟩
  have hD1 : D_L P₁ = 0 := by rw [hDL_apply_lp]; exact Finsupp.notMem_support_iff.mp hQ
  have hP2_s1 := hP2_s s₁ (subset_adjoin L' _ (by simp)) (by simpa [hD1] using hs1_mem P₁)
  have hP2_s2 := hP2_s s₂ (subset_adjoin L' _ (by simp)) (by simpa [hD1] using hs2_mem P₁)
  have hP2_nDL : P₂ ∉ D_L.support := fun hmem => by
    have hpo := congrArg (fun D : Divisor L' E_L => D P₂) hp1
    simp [poles_apply] at hpo
    have := Finsupp.mem_support_iff.mp hmem
    have := P₂.valuation_le_one_iff.mp hP2_s1.1; omega
  have hP2_ne : P₂ ≠ P₁ := fun heq => hr2_ne (by rw [← hP2_u, heq])
  exact h_lp_no_partner Q hQ P₂ hP2_ne hP2_nDL ⟨hP2_s1.2, hP2_s2.2⟩

end Conjectures.CenterManuscripts.NodeAlg
