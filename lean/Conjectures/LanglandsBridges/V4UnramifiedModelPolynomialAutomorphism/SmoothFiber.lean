import Mathlib

namespace V4UMPA
noncomputable section
open MvPolynomial

/-- Given a finite separable extension `K / F` containing an infinite subfield `k` (via tower
`k → F → K`), any finite subset `S ⊆ K` generating `K` over `F` admits a `k`-linear combination
`θ = ∑ j ∈ S, c j • j` with `F⟮θ⟯ = ⊤` (and when `S` is nonempty we may pick `j₀ ∈ S` with
`c j₀ = 1`!). -/
theorem exists_linear_primitive_element
    {k F K : Type} [Field k] [Infinite k] [Field F] [Field K]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (S : Finset K) (hgen : IntermediateField.adjoin F (S : Set K) = ⊤) :
    ∃ (c : K → k),
      (S.Nonempty → ∃ j₀ ∈ S, c j₀ = 1) ∧
      IntermediateField.adjoin F {∑ x ∈ S, c x • x} = ⊤ := by
  classical
  have htwo : ∀ α β : K, ∃ t : k,
      IntermediateField.adjoin F {α + t • β} = IntermediateField.adjoin F ({α, β} : Set K) := by
    intro α β
    haveI : Finite (IntermediateField F K) :=
      Field.finite_intermediateField_of_exists_primitive_element F K
        (Field.exists_primitive_element F K)
    let f : k → IntermediateField F K := fun t => IntermediateField.adjoin F {α + t • β}
    obtain ⟨t₁, t₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    refine ⟨t₁, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hα : α ∈ IntermediateField.adjoin F ({α, β} : Set K) :=
        IntermediateField.subset_adjoin F _ (Set.mem_insert α {β})
      have hβ : β ∈ IntermediateField.adjoin F ({α, β} : Set K) :=
        IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem α (Set.mem_singleton β))
      exact IntermediateField.add_mem _ hα (by
        rw [← IsScalarTower.algebraMap_smul F t₁ β, Algebra.smul_def]
        exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _) hβ)
    · rw [IntermediateField.adjoin_le_iff]
      have h1 : α + t₁ • β ∈ IntermediateField.adjoin F {α + t₁ • β} :=
        IntermediateField.mem_adjoin_simple_self F _
      have h2 : α + t₂ • β ∈ IntermediateField.adjoin F {α + t₁ • β} := by
        change α + t₂ • β ∈ f t₁
        rw [heq]
        exact IntermediateField.mem_adjoin_simple_self F _
      have hdiff : (t₁ - t₂) • β ∈ IntermediateField.adjoin F {α + t₁ • β} := by
        have := IntermediateField.sub_mem _ h1 h2
        rwa [show (α + t₁ • β) - (α + t₂ • β) = (t₁ - t₂) • β by rw [sub_smul]; abel] at this
      have hβ : β ∈ IntermediateField.adjoin F {α + t₁ • β} := by
        let E := IntermediateField.adjoin F {α + t₁ • β}
        have hs : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • β) ∈ E := by
          have heq : (t₁ - t₂)⁻¹ • ((t₁ - t₂) • β) =
              algebraMap F K (algebraMap k F (t₁ - t₂)⁻¹) * ((t₁ - t₂) • β) := by
            rw [← IsScalarTower.algebraMap_smul F (t₁ - t₂)⁻¹ _, Algebra.smul_def]
          rw [heq]
          exact IntermediateField.mul_mem E
            (IntermediateField.algebraMap_mem E (algebraMap k F (t₁ - t₂)⁻¹)) hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hs
      have hα : α ∈ IntermediateField.adjoin F {α + t₁ • β} := by
        let E := IntermediateField.adjoin F {α + t₁ • β}
        have hs : t₁ • β ∈ E := by
          have heq : t₁ • β = algebraMap F K (algebraMap k F t₁) * β := by
            rw [← IsScalarTower.algebraMap_smul F t₁ β, Algebra.smul_def]
          rw [heq]
          exact IntermediateField.mul_mem E
            (IntermediateField.algebraMap_mem E (algebraMap k F t₁)) hβ
        have := IntermediateField.sub_mem E h1 hs
        rwa [add_sub_cancel_right] at this
      rintro x (rfl | rfl) <;> assumption
  have hind : ∀ T : Finset K, ∃ c : K → k,
      (T.Nonempty → ∃ j₀ ∈ T, c j₀ = 1) ∧
      IntermediateField.adjoin F {∑ x ∈ T, c x • x} = IntermediateField.adjoin F (T : Set K) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, fun h => (Finset.not_nonempty_empty h).elim, ?_⟩
      simp
    | @insert a s ha ih =>
      obtain ⟨cs, _, hcs⟩ := ih
      let β : K := ∑ x ∈ s, cs x • x
      obtain ⟨t, ht⟩ := htwo a β
      let c : K → k := fun x => if x = a then 1 else t * cs x
      refine ⟨c, fun _ => ⟨a, Finset.mem_insert_self a s, by simp [c]⟩, ?_⟩
      have hsum : ∑ x ∈ insert a s, c x • x = a + t • β := by
        rw [Finset.sum_insert ha]
        simp only [c, ↓reduceIte, one_smul, β, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        simp [hxa, mul_smul]
      rw [hsum, ht]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ (rfl | rfl)
        · rw [Finset.coe_insert]
          exact IntermediateField.subset_adjoin F _ (Set.mem_insert _ _)
        · have hβ_mem : β ∈ IntermediateField.adjoin F {β} :=
            IntermediateField.mem_adjoin_simple_self F β
          rw [hcs] at hβ_mem
          have hsub : IntermediateField.adjoin F (s : Set K) ≤
              IntermediateField.adjoin F (insert a (s : Set K)) :=
            IntermediateField.adjoin_le_iff.mpr fun y hy =>
              IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem a hy)
          rw [Finset.coe_insert]
          exact hsub hβ_mem
      · rw [IntermediateField.adjoin_le_iff]
        rintro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxs
        · exact IntermediateField.subset_adjoin F _ (Set.mem_insert x {β})
        · have hx_mem : x ∈ IntermediateField.adjoin F (s : Set K) :=
            IntermediateField.subset_adjoin F _ hxs
          rw [← hcs] at hx_mem
          have hsub : IntermediateField.adjoin F {β} ≤ IntermediateField.adjoin F ({a, β} : Set K) :=
            IntermediateField.adjoin_le_iff.mpr fun y hy => by
              rw [Set.mem_singleton_iff.mp hy]
              exact IntermediateField.subset_adjoin F _ (Set.mem_insert_of_mem a (Set.mem_singleton β))
          exact hsub hx_mem
  obtain ⟨c, h1, h2⟩ := hind S
  exact ⟨c, h1, h2.trans hgen⟩

/-- Substitute `MvPolynomial (insert j₀ s) k` into `MvPolynomial σ k` along `j₀ ↦ θ_poly` and
`i ∈ s ↦ X i`. -/
def substLin {k σ : Type} [CommRing k] [DecidableEq σ]
    (s : Finset σ) (c : σ → k) (cols : Finset σ) :
    Polynomial (MvPolynomial s k) →+* MvPolynomial σ k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename (Subtype.val : s → σ)).toRingHom
    (∑ j ∈ cols, C (c j) * X j)

/-- Helper: pderiv of `P(θ)` with respect to `x_j` (where `θ = ∑ l ∈ cols, c l * X l`). -/
lemma pderiv_substLin {k σ : Type} [CommRing k] [DecidableEq σ]
    (s cols : Finset σ) (c : σ → k) (P : Polynomial (MvPolynomial s k))
    (j : σ) (hj : j ∉ s) (hjc : j ∈ cols) :
    pderiv j (substLin s c cols P) = C (c j) * substLin s c cols P.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, mul_add]
  | monomial n a =>
    simp only [substLin, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.derivative_monomial,
      map_mul, map_natCast, map_pow, pderiv_mul, pderiv_pow, pderiv_C_mul]
    have ha0 : pderiv j (rename (Subtype.val : s → σ) a) = 0 := by
      induction a using MvPolynomial.induction_on with
      | C r => simp [pderiv_C]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        have hij : i.1 ≠ j := fun h => hj (h ▸ i.2)
        simp [map_mul, pderiv_mul, pderiv_X, hp, hij]
    have hθ : pderiv j (∑ l ∈ cols, C (c l) * X l) = C (c j) := by
      rw [map_sum]
      rw [Finset.sum_eq_single j]
      · simp [pderiv_C_mul, pderiv_X]
      · intro l _ hlj
        simp [pderiv_C_mul, pderiv_X, hlj]
      · intro h; exact (h hjc).elim
    rw [ha0, zero_mul, zero_add, hθ]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      ring

/-- Helper: pderiv of `d(s) * X i - q(s, θ)` with respect to `x_j` (`j ∉ s`). -/
lemma pderiv_rel {k σ : Type} [CommRing k] [DecidableEq σ]
    (s cols : Finset σ) (c : σ → k) (d : MvPolynomial s k) (q : Polynomial (MvPolynomial s k))
    (i j : σ) (hj : j ∉ s) (hjc : j ∈ cols) :
    pderiv j (rename (Subtype.val : s → σ) d * X i - substLin s c cols q) =
      (if i = j then rename (Subtype.val : s → σ) d else 0) -
        C (c j) * substLin s c cols q.derivative := by
  have hd0 : pderiv j (rename (Subtype.val : s → σ) d) = 0 := by
    induction d using MvPolynomial.induction_on with
    | C r => simp [pderiv_C]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a u ha =>
      have huj : u.1 ≠ j := fun h => hj (h ▸ u.2)
      simp [map_mul, pderiv_mul, pderiv_X, ha, huj]
  rw [map_sub, pderiv_mul, hd0, zero_mul, zero_add, pderiv_X, pderiv_substLin s cols c q j hj hjc]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Determinant of a bordered triangular matrix arising from the Jacobian of
`(P(θ), {d_i * X_i - q_i(s, θ)}_{i ≠ j₀})`. -/
lemma det_prim_jac {R : Type} [CommRing R] {c : ℕ} (j₀ : Fin (c + 1))
    (v : R) (w : Fin (c + 1) → R) (hw0 : w j₀ = 1)
    (d : Fin (c + 1) → R) (r : Fin (c + 1) → R) :
    (Matrix.of fun i j : Fin (c + 1) =>
      if i = j₀ then v * w j
      else (if i = j then d i else 0) - r i * w j).det =
      v * ∏ i ∈ Finset.univ.erase j₀, d i := by
  classical
  -- Subtract `w j` times column `j₀` from every column `j ≠ j₀`!
  let M : Matrix (Fin (c + 1)) (Fin (c + 1)) R := Matrix.of fun i j =>
    if i = j₀ then v * w j
    else (if i = j then d i else 0) - r i * w j
  let U : Matrix (Fin (c + 1)) (Fin (c + 1)) R := Matrix.of fun a b =>
    if a = b then 1 else if a = j₀ then -w b else 0
  have hU_det : U.det = 1 := by
    let e := Equiv.swap (0 : Fin (c + 1)) j₀
    have hsub : (U.submatrix e e).det = U.det := Matrix.det_reindex_self e U
    rw [← hsub]
    have htri : (U.submatrix e e).BlockTriangular id := by
      intro i j hij
      change U (e i) (e j) = 0
      have hne : e i ≠ e j := fun h => ne_of_gt hij (e.injective h)
      have hj0 : e i ≠ j₀ := by
        intro he
        have hi0 : i = 0 := e.injective (by simpa [e] using he)
        have hlt : (j : ℕ) < (i : ℕ) := hij
        rw [hi0] at hlt
        exact Nat.not_lt_zero _ hlt
      simp [U, hne, hj0]
    rw [Matrix.det_of_upperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    change U (e i) (e i) = 1
    simp [U]
  have hMU : M * U = Matrix.of fun i j =>
      if i = j₀ then (if j = j₀ then v else 0)
      else if j = j₀ then -r i else if i = j then d i else 0 := by
    ext i j
    simp only [Matrix.mul_apply, M, U, Matrix.of_apply]
    by_cases hij : j = j₀
    · subst j
      have hsum : (∑ a : Fin (c + 1),
          (if i = j₀ then v * w a else (if i = a then d i else 0) - r i * w a) *
          (if a = j₀ then 1 else if a = j₀ then -w j₀ else 0)) =
          (if i = j₀ then v * w j₀ else (if i = j₀ then d i else 0) - r i * w j₀) := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      by_cases hi : i = j₀
      · subst hi; simp [hw0]
      · simp [hi, hw0]
    · have hsum : (∑ a : Fin (c + 1),
          (if i = j₀ then v * w a else (if i = a then d i else 0) - r i * w a) *
          (if a = j then 1 else if a = j₀ then -w j else 0)) =
          (if i = j₀ then v * w j else (if i = j then d i else 0) - r i * w j) +
          (if i = j₀ then v * w j₀ else (if i = j₀ then d i else 0) - r i * w j₀) * (-w j) := by
        rw [Finset.sum_eq_add j j₀ hij
          (fun a _ ⟨haj, ha0⟩ => by simp [haj, ha0])
          (fun h => (h (Finset.mem_univ _)).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp [hij, Ne.symm hij]
      rw [hsum]
      by_cases hi : i = j₀
      · subst hi; simp [hw0, hij]
      · simp [hi, hij, hw0]
  have hdet_MU : (M * U).det = v * ∏ i ∈ Finset.univ.erase j₀, d i := by
    rw [hMU]
    let e := Equiv.swap (0 : Fin (c + 1)) j₀
    rw [← Matrix.det_reindex_self e, ← Matrix.det_transpose]
    have htri : (((Matrix.of fun i j : Fin (c + 1) =>
        if i = j₀ then (if j = j₀ then v else 0)
        else if j = j₀ then -r i else if i = j then d i else 0).submatrix e e).transpose).BlockTriangular id := by
      intro i j hij
      change (if e j = j₀ then (if e i = j₀ then v else 0)
        else if e i = j₀ then -r (e j) else if e j = e i then d (e j) else 0) = 0
      have hne : e j ≠ e i := fun h => ne_of_lt hij (e.injective h)
      have hlt : (j : ℕ) < (i : ℕ) := hij
      have hei : e i ≠ j₀ := by
        intro he
        have hi0 : i = 0 := e.injective (by simpa [e] using he)
        subst hi0; exact Nat.not_lt_zero _ hlt
      by_cases hjj : e j = j₀
      · simp [hjj, hei]
      · simp [hjj, hei, hne]
    rw [Matrix.reindex_apply, Equiv.symm_swap, htri.det, Finset.image_id]
    have hdiag : ∀ i : Fin (c + 1),
        (((Matrix.of fun a b : Fin (c + 1) =>
          if a = j₀ then (if b = j₀ then v else 0)
          else if b = j₀ then -r a else if a = b then d a else 0).submatrix
            ⇑e ⇑e).transpose.toSquareBlock id i).det =
        if e i = j₀ then v else d (e i) := by
      intro i
      letI : Unique { a : Fin (c + 1) // id a = i } :=
        { default := ⟨i, rfl⟩, uniq := fun ⟨a, ha⟩ => Subtype.ext ha }
      rw [Matrix.det_unique]
      change (if e i = j₀ then (if e i = j₀ then v else 0)
        else if e i = j₀ then -r (e i) else if e i = e i then d (e i) else 0) = _
      by_cases hi : e i = j₀ <;> simp [hi]
    simp_rw [hdiag]
    rw [Fintype.prod_equiv e (fun i => if e i = j₀ then v else d (e i))
      (fun a => if a = j₀ then v else d a) (fun _ => rfl),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha)
  rw [Matrix.det_mul, hU_det, mul_one] at hdet_MU
  exact hdet_MU

/-- Subset separating transcendence basis from a finite generating set `a : σ → K` over a
perfect field `k`. -/
lemma exists_sep_tb_subset {k K σ : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Fintype σ] (a : σ → K) (hgen : IntermediateField.adjoin k (Set.range a) = ⊤) :
    ∃ s : Finset σ, IsTranscendenceBasis k (fun i : s => a i.1) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (a '' (s : Set σ))) K := by
  classical
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range a)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range a)
    have hft : t.Finite := (Set.finite_range a).subset hts
    have hpick : ∀ x ∈ t, ∃ i : σ, a i = x := fun x hx => hts hx
    choose idx hidx using hpick
    let s : Finset σ := hft.toFinset.attach.image fun x => idx x.1 (hft.mem_toFinset.mp x.2)
    have himg : a '' (s : Set σ) = t := by
      ext x; constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hi
        rw [hidx y (hft.mem_toFinset.mp hy)]
        exact hft.mem_toFinset.mp hy
      · intro hx
        exact ⟨idx x hx, Finset.mem_image.mpr
          ⟨⟨x, hft.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩, hidx x hx⟩
    have hinj : ∀ i ∈ s, ∀ j ∈ s, a i = a j → i = j := by
      intro i hi j hj hij
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hj
      have hyz : y = z := by
        rw [← hidx y (hft.mem_toFinset.mp hy), ← hidx z (hft.mem_toFinset.mp hz), hij]
      subst hyz; rfl
    have htb : IsTranscendenceBasis k (fun i : s => a i.1) := by
      let e : s ≃ t :=
        { toFun := fun i => ⟨a i.1, himg ▸ ⟨i.1, i.2, rfl⟩⟩
          invFun := fun x => ⟨idx x.1 x.2, Finset.mem_image.mpr
            ⟨⟨x.1, hft.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          left_inv := fun i => Subtype.ext (hinj _ (Finset.mem_image.mpr
            ⟨⟨a i.1, hft.mem_toFinset.mpr (himg ▸ ⟨i.1, i.2, rfl⟩)⟩, Finset.mem_attach _ _, rfl⟩)
            i.1 i.2 (hidx _ _))
          right_inv := fun x => Subtype.ext (hidx x.1 x.2) }
      exact ht.comp_equiv e
    refine ⟨s, htb, ?_⟩
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin k (a '' (s : Set σ))) K := by
      have hset : a '' (s : Set σ) = Set.range (fun i : s => a i.1) := by
        ext x; simp [Set.mem_image, Subtype.exists]
      rw [hset]
      exact htb.isAlgebraic_field
    infer_instance
  · haveI : Fact p.Prime := hp
    haveI : CharP k p := hpk
    haveI : ExpChar k p := .prime hp.out
    haveI : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
    have H : ∀ t : Finset K,
        LinearIndepOn k id (t : Set K) → LinearIndepOn k (· ^ p) (t : Set K) := by
      intro t ht
      rw [LinearIndepOn, Fintype.linearIndependent_iff] at ht ⊢
      intro c hc i
      have hroot : ∀ j : t, ∃ r : k, r ^ p = c j :=
        fun j => (frobeniusEquiv k p).surjective (c j)
      choose r hr using hroot
      have hsum : (∑ j : t, r j • (j.1 : K)) ^ p = 0 := by
        have hfrob : (∑ j : t, r j • (j.1 : K)) ^ p = ∑ j : t, (r j • (j.1 : K)) ^ p :=
          map_sum (frobenius K p) _ _
        rw [hfrob]
        have heq : (∑ j : t, (r j • (j.1 : K)) ^ p) = ∑ j : t, c j • (j.1 ^ p) :=
          Finset.sum_congr rfl fun j _ => by
            simp only [Algebra.smul_def, mul_pow, ← map_pow, hr j]
        rw [heq]; exact hc
      have hz : ∑ j : t, r j • (j.1 : K) = 0 := eq_zero_of_pow_eq_zero hsum
      have hr0 := ht r hz i
      rw [← hr i, hr0, zero_pow hp.out.ne_zero]
    have htb_ex : ∃ s : Finset σ, IsTranscendenceBasis k (fun i : s => a i.1) := by
      obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range a)
      have hft : t.Finite := (Set.finite_range a).subset hts
      choose idx hidx using fun x (hx : x ∈ t) => hts hx
      let s : Finset σ := hft.toFinset.attach.image fun x => idx x.1 (hft.mem_toFinset.mp x.2)
      have himg : a '' (s : Set σ) = t := by
        ext x; constructor
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hi
          rw [hidx y (hft.mem_toFinset.mp hy)]; exact hft.mem_toFinset.mp hy
        · intro hx
          exact ⟨idx x hx, Finset.mem_image.mpr
            ⟨⟨x, hft.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩, hidx x hx⟩
      have hinj : ∀ i ∈ s, ∀ j ∈ s, a i = a j → i = j := by
        intro i hi j hj hij
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hj
        have : y = z := by
          rw [← hidx y (hft.mem_toFinset.mp hy), ← hidx z (hft.mem_toFinset.mp hz), hij]
        subst this; rfl
      refine ⟨s, ht.comp_equiv
        { toFun := fun i => ⟨a i.1, himg ▸ ⟨i.1, i.2, rfl⟩⟩
          invFun := fun x => ⟨idx x.1 x.2, Finset.mem_image.mpr
            ⟨⟨x.1, hft.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          left_inv := fun i => Subtype.ext (hinj _ (Finset.mem_image.mpr
            ⟨⟨a i.1, hft.mem_toFinset.mpr (himg ▸ ⟨i.1, i.2, rfl⟩)⟩, Finset.mem_attach _ _, rfl⟩)
            i.1 i.2 (hidx _ _))
          right_inv := fun x => Subtype.ext (hidx x.1 x.2) }⟩
    let score : Finset σ → ℕ := fun s =>
      (Finset.univ.filter fun j : σ =>
        a j ∈ separableClosure (IntermediateField.adjoin k (a '' (s : Set σ))) K).card
    let valid_fs : Finset (Finset σ) :=
      Finset.univ.filter fun s : Finset σ => IsTranscendenceBasis k (fun i : s => a i.1)
    have hv_ne : valid_fs.Nonempty := by
      obtain ⟨s, hs⟩ := htb_ex
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    obtain ⟨s, hs_max⟩ := Finset.exists_maximalFor score valid_fs hv_ne
    have hs_v : IsTranscendenceBasis k (fun i : s => a i.1) := (Finset.mem_filter.mp hs_max.1).2
    refine ⟨s, hs_v, ?_⟩
    rw [← separableClosure.eq_top_iff,
      ← (IntermediateField.restrictScalars_injective k).eq_iff,
      IntermediateField.restrictScalars_top, eq_top_iff, ← hgen,
      IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    by_contra hn
    have hns : n ∉ s := fun h => hn (le_restrictScalars_separableClosure _
      (IntermediateField.subset_adjoin k _ ⟨n, h, rfl⟩))
    have hsep_mono : ∀ (F₁ F₂ : IntermediateField k K),
        F₁ ≤ (separableClosure F₂ K).restrictScalars k →
        ∀ x, x ∈ separableClosure F₁ K → x ∈ separableClosure F₂ K := by
      intro F₁ F₂ hF₁₂ x hx
      let L : IntermediateField k K := (separableClosure F₂ K).restrictScalars k
      letI : Algebra F₁ L := (IntermediateField.inclusion hF₁₂).toAlgebra
      haveI : IsScalarTower F₁ L K := IsScalarTower.of_algebraMap_eq' rfl
      have h1 : IsSeparable L x := IsSeparable.tower_top L hx
      have h2 : x ∈ separableClosure (separableClosure F₂ K) K := h1
      rw [separableClosure.separableClosure_eq_bot] at h2
      obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp h2
      exact y.2
    obtain ⟨i, hi_tb, hi_sep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
        (k := k) (K := K) (a := a) p hp.out H (s : Set σ) n hs_v hns
    have hi_tb' : IsTranscendenceBasis k (fun j : (insert n s \ {i} : Finset σ) => a j.1) := by
      let e_set : (insert n s \ {i} : Finset σ) ≃ ↥(insert n (s : Set σ) \ {i}) :=
        { toFun := fun j => ⟨j.1, by
            have hj := Finset.mem_sdiff.mp j.2
            refine ⟨?_, ?_⟩
            · rcases Finset.mem_insert.mp hj.1 with h | hs
              · rw [h]; exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ hs
            · exact Finset.notMem_singleton.mp hj.2⟩
          invFun := fun j => ⟨j.1, by
            have hj := j.2
            refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hj.2⟩
            rcases hj.1 with h | hs
            · rw [h]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hs⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact hi_tb.comp_equiv e_set
    let F₁ := IntermediateField.adjoin k (a '' (s : Set σ))
    let F₂ := IntermediateField.adjoin k (a '' ((insert n s \ {i} : Finset σ) : Set σ))
    have hi_sep' : a i ∈ separableClosure F₂ K := by
      have heq_set : a '' ((insert n s \ {i} : Finset σ) : Set σ) =
          a '' (insert n (s : Set σ) \ {i}) := by
        ext x; constructor
        · rintro ⟨l, hl, rfl⟩
          have hl' := Finset.mem_sdiff.mp hl
          refine ⟨l, ⟨?_, Finset.notMem_singleton.mp hl'.2⟩, rfl⟩
          rcases Finset.mem_insert.mp hl'.1 with h | hs
          · rw [h]; exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ hs
        · rintro ⟨l, hl, rfl⟩
          refine ⟨l, Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hl.2⟩, rfl⟩
          rcases hl.1 with h | hs
          · rw [h]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hs
      have hF₂_eq : F₂ = IntermediateField.adjoin k (a '' (insert n (s : Set σ) \ {i})) :=
        congrArg (IntermediateField.adjoin k) heq_set
      change IsSeparable F₂ (a i)
      have hsep : (minpoly (IntermediateField.adjoin k (a '' (insert n (s : Set σ) \ {i}))) (a i)).Separable := hi_sep
      let eF : IntermediateField.adjoin k (a '' (insert n (s : Set σ) \ {i})) ≃ₐ[k] F₂ :=
        IntermediateField.equivOfEq hF₂_eq.symm
      have hmap : Polynomial.aeval (a i) ((minpoly _ (a i)).map eF.toRingHom) = 0 := by
        change Polynomial.eval₂ (algebraMap F₂ K) (a i) ((minpoly _ (a i)).map eF.toRingHom) = 0
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval _ _
      exact Polynomial.Separable.of_dvd hsep.map (minpoly.dvd F₂ (a i) hmap)
    have hsc_lt : score s < score (insert n s \ {i}) := by
      have hsub : (Finset.univ.filter fun j : σ => a j ∈ separableClosure F₁ K) ⊂
          (Finset.univ.filter fun j : σ => a j ∈ separableClosure F₂ K) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hle : F₁ ≤ (separableClosure F₂ K).restrictScalars k := by
            refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
            obtain ⟨l, hl, rfl⟩ := hx
            by_cases hli : l = i
            · subst hli; exact hi_sep'
            · exact le_restrictScalars_separableClosure F₂
                (IntermediateField.subset_adjoin k _ ⟨l, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_insert_of_mem hl, Finset.notMem_singleton.mpr hli⟩, rfl⟩)
          exact hsep_mono F₁ F₂ hle (a j) hj
        · intro heq
          apply hn
          have hmem : n ∈ Finset.univ.filter (fun j : σ => a j ∈ separableClosure F₂ K) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hni : n = i
            · subst hni; exact hi_sep'
            · exact le_restrictScalars_separableClosure F₂
                (IntermediateField.subset_adjoin k _ ⟨n, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_insert_self n s, Finset.notMem_singleton.mpr hni⟩, rfl⟩)
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2
      exact Finset.card_lt_card hsub
    have hmem_v : insert n s \ {i} ∈ valid_fs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_tb'⟩
    exact not_lt_of_ge (hs_max.2 hmem_v hsc_lt.le) hsc_lt

/-- Pseudo-division by a nonzero polynomial `P` over a commutative ring `R`:
for every `H : Polynomial R`, there exist `k : ℕ`, `Q R₀ : Polynomial R` such that
`C (P.leadingCoeff ^ k) * H = Q * P + R₀` and `R₀ = 0 ∨ R₀.natDegree < P.natDegree`. -/
lemma poly_pseudo_div {R : Type} [CommRing R] (P H : Polynomial R) (hP : P ≠ 0) :
    ∃ (k : ℕ) (Q R₀ : Polynomial R),
      Polynomial.C (P.leadingCoeff ^ k) * H = Q * P + R₀ ∧
      (R₀ = 0 ∨ R₀.natDegree < P.natDegree) := by
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hH : H = 0
    · exact ⟨0, 0, 0, by simp [hH], Or.inl rfl⟩
    by_cases hlt : H.natDegree < P.natDegree
    · exact ⟨0, 0, H, by simp, Or.inr hlt⟩
    push_neg at hlt
    let H' : Polynomial R :=
      Polynomial.C P.leadingCoeff * H -
        Polynomial.C H.leadingCoeff * Polynomial.X ^ (H.natDegree - P.natDegree) * P
    have hkill : H'.coeff H.natDegree = 0 := by
      simp only [H', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_X_pow_mul']
      rw [if_pos (by omega), show H.natDegree - (H.natDegree - P.natDegree) = P.natDegree by omega,
        Polynomial.coeff_natDegree, Polynomial.coeff_natDegree, mul_comm, sub_self]
    have hdeg_le : ∀ d, H.natDegree < d → H'.coeff d = 0 := by
      intro d hd
      simp only [H', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_X_pow_mul']
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero, zero_sub, neg_eq_zero]
      by_cases hsub : H.natDegree - P.natDegree ≤ d
      · rw [if_pos hsub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · rw [if_neg hsub, mul_zero]
    by_cases hH'0 : H' = 0
    · refine ⟨1, Polynomial.C H.leadingCoeff * Polynomial.X ^ (H.natDegree - P.natDegree), 0, ?_,
        Or.inl rfl⟩
      rw [pow_one, add_zero]
      exact sub_eq_zero.mp hH'0
    · have hH'_lt : H'.natDegree < n := by
        rw [← hn]
        by_contra hge; push_neg at hge
        have heq : H'.natDegree = H.natDegree := by
          apply le_antisymm _ hge
          by_contra hgt; push_neg at hgt
          exact Polynomial.leadingCoeff_ne_zero.mpr hH'0 (hdeg_le H'.natDegree hgt)
        exact Polynomial.leadingCoeff_ne_zero.mpr hH'0 (by rw [Polynomial.leadingCoeff, heq]; exact hkill)
      obtain ⟨k, Q, R₀, heq, hrem⟩ := ih H'.natDegree hH'_lt H' rfl
      refine ⟨k + 1, Polynomial.C (P.leadingCoeff ^ k) *
          (Polynomial.C H.leadingCoeff * Polynomial.X ^ (H.natDegree - P.natDegree)) + Q, R₀, ?_, hrem⟩
      rw [pow_succ', map_mul, mul_assoc, mul_left_comm (Polynomial.C P.leadingCoeff)]
      have h1 : Polynomial.C P.leadingCoeff * H =
          H' + Polynomial.C H.leadingCoeff * Polynomial.X ^ (H.natDegree - P.natDegree) * P := by
        simp [H']
      rw [h1, mul_add, heq]
      ring

private lemma sum_lin_repack {k K α β : Type} [Semiring k] [AddCommMonoid K] [Module k K]
    [Fintype α] [DecidableEq β] (S : Finset K) (f : α → β) (g : K → α) (c : K → k) (m : α → K)
    (hf : Function.Injective f) (hm : ∀ y ∈ S, m (g y) = y) :
    ∑ i : α, (∑ y ∈ S, if f (g y) = f i then c y else 0) • m i = ∑ y ∈ S, c y • y := by
  have h1 : (∑ i : α, (∑ y ∈ S, if f (g y) = f i then c y else 0) • m i) =
      ∑ i : α, ∑ y ∈ S, (if f (g y) = f i then c y else 0) • m i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_smul
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_eq_single (g y)]
  · rw [if_pos rfl, hm y hy]
  · intro i _ hne
    rw [if_neg (fun he => hne (hf he.symm)), zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_compl_equiv {β M : Type} [AddCommMonoid M] [Fintype β] [DecidableEq β]
    (s : Finset β) {c : ℕ} (e : Fin (c + 1) ≃ (sᶜ : Finset β)) (f : β → M) :
    ∑ l ∈ sᶜ, f l = ∑ j : Fin (c + 1), f (e j).1 :=
  (Finset.sum_coe_sort sᶜ f).symm.trans
    (Fintype.sum_equiv e.symm _ _ fun _ => by simp)

private lemma jac_slice_from_prim
    {k σ : Type} [Field k] [Fintype σ] [DecidableEq σ]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    {K : Type} [Field K] [Algebra k K]
    (mk : σ → K)
    (hmem_I_iff : ∀ p : MvPolynomial σ k, p ∈ I ↔ aeval mk p = 0)
    (s : Finset σ)
    (F : IntermediateField k K)
    (hIntF : Algebra.IsIntegral F K) (hSepF : Algebra.IsSeparable F K)
    (evS : MvPolynomial s k →ₐ[k] K)
    (hevS_inj : Function.Injective evS)
    (hevS_eq : ∀ a : MvPolynomial s k, evS a = aeval (fun i : s => mk i.1) a)
    (evF : MvPolynomial s k →+* F)
    (hevF_inj : Function.Injective evF)
    (hevF_val : ∀ a : MvPolynomial s k, (evF a : K) = evS a)
    (hclear_poly : ∀ u : Polynomial F, ∃ (d : MvPolynomial s k) (v : Polynomial (MvPolynomial s k)),
      d ≠ 0 ∧ Polynomial.C (evF d) * u = v.map evF)
    {c : ℕ} (e : Fin (c + 1) ≃ (sᶜ : Finset σ))
    (j₀ : Fin (c + 1)) (cv : σ → k) (hcv_j₀ : cv (e j₀).1 = 1)
    (θ : K)
    (hθ_eq_sum : ∑ l ∈ (sᶜ : Finset σ), cv l • mk l = θ)
    (hθ_prim : IntermediateField.adjoin F {θ} = ⊤) :
    ∃ (c' : ℕ) (cols : Fin c' ↪ σ) (g : Fin c' → MvPolynomial σ k) (D : MvPolynomial σ k),
      (∀ i, g i ∈ I) ∧
      D ∉ I ∧
      (∀ h ∈ I, ∃ M : ℕ, D ^ M * h ∈ Ideal.span (Set.range g)) ∧
      (Matrix.of fun i j : Fin c' => pderiv (cols j) (g i)).det ∉ I := by
  classical
  let As := MvPolynomial s k
  let cols_fs : Finset σ := sᶜ
  let cols : Fin (c + 1) ↪ σ := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
  have hcols_not_s : ∀ i : Fin (c + 1), cols i ∉ s := fun i => Finset.mem_compl.mp (e i).2
  have hθ_int : IsIntegral F θ := hIntF.isIntegral θ
  obtain ⟨bP, P, hbP_ne, hP_map⟩ := hclear_poly (minpoly F θ)
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hP_map
    rcases mul_eq_zero.mp hP_map with hc0 | hm0
    · exact hbP_ne ((map_eq_zero_iff evF hevF_inj).mp (Polynomial.C_eq_zero.mp hc0))
    · exact minpoly.ne_zero hθ_int hm0
  have hP_deg : P.natDegree = (minpoly F θ).natDegree := by
    have := congrArg Polynomial.natDegree hP_map
    rw [Polynomial.natDegree_C_mul ((map_ne_zero_iff evF hevF_inj).mpr hbP_ne),
      Polynomial.natDegree_map_eq_of_injective hevF_inj] at this
    exact this.symm
  have hP_lc : P.leadingCoeff = bP := by
    apply hevF_inj
    have h1 := congrArg (fun q : Polynomial F => q.coeff (minpoly F θ).natDegree) hP_map
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, (minpoly.monic hθ_int).leadingCoeff,
      mul_one, Polynomial.coeff_map] at h1
    rw [Polynomial.leadingCoeff, hP_deg, h1]
  have hsubst_ev : ∀ u : Polynomial As,
      aeval mk (substLin s cv cols_fs u) =
        Polynomial.eval₂ (algebraMap F K) θ (u.map evF) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
    | monomial n a =>
      simp only [substLin, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.map_monomial,
        map_mul, map_pow, aeval_rename]
      have hθ_eq : aeval mk (∑ l ∈ cols_fs, C (cv l) * X l) = θ := by
        simp only [map_sum, map_mul, aeval_C, aeval_X]
        change ∑ l ∈ sᶜ, algebraMap k K (cv l) * mk l = θ
        simp_rw [← Algebra.smul_def]
        exact hθ_eq_sum
      rw [hθ_eq]
      change aeval (fun i : s => mk i.1) a * θ ^ n = (evF a : K) * θ ^ n
      rw [hevF_val a, hevS_eq a]
  have hθ_pow_mem : ∀ i : Fin (c + 1), ∃ (d : As) (q : Polynomial As),
      d ≠ 0 ∧ aeval mk (rename Subtype.val d * X (cols i) - substLin s cv cols_fs q) = 0 := by
    intro i
    have hmem : mk (cols i) ∈ Algebra.adjoin F {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int.isAlgebraic,
        hθ_prim]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨qF, hqF⟩ := hmem
    obtain ⟨d, q, hd, hdq⟩ := hclear_poly qF
    refine ⟨d, q, hd, ?_⟩
    rw [map_sub, map_mul, aeval_rename, hsubst_ev, ← hdq, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, aeval_X,
      show mk ∘ (Subtype.val : s → σ) = fun j : s => mk j.1 from rfl,
      ← hevS_eq d, ← hevF_val d]
    change (evF d : K) * mk (cols i) - (evF d : K) * Polynomial.aeval θ qF = 0
    rw [show (Polynomial.aeval θ) qF = mk (cols i) from hqF, sub_self]
  choose d_arr q_arr hd_ne hrel_zero using hθ_pow_mem
  let g : Fin (c + 1) → MvPolynomial σ k := fun i =>
    if i = j₀ then substLin s cv cols_fs P
    else rename Subtype.val (d_arr i) * X (cols i) - substLin s cv cols_fs (q_arr i)
  let D_as : As := bP * ∏ i ∈ Finset.univ.erase j₀, d_arr i
  let D : MvPolynomial σ k := rename Subtype.val D_as
  have hD_as_ne : D_as ≠ 0 :=
    mul_ne_zero hbP_ne (Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i)
  have hD_not_I : D ∉ I := by
    rw [hmem_I_iff, aeval_rename,
      show mk ∘ (Subtype.val : s → σ) = fun i : s => mk i.1 from rfl, ← hevS_eq]
    exact (map_ne_zero_iff evS hevS_inj).mpr hD_as_ne
  have hg_mem : ∀ i, g i ∈ I := by
    intro i
    rw [hmem_I_iff]
    by_cases hi : i = j₀
    · simp only [g, hi, ↓reduceIte]
      rw [hsubst_ev, ← hP_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change (evF bP : K) * Polynomial.aeval θ (minpoly F θ) = 0
      rw [minpoly.aeval, mul_zero]
    · simp only [g, hi, ↓reduceIte]
      exact hrel_zero i
  have hP'_not_I : substLin s cv cols_fs P.derivative ∉ I := by
    rw [hmem_I_iff, hsubst_ev]
    have hd_map : P.derivative.map evF = Polynomial.C (evF bP) * (minpoly F θ).derivative := by
      rw [← Polynomial.derivative_map, ← hP_map, Polynomial.derivative_C_mul]
    rw [hd_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    apply mul_ne_zero
    · change (evF bP : K) ≠ 0
      rw [hevF_val]
      exact (map_ne_zero_iff evS hevS_inj).mpr hbP_ne
    · have hsep_θ : IsSeparable F θ := hSepF.1 θ
      have hmd_ne : (minpoly F θ).derivative ≠ 0 := by
        intro h0
        have hcop : IsCoprime (minpoly F θ) 0 := h0 ▸ hsep_θ
        have hu : IsUnit (minpoly F θ) := isCoprime_zero_right.mp hcop
        exact (minpoly.irreducible hθ_int).not_isUnit hu
      change Polynomial.aeval θ (minpoly F θ).derivative ≠ 0
      intro h0
      have hdvd := minpoly.dvd F θ h0
      have hdeg_lt := Polynomial.natDegree_derivative_lt (p := minpoly F θ) fun he =>
        hmd_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero he, Polynomial.derivative_C])
      exact absurd (Polynomial.natDegree_le_of_dvd hdvd hmd_ne) (not_le_of_gt hdeg_lt)
  have hjac_not_I : (Matrix.of fun i j : Fin (c + 1) => pderiv (cols j) (g i)).det ∉ I := by
    have hmat : (Matrix.of fun i j : Fin (c + 1) => pderiv (cols j) (g i)) =
        Matrix.of fun i j : Fin (c + 1) =>
          if i = j₀ then substLin s cv cols_fs P.derivative * C (cv (cols j))
          else (if i = j then rename Subtype.val (d_arr i) else 0) -
            substLin s cv cols_fs (q_arr i).derivative * C (cv (cols j)) := by
      ext i j
      by_cases hi : i = j₀
      · simp only [Matrix.of_apply, g, hi, ↓reduceIte]
        rw [pderiv_substLin s cols_fs cv P (cols j) (hcols_not_s j) (e j).2, mul_comm]
      · simp only [Matrix.of_apply, g, hi, ↓reduceIte]
        rw [pderiv_rel s cols_fs cv (d_arr i) (q_arr i) (cols i) (cols j) (hcols_not_s j) (e j).2]
        simp [cols.injective.eq_iff, mul_comm]
    rw [hmat, det_prim_jac j₀ _ (fun j => C (cv (cols j)))
      (show C (cv (e j₀).1) = 1 by rw [hcv_j₀, map_one])]
    intro hmem
    rcases (inferInstance : I.IsPrime).mem_or_mem hmem with h1 | h2
    · exact hP'_not_I h1
    · obtain ⟨i, _, hdi⟩ := (inferInstance : I.IsPrime).prod_mem_iff.mp h2
      rw [hmem_I_iff, aeval_rename,
        show mk ∘ (Subtype.val : s → σ) = fun j : s => mk j.1 from rfl, ← hevS_eq] at hdi
      exact hd_ne i (hevS_inj (hdi.trans (map_zero _).symm))
  refine ⟨c + 1, cols, g, D, hg_mem, hD_not_I, ?_, hjac_not_I⟩
  let G := Ideal.span (Set.range g)
  let D₀_as : As := ∏ i ∈ Finset.univ.erase j₀, d_arr i
  let D₀ : MvPolynomial σ k := rename Subtype.val D₀_as
  have hX_poly : ∀ u : σ, ∃ (t : ℕ) (r : Polynomial As),
      D₀ ^ t * X u - substLin s cv cols_fs r ∈ G := by
    intro u
    by_cases hu : u ∈ s
    · exact ⟨0, Polynomial.C (X ⟨u, hu⟩), by simp [substLin]⟩
    · let i : Fin (c + 1) := e.symm ⟨u, Finset.mem_compl.mpr hu⟩
      have hui : cols i = u := by
        show (e (e.symm ⟨u, Finset.mem_compl.mpr hu⟩)).1 = u
        rw [Equiv.apply_symm_apply]
      rw [← hui]
      by_cases hi : i = j₀
      · let other := Finset.univ.erase j₀
        let r_sum : Polynomial As :=
          Polynomial.C D₀_as * Polynomial.X -
            ∑ j ∈ other, Polynomial.C (cv (cols j) • ∏ l ∈ other.erase j, d_arr l) * q_arr j
        refine ⟨1, r_sum, ?_⟩
        rw [pow_one, hi]
        have hlin : D₀ * X (cols j₀) - substLin s cv cols_fs r_sum =
            -(∑ j ∈ other, C (cv (cols j)) *
                rename Subtype.val (∏ l ∈ other.erase j, d_arr l) * g j) := by
          have hθ_split : ∑ j : Fin (c + 1), C (cv (cols j)) * X (cols j) =
              X (cols j₀) + ∑ j ∈ other, C (cv (cols j)) * X (cols j) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
              show C (cv (cols j₀)) = 1 by rw [show cols j₀ = (e j₀).1 from rfl, hcv_j₀, map_one],
              one_mul]
          have hsub_eq : substLin s cv cols_fs r_sum =
              D₀ * (X (cols j₀) + ∑ j ∈ other, C (cv (cols j)) * X (cols j)) -
                ∑ j ∈ other, C (cv (cols j)) *
                  rename Subtype.val (∏ l ∈ other.erase j, d_arr l) *
                  substLin s cv cols_fs (q_arr j) := by
            simp only [r_sum, map_sub, map_mul, map_sum, substLin, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C, Polynomial.eval₂_X, D₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            have hsum_eq : ∑ l ∈ cols_fs, C (cv l) * X l =
                X (cols j₀) + ∑ j ∈ other, C (cv (cols j)) * X (cols j) := by
              rw [← hθ_split]
              exact sum_compl_equiv s e (fun l => C (cv l) * X l)
            rw [hsum_eq]
            refine congrArg (fun z =>
              D₀ * (X (cols j₀) + ∑ j ∈ other, C (cv (cols j)) * X (cols j)) - z) ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            have hc_eq : rename Subtype.val (cv (cols j) • ∏ l ∈ other.erase j, d_arr l) =
                C (cv (cols j)) * rename Subtype.val (∏ l ∈ other.erase j, d_arr l) := by
              rw [Algebra.smul_def, map_mul]
              congr 1
              exact rename_C Subtype.val (cv (cols j))
            exact congrArg (fun x => x * _) hc_eq
          rw [hsub_eq]
          have hterm : ∀ j ∈ other,
              D₀ * (C (cv (cols j)) * X (cols j)) =
                C (cv (cols j)) * rename Subtype.val (∏ l ∈ other.erase j, d_arr l) *
                  (rename Subtype.val (d_arr j) * X (cols j)) := by
            intro j hj
            have hD₀_fac : D₀_as = (∏ l ∈ other.erase j, d_arr l) * d_arr j := by
              dsimp only [D₀_as]
              rw [← Finset.mul_prod_erase other _ hj, mul_comm]
            simp only [D₀, hD₀_fac, map_mul]; ring
          have hsum_split : D₀ * ∑ j ∈ other, C (cv (cols j)) * X (cols j) =
              ∑ j ∈ other, C (cv (cols j)) * rename Subtype.val (∏ l ∈ other.erase j, d_arr l) *
                (rename Subtype.val (d_arr j) * X (cols j)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
          rw [mul_add, hsum_split]
          have hsum_g : ∑ j ∈ other, C (cv (cols j)) *
                rename Subtype.val (∏ l ∈ other.erase j, d_arr l) * g j =
              (∑ j ∈ other, C (cv (cols j)) * rename Subtype.val (∏ l ∈ other.erase j, d_arr l) *
                (rename Subtype.val (d_arr j) * X (cols j))) -
              (∑ j ∈ other, C (cv (cols j)) * rename Subtype.val (∏ l ∈ other.erase j, d_arr l) *
                substLin s cv cols_fs (q_arr j)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j hj => by
              simp only [g, Finset.ne_of_mem_erase hj, ↓reduceIte]; ring
          rw [hsum_g]; ring
        rw [hlin]
        exact G.neg_mem (G.sum_mem fun j _ => G.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩))
      · let u₀_as : As := ∏ l ∈ (Finset.univ.erase j₀).erase i, d_arr l
        refine ⟨1, Polynomial.C u₀_as * q_arr i, ?_⟩
        rw [pow_one]
        have heq : D₀ * X (cols i) - substLin s cv cols_fs (Polynomial.C u₀_as * q_arr i) =
            rename Subtype.val u₀_as * g i := by
          have hgi : g i = rename Subtype.val (d_arr i) * X (cols i) -
              substLin s cv cols_fs (q_arr i) := by simp [g, hi]
          have hD₀_eq : D₀ = rename Subtype.val u₀_as * rename Subtype.val (d_arr i) := by
            simp only [D₀, D₀_as, u₀_as, ← map_mul]
            congr 1; rw [mul_comm]
            exact (Finset.mul_prod_erase (Finset.univ.erase j₀) d_arr
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).symm
          rw [hgi, map_mul, hD₀_eq]
          simp only [substLin, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring
        rw [heq]
        exact G.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  have hpoly_all : ∀ h : MvPolynomial σ k, ∃ (t : ℕ) (H : Polynomial As),
      D₀ ^ t * h - substLin s cv cols_fs H ∈ G := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C r => exact ⟨0, Polynomial.C (C r), by simp [substLin]⟩
    | add p q hp hq =>
      obtain ⟨t₁, H₁, h₁⟩ := hp
      obtain ⟨t₂, H₂, h₂⟩ := hq
      refine ⟨max t₁ t₂,
        Polynomial.C (D₀_as ^ (max t₁ t₂ - t₁)) * H₁ +
        Polynomial.C (D₀_as ^ (max t₁ t₂ - t₂)) * H₂, ?_⟩
      have heq : D₀ ^ max t₁ t₂ * (p + q) -
          substLin s cv cols_fs (Polynomial.C (D₀_as ^ (max t₁ t₂ - t₁)) * H₁ +
            Polynomial.C (D₀_as ^ (max t₁ t₂ - t₂)) * H₂) =
          D₀ ^ (max t₁ t₂ - t₁) * (D₀ ^ t₁ * p - substLin s cv cols_fs H₁) +
          D₀ ^ (max t₁ t₂ - t₂) * (D₀ ^ t₂ * q - substLin s cv cols_fs H₂) := by
        have e1 : D₀ ^ max t₁ t₂ = D₀ ^ (max t₁ t₂ - t₁) * D₀ ^ t₁ := by
          rw [← pow_add]; congr 1; omega
        have e2 : D₀ ^ max t₁ t₂ = D₀ ^ (max t₁ t₂ - t₂) * D₀ ^ t₂ := by
          rw [← pow_add]; congr 1; omega
        have sc1 : substLin s cv cols_fs (Polynomial.C (D₀_as ^ (max t₁ t₂ - t₁))) =
            D₀ ^ (max t₁ t₂ - t₁) := by simp [substLin, D₀, map_pow]
        have sc2 : substLin s cv cols_fs (Polynomial.C (D₀_as ^ (max t₁ t₂ - t₂))) =
            D₀ ^ (max t₁ t₂ - t₂) := by simp [substLin, D₀, map_pow]
        rw [map_add, map_mul, map_mul, sc1, sc2, mul_add]
        have hp1 : D₀ ^ max t₁ t₂ * p = D₀ ^ (max t₁ t₂ - t₁) * (D₀ ^ t₁ * p) := by
          rw [e1, mul_assoc]
        have hq1 : D₀ ^ max t₁ t₂ * q = D₀ ^ (max t₁ t₂ - t₂) * (D₀ ^ t₂ * q) := by
          rw [e2, mul_assoc]
        rw [hp1, hq1]; ring
      rw [heq]
      exact G.add_mem (G.mul_mem_left _ h₁) (G.mul_mem_left _ h₂)
    | mul_X p u hp =>
      obtain ⟨t₁, H₁, h₁⟩ := hp
      obtain ⟨t₂, H₂, h₂⟩ := hX_poly u
      refine ⟨t₁ + t₂, H₁ * H₂, ?_⟩
      have heq : D₀ ^ (t₁ + t₂) * (p * X u) - substLin s cv cols_fs (H₁ * H₂) =
          (D₀ ^ t₁ * p - substLin s cv cols_fs H₁) * (D₀ ^ t₂ * X u) +
          substLin s cv cols_fs H₁ * (D₀ ^ t₂ * X u - substLin s cv cols_fs H₂) := by
        rw [pow_add, map_mul]; ring
      rw [heq]
      exact G.add_mem (G.mul_mem_right _ h₁) (G.mul_mem_left _ h₂)
  intro h hh
  obtain ⟨t, H, htH⟩ := hpoly_all h
  obtain ⟨m, Qp, R₀, hdiv, hrem⟩ := poly_pseudo_div P H hP_ne
  have hH_mem : substLin s cv cols_fs H ∈ I := by
    have hG_le : G ≤ I := Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hg_mem i
    have := I.sub_mem (I.mul_mem_left (D₀ ^ t) hh) (hG_le htH)
    simpa using this
  have hR₀_zero : R₀ = 0 := by
    rcases hrem with h0 | hlt
    · exact h0
    · have hR_ev : Polynomial.aeval θ (R₀.map evF) = 0 := by
        have h1 : Polynomial.eval₂ (algebraMap F K) θ (H.map evF) = 0 := by
          rw [← hsubst_ev]; exact (hmem_I_iff _).mp hH_mem
        have h2 : Polynomial.eval₂ (algebraMap F K) θ (P.map evF) = 0 := by
          rw [← hP_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
          change (evF bP : K) * Polynomial.aeval θ (minpoly F θ) = 0
          rw [minpoly.aeval, mul_zero]
        have h3 := congrArg (fun u : Polynomial As =>
          Polynomial.eval₂ (algebraMap F K) θ (u.map evF)) hdiv
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
          Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_C, h1, h2,
          mul_zero, zero_add] at h3
        exact h3.symm
      by_contra hRne
      have hRm_ne : R₀.map evF ≠ 0 := fun h0 =>
        hRne (Polynomial.map_injective evF hevF_inj (by rwa [Polynomial.map_zero]))
      have hdvd := minpoly.dvd F θ hR_ev
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hRm_ne
      have hdeg_eq : (R₀.map evF).natDegree = R₀.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hevF_inj R₀
      omega
  rw [hR₀_zero, add_zero, hP_lc] at hdiv
  have hsub_H : (rename Subtype.val bP) ^ m * substLin s cv cols_fs H ∈ G := by
    have := congrArg (substLin s cv cols_fs) hdiv
    simp only [map_mul, substLin, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [show (rename Subtype.val bP) ^ m * substLin s cv cols_fs H =
        substLin s cv cols_fs Qp * g j₀ by simpa [g, substLin] using this]
    exact G.mul_mem_left _ (Ideal.subset_span ⟨j₀, rfl⟩)
  refine ⟨max m t, ?_⟩
  have hfac : D ^ max m t * h =
      (rename Subtype.val bP) ^ (max m t - m) * D₀ ^ (max m t - t) *
      (((rename Subtype.val bP) ^ m * (D₀ ^ t * h - substLin s cv cols_fs H)) +
        ((rename Subtype.val bP) ^ m * substLin s cv cols_fs H)) := by
    have hD_eq : D = rename Subtype.val bP * D₀ := by
      dsimp only [D, D_as, D₀, D₀_as]; exact map_mul _ _ _
    have em : (rename Subtype.val bP) ^ max m t =
        (rename Subtype.val bP) ^ (max m t - m) * (rename Subtype.val bP) ^ m := by
      rw [← pow_add]; congr 1; omega
    have et : D₀ ^ max m t = D₀ ^ (max m t - t) * D₀ ^ t := by
      rw [← pow_add]; congr 1; omega
    calc D ^ max m t * h
        = (rename Subtype.val bP) ^ max m t * D₀ ^ max m t * h := by rw [hD_eq, mul_pow]
      _ = ((rename Subtype.val bP) ^ (max m t - m) * (rename Subtype.val bP) ^ m) *
          (D₀ ^ (max m t - t) * D₀ ^ t) * h := by rw [em, et]
      _ = (rename Subtype.val bP) ^ (max m t - m) * D₀ ^ (max m t - t) *
          (((rename Subtype.val bP) ^ m * (D₀ ^ t * h - substLin s cv cols_fs H)) +
            ((rename Subtype.val bP) ^ m * substLin s cv cols_fs H)) := by ring
  rw [hfac]
  exact G.mul_mem_left _ (G.add_mem (G.mul_mem_left _ htH) hsub_H)

private lemma clear_poly_of_adjoin
    {k σ : Type} [Field k] [Fintype σ]
    {K : Type} [Field K] [Algebra k K]
    (mk : σ → K) (s : Finset σ)
    (hs_inj : Function.Injective (aeval (fun i : s => mk i.1) : MvPolynomial s k →ₐ[k] K)) :
    let F := IntermediateField.adjoin k (mk '' (s : Set σ))
    let evS : MvPolynomial s k →ₐ[k] K := aeval (fun i : s => mk i.1)
    let evF : MvPolynomial s k →+* F := evS.toRingHom.codRestrict F (fun a => by
      induction a using MvPolynomial.induction_on with
      | C r =>
        change aeval (fun i : s => mk i.1) (C r) ∈ F
        rw [aeval_C]; exact IntermediateField.algebraMap_mem F r
      | add p q hp hq =>
        rw [map_add]; exact IntermediateField.add_mem F hp hq
      | mul_X p i hp =>
        change aeval (fun i : s => mk i.1) (p * X i) ∈ F
        rw [map_mul, aeval_X]
        exact IntermediateField.mul_mem F hp
          (IntermediateField.subset_adjoin k _ ⟨i.1, i.2, rfl⟩))
    ∀ u : Polynomial F, ∃ (d : MvPolynomial s k) (v : Polynomial (MvPolynomial s k)),
      d ≠ 0 ∧ Polynomial.C (evF d) * u = v.map evF := by
  classical
  intro F evS evF
  have hevF_inj : Function.Injective evF := fun a b h => hs_inj (congrArg Subtype.val h)
  have hF_frac : ∀ x : F, ∃ (p q : MvPolynomial s k), q ≠ 0 ∧ x = evF p / evF q := by
    let sub : IntermediateField k K :=
      { carrier := {y | ∃ p q : MvPolynomial s k, q ≠ 0 ∧ y = evS p / evS q}, add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          have h1 : evS q₁ ≠ 0 := (map_ne_zero_iff evS hs_inj).mpr hq₁
          have h2 : evS q₂ ≠ 0 := (map_ne_zero_iff evS hs_inj).mpr hq₂
          simp only [map_add, map_mul]; field_simp
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by simp [map_mul, div_mul_div_comm]⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hp]⟩
          · exact ⟨q, p, hp, by simp [inv_div]⟩
        algebraMap_mem' := fun r => ⟨C r, 1, one_ne_zero, by
          dsimp only [evS]; rw [aeval_C, map_one, div_one]⟩ }
    have hle : F ≤ sub := IntermediateField.adjoin_le_iff.mpr fun y hy => by
      obtain ⟨i, hi, rfl⟩ := hy
      exact ⟨X ⟨i, hi⟩, 1, one_ne_zero, by
        dsimp only [evS]; rw [aeval_X, map_one, div_one]⟩
    intro x
    obtain ⟨p, q, hq, hx⟩ := hle x.2
    exact ⟨p, q, hq, Subtype.ext (by simpa [evF] using hx)⟩
  intro u
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, v₁, hd₁, h₁⟩ := hp
    obtain ⟨d₂, v₂, hd₂, h₂⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C d₂ * v₁ + Polynomial.C d₁ * v₂, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, map_mul, Polynomial.C_mul, mul_add]
    rw [← h₁, ← h₂]; ring
  | monomial n a =>
    obtain ⟨p, q, hq, ha⟩ := hF_frac a
    refine ⟨q, Polynomial.monomial n p, hq, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, ha]
    rw [mul_div_cancel₀ _ ((map_ne_zero_iff evF hevF_inj).mpr hq)]

/-- Main theorem of `SmoothFiber.lean`: for any prime ideal `I` in `k[σ]` over an algebraically
closed field `k`, there exist `c` polynomials `g : Fin c → k[σ]` in `I`, a denominator `D ∉ I`,
and `c` column indices `cols : Fin c ↪ σ` such that:
1. For every `h ∈ I`, some power `D ^ M * h` lies in `Ideal.span (Set.range g)`.
2. The `c × c` Jacobian determinant `det (i, j ↦ pderiv (cols j) (g i))` is nonzero mod `I`. -/
theorem exists_jac_slice_prime
    {k σ : Type} [Field k] [IsAlgClosed k] [Fintype σ] [DecidableEq σ]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    ∃ (c : ℕ) (cols : Fin c ↪ σ) (g : Fin c → MvPolynomial σ k) (D : MvPolynomial σ k),
      (∀ i, g i ∈ I) ∧
      D ∉ I ∧
      (∀ h ∈ I, ∃ M : ℕ, D ^ M * h ∈ Ideal.span (Set.range g)) ∧
      (Matrix.of fun i j : Fin c => pderiv (cols j) (g i)).det ∉ I := by
  classical
  let Q := MvPolynomial σ k ⧸ I
  let K := FractionRing Q
  let mk : σ → K := fun i => algebraMap Q K (Ideal.Quotient.mk I (X i))
  have hmk_ev : ∀ p : MvPolynomial σ k, aeval mk p = algebraMap Q K (Ideal.Quotient.mk I p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [aeval_C]
      exact (IsScalarTower.algebraMap_apply k Q K r).symm
    | add a b ha hb =>
      rw [map_add (aeval mk), show Ideal.Quotient.mk I (a + b) =
        Ideal.Quotient.mk I a + Ideal.Quotient.mk I b from rfl, RingHom.map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul (aeval mk), aeval_X, show Ideal.Quotient.mk I (a * X i) =
        Ideal.Quotient.mk I a * Ideal.Quotient.mk I (X i) from rfl, RingHom.map_mul, ha]
  have hmem_I_iff : ∀ p : MvPolynomial σ k, p ∈ I ↔ aeval mk p = 0 := by
    intro p
    rw [hmk_ev, map_eq_zero_iff _ (IsFractionRing.injective Q K), Ideal.Quotient.eq_zero_iff_mem]
  have hgen : IntermediateField.adjoin k (Set.range mk) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors Q) x
    have hin : ∀ q : Q, algebraMap Q K q ∈ IntermediateField.adjoin k (Set.range mk) := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [← hmk_ev]
      induction p using MvPolynomial.induction_on with
      | C r =>
        rw [aeval_C]; exact IntermediateField.algebraMap_mem _ r
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add (aeval mk)]; exact IntermediateField.add_mem _ h₁ h₂
      | mul_X p i hp =>
        rw [map_mul (aeval mk), aeval_X]
        exact IntermediateField.mul_mem _ hp (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    have hdiv : x = algebraMap Q K a / algebraMap Q K b.1 :=
      (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)).mpr hb
    exact hdiv ▸ IntermediateField.div_mem _ (hin a) (hin b.1)
  obtain ⟨s, hs_tb, hs_sep⟩ := exists_sep_tb_subset mk hgen
  let F := IntermediateField.adjoin k (mk '' (s : Set σ))
  haveI : Algebra.IsAlgebraic F K := by
    have hset : mk '' (s : Set σ) = Set.range (fun i : s => mk i.1) := by
      ext x; simp [Set.mem_image, Subtype.exists]
    change Algebra.IsAlgebraic (IntermediateField.adjoin k (mk '' (s : Set σ))) K
    rw [hset]
    exact hs_tb.isAlgebraic_field
  have hIntF_val : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral
  haveI : Algebra.IsIntegral F K := hIntF_val
  haveI : FiniteDimensional F K := by
    have hfg : IntermediateField.adjoin F (Set.range mk) = ⊤ := by
      apply le_antisymm le_top
      rw [← IntermediateField.restrictScalars_le_iff (K := k),
        IntermediateField.restrictScalars_top, ← hgen]
      refine IntermediateField.adjoin_le_iff.mpr fun x hx =>
        IntermediateField.subset_adjoin F _ hx
    have hfin : FiniteDimensional F (IntermediateField.adjoin F (Set.range mk)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    rw [hfg] at hfin
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  haveI : Algebra.IsSeparable F K := hs_sep
  let As := MvPolynomial s k
  let evS : As →ₐ[k] K := aeval (fun i : s => mk i.1)
  have hevS_inj : Function.Injective evS := hs_tb.1
  have hevS_F : ∀ a : As, evS a ∈ F := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      change aeval (fun i : s => mk i.1) (C r) ∈ F
      rw [aeval_C]; exact IntermediateField.algebraMap_mem F r
    | add p q hp hq =>
      rw [map_add]; exact IntermediateField.add_mem F hp hq
    | mul_X p i hp =>
      change aeval (fun i : s => mk i.1) (p * X i) ∈ F
      rw [map_mul, aeval_X]
      exact IntermediateField.mul_mem F hp
        (IntermediateField.subset_adjoin k _ ⟨i.1, i.2, rfl⟩)
  let evF : As →+* F := evS.toRingHom.codRestrict F hevS_F
  have hevF_inj : Function.Injective evF := fun a b h => hevS_inj (congrArg Subtype.val h)
  have hclear_poly : ∀ (u : Polynomial F), ∃ (d : As) (v : Polynomial As),
      d ≠ 0 ∧ Polynomial.C (evF d) * u = v.map evF :=
    clear_poly_of_adjoin mk s hs_tb.1
  let cols_fs : Finset σ := sᶜ
  by_cases hc : cols_fs.card = 0
  · have hsu : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => by
      by_contra hi
      have hpos : 0 < cols_fs.card := Finset.card_pos.mpr ⟨i, Finset.mem_compl.mpr hi⟩
      rw [hc] at hpos; exact Nat.not_lt_zero 0 hpos
    refine ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, Fin.elim0, 1, fun i => Fin.elim0 i,
      I.one_notMem, ?_, ?_⟩
    · intro h hh
      have h0 : aeval mk h = 0 := (hmem_I_iff h).mp hh
      have h0' : evS (rename (fun i : σ => ⟨i, hsu ▸ Finset.mem_univ i⟩) h) = 0 := by
        dsimp only [evS]; rw [aeval_rename]; exact h0
      have hh0 : h = 0 := by
        have h1 := congrArg (rename (Subtype.val : s → σ)) (hevS_inj (h0'.trans (map_zero _).symm))
        rw [rename_rename, map_zero] at h1
        have hid : (Subtype.val : s → σ) ∘ (fun i : σ => ⟨i, hsu ▸ Finset.mem_univ i⟩) = id := rfl
        rwa [hid, rename_id] at h1
      exact ⟨0, by simp [hh0]⟩
    · simpa using I.one_notMem
  · obtain ⟨c, hc_eq⟩ := Nat.exists_eq_succ_of_ne_zero hc
    let e : Fin (c + 1) ≃ cols_fs := (Fintype.equivFinOfCardEq (by simp [hc_eq])).symm
    let cols : Fin (c + 1) ↪ σ := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
    have hcols_not_s : ∀ i : Fin (c + 1), cols i ∉ s := fun i => Finset.mem_compl.mp (e i).2
    have hF_gen : IntermediateField.adjoin F ((cols_fs.image mk : Finset K) : Set K) = ⊤ := by
      apply le_antisymm le_top
      intro x _
      have hx : x ∈ IntermediateField.adjoin k (Set.range mk) := by rw [hgen]; trivial
      change x ∈ (IntermediateField.adjoin F ((cols_fs.image mk : Finset K) : Set K)).restrictScalars k
      refine (IntermediateField.adjoin_le_iff.mpr ?_) hx
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ s
      · exact IntermediateField.algebraMap_mem
          (IntermediateField.adjoin F ((cols_fs.image mk : Finset K) : Set K))
          ⟨mk i, IntermediateField.subset_adjoin k _ ⟨i, hi, rfl⟩⟩
      · exact IntermediateField.subset_adjoin F _
          (Finset.mem_image.mpr ⟨i, Finset.mem_compl.mpr hi, rfl⟩)
    obtain ⟨ck, hck_one, hprim⟩ := exists_linear_primitive_element (k := k) (F := F)
      (cols_fs.image mk) hF_gen
    have hS_ne : (cols_fs.image mk).Nonempty :=
      ⟨mk (cols 0), Finset.mem_image.mpr ⟨cols 0, (e 0).2, rfl⟩⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_one⟩ := hck_one hS_ne
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.mem_image.mp hθ₀_mem
    let j₀ : Fin (c + 1) := e.symm ⟨x₀, hx₀_mem⟩
    have hj₀_eq : cols j₀ = x₀ := by
      show (e (e.symm ⟨x₀, hx₀_mem⟩)).1 = x₀
      rw [Equiv.apply_symm_apply]
    have hrep_ex : ∀ y : K, ∃ i : Fin (c + 1), y ∈ cols_fs.image mk →
        mk (cols i) = y ∧ (y = θ₀ → i = j₀) := by
      intro y
      by_cases hy : y ∈ cols_fs.image mk
      · by_cases hy0 : y = θ₀
        · exact ⟨j₀, fun _ => ⟨by rw [hj₀_eq, hx₀_eq, hy0], fun _ => rfl⟩⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨e.symm ⟨x, hx⟩, fun _ => ⟨by
            show mk (e (e.symm ⟨x, hx⟩)).1 = mk x
            rw [Equiv.apply_symm_apply], fun h => (hy0 h).elim⟩⟩
      · exact ⟨0, fun h => (hy h).elim⟩
    choose rep hrep using hrep_ex
    let S_img := cols_fs.image mk
    let cv : σ → k := fun u => ∑ y ∈ S_img, if cols (rep y) = u then ck y else 0
    have hcv_j₀ : cv (cols j₀) = 1 := by
      dsimp only [cv]
      rw [Finset.sum_eq_single θ₀]
      · rw [if_pos (by rw [(hrep θ₀ hθ₀_mem).2 rfl]), hθ₀_one]
      · intro y hy hne
        refine if_neg fun he => hne ?_
        have hri : rep y = j₀ := cols.injective he
        rw [← (hrep y hy).1, hri, hj₀_eq, hx₀_eq]
      · intro h; exact (h hθ₀_mem).elim
    have hsum_θ : ∑ i : Fin (c + 1), cv (cols i) • mk (cols i) =
        ∑ y ∈ S_img, ck y • y :=
      sum_lin_repack S_img cols rep ck (fun i => mk (cols i)) cols.injective
        fun y hy => (hrep y hy).1
    let θ : K := ∑ y ∈ S_img, ck y • y
    have hθ_sum_eq : ∑ l ∈ cols_fs, cv l • mk l = θ := by
      rw [show θ = ∑ y ∈ S_img, ck y • y from rfl, ← hsum_θ]
      exact sum_compl_equiv s e (fun l => cv l • mk l)
    exact jac_slice_from_prim (k := k) (σ := σ) I mk hmem_I_iff s F
      (by exact hIntF_val) (by exact hs_sep)
      (by exact evS) (by exact hevS_inj) (fun _ => rfl)
      (by exact evF) (by exact hevF_inj) (fun _ => rfl)
      (by exact hclear_poly) e j₀ cv hcv_j₀ θ hθ_sum_eq hprim

end
end V4UMPA
