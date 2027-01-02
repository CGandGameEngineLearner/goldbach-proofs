-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RootSubgroupLiftA.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 b407a39e9679b2b53b245a754a7d40b13820a9a3626b6875b536096a719b924e.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchD

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Polynomial Taylor difference in a valuation subring `OE`: for any `p : MvPolynomial σ OE` and
`y₁, y₂, x₀ : σ → OE` with `v (y₁ l - x₀ l) < 1` and `v (y₂ l - x₀ l) < 1` for all `l`,
`eval y₁ p - eval y₂ p = ∑ j, (y₁ j - y₂ j) * q j` with `v (q j - eval x₀ (pderiv j p)) < 1`. -/
private lemma mv_val_taylor_diff {E Γ₀ σ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype σ] [DecidableEq σ] (v : Valuation E Γ₀)
    (p : MvPolynomial σ v.valuationSubring) (x₀ y₁ y₂ : σ → v.valuationSubring)
    (h1 : ∀ l, v (y₁ l - x₀ l).val < 1) (h2 : ∀ l, v (y₂ l - x₀ l).val < 1) :
    ∃ q : σ → v.valuationSubring,
      eval y₁ p - eval y₂ p = ∑ j : σ, (y₁ j - y₂ j) * q j ∧
      ∀ j : σ, v (q j - eval x₀ (pderiv j p)).val < 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, by simp, fun j => by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, he₁, hq₁⟩ := ih₁
    obtain ⟨q₂, he₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_, fun j => ?_⟩
    · simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [← he₁, ← he₂]; ring
    · rw [show (q₁ + q₂) j - eval x₀ (pderiv j (p₁ + p₂)) =
        (q₁ j - eval x₀ (pderiv j p₁)) + (q₂ j - eval x₀ (pderiv j p₂)) by
          simp [map_add]; ring]
      exact (v.map_add_le_max' _ _).trans_lt (max_lt (hq₁ j) (hq₂ j))
  | mul_X p₁ l ih₁ =>
    obtain ⟨q₁, he₁, hq₁⟩ := ih₁
    refine ⟨fun j => q₁ j * y₁ l + if j = l then eval y₂ p₁ else 0, ?_, fun j => ?_⟩
    · simp only [map_mul, eval_X, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
        ← he₁, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · have hp2_lt : v (eval y₂ p₁ - eval x₀ p₁).val < 1 := by
        -- prove by induction `eval y p - eval x₀ p` lies in `m_OE`!
        have hcong : ∀ (r : MvPolynomial σ v.valuationSubring), v (eval y₂ r - eval x₀ r).val < 1 := by
          intro r; induction r using MvPolynomial.induction_on with
          | C a => simp
          | add a b ha hb =>
            rw [show (eval y₂ (a + b) - eval x₀ (a + b)).val =
              (eval y₂ a - eval x₀ a).val + (eval y₂ b - eval x₀ b).val by simp; ring]
            exact (v.map_add_le_max' _ _).trans_lt (max_lt ha hb)
          | mul_X a s ha =>
            rw [show (eval y₂ (a * X s) - eval x₀ (a * X s)).val =
              (eval y₂ a - eval x₀ a).val * (y₂ s).val + (eval x₀ a).val * (y₂ s - x₀ s).val by
                simp; ring]
            refine (v.map_add_le_max' _ _).trans_lt (max_lt ?_ ?_)
            · change v ((eval y₂ a - eval x₀ a).val * (y₂ s).val) < 1
              rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl (y₂ s).2) (by simpa using ha)
            · change v ((eval x₀ a).val * (y₂ s - x₀ s).val) < 1
              rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' (eval x₀ a).2 le_rfl) (by simpa using h2 s)
        exact hcong p₁
      have hterm1 : v (q₁ j * y₁ l - eval x₀ (pderiv j p₁) * x₀ l).val < 1 := by
        rw [show (q₁ j * y₁ l - eval x₀ (pderiv j p₁) * x₀ l).val =
          (q₁ j - eval x₀ (pderiv j p₁)).val * (y₁ l).val +
          (eval x₀ (pderiv j p₁)).val * (y₁ l - x₀ l).val by push_cast; ring]
        refine (v.map_add_le_max' _ _).trans_lt (max_lt ?_ ?_)
        · change v ((q₁ j - eval x₀ (pderiv j p₁)).val * (y₁ l).val) < 1
          rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl (y₁ l).2) (by simpa using hq₁ j)
        · change v ((eval x₀ (pderiv j p₁)).val * (y₁ l - x₀ l).val) < 1
          rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' (eval x₀ (pderiv j p₁)).2 le_rfl) (by simpa using h1 l)
      rw [show (q₁ j * y₁ l + (if j = l then eval y₂ p₁ else 0) - eval x₀ (pderiv j (p₁ * X l))).val =
        (q₁ j * y₁ l - eval x₀ (pderiv j p₁) * x₀ l).val +
        (if j = l then (eval y₂ p₁ - eval x₀ p₁).val else 0) by
          simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, map_add]
          by_cases hjl : j = l
          · subst hjl; simp; ring
          · simp [hjl, Ne.symm hjl]; ring]
      refine (v.map_add_le_max' _ _).trans_lt (max_lt hterm1 ?_)
      by_cases hjl : j = l
      · simp only [hjl, ite_true]; exact hp2_lt
      · simp [hjl]

/-- Uniqueness of multivariate Newton lift over a non-discrete valuation subring `OE`! -/
lemma mv_newton_unique_oe {E Γ₀ OL : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    [CommRing OL] {N : ℕ}
    (v : Valuation E Γ₀) (i_OL_OE : OL →+* v.valuationSubring)
    (F : Fin N → MvPolynomial (Fin N) OL)
    (x₀ : Fin N → OL)
    (hjac : IsUnit (jacMat F x₀).det)
    (y₁ y₂ : Fin N → v.valuationSubring)
    (hF₁ : ∀ i, eval y₁ (MvPolynomial.map i_OL_OE (F i)) = 0)
    (hF₂ : ∀ i, eval y₂ (MvPolynomial.map i_OL_OE (F i)) = 0)
    (h1 : ∀ l, v (y₁ l - i_OL_OE (x₀ l)).val < 1)
    (h2 : ∀ l, v (y₂ l - i_OL_OE (x₀ l)).val < 1) :
    y₁ = y₂ := by
  classical
  choose q hq_eq hq_lt using fun i : Fin N =>
    mv_val_taylor_diff v (MvPolynomial.map i_OL_OE (F i)) (fun l => i_OL_OE (x₀ l)) y₁ y₂ h1 h2
  let M : Matrix (Fin N) (Fin N) v.valuationSubring := Matrix.of fun i j => q i j
  have hmul : M.mulVec (y₁ - y₂) = 0 := by
    funext i; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply]
    have he := hq_eq i; rw [hF₁ i, hF₂ i, sub_self] at he
    simpa [mul_comm] using he.symm
  -- `M.det` is a unit in `v.valuationSubring` because `M ≡ i_OL_OE (jacMat F x₀)` mod `maximalIdeal`!
  have hmem_max : ∀ x : v.valuationSubring, x ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ v x.val < 1 := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      refine lt_of_le_of_ne x.2 fun heq => hnu ?_
      have hx0 : x.val ≠ 0 := fun h0 => by rw [h0, map_zero] at heq; exact zero_ne_one heq
      refine isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, by change v x.val⁻¹ ≤ 1; rw [map_inv₀, heq, inv_one]⟩,
        Subtype.ext (mul_inv_cancel₀ hx0)⟩
    · intro hlt hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have h1 : v x.val * v y.val = 1 := by
        rw [← map_mul, show x.val * y.val = 1 from congrArg Subtype.val hy, map_one]
      have hlt1 : v x.val * v y.val < 1 :=
        lt_of_le_of_lt (mul_le_mul' le_rfl y.2) (by simpa using hlt)
      exact lt_irrefl 1 (h1 ▸ hlt1)
  have hdet_unit : IsUnit M.det := by
    let res := IsLocalRing.residue v.valuationSubring
    rw [isUnit_iff_res_ne]
    have hM_res : M.map res = (jacMat F x₀).map (res.comp i_OL_OE) := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, M, Matrix.of_apply, jacMat, RingHom.comp_apply]
      apply sub_eq_zero.mp; rw [← map_sub]
      have hpd_eq : eval (fun l => i_OL_OE (x₀ l)) (pderiv j (MvPolynomial.map i_OL_OE (F i))) =
          i_OL_OE (eval x₀ (pderiv j (F i))) := by
        rw [pderiv_map, eval_map]
        have h := MvPolynomial.hom_eval₂ (pderiv j (F i)) (RingHom.id OL) i_OL_OE x₀
        rw [RingHom.comp_id] at h; exact h.symm
      have hlt := hq_lt i j; rw [hpd_eq] at hlt
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_max _).mpr hlt)
    have hdet_eq : res M.det = res (i_OL_OE (jacMat F x₀).det) := by
      have hm1 : res.mapMatrix M = M.map res := rfl
      have hm2 : res.mapMatrix (i_OL_OE.mapMatrix (jacMat F x₀)) = ((jacMat F x₀).map i_OL_OE).map res := rfl
      rw [RingHom.map_det, hm1, hM_res,
        show (jacMat F x₀).map (res.comp i_OL_OE) = ((jacMat F x₀).map i_OL_OE).map res by ext i j; rfl,
        ← hm2, ← RingHom.map_det, ← RingHom.map_det]
    rw [hdet_eq]
    exact (isUnit_iff_res_ne _).mp (hjac.map i_OL_OE)
  have hinv := congrArg ((M⁻¹).mulVec ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact sub_eq_zero.mp hinv

/-- Lagrange interpolation descent: if `p : Polynomial E` has `p.natDegree ≤ D` and takes values
in `L` at `D + 1` distinct points of `L`, then all coefficients of `p` lie in `L`! -/
lemma poly_descent_of_eval_pts {L E : Type} [Field L] [Field E]
    (i_L_E : L →+* E) (D : ℕ) (p : Polynomial E) (hp_deg : p.natDegree ≤ D)
    (pts : Fin (D + 1) → L) (hpts_inj : Function.Injective pts)
    (heval : ∀ j : Fin (D + 1), ∃ y : L, i_L_E y = p.eval (i_L_E (pts j))) :
    ∃ q : Polynomial L, q.map i_L_E = p := by
  classical
  choose y hy using heval
  let q : Polynomial L := Lagrange.interpolate Finset.univ pts y
  refine ⟨q, ?_⟩
  have hq_deg : (q.map i_L_E).natDegree ≤ D := by
    refine Polynomial.natDegree_map_le.trans ?_
    have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ) y hpts_inj.injOn
    by_cases hq0 : q = 0
    · simp [hq0]
    · have : q.natDegree < (Finset.univ : Finset (Fin (D + 1))).card :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hlt
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
  have hdiff_deg : (q.map i_L_E - p).natDegree < (Finset.univ : Finset (Fin (D + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hq_deg hp_deg)) (Nat.lt_succ_self D)
  have hdiff_zero : ∀ j : Fin (D + 1), (q.map i_L_E - p).eval (i_L_E (pts j)) = 0 := fun j => by
    rw [Polynomial.eval_sub, Polynomial.eval_map]
    have hev : Polynomial.eval₂ i_L_E (i_L_E (pts j)) q = i_L_E (q.eval (pts j)) := by
      have h := Polynomial.hom_eval₂ q (RingHom.id L) i_L_E (pts j)
      simpa [RingHom.comp_id] using h.symm
    rw [hev, Lagrange.eval_interpolate_at_node y hpts_inj.injOn (Finset.mem_univ j), hy j, sub_self]
  apply sub_eq_zero.mp
  by_contra hne
  have hcard : (Finset.univ.image (i_L_E ∘ pts)).card = D + 1 := by
    rw [Finset.card_image_of_injective _ (i_L_E.injective.comp hpts_inj), Finset.card_univ, Fintype.card_fin]
  have hsub : Finset.univ.image (i_L_E ∘ pts) ⊆ (q.map i_L_E - p).roots.toFinset := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hdiff_zero j))
  have hle := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [hcard] at hle
  simp only [Finset.card_univ, Fintype.card_fin] at hdiff_deg
  omega

/-- Pick a subset of rows of a full-column-rank matrix `M : Fin c → Fin s → k` with nonzero
`s × s` determinant! -/
lemma exists_row_minor_ne_zero {k : Type} [Field k] {c s : ℕ}
    (M : Matrix (Fin c) (Fin s) k)
    (hinj : ∀ v : Fin s → k, M.mulVec v = 0 → v = 0) :
    ∃ rows : Fin s ↪ Fin c, (Matrix.of fun i j : Fin s => M (rows i) j).det ≠ 0 := by
  classical
  have hli : LinearIndependent k (fun j : Fin s => fun i : Fin c => M i j) := by
    rw [Fintype.linearIndependent_iff]; intro v hv
    have hv0 : v = 0 := hinj v (funext fun i => by
      have h := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h)
    intro j; exact congrFun hv0 j
  have hstep : ∀ (r : ℕ) (rows_in : Fin r → (Fin c → k)),
      LinearIndependent k rows_in →
      ∃ cols : Fin r ↪ Fin c, (Matrix.of fun i j : Fin r => rows_in i (cols j)).det ≠ 0 := by
    intro r; induction r with
    | zero => intro _ _; exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, by simp⟩
    | succ r ih =>
      intro rows_in hli_r
      let rows' : Fin r → (Fin c → k) := fun i => rows_in i.castSucc
      obtain ⟨cols', hdet'⟩ := ih rows' (hli_r.comp Fin.castSucc (Fin.castSucc_injective r))
      let A : Matrix (Fin r) (Fin r) k := Matrix.of fun i j => rows' i (cols' j)
      have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet'
      let w : Fin r → k := Matrix.vecMul (fun j => rows_in (Fin.last r) (cols' j)) A⁻¹
      have hdiff_ne : ∃ u : Fin c, rows_in (Fin.last r) u - ∑ i : Fin r, w i * rows' i u ≠ 0 := by
        by_contra hall; push Not at hall
        let coeff : Fin (r + 1) → k := Fin.snoc (fun i => -w i) 1
        have hdep : ∑ i : Fin (r + 1), coeff i • rows_in i = 0 := by
          funext u; rw [Finset.sum_apply, Fin.sum_univ_castSucc]
          simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul,
            neg_mul, one_mul, Finset.sum_neg_distrib, Pi.zero_apply]
          rw [sub_eq_zero.mp (hall u)]; exact neg_add_cancel _
        have h0 := Fintype.linearIndependent_iff.mp hli_r coeff hdep (Fin.last r)
        simp [coeff] at h0
      obtain ⟨u₀, hu₀⟩ := hdiff_ne
      have hu₀_not : u₀ ∉ Set.range cols' := by
        rintro ⟨j, rfl⟩; apply hu₀
        have hvm : Matrix.vecMul w A = fun j => rows_in (Fin.last r) (cols' j) := by
          dsimp only [w]; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hA_unit, Matrix.vecMul_one]
        exact sub_eq_zero.mpr (by simpa [A, rows', Matrix.vecMul, dotProduct] using (congrFun hvm j).symm)
      let colsFn : Fin (r + 1) → Fin c := Fin.snoc cols' u₀
      have hcols_inj : Function.Injective colsFn := fun a b hab => by
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', ha⟩ | ha <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨b', hb⟩ | hb <;>
          rw [ha, hb] at hab ⊢
        · exact congrArg Fin.castSucc (cols'.injective (by simpa [colsFn] using hab))
        · exfalso; exact hu₀_not ⟨a', by simpa [colsFn] using hab⟩
        · exfalso; exact hu₀_not ⟨b', by simpa [colsFn] using hab.symm⟩
      refine ⟨⟨colsFn, hcols_inj⟩, fun hdet0 => ?_⟩
      let B : Matrix (Fin (r + 1)) (Fin (r + 1)) k := Matrix.of fun i j => rows_in i (colsFn j)
      obtain ⟨v, hv0, hv_t⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show B.transpose.det = 0 by rw [Matrix.det_transpose]; exact hdet0)
      have hv_eq : Matrix.vecMul v B = 0 := by rwa [Matrix.mulVec_transpose] at hv_t
      have hv_last : v (Fin.last r) ≠ 0 := fun hvl => by
        have hv' : Matrix.vecMul (fun i : Fin r => v i.castSucc) A = 0 := funext fun j => by
          have h := congrFun hv_eq j.castSucc
          rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at h
          simp only [B, colsFn, Matrix.of_apply, Fin.snoc_castSucc, hvl, zero_mul, add_zero] at h
          simpa [A, rows', Matrix.vecMul, dotProduct] using h
        have h0' : (fun i : Fin r => v i.castSucc) = 0 := by
          have h := congrArg (fun x => Matrix.vecMul x A⁻¹) hv'
          rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA_unit, Matrix.vecMul_one] at h
          exact h
        exact hv0 (funext fun i => Fin.lastCases hvl (fun i' => congrFun h0' i') i)
      let w' : Fin r → k := fun i => -(v (Fin.last r))⁻¹ * v i.castSucc
      have hw'_eq : w' = w := by
        have h1 : Matrix.vecMul w' A = fun j => rows_in (Fin.last r) (cols' j) := funext fun j => by
          have h := congrFun hv_eq j.castSucc
          rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at h
          simp only [B, colsFn, Matrix.of_apply] at h
          have hsum : ∑ i : Fin r, v i.castSucc * A i j = -v (Fin.last r) * rows_in (Fin.last r) (cols' j) := by
            have hz : ∑ i : Fin r, v i.castSucc * A i j + v (Fin.last r) * rows_in (Fin.last r) (cols' j) = 0 := by
              simpa [A, rows', colsFn] using h
            rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hz
          calc ∑ i : Fin r, w' i * A i j
              = -(v (Fin.last r))⁻¹ * ∑ i : Fin r, v i.castSucc * A i j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [w']; ring
            _ = -(v (Fin.last r))⁻¹ * (-v (Fin.last r) * rows_in (Fin.last r) (cols' j)) := by rw [hsum]
            _ = rows_in (Fin.last r) (cols' j) := by field_simp [hv_last]
        have h := congrArg (fun x => Matrix.vecMul x A⁻¹) h1
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA_unit, Matrix.vecMul_one] at h
        exact h
      have hlast := congrFun hv_eq (Fin.last r)
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at hlast
      simp only [B, colsFn, Matrix.of_apply] at hlast
      apply hu₀; rw [← hw'_eq]
      have hmul : ∑ i : Fin r, w' i * rows' i u₀ = -(v (Fin.last r))⁻¹ * ∑ i : Fin r, v i.castSucc * rows' i u₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [w']; ring
      rw [hmul, show ∑ i : Fin r, v i.castSucc * rows' i u₀ = -v (Fin.last r) * rows_in (Fin.last r) u₀ by
        have hz : ∑ i : Fin r, v i.castSucc * rows' i u₀ + v (Fin.last r) * rows_in (Fin.last r) u₀ = 0 := by
          simpa [rows', colsFn] using hlast
        rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hz]
      field_simp [hv_last]; ring
  obtain ⟨rows, hdet⟩ := hstep s (fun j i => M i j) hli
  refine ⟨rows, ?_⟩
  have htr : (Matrix.of fun i j : Fin s => M (rows i) j) =
      (Matrix.of fun i j : Fin s => M (rows j) i).transpose := by ext i j; rfl
  rw [htr, Matrix.det_transpose]; exact hdet

private lemma pderiv_E_poly_true {OL k : Type} [CommRing OL] [Field k] {m : ℕ}
    (red : OL →+* k) (p : Fin m × Fin m) (u w : Fin m) :
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (pderiv (true, u, w)
        (MvPolynomial.map red ((∑ l : Fin m, X (true, p.1, l) * X (false, l, p.2)) -
          C (if p.1 = p.2 then (1 : OL) else 0)))) =
      if (u, w) = p then 1 else 0 := by
  rcases p with ⟨p1, p2⟩
  have hmap : MvPolynomial.map red ((∑ l : Fin m, X (true, p1, l) * X (false, l, p2)) -
      C (if p1 = p2 then (1 : OL) else 0)) =
      (∑ l : Fin m, X (true, p1, l) * X (false, l, p2)) - C (if p1 = p2 then (1 : k) else 0) := by
    rw [map_sub, map_sum]; congr 1
    · exact Finset.sum_congr rfl fun l _ => by simp [map_mul]
    · by_cases h1 : p1 = p2 <;> simp [h1]
  rw [hmap, map_sub, pderiv_C, sub_zero, map_sum, map_sum]
  have hterm : ∀ l : Fin m,
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
        (pderiv (true, u, w) (X (true, p1, l) * X (false, l, p2))) =
        (if (true, p1, l) = (true, u, w) then 1 else 0) * (if l = p2 then 1 else 0) := fun l => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, pderiv_X, pderiv_X]
    have hfalse : Pi.single (M := fun _ => MvPolynomial (Bool × Fin m × Fin m) k)
        (true, u, w) 1 (false, l, p2) = 0 := Pi.single_eq_of_ne (fun h => by cases h) _
    rw [hfalse, map_zero, mul_zero, zero_add, eval_X, matPt]
    simp only [Bool.false_eq_true, ite_false, show (1 : (Matrix (Fin m) (Fin m) k)ˣ).inv = 1 from rfl,
      Matrix.one_apply]
    rw [mul_comm]; congr 1
    by_cases h1 : (true, p1, l) = (true, u, w)
    · rw [h1, Pi.single_eq_same, map_one, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h1, map_zero, ite_eq_right h1]
  simp_rw [hterm]
  rw [Finset.sum_eq_single p2]
  · simp [Prod.mk.injEq, eq_comm]
  · intro l _ hl; simp [hl]
  · intro hm; exact (hm (Finset.mem_univ p2)).elim

private lemma pderiv_E_poly_false {OL k : Type} [CommRing OL] [Field k] {m : ℕ}
    (red : OL →+* k) (p : Fin m × Fin m) (u w : Fin m) :
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (pderiv (false, u, w)
        (MvPolynomial.map red ((∑ l : Fin m, X (true, p.1, l) * X (false, l, p.2)) -
          C (if p.1 = p.2 then (1 : OL) else 0)))) =
      if (u, w) = p then 1 else 0 := by
  rcases p with ⟨p1, p2⟩
  have hmap : MvPolynomial.map red ((∑ l : Fin m, X (true, p1, l) * X (false, l, p2)) -
      C (if p1 = p2 then (1 : OL) else 0)) =
      (∑ l : Fin m, X (true, p1, l) * X (false, l, p2)) - C (if p1 = p2 then (1 : k) else 0) := by
    rw [map_sub, map_sum]; congr 1
    · exact Finset.sum_congr rfl fun l _ => by simp [map_mul]
    · by_cases h1 : p1 = p2 <;> simp [h1]
  rw [hmap, map_sub, pderiv_C, sub_zero, map_sum, map_sum]
  have hterm : ∀ l : Fin m,
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
        (pderiv (false, u, w) (X (true, p1, l) * X (false, l, p2))) =
        (if p1 = l then 1 else 0) * (if (false, l, p2) = (false, u, w) then 1 else 0) := fun l => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, pderiv_X, pderiv_X]
    have htrue : Pi.single (M := fun _ => MvPolynomial (Bool × Fin m × Fin m) k)
        (false, u, w) 1 (true, p1, l) = 0 := Pi.single_eq_of_ne (fun h => by cases h) _
    rw [htrue, map_zero, mul_zero, add_zero, eval_X, matPt]
    simp only [ite_true, Units.val_one, Matrix.one_apply]
    congr 1
    by_cases h1 : (false, l, p2) = (false, u, w)
    · rw [h1, Pi.single_eq_same, map_one, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h1, map_zero, ite_eq_right h1]
  simp_rw [hterm]
  rw [Finset.sum_eq_single p1]
  · simp [Prod.mk.injEq, eq_comm]
  · intro l _ hl; simp [Ne.symm hl]
  · intro hm; exact (hm (Finset.mem_univ p1)).elim

private lemma pderiv_mul_X_eval {R k : Type} [CommRing R] [Field k] {σ : Type} [DecidableEq σ]
    (red : R →+* k) (x : σ → k) (p : MvPolynomial σ R) (z w : σ) :
    eval x (pderiv w (MvPolynomial.map red (p * X z))) =
      eval x (MvPolynomial.map red p) * (if z = w then 1 else 0) +
      x z * eval x (pderiv w (MvPolynomial.map red p)) := by
  rw [map_mul (MvPolynomial.map red), MvPolynomial.map_X, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, pderiv_X, eval_X]
  by_cases h : z = w
  · subst h; rw [Pi.single_eq_same, map_one, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h, map_zero, ite_eq_right h]

private lemma sum_in_rest_eq {k α : Type} [Field k] [DecidableEq α]
    (S_rest S_in : Finset α) (hsub : S_rest ⊆ S_in)
    {N_rest N_in : ℕ} (e_rest : Fin N_rest ≃ S_rest) (e_in : Fin N_in ≃ S_in)
    (a : α → k) (u_v : Fin N_rest → k) :
    ∑ l : Fin N_in, a (e_in l).1 *
      (if h : (e_in l).1 ∈ S_rest then u_v (e_rest.symm ⟨(e_in l).1, h⟩) else 0) =
      ∑ l : Fin N_rest, a (e_rest l).1 * u_v l := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N_in => (e_in l).1 ∈ S_rest)]
  have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin N_in => (e_in l).1 ∉ S_rest),
      a (e_in l).1 * (if h : (e_in l).1 ∈ S_rest then u_v (e_rest.symm ⟨(e_in l).1, h⟩) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl => by simp [(Finset.mem_filter.mp hl).2]
  rw [h0, add_zero]
  refine Finset.sum_bij
    (fun l hl => e_rest.symm ⟨(e_in l).1, (Finset.mem_filter.mp hl).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e_in.injective (Subtype.ext (by
      have := congrArg (fun j => (e_rest j).1) h; simpa using this)))
    (fun j _ => ⟨e_in.symm ⟨(e_rest j).1, hsub (e_rest j).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(e_rest j).2]⟩, by simp⟩)
    (fun l hl => by simp [(Finset.mem_filter.mp hl).2])

lemma root_slice_jac_unit
    {kd OL k : Type} [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Field k] {m c N_rest N_in : ℕ} {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    (S_in S_rest : Finset (Fin m × Fin m)) (hsub : S_rest ⊆ S_in)
    (e_in : Fin N_in ≃ S_in) (e_rest : Fin N_rest ≃ S_rest)
    (i₀ j₀ : Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (rows : Fin N_rest → Fin c)
    (hrows_det : (Matrix.of fun i j : Fin N_rest =>
      d1Vec (MvPolynomial.map red (g_OL (rows i))) (e_rest j).1).det ≠ 0)
    (a : OL)
    (sub_a : Bool × Fin m × Fin m → MvPolynomial (Fin (N_rest + N_in)) OL)
    (hsub_def : sub_a = fun z =>
      match z.1 with
      | true =>
        if h : z.2 ∈ S_rest then X (Fin.castAdd N_in (e_rest.symm ⟨z.2, h⟩))
        else if z.2 = (i₀, j₀) then C a
        else C (if z.2.1 = z.2.2 then 1 else 0)
      | false =>
        if h : z.2 ∈ S_in then X (Fin.natAdd N_rest (e_in.symm ⟨z.2, h⟩))
        else C (if z.2.1 = z.2.2 then 1 else 0))
    (E_poly : Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) OL)
    (hE_def : ∀ p, E_poly p =
      (∑ l : Fin m, X (true, p.1, l) * X (false, l, p.2)) - C (if p.1 = p.2 then 1 else 0))
    (F_a : Fin (N_rest + N_in) → MvPolynomial (Fin (N_rest + N_in)) OL)
    (hF_def : ∀ idx, F_a idx =
      Fin.addCases
        (fun i => eval₂ C sub_a (g_OL (rows i)))
        (fun j => eval₂ C sub_a (E_poly (e_in j).1))
        idx)
    (hsub_zero_red : (fun z => red (eval 0 (sub_a z))) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
    (hred_ev0 : ∀ q : MvPolynomial (Fin (N_rest + N_in)) OL, red (eval 0 q) = eval₂Hom red 0 q) :
    IsUnit (jacMat F_a 0).det := by
  classical
  let N_tot := N_rest + N_in
  let g_k := fun i => MvPolynomial.map red (g_OL i)
  let M_rest : Matrix (Fin c) (Fin N_rest) k := Matrix.of fun i j => d1Vec (g_k i) (e_rest j).1
  rw [isUnit_iff_res_ne]
  have hpd_chain : ∀ (p : MvPolynomial (Bool × Fin m × Fin m) OL) (idx : Fin N_tot),
      red (eval 0 (pderiv idx (eval₂ C sub_a p))) =
        Fin.addCases
          (fun j => eval (matPt 1) (pderiv (true, (e_rest j).1.1, (e_rest j).1.2) (MvPolynomial.map red p)))
          (fun j => eval (matPt 1) (pderiv (false, (e_in j).1.1, (e_in j).1.2) (MvPolynomial.map red p)))
          idx := fun p idx => by
    induction p using MvPolynomial.induction_on with
    | C c0 =>
      simp only [eval₂_C, pderiv_C, map_zero]
      refine Fin.addCases (fun j => by simp) (fun j => by simp) idx
    | add p q hp hq =>
      rw [eval₂_add, map_add, map_add, map_add, hp, hq]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) idx <;> simp [map_add]
    | mul_X p z hp =>
      have hev_p : ∀ r, red (eval 0 (eval₂ C sub_a r)) = eval (matPt 1) (MvPolynomial.map red r) := fun r => by
        have h := MvPolynomial.hom_eval₂ r C (eval₂Hom red 0) sub_a
        rw [show (eval₂Hom red 0).comp C = red from RingHom.ext fun c0 => by simp] at h
        rw [hred_ev0, h]
        have harg : (fun y => (eval₂Hom red 0) (sub_a y)) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) :=
          funext fun y => by rw [← hred_ev0]; exact congrFun hsub_zero_red y
        rw [harg, eval_map]
      rw [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        map_add, map_add, map_mul, map_mul, map_mul, map_mul, hev_p p, hp]
      rw [congrFun hsub_zero_red z]
      have hne_cn : ∀ (i : Fin N_rest) (j : Fin N_in), Fin.castAdd N_in i ≠ Fin.natAdd N_rest j :=
        fun i j h => by have := congrArg Fin.val h; simp at this; omega
      have hpd_sub : red (eval 0 (pderiv idx (sub_a z))) =
          Fin.addCases
            (fun j => if z = (true, (e_rest j).1.1, (e_rest j).1.2) then 1 else 0)
            (fun j => if z = (false, (e_in j).1.1, (e_in j).1.2) then 1 else 0) idx := by
        subst hsub_def
        rcases z with ⟨bl, u, w⟩
        refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
        · simp only [Fin.addCases_left]; cases bl
          · dsimp only
            by_cases h : (u, w) ∈ S_in
            · rw [dif_pos h, pderiv_X, Pi.single_eq_of_ne (hne_cn j _).symm]; simp
            · rw [dif_neg h, pderiv_C]; simp
          · dsimp only
            by_cases hr : (u, w) ∈ S_rest
            · rw [dif_pos hr, pderiv_X]
              have hiff : e_rest.symm ⟨(u, w), hr⟩ = j ↔ (u, w) = (e_rest j).1 :=
                ⟨fun he => by rw [← he]; simp, fun he => by
                  apply e_rest.injective; apply Subtype.ext; simpa using he⟩
              by_cases he : e_rest.symm ⟨(u, w), hr⟩ = j
              · have hp' := hiff.mp he
                have hpair : (true, u, w) = (true, (e_rest j).1.1, (e_rest j).1.2) :=
                  Prod.ext rfl (Prod.ext (congrArg Prod.fst hp') (congrArg Prod.snd hp'))
                rw [he, Pi.single_eq_same, map_one, map_one, ite_eq_left hpair]
              · have hp' : (u, w) ≠ (e_rest j).1 := fun h => he (hiff.mpr h)
                rw [Pi.single_eq_of_ne (fun h => he (Fin.castAdd_injective _ _ h)),
                  map_zero, map_zero, ite_eq_right (fun h => hp' (congrArg Prod.snd h))]
            · by_cases hi0 : (u, w) = (i₀, j₀)
              · rw [dif_neg hr, ite_eq_left hi0, pderiv_C, map_zero, map_zero]
                rw [ite_eq_right (fun h => hr (by
                  have h2 := (Prod.mk.inj h).2; rw [h2]; exact (e_rest j).2))]
              · rw [dif_neg hr, ite_eq_right hi0, pderiv_C, map_zero, map_zero]
                rw [ite_eq_right (fun h => hr (by
                  have h2 := (Prod.mk.inj h).2; rw [h2]; exact (e_rest j).2))]
        · simp only [Fin.addCases_right]; cases bl
          · dsimp only
            by_cases h : (u, w) ∈ S_in
            · rw [dif_pos h, pderiv_X]
              have hiff : e_in.symm ⟨(u, w), h⟩ = j ↔ (u, w) = (e_in j).1 :=
                ⟨fun he => by rw [← he]; simp, fun he => by
                  apply e_in.injective; apply Subtype.ext; simpa using he⟩
              by_cases he : e_in.symm ⟨(u, w), h⟩ = j
              · have hp' := hiff.mp he
                have hpair : (false, u, w) = (false, (e_in j).1.1, (e_in j).1.2) :=
                  Prod.ext rfl (Prod.ext (congrArg Prod.fst hp') (congrArg Prod.snd hp'))
                rw [he, Pi.single_eq_same, map_one, map_one, ite_eq_left hpair]
              · have hp' : (u, w) ≠ (e_in j).1 := fun h' => he (hiff.mpr h')
                rw [Pi.single_eq_of_ne (fun h' => he (Fin.natAdd_injective _ _ h')),
                  map_zero, map_zero, ite_eq_right (fun h' => hp' (congrArg Prod.snd h'))]
            · rw [dif_neg h, pderiv_C, map_zero, map_zero]
              rw [ite_eq_right (fun h' => h (by
                have h2 := (Prod.mk.inj h').2; rw [h2]; exact (e_in j).2))]
          · dsimp only
            by_cases hr : (u, w) ∈ S_rest
            · rw [dif_pos hr, pderiv_X, Pi.single_eq_of_ne (hne_cn _ j)]; simp
            · by_cases hi0 : (u, w) = (i₀, j₀)
              · rw [dif_neg hr, ite_eq_left hi0, pderiv_C]; simp
              · rw [dif_neg hr, ite_eq_right hi0, pderiv_C]; simp
      rw [hpd_sub]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
      · simp only [Fin.addCases_left]
        exact (pderiv_mul_X_eval red (matPt 1) p z (true, (e_rest j).1.1, (e_rest j).1.2)).symm
      · simp only [Fin.addCases_right]
        exact (pderiv_mul_X_eval red (matPt 1) p z (false, (e_in j).1.1, (e_in j).1.2)).symm
  let Jk : Matrix (Fin N_tot) (Fin N_tot) k := (jacMat F_a 0).map red
  have hJk_inj : ∀ v : Fin N_tot → k, Jk.mulVec v = 0 → v = 0 := fun v hv => by
    let u_v : Fin N_rest → k := fun j => v (Fin.castAdd N_in j)
    let w_v : Fin N_in → k := fun j => v (Fin.natAdd N_rest j)
    have hw_eq : ∀ j : Fin N_in, w_v j =
        -(if h : (e_in j).1 ∈ S_rest then u_v (e_rest.symm ⟨(e_in j).1, h⟩) else 0) := fun j => by
      have hj := congrFun hv (Fin.natAdd N_rest j)
      simp only [Matrix.mulVec, dotProduct, Jk, Matrix.map_apply, jacMat, Matrix.of_apply, hF_def,
        Fin.addCases_right, Pi.zero_apply, hpd_chain (E_poly (e_in j).1)] at hj
      rw [Fin.sum_univ_add] at hj
      simp only [Fin.addCases_left, Fin.addCases_right] at hj
      have hsum_L : ∑ l : Fin N_rest,
          eval (matPt 1) (pderiv (true, (e_rest l).1.1, (e_rest l).1.2) (MvPolynomial.map red (E_poly (e_in j).1))) * u_v l =
          if h : (e_in j).1 ∈ S_rest then u_v (e_rest.symm ⟨(e_in j).1, h⟩) else 0 := by
        have hL : ∀ l : Fin N_rest,
            eval (matPt 1) (pderiv (true, (e_rest l).1.1, (e_rest l).1.2) (MvPolynomial.map red (E_poly (e_in j).1))) =
              if (e_rest l).1 = (e_in j).1 then 1 else 0 := fun l => by
          rw [hE_def]; exact pderiv_E_poly_true red (e_in j).1 (e_rest l).1.1 (e_rest l).1.2
        simp only [hL]
        by_cases h : (e_in j).1 ∈ S_rest
        · rw [dite_eq_left h, Finset.sum_eq_single (e_rest.symm ⟨(e_in j).1, h⟩)]
          · simp
          · intro l _ hne
            have hne' : (e_rest l).1 ≠ (e_in j).1 := fun he =>
              hne (e_rest.injective (Subtype.ext (by simpa using he)))
            rw [ite_eq_right hne', zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dite_eq_right h]; refine Finset.sum_eq_zero fun l _ => ?_
          have hne' : (e_rest l).1 ≠ (e_in j).1 := fun he => h (he ▸ (e_rest l).2)
          rw [ite_eq_right hne', zero_mul]
      have hsum_R : ∑ l : Fin N_in,
          eval (matPt 1) (pderiv (false, (e_in l).1.1, (e_in l).1.2) (MvPolynomial.map red (E_poly (e_in j).1))) * w_v l =
          w_v j := by
        have hR : ∀ l : Fin N_in,
            eval (matPt 1) (pderiv (false, (e_in l).1.1, (e_in l).1.2) (MvPolynomial.map red (E_poly (e_in j).1))) =
              if (e_in l).1 = (e_in j).1 then 1 else 0 := fun l => by
          rw [hE_def]; exact pderiv_E_poly_false red (e_in j).1 (e_in l).1.1 (e_in l).1.2
        simp only [hR]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hne
          have hne' : (e_in l).1 ≠ (e_in j).1 := fun he => hne (e_in.injective (Subtype.ext he))
          rw [ite_eq_right hne', zero_mul]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hsum_L, hsum_R] at hj
      exact eq_neg_of_add_eq_zero_right hj
    have hu0 : u_v = 0 := by
      have hmul0 : (Matrix.of fun i j : Fin N_rest => M_rest (rows i) j).mulVec u_v = 0 := by
        funext i
        have hi := congrFun hv (Fin.castAdd N_in i)
        simp only [Matrix.mulVec, dotProduct, Jk, Matrix.map_apply, jacMat, Matrix.of_apply, hF_def,
          Fin.addCases_left, Pi.zero_apply, hpd_chain (g_OL (rows i))] at hi
        rw [Fin.sum_univ_add] at hi
        simp only [Fin.addCases_left, Fin.addCases_right] at hi
        have hsum_R : ∑ l : Fin N_in,
            eval (matPt 1) (pderiv (false, (e_in l).1.1, (e_in l).1.2) (g_k (rows i))) * w_v l =
            -(∑ l : Fin N_rest,
              eval (matPt 1) (pderiv (false, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i))) * u_v l) := by
          rw [show (∑ l : Fin N_in,
              eval (matPt 1) (pderiv (false, (e_in l).1.1, (e_in l).1.2) (g_k (rows i))) * w_v l) =
            ∑ l : Fin N_in, -(eval (matPt 1) (pderiv (false, (e_in l).1.1, (e_in l).1.2) (g_k (rows i))) *
              (if h : (e_in l).1 ∈ S_rest then u_v (e_rest.symm ⟨(e_in l).1, h⟩) else 0)) from
              Finset.sum_congr rfl fun l _ => by rw [hw_eq l, mul_neg],
            Finset.sum_neg_distrib]
          exact congrArg Neg.neg (sum_in_rest_eq S_rest S_in hsub e_rest e_in
            (fun p => eval (matPt 1) (pderiv (false, p.1, p.2) (g_k (rows i)))) u_v)
        have hfin : ∑ l : Fin N_rest,
            (eval (matPt 1) (pderiv (true, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i))) -
             eval (matPt 1) (pderiv (false, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i)))) * u_v l = 0 := by
          rw [show (∑ l : Fin N_rest,
              (eval (matPt 1) (pderiv (true, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i))) -
               eval (matPt 1) (pderiv (false, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i)))) * u_v l) =
            (∑ l : Fin N_rest, eval (matPt 1) (pderiv (true, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i))) * u_v l) -
            (∑ l : Fin N_rest, eval (matPt 1) (pderiv (false, (e_rest l).1.1, (e_rest l).1.2) (g_k (rows i))) * u_v l) from by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => sub_mul _ _ _]
          rw [sub_eq_add_neg, ← hsum_R]
          exact hi
        exact hfin
      let A_m : Matrix (Fin N_rest) (Fin N_rest) k := Matrix.of fun i j => M_rest (rows i) j
      have hAu : IsUnit A_m.det := isUnit_iff_ne_zero.mpr hrows_det
      have := congrArg (A_m⁻¹.mulVec ·) hmul0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    funext idx
    refine Fin.addCases (fun j => congrFun hu0 j) (fun j => by
      rw [show v (Fin.natAdd N_rest j) = w_v j from rfl, hw_eq j, hu0]; simp) idx
  have hdet_ne : Jk.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hvm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hJk_inj v hvm)
  obtain ⟨e_res, he_res, _⟩ := residueEquiv_of_red hπL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj
  intro h0; apply hdet_ne
  have h1 : red (jacMat F_a 0).det = 0 := by rw [← he_res _, h0, map_zero, map_zero]
  have h2 : Jk.det = red (jacMat F_a 0).det := (RingHom.map_det red (jacMat F_a 0)).symm
  exact h2.trans h1

lemma root_pts_in_L
    {OL L E Γ₀ k : Type} [CommRing OL] [IsDomain OL]
    [IsDiscreteValuationRing OL] [IsAdicComplete (maximalIdeal OL) OL]
    [Field L] [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Field k]
    {m N_rest N_in c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (v : Valuation E Γ₀)
    (hi_OE : ∀ x : OL, v (i_L_E (i_OL_L x)) ≤ 1)
    (red_OE : v.valuationSubring →+* k)
    (hred_OE_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (hred_compat : ∀ x : OL, red x = red_OE ⟨i_L_E (i_OL_L x), hi_OE x⟩)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂', eval₂ (i_L_E.comp i_OL_L) (matPtL g) f = 0)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (hg_mem : ∀ i, g_OL i ∈ J₂_OL)
    (rows : Fin N_rest → Fin c)
    (S_in S_rest : Finset (Fin m × Fin m))
    (hS_rest_sub : ∀ q ∈ S_rest, q ∈ S_in)
    (hS_in_ne : ∀ q ∈ S_in, q.1 ≠ q.2)
    (e_in : Fin N_in ≃ S_in) (e_rest : Fin N_rest ≃ S_rest)
    (i₀ j₀ : Fin m)
    (hnot_rest : ∀ i j, (i, j) ∉ S_rest → (i, j) ≠ (i₀, j₀) → (i, j) ∉ S_in)
    (p : (Matrix (Fin m) (Fin m) (Polynomial E))ˣ)
    (hp0 : p.val.map (Polynomial.eval 0) = 1)
    (hp_inv0 : p.inv.map (Polynomial.eval 0) = 1)
    (a₀ : Eˣ)
    (hv_le : ∀ i j d, v ((p.val i j).coeff d * (a₀ : E) ^ d) ≤ 1)
    (hi_le : ∀ i j d, v ((p.inv i j).coeff d * (a₀ : E) ^ d) ≤ 1)
    (hU_mem : ∀ x : E, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p ∈ G₂')
    (hUR0 : ((1 : (Matrix (Fin m) (Fin m) k)ˣ).val) = 1)
    (U_R0 : (Matrix (Fin m) (Fin m) k)ˣ) (hU_R0_eq : U_R0 = 1)
    (lam : kˣ)
    (hlam0 : ∀ x : v.valuationSubring, red_OE x = 0 → ∀ i j,
      red_OE (Polynomial.eval x (∑ d ∈ (p.val i j).support,
        Polynomial.monomial d (⟨(p.val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩ : v.valuationSubring))) =
        U_R0.val i j)
    (hp_i0j0 : p.val i₀ j₀ = Polynomial.C ((p.val i₀ j₀).coeff 1) * Polynomial.X)
    (hp_val_out : ∀ i j, (i, j) ∉ S_in → p.val i j = Polynomial.C (if i = j then (1 : E) else 0))
    (hp_inv_out : ∀ i j, (i, j) ∉ S_in → p.inv i j = Polynomial.C (if i = j then (1 : E) else 0))
    (heval_scale : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E))
      (hle : ∀ i j d, v ((M i j).coeff d * (a₀ : E) ^ d) ≤ 1)
      (z : v.valuationSubring) (i j : Fin m),
      (Polynomial.eval z (∑ d ∈ (M i j).support,
        Polynomial.monomial d (⟨(M i j).coeff d * (a₀ : E) ^ d, hle i j d⟩ : v.valuationSubring))).val =
        Polynomial.eval ((a₀ : E) * z.val) (M i j))
    (hlamE_le : v ((p.val i₀ j₀).coeff 1 * (a₀ : E)) ≤ 1)
    (hlamE_v : v ((p.val i₀ j₀).coeff 1 * (a₀ : E)) = 1)
    (hlamE_ne : (p.val i₀ j₀).coeff 1 * (a₀ : E) ≠ 0)
    (s_norm : Eˣ) (hs_norm : (s_norm : E) = ((p.val i₀ j₀).coeff 1)⁻¹)
    (hp_norm_ev : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E)) (z : E) (i j : Fin m),
      Polynomial.eval z (M.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X)) i j) =
        Polynomial.eval ((s_norm : E) * z) (M i j))
    (a : OL) (ha : πL ∣ a) :
    let sub_a : Bool × Fin m × Fin m → MvPolynomial (Fin (N_rest + N_in)) OL := fun z =>
      match z.1 with
      | true =>
        if h : z.2 ∈ S_rest then X (Fin.castAdd N_in (e_rest.symm ⟨z.2, h⟩))
        else if z.2 = (i₀, j₀) then C a
        else C (if z.2.1 = z.2.2 then 1 else 0)
      | false =>
        if h : z.2 ∈ S_in then X (Fin.natAdd N_rest (e_in.symm ⟨z.2, h⟩))
        else C (if z.2.1 = z.2.2 then 1 else 0)
    let E_poly : Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) OL := fun q =>
      (∑ l : Fin m, X (true, q.1, l) * X (false, l, q.2)) - C (if q.1 = q.2 then 1 else 0)
    let F_a : Fin (N_rest + N_in) → MvPolynomial (Fin (N_rest + N_in)) OL := fun idx =>
      Fin.addCases
        (fun i => eval₂ C sub_a (g_OL (rows i)))
        (fun j => eval₂ C sub_a (E_poly (e_in j).1))
        idx
    let p_val_norm : Matrix (Fin m) (Fin m) (Polynomial E) :=
      p.val.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X))
    (∀ idx, πL ∣ eval 0 (F_a idx)) →
    IsUnit (jacMat F_a 0).det →
    ∀ i j : Fin m,
      ∃ y : L, i_L_E y = Polynomial.eval (i_L_E (i_OL_L a)) (p_val_norm i j) := by
  intro sub_a E_poly F_a p_val_norm hF_res hjac_unit
  let _ := hUR0
  let _ := hlamE_le
  let _ := lam
  let N_tot := N_rest + N_in
  let i_OL_OE : OL →+* v.valuationSubring :=
    { toFun := fun x => ⟨i_L_E (i_OL_L x), hi_OE x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hi_OL_OE_red : ∀ x : OL, red_OE (i_OL_OE x) = red x := fun x => (hred_compat x).symm
  let pv : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
    Matrix.of fun i j => ∑ d ∈ (p.val i j).support,
      Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩
  let pi : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
    Matrix.of fun i j => ∑ d ∈ (p.inv i j).support,
      Polynomial.monomial d ⟨(p.inv i j).coeff d * (a₀ : E) ^ d, hi_le i j d⟩
  let p_inv_norm : Matrix (Fin m) (Fin m) (Polynomial E) :=
    p.inv.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X))
  obtain ⟨x_a, hx_eq, hx_dvd, _⟩ := mv_newton_lift hπL F_a 0 hF_res hjac_unit
  let c_inv : v.valuationSubring := ⟨((p.val i₀ j₀).coeff 1 * (a₀ : E))⁻¹, by
    change v _ ≤ 1; rw [map_inv₀, hlamE_v, inv_one]⟩
  let aOE : v.valuationSubring := i_OL_OE a
  have ha_s : (s_norm : E) * aOE.val = (a₀ : E) * (c_inv * aOE).val := by
    rw [hs_norm]
    change ((p.val i₀ j₀).coeff 1)⁻¹ * (i_L_E (i_OL_L a)) =
      (a₀ : E) * (((p.val i₀ j₀).coeff 1 * (a₀ : E))⁻¹ * i_L_E (i_OL_L a))
    have ha0_ne : (a₀ : E) ≠ 0 := a₀.ne_zero
    field_simp [left_ne_zero_of_mul hlamE_ne, ha0_ne]
  let y_a : Fin N_tot → v.valuationSubring := fun idx =>
    Fin.addCases
      (fun j => Polynomial.eval (c_inv * aOE) (pv (e_rest j).1.1 (e_rest j).1.2))
      (fun j => Polynomial.eval (c_inv * aOE) (pi (e_in j).1.1 (e_in j).1.2))
      idx
  have hy_val : ∀ i j, (Polynomial.eval (c_inv * aOE) (pv i j)).val =
      Polynomial.eval (i_L_E (i_OL_L a)) (p_val_norm i j) := fun i j => by
    dsimp only [pv, p_val_norm]
    rw [Matrix.of_apply, heval_scale p.val hv_le (c_inv * aOE) i j, ← ha_s, ← hp_norm_ev p.val aOE.val i j]
    rfl
  have hy_ival : ∀ i j, (Polynomial.eval (c_inv * aOE) (pi i j)).val =
      Polynomial.eval (i_L_E (i_OL_L a)) (p_inv_norm i j) := fun i j => by
    dsimp only [pi, p_inv_norm]
    rw [Matrix.of_apply, heval_scale p.inv hi_le (c_inv * aOE) i j, ← ha_s, ← hp_norm_ev p.inv aOE.val i j]
    rfl
  have hy_lt : ∀ l : Fin N_tot, v (y_a l - i_OL_OE 0).val < 1 := by
    intro l; rw [map_zero, sub_zero]; apply (hred_OE_ker _).mp
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [y_a, Fin.addCases_left, pv, Matrix.of_apply]
      have h0_arg : red_OE (c_inv * aOE) = 0 := by rw [map_mul, hi_OL_OE_red, (hred_ker a).mpr ha, mul_zero]
      rw [hlam0 (c_inv * aOE) h0_arg (e_rest j).1.1 (e_rest j).1.2, hU_R0_eq]
      exact Matrix.one_apply_ne (hS_in_ne _ (hS_rest_sub _ (e_rest j).2))
    · simp only [y_a, Fin.addCases_right]
      have h0_arg : red_OE (c_inv * aOE) = 0 := by rw [map_mul, hi_OL_OE_red, (hred_ker a).mpr ha, mul_zero]
      have hev0 : ∀ z : v.valuationSubring,
          red_OE (Polynomial.eval z (pi (e_in j).1.1 (e_in j).1.2)) =
            ∑ d ∈ (p.inv (e_in j).1.1 (e_in j).1.2).support,
              red_OE ⟨(p.inv (e_in j).1.1 (e_in j).1.2).coeff d * (a₀ : E) ^ d, hi_le _ _ d⟩ *
                (red_OE z) ^ d := fun z => by
        dsimp only [pi]; rw [Matrix.of_apply, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        change red_OE (Polynomial.eval z (Polynomial.monomial d _)) = _
        rw [Polynomial.eval_monomial, map_mul, map_pow]
      have heq0 : red_OE (Polynomial.eval (c_inv * aOE) (pi (e_in j).1.1 (e_in j).1.2)) =
          red_OE (Polynomial.eval 0 (pi (e_in j).1.1 (e_in j).1.2)) := by
        rw [hev0 (c_inv * aOE), hev0 0, h0_arg, map_zero]
      rw [heq0]
      have hne := hS_in_ne (e_in j).1 (e_in j).2
      have hpi0 : Polynomial.eval 0 (pi (e_in j).1.1 (e_in j).1.2) = 0 := by
        apply Subtype.ext
        dsimp only [pi]; rw [Matrix.of_apply, heval_scale p.inv hi_le 0 (e_in j).1.1 (e_in j).1.2,
          show (0 : v.valuationSubring).val = 0 from rfl, mul_zero]
        have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M (e_in j).1.1 (e_in j).1.2) hp_inv0
        exact this.trans (Matrix.one_apply_ne hne)
      rw [hpi0, map_zero]
  have hy_F : ∀ idx : Fin N_tot, eval y_a (MvPolynomial.map i_OL_OE (F_a idx)) = 0 := by
    let g_a : (Matrix (Fin m) (Fin m) E)ˣ :=
      Units.map ((Polynomial.evalRingHom ((s_norm : E) * aOE.val)).mapMatrix.toMonoidHom) p
    have hga_mem : g_a ∈ G₂' := hU_mem _
    have hsub_pt : ∀ z : Bool × Fin m × Fin m,
        (eval y_a (MvPolynomial.map i_OL_OE (sub_a z))).val = matPtL g_a z := by
      rintro ⟨bl, i, j⟩; cases bl
      · dsimp only [sub_a, matPtL]; simp only [Bool.false_eq_true, ite_false]
        by_cases h : (i, j) ∈ S_in
        · simp only [dif_pos h, MvPolynomial.map_X, eval_X, y_a, Fin.addCases_right, Equiv.apply_symm_apply]
          exact (hy_ival i j).trans (hp_norm_ev p.inv aOE.val i j)
        · simp only [dif_neg h, MvPolynomial.map_C, eval_C]
          change i_L_E (i_OL_L (if i = j then 1 else 0)) = Polynomial.eval ((s_norm : E) * aOE.val) (p.inv i j)
          rw [hp_inv_out i j h]; by_cases hij : i = j <;> simp [hij]
      · dsimp only [sub_a, matPtL]; simp only [ite_true]
        by_cases hr : (i, j) ∈ S_rest
        · simp only [dif_pos hr, MvPolynomial.map_X, eval_X, y_a, Fin.addCases_left, Equiv.apply_symm_apply]
          exact (hy_val i j).trans (hp_norm_ev p.val aOE.val i j)
        · by_cases hi0 : (i, j) = (i₀, j₀)
          · have hi_eq : i = i₀ := (Prod.mk.inj hi0).1
            have hj_eq : j = j₀ := (Prod.mk.inj hi0).2
            subst hi_eq; subst hj_eq
            have hstep : eval y_a (MvPolynomial.map i_OL_OE (sub_a (true, i, j))) = i_OL_OE a := by
              change eval y_a (MvPolynomial.map i_OL_OE (if h : (i, j) ∈ S_rest then _ else if (i, j) = (i, j) then C a else _)) = i_OL_OE a
              rw [dite_eq_right hr, ite_eq_left rfl, MvPolynomial.map_C, eval_C]
            rw [hstep]
            change i_L_E (i_OL_L a) = Polynomial.eval ((s_norm : E) * i_L_E (i_OL_L a)) (p.val i j)
            rw [hp_i0j0, hs_norm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              mul_inv_cancel_left₀ (left_ne_zero_of_mul hlamE_ne)]
          · have hnot : (i, j) ∉ S_in := hnot_rest i j hr hi0
            simp only [dif_neg hr, ite_eq_right hi0, MvPolynomial.map_C, eval_C]
            change i_L_E (i_OL_L (if i = j then 1 else 0)) = Polynomial.eval ((s_norm : E) * aOE.val) (p.val i j)
            rw [hp_val_out i j hnot]; by_cases hij : i = j <;> simp [hij]
    have hcomp_ev : ∀ q : MvPolynomial (Bool × Fin m × Fin m) OL,
        (eval y_a (MvPolynomial.map i_OL_OE (eval₂ C sub_a q))).val =
          eval₂ (i_L_E.comp i_OL_L) (matPtL g_a) q := fun q => by
      have h1 : eval y_a (MvPolynomial.map i_OL_OE (eval₂ C sub_a q)) =
          eval₂Hom i_OL_OE y_a (eval₂ C sub_a q) := eval_map _ _ _
      rw [h1, MvPolynomial.hom_eval₂,
        show (eval₂Hom i_OL_OE y_a).comp C = i_OL_OE from RingHom.ext fun r => by simp]
      change v.valuationSubring.subtype (eval₂ i_OL_OE (fun z => eval₂Hom i_OL_OE y_a (sub_a z)) q) = _
      rw [MvPolynomial.hom_eval₂]
      have hc : v.valuationSubring.subtype.comp i_OL_OE = i_L_E.comp i_OL_L := RingHom.ext fun r => rfl
      rw [hc]
      refine congrArg (fun fn => eval₂ (i_L_E.comp i_OL_L) fn q) (funext fun z => ?_)
      have hz := hsub_pt z
      rw [eval_map] at hz; exact hz
    intro idx; apply Subtype.ext; change (eval y_a _).val = 0
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [F_a, Fin.addCases_left, hcomp_ev]
      exact (hJ₂_iff _).mp (hg_mem (rows i)) g_a hga_mem
    · dsimp only [F_a]; rw [Fin.addCases_right, hcomp_ev]
      dsimp only [E_poly]
      rw [eval₂_sub, eval₂_sum, eval₂_C]
      have hsum_eq : ∑ l : Fin m, eval₂ (i_L_E.comp i_OL_L) (matPtL g_a) (X (true, (e_in j).1.1, l) * X (false, l, (e_in j).1.2)) =
          (g_a.val * g_a.inv) (e_in j).1.1 (e_in j).1.2 := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [eval₂_mul, eval₂_X, eval₂_X]; rfl
      rw [hsum_eq, congrArg (fun M : Matrix (Fin m) (Fin m) E => M (e_in j).1.1 (e_in j).1.2) g_a.val_inv]
      by_cases hij : (e_in j).1.1 = (e_in j).1.2
      · simp [hij, Matrix.one_apply]
      · simp [hij, Matrix.one_apply]
  have hy_eq : y_a = fun l => i_OL_OE (x_a l) :=
    mv_newton_unique_oe v i_OL_OE F_a 0 hjac_unit y_a (fun l => i_OL_OE (x_a l))
      hy_F (fun i => by
        rw [eval_map]
        have h := MvPolynomial.hom_eval₂ (F_a i) (RingHom.id OL) i_OL_OE x_a
        rw [RingHom.comp_id] at h
        rw [← h, show eval₂ (RingHom.id OL) x_a (F_a i) = 0 from hx_eq i, map_zero])
      hy_lt (fun l => by
        rw [← map_sub]; apply (hred_OE_ker _).mp; rw [hi_OL_OE_red]
        exact (hred_ker _).mpr (by simpa using hx_dvd l))
  intro i j
  by_cases hr : (i, j) ∈ S_rest
  · refine ⟨i_OL_L (x_a (Fin.castAdd N_in (e_rest.symm ⟨(i, j), hr⟩))), ?_⟩
    have h := congrArg Subtype.val (congrFun hy_eq (Fin.castAdd N_in (e_rest.symm ⟨(i, j), hr⟩)))
    simp only [y_a, Fin.addCases_left, Equiv.apply_symm_apply] at h
    exact h.symm.trans (hy_val i j)
  · by_cases hi0 : (i, j) = (i₀, j₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi0
      refine ⟨i_OL_L a, ?_⟩
      rw [show Polynomial.eval (i_L_E (i_OL_L a)) (p_val_norm i j) =
        Polynomial.eval ((s_norm : E) * aOE.val) (p.val i j) from hp_norm_ev p.val aOE.val i j,
        hp_i0j0, hs_norm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_inv_cancel_left₀ (left_ne_zero_of_mul hlamE_ne)]
      rfl
    · refine ⟨if i = j then 1 else 0, ?_⟩
      have hnot : (i, j) ∉ S_in := hnot_rest i j hr hi0
      rw [show Polynomial.eval (i_L_E (i_OL_L a)) (p_val_norm i j) =
        Polynomial.eval ((s_norm : E) * aOE.val) (p.val i j) from hp_norm_ev p.val aOE.val i j,
        hp_val_out i j hnot]
      by_cases hij : i = j <;> simp [hij]

lemma descend_poly_mat_OL
    {OL L E Γ₀ : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Field L] [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    {m : ℕ} {πL : OL} (hπL : Irreducible πL)
    (i_OL_L : OL →+* L) (i_L_E : L →+* E) (hi_OL_L : Function.Injective i_OL_L)
    (v : Valuation E Γ₀) (hL_OE : ∀ x : L, v (i_L_E x) ≤ 1 → ∃ a : OL, i_OL_L a = x)
    (p_val p_val_norm : Matrix (Fin m) (Fin m) (Polynomial E)) (s_norm a₀ : Eˣ)
    (hcoeff_norm : ∀ i j d, (p_val_norm i j).coeff d = (p_val i j).coeff d * (s_norm : E) ^ d)
    (hv_le : ∀ i j d, v ((p_val i j).coeff d * (a₀ : E) ^ d) ≤ 1)
    (hlamE_v : v ((s_norm : E)⁻¹ * (a₀ : E)) = 1)
    (hpts_in_L : ∀ a : OL, πL ∣ a → ∀ i j : Fin m,
      ∃ y : L, i_L_E y = Polynomial.eval (i_L_E (i_OL_L a)) (p_val_norm i j)) :
    ∀ i j : Fin m, ∃ q : Polynomial OL,
      q.map (i_L_E.comp i_OL_L) = p_val_norm i j := by
  let D : ℕ := Finset.univ.sup fun q : Fin m × Fin m => (p_val_norm q.1 q.2).natDegree
  let pts : Fin (D + 1) → L := fun k => i_OL_L (πL ^ (k.val + 1))
  have hpts_inj : Function.Injective pts := fun k₁ k₂ h => by
    have hp_eq : πL ^ (k₁.val + 1) = πL ^ (k₂.val + 1) := hi_OL_L h
    by_contra hne
    have hlt_or : k₁.val < k₂.val ∨ k₂.val < k₁.val := lt_or_gt_of_ne (fun he => hne (Fin.ext he))
    rcases hlt_or with hlt | hlt
    · have h1 : πL ^ (k₁.val + 1) * 1 = πL ^ (k₁.val + 1) * πL ^ (k₂.val - k₁.val) := by
        rw [mul_one, ← pow_add, show k₁.val + 1 + (k₂.val - k₁.val) = k₂.val + 1 by omega]; exact hp_eq
      have hu : πL ^ (k₂.val - k₁.val) = 1 := (mul_left_cancel₀ (pow_ne_zero _ hπL.ne_zero) h1).symm
      exact hπL.not_isUnit (isUnit_of_dvd_one ⟨πL ^ (k₂.val - k₁.val - 1), by
        rw [← pow_succ', show k₂.val - k₁.val - 1 + 1 = k₂.val - k₁.val by omega, hu]⟩)
    · have h1 : πL ^ (k₂.val + 1) * 1 = πL ^ (k₂.val + 1) * πL ^ (k₁.val - k₂.val) := by
        rw [mul_one, ← pow_add, show k₂.val + 1 + (k₁.val - k₂.val) = k₁.val + 1 by omega]; exact hp_eq.symm
      have hu : πL ^ (k₁.val - k₂.val) = 1 := (mul_left_cancel₀ (pow_ne_zero _ hπL.ne_zero) h1).symm
      exact hπL.not_isUnit (isUnit_of_dvd_one ⟨πL ^ (k₁.val - k₂.val - 1), by
        rw [← pow_succ', show k₁.val - k₂.val - 1 + 1 = k₁.val - k₂.val by omega, hu]⟩)
  intro i j
  have hdeg : (p_val_norm i j).natDegree ≤ D :=
    Finset.le_sup (f := fun q : Fin m × Fin m => (p_val_norm q.1 q.2).natDegree) (Finset.mem_univ (i, j))
  obtain ⟨qL, hqL⟩ := poly_descent_of_eval_pts i_L_E D (p_val_norm i j) hdeg pts hpts_inj
    (fun k => hpts_in_L (πL ^ (k.val + 1)) (dvd_pow_self πL (Nat.succ_ne_zero _)) i j)
  have hcoeff_OL : ∀ d : ℕ, ∃ c_OL : OL, i_OL_L c_OL = qL.coeff d := fun d => by
    apply hL_OE
    have hc_eq : i_L_E (qL.coeff d) = (p_val i j).coeff d * (s_norm : E) ^ d := by
      rw [← Polynomial.coeff_map, hqL, hcoeff_norm]
    rw [hc_eq]
    have hs_eq : (s_norm : E) = (a₀ : E) * ((s_norm : E)⁻¹ * (a₀ : E))⁻¹ := by
      field_simp [s_norm.ne_zero, a₀.ne_zero]
    rw [hs_eq, mul_pow, ← mul_assoc, map_mul, map_pow, map_inv₀, hlamE_v, inv_one, one_pow, mul_one]
    exact hv_le i j d
  choose c_OL hc_OL using hcoeff_OL
  refine ⟨∑ d ∈ qL.support, Polynomial.monomial d (c_OL d), ?_⟩
  rw [← hqL, ← Polynomial.map_map]; congr 1
  rw [Polynomial.ext_iff]; intro d
  rw [Polynomial.coeff_map, show (∑ e ∈ qL.support, Polynomial.monomial e (c_OL e)).coeff d =
      ∑ e ∈ qL.support, (Polynomial.monomial e (c_OL e)).coeff d from
    map_sum (Polynomial.lcoeff OL d) _ _]
  by_cases hd : d ∈ qL.support
  · rw [Finset.sum_eq_single d (fun e _ hne => by simp [Polynomial.coeff_monomial, hne])
      (fun hm => (hm hd).elim), Polynomial.coeff_monomial, Finsupp.single_eq_same, hc_OL d]
  · rw [Finset.sum_eq_zero fun e he => by simp [Polynomial.coeff_monomial, show e ≠ d from fun h => hd (h ▸ he)],
      map_zero, Polynomial.notMem_support_iff.mp hd]

lemma poly_red_eq_pR
    {OL L E Γ₀ k : Type} [CommRing OL] [Field L] [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] [Field k] [Infinite k]
    {m : ℕ} (i_OL_L : OL →+* L) (i_L_E : L →+* E) (v : Valuation E Γ₀)
    (hi_OE : ∀ x : OL, v (i_L_E (i_OL_L x)) ≤ 1)
    (red_OE : v.valuationSubring →+* k)
    (hred_OE_surj : Function.Surjective red_OE)
    (red : OL →+* k)
    (hred_compat : ∀ x : OL, red x = red_OE ⟨i_L_E (i_OL_L x), hi_OE x⟩)
    (p_val : Matrix (Fin m) (Fin m) (Polynomial E))
    (a₀ s_norm : Eˣ) (lam : kˣ)
    (hv_le : ∀ i j d, v ((p_val i j).coeff d * (a₀ : E) ^ d) ≤ 1)
    (hlamE_le : v ((s_norm : E)⁻¹ * (a₀ : E)) ≤ 1)
    (hlamE_v : v ((s_norm : E)⁻¹ * (a₀ : E)) = 1)
    (hlamE_ne : (s_norm : E)⁻¹ * (a₀ : E) ≠ 0)
    (hlamE_red : red_OE ⟨(s_norm : E)⁻¹ * (a₀ : E), hlamE_le⟩ = lam.val)
    (heval_scale : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E))
      (hle : ∀ i j d, v ((M i j).coeff d * (a₀ : E) ^ d) ≤ 1)
      (z : v.valuationSubring) (i j : Fin m),
      (Polynomial.eval z (∑ d ∈ (M i j).support,
        Polynomial.monomial d (⟨(M i j).coeff d * (a₀ : E) ^ d, hle i j d⟩ : v.valuationSubring))).val =
        Polynomial.eval ((a₀ : E) * z.val) (M i j))
    (hp_norm_ev : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E)) (z : E) (i j : Fin m),
      Polynomial.eval z (M.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X)) i j) =
        Polynomial.eval ((s_norm : E) * z) (M i j))
    (M_val : Matrix (Fin m) (Fin m) (Polynomial OL))
    (hq_OL : ∀ i j, (M_val i j).map (i_L_E.comp i_OL_L) =
      p_val.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X)) i j)
    (p_R_val : Matrix (Fin m) (Fin m) (Polynomial k))
    (U_R_val : k → Matrix (Fin m) (Fin m) k)
    (hpR_ev : ∀ x : k, ∀ i j, Polynomial.eval x (p_R_val i j) = U_R_val x i j)
    (hlam_eq : ∀ x : v.valuationSubring, ∀ i j,
      red_OE (Polynomial.eval x (∑ d ∈ (p_val i j).support,
        Polynomial.monomial d (⟨(p_val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩ : v.valuationSubring))) =
        U_R_val ((lam : k) * red_OE x) i j) :
    ∀ i j, Polynomial.map red (M_val i j) = p_R_val i j := by
  let i_OL_OE : OL →+* v.valuationSubring :=
    { toFun := fun x => ⟨i_L_E (i_OL_L x), hi_OE x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let c_inv : v.valuationSubring := ⟨((s_norm : E)⁻¹ * (a₀ : E))⁻¹, by
    change v _ ≤ 1; rw [map_inv₀, hlamE_v, inv_one]⟩
  have hc_inv_red : red_OE c_inv = lam.val⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← hlamE_red, ← map_mul, show c_inv * ⟨_, hlamE_le⟩ = 1 from
      Subtype.ext (inv_mul_cancel₀ hlamE_ne), map_one])
  intro i j; apply Polynomial.funext; intro y
  obtain ⟨x, rfl⟩ := hred_OE_surj y
  have hL : Polynomial.eval (red_OE x) (Polynomial.map red (M_val i j)) =
      red_OE (Polynomial.eval x (Polynomial.map i_OL_OE (M_val i j))) := by
    rw [show red = red_OE.comp i_OL_OE from RingHom.ext hred_compat, ← Polynomial.map_map, Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ (Polynomial.map i_OL_OE (M_val i j)) (RingHom.id _) red_OE x
    rw [RingHom.comp_id] at h; exact h.symm
  have hE : Polynomial.eval x (Polynomial.map i_OL_OE (M_val i j)) =
      Polynomial.eval (c_inv * x) (∑ d ∈ (p_val i j).support,
        Polynomial.monomial d (⟨(p_val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩ : v.valuationSubring)) := by
    apply Subtype.ext
    have h1 : (Polynomial.eval x (Polynomial.map i_OL_OE (M_val i j))).val =
        Polynomial.eval x.val ((M_val i j).map (i_L_E.comp i_OL_L)) := by
      rw [Polynomial.eval_map, Polynomial.eval_map]
      have h := Polynomial.hom_eval₂ (M_val i j) i_OL_OE v.valuationSubring.subtype x
      change v.valuationSubring.subtype (Polynomial.eval₂ i_OL_OE x (M_val i j)) = _
      rw [h]; rfl
    have h2 := heval_scale p_val hv_le (c_inv * x) i j
    have harg : (s_norm : E) * x.val = (a₀ : E) * (c_inv * x).val := by
      change (s_norm : E) * x.val = (a₀ : E) * (((s_norm : E)⁻¹ * (a₀ : E))⁻¹ * x.val)
      field_simp [s_norm.ne_zero, a₀.ne_zero]
    rw [h1, hq_OL i j, hp_norm_ev p_val x.val i j, h2, harg]
  rw [hL, hE, hlam_eq (c_inv * x) i j, map_mul, hc_inv_red, mul_inv_cancel_left₀ lam.ne_zero, hpR_ev]

lemma poly_mat_mul_eq_one
    {OL E : Type} [CommRing OL] [Field E] [Infinite E] {m : ℕ}
    (incl : OL →+* E) (hinj : Function.Injective incl)
    (A B : Matrix (Fin m) (Fin m) (Polynomial OL))
    (hev : ∀ x : E,
      (Polynomial.evalRingHom x).mapMatrix (A.map (Polynomial.mapRingHom incl)) *
      (Polynomial.evalRingHom x).mapMatrix (B.map (Polynomial.mapRingHom incl)) = 1) :
    A * B = 1 := by
  apply Matrix.ext; intro i j
  exact (AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun d => hinj (by
    have heq : (A.map (Polynomial.mapRingHom incl) *
        B.map (Polynomial.mapRingHom incl)) i j =
        (1 : Matrix (Fin m) (Fin m) (Polynomial E)) i j := Polynomial.funext fun x => by
      have hm : (Polynomial.evalRingHom x).mapMatrix
          (A.map (Polynomial.mapRingHom incl) * B.map (Polynomial.mapRingHom incl)) = 1 := by
        rw [map_mul]; exact hev x
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hm
      change Polynomial.eval x _ = Polynomial.eval x _
      by_cases hij : i = j
      · subst hij; simpa [Polynomial.eval_one] using h
      · simpa [hij, Polynomial.eval_zero] using h
    have hc := congrArg (fun r : Polynomial E => r.coeff d) heq
    have hL : (A * B).map (Polynomial.mapRingHom incl) i j =
        (A.map (Polynomial.mapRingHom incl) * B.map (Polynomial.mapRingHom incl)) i j :=
      congrArg (fun M => M i j) ((Polynomial.mapRingHom incl).mapMatrix.map_mul A B)
    rw [← hL, Matrix.map_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hc
    change incl (((A * B) i j).coeff d) = incl (((1 : Matrix (Fin m) (Fin m) (Polynomial OL)) i j).coeff d)
    rw [hc]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply, Polynomial.coeff_one]
    · simp [Matrix.one_apply_ne hij])))

end
end V4UMPA
