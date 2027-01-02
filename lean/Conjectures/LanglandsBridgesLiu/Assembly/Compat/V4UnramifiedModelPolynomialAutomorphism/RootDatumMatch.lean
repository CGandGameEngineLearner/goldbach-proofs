-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatch.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 c2a5625e529e56f794f2526b9a7a45ab6ef774b1c61ed0b0b490f3ca4c4a6bdf.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftF
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.CocharInTorus

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Construct a generic integer vector `v : Fin r → ℤ` separating all distinct weights `w i ≠ w j`. -/
lemma exists_sep_vec {m r : ℕ} (w : Fin m → Fin r → ℤ) :
    ∃ v : Fin r → ℤ, ∀ i j : Fin m, (∑ a : Fin r, w i a * v a = ∑ a : Fin r, w j a * v a) ↔ w i = w j := by
  let B : ℤ := 1 + 2 * (Finset.univ.sup fun i : Fin m => Finset.univ.sup fun a : Fin r => (w i a).natAbs)
  have hB_pos : 0 < B := by positivity
  have hbound : ∀ (i j : Fin m) (a : Fin r), |w i a - w j a| < B := fun i j a => by
    have h1 : (w i a).natAbs ≤ Finset.univ.sup fun x : Fin m => Finset.univ.sup fun b : Fin r => (w x b).natAbs :=
      le_trans (Finset.le_sup (f := fun b : Fin r => (w i b).natAbs) (Finset.mem_univ a))
        (Finset.le_sup (f := fun x : Fin m => Finset.univ.sup fun b : Fin r => (w x b).natAbs) (Finset.mem_univ i))
    have h2 : (w j a).natAbs ≤ Finset.univ.sup fun x : Fin m => Finset.univ.sup fun b : Fin r => (w x b).natAbs :=
      le_trans (Finset.le_sup (f := fun b : Fin r => (w j b).natAbs) (Finset.mem_univ a))
        (Finset.le_sup (f := fun x : Fin m => Finset.univ.sup fun b : Fin r => (w x b).natAbs) (Finset.mem_univ j))
    have ha1 : |w i a| ≤ (w i a).natAbs := le_of_eq (Int.abs_eq_natAbs _)
    have ha2 : |w j a| ≤ (w j a).natAbs := le_of_eq (Int.abs_eq_natAbs _)
    dsimp only [B]; linarith [abs_sub (w i a) (w j a)]
  have huniq : ∀ (k : ℕ) (d : Fin k → ℤ),
      (∀ a, |d a| < B) → (∑ a : Fin k, d a * B ^ a.val = 0) → ∀ a, d a = 0 := by
    intro k; induction k with
    | zero => intro _ _ _ a; exact Fin.elim0 a
    | succ k ih =>
      intro d hd hsum
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc] at hsum
      have hdvd : B ∣ d 0 := by
        refine ⟨-∑ a : Fin k, d a.succ * B ^ a.val, ?_⟩
        rw [← Finset.sum_mul] at hsum
        linarith
      have hd0 : d 0 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        have hlt := hd 0; rw [hq, abs_mul, abs_of_pos hB_pos] at hlt
        have hq0 : q = 0 := by
          by_contra hne; have : 1 ≤ |q| := Int.one_le_abs hne; nlinarith
        rw [hq, hq0, mul_zero]
      rw [hd0, zero_add, ← Finset.sum_mul] at hsum
      have hrest := (mul_eq_zero.mp hsum).resolve_right hB_pos.ne'
      have hih := ih (fun a => d a.succ) (fun a => hd a.succ) hrest
      intro a; refine Fin.cases hd0 hih a
  refine ⟨fun a => B ^ a.val, fun i j => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have hsub : ∑ a : Fin r, (w i a - w j a) * B ^ a.val = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
  funext a; exact sub_eq_zero.mp (huniq r (fun b => w i b - w j b) (hbound i j) hsub a)

/-- Lift a matrix unit `w₀ ∈ GL_m(k)` whose entries lie in `kd_d` verbatim to `GL_m(OL_d)`. -/
lemma lift_unit_to_ol
    {p t d m : ℕ} [Fact p.Prime] (hd : 0 < d)
    {E OL k : Type} [Field E] [CharP E p] [CommRing OL] [Field k]
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_symm : ∀ (d' : ℕ) (_hd' : 0 < d') (y : k),
      y ^ (p ^ (t * d')) = y → (e_K0.symm y).1 ^ (p ^ (t * d')) = (e_K0.symm y).1)
    (ι_kd_OL : finSubfieldA E p (t * d) →+* OL)
    (red : OL →+* k)
    (hred_eq : ∀ z : finSubfieldA E p (t * d), red (ι_kd_OL z) = e_K0 ⟨z.1, ⟨d, hd, z.2⟩⟩)
    (w₀ : (Matrix (Fin m) (Fin m) k)ˣ)
    (hpow : ∀ i j, (w₀.val i j) ^ (p ^ (t * d)) = w₀.val i j ∧
                   (w₀.inv i j) ^ (p ^ (t * d)) = w₀.inv i j) :
    ∃ u : (Matrix (Fin m) (Fin m) OL)ˣ,
      Units.map (red.mapMatrix.toMonoidHom) u = w₀ := by
  let kd := finSubfieldA E p (t * d)
  let mk : Matrix (Fin m) (Fin m) kd :=
    Matrix.of fun i j => ⟨(e_K0.symm (w₀.val i j)).1, he_K0_symm d hd _ (hpow i j).1⟩
  let mki : Matrix (Fin m) (Fin m) kd :=
    Matrix.of fun i j => ⟨(e_K0.symm (w₀.inv i j)).1, he_K0_symm d hd _ (hpow i j).2⟩
  have h1 : mk * mki = 1 := by
    ext i j; rw [Matrix.mul_apply]; push_cast; simp only [mk, mki, Matrix.of_apply]
    have he := congrArg e_K0.symm (congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) w₀.mul_inv)
    rw [Matrix.mul_apply, map_sum] at he
    by_cases hij : i = j <;> simpa [map_mul, Matrix.one_apply, hij] using congrArg Subtype.val he
  have h2 : mki * mk = 1 := by
    ext i j; rw [Matrix.mul_apply]; push_cast; simp only [mk, mki, Matrix.of_apply]
    have he := congrArg e_K0.symm (congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) w₀.inv_mul)
    rw [Matrix.mul_apply, map_sum] at he
    by_cases hij : i = j <;> simpa [map_mul, Matrix.one_apply, hij] using congrArg Subtype.val he
  let u_kd : (Matrix (Fin m) (Fin m) kd)ˣ := ⟨mk, mki, h1, h2⟩
  refine ⟨Units.map (ι_kd_OL.mapMatrix.toMonoidHom) u_kd, ?_⟩
  apply Units.ext; ext i j
  change red (ι_kd_OL (mk i j)) = w₀.val i j
  rw [hred_eq]; exact e_K0.apply_symm_apply _

private lemma poly_ext {R : Type} [Semiring R] {p q : Polynomial R} (h : ∀ d, p.coeff d = q.coeff d) :
    p = q :=
  AddMonoidAlgebra.ext (by ext d; exact h d)

private lemma poly_coeff_monomial_of_ne {R : Type} [Semiring R] {m n : ℕ} (a : R) (h : m ≠ n) :
    (Polynomial.monomial m a).coeff n = 0 := by
  simp [Polynomial.coeff_monomial, h]

private lemma poly_coeff_monomial_same {R : Type} [Semiring R] (m : ℕ) (a : R) :
    (Polynomial.monomial m a).coeff m = a := by
  simp [Polynomial.coeff_monomial]

lemma coeff_finset_sum {R ι : Type} [Semiring R] (s : Finset ι) (g : ι → Polynomial R) (d : ℕ) :
    (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d :=
  map_sum (Polynomial.lcoeff R d) g s

private lemma scale_poly_mat_mul_one
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) {m : ℕ}
    (a₀ : Eˣ)
    (p : (Matrix (Fin m) (Fin m) (Polynomial E))ˣ)
    (hle_v : ∀ i j d, v ((p.val i j).coeff d * (a₀ : E) ^ d) ≤ 1)
    (hle_i : ∀ i j d, v ((p.inv i j).coeff d * (a₀ : E) ^ d) ≤ 1) :
    let qv : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
      Matrix.of fun i j => ∑ d ∈ (p.val i j).support,
        Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hle_v i j d⟩
    let qi : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
      Matrix.of fun i j => ∑ d ∈ (p.inv i j).support,
        Polynomial.monomial d ⟨(p.inv i j).coeff d * (a₀ : E) ^ d, hle_i i j d⟩
    qv * qi = 1 := by
  intro qv qi
  have heqM : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E))
      (hM : ∀ i j d, v ((M i j).coeff d * (a₀ : E) ^ d) ≤ 1),
      (Matrix.of fun i j => ∑ e ∈ (M i j).support,
        Polynomial.monomial e ⟨(M i j).coeff e * (a₀ : E) ^ e, hM i j e⟩).map
          (Polynomial.mapRingHom v.valuationSubring.subtype) =
      M.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (a₀ : E) * Polynomial.X)) := fun M hM => by
    apply Matrix.ext; intro u w
    refine poly_ext fun e => ?_
    change (((∑ x ∈ (M u w).support,
      Polynomial.monomial x (⟨(M u w).coeff x * (a₀ : E) ^ x, hM u w x⟩ : v.valuationSubring)).map
        v.valuationSubring.subtype).coeff e) =
      ((M u w).eval₂ Polynomial.C (Polynomial.C (a₀ : E) * Polynomial.X)).coeff e
    rw [Polynomial.coeff_map, coeff_finset_sum]
    have hRHS : ((M u w).eval₂ Polynomial.C (Polynomial.C (a₀ : E) * Polynomial.X)).coeff e =
        ∑ x ∈ Finset.range ((M u w).natDegree + 1),
          (Polynomial.C ((M u w).coeff x) * (Polynomial.C (a₀ : E) * Polynomial.X) ^ x).coeff e := by
      rw [Polynomial.eval₂_eq_sum_range, coeff_finset_sum]
    rw [hRHS]
    have hterm_l : ∀ x, ((Polynomial.monomial x (⟨(M u w).coeff x * (a₀ : E) ^ x, hM u w x⟩ : v.valuationSubring)).coeff e).1 =
        if x = e then (M u w).coeff x * (a₀ : E) ^ x else 0 := fun x => by
      by_cases h : x = e
      · subst h; rw [if_pos rfl, poly_coeff_monomial_same]
      · rw [if_neg h, poly_coeff_monomial_of_ne _ h]; rfl
    have hterm_r : ∀ x, (Polynomial.C ((M u w).coeff x) * (Polynomial.C (a₀ : E) * Polynomial.X) ^ x).coeff e =
        if x = e then (M u w).coeff x * (a₀ : E) ^ x else 0 := fun x => by
      rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : x = e
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [map_sum]
    change (∑ x ∈ (M u w).support,
      ((Polynomial.monomial x (⟨(M u w).coeff x * (a₀ : E) ^ x, hM u w x⟩ : v.valuationSubring)).coeff e).1) = _
    simp_rw [hterm_l, hterm_r]
    by_cases hm : e ∈ (M u w).support
    · rw [Finset.sum_eq_single e (fun b _ hne => if_neg hne) (fun h => (h hm).elim),
          Finset.sum_eq_single e (fun b _ hne => if_neg hne) (fun h =>
            (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp e hm)))).elim)]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = e => hm (h ▸ hb))),
          Finset.sum_eq_zero (fun b _ => by
            split_ifs with hbe
            · subst hbe; simp [Polynomial.notMem_support_iff.mp hm]
            · rfl)]
  let φ : Polynomial E →+* Polynomial E :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (a₀ : E) * Polynomial.X)
  let ψ : Polynomial v.valuationSubring →+* Polynomial E :=
    Polynomial.mapRingHom v.valuationSubring.subtype
  have hmat_mul : (qv * qi).map ψ = 1 := by
    have h1 : (qv * qi).map ψ = qv.map ψ * qi.map ψ := ψ.mapMatrix.map_mul qv qi
    rw [h1, heqM p.val hle_v, heqM p.inv hle_i]
    have h2 : p.val.map φ * p.inv.map φ = (p.val * p.inv).map φ := (φ.mapMatrix.map_mul p.val p.inv).symm
    rw [h2, p.val_inv]; exact φ.mapMatrix.map_one
  apply Matrix.ext; intro i j
  refine poly_ext fun d => Subtype.ext ?_
  have hc := congrArg (fun M : Matrix (Fin m) (Fin m) (Polynomial E) => (M i j).coeff d) hmat_mul
  change (((qv * qi) i j).map v.valuationSubring.subtype).coeff d = ((1 : Matrix (Fin m) (Fin m) (Polynomial E)) i j).coeff d at hc
  rw [Polynomial.coeff_map] at hc
  have h1c : ((1 : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring)) i j).coeff d =
      if i = j then (1 : Polynomial v.valuationSubring).coeff d else 0 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h2c : ((1 : Matrix (Fin m) (Fin m) (Polynomial E)) i j).coeff d =
      if i = j then (1 : Polynomial E).coeff d else 0 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1c]; rw [h2c] at hc
  change (((qv * qi) i j).coeff d).1 = _ at hc
  rw [hc]; by_cases hij : i = j <;> by_cases hd0 : d = 0 <;> simp [hij, hd0, Polynomial.coeff_one]

/-- In a complete algebraically closed valued field `E` with valuation `v : Valuation E Γ₀`,
rescale a polynomial unit `p` of weight `α ≠ 0` so all entries lie in `OE` and some nonzero
positive-degree coefficient equals `1` (hence `red(p(1)) ≠ 1`). -/
lemma scale_poly_unit_to_oe
    {E Γ₀ : Type} [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) {m r : ℕ}
    (w : Fin m → Fin r → ℤ) (α : Fin r → ℤ) (hα : α ≠ 0)
    (p : (Matrix (Fin m) (Fin m) (Polynomial E))ˣ)
    (hp0 : p.val.map (Polynomial.eval 0) = 1)
    (hp_ne : ∃ x : E, p.val.map (Polynomial.eval x) ≠ 1)
    (hwt : ∀ (s : Fin r → Eˣ) (x : E),
      torUnit w s * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p * (torUnit w s)⁻¹ =
        Units.map ((Polynomial.evalRingHom ((∏ l : Fin r, (s l : E) ^ α l) * x)).mapMatrix.toMonoidHom) p) :
    (∀ i j d, (p.val i j).coeff d ≠ 0 →
      (w i - w j = (d : ℤ) • α) ∧ (d = 0 → i = j ∧ (p.val i j).coeff 0 = 1)) ∧
    (∀ i j d, (p.inv i j).coeff d ≠ 0 →
      (w i - w j = (d : ℤ) • α) ∧ (d = 0 → i = j ∧ (p.inv i j).coeff 0 = 1)) ∧
    ∃ (a₀ : Eˣ) (i₀ j₀ : Fin m) (d₀ : ℕ),
      0 < d₀ ∧ w i₀ - w j₀ = (d₀ : ℤ) • α ∧
      v ((p.val i₀ j₀).coeff d₀ * (a₀ : E) ^ d₀) = 1 ∧
      (∀ i j d, v ((p.val i j).coeff d * (a₀ : E) ^ d) ≤ 1) ∧
      (∀ i j d, v ((p.inv i j).coeff d * (a₀ : E) ^ d) ≤ 1) := by
  classical
  have hwt_coeff : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E)),
      (∀ (s : Fin r → Eˣ) (x : E),
        (torUnit w s).val * M.map (Polynomial.eval x) * (torUnit w s).inv =
          M.map (Polynomial.eval ((∏ l : Fin r, (s l : E) ^ α l) * x))) →
      ∀ i j d, (M i j).coeff d ≠ 0 → w i - w j = (d : ℤ) • α := by
    intro M hM i j d hne
    have heq_poly : ∀ (s : Fin r → Eˣ),
        ((∏ l : Fin r, (s l : E) ^ (w i l - w j l)) : E) * (M i j).coeff d =
          ((∏ l : Fin r, (s l : E) ^ α l) : E) ^ d * (M i j).coeff d := fun s => by
      have hchi : ∀ x : E,
          (∏ l : Fin r, (s l : E) ^ (w i l - w j l)) * Polynomial.eval x (M i j) =
            Polynomial.eval ((∏ l : Fin r, (s l : E) ^ α l) * x) (M i j) := fun x => by
        have hm := congrArg (fun A : Matrix (Fin m) (Fin m) E => A i j) (hM s x)
        have hinv : (torUnit w s).inv = Matrix.diagonal fun u => ((∏ l, (s l) ^ (-w u l) : Eˣ) : E) := by
          have hm1 : (Matrix.diagonal fun u => ((∏ l, (s l) ^ (-w u l) : Eˣ) : E)) * (torUnit w s).val = 1 := by
            change Matrix.diagonal _ * Matrix.diagonal _ = 1
            rw [Matrix.diagonal_mul_diagonal]
            ext u u'; by_cases h : u = u'
            · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              change Units.coeHom E ((∏ l, (s l) ^ (-w u l)) * (∏ l, (s l) ^ w u l)) = 1
              rw [← Finset.prod_mul_distrib]; simp
            · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
          have hm2 := congrArg (· * (torUnit w s).inv) hm1
          simpa [Matrix.mul_assoc, (torUnit w s).mul_inv] using hm2.symm
        rw [hinv] at hm
        change (Matrix.diagonal (fun u => ((∏ l, (s l) ^ w u l : Eˣ) : E)) *
          M.map (Polynomial.eval x) *
          Matrix.diagonal (fun u => ((∏ l, (s l) ^ (-w u l) : Eˣ) : E))) i j = _ at hm
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hm
        have hprod : ((∏ l, (s l) ^ w i l : Eˣ) : E) * ((∏ l, (s l) ^ (-w j l) : Eˣ) : E) =
            ∏ l, (s l : E) ^ (w i l - w j l) := by
          change Units.coeHom E ((∏ l, (s l) ^ w i l) * (∏ l, (s l) ^ (-w j l))) = _
          rw [← Finset.prod_mul_distrib, map_prod]
          refine Finset.prod_congr rfl fun l _ => ?_
          change ((s l) ^ w i l * (s l) ^ (-w j l) : Eˣ).val = _
          rw [← zpow_add, ← sub_eq_add_neg, Units.val_zpow_eq_zpow_val]
        rw [mul_right_comm, hprod] at hm
        exact hm
      have hpoly : Polynomial.C (∏ l : Fin r, (s l : E) ^ (w i l - w j l)) * M i j =
          (M i j).comp (Polynomial.C (∏ l : Fin r, (s l : E) ^ α l) * Polynomial.X) :=
        Polynomial.funext fun x => by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
          exact hchi x
      have hc := congrArg (fun q : Polynomial E => q.coeff d) hpoly
      rw [Polynomial.coeff_C_mul] at hc
      have hcomp_c : ((M i j).comp (Polynomial.C (∏ l : Fin r, (s l : E) ^ α l) * Polynomial.X)).coeff d =
          (∏ l : Fin r, (s l : E) ^ α l) ^ d * (M i j).coeff d := by
        rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
        rw [show ∀ (s : Finset ℕ) (g : ℕ → Polynomial E), (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d from
          fun s g => map_sum (Polynomial.lcoeff E d) g s]
        by_cases hle : d ≤ (M i j).natDegree
        · rw [Finset.sum_eq_single d]
          · rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_self, mul_one, mul_comm]
          · intro b _ hne_b
            rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, ite_eq_right hne_b.symm, mul_zero]
          · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Finset.sum_eq_zero]
          intro b hb
          have hblt : b < d := by have := Finset.mem_range.mp hb; omega
          rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, ite_eq_right (ne_of_gt hblt), mul_zero]
      rwa [hcomp_c] at hc
    have hchi_eq : ∀ s : Fin r → Eˣ,
        ∏ l : Fin r, (s l : E) ^ (w i l - w j l - (d : ℤ) * α l) = 1 := fun s => by
      have h1 := mul_right_cancel₀ hne (heq_poly s)
      have h2 : (∏ l : Fin r, (s l : E) ^ α l) ^ d = ∏ l : Fin r, (s l : E) ^ ((d : ℤ) * α l) := by
        rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun l _ => by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
      rw [h2] at h1
      have hne_rhs : (∏ l : Fin r, (s l : E) ^ ((d : ℤ) * α l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (s l).ne_zero
      rw [show (∏ l : Fin r, (s l : E) ^ (w i l - w j l - (d : ℤ) * α l)) =
        (∏ l : Fin r, (s l : E) ^ (w i l - w j l)) / (∏ l : Fin r, (s l : E) ^ ((d : ℤ) * α l)) by
          rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun l _ => by
            rw [zpow_sub₀ (s l).ne_zero]]
      exact (div_eq_one_iff_eq hne_rhs).mpr h1
    funext l
    have hsingle : ∀ z : Eˣ, z ^ (w i l - w j l - (d : ℤ) * α l) = 1 := fun z => by
      have := hchi_eq (Pi.mulSingle l z)
      rw [Finset.prod_eq_single l (fun l' _ hne' => by simp [Pi.mulSingle_eq_of_ne hne'])
        (fun hm => (hm (Finset.mem_univ l)).elim)] at this
      exact Units.ext (by simpa [Pi.mulSingle_eq_same, Units.val_zpow_eq_zpow_val] using this)
    have he0 : w i l - w j l - (d : ℤ) * α l = 0 := by
      by_contra hne_e
      let k_n : ℕ := (w i l - w j l - (d : ℤ) * α l).natAbs
      have hk_pos : 0 < k_n := Int.natAbs_pos.mpr hne_e
      have hroot : ∀ z : E, z ^ k_n = 1 ∨ z = 0 := fun z => by
        by_cases hz : z = 0
        · exact Or.inr hz
        · left
          have h1 := congrArg Units.val (hsingle (Units.mk0 z hz))
          have h2 : z ^ k_n = 1 := by
            rcases Int.natAbs_eq (w i l - w j l - (d : ℤ) * α l) with he | he
            · rw [he, zpow_natCast] at h1; exact h1
            · rw [he, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_one, inv_eq_one] at h1
              simpa [Units.val_pow_eq_pow_val] using h1
          exact h2
      have hfin : (Polynomial.X ^ k_n - 1 : Polynomial E).roots.toFinset.card ≤ k_n :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
          ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      have hPne : (Polynomial.X ^ k_n - 1 : Polynomial E) ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : Polynomial E => f.coeff k_n) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
          ite_eq_right hk_pos.ne', sub_zero, Polynomial.coeff_zero] at hc
        exact one_ne_zero hc
      have hinf : Set.Infinite {z : E | z ≠ 0} := by
        have heq_set : {z : E | z ≠ 0} = Set.univ \ {(0 : E)} := by ext x; simp
        rw [heq_set]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
      obtain ⟨z, hz0, hznot⟩ := hinf.exists_notMem_finset (Polynomial.X ^ k_n - 1 : Polynomial E).roots.toFinset
      have h1 := (hroot z).resolve_right hz0
      exact hznot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr
        (by simp [Polynomial.IsRoot.def, h1])))
    exact sub_eq_zero.mp he0
  have hp_inv0 : p.inv.map (Polynomial.eval 0) = 1 := by
    have hm : p.val.map (Polynomial.eval 0) * p.inv.map (Polynomial.eval 0) = 1 := by
      have := congrArg (Matrix.map · (Polynomial.eval 0)) p.val_inv
      rwa [show (p.val * p.inv).map (Polynomial.eval 0) = p.val.map (Polynomial.eval 0) * p.inv.map (Polynomial.eval 0) by
        exact (Polynomial.evalRingHom 0).mapMatrix.map_mul p.val p.inv,
        show (1 : Matrix (Fin m) (Fin m) (Polynomial E)).map (Polynomial.eval 0) = 1 by
        exact (Polynomial.evalRingHom 0).mapMatrix.map_one] at this
    rwa [hp0, one_mul] at hm
  have hv_wt : ∀ i j d, (p.val i j).coeff d ≠ 0 →
      w i - w j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (p.val i j).coeff 0 = 1) := fun i j d hne =>
    ⟨hwt_coeff p.val (fun s x => congrArg Units.val (hwt s x)) i j d hne, fun hd => by
      subst hd
      have h0 : (p.val i j).coeff 0 = (1 : Matrix (Fin m) (Fin m) E) i j := by
        have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hp0
        simpa [Polynomial.coeff_zero_eq_eval_zero] using this
      by_cases hij : i = j
      · subst hij; exact ⟨rfl, by simpa [Matrix.one_apply_eq] using h0⟩
      · exact (hne (by simpa [Matrix.one_apply_ne hij] using h0)).elim⟩
  have hi_wt : ∀ i j d, (p.inv i j).coeff d ≠ 0 →
      w i - w j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (p.inv i j).coeff 0 = 1) := fun i j d hne =>
    ⟨hwt_coeff p.inv (fun s x => by
      have hinv := congrArg Units.inv (hwt s x)
      have h1 : (torUnit w s * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p * (torUnit w s)⁻¹).inv =
          (torUnit w s).val * p.inv.map (Polynomial.eval x) * (torUnit w s).inv := by
        have : (torUnit w s * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p * (torUnit w s)⁻¹)⁻¹ =
            torUnit w s * (Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p)⁻¹ * (torUnit w s)⁻¹ := by group
        exact congrArg Units.val this
      exact h1.symm.trans hinv) i j d hne, fun hd => by
      subst hd
      have h0 : (p.inv i j).coeff 0 = (1 : Matrix (Fin m) (Fin m) E) i j := by
        have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hp_inv0
        simpa [Polynomial.coeff_zero_eq_eval_zero] using this
      by_cases hij : i = j
      · subst hij; exact ⟨rfl, by simpa [Matrix.one_apply_eq] using h0⟩
      · exact (hne (by simpa [Matrix.one_apply_ne hij] using h0)).elim⟩
  -- Build finite set of all nonzero positive-degree terms `(b, i, j, d)` from `p.val` and `p.inv`.
  let termC : Bool × Fin m × Fin m × ℕ → E := fun ⟨b, i, j, d⟩ =>
    if b then (p.val i j).coeff d else (p.inv i j).coeff d
  let S_nz : Finset (Bool × Fin m × Fin m × ℕ) :=
    (Finset.univ.biUnion fun i : Fin m => Finset.univ.biUnion fun j : Fin m =>
      ((p.val i j).support.filter (0 < ·)).image fun d => (true, i, j, d)) ∪
    (Finset.univ.biUnion fun i : Fin m => Finset.univ.biUnion fun j : Fin m =>
      ((p.inv i j).support.filter (0 < ·)).image fun d => (false, i, j, d))
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨x, hx⟩ := hp_ne
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx; ext i j
    have hcoeff0 : ∀ d, 0 < d → (p.val i j).coeff d = 0 := fun d hd => by
      by_contra hne
      have hmem : (true, i, j, d) ∈ S_nz := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, hd⟩, rfl⟩⟩⟩)
      rw [hemp] at hmem; exact (Finset.notMem_empty _ hmem)
    have hconst : p.val i j = Polynomial.C ((p.val i j).coeff 0) := by
      ext d; cases d with
      | zero => simp
      | succ d => simp [Polynomial.coeff_C_succ, hcoeff0 (d + 1) (Nat.succ_pos d)]
    have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hp0
    change Polynomial.eval x (p.val i j) = (1 : Matrix (Fin m) (Fin m) E) i j
    rw [hconst, Polynomial.eval_C]; simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  -- Choose `m₀ ∈ S_nz` maximizing `v (termC m₀) ^ d` in the root-comparison preorder!
  have hex_max : ∃ m₀ ∈ S_nz, ∀ m₁ ∈ S_nz, v (termC m₁) ^ m₀.2.2.2 ≤ v (termC m₀) ^ m₁.2.2.2 := by
    have htrans : ∀ (s : Finset (Bool × Fin m × Fin m × ℕ)), s.Nonempty →
        (∀ a ∈ s, 0 < a.2.2.2) →
        ∃ m₀ ∈ s, ∀ m₁ ∈ s, v (termC m₁) ^ m₀.2.2.2 ≤ v (termC m₀) ^ m₁.2.2.2 := by
      have htr : ∀ a b c : Bool × Fin m × Fin m × ℕ, 0 < b.2.2.2 →
          v (termC a) ^ b.2.2.2 ≤ v (termC b) ^ a.2.2.2 →
          v (termC b) ^ c.2.2.2 ≤ v (termC c) ^ b.2.2.2 →
          v (termC a) ^ c.2.2.2 ≤ v (termC c) ^ a.2.2.2 := fun a b c hdb hab hbc => by
        have h1 := pow_le_pow_left₀ zero_le hab c.2.2.2
        have h2 := pow_le_pow_left₀ zero_le hbc a.2.2.2
        have h3 : (v (termC a) ^ c.2.2.2) ^ b.2.2.2 ≤ (v (termC c) ^ a.2.2.2) ^ b.2.2.2 := by
          calc (v (termC a) ^ c.2.2.2) ^ b.2.2.2
              = (v (termC a) ^ b.2.2.2) ^ c.2.2.2 := by rw [← pow_mul, mul_comm, pow_mul]
            _ ≤ (v (termC b) ^ a.2.2.2) ^ c.2.2.2 := h1
            _ = (v (termC b) ^ c.2.2.2) ^ a.2.2.2 := by rw [← pow_mul, mul_comm, pow_mul]
            _ ≤ (v (termC c) ^ b.2.2.2) ^ a.2.2.2 := h2
            _ = (v (termC c) ^ a.2.2.2) ^ b.2.2.2 := by rw [← pow_mul, mul_comm, pow_mul]
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge h3 (pow_lt_pow_left₀ hgt zero_le hdb.ne')
      intro s; induction s using Finset.induction_on with
      | empty => intro h _; exact (Finset.not_nonempty_empty h).elim
      | insert a s ha ih =>
        intro _ hpos
        by_cases hs : s.Nonempty
        · obtain ⟨m₀, hm₀, hmax⟩ := ih hs (fun x hx => hpos x (Finset.mem_insert_of_mem hx))
          rcases le_total (v (termC a) ^ m₀.2.2.2) (v (termC m₀) ^ a.2.2.2) with hle | hle
          · exact ⟨m₀, Finset.mem_insert_of_mem hm₀, fun m₁ hm₁ =>
              (Finset.mem_insert.mp hm₁).elim (fun h => h ▸ hle) (fun h => hmax m₁ h)⟩
          · exact ⟨a, Finset.mem_insert_self .., fun m₁ hm₁ => by
              rcases Finset.mem_insert.mp hm₁ with rfl | h
              · exact le_rfl
              · exact htr m₁ m₀ a (hpos m₀ (Finset.mem_insert_of_mem hm₀)) (hmax m₁ h) hle⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun m₁ hm₁ => by rw [Finset.mem_singleton.mp hm₁]⟩
    exact htrans S_nz hS_ne (fun a ha => by
      rcases Finset.mem_union.mp ha with h | h <;> (
        obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hd).2))
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := hex_max
  have hm₀_pos : 0 < m₀.2.2.2 := by
    rcases Finset.mem_union.mp hm₀_mem with h | h <;> (
      obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hd).2)
  have hm₀_ne : termC m₀ ≠ 0 := by
    rcases Finset.mem_union.mp hm₀_mem with h | h <;> (
      obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp h
      exact Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (termC m₀)⁻¹ hm₀_pos
  have ha_ne : a ≠ 0 := fun h0 => by
    rw [h0, zero_pow hm₀_pos.ne'] at ha; exact inv_ne_zero hm₀_ne ha.symm
  let a₀ : Eˣ := Units.mk0 a ha_ne
  have ha_val : v (a₀ : E) ^ m₀.2.2.2 = (v (termC m₀))⁻¹ := by
    rw [← map_pow, show (a₀ : E) ^ m₀.2.2.2 = (termC m₀)⁻¹ from ha, map_inv₀]
  have hle_all : ∀ (b : Bool) (i j : Fin m) (d : ℕ), v (termC (b, i, j, d) * (a₀ : E) ^ d) ≤ 1 := fun b i j d => by
    by_cases hd0 : d = 0
    · subst hd0; rw [pow_zero, mul_one]
      by_cases hc0 : termC (b, i, j, 0) = 0
      · rw [hc0, map_zero]; exact zero_le
      · have h1 : termC (b, i, j, 0) = 1 := by
          cases b
          · exact (hi_wt i j 0 hc0).2 rfl |>.2
          · exact (hv_wt i j 0 hc0).2 rfl |>.2
        rw [h1, map_one]
    · by_cases hc0 : termC (b, i, j, d) = 0
      · rw [hc0, zero_mul, map_zero]; exact zero_le
      · have hmem : (b, i, j, d) ∈ S_nz := by
          cases b
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hc0, Nat.pos_of_ne_zero hd0⟩, rfl⟩⟩⟩)
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hc0, Nat.pos_of_ne_zero hd0⟩, rfl⟩⟩⟩)
        have hle := hm₀_max (b, i, j, d) hmem
        have hpow_le : v (termC (b, i, j, d) * (a₀ : E) ^ d) ^ m₀.2.2.2 ≤ 1 := by
          rw [map_mul, map_pow, mul_pow, show ((v (a₀ : E)) ^ d) ^ m₀.2.2.2 = ((v (a₀ : E)) ^ m₀.2.2.2) ^ d by
            rw [← pow_mul, mul_comm, pow_mul], ha_val, inv_pow]
          have hne0 : v (termC m₀) ^ d ≠ 0 := pow_ne_zero _ (v.ne_zero_iff.mpr hm₀_ne)
          exact (mul_le_mul_of_nonneg_right hle zero_le).trans_eq (mul_inv_cancel₀ hne0)
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hpow_le (one_lt_pow₀ hgt hm₀_pos.ne')
  -- Note: `m₀.1` might be `false` (entry of `p.inv`), so pick any positive-degree term of `p.val` with `v = 1`!
  -- Actually `p.inv` has `v = 1` iff `p.val` has `v = 1` since `p.val(a₀) * p.inv(a₀) = 1` and both are in `OE`!
  have hval_hit : ∃ i₀ j₀ d₀, 0 < d₀ ∧ v ((p.val i₀ j₀).coeff d₀ * (a₀ : E) ^ d₀) = 1 := by
    by_cases hb : m₀.1 = true
    · exact ⟨m₀.2.1, m₀.2.2.1, m₀.2.2.2, hm₀_pos, by
        have := congrArg (termC m₀ * ·) ha
        rw [mul_inv_cancel₀ hm₀_ne] at this
        have h1 : (p.val m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2 * (a₀ : E) ^ m₀.2.2.2 = 1 := by
          dsimp only [termC] at this; rw [hb] at this; simpa [a₀] using this
        rw [h1, map_one]⟩
    · have hbf : m₀.1 = false := Bool.eq_false_iff.mpr hb
      let qv : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
        Matrix.of fun i j => ∑ d ∈ (p.val i j).support,
          Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hle_all true i j d⟩
      let qi : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
        Matrix.of fun i j => ∑ d ∈ (p.inv i j).support,
          Polynomial.monomial d ⟨(p.inv i j).coeff d * (a₀ : E) ^ d, hle_all false i j d⟩
      have hmul1 : qv * qi = 1 := scale_poly_mat_mul_one v a₀ p (hle_all true) (hle_all false)
      -- Reduce `qv * qi = 1` mod `maximalIdeal v.valuationSubring`: if `qv ≡ 1`, then `qi ≡ 1`, contradicting `m₀`!
      by_contra hnone; push Not at hnone
      have hall_lt : ∀ i j d, 0 < d → v ((p.val i j).coeff d * (a₀ : E) ^ d) < 1 :=
        fun i j d hd => lt_of_le_of_ne (hle_all true i j d) (hnone i j d hd)
      let res := IsLocalRing.residue v.valuationSubring
      have hqv_1 : qv.map (Polynomial.mapRingHom res) = 1 := by
        apply Matrix.ext; intro i j; refine poly_ext fun d => ?_
        change ((∑ x ∈ (p.val i j).support,
          Polynomial.monomial x (⟨(p.val i j).coeff x * (a₀ : E) ^ x, hle_all true i j x⟩ : v.valuationSubring)).map res).coeff d =
          ((1 : Matrix (Fin m) (Fin m) (Polynomial (IsLocalRing.ResidueField v.valuationSubring))) i j).coeff d
        rw [Polynomial.coeff_map, coeff_finset_sum]
        by_cases hm : d ∈ (p.val i j).support
        · rw [Finset.sum_eq_single d (fun b _ hne => poly_coeff_monomial_of_ne _ hne) (fun h => (h hm).elim)]
          rw [poly_coeff_monomial_same]
          by_cases hd0 : d = 0
          · subst hd0
            have h0 := (hv_wt i j 0 (Polynomial.mem_support_iff.mp hm)).2 rfl
            by_cases hij : i = j
            · subst hij; simp only [Matrix.one_apply_eq, AddMonoidAlgebra.coeff_one_zero, h0.2, pow_zero, mul_one]; exact map_one res
            · exact (hij h0.1).elim
          · have hlt := hall_lt i j d (Nat.pos_of_ne_zero hd0)
            have hmem : (⟨(p.val i j).coeff d * (a₀ : E) ^ d, hle_all true i j d⟩ : v.valuationSubring) ∈
                IsLocalRing.maximalIdeal v.valuationSubring :=
              (v.mem_maximalIdeal_iff _).mpr hlt
            rw [show res _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Polynomial.coeff_one, hd0]
        · rw [Finset.sum_eq_zero fun b hb =>
            poly_coeff_monomial_of_ne _ (show b ≠ d from fun h => hm (h ▸ hb)), map_zero]
          by_cases hij : i = j
          · subst hij; by_cases hd0 : d = 0
            · subst hd0
              have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i i) hp0
              simp only [Matrix.map_apply, Matrix.one_apply_eq] at h0
              have hc0 : (p.val i i).coeff 0 = 0 := Polynomial.notMem_support_iff.mp hm
              rw [← Polynomial.coeff_zero_eq_eval_zero, hc0] at h0
              exact (zero_ne_one h0).elim
            · simp [Matrix.one_apply, Polynomial.coeff_one, hd0]
          · simp [Matrix.one_apply, hij]
      have hqi_1 : qi.map (Polynomial.mapRingHom res) = 1 := by
        have hm := congrArg (Matrix.map · (Polynomial.mapRingHom res)) hmul1
        change (qv * qi).map (Polynomial.mapRingHom res) = (1 : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring)).map (Polynomial.mapRingHom res) at hm
        have hm_mul : (qv * qi).map (Polynomial.mapRingHom res) =
            qv.map (Polynomial.mapRingHom res) * qi.map (Polynomial.mapRingHom res) :=
          (Polynomial.mapRingHom res).mapMatrix.map_mul qv qi
        have hm_one : (1 : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring)).map (Polynomial.mapRingHom res) = 1 :=
          (Polynomial.mapRingHom res).mapMatrix.map_one
        rw [hm_mul, hm_one, hqv_1, one_mul] at hm
        exact hm
      have hhit := congrArg (fun M : Matrix (Fin m) (Fin m) (Polynomial (IsLocalRing.ResidueField v.valuationSubring)) =>
        (M m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2) hqi_1
      have hsup : m₀.2.2.2 ∈ (p.inv m₀.2.1 m₀.2.2.1).support :=
        Polynomial.mem_support_iff.mpr (by simpa [termC, hbf] using hm₀_ne)
      change ((∑ x ∈ (p.inv m₀.2.1 m₀.2.2.1).support,
        Polynomial.monomial x (⟨(p.inv m₀.2.1 m₀.2.2.1).coeff x * (a₀ : E) ^ x, hle_all false m₀.2.1 m₀.2.2.1 x⟩ : v.valuationSubring)).map res).coeff m₀.2.2.2 =
        ((1 : Matrix (Fin m) (Fin m) (Polynomial (IsLocalRing.ResidueField v.valuationSubring))) m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2 at hhit
      rw [Polynomial.coeff_map, coeff_finset_sum,
          Finset.sum_eq_single m₀.2.2.2 (fun b _ hne => poly_coeff_monomial_of_ne _ hne) (fun h => (h hsup).elim),
          poly_coeff_monomial_same] at hhit
      have hRHS0 : ((1 : Matrix (Fin m) (Fin m) (Polynomial (IsLocalRing.ResidueField v.valuationSubring))) m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2 = 0 := by
        by_cases h : m₀.2.1 = m₀.2.2.1 <;> simp [Matrix.one_apply, h, Polynomial.coeff_one, hm₀_pos.ne']
      rw [hRHS0] at hhit
      have hmem : (⟨(p.inv m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2 * (a₀ : E) ^ m₀.2.2.2, hle_all false m₀.2.1 m₀.2.2.1 m₀.2.2.2⟩ :
          v.valuationSubring) ∈ IsLocalRing.maximalIdeal v.valuationSubring :=
        Ideal.Quotient.eq_zero_iff_mem.mp hhit
      have hlt : v ((p.inv m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2 * (a₀ : E) ^ m₀.2.2.2) < 1 :=
        (v.mem_maximalIdeal_iff _).mp hmem
      have heq1 : (p.inv m₀.2.1 m₀.2.2.1).coeff m₀.2.2.2 * (a₀ : E) ^ m₀.2.2.2 = 1 := by
        have := congrArg (termC m₀ * ·) ha
        rw [mul_inv_cancel₀ hm₀_ne] at this
        dsimp only [termC] at this; rw [hbf] at this; exact this
      rw [heq1, map_one] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨i₀, j₀, d₀, hd₀, hval_eq⟩ := hval_hit
  refine ⟨hv_wt, hi_wt, a₀, i₀, j₀, d₀, hd₀, ?_, hval_eq, hle_all true, hle_all false⟩
  have hne : (p.val i₀ j₀).coeff d₀ ≠ 0 := fun h0 => by
    rw [h0, zero_mul, map_zero] at hval_eq; exact zero_ne_one hval_eq
  exact (hv_wt i₀ j₀ d₀ hne).1

end
end V4UMPA
